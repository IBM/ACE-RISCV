// Segregated-Free List (intrusive)
// Summary:
//  - Initially, allocations are handled by a bump-allocator.
//  - On deallocation, allocations end up in a segregated free-list
//  - Once allocated memory regions never change their size
// -> Heap memory is dynamically partitioned trough allocations
//
//
// `alloc` picks the smallest size class that fits the allocation. If that class has a free block, it is popped from the list.
// Otherwise a new block is taken from a bump allocator (one pointer to free memory, advanced on allocation, no dealloc).
// `dealloc` pushes the block onto the list of its class. There is no splitting and no coalescing: once a region is
// allocated, it keeps its size forever.
//
// Once a memory region was allocated, it can have two states:
// - Allocated: (no intrusive data structure exists, region contains data)
// - Deallocated: First bytes are used for the intrusive data structure.
//
// Potential limitations:
// - No padding supported: Maximum requested alignment of 16 is assumed.
// - Possible requested sizes need to be known.
// - Potential performance improvement: One mutex per free list and one for the bump allocator (might not be worth it)

#![rr::import("ace.theories.heap_allocator", "size_class_heap")]
#![rr::import("ace.theories.base", "machine")]

use crate::core::memory_layout::{ConfidentialMemoryAddress, MemoryLayout};
use crate::error::Error;
use alloc::alloc::{GlobalAlloc, Layout};
use core::mem::{align_of, size_of};
use core::ptr::null_mut;
use spin::{Mutex, Once};

mod verification_tests;

/// Block sizes in bytes, sorted. Sizes found by static analysis.
#[rr::returns("heap_size_classes")]
const fn size_classes() -> [usize; 13] {
    [48, 64, 192, 2048, 4096, 6144, 8192, 8208, 12288, 24576, 32784, 49152, 264368]
}

const NUMBER_OF_SIZE_CLASSES: usize = size_classes().len();

// All class sizes are multiples of this, so every block stays aligned to it without padding.
const BLOCK_ALIGNMENT: usize = 16;
const NOT_A_HEAP_BLOCK: &str = "Bug. The heap allocator got back memory it never handed out";

// Checked at compile time, so editing the table cannot break the invariants.
const _: () = {
    let classes = size_classes();
    assert!(BLOCK_ALIGNMENT.is_multiple_of(align_of::<*mut u8>()));
    let mut class = 0;
    while class < NUMBER_OF_SIZE_CLASSES {
        assert!(classes[class].is_multiple_of(BLOCK_ALIGNMENT));
        // Every free block has room for its next pointer.
        assert!(classes[class] >= size_of::<*mut u8>());
        assert!(class == 0 || classes[class - 1] < classes[class]);
        class += 1;
    }
};

pub struct SegregatedAllocator {
    heap: Once<Mutex<SizeClassHeap>>,
}

impl SegregatedAllocator {
    pub const fn empty() -> Self {
        Self { heap: Once::new() }
    }

    // May only be called once
    pub unsafe fn add_memory_region(
        &self, memory_region_start: ConfidentialMemoryAddress, memory_region_end: *const usize,
    ) -> Result<(), Error> {
        // heap is initialized only once
        ensure_not!(self.heap.is_completed(), Error::Reinitialization())?;
        // alignment of start
        ensure!(memory_region_start.is_aligned_to(BLOCK_ALIGNMENT), Error::InvalidMemoryBoundary())?;

        // check confidential memory address
        let memory_layout = MemoryLayout::read();
        ensure!(
            memory_layout.confidential_address_at_offset_bounded(&memory_region_start, 0, memory_region_end).is_ok(),
            Error::InvalidMemoryBoundary()
        )?;

        // initialize heap
        let heap = SizeClassHeap::new(memory_region_start, memory_region_end);
        self.heap.call_once(|| Mutex::new(heap));
        Ok(())
    }
}

unsafe impl GlobalAlloc for SegregatedAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(heap) = self.heap.get() else { return null_mut() };
        match heap.lock().allocate(layout) {
            Some(block) => block.to_ptr().cast_mut(),
            None => null_mut(),
        }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        self.heap.get().expect(NOT_A_HEAP_BLOCK).lock().deallocate(pointer, layout);
    }
}

#[rr::refined_by("h" : "size_class_heap")]
#[rr::context("onceG Σ memory_layout")]
#[rr::context("MachineConfig")]
#[rr::context("heap_bumpG Σ")]
/// heap contained in confidential memory region
#[rr::exists("MEMORY_CONFIG")]
#[rr::invariant(#iris "once_status \"MEMORY_LAYOUT\" (Some MEMORY_CONFIG)")]
#[rr::invariant(#iris "initialized π \"MEMORY_LAYOUT\"")]
#[rr::invariant("MEMORY_CONFIG.(conf_start).(loc_a) ≤ h.(heap_start).(loc_a)")]
#[rr::invariant("h.(heap_end).(loc_a) ≤ MEMORY_CONFIG.(conf_end).(loc_a)")]
/// 16-byte alignment, positive size, bump offset within bounds, heap_heads length correct
#[rr::invariant("size_class_heap_wf h")]
/// The bump only advances; allocation permissions retain lower-bound witnesses.
#[rr::invariant(#iris "heap_bump_auth h.(heap_name) h.(heap_unused)")]
/// ownership of the unused part of the heap
#[rr::invariant(#type
    "(h.(heap_start) +ₗ h.(heap_unused))" : "()" @
    "uninit (LiteralSynType (Layout
        (Z.to_nat (h.(heap_end).(loc_a)
                 - h.(heap_start).(loc_a)
                 - h.(heap_unused)))
        0))")]
/// ownership of the free lists:
///   - heap_heads stores the head pointers of the free lists
///   - each node owns a size-class block at its own pointer, preserving its provenance
#[rr::invariant(#iris
    "∃ lists : list (list loc),
      ⌜h.(heap_heads) = heap_list_head <$> lists⌝ ∗
      ([∗ list] size; nodes ∈ heap_size_classes; lists,
        own_free_list π h.(heap_start) h.(heap_unused) size nodes)"
    )]
struct SizeClassHeap {
    #[rr::field("#(h.(heap_start))")]
    start: ConfidentialMemoryAddress,
    #[rr::field("#(h.(heap_end))")]
    end: *const usize,
    #[rr::field("#(h.(heap_unused))")]
    unused: usize,
    #[rr::field("#(<#> h.(heap_heads))")]
    free_lists: [*mut u8; 13],
}

unsafe impl Send for SizeClassHeap {}

#[rr::context("onceG Σ memory_layout")]
#[rr::context("MachineConfig")]
#[rr::context("heap_bumpG Σ")]
impl SizeClassHeap {
    #[rr::params("MEMORY_CONFIG" : "memory_layout")]
    /// precondition: memory layout is initialized
    #[rr::requires(#iris "once_status \"MEMORY_LAYOUT\" (Some MEMORY_CONFIG)")]
    #[rr::requires(#iris "initialized π \"MEMORY_LAYOUT\"")]
    /// precondition: limit is greater than start, within confidential memory region
    #[rr::requires("start.(loc_a) < limit.(loc_a) ≤ MEMORY_CONFIG.(conf_end).(loc_a)")]
    /// precondition: start aligned to 16 bytes
    #[rr::requires("start `aligned_to` 16")]
    /// precondition: ownership of [start, limit)
    #[rr::requires(#type
        "start" : "()" @
        "uninit (LiteralSynType (Layout (Z.to_nat (limit.(loc_a) - start.(loc_a))) 0))")]
    #[rr::exists("γ" : "gname")]
    #[rr::returns("mk_size_class_heap start limit 0 (replicate (length heap_size_classes) heap_no_block) γ")]
    fn new(start: ConfidentialMemoryAddress, limit: *const usize) -> Self {
        let no_block = null_mut();
        Self { start, end: limit, unused: 0, free_lists: [no_block; 13] }
    }

    /// h' is the new heap state
    #[rr::exists("h'")]
    #[rr::observe("self.ghost": "h'")]
    #[rr::ensures("Hbounds":
        "h'.(heap_start) = self.cur.(heap_start) ∧
         h'.(heap_end) = self.cur.(heap_end) ∧
         h'.(heap_name) = self.cur.(heap_name)"
    )]
    /// when None is returned:
    /// - heap state unchanged
    /// - failure reason is known, one of:
    ///   - requested alignment greater than 16 bytes (allocator can't satisfy that)
    ///   - larger than largest size class
    ///   - size class has empty free list and no bump space available
    #[rr::ensures("Halloc_failure_heap_eq":
        "if_None ret (h' = self.cur)"
    )]
    #[rr::ensures("Halloc_failure_reason":
        "if_None ret (
            (16 < layout_alignment_nat layout)%nat ∨
            (264368 < layout.(layout_sz))%nat ∨
             (∃ class,
                 size_class_for (Z.of_nat layout.(layout_sz)) = Some class ∧
                 free_list_empty self.cur class ∧
                 ¬ bump_has_available self.cur class))"
    )]
    /// when Some pointer p is returned:
    /// - p is aligned according to layout requirement
    /// - p owns a whole size-class block (which is at least the requested size)
    /// - a logical freeable token allows verifying a subsequent call to deallocate
    #[rr::ensures(#iris
        "if_iSome ret (λ p,
            heap_freeable (heap_identity self.cur) p layout.(layout_sz) ∗
            ⌜p `aligned_to` layout_alignment_nat layout⌝ ∗
            own_range π p (Z.to_nat (round_up_size layout.(layout_sz))))"
    )]
    fn allocate(&mut self, layout: Layout) -> Option<ConfidentialMemoryAddress> {
        if layout.align() > BLOCK_ALIGNMENT {
            // limitation: no special alignemnts supported right now.
            return None;
        }
        let (class, block_size) = size_class_of(layout.size())?;

        // check free list of class
        if let Some(block) = self.pop_free_block(class) {
            return Some(block);
        }

        // free list was empty, use bump allocator
        self.take_unused_memory(block_size)
    }

    // Returns ownership of a whole size-class block to the heap's free list.
    #[rr::requires(#iris
        "heap_freeable (heap_identity self.cur) pointer layout.(layout_sz)")]
    #[rr::requires(#iris
        "own_range π pointer (Z.to_nat (round_up_size layout.(layout_sz)))")]
    #[rr::observe("self.ghost":
        "mk_size_class_heap self.cur.(heap_start) self.cur.(heap_end)
            self.cur.(heap_unused)
            (<[default 0%nat (size_class_for (Z.of_nat layout.(layout_sz))) :=
                pointer]>
                self.cur.(heap_heads)) self.cur.(heap_name)")]
    fn deallocate(&mut self, pointer: *mut u8, layout: Layout) {
        let (class, _) = size_class_of(layout.size()).unwrap();

        // insert old head as next pointer
        unsafe { pointer.cast::<*mut u8>().write(self.free_lists[class]) };
        // replace old head
        self.free_lists[class] = pointer;
    }

    // takes a block from the free-list of class
    #[rr::requires("Hclass": "class < Z.of_nat (length heap_size_classes)")]
    #[rr::exists("h'")]
    #[rr::observe("self.ghost": "h'")]
    #[rr::ensures("Hbounds":
        "h'.(heap_start) = self.cur.(heap_start) ∧
         h'.(heap_end) = self.cur.(heap_end) ∧
         h'.(heap_name) = self.cur.(heap_name)"
    )]
    #[rr::ensures("Hunused": "h'.(heap_unused) = self.cur.(heap_unused)")]
    #[rr::ensures("Hempty":
        "if_None ret (h' = self.cur ∧ free_list_empty self.cur (Z.to_nat class))"
    )]
    #[rr::ensures(#iris
        "if_iSome ret (λ p,
            ∃ size,
              ⌜heap_size_classes !! (Z.to_nat class) = Some size⌝ ∗
               ⌜p `aligned_to` 16⌝ ∗
               ⌜(h'.(heap_start).(loc_a) ≤ p.(loc_a))%Z⌝ ∗
               ⌜(p.(loc_a) + size ≤ h'.(heap_start).(loc_a) + h'.(heap_unused))%Z⌝ ∗
               own_range π p (Z.to_nat size) ∗
               heap_bump_lb self.cur.(heap_name) h'.(heap_unused))"
    )]
    fn pop_free_block(&mut self, class: usize) -> Option<ConfidentialMemoryAddress> {
        let head = self.free_lists[class];
        if head.is_null() {
            // empty
            return None;
        }

        let next = unsafe { head.cast::<*mut u8>().read() };
        self.free_lists[class] = next;

        Some(ConfidentialMemoryAddress::new(head.cast::<usize>()))
    }

    // Takes an aligned block from the unused suffix, including an exact fit.
    #[rr::requires("Hsize_positive": "0 < size")]
    #[rr::requires("Hsize_aligned": "(heap_block_alignment | size)")]
    #[rr::exists("h'")]
    #[rr::observe("self.ghost": "h'")]
    #[rr::ensures("Hbounds":
        "h'.(heap_start) = self.cur.(heap_start) ∧
         h'.(heap_end) = self.cur.(heap_end) ∧
         h'.(heap_name) = self.cur.(heap_name)"
    )]
    #[rr::ensures("Hheads": "h'.(heap_heads) = self.cur.(heap_heads)")]
    #[rr::ensures("Hfailure":
        "if_None ret (
            h' = self.cur ∧
            self.cur.(heap_end).(loc_a) - self.cur.(heap_start).(loc_a)
                - self.cur.(heap_unused) < size)"
    )]
    #[rr::ensures(#iris
        "if_iSome ret (λ p,
            ⌜p = self.cur.(heap_start) +ₗ self.cur.(heap_unused)⌝ ∗
            ⌜h'.(heap_unused) = (self.cur.(heap_unused) + size)%Z⌝ ∗
            ⌜(size ≤ self.cur.(heap_end).(loc_a) - self.cur.(heap_start).(loc_a)
                - self.cur.(heap_unused))%Z⌝ ∗
             ⌜p `aligned_to` 16⌝ ∗
             ⌜(h'.(heap_start).(loc_a) ≤ p.(loc_a))%Z⌝ ∗
             ⌜(p.(loc_a) + size ≤ h'.(heap_start).(loc_a) + h'.(heap_unused))%Z⌝ ∗
             own_range π p (Z.to_nat size) ∗
             heap_bump_lb self.cur.(heap_name) h'.(heap_unused))"
    )]
    fn take_unused_memory(&mut self, size: usize) -> Option<ConfidentialMemoryAddress> {
        let block = self.block_at(self.unused)?;
        // check if remaining memory is sufficient
        self.block_at(self.unused.checked_add(size - 1)?)?;
        self.unused += size;
        Some(block)
    }

    // Turns an offset into an address
    #[rr::returns(
        "if bool_decide (self.(heap_start).(loc_a) + offset < self.(heap_end).(loc_a))
        then Some (self.(heap_start) +ₗ offset) else None"
    )]
    fn block_at(&self, offset: usize) -> Option<ConfidentialMemoryAddress> {
        let start = &self.start;
        let end = self.end;
        match MemoryLayout::read().confidential_address_at_offset_bounded(start, offset, end) {
            Ok(address) => Some(address),
            Err(_) => None,
        }
    }
}

/// Index and block size of the smallest fitting class, or `None` if no class fits.
#[rr::returns("(λ i, *[Z.of_nat i; heap_size_classes !!! i]) <$> size_class_for size")]
fn size_class_of(size: usize) -> Option<(usize, usize)> {
    let mut class = 0;
    while class < NUMBER_OF_SIZE_CLASSES {
        let _ = #[rr::inv_var("class")]
        #[rr::inv("Hclass_bounds": "0 ≤ class ≤ Z.of_nat (length heap_size_classes)")]
        #[rr::inv("Hclasses_small": "∀ (j : nat) block_size,
                (j < Z.to_nat class)%nat → heap_size_classes !! j = Some block_size → block_size < size")]
        #[rr::ignore]
        || {};

        let block_size = size_classes()[class];
        if size <= block_size {
            return Some((class, block_size));
        }
        class += 1;
    }
    None
}
