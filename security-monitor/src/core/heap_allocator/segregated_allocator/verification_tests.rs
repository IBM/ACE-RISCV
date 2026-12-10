//! Verification clients, included in the ordinary RefinedRust translation.
//! These functions exercise the allocator contracts rather than the global heap.

use super::{ConfidentialMemoryAddress, Layout, SizeClassHeap};

/// Returning a freshly allocated block must require no extra caller assumptions.
/// The bump offset and free lists need not return to their original state.
#[rr::verify]
#[rr::context("onceG Σ memory_layout")]
#[rr::context("MachineConfig")]
#[rr::context("heap_bumpG Σ")]
#[rr::exists("h'")]
#[rr::observe("heap.ghost": "h'")]
#[rr::ensures("Hbounds":
    "h'.(heap_start) = heap.cur.(heap_start) ∧
     h'.(heap_end) = heap.cur.(heap_end)")]
fn allocate_deallocate_roundtrip(heap: &mut SizeClassHeap, layout: Layout) {
    if let Some(block) = heap.allocate(layout) {
        heap.deallocate(block.to_ptr().cast_mut(), layout);
    }
}

/// Construct a heap from owned storage, use an allocation, then return it.
/// A region of at least 48 bytes can satisfy the first size class.
#[rr::verify]
#[rr::context("onceG Σ memory_layout")]
#[rr::context("MachineConfig")]
#[rr::context("heap_bumpG Σ")]
#[rr::params("MEMORY_CONFIG" : "memory_layout")]
#[rr::requires(#iris "once_status \"MEMORY_LAYOUT\" (Some MEMORY_CONFIG)")]
#[rr::requires(#iris "initialized π \"MEMORY_LAYOUT\"")]
#[rr::requires("Hcapacity": "48 ≤ limit.(loc_a) - start.(loc_a)")]
#[rr::requires("Hlimit": "limit.(loc_a) ≤ MEMORY_CONFIG.(conf_end).(loc_a)")]
#[rr::requires("Haligned": "start `aligned_to` 16")]
#[rr::requires(#type
    "start" : "()" @
    "uninit (LiteralSynType (Layout (Z.to_nat (limit.(loc_a) - start.(loc_a))) 0))")]
#[rr::returns("value")]
fn new_allocate_write_read_deallocate(start: ConfidentialMemoryAddress, limit: *const usize, value: usize) -> usize {
    let mut heap = SizeClassHeap::new(start, limit);
    let layout = Layout::new::<usize>();
    let block = heap.allocate(layout).unwrap();
    let pointer = block.to_ptr().cast::<usize>().cast_mut();
    let observed = unsafe {
        pointer.write(value);
        pointer.read()
    };
    heap.deallocate(pointer.cast::<u8>(), layout);
    observed
}

/// A permission from the first allocation survives another allocation attempt.
#[rr::verify]
#[rr::context("onceG Σ memory_layout")]
#[rr::context("MachineConfig")]
#[rr::context("heap_bumpG Σ")]
#[rr::exists("h'")]
#[rr::observe("heap.ghost": "h'")]
#[rr::ensures("Hbounds":
    "h'.(heap_start) = heap.cur.(heap_start) ∧
     h'.(heap_end) = heap.cur.(heap_end)")]
fn allocate_twice_deallocate(heap: &mut SizeClassHeap, layout: Layout) {
    if let Some(first) = heap.allocate(layout) {
        let second = heap.allocate(layout);
        heap.deallocate(first.to_ptr().cast_mut(), layout);
        if let Some(second) = second {
            heap.deallocate(second.to_ptr().cast_mut(), layout);
        }
    }
}
