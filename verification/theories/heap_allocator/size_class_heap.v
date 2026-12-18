From iris.base_logic.lib Require Import mono_nat.
From refinedrust Require Import typing.

Notation heap_bumpG := mono_natG.

(** The return specification of Rust's [size_classes] checks this table against the implementation. *)
Definition heap_size_classes : list Z :=
  [48; 64; 192; 2048; 4096; 6144; 8192; 8208; 12288; 24576; 32784; 49152; 264368].

Definition heap_block_alignment : Z := 16.
Definition heap_no_block : loc := NULL_loc.

(** Index of the first fitting class, or [None] if no class fits. *)
Definition size_class_for (requested : Z) : option nat :=
  fst <$> list_find (λ size, requested ≤ size) heap_size_classes.

(** Round a request up to its size class. The fallback index is irrelevant for
    requests no larger than the largest class. *)
Definition round_up_size (requested : nat) : Z :=
  heap_size_classes !!! (default 0%nat (size_class_for (Z.of_nat requested))).

Record size_class_heap := mk_size_class_heap {
  heap_start : loc;
  heap_end : loc;
  heap_unused : Z;
  heap_heads : list loc;
  heap_name : gname;
}.
Canonical Structure size_class_heapRT := directRT size_class_heap.

Global Instance size_class_heap_inhabited : Inhabited size_class_heap :=
  populate (mk_size_class_heap NULL_loc NULL_loc 0 [] inhabitant).

(** Only the base and ghost name identify a heap; its bump and lists may change. *)
Definition heap_identity (h : size_class_heap) : loc * gname :=
  (h.(heap_start), h.(heap_name)).

Section freeable.
  Context `{!typeGS Σ, !mono_natG Σ}.

  Definition heap_bump_auth (γ : gname) (unused : Z) : iProp Σ :=
    mono_nat_auth_own γ (DfracOwn 1) (Z.to_nat unused).

  Definition heap_bump_lb (γ : gname) (unused : Z) : iProp Σ :=
    mono_nat_lb_own γ (Z.to_nat unused).

  Global Instance heap_bump_lb_persistent γ unused : Persistent (heap_bump_lb γ unused).
  Proof. unfold heap_bump_lb. apply _. Qed.

  Lemma heap_bump_alloc :
    ⊢ |==> ∃ γ, heap_bump_auth γ 0.
  Proof.
    iMod (mono_nat_own_alloc 0) as (γ) "[Hauth _]".
    iModIntro. iExists γ. iExact "Hauth".
  Qed.

  Lemma heap_bump_get_lb γ unused :
    heap_bump_auth γ unused -∗ heap_bump_lb γ unused.
  Proof. apply mono_nat_lb_own_get. Qed.

  Lemma heap_bump_update γ unused unused' :
    0 ≤ unused → unused ≤ unused' →
    heap_bump_auth γ unused ==∗ heap_bump_auth γ unused' ∗ heap_bump_lb γ unused'.
  Proof.
    intros Hnonneg Hle. apply mono_nat_own_update, Z2Nat.inj_le; lia.
  Qed.

  (** The caller separately owns the whole size-class block. This persistent
      permission remembers bounds at an earlier bump, not allocation history. *)
  Definition heap_freeable (a : loc * gname) (p : loc) (requested : nat) : iProp Σ :=
    ∃ unused : nat,
      mono_nat_lb_own a.2 unused ∗
      ⌜Z.of_nat requested ≤ 264368 ∧
        a.1.(loc_a) ≤ p.(loc_a) ∧
        p.(loc_a) + round_up_size requested ≤ a.1.(loc_a) + Z.of_nat unused ∧
        p `aligned_to` 16⌝.

  Global Instance heap_freeable_persistent a p n : Persistent (heap_freeable a p n).
  Proof. unfold heap_freeable. apply _. Qed.

  Global Instance heap_bump_auth_ghost_droppable γ unused :
    GhostDroppable (heap_bump_auth γ unused) := ghost_droppable_discard _.

  Global Instance heap_bump_auth_shareable {rt : RT} π κ κs
      (outer : rt) (assumptions : Prop) γ unused :
    Shareable π κ κs outer assumptions (heap_bump_auth γ unused) :=
    shareable_discard _ _ _ _ _ _.

  Lemma heap_freeable_intro a p requested unused :
    0 ≤ unused →
    Z.of_nat requested ≤ 264368 →
    a.1.(loc_a) ≤ p.(loc_a) →
    p.(loc_a) + round_up_size requested ≤ a.1.(loc_a) + unused →
    p `aligned_to` 16 →
    heap_bump_lb a.2 unused -∗ heap_freeable a p requested.
  Proof.
    iIntros (Hunused Hsize Hlower Hupper Haligned) "Hlb".
    iExists (Z.to_nat unused). iFrame. iPureIntro. rewrite Z2Nat.id; last done.
    naive_solver.
  Qed.

  Lemma heap_freeable_bounds h p requested :
    0 ≤ h.(heap_unused) →
    heap_bump_auth h.(heap_name) h.(heap_unused) -∗
    heap_freeable (heap_identity h) p requested -∗
    ⌜Z.of_nat requested ≤ 264368 ∧
      h.(heap_start).(loc_a) ≤ p.(loc_a) ∧
      p.(loc_a) + round_up_size requested ≤
        h.(heap_start).(loc_a) + h.(heap_unused) ∧
      p `aligned_to` 16⌝.
  Proof.
    iIntros (Hunused) "Hauth Hfree".
    iDestruct "Hfree" as (unused) "(Hlb & %Hbounds)".
    iDestruct (mono_nat_auth_lb_own_valid with "Hauth Hlb") as %[_ Hle].
    iPureIntro. unfold heap_identity in Hbounds. simpl in *.
    have HleZ : Z.of_nat unused ≤ h.(heap_unused).
    { apply Nat2Z.inj_le in Hle. rewrite Z2Nat.id in Hle; lia. }
    naive_solver lia.
  Qed.

  Lemma heap_freeable_size a p requested :
    heap_freeable a p requested -∗ ⌜Z.of_nat requested ≤ 264368⌝.
  Proof. iDestruct 1 as (unused) "(_ & %Hbounds)". iPureIntro. naive_solver. Qed.

  (** Find the pointer's permission, then check heap identity and size during
      subsumption. Heap identities can be propositionally equal after a call. *)
  Definition FindHeapFreeable (p : loc) :=
    {| fic_A := (loc * gname) * nat;
       fic_Prop args := heap_freeable args.1 p args.2 |}.
  Global Typeclasses Opaque FindHeapFreeable.

  Global Instance related_to_heap_freeable a p requested :
    RelatedTo (heap_freeable a p requested) | 100 :=
    {| rt_fic := FindHeapFreeable p |}.

  Lemma subsume_heap_freeable a1 a2 p1 p2 n1 n2 T :
    ⌜p1 = p2⌝ ∗ ⌜n1 = n2⌝ ∗ ⌜a1 = a2⌝ ∗ T
    ⊢ subsume (heap_freeable a1 p1 n1) (heap_freeable a2 p2 n2) T.
  Proof. iIntros "(-> & -> & -> & $)". eauto. Qed.
  Definition subsume_heap_freeable_inst := [instance @subsume_heap_freeable].
  Global Existing Instance subsume_heap_freeable_inst.

  Lemma find_in_context_heap_freeable p T :
    (∃ a n, heap_freeable a p n ∗ T (a, n))
    ⊢ find_in_context (FindHeapFreeable p) T.
  Proof. iDestruct 1 as (a n) "(Hfree & HT)". iExists (a, n). by iFrame. Qed.
  Definition find_in_context_heap_freeable_inst :=
    [instance @find_in_context_heap_freeable with FICSyntactic].
  Global Existing Instance find_in_context_heap_freeable_inst | 1.
End freeable.
Global Typeclasses Opaque heap_bump_auth heap_bump_lb heap_freeable.

Definition free_list_empty (h : size_class_heap) (class : nat) : Prop :=
  h.(heap_heads) !! class = Some heap_no_block.

(** The unused suffix can hold a block of the selected class, including an exact fit. *)
Definition bump_has_available (h : size_class_heap) (class : nat) : Prop :=
  ∃ size,
    heap_size_classes !! class = Some size ∧
    size ≤ h.(heap_end).(loc_a) - h.(heap_start).(loc_a) - h.(heap_unused).

Definition size_class_heap_wf (h : size_class_heap) : Prop :=
  (* non-negative region *)
  0 < h.(heap_start).(loc_a) < h.(heap_end).(loc_a) ∧
  h.(heap_end).(loc_a) ≤ MaxInt usize ∧

  (* start aligned to 16 bytes *)
  h.(heap_start) `aligned_to` (Z.to_nat heap_block_alignment) ∧

  (* bump offset within heap *)
  0 ≤ h.(heap_unused) ≤ h.(heap_end).(loc_a) - h.(heap_start).(loc_a) ∧

  (* bump offset aligned to 16 bytes *)
  (heap_block_alignment | h.(heap_unused)) ∧

  (* heap heads has correct length *)
  length h.(heap_heads) = length heap_size_classes.

Definition heap_list_head (nodes : list loc) : loc :=
  default heap_no_block (head nodes).

Lemma heap_size_class_positive class size :
  heap_size_classes !! class = Some size → 0 < size.
Proof.
  intros Hsize. apply list_elem_of_lookup_2 in Hsize.
  rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
  repeat (destruct Hsize as [-> | Hsize]; first lia).
  done.
Qed.

Lemma heap_size_class_storage_bounds class size :
  heap_size_classes !! class = Some size →
  Z.of_nat (ly_size void*) ≤ size ∧ size ≤ MaxInt isize.
Proof.
  intros Hsize. apply list_elem_of_lookup_2 in Hsize.
  rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
  rewrite MaxInt_eq.
  change (8 ≤ size ∧ size ≤ 9223372036854775807).
  repeat (destruct Hsize as [-> | Hsize]; first lia).
  done.
Qed.

Section ownership.
  Context `{!typeGS Σ}.

  Definition own_range (π : thread_id) (l : loc) (n : nat) : iProp Σ :=
    guarded true (l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout n 0)))%I.

  (** Each node owns storage at its actual pointer; [base] supplies only numeric
      bounds. The finite list and separating ownership exclude cycles and overlap. *)
  Fixpoint own_free_list (π : thread_id) (base : loc) (unused size : Z)
      (nodes : list loc) : iProp Σ :=
    match nodes with
    | [] => emp
    | p :: rest =>
        ⌜base.(loc_a) ≤ p.(loc_a) ∧
          p.(loc_a) + size ≤ base.(loc_a) + unused ∧
          (heap_block_alignment | p.(loc_a))⌝ ∗
        guarded true (p ◁ₗ[π, Owned]
          #(heap_list_head rest) @ ◁ alias_ptr_t) ∗
        own_range π (p +ₗ Z.of_nat (ly_size void*))
          (Z.to_nat (size - Z.of_nat (ly_size void*))) ∗
        own_free_list π base unused size rest
    end%I.

  Lemma own_free_list_head_bounds π base unused size nodes :
    own_free_list π base unused size nodes -∗
    ⌜heap_list_head nodes ≠ heap_no_block →
      base.(loc_a) ≤ (heap_list_head nodes).(loc_a) ∧
      (heap_list_head nodes).(loc_a) + size ≤ base.(loc_a) + unused ∧
      (heap_block_alignment | (heap_list_head nodes).(loc_a))⌝.
  Proof.
    destruct nodes as [|p rest]; simpl.
    - iIntros "_". iPureIntro. unfold heap_list_head. simpl. naive_solver.
    - iIntros "(%Hbounds & _)". iPureIntro.
      unfold heap_list_head. simpl. naive_solver.
  Qed.

  Lemma own_free_list_head_null π base unused size nodes :
    0 < base.(loc_a) →
    own_free_list π base unused size nodes -∗
    ⌜(heap_list_head nodes).(loc_a) = 0 ↔ nodes = []⌝.
  Proof.
    intros Hbase. destruct nodes as [|p rest]; simpl.
    - iIntros "_". iPureIntro. done.
    - iIntros "(%Hbounds & _)". iPureIntro.
      rewrite /heap_list_head /=. split; [lia | discriminate].
  Qed.

  Lemma own_free_list_unused_mono π base unused unused' size nodes :
    unused ≤ unused' →
    own_free_list π base unused size nodes -∗
    own_free_list π base unused' size nodes.
  Proof.
    intros Hle. induction nodes as [|p rest IH]; simpl.
    - iIntros "$".
    - iIntros "(%Hbounds & Hword & Hpayload & Hrest)".
      iSplitR; first (iPureIntro; naive_solver lia).
      iFrame "Hword Hpayload". by iApply IH.
  Qed.

  Global Instance own_range_ghost_droppable π l n :
    GhostDroppable (own_range π l n).
  Proof. unfold own_range. apply _. Defined.

  Global Instance own_free_list_ghost_droppable π base unused size nodes :
    GhostDroppable (own_free_list π base unused size nodes).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Defined.

  Global Instance own_free_lists_ghost_droppable π base unused sizes lists :
    GhostDroppable
      ([∗ list] size; nodes ∈ sizes; lists,
        own_free_list π base unused size nodes)%I.
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Defined.

  Section sharing.
  Context {rt : RT} (outer : rt) (assumptions : Prop).

  Global Instance own_range_shareable π κ κs l n :
    Shareable π κ κs outer assumptions (own_range π l n).
  Proof. unfold own_range. apply _. Defined.

  Global Instance own_free_list_shareable
      π κ κs base unused size nodes :
    Shareable π κ κs outer assumptions
      (own_free_list π base unused size nodes).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Defined.

  Global Instance own_free_lists_shareable
      π κ κs base unused sizes lists :
    Shareable π κ κs outer assumptions
      ([∗ list] size; nodes ∈ sizes; lists,
        own_free_list π base unused size nodes)%I.
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Defined.

  Global Instance own_range_shared_persistent π κ κs l n :
    Persistent
      (own_range_shareable π κ κs l n).(shareable_prop).
  Proof.
    unfold own_range_shareable, own_range.
    destruct (decide (n = 0%nat)); simpl; apply _.
  Qed.

  Global Instance own_free_list_shared_persistent
      π κ κs base unused size nodes :
    Persistent
      (own_free_list_shareable
        π κ κs base unused size nodes).(shareable_prop).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_persistent
      π κ κs base unused sizes lists :
    Persistent
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop).
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Qed.

  Global Instance own_range_shared_mono π κs l n :
    ShareMono (fun κ =>
      (own_range_shareable π κ κs l n).(shareable_prop)).
  Proof.
    unfold own_range_shareable, own_range.
    destruct (decide (n = 0%nat)); simpl; apply _.
  Qed.

  Global Instance own_free_list_shared_mono
      π κs base unused size nodes :
    ShareMono (fun κ =>
      (own_free_list_shareable
        π κ κs base unused size nodes).(shareable_prop)).
  Proof.
    induction nodes as [|p rest IH]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_mono
      π κs base unused sizes lists :
    ShareMono (fun κ =>
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop)).
  Proof.
    revert lists.
    induction sizes as [|size sizes IH];
      intros [|nodes lists]; simpl; apply _.
  Qed.

  Global Instance own_free_lists_shared_as_shared
      π κ κs base unused sizes lists :
    AsShared κ
      (own_free_lists_shareable
        π κ κs base unused sizes lists).(shareable_prop).
  Proof.
    refine {| as_shared_pred := fun κ' =>
      (own_free_lists_shareable
        π κ' κs base unused sizes lists).(shareable_prop) |}.
    done.
  Defined.

  End sharing.
End ownership.
