From radium Require Import lang notation.
From lithium Require Import hooks.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import range.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_take_unused_memory.

Set Default Proof Using "Type".
Local Open Scope Z_scope.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Local Ltac liExist_hook A protect ::=
  lazymatch A with
  | prod_vec _ 0 => exists nil_tt
  | size_class_heap =>
      match goal with h := _ : size_class_heap |- _ => exists h end
  end.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_take_unused_memory_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_take_unused_memory_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_take_unused_memory_prelude.

  rep <-! liRStep.
  all: case_bool_decide; simplify_eq.
  all: rep <-! <1000 liRStep.
  all: rep <-! <1000 liRStep.
  (* Resolve the checked addition and the last-byte bounds check. *)
  all: try (case_bool_decide; simplify_eq).
  all: rep <-! liRStep.
  all: try (case_bool_decide; simplify_eq).
  all: rep <-! liRStep.
  { (* The successful return still exposes the old suffix and free lists. *)
    liShow.
    set (size := (n * heap_block_alignment)%Z) in *.
    have Hfits : size ≤ loc_a (heap_end self) - loc_a (heap_start self) - heap_unused self by lia.
    have Hnext_aligned : (heap_block_alignment | heap_unused self + size).
    { apply Z.divide_add_r.
      - eexists. eassumption.
      - exists n. reflexivity. }
    have Hblock_aligned : (heap_start self +ₗ heap_unused self) `aligned_to` 16.
    { apply aligned_to_offset.
      - change (heap_start self `aligned_to` (Z.to_nat heap_block_alignment)). assumption.
      - change (heap_block_alignment | heap_unused self). eexists. eassumption. }
    iRename select ((heap_start self +ₗ heap_unused self) ◁ₗ[π, Owned] _ @ _)%I into "Hunused".
    iRename select ([∗ list] _; _ ∈ heap_size_classes; lists, _)%I into "Hlists".
    iRename select (heap_bump_auth _ _) into "Hauth".
    unshelve iApply add_updateable_fupd; first apply _.
    iIntros "#CTX #HE HL".
    iMod (heap_bump_update _ _ (heap_unused self + size) with "Hauth")
      as "[Hauth #Hbump]"; [lia | lia |].
    iMod (fupd_mask_subseteq lftE) as "Hmask"; first solve_ndisj.
    iMod (heap_range_split _ _ _ (Z.to_nat size) with "Hunused") as "[Hblock Hsuffix]"; first lia.
    iMod "Hmask" as "_".
    iEval (rewrite shift_loc_assoc Z2Nat.id; last lia) in "Hsuffix".
    have Hremaining :
      (Z.to_nat (loc_a (heap_end self) - loc_a (heap_start self) - heap_unused self) - Z.to_nat size)%nat =
      Z.to_nat (loc_a (heap_end self) - loc_a (heap_start self) - (heap_unused self + size)) by lia.
    iEval (rewrite Hremaining) in "Hsuffix".
    iAssert ([∗ list] block_size; offsets ∈ heap_size_classes; lists,
      own_free_list π (heap_start self) (heap_unused self + size) block_size offsets)%I
      with "[Hlists]" as "Hlists".
    { iApply (big_sepL2_mono with "Hlists"). iIntros (k block_size offsets _ _) "Hlist".
      iApply (own_free_list_unused_mono with "Hlist"). lia. }
    iModIntro. iExists _. iFrame "HL".
    pose (heap_after := mk_size_class_heap (heap_start self) (heap_end self)
      (heap_unused self + size) (heap_heads self) (heap_name self)).
    liStart.
    rep liRStep.
    iSplitL; last done.
    (* The expired shared views must not shadow the returned owned prefix. *)
    repeat (iRename select ((heap_start self +ₗ heap_unused self) ◁ₗ[π, Shared _] _ @ _)%I into "Hshared";
      iClear "Hshared").
    iRevert "Hblock".
    rep <-! liRStep.
    rep liRStep.
    liInst Hevar_lists lists.
    rep <-! liRStep.
  }
  all: try solve [exfalso;
    match goal with Hoverflow : _ ∉ usize |- _ =>
      apply Hoverflow; rewrite /elem_of /int_elem_of_it MinInt_eq; simpl; lia
    end].
  all: rep liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
Qed.
End proof.
