From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import range selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_verification_tests_new_allocate_write_read_deallocate.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_verification_tests_new_allocate_write_read_deallocate_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_verification_tests_new_allocate_write_read_deallocate_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_verification_tests_new_allocate_write_read_deallocate_prelude.

  liRStepUntilTac (fun _ => lazymatch goal with
    | |- environments.envs_entails _ (typed_call _ _ _ _ _ ?callee _ _ _ _ _ _ _ _) =>
        lazymatch callee with context [mut_ptr_write_usize_loc] => idtac end
    end).
  iRename select (own_range _ _ _) into "Hblock".
  iEval (unfold own_range) in "Hblock".
  apply_update updateable_strip_guards.
  liRStepUntil typed_call.
  iRename select (l ◁ₗ[π, Owned] _ @ _)%I into "Hblock".
  apply_update (add_updateable_fupd _).
  iIntros "#CTX #HE HL".
  iMod (fupd_mask_subseteq lftE) as "Hmask"; first solve_ndisj.
  iMod (heap_range_split _ _ _ (ly_size usize) with "Hblock") as "[Hword Hpadding]";
    first (change (8 ≤ 48)%nat; lia).
  iMod "Hmask" as "_".
  iModIntro. iExists _. iFrame "HL".
  liRStepUntilTac (fun _ => lazymatch goal with
    | |- environments.envs_entails _ (typed_call _ _ _ _ _ ?callee _ _ _ _ _ _ _ _) =>
        lazymatch callee with context [core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_loc] => idtac end
    end).
  iRename select (l ◁ₗ[π, Owned] _ @ _)%I into "Hword".
  apply_update (add_updateable_fupd _).
  iIntros "#CTX2 #HE2 HL".
  iMod (fupd_mask_subseteq lftE) as "Hmask"; first solve_ndisj.
  iMod (heap_word_into_range with "Hword Hpadding") as "Hblock".
  { change (8 ≤ 48)%nat. lia. }
  { rewrite MaxInt_eq. done. }
  iMod "Hmask" as "_".
  iModIntro. iExists _. iFrame "HL".
  rep <-! liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold heap_identity; simpl; f_equal; congruence].
  (* The initial 48-byte capacity rules out every allocation failure, so unwrap
     is safe even when the supplied region fits exactly one smallest block. *)
  exfalso.
  destruct Halloc_failure_reason as [Halign | [Hlarge | (class & Hclass & _ & Hshort)]].
  - change (16 < 8)%nat in Halign. lia.
  - apply Nat2Z.inj_lt in Hlarge. change (264368 < 8)%Z in Hlarge. lia.
  - change (Some 0%nat = Some class) in Hclass. injection Hclass as <-.
    apply Hshort. exists 48. split; first done. simpl. lia.
Qed.
End proof.
