From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip.

Set Default Proof Using "Type".
Local Opaque size_class_for round_up_size.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_verification_tests_allocate_deallocate_roundtrip_prelude.

  liRStepUntilTac (fun _ => lazymatch goal with
    | |- environments.envs_entails _ (typed_call _ _ _ _ _ ?callee _ _ _ _ _ _ _ _) =>
        lazymatch callee with context [core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_loc] => idtac end
    end).
  iRename select (own_range _ _ _) into "Hblock".
  iEval (unfold own_range) in "Hblock".
  apply_update updateable_strip_guards.
  all: rep <-! liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold layout_wf, ly_align; simpl; apply Z.divide_1_l].
  all: try solve [unfold heap_identity; simpl; f_equal; congruence].
Qed.
End proof.
