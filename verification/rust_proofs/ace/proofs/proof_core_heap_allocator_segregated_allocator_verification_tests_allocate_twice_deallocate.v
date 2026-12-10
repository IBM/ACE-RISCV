From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_verification_tests_allocate_twice_deallocate.

Set Default Proof Using "Type".
Local Opaque size_class_for round_up_size.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_verification_tests_allocate_twice_deallocate_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_verification_tests_allocate_twice_deallocate_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_verification_tests_allocate_twice_deallocate_prelude.

  liRStepUntilTac (fun _ => lazymatch goal with
    | |- environments.envs_entails _ (typed_call _ _ _ _ _ ?callee _ _ _ _ _ _ _ _) =>
        lazymatch callee with context [core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_loc] => idtac end
    end).
  iRename select (own_range _ _ _) into "Hfirst".
  iEval (unfold own_range) in "Hfirst".
  apply_update updateable_strip_guards.
  liRStepUntil typed_stmt.
  liRStepUntilTac (fun _ => lazymatch goal with
    | |- environments.envs_entails _ (typed_call _ _ _ _ _ ?callee _ _ _ _ _ _ _ _) =>
        lazymatch callee with context [core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_loc] => idtac end
    end).
  iRename select (own_range _ _ _) into "Hsecond".
  iEval (unfold own_range) in "Hsecond".
  apply_update updateable_strip_guards.
  all: rep <-! liRStep.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold layout_wf, ly_align; simpl; apply Z.divide_1_l].
  all: try solve [unfold heap_identity; simpl; f_equal; congruence].
  all: congruence.
Qed.
End proof.
