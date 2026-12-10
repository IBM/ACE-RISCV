From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_block_at.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_block_at_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_block_at_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_block_at_prelude.

  rep <-! liRStep.
  all: rep liRStep.

  Unshelve. all: sidecond_solver.
  Unshelve. all: try (case_bool_decide; naive_solver lia).
  Unshelve.
Qed.
End proof.
