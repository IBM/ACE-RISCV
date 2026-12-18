From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_size_classes.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_size_classes_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_size_classes_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_size_classes_prelude.

  1: rep <-! <3000 liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  all: try solve [rewrite MinInt_eq MaxInt_eq; done].
  rewrite /size_of_array_in_bytes /use_layout_alg' (syn_type_has_layout_int USize _ eq_refl) MaxInt_eq. done.
Qed.
End proof.
