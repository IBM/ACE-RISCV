From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_size_class_of.

Set Default Proof Using "Type".
Local Opaque size_class_for.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_size_class_of_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_size_class_of_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_size_class_of_prelude.

  1: rep <-! <3000 liRStep.
  1: rep liRStep.
  1: rename select (_ !! _ = Some lt) into Hlt.
  1: change (replicate 13 (◁ int usize)%I !! Z.to_nat class = Some lt) in Hlt.
  1: apply lookup_replicate in Hlt; destruct Hlt as [-> Hindex].
  1: rename select (_ !! _ = Some r) into Hvalue.
  1: change ((PlaceIn <$> heap_size_classes) !! Z.to_nat class = Some r) in Hvalue.
  1: rewrite list_lookup_fmap in Hvalue; apply fmap_Some in Hvalue as (block_size & Hsize & Heq); subst r.
  1: liRStepUntil (@fold_list).
  1: fold (replicate 13 (◁ int usize)%I); rewrite list_insert_id; last by apply lookup_replicate.
  all: rep <-! <3000 liRStep.
  all: rep liRStep.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  - (* The first fitting entry determines both components of the result. *)
    opose proof* (size_class_for_first size _ _ Hsize) as Hfirst; [assumption | exact Hclasses_small |].
    rewrite Hfirst /=.
    rewrite (list_lookup_total_correct _ _ _ Hsize) Z2Nat.id; last lia.
    eexists. split; reflexivity.
  - (* Extend the strictly-too-small prefix by the entry just tested. *)
    destruct (decide (j = Z.to_nat class)) as [-> | Hne].
    + have -> : block_size0 = block_size by congruence. lia.
    + apply (Hclasses_small j); [lia | assumption].
  - (* The entire table has been tested. *)
    apply size_class_for_exhausted. intros j s Hj Hlookup.
    apply (Hclasses_small j); [change (j < 13)%nat in Hj; lia | exact Hlookup].
Qed.
End proof.
