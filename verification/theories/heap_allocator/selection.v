From refinedrust Require Import typing.
From ace.theories.heap_allocator Require Import size_class_heap.

Lemma size_class_for_first requested class size :
  heap_size_classes !! class = Some size → requested ≤ size →
  (∀ j s, (j < class)%nat → heap_size_classes !! j = Some s → s < requested) →
  size_class_for requested = Some class.
Proof.
  intros Hlookup Hfits Hprefix. rewrite /size_class_for.
  apply fmap_Some. exists (class, size). split; last done.
  apply list_find_Some. split_and!; [done | done |].
  intros j s Hj Hlt. specialize (Hprefix j s Hlt Hj). lia.
Qed.

Lemma size_class_for_exhausted requested :
  (∀ j s, (j < length heap_size_classes)%nat → heap_size_classes !! j = Some s → s < requested) →
  size_class_for requested = None.
Proof.
  intros Hprefix. rewrite /size_class_for fmap_None list_find_None Forall_forall.
  intros s [j Hj]%list_elem_of_lookup. specialize (Hprefix j s (lookup_lt_Some _ _ _ Hj) Hj). lia.
Qed.

Lemma size_class_for_lookup requested class :
  size_class_for requested = Some class →
  ∃ size, heap_size_classes !! class = Some size ∧ requested ≤ size.
Proof.
  rewrite /size_class_for.
  intros ([index size] & Hfind & Hindex)%fmap_Some.
  simpl in Hindex. subst index.
  apply list_find_Some in Hfind. naive_solver.
Qed.

Lemma size_class_for_bounded requested :
  requested ≤ 264368 →
  ∃ class size, size_class_for requested = Some class ∧
    heap_size_classes !! class = Some size ∧ requested ≤ size.
Proof.
  intros Hbound.
  destruct (size_class_for requested) as [class|] eqn:Hclass.
  - opose proof* (size_class_for_lookup requested class) as (size & Hsize & Hfits).
    { exact Hclass. }
    exists class, size. naive_solver.
  - rewrite /size_class_for fmap_None list_find_None in Hclass.
    have Hlargest : (264368 : Z) ∈ heap_size_classes.
    { rewrite /heap_size_classes. set_solver. }
    rewrite Forall_forall in Hclass. naive_solver.
Qed.

Lemma size_class_for_none requested :
  size_class_for requested = None ↔ 264368 < requested.
Proof.
  split.
  - intros Hnone. destruct (decide (requested ≤ 264368)) as [Hbound|Hbound]; last lia.
    opose proof* (size_class_for_bounded requested) as (class & size & Hclass & _).
    { exact Hbound. }
    congruence.
  - intros Hlarge. rewrite /size_class_for fmap_None list_find_None Forall_forall.
    intros size Hsize. rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
    repeat (destruct Hsize as [-> | Hsize]; first lia). done.
Qed.

Lemma round_up_size_lookup requested :
  Z.of_nat requested ≤ 264368 →
  ∃ class, size_class_for (Z.of_nat requested) = Some class ∧
    heap_size_classes !! class = Some (round_up_size requested) ∧
    Z.of_nat requested ≤ round_up_size requested.
Proof.
  intros Hbound.
  opose proof* (size_class_for_bounded (Z.of_nat requested)) as
    (class & size & Hclass & Hsize & Hfits).
  { exact Hbound. }
  rewrite /round_up_size Hclass /=.
  rewrite (list_lookup_total_correct _ _ _ Hsize).
  exists class. naive_solver.
Qed.

Lemma heap_size_class_aligned class size :
  heap_size_classes !! class = Some size →
  (heap_block_alignment | size).
Proof.
  intros Hsize. apply list_elem_of_lookup_2 in Hsize.
  rewrite /heap_size_classes !elem_of_cons elem_of_nil in Hsize.
  change (16 | size). apply Z.mod_divide; first lia.
  repeat (destruct Hsize as [-> | Hsize]; first reflexivity).
  done.
Qed.

Lemma bump_has_available_insufficient h class size :
  heap_size_classes !! class = Some size →
  h.(heap_end).(loc_a) - h.(heap_start).(loc_a) - h.(heap_unused) < size →
  ¬ bump_has_available h class.
Proof.
  intros Hsize Hshort (size' & Hsize' & Hfits).
  have Heq : size' = size by congruence.
  lia.
Qed.
