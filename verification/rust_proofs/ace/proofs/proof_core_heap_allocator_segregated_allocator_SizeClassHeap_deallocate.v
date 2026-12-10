From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import range selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate.

Set Default Proof Using "Type".
Local Opaque size_class_for round_up_size.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_deallocate_prelude.

  liRStepUntil typed_stmt.
  liShow.
  iRename select (heap_freeable _ _ _) into "Hfree".
  iDestruct "Hfree" as "#Hfree".
  iDestruct (heap_freeable_size with "Hfree") as %Hsize.
  iPoseProof "Hfree" as "Hfree_copy".
  iEval (unfold heap_freeable) in "Hfree_copy".
  iDestruct "Hfree_copy" as (bump) "(#Hbump & %Hfree_bounds)".
  destruct Hfree_bounds as (_ & Hlower & Hupper & Haligned).
  opose proof* (round_up_size_lookup (layout_sz layout)) as (class & Hclass & Hlookup & Hfits).
  { exact Hsize. }
  have Hclass_bound := lookup_lt_Some _ _ _ Hlookup.
  have Hpositive := heap_size_class_positive _ _ Hlookup.
  have [Hword_size Hsize_max] := heap_size_class_storage_bounds _ _ Hlookup.
  liShow.
  iRename select (pointer ◁ₗ[π, Owned] _ @ _)%I into "Hblock".
  apply_update (add_updateable_fupd _).
  iIntros "#CTX #HE HL".
  iMod (fupd_mask_subseteq lftE) as "Hmask"; first solve_ndisj.
  iMod (heap_range_split _ _ _ (ly_size void*) with "Hblock") as "[Hslot Hpayload]"; first lia.
  iMod "Hmask" as "_".
  have Hpayload_size :
      (Z.to_nat (round_up_size (layout_sz layout)) - ly_size void*)%nat =
      Z.to_nat (round_up_size (layout_sz layout) - Z.of_nat (ly_size void*)) by lia.
  iEval (rewrite Hpayload_size) in "Hpayload".
  iModIntro. iExists _. iFrame "HL".
  rep <-! liRStep.
  all: try solve [exfalso; congruence].
  match type of Hlookup with heap_size_classes !! ?index = _ => rename index into class end.
  rep liRStep.
  match goal with Hlt : _ !! ?index = Some lt |- _ =>
    change (replicate 13 (◁ alias_ptr_t)%I !! index = Some lt) in Hlt;
    apply lookup_replicate in Hlt; destruct Hlt as [-> _]
  end.
  liRStepUntil (@fold_list).
  liShow.
  iRename select (heap_bump_auth _ _) into "Hauth".
  iDestruct (heap_freeable_bounds with "Hauth Hfree") as
    %(_ & Hlbound & Hubound & _); first lia.
  rename select (heap_heads self = heap_list_head <$> lists) into Hheads.
  rename select (heap_heads self !! class = Some _) into Hhead.
  have Hnodes := Hhead.
  rewrite Hheads list_lookup_fmap in Hnodes.
  apply fmap_Some in Hnodes as (nodes & Hnodes & Hlist_head).
  iRename select ([∗ list] _; _ ∈ heap_size_classes; lists, _)%I into "Hlists".
  iRename select (pointer ◁ₗ[π, Owned] _ @ _)%I into "Hword".
  iEval (rewrite Hlist_head) in "Hword".
  iDestruct (big_sepL2_insert_acc with "Hlists") as "[Htail Hclose]";
    [exact Hlookup | exact Hnodes |].
  iAcquireCredits as "Hword_guard".
  iAcquireCredits as "Hpayload_guard".
  iAssert (own_free_list π (heap_start self) (heap_unused self)
      (round_up_size (layout_sz layout)) (pointer :: nodes))%I
      with "[Hword Hpayload Htail Hword_guard Hpayload_guard]" as "Hlist".
  { simpl. iSplitR.
    { iPureIntro. split; first exact Hlbound. split; first exact Hubound.
      exact Haligned. }
    iSplitL "Hword Hword_guard".
    { iApply guarded_intro. iFrame. }
    iSplitL "Hpayload Hpayload_guard".
    { unfold own_range. iApply guarded_intro. iFrame. }
    iExact "Htail". }
  iSpecialize ("Hclose" $! (round_up_size (layout_sz layout)) (pointer :: nodes) with "Hlist").
  iEval (rewrite list_insert_id; last exact Hlookup) in "Hclose".
  fold (replicate 13 (◁ alias_ptr_t)%I).
  have Htypes : <[class := (◁ alias_ptr_t)%I]>
      (replicate 13 (◁ alias_ptr_t)%I) = replicate 13 (◁ alias_ptr_t)%I.
  { apply list_insert_id, lookup_replicate. split; [done | lia]. }
  rewrite ?Nat2Z.id Htypes.
  repeat (tryif (let x := constr:(Hevar_rf) in idtac) then fail else liRStep).
  liInst Hevar_rf (mk_size_class_heap (heap_start self) (heap_end self)
    (heap_unused self) (<[class := pointer]> (heap_heads self)) (heap_name self)).
  rep liRStep.
  liInst Hevar_lists (<[class := pointer :: nodes]> lists).
  rep liRStep.

  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold layout_wf, ly_align; simpl; apply Z.divide_1_l].
  all: try solve [rewrite MaxInt_eq; done].
  all: try solve [rewrite Hclass; reflexivity].
  all: try solve [rewrite list_fmap_insert /= -Hheads;
    rewrite list_subequiv_insert_in_r; [reflexivity | by left]].
  all: try solve [rewrite list_lookup_fmap list_lookup_insert_eq;
    [reflexivity | eapply lookup_lt_Some; exact Hnodes]].
  all: try solve [change (8 | loc_a pointer);
    eapply Z.divide_trans with 16; [exists 2; done | exact Haligned]].
  all: try solve [unfold Z.divide; eexists; eassumption].
  all: try solve [exists pointer; split; last reflexivity;
    apply list_lookup_insert_eq; lia].
  all: try solve [exists (pointer :: nodes); split; last reflexivity;
    apply list_lookup_insert_eq; eapply lookup_lt_Some; exact Hnodes].
Qed.
End proof.
