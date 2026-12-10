From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import range.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_pop_free_block.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_pop_free_block_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_pop_free_block_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_pop_free_block_prelude.

  rep <-! liRStep.
  rep liRStep.
  rename select (_ !! Z.to_nat class = Some lt) into Hlt.
  change (replicate 13 (◁ alias_ptr_t)%I !! Z.to_nat class = Some lt) in Hlt.
  apply lookup_replicate in Hlt.
  destruct Hlt as [-> _].
  rename select (heap_heads self = heap_list_head <$> lists) into Hheads.
  rename select (heap_heads self !! Z.to_nat class = Some _) into Hhead.
  opose proof* (lookup_lt_is_Some_2 heap_size_classes (Z.to_nat class)) as [block_size Hsize].
  { simpl. lia. }
  have Hsize_positive := heap_size_class_positive _ _ Hsize.
  have [Hsize_word Hsize_max] := heap_size_class_storage_bounds _ _ Hsize.
  have Hlist_head := Hhead.
  rewrite Hheads list_lookup_fmap in Hlist_head.
  apply fmap_Some in Hlist_head as (nodes & Hnodes & Hlist_head).
  liShow.
  iRename select ([∗ list] _; _ ∈ heap_size_classes; lists, _)%I into "Hlists".
  iAssert (⌜heap_list_head nodes ≠ heap_no_block →
      (heap_start self).(loc_a) ≤ (heap_list_head nodes).(loc_a) ∧
      (heap_list_head nodes).(loc_a) + block_size ≤ (heap_start self).(loc_a) + heap_unused self ∧
      (heap_block_alignment | (heap_list_head nodes).(loc_a))⌝)%I with "[Hlists]" as "#%Hhead_bounds".
  { iDestruct (big_sepL2_lookup with "Hlists") as "Hlist"; [exact Hsize | exact Hnodes |].
    iApply (own_free_list_head_bounds with "Hlist"). }
  iAssert (⌜(heap_list_head nodes).(loc_a) = 0 ↔ nodes = []⌝)%I with "[Hlists]" as "#%Hnull".
  { iDestruct (big_sepL2_lookup with "Hlists") as "Hlist"; [exact Hsize | exact Hnodes |].
    iApply (own_free_list_head_null with "Hlist"). lia. }
  rewrite -Hlist_head in Hhead_bounds Hnull.
  rep <-! liRStep.

  { liRStepUntil (@fold_list).
    (* Reading an element leaves its type unchanged. Normalize that override
       before folding the array, without splitting on the symbolic index. *)
    fold (replicate 13 (◁ alias_ptr_t)%I).
    rewrite list_insert_id; last (apply lookup_replicate; split; [done | lia]).
    rep liRStep.
    liInst Hevar_lists lists.
    rep <-! liRStep.
  }
  destruct nodes as [|p tail].
  { exfalso. have Hzero := proj2 Hnull eq_refl. naive_solver. }
  change (x' = p) in Hlist_head. subst x'.
  liShow.
  iDestruct (big_sepL2_insert_acc with "Hlists") as "[Hnode Hclose]";
    [exact Hsize | exact Hnodes |].
  iDestruct "Hnode" as "(%Hnode_bounds & Hword & Hpayload & Htail)".
  iRename select (heap_bump_auth _ _) into "Hauth".
  iDestruct (heap_bump_get_lb with "Hauth") as "#Hbump".
  have Hblock_aligned : p `aligned_to` 16.
  { change (heap_block_alignment | p.(loc_a)). naive_solver. }
  iSpecialize ("Hclose" $! block_size tail with "Htail").
  iEval (rewrite list_insert_id; last exact Hsize) in "Hclose".
  iEval (unfold own_range) in "Hpayload".
  iRevert "Hword Hpayload".
  rep <-! liRStep.
  apply_update updateable_strip_guards.
  (* The read returns ownership of the initialized link. Reassemble the block
     before executing the head update and closing the heap invariant. *)
  liRStepUntil typed_stmt.
  liShow.
  iRename select (p ◁ₗ[π, Owned] _ @ ◁ alias_ptr_t)%I into "Hword".
  iRename select ((p +ₗ _) ◁ₗ[π, Owned] _ @ _)%I into "Hpayload".
  apply_update (add_updateable_fupd _).
  iIntros "#CTX #HE HL".
  iMod (fupd_mask_subseteq lftE) as "Hmask"; first solve_ndisj.
  iMod (heap_node_into_range with "Hword Hpayload") as "Hblock";
    [exact Hsize_word | exact Hsize_max |].
  iMod "Hmask" as "_".
  iModIntro. iExists _. iFrame "HL".
  liRStepUntil (@fold_list).
  fold (replicate 13 (◁ alias_ptr_t)%I).
  have Htypes : <[Z.to_nat class := (◁ alias_ptr_t)%I]>
      (replicate 13 (◁ alias_ptr_t)%I) = replicate 13 (◁ alias_ptr_t)%I.
  { apply list_insert_id, lookup_replicate. split; [done | lia]. }
  rewrite Htypes.
  (* Choose the post-state before projection unification guesses [self]. *)
  repeat (tryif (let x := constr:(Hevar_rf) in idtac) then fail else liRStep).
  liInst Hevar_rf (mk_size_class_heap (heap_start self) (heap_end self)
    (heap_unused self) (<[Z.to_nat class := heap_list_head tail]> (heap_heads self)) (heap_name self)).
  rep liRStep.
  liInst Hevar_lists (<[Z.to_nat class := tail]> lists).
  rep liRStep.

  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [rewrite MinInt_eq MaxInt_eq; done].
  all: try solve [unfold Z.divide; eexists; eassumption].
  all: try solve [unfold free_list_empty; rewrite Hhead; f_equal;
    match goal with Hzero : loc_a _ = 0 |- _ =>
      apply Hnull in Hzero; subst nodes; reflexivity end].
  all: try solve [rewrite list_fmap_insert -Hheads;
    rewrite list_subequiv_insert_in_r; [reflexivity | by left]].
  all: try solve [exists tail; split; last done;
    apply list_lookup_insert_eq; eapply lookup_lt_Some; exact Hnodes].
  exists (heap_list_head tail). split; last reflexivity.
  apply list_lookup_insert_eq. lia.
Qed.
End proof.
