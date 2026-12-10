From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From ace.theories.heap_allocator Require Import selection.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_allocate.

Set Default Proof Using "Type".

Lemma heap_block_layout_aligned p layout :
  (layout_alignment_nat layout ≤ 16)%nat →
  p `aligned_to` 16 → p `aligned_to` layout_alignment_nat layout.
Proof.
  rewrite /layout_alignment_nat /alignment_to_align_nat /aligned_to.
  set (n := alignment_to_align_log2 (layout_alignment layout)).
  intros Hle Haligned.
  have Hn : (n ≤ 4)%nat.
  { apply (Nat.pow_le_mono_r_iff 2 n 4) in Hle; [exact Hle | lia]. }
  eapply Z.divide_trans; last exact Haligned.
  destruct n as [|[|[|[|[|n]]]]]; try lia.
  all: apply Z.mod_divide; [lia | reflexivity].
Qed.

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_allocate_prelude.

  destruct (size_class_for (Z.of_nat (layout_sz layout))) as [class|] eqn:Hclass.
  { opose proof* (size_class_for_lookup _ _ Hclass) as (block_size & Hsize & Hfits).
    have Hclass_bound := lookup_lt_Some _ _ _ Hsize.
    have Hpositive := heap_size_class_positive _ _ Hsize.
    have Haligned := heap_size_class_aligned _ _ Hsize.
    rep <-! liRStep.
    all: match goal with Hselection : context [_ <$> size_class_for _] |- _ =>
      rewrite Hclass /= (list_lookup_total_correct _ _ _ Hsize) in Hselection end.
    all: simplify_eq.
    all: liShow.
    all: rewrite Hclass.
    all: rep <-! liRStep.
    { rep liRStep. liShow.
      have Hround_eq : round_up_size (layout_sz layout) = n * heap_block_alignment.
      { rewrite /round_up_size Hclass /= (list_lookup_total_correct _ _ _ Hsize). done. }
      have Hmax : Z.of_nat (layout_sz layout) ≤ 264368.
      { apply Z.le_ngt. intro Hlarge.
        have Hnone := proj2 (size_class_for_none _) Hlarge. congruence. }
      iRename select (heap_bump_lb _ _) into "Hlb".
      iAssert (heap_freeable (heap_identity self) r'0 (layout_sz layout)) with "[Hlb]" as "Hfree".
      { iApply (heap_freeable_intro (heap_identity self) with "Hlb");
          simpl; rewrite ?Hround_eq; try done; congruence || lia. }
      rep <-! liRStep.
    }
    rep <-! liRStep.
    liShow.
    iRename select (if_iSome _ _) into "Hbump".
    have Htable := list_lookup_total_correct _ _ _ Hsize.
    iEval (rewrite Htable) in "Hbump".
    rewrite Htable in Hfailure.
    match type of Hfailure with if_None ?ret _ => destruct ret as [p|] end.
    { iEval (rewrite /if_iSome) in "Hbump".
      iDestruct "Hbump" as "(%Hp & %Hunused & %Hfits_bump & %Hpalign & %Hlower & %Hupper & Hstorage & Hlb)".
      have Hround_eq : round_up_size (layout_sz layout) = block_size.
      { rewrite /round_up_size Hclass /= (list_lookup_total_correct _ _ _ Hsize). done. }
      have Hmax : Z.of_nat (layout_sz layout) ≤ 264368.
      { apply Z.le_ngt. intro Hlarge.
        have Hnone := proj2 (size_class_for_none _) Hlarge. congruence. }
      iAssert (heap_freeable (heap_identity self) p (layout_sz layout)) with "[Hlb]" as "Hfree".
      { iApply (heap_freeable_intro (heap_identity self) with "Hlb"); simpl; rewrite ?Hround_eq;
           try done; congruence || lia. }
      have Hrequested : p `aligned_to` layout_alignment_nat layout.
      { apply heap_block_layout_aligned; [lia | exact Hpalign]. }
      iEval (unfold own_range) in "Hstorage".
      iRevert "Hstorage".
      rep <-! liRStep.
      apply_update updateable_strip_guards.
      rep <-! liRStep.
    }
    iClear "Hbump".
    simpl in Hfailure. destruct Hfailure as [-> Hshort].
    have Hno_space := bump_has_available_insufficient _ _ _ Hsize Hshort.
    rep <-! liRStep.
  }
  have Htoo_large : 264368 < Z.of_nat (layout_sz layout).
  { by apply size_class_for_none. }
  1: rep <-! <1000 liRStep.
  all: rep <-! <1000 liRStep.
  all: rep <-! <1000 liRStep.
  all: match goal with Hselection : context [_ <$> size_class_for _] |- _ =>
    rewrite Hclass /= in Hselection end.
  all: simplify_eq.
  all: liShow.
  all: rewrite Hclass.
  all: rep <-! liRStep.
  all: rep liRStep; liExplain.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  all: try solve [rewrite (list_lookup_total_correct _ _ _ Hsize); assumption].
  all: try solve [apply heap_block_layout_aligned; [lia | assumption]].
  all: try solve [rewrite MinInt_eq MaxInt_eq; done].
  all: try solve [left; apply Nat2Z.inj_lt; exact Htoo_large].
  all: unfold layout_wf, ly_align; simpl; apply Z.divide_1_l.
Qed.
End proof.
