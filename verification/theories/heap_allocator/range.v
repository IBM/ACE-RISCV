From refinedrust Require Import typing.

Set Default Proof Using "Type".

Section range.
  Context `{!typeGS Σ}.

  Lemma heap_bytes_into_range π l v n :
    length v = n →
    Z.of_nat n ≤ MaxInt isize →
    l ↦ v -∗
    l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout n 0)).
  Proof.
    iIntros (Hlen Hbound) "Hmem".
    have Hlayout : syn_type_has_layout (LiteralSynType (Layout n 0)) (Layout n 0).
    { apply syn_type_has_layout_literal.
      - done.
      - unfold layout_wf, ly_align. simpl. apply Z.divide_1_l.
      - done.
      - done. }
    iPoseProof (heap_pointsto_loc_in_bounds with "Hmem") as "#Hbounds".
    rewrite ltype_own_ofty_unfold /lty_of_ty_own.
    iExists (Layout n 0).
    iSplitR; first (iPureIntro; by apply syn_type_has_layout_untyped).
    iSplitR; first (iPureIntro; unfold has_layout_loc, aligned_to, ly_align; simpl; apply Z.divide_1_l).
    iSplitR; first done.
    iSplitR; first by rewrite Hlen.
    iExists (). iSplitR; first done.
    iModIntro. iExists v. iFrame "Hmem".
    rewrite uninit_own_spec. iSplitR; first done.
    iExists (Layout n 0). iSplitR; done.
  Qed.

  (** The suffix may be empty: exact-fit allocations retain zero-sized storage. *)
  Lemma heap_range_split π l n k :
    (k ≤ n)%nat →
    l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout n 0))
    ={lftE}=∗
    l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout k 0)) ∗
    (l +ₗ Z.of_nat k) ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout (n - k) 0)).
  Proof.
    iIntros (Hsplit) "Hrange".
    iEval (rewrite ltype_own_ofty_unfold /lty_of_ty_own) in "Hrange".
    iDestruct "Hrange" as (ly) "(%Hlayout & _ & _ & _ & %r & <- & Hrange)".
    apply syn_type_has_layout_untyped_inv in Hlayout.
    apply syn_type_has_layout_literal_inv in Hlayout as (-> & _ & Hbound & _).
    iMod "Hrange" as (v) "(Hmem & Hv)".
    iEval (rewrite uninit_own_spec) in "Hv".
    iDestruct "Hv" as "(_ & %ly & %Hlayout & %Hlen)".
    apply syn_type_has_layout_literal_inv in Hlayout as (-> & _).
    change (length v = n) in Hlen.
    have Htake : length (take k v) = k by rewrite length_take Hlen; lia.
    have Hdrop : length (drop k v) = (n - k)%nat by rewrite length_drop Hlen.
    iAssert (l ↦ (take k v ++ drop k v))%I with "[Hmem]" as "Hparts".
    { by rewrite take_drop. }
    iEval (rewrite heap_pointsto_app Htake) in "Hparts".
    iDestruct "Hparts" as "[Hprefix Hsuffix]".
    iModIntro. iSplitL "Hprefix".
    - iApply (heap_bytes_into_range with "Hprefix"); [done | simpl in Hbound; lia].
    - iApply (heap_bytes_into_range with "Hsuffix"); [done | simpl in Hbound; lia].
  Qed.

  (** Forget an initialized word and recover the allocation, including padding. *)
  Lemma heap_word_into_range π l z n :
    (ly_size usize ≤ n)%nat →
    Z.of_nat n ≤ MaxInt isize →
    l ◁ₗ[π, Owned] #z @ ◁ int usize -∗
    (l +ₗ Z.of_nat (ly_size usize)) ◁ₗ[π, Owned] #() @
      ◁ uninit (LiteralSynType (Layout (n - ly_size usize) 0))
    ={lftE}=∗
    l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout n 0)).
  Proof.
    iIntros (Hsize Hbound) "Hword Hpadding".
    iEval (rewrite ltype_own_ofty_unfold /lty_of_ty_own) in "Hword Hpadding".
    iDestruct "Hword" as (word_ly) "(%Hword_layout & _ & _ & _ & %word & <- & Hword)".
    apply syn_type_has_layout_int_inv in Hword_layout as ->.
    iDestruct "Hpadding" as (padding_ly) "(%Hpadding_layout & _ & _ & _ & %padding & <- & Hpadding)".
    apply syn_type_has_layout_untyped_inv in Hpadding_layout.
    apply syn_type_has_layout_literal_inv in Hpadding_layout as (-> & _).
    iMod "Hword" as (v1) "(Hmem1 & Hv1)".
    iMod "Hpadding" as (v2) "(Hmem2 & Hv2)".
    iPoseProof (ty_own_val_has_layout with "Hv1") as "%Hlen1";
      first by apply syn_type_has_layout_int.
    iEval (rewrite uninit_own_spec) in "Hv2".
    iDestruct "Hv2" as "(_ & %ly & %Hlayout & %Hlen2)".
    apply syn_type_has_layout_literal_inv in Hlayout as (-> & _).
    iAssert (l ↦ (v1 ++ v2))%I with "[Hmem1 Hmem2]" as "Hmem".
    { rewrite heap_pointsto_app Hlen1. iFrame. }
    iModIntro. iApply (heap_bytes_into_range with "Hmem"); last done.
    rewrite length_app. unfold has_layout_val in *. simpl in *. lia.
  Qed.

  (** Forget the intrusive link and reunite its storage with the block payload. *)
  Lemma heap_node_into_range π l next size :
    Z.of_nat (ly_size void*) ≤ size →
    size ≤ MaxInt isize →
    l ◁ₗ[π, Owned] #next @ ◁ alias_ptr_t -∗
    (l +ₗ Z.of_nat (ly_size void*)) ◁ₗ[π, Owned] #() @
      ◁ uninit (LiteralSynType (Layout (Z.to_nat (size - Z.of_nat (ly_size void*))) 0))
    ={lftE}=∗
    l ◁ₗ[π, Owned] #() @ ◁ uninit (LiteralSynType (Layout (Z.to_nat size) 0)).
  Proof.
    iIntros (Hsize Hbound) "Hword Hpayload".
    rewrite !ltype_own_ofty_unfold /lty_of_ty_own.
    iDestruct "Hword" as (word_ly) "(%Hword_layout & _ & _ & _ & %word & <- & Hword)".
    apply syn_type_has_layout_ptr_inv in Hword_layout as ->.
    iDestruct "Hpayload" as (payload_ly) "(%Hpayload_layout & _ & _ & _ & %payload & <- & Hpayload)".
    apply syn_type_has_layout_untyped_inv in Hpayload_layout.
    apply syn_type_has_layout_literal_inv in Hpayload_layout as (-> & _).
    iMod "Hword" as (v1) "(Hmem1 & Hv1)".
    iMod "Hpayload" as (v2) "(Hmem2 & Hv2)".
    iPoseProof (ty_own_val_has_layout with "Hv1") as "%Hlen1"; first by apply syn_type_has_layout_ptr.
    iEval (rewrite uninit_own_spec) in "Hv2".
    iDestruct "Hv2" as "(_ & %ly & %Hlayout & %Hlen2)".
    apply syn_type_has_layout_literal_inv in Hlayout as (-> & _).
    have Hlen : length (v1 ++ v2) = Z.to_nat size.
    { rewrite length_app. unfold has_layout_val in *. simpl in *. lia. }
    iAssert (l ↦ (v1 ++ v2))%I with "[Hmem1 Hmem2]" as "Hmem".
    { rewrite heap_pointsto_app. iFrame "Hmem1".
      rewrite Hlen1. done. }
    have Hlayout : syn_type_has_layout (LiteralSynType (Layout (Z.to_nat size) 0))
        (Layout (Z.to_nat size) 0).
    { apply syn_type_has_layout_literal.
      - done.
      - unfold layout_wf, ly_align. simpl. apply Z.divide_1_l.
      - simpl. lia.
      - done. }
    iPoseProof (heap_pointsto_loc_in_bounds with "Hmem") as "#Hbounds".
    iModIntro. iExists (Layout (Z.to_nat size) 0).
    iSplitR; first (iPureIntro; by apply syn_type_has_layout_untyped).
    iSplitR; first (iPureIntro; unfold has_layout_loc, aligned_to, ly_align; simpl; apply Z.divide_1_l).
    iSplitR; first done.
    iSplitR; first by rewrite Hlen.
    iExists (). iSplitR; first done.
    iModIntro. iExists (v1 ++ v2). iFrame "Hmem".
    rewrite uninit_own_spec. iSplitR; first done.
    iExists (Layout (Z.to_nat size) 0). iSplitR; done.
  Qed.
End range.
