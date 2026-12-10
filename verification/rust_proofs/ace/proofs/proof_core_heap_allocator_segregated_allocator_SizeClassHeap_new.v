From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From lithium Require Import hooks.
From sm.ace.generated Require Import generated_code_ace generated_specs_ace generated_template_core_heap_allocator_segregated_allocator_SizeClassHeap_new.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma core_heap_allocator_segregated_allocator_SizeClassHeap_new_proof (π : thread_id) :
  core_heap_allocator_segregated_allocator_SizeClassHeap_new_lemma π.
Proof.
  core_heap_allocator_segregated_allocator_SizeClassHeap_new_prelude.

  liRStepUntil typed_stmt.

  (* Owned storage starts within the non-null allocation range. *)
  iRename select (start ◁ₗ[_, _] _ @ _)%I into "Hstorage".
  iDestruct (ltype_own_has_layout with "Hstorage") as (storage_ly)
    "#(%Hstorage_layout & %Hstorage_aligned)".
  iPoseProof (ltype_own_loc_in_bounds with "Hstorage") as "#Hstorage_bounds";
    first exact Hstorage_layout.
  iDestruct (loc_in_bounds_ptr_in_range with "Hstorage_bounds") as %Hstorage_range.
  assert (Hstart_positive : (0 < start.(loc_a))%Z).
  { unfold min_alloc_start in Hstorage_range; lia. }
  iClear "Hstorage_bounds".
  clear Hstorage_layout Hstorage_aligned Hstorage_range storage_ly.

  apply_update (add_updateable_fupd _).
  iIntros "#CTX #HE HL".
  iMod heap_bump_alloc as (heap_γ) "Hauth".
  iModIntro. iExists _. iFrame "HL".

  Local Ltac liExist_hook A protect ::=
    lazymatch A with
    | prod_vec _ 0 => exists nil_tt
    | list (list loc) => exists (replicate (length heap_size_classes) ([] : list loc))
    end.

  1: rep <-! <1500 liRStep.
  1: rep liRStep.
  liInst Hevar_x heap_γ.
  liShow.
  iApply prove_with_subtype_default.
  iSplitL "Hauth"; first iExact "Hauth".
  1: rep <-! <300 liRStep.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve.
  all: try solve [unfold heap_no_block; rewrite ?MinInt_eq ?MaxInt_eq; reflexivity].
  all: try solve [rewrite ?MinInt_eq ?MaxInt_eq; done].
  all: try solve [unfold layout_wf, ly_align; simpl; apply Z.divide_1_l].
  Unshelve.
Qed.
End proof.
