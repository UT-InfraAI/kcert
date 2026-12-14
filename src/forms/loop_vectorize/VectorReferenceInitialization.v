(** * The actual group header establishes source-reference lane environments.
    Fresh generated identifiers preserve original free dependencies.
    Original scalar locals stay absent until their lane computes them. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import prefix.PurePrefix vector.VectorScalarRenaming vector.VectorMacroProjection.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal VectorGroupHeader VectorGroupInitialization VectorRuntimeGroup.
Import ListNotations.

Theorem vector_group_header_reference_parent : forall dependency_bound bound fresh width local_ids induction group element four constants
    iw context parent before after,
  (dependency_bound<=bound<=fresh)%nat -> (dependency_bound<=element<fresh)%nat -> (induction<bound)%nat -> In induction local_ids ->
  (forall id,(id<dependency_bound)%nat -> ~In id local_ids -> parent id=before id) ->
  (forall id,(id<dependency_bound)%nat -> In id local_ids -> id<>induction -> parent id=None) ->
  vector_environment_bounded fresh before ->
  eval_pure_prefix iw context (vector_group_header_prefix group element four constants
    (vector_canonical_induction width bound fresh local_ids induction)) before=Returned after ->
  vector_reference_parent_relation dependency_bound bound fresh width local_ids induction parent after.
Proof.
  intros dependency_bound bound fresh width local_ids induction group element four constants iw context parent before after
    [Hdependency Hfresh] [Helement Hsmall] Hinduction Hlocal Hfree Hparent Hscope E.
  assert (Hresults:forall id,In id (flat_map instruction_result_ids (vector_group_header_prefix group element four constants
    (vector_canonical_induction width bound fresh local_ids induction))) ->
    id=element \/ exists lane,(lane<width)%nat /\ id=vector_lane_rename bound fresh lane local_ids induction).
  { intros id Hin;destruct (vector_group_header_results _ _ _ _ _ _ Hin) as [->|Hcanonical];[left;reflexivity|right].
    unfold vector_canonical_induction in Hcanonical;apply in_map_iff in Hcanonical as [lane [Elane Hlane]].
    apply in_seq in Hlane;exists lane;split;[lia|congruence]. }
  split.
  - intros id Hid Houtside;erewrite (vector_pure_scalar_prefix_scope
      (vector_group_header_prefix group element four constants (vector_canonical_induction width bound fresh local_ids induction))
      iw context before after id).
    + apply Hfree;assumption.
    + intros Hin;destruct (Hresults _ Hin) as [->|[lane [Hlane ->]]];[lia|].
      pose proof (vector_lane_name_above_source bound fresh lane local_ids induction Hfresh Hlocal);lia.
    + exact E.
  - split;[exact Hparent|].
    intros lane id Hlane Hid Hin Hneq.
    erewrite (vector_pure_scalar_prefix_scope
      (vector_group_header_prefix group element four constants (vector_canonical_induction width bound fresh local_ids induction))
      iw context before after (vector_lane_rename bound fresh lane local_ids id)).
    + apply Hscope;rewrite vector_lane_rename_local by exact Hin;lia.
    + intros Hinresult;destruct (Hresults _ Hinresult) as [Eelement|[other [Hother Eother]]].
      * rewrite vector_lane_rename_local in Eelement by exact Hin;lia.
      * destruct (Nat.eq_dec lane other) as [->|Hdifferent].
        -- apply Hneq;apply (vector_lane_rename_injective bound fresh other local_ids Hfresh);[lia|exact Hinduction|exact Eother].
        -- apply (vector_lane_names_disjoint bound fresh lane other local_ids id induction Hfresh ltac:(lia) Hinduction Hin Hlocal Hdifferent);exact Eother.
    + exact E.
Qed.
