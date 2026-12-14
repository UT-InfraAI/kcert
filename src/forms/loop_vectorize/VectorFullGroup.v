(** * The complete generated group starts with executable index arithmetic.
    A successful pure header initializes actual source lane origins.
    Partial header states and transport states share one progress invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl prefix.PurePrefix vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress VectorGroupInitialization VectorGroupHeader.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_full_group_progress_initialized : forall width parameters values induction body bound fresh local_ids
    group element four constants divisors index iw context expanded erased final merged,
  vector_expanded_lane_template bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction)
    element divisors [] [] (repeat body width) expanded erased final ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values merged ->
  merged group=Some (ScalarBinding (Bits Index index)) -> merged four=Some (ScalarBinding (Bits Index (Z.of_nat width))) ->
  vector_constant_bindings constants 0 merged -> vector_divisor_bindings divisors merged -> (Nat.modulo width 4=0)%nat ->
  (width<=List.length constants)%nat -> (0<width)%nat ->
  Z.of_nat width<scalar_half iw Index -> 0<=index -> Z.of_nat width*index+Z.of_nat width<=scalar_half iw Index ->
  vector_group_progress parameters values induction body (vector_lane_indices width (Z.of_nat width*index))
    bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) element (Z.of_nat width*index) iw context
    (vector_prefix_region (vector_group_header_prefix group element four constants
      (vector_canonical_induction width bound fresh local_ids induction)) expanded) merged.
Proof.
  intros width parameters values induction body bound fresh local_ids group element four constants divisors index iw context expanded erased final merged
    Htemplate Hfresh Hcontext Hfree Hparameters Bgroup Bfour Bconstants Bdivisors Hquad Hlength Hpositive Hsmall Hindex Hlast.
  pose proof (vector_canonical_induction_length width bound fresh local_ids induction) as Hwidth.
  eapply VectorGroupProgressPure.
  - unfold vector_group_header_prefix,vector_lane_sum_prefix;constructor;[reflexivity|].
    apply Forall_forall;intros instruction Hin;apply in_map_iff in Hin as [pair [<- _]];reflexivity.
  - intros after Eheader.
    eapply vector_group_progress_initialized;
      [exact Htemplate|exact Hfresh|exact Hcontext|exact Hfree| | |
       eapply vector_divisor_bindings_preserved;[eapply pure_prefix_preserves_existing;exact Eheader|exact Bdivisors]|
       apply vector_width_quad_index;exact Hquad|nia|lia].
    + eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Eheader|exact Hparameters].
    + pose proof (vector_group_header_values iw context group element four constants
        (vector_canonical_induction width bound fresh local_ids induction) index merged after Hcontext Bgroup
        ltac:(rewrite Hwidth;exact Bfour) Bconstants ltac:(rewrite Hwidth;exact Hlength) ltac:(rewrite Hwidth;exact Hpositive)
        ltac:(rewrite Hwidth;exact Hsmall) Hindex ltac:(rewrite Hwidth;exact Hlast) Eheader) as H.
      rewrite Hwidth in H;exact H.
Qed.
