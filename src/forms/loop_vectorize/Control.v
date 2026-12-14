(** * Internal progress facts for the actual group and scalar tail loops.
    Group states retain all source lane origins and exact computed indices.
    Tail states retain the original scalar induction binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep VectorTransport.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl prefix.PurePrefix execution.SequentialIterationControl collective.SequentialIterationProgress vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress VectorGroupInitialization VectorGroupHeader VectorFullGroup.
Import ListNotations.
Open Scope Z_scope.

Definition vector_two_loop_progress width parameters values induction body bound fresh local_ids group element iw context
    (loop:sequential_iteration_loop) index region env :=
  if Nat.eqb (sequential_loop_induction loop) group then
    0<=index /\ Z.of_nat width*index+Z.of_nat width<=scalar_half iw Index /\
    vector_group_progress parameters values induction body (vector_lane_indices width (Z.of_nat width*index))
      bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) element (Z.of_nat width*index) iw context region env
  else iteration_environment parameters values induction index env.

Theorem vector_two_loop_progress_preserved : forall width parameters values induction body bound fresh local_ids group element iw cfg context
    group_loop tail_loop footprints,
  sequential_loop_induction group_loop=group -> sequential_loop_induction tail_loop=induction -> induction<>group ->
  sequential_loop_body tail_loop=body -> region_iteration_footprints parameters induction body=Some footprints ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt ->
  sequential_progress_preserved iw cfg context [group_loop;tail_loop]
    (vector_two_loop_progress width parameters values induction body bound fresh local_ids group element iw context).
Proof.
  intros width parameters values induction body bound fresh local_ids group element iw cfg context group_loop tail_loop footprints
    Egroup Etail Hdifferent Ebody Efoot Hfresh Hcontext loop index instruction following env memory after final Hin Hmember Hprogress Eactual.
  cbn in Hin;destruct Hin as [<-|[<-|Hfalse]];[| |contradiction].
  - unfold vector_two_loop_progress in Hprogress|-*;rewrite Egroup,Nat.eqb_refl in Hprogress|-*.
    destruct Hprogress as [Hindex [Hlast Hprogress]];split;[exact Hindex|];split;[exact Hlast|].
    eapply vector_group_progress_primitive_step;
      [exact Hprogress|reflexivity|exact Efoot|exact Hfresh|exact Hcontext|nia|rewrite vector_canonical_induction_length;exact Hlast|exact Eactual].
  - unfold vector_two_loop_progress in Hprogress|-*;rewrite Etail,(proj2 (Nat.eqb_neq _ _) Hdifferent) in Hprogress|-*.
    rewrite Ebody in Hmember.
    destruct (region_iteration_footprints_member _ _ _ _ _ Efoot Hmember) as [head [Ehead Hin]].
    eapply iteration_environment_preserved;[eapply iteration_instruction_preserves_existing;[exact Ehead|exact Eactual]|exact Hprogress].
Qed.

Theorem vector_two_loop_progress_initializes : forall width parameters values induction body bound fresh local_ids group element four constants
    divisors iw context prefix initial group_loop tail_loop stride groups expanded erased final,
  (0<width)%nat -> (Nat.modulo width 4=0)%nat -> Z.of_nat width<scalar_half iw Index -> (width<=List.length constants)%nat ->
  sequential_loop_induction group_loop=group -> sequential_loop_induction tail_loop=induction -> induction<>group ->
  sequential_loop_limit group_loop=groups ->
  sequential_loop_body group_loop=vector_prefix_region
    (vector_group_header_prefix group element four constants (vector_canonical_induction width bound fresh local_ids induction)) expanded ->
  vector_expanded_lane_template bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction)
    element divisors [] [] (repeat body width) expanded erased final ->
  0<stride -> 0<=sequential_loop_start group_loop -> 0<=sequential_loop_start tail_loop ->
  Z.of_nat width*groups<=scalar_half iw Index ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values initial ->
  (forall parent,eval_pure_prefix iw context prefix initial=Returned parent ->
    parent four=Some (ScalarBinding (Bits Index (Z.of_nat width))) /\ vector_constant_bindings constants 0 parent /\
    vector_divisor_bindings divisors parent) ->
  sequential_progress_initializes iw context prefix initial [group_loop;tail_loop] stride
    (vector_two_loop_progress width parameters values induction body bound fresh local_ids group element iw context).
Proof.
  intros width parameters values induction body bound fresh local_ids group element four constants divisors iw context prefix initial group_loop tail_loop
    stride groups expanded erased final Hpositive Hquad Hsmall Hlength Egroup Etail Hdifferent Elimit Ebody Htemplate Hstride Hstart Htailstart Hlimit Hfresh Hcontext Hfree
    Hinitial Hconstants done loop remaining parent round local Eloops Eparent Hround Hactive Ebind.
  assert (Hparameters:parameter_environment parameters values parent).
  { eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Eparent|exact Hinitial]. }
  assert (Hlocal:parameter_environment parameters values local).
  { eapply parameter_environment_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hparameters]. }
  assert (Hin:In loop [group_loop;tail_loop]) by (eapply sequential_iteration_loop_member;exact Eloops).
  cbn in Hin;destruct Hin as [<-|[<-|Hfalse]];[| |contradiction].
  - unfold vector_two_loop_progress;rewrite Egroup,Nat.eqb_refl.
    rewrite Elimit in Hactive;assert (Hindex:0<=sequential_loop_start group_loop+round*stride) by nia.
    assert (Hlast:Z.of_nat width*(sequential_loop_start group_loop+round*stride)+Z.of_nat width<=scalar_half iw Index) by nia.
    split;[exact Hindex|];split;[exact Hlast|];rewrite Ebody.
    destruct (Hconstants parent Eparent) as [Bfour [Bconstants Bdivisors]].
    eapply vector_full_group_progress_initialized;
      [exact Htemplate|exact Hfresh|exact Hcontext|exact Hfree|exact Hlocal| | | |
       eapply vector_divisor_bindings_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Bdivisors]|
       exact Hquad|exact Hlength|exact Hpositive|exact Hsmall|exact Hindex|exact Hlast].
    + rewrite <-Egroup;eapply bind_fresh_lookup;exact Ebind.
    + eapply bind_fresh_preserves_existing;[exact Ebind|exact Bfour].
    + intros lane id Eid;eapply bind_fresh_preserves_existing;[exact Ebind|apply Bconstants;exact Eid].
  - unfold vector_two_loop_progress;rewrite Etail,(proj2 (Nat.eqb_neq _ _) Hdifferent).
    split;[exact Hlocal|];rewrite <-Etail;eapply bind_fresh_lookup;exact Ebind.
Qed.
