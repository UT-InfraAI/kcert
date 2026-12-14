(** * Actual group and tail controls expose original source access events.
    The sequential invariant identifies the active loop and iteration.
    The group invariant identifies its exact scalar lane and runtime values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews SingleThread Trace OperationalCommutation.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl prefix.PurePrefix execution.SequentialIterationControl collective.SequentialIterationProgress.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress VectorGroupInitialization VectorCandidateOrigins.
From Kcert.Forms.loop_vectorize Require Import Control.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_two_loop_access_origin : forall width settings context parameters values induction body bound fresh local_ids group element
    prefix initial group_loop tail_loop owner stride groups control memory event,
  sequential_loop_induction group_loop=group -> sequential_loop_induction tail_loop=induction -> induction<>group ->
  sequential_loop_start group_loop=owner context -> sequential_loop_limit group_loop=groups ->
  sequential_loop_start tail_loop=Z.of_nat width*groups+owner context -> sequential_loop_body tail_loop=body ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  forallb pure_prefix_instruction prefix=true ->
  sequential_iteration_progress (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
    prefix initial [group_loop;tail_loop] stride
    (vector_two_loop_progress width parameters values induction body bound fresh local_ids group element
      (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)) control ->
  collective_access settings (single_thread context control) memory=Returned (Some event) ->
  vector_candidate_access_origin width settings parameters values induction body owner stride groups
    (single_thread context control) memory event.
Proof.
  intros width settings context parameters values induction body bound fresh local_ids group element prefix initial group_loop tail_loop owner
    stride groups control memory event Egroup Etail Hdifferent Egroupstart Egrouplimit Etailstart Etailbody Hcontext Hprefix Hprogress Eaccess.
  cbn [collective_access single_thread collective_thread thread_context thread_state] in Eaccess.
  destruct (sequential_iteration_progress_access_origin _ _ _ _ _ _ _ _ _ _ _ Hprefix Hprogress Eaccess)
    as [loop [round [local [instruction [following [continuation [Hin [Hround [Hactive [P [Hmember Econtrol]]]]]]]]]]].
  cbn in Hin;destruct Hin as [<-|[<-|Hfalse]];[| |contradiction];subst control.
  - unfold vector_two_loop_progress in P;rewrite Egroup,Nat.eqb_refl in P.
    destruct P as [Hindex [Hlast P]].
    destruct (vector_group_progress_access_origin parameters values induction body
      (vector_lane_indices width (Z.of_nat width*(sequential_loop_start group_loop+round*stride)))
      bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) element
      (Z.of_nat width*(sequential_loop_start group_loop+round*stride)) (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) (RegionDo instruction following) local YieldExit [] continuation memory event P Eaccess)
      as [lane [source_index [original [rest [source_env [Hlane [Eindex [Horiginal [Henv Eoriginal]]]]]]]]].
    exists context,source_index,original,rest,source_env,continuation;split;[reflexivity|];split;[exact Hcontext|];split.
    + unfold vector_element_owned;left;exists round,(Z.of_nat lane);split;[exact Hround|];split.
      * rewrite vector_canonical_induction_length in Hlane;lia.
      * split;[rewrite <-Egroupstart,<-Egrouplimit;exact Hactive|].
        rewrite Egroupstart in Eindex;unfold vector_lane_indices in Eindex.
        apply vector_lane_seq_nth in Eindex as [_ ->];ring.
    + split;[exact Horiginal|];split;[exact Henv|exact Eoriginal].
  - unfold vector_two_loop_progress in P;rewrite Etail,(proj2 (Nat.eqb_neq _ _) Hdifferent) in P.
    exists context,(sequential_loop_start tail_loop+round*stride),instruction,following,local,continuation.
    split;[reflexivity|];split;[exact Hcontext|];split.
    + unfold vector_element_owned;right;exists round;split;[exact Hround|rewrite Etailstart;ring].
    + split;[rewrite <-Etailbody;exact Hmember|];split;[exact P|exact Eaccess].
Qed.
