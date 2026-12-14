(** The lane update reads no output column: two output parents of one row,
    which differ at most at the column identity, give the same lane update
    when the column is outside the lane region's identities. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming BoundedStructured.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldSyntax WarpFoldFold.
From Kcert.Analyses.warprow Require Import WarpRowFold.
Import ListNotations.

Section Frame.
Variable lanes:nat.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Notation region:=(wr_lane_region lanes syntax families shared size).
Definition wr_frame_support:=
 (wf_induction syntax::wr_lane_arguments lanes syntax families)++structured_region_identities region.
Hypothesis scoped:scoped_structured_region(fun id=>In id wr_frame_support)(fun id=>id)region region.

Lemma wr_lane_eval_frame_one:forall first second lane iv carried result,
 (forall id,In id wr_frame_support->first id=second id)->
 wr_lane_eval lanes syntax families shared size captures cfg context snapshot first lane iv carried=Returned result->
 wr_lane_eval lanes syntax families shared size captures cfg context snapshot second lane iv carried=Returned result.
Proof.
 intros first second lane iv carried result Agree Run;unfold wr_lane_eval in Run|-*.
 destruct(bind_runtime_values(wf_lane_parent captures first lane)(wf_induction syntax::wr_lane_arguments lanes syntax families)
  (ScalarBinding(make_bits Index64 Index iv)::carried))as[bound| | | |]eqn:Bound;cbn[bind_execution]in Run;try discriminate.
 assert(Parents:scoped_renamed_environment(fun id=>In id wr_frame_support)(fun id=>id)
  (wf_lane_parent captures first lane)(wf_lane_parent captures second lane)).
 { intros id Member;unfold wf_lane_parent;rewrite(Agree id Member);reflexivity. }
 assert(Ids:Forall(fun id=>In id wr_frame_support)(wf_induction syntax::wr_lane_arguments lanes syntax families)).
 { apply Forall_forall;intros id Member;unfold wr_frame_support;apply in_or_app;left;exact Member. }
 assert(Identity:scoped_renaming_injective(fun id=>In id wr_frame_support)(fun id=>id))by(intros a b _ _ Same;exact Same).
 destruct(scoped_renamed_bind_values _ _ _ _ _ _ _ Ids Identity Parents Bound)as[other[OtherBound OtherAgree]].
 rewrite map_id in OtherBound;rewrite OtherBound;cbn[bind_execution].
 destruct(check_execution_context Index64 context)as[[]|reason| |reason|reason]eqn:Context.
 - destruct result as[values memory].
   exact(scoped_structured_region_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Identity OtherAgree scoped Run).
 - destruct(wf_lane_fuel syntax shared size);cbn in Run;rewrite Context in Run;discriminate.
 - destruct(wf_lane_fuel syntax shared size);cbn in Run;rewrite Context in Run;discriminate.
 - destruct(wf_lane_fuel syntax shared size);cbn in Run;rewrite Context in Run;discriminate.
 - destruct(wf_lane_fuel syntax shared size);cbn in Run;rewrite Context in Run;discriminate.
Qed.
Theorem wr_update_frame:forall first second lane index words,
 (forall id,In id wr_frame_support->first id=second id)->
 wr_update lanes syntax families shared size captures cfg context snapshot first lane index words=
 wr_update lanes syntax families shared size captures cfg context snapshot second lane index words.
Proof.
 intros first second lane index words Agree;unfold wr_update.
 destruct(wr_lane_eval lanes syntax families shared size captures cfg context snapshot first lane(Z.of_nat index)
  (warp_fold_decodes words))as[result| | | |]eqn:First;
 [rewrite(wr_lane_eval_frame_one _ _ _ _ _ _ Agree First);reflexivity|..];
 destruct(wr_lane_eval lanes syntax families shared size captures cfg context snapshot second lane(Z.of_nat index)
  (warp_fold_decodes words))as[other| | | |]eqn:Second;try reflexivity;
 rewrite(wr_lane_eval_frame_one second first _ _ _ _ ltac:(intros;symmetry;apply Agree;assumption)Second)in First;discriminate.
Qed.
End Frame.
