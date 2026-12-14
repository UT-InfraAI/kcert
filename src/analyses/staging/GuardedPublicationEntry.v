(** Assembly: the actual first guard enters existing nested evidence
    directly from the carried parent facts; no synthetic prefix is executed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.RankOneAccess prefix.PurePrefix execution.IterationControl
 mapping.NestedOwnership mapping.NestedIndexOwnership.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_publication_guard_enters_nested : forall iw cfg context parameters values ids prefix initial setup body
 ro rs co cs high environment memory active final,
 check_execution_context iw context=Returned tt->
 0<=ro<scalar_half iw Index->0<rs<scalar_half iw Index->0<=high<scalar_half iw Index->
 parameter_environment parameters values environment->nested_mapping_environment ids ro rs co cs environment->
 nested_prefix_affine_models iw prefix environment->
 environment(nested_row_upper ids)=Some(ScalarBinding(Bits Index high))->
 step_thread iw cfg context(initial_thread_control(nested_top_region ids[]setup body)environment)memory=Returned(active,final)->
 final=memory/\
 nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs active/\
 nested_index_owned iw context ids prefix initial setup body active.
Proof.
 intros iw cfg context parameters values ids prefix initial setup body ro rs co cs high environment memory active final
 Context Row RowStep High Parameters Mapping Affine Upper Execute.
 destruct Mapping as[Lower[Stride[Column ColumnStep]]].
 unfold initial_thread_control,nested_top_region,iteration_loop_region in Execute;cbn[fold_right]in Execute.
 unfold step_thread in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 unfold lookup_scalar in Execute;rewrite Lower,Upper,Stride in Execute;cbn[bind_execution lookup_bindings]in Execute.
 unfold begin_loop in Execute;cbn[length resume_results Nat.eqb andb runtime_arguments_check]in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index ro;Bits Index high;Bits Index rs]);cbn[andb bind_execution]in Execute;[|discriminate].
 rewrite(signed_nonnegative_index iw ro Row),(signed_nonnegative_index iw high High),(signed_nonnegative_index iw rs ltac:(lia)),
  (proj2(Z.ltb_lt _ _)(proj1 RowStep))in Execute.
 destruct(enter_loop iw _ _ _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Enter;
 cbn[bind_execution]in Execute;try discriminate;injection Execute as <- <-.
 split;[reflexivity|];split.
 - replace ro with(ro+0*rs)in Enter by ring.
   eapply(nested_enter_outer_owned iw context parameters values ids prefix initial setup body ro rs co cs environment 0 high next);
    [lia|lia|lia|exact Parameters|repeat split;assumption|exact Enter].
 - eapply nested_enter_outer_index_owned;[exact Affine| |exact Enter].
   exists Index,high;split;[exact Upper|rewrite signed_nonnegative_index by exact High;reflexivity].
Qed.
