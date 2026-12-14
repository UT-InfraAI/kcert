(** * Once-only captured execution of the software graph in modeled scf.if.
    The branch runner uses permitted primitive choices and returns the same
    caller memory. Only the declared result is bound outside its local scope. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingOps FloatingScalarChoices
 FloatingExpChoices RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.software Require Import SoftwareRegionSteps SoftwareChoiceExecution FP32ExpExpansion FP32ExpChoiceExpansion.
Import ListNotations.
Definition software_exp_choice_branch choices iw env (memory:byte_memory) :=
 bind_execution (software_choice_results choices iw software_exp_instructions [1] env)
 (fun values=>Returned(values,memory)).
Definition software_exp_choice_wrapper choices iw env (memory:byte_memory) :=
 bind_execution (lookup_scalar env 56) (fun condition=>
 bind_instruction_results env [1]
 (eval_runtime_if iw [FloatingType Binary32] condition
  (software_exp_choice_branch choices iw env)
  (fun current=>bind_execution (lookup_bindings env [0]) (fun values=>Returned(values,current))) memory)).
Theorem software_exp_choice_wrapper_capture : forall choices iw raw env memory,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 env 56=Some (ScalarBinding (Bits (Integer W1) 1%Z)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_exp_choice_wrapper choices iw env memory=
 Returned(software_bind env 1 (FloatingBinding (FloatBits Binary32 result)),memory) /\
 fp32_exp_choice_eager choices raw=Some result.
Proof.
 intros choices iw raw env memory Valid Input True Fresh.
 destruct (software_exp_choice_capture_execution choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 pose proof (fp32_exp_choice_eager_valid choices raw result Computed) as ResultValid.
 exists result;split;[|exact Computed].
 unfold software_exp_choice_wrapper,lookup_scalar;rewrite True;cbn [bind_execution].
 rewrite software_true_if.
 unfold software_exp_choice_branch;rewrite Executed;cbn [bind_execution].
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [andb bind_instruction_results bind_runtime_values bind_execution bind_fresh].
 unfold bind_fresh;rewrite (Fresh 1 ltac:(lia));reflexivity.
Qed.
Theorem software_exp_choice_wrapper_frame : forall choices iw raw env memory final after,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 env 56=Some (ScalarBinding (Bits (Integer W1) 1%Z)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 software_exp_choice_wrapper choices iw env memory=Returned(final,after) ->
 after=memory /\ forall id,id<>1%nat -> final id=env id.
Proof.
 intros choices iw raw env memory final after Valid Input True Fresh Executed.
 destruct (software_exp_choice_wrapper_capture choices iw raw env memory Valid Input True Fresh)
  as [result [Expected _]].
 rewrite Expected in Executed;injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind;rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.
