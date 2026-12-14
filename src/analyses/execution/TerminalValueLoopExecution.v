(** Finite terminal-loop admission constructs an ordinary actual local evaluation.
    The returned execution stops before its arbitrary following region. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree readonly.ReadonlyValueRegion readonly.ReadonlyRegion readonly.ReadonlyTerminalLoopSafety execution.StructuredBindingFrame execution.RuntimeResultReadFrames.
Import ListNotations.
Definition checked_terminal_loop_instruction iw scope facts lower upper stride induction arguments initial results types body
 (checked:checked_terminal_value_loop iw scope facts lower upper stride induction arguments initial results types body):
 contextual_instruction_admission iw scope facts(ForInstruction lower upper stride induction arguments initial results types body):=
 contextual_typed_bounded_loop iw scope facts lower upper stride induction arguments initial results types body
 (terminal_loop_geometry _ _ _ _ _ _ _ _ _ _ _ _ checked)(terminal_loop_induction_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)
 (terminal_loop_local_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)(terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)
 (terminal_loop_geometry_checked _ _ _ _ _ _ _ _ _ _ _ _ checked)(terminal_loop_induction_binding _ _ _ _ _ _ _ _ _ _ _ _ checked)
 (terminal_loop_arguments_binding _ _ _ _ _ _ _ _ _ _ _ _ checked)(terminal_loop_results_binding _ _ _ _ _ _ _ _ _ _ _ _ checked)
 (terminal_loop_initial_checked _ _ _ _ _ _ _ _ _ _ _ _ checked)
 (contextual_value_tree_admission _ _ _ _ _ _(readonly_value_tree _ _ _ _ _ _(terminal_loop_body_checked _ _ _ _ _ _ _ _ _ _ _ _ checked))).
Theorem checked_terminal_loop_actual_evaluation:forall iw scope facts lower upper stride induction arguments initial results types body
 (checked:checked_terminal_value_loop iw scope facts lower upper stride induction arguments initial results types body)cfg context base env memory fuel,
 scope context->check_execution_context iw context=Returned tt->admission_environment_models iw cfg(execution_access_context context)base facts env->
 memory_initialized_extension base memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(checked_terminal_loop_instruction _ _ _ _ _ _ _ _ _ _ _ _ checked))<=fuel)%nat->
 exists local,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory=Returned(local,memory) /\
 admission_environment_models iw cfg(execution_access_context context)base(terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)local.
Proof.
 intros iw scope facts lower upper stride induction arguments initial results types body checked cfg context base env memory fuel Scope Context Models Extension Budget.
 destruct(contextual_instruction_total _ _ _ _(checked_terminal_loop_instruction _ _ _ _ _ _ _ _ _ _ _ _ checked)
 cfg context base env memory fuel Scope Context Models Extension Budget)as[local[final[Execute[Local Initialized]]]].
 assert(final=memory).
 { eapply readonly_instruction_memory with(instruction:=ForInstruction lower upper stride induction arguments initial results types body);[exact(readonly_value_effect _ _ _ _ _ _(terminal_loop_body_checked _ _ _ _ _ _ _ _ _ _ _ _ checked))| |exact Execute].
   intros;eapply readonly_region_memory;eassumption. }
 subst final;exists local;split;[exact Execute|exact Local].
Qed.
Theorem actual_terminal_loop_evaluation_has_thread_prefix:forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory local expected following_types following continuation,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory=Returned(local,memory)->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following)env continuation)memory
 (ThreadRunning expected following_types following local continuation)memory.
Proof.
 intros;eapply instruction_thread_execution;[exact H| |exact H0].
 unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption.
Qed.

Definition ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body index values memory:=
 bind_execution(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local memory).
Theorem actual_bound_terminal_loop_runtime_result:forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory local
 lower_bits upper_bits stride_bits values,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lower_bits))->env upper=Some(ScalarBinding(Bits Index upper_bits))->
 env stride=Some(ScalarBinding(Bits Index stride_bits))->lookup_bindings env initial=Returned values->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory=Returned(local,memory)->
 exists returned,
 run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory=Returned(returned,memory) /\
 bind_runtime_values env results returned=Returned local.
Proof.
 intros fuel iw cfg context lower upper stride induction arguments initial results types body env memory local lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 unfold lookup_scalar in Execute;rewrite Lower in Execute;cbn[bind_execution]in Execute;rewrite Upper in Execute;cbn[bind_execution]in Execute;rewrite Stride in Execute;cbn[bind_execution]in Execute.
 rewrite Initial in Execute;cbn[bind_execution]in Execute.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
 unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index lower_bits;Bits Index upper_bits;Bits Index stride_bits]&&runtime_arguments_check iw types values);[|discriminate].
 destruct(0<?signed_bits iw Index stride_bits)%Z;[|discriminate].
 change(bind_execution(run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory)
 (fun '(returned,final)=>bind_execution(bind_runtime_values env results returned)(fun local=>Returned(local,final)))=Returned(local,memory))in Execute.
 destruct(run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 (signed_bits iw Index lower_bits)(signed_bits iw Index upper_bits)(signed_bits iw Index stride_bits)values memory)as[[returned final]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values env results returned)as[out|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst out final;exists returned;split;[reflexivity|exact Bind].
Qed.

Theorem successful_runtime_results_readback:forall ids env values local,
 bind_runtime_values env ids values=Returned local->lookup_bindings local ids=Returned values.
Proof.
 induction ids as[|head tail IH];intros env[|value values]local Bind;cbn[bind_runtime_values]in Bind;try discriminate.
 - inversion Bind;subst;reflexivity.
 - destruct(bind_fresh env head value)as[next|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Bind;try discriminate.
   pose proof(IH next values local Bind)as Tail.
   assert(Lookup:local head=Some value)by(eapply bind_runtime_values_preserves_existing;[exact Bind|eapply bind_fresh_lookup;exact Head]).
   cbn[lookup_bindings];rewrite Lookup;cbn[bind_execution];rewrite Tail;reflexivity.
Qed.
