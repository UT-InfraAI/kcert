(** Infer typed setup captures from actual source execution. Each supported
    instruction has one fresh scalar or floating result. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredInstructionChain execution.StructuredBindingFrame execution.ScopedRegionApplication execution.RuntimeResultReadFrames execution.TerminalValueLoopExecution.
Import ListNotations.

Definition fusion_setup_binding instruction:option(nat*runtime_type) := match instruction with
 |ScalarInstruction result operation _=>Some(result,ScalarType(scalar_result operation))
 |FloatingInstruction result operation _=>Some(result,floating_operation_result operation)
 |GpuIdentityInstruction result _ _=>Some(result,ScalarType Index)
 |_=>None end.
Definition fusion_setup_bindings instructions := flat_map(fun instruction=>match fusion_setup_binding instruction with
 |Some binding=>[binding]|None=>[]end)instructions.
Lemma fusion_scalar_binding_typed:forall iw ty value,
 value_type value=ty->value_well_formed iw value->runtime_binding_check iw(ScalarType ty)(ScalarBinding value)=true.
Proof. intros;cbn[runtime_binding_check];rewrite H,(proj2(scalar_type_eqb_spec _ _)eq_refl),
 (proj2(value_wfb_spec _ _)H0);reflexivity. Qed.
Theorem fusion_pure_instruction_capture:forall instruction iw cfg context fuel run env memory local final,
 pure_prefix_instruction instruction=true->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 final=memory/\exists id ty value,fusion_setup_binding instruction=Some(id,ty)/\
 bind_fresh env id value=Returned local/\runtime_binding_check iw ty value=true.
Proof.
 intros instruction iw cfg context fuel run env memory local final Pure Execute.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;
 unfold eval_instruction_in_context in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 - destruct(lookup_scalars env operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct(eval_scalar iw operation args)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Execute;try discriminate.
   destruct(bind_fresh env result(ScalarBinding value))as[after|reason| |reason|reason]eqn:Bind;
   cbn[bind_execution]in Execute;try discriminate;injection Execute as <- <-;split;[reflexivity|].
   exists result,(ScalarType(scalar_result operation)),(ScalarBinding value);split;[reflexivity|];split;[exact Bind|].
   destruct(eval_scalar_return_typed _ _ _ _ Value)as[Typed Valid];apply fusion_scalar_binding_typed;assumption.
 - destruct context as[logical|limits physical];[discriminate|].
   destruct(lookup_scalars env operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct(eval_gpu_identity iw limits physical operation args)as[value|reason| |reason|reason]eqn:Value;
   cbn[bind_execution]in Execute;try discriminate.
   destruct(bind_fresh env result(ScalarBinding value))as[after|reason| |reason|reason]eqn:Bind;
   cbn[bind_execution]in Execute;try discriminate;injection Execute as <- <-;split;[reflexivity|].
   exists result,(ScalarType Index),(ScalarBinding value);split;[reflexivity|];split;[exact Bind|].
   destruct(eval_gpu_identity_typed _ _ _ _ _ _ Value)as[Typed Valid];apply fusion_scalar_binding_typed;assumption.
 - destruct(lookup_bindings env operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct(eval_floating_in _ iw operation args)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Execute;try discriminate.
   destruct(bind_fresh env result value)as[after|reason| |reason|reason]eqn:Bind;
   cbn[bind_execution]in Execute;try discriminate;injection Execute as <- <-;split;[reflexivity|].
   exists result,(floating_operation_result operation),value;split;[reflexivity|];split;[exact Bind|].
   eapply eval_floating_in_return_typed;exact Value.
Qed.
Theorem completed_fusion_setup_captures:forall fuel iw cfg context instructions env memory local final,
 forallb pure_prefix_instruction instructions=true->
 completed_instruction_chain fuel iw cfg context instructions env memory local final->
 final=memory/\exists values,
 bind_runtime_values env(map fst(fusion_setup_bindings instructions))values=Returned local/\
 runtime_arguments_check iw(map snd(fusion_setup_bindings instructions))values=true.
Proof.
 intros fuel iw cfg context instructions env memory local final Pure Chain;induction Chain.
 - split;[reflexivity|];exists[];split;reflexivity.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   destruct(fusion_pure_instruction_capture _ _ _ _ _ _ _ _ _ _ Head H)
   as[Same[id[ty[value[Binding[Bind Typed]]]]]];subst state.
   destruct(IHChain Tail)as[Same[values[Following Types]]];subst final_memory.
   split;[reflexivity|];exists(value::values);unfold fusion_setup_bindings;cbn[flat_map];rewrite Binding;
   cbn[app map fst snd bind_runtime_values runtime_arguments_check];rewrite Bind;cbn[bind_execution];rewrite Typed;
   split;assumption.
Qed.
Theorem completed_fusion_setup_readback:forall fuel iw cfg context instructions env memory local final,
 forallb pure_prefix_instruction instructions=true->
 completed_instruction_chain fuel iw cfg context instructions env memory local final->
 final=memory/\exists values,
 bind_runtime_values env(map fst(fusion_setup_bindings instructions))values=Returned local/\
 lookup_bindings local(map fst(fusion_setup_bindings instructions))=Returned values/\
 runtime_arguments_check iw(map snd(fusion_setup_bindings instructions))values=true.
Proof.
 intros;destruct(completed_fusion_setup_captures _ _ _ _ _ _ _ _ _ H H0)as[Same[values[Bind Types]]].
 split;[exact Same|];exists values;split;[exact Bind|];split;[eapply successful_runtime_results_readback;exact Bind|exact Types].
Qed.
Theorem completed_instruction_chain_append:forall fuel iw cfg context first second env memory middle state local final,
 completed_instruction_chain fuel iw cfg context first env memory middle state->
 completed_instruction_chain fuel iw cfg context second middle state local final->
 completed_instruction_chain fuel iw cfg context(first++second)env memory local final.
Proof. intros fuel iw cfg context first second env memory middle state local final First Second;induction First;
 cbn[app];[exact Second|econstructor;[exact H|exact(IHFirst Second)]]. Qed.
