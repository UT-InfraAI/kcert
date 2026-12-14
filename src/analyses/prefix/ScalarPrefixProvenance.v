(** Scalar values in an actual successful prefix retain their executed provenance. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.IterationFootprints execution.StructuredBindingFrame.
Import ListNotations.
Theorem lookup_scalars_existing_transport :forall ids before after args,
 existing_bindings_preserved before after ->lookup_scalars before ids=Returned args ->lookup_scalars after ids=Returned args.
Proof.
 induction ids as[|id ids IH];intros before after args Frame Lookup;cbn[lookup_scalars]in Lookup;[inversion Lookup;reflexivity|].
 destruct(before id)as[[value|view|value|format view]|]eqn:Known;try discriminate.
 destruct(lookup_scalars before ids)as[tail|reason| |reason|reason]eqn:Rest;cbn[bind_execution]in Lookup;try discriminate.
 inversion Lookup;subst;cbn[lookup_scalars];rewrite(Frame _ _ Known),(IH _ _ _ Frame Rest);reflexivity.
Qed.
Theorem lookup_scalar_actual_binding :forall env id value,
 lookup_scalar env id=Returned value ->env id=Some(ScalarBinding value).
Proof.
 intros env id value Lookup;unfold lookup_scalar in Lookup;destruct(env id)as[[actual|view|actual|format view]|]eqn:Known;try discriminate.
 inversion Lookup;reflexivity.
Qed.
Theorem actual_scalar_instruction_provenance :forall iw cfg context fuel run id operation operands env memory local final,
 eval_instruction_in_context iw cfg context fuel run(ScalarInstruction id operation operands)env memory=Returned(local,final)->
 exists args value,lookup_scalars env operands=Returned args /\eval_scalar iw operation args=Returned value /\local id=Some(ScalarBinding value).
Proof.
 intros iw cfg context fuel run id operation operands env memory local final Execute.
 unfold eval_instruction_in_context in Execute;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalars env operands)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_scalar iw operation args)as[value|reason| |reason|reason]eqn:Eval;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh env id(ScalarBinding value))as[next|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;exists args,value;split;[reflexivity|];split;[exact Eval|eapply bind_fresh_lookup;exact Bind].
Qed.
Theorem actual_scalar_prefix_provenance :forall instructions id operation operands,
 In(ScalarInstruction id operation operands)instructions ->forall fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 exists args value,lookup_scalars local operands=Returned args /\eval_scalar iw operation args=Returned value /\local id=Some(ScalarBinding value).
Proof.
 induction instructions as[|instruction instructions IH];intros id operation operands Member fuel iw cfg context env memory remaining local final Execute;[contradiction|].
 cbn[eval_instruction_prefix]in Execute;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
 as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 destruct Member as[Same|Member].
 - subst instruction;destruct(actual_scalar_instruction_provenance _ _ _ _ _ _ _ _ _ _ _ _ Step)as(args&value&Args&Eval&Binding).
   exists args,value;split;[|split;[exact Eval|eapply instruction_prefix_preserves_existing;[exact Execute|exact Binding]]].
   eapply lookup_scalars_existing_transport;[|exact Args].
   intros other held Known;eapply instruction_prefix_preserves_existing;[exact Execute|].
   eapply structured_instruction_preserves_existing;[exact Step|exact Known].
 - eapply IH;eassumption.
Qed.
Theorem lookup_scalars_pair_actual_bindings :forall env first second args,
 lookup_scalars env[first;second]=Returned args ->exists left right,
 args=[left;right] /\env first=Some(ScalarBinding left) /\env second=Some(ScalarBinding right).
Proof.
 intros env first second args Lookup;cbn[lookup_scalars]in Lookup.
 destruct(env first)as[[left|view|value|format view]|]eqn:First;try discriminate.
 destruct(env second)as[[right|view|value|format view]|]eqn:Second;try discriminate.
 inversion Lookup;exists left,right;auto.
Qed.
Theorem actual_scalar_prefix_observed_result :forall instructions id operation operands fuel iw cfg context env memory remaining local final value,
 In(ScalarInstruction id operation operands)instructions ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 local id=Some(ScalarBinding value)->exists args,lookup_scalars local operands=Returned args /\eval_scalar iw operation args=Returned value.
Proof.
 intros;destruct(actual_scalar_prefix_provenance _ _ _ _ H _ _ _ _ _ _ _ _ _ H0)as(args&actual&Args&Eval&Binding).
 rewrite H1 in Binding;injection Binding as Same;subst actual;exists args;auto.
Qed.
