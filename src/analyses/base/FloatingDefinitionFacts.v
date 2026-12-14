(** Executed floating definitions supply reusable local equations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame execution.StructuredEquality rewrite.PureRewriteSyntax rewrite.RewriteFactFlow.
Import ListNotations.
Definition floating_definition_models iw instruction env:=match instruction with
 |FloatingInstruction id operation operands=>exists args value,
 lookup_bindings env operands=Returned args /\eval_floating iw operation args=Returned value /\env id=Some value
 |_=>True end.
Definition floating_definitions_models iw facts env:=Forall(fun instruction=>floating_definition_models iw instruction env)facts.
(** Declared hardware arithmetic gives no fact: the facts have no hardware model (#370). *)
Definition floating_definitions_update facts instruction:=match instruction with
 |FloatingInstruction _ operation _=>if floating_operation_hardware operation then facts else instruction::facts|_=>facts end.
Definition floating_definition_knownb instruction facts:=existsb(fun fact=>if structured_instruction_eq_dec instruction fact then true else false)facts.
Lemma floating_definition_known:forall iw instruction facts env,
 floating_definition_knownb instruction facts=true->floating_definitions_models iw facts env->floating_definition_models iw instruction env.
Proof.
 intros iw instruction facts env Known Models;apply existsb_exists in Known as[fact[Member Equal]].
 destruct(structured_instruction_eq_dec instruction fact);[subst fact|discriminate].
 exact(proj1(Forall_forall _ _)Models instruction Member).
Qed.
Lemma floating_lookup_preserved:forall ids before after args,
 existing_bindings_preserved before after->lookup_bindings before ids=Returned args->lookup_bindings after ids=Returned args.
Proof.
 induction ids as[|id ids IH];intros before after args Frame Lookup;cbn[lookup_bindings]in *;[exact Lookup|].
 destruct(before id)as[value|]eqn:Value;[|discriminate];rewrite(Frame _ _ Value).
 destruct(lookup_bindings before ids)as[values|r| |r|r]eqn:Rest;cbn[bind_execution]in Lookup;try discriminate.
 rewrite(IH _ _ _ Frame Rest);exact Lookup.
Qed.
Lemma floating_definition_preserved:forall iw instruction before after,
 existing_bindings_preserved before after->floating_definition_models iw instruction before->floating_definition_models iw instruction after.
Proof.
 intros iw instruction before after Frame Model;destruct instruction;try exact I.
 destruct Model as[args[value[Lookup[Evaluate Bound]]]].
 exists args,value;split;[eapply floating_lookup_preserved;eassumption|];split;[exact Evaluate|apply Frame;exact Bound].
Qed.
Theorem floating_definitions_step:forall iw facts instruction cfg context fuel run env memory local final,
 floating_definitions_models iw facts env->eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 floating_definitions_models iw(floating_definitions_update facts instruction)local.
Proof.
 intros iw facts instruction cfg context fuel run env memory local final Models Execute.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute)as Frame.
 assert(Preserved:floating_definitions_models iw facts local).
 { eapply Forall_impl;[|exact Models];intros fact Model;eapply floating_definition_preserved;eassumption. }
 destruct instruction;try exact Preserved;cbn[floating_definitions_update].
 destruct(floating_operation_hardware operation)eqn:Hardware;[exact Preserved|];constructor;[|exact Preserved].
 destruct(floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[Memory[args[value[Lookup[Evaluate[Bind[Bound Typed]]]]]]].
 rewrite(eval_floating_in_non_hardware _ _ _ _ Hardware)in Evaluate.
 exists args,value;split;[eapply floating_lookup_preserved;eassumption|];split;assumption.
Qed.
Definition floating_definition_fact_system rule iw
 (check:list structured_instruction->structured_instruction->structured_region->bool)
 (sound:forall facts instruction following cfg context env memory,
 check facts instruction following=true->floating_definitions_models iw facts env->primitive_instruction instruction=true->
 eval_instruction_in_context iw cfg context 0 no_nested_runner(pure_instruction rule following instruction)env memory=
 eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory):rewrite_fact_system rule iw.
Proof.
 refine{|rewrite_facts:=list structured_instruction;rewrite_models:=floating_definitions_models iw;
 rewrite_empty:=[];rewrite_update:=floating_definitions_update;rewrite_local_check:=check;rewrite_local_sound:=sound|}.
 - intros;constructor.
 - intros;eapply floating_definitions_step;eassumption.
 - reflexivity.
Defined.
