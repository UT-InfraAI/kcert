(** Source-derived captures: constants and output addressing are consequences
    of the original pure-prefix executions, including their SSA freshness. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive NormalizedTernaryDot ScalarSemantics
 RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution
 vector.Fp16LoadRunExecution integer.SourceI32Form integer.TernaryDotExecution execution.IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_pure_prefix_run:forall instructions iw cfg context env local memory,
 check_execution_context iw context=Returned tt ->forallb pure_prefix_instruction instructions=true ->
 eval_pure_prefix iw context instructions env=Returned local ->
 eval_instruction_prefix(List.length instructions)iw cfg context instructions env memory=Returned(0%nat,(local,memory)).
Proof.
 induction instructions as[|instruction following IH];intros iw cfg context env local memory Context Pure Run.
 - injection Run as <-;reflexivity.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_pure_prefix]in Run.
   destruct(eval_pure_instruction iw context instruction env)as[middle| | | |]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   cbn[List.length eval_instruction_prefix];rewrite Context;cbn[bind_execution].
   rewrite(pure_instruction_memory_independent iw cfg context(List.length following)
    (eval_region_in_context(List.length following)iw cfg context)instruction env memory Head),Step.
   cbn[bind_execution];eapply IH;eassumption.
Qed.
Theorem subgroup_pure_prefix_facts:forall instructions cfg context env local memory,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction instructions=true ->
 Forall readonly_instruction instructions ->eval_pure_prefix Index64 context instructions env=Returned local ->
 existing_bindings_preserved env local /\Forall(instruction_fact Index64 cfg context memory local)instructions.
Proof.
 intros instructions cfg context env local memory Context Pure Readonly Run.
 pose proof(subgroup_pure_prefix_run _ _ cfg _ _ _ memory Context Pure Run)as Prefix.
 destruct(readonly_run_facts _ _ _ _ _ _ _ _ Readonly(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))
  as[Memory[Kept[Facts Fresh]]];auto.
Qed.
Theorem subgroup_source_literal_capture:forall instructions(cfg:byte_memory_config)context env local(memory:byte_memory)id ty value,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction instructions=true ->
 Forall readonly_instruction instructions ->eval_pure_prefix Index64 context instructions env=Returned local ->
 In(ScalarInstruction id(scalar_declaration(Constant value)[]ty[])[])instructions ->
 local id=Some(ScalarBinding(make_bits Index64 ty value)).
Proof.
 intros instructions cfg context env local memory id ty value Context Pure Readonly Run Member.
 destruct(subgroup_pure_prefix_facts instructions cfg context env local memory Context Pure Readonly Run)as[Kept Facts].
 rewrite Forall_forall in Facts;specialize(Facts _ Member).
 assert(Recipe:dot_recipe_fact cfg context memory local(DotScalarRecipe id(Constant value)[]ty[])).
 { destruct Facts as[args[answer[Args[Eval Bound]]]];
   exists(scalar_declaration(Constant value)[]ty[]),args,answer;repeat split;try reflexivity;assumption. }
 eapply dot_scalar_fact_payload;[exact Recipe|reflexivity|reflexivity].
Qed.
Theorem subgroup_source_binary_capture:forall instructions(cfg:byte_memory_config)context env local(memory:byte_memory)id opcode ty first second x y answer,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction instructions=true ->
 Forall readonly_instruction instructions ->eval_pure_prefix Index64 context instructions env=Returned local ->
 In(ScalarInstruction id(scalar_declaration(Binary opcode)[ty;ty]ty[])[first;second])instructions ->
 env first=Some(ScalarBinding(Bits ty x)) ->env second=Some(ScalarBinding(Bits ty y)) ->
 eval_binary_payload Index64 ty opcode(PayloadBits x)(PayloadBits y)=Returned(PayloadBits answer) ->
 local id=Some(ScalarBinding(make_bits Index64 ty answer)).
Proof.
 intros instructions cfg context env local memory id opcode ty first second x y answer Context Pure Readonly Run Member First Second Payload.
 destruct(subgroup_pure_prefix_facts instructions cfg context env local memory Context Pure Readonly Run)as[Kept Facts].
 rewrite Forall_forall in Facts;specialize(Facts _ Member).
 assert(Recipe:dot_recipe_fact cfg context memory local(DotScalarRecipe id(Binary opcode)[ty;ty]ty[first;second])).
 { destruct Facts as[args[value[Args[Eval Bound]]]];
   exists(scalar_declaration(Binary opcode)[ty;ty]ty[]),args,value;repeat split;try reflexivity;assumption. }
 eapply dot_binary_fact_payload;[exact Recipe|apply Kept;exact First|apply Kept;exact Second|exact Payload].
Qed.
