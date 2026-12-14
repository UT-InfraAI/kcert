(** MLIR makes absent overflow flags explicit. Erasing only false/false
    flags preserves actual readonly execution, including memory and fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar Structured StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.EmptyOverflowProperties prefix.PrefixExecution.
Import ListNotations.
Definition subgroup_empty_instruction instruction:=match instruction with
 |ScalarInstruction result operation operands=>match strip_empty_overflow_operation operation with
  |Some plain=>Some(ScalarInstruction result plain operands)|None=>None end
 |LoadInstruction _ _ _|FloatingInstruction _ _ _=>Some instruction
 |_=>None end.
Fixpoint subgroup_empty_prefix instructions:=match instructions with
 |[]=>Some[]
 |head::following=>match subgroup_empty_instruction head,subgroup_empty_prefix following with
  |Some plain,Some rest=>Some(plain::rest)|_,_=>None end end.
Theorem subgroup_empty_instruction_execution:forall instruction plain,
 subgroup_empty_instruction instruction=Some plain ->forall iw cfg context fuel run env memory,
 eval_instruction_in_context iw cfg context fuel run instruction env memory=
 eval_instruction_in_context iw cfg context fuel run plain env memory.
Proof.
 intros instruction plain Checked iw cfg context fuel run env memory.
 destruct instruction;cbn[subgroup_empty_instruction]in Checked;try discriminate;try(injection Checked as <-;reflexivity).
 destruct(strip_empty_overflow_operation operation)as[canonical|]eqn:Strip;[|discriminate].
 injection Checked as <-;unfold eval_instruction_in_context.
 destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution];try reflexivity.
 destruct(lookup_scalars env operands)as[values| | | |];cbn[bind_execution];try reflexivity.
 rewrite(strip_empty_overflow_operation_execution _ _ _ _ Strip);reflexivity.
Qed.

Fixpoint subgroup_empty_region region:option structured_region:=match region with
 |RegionEnd kind values=>Some(RegionEnd kind values)
 |RegionDo instruction following=>match subgroup_empty_control instruction,subgroup_empty_region following with
  |Some plain,Some rest=>Some(RegionDo plain rest)|_,_=>None end end
with subgroup_empty_control instruction:option structured_instruction:=match instruction with
 |ScalarInstruction result operation operands=>match strip_empty_overflow_operation operation with
  |Some plain=>Some(ScalarInstruction result plain operands)|None=>None end
 |ForInstruction lo hi step induction arguments initial results types body=>match subgroup_empty_region body with
  |Some plain=>Some(ForInstruction lo hi step induction arguments initial results types plain)|None=>None end
 |LoadInstruction _ _ _|StoreInstruction _ _ _|FloatingInstruction _ _ _|GpuIdentityInstruction _ _ _=>Some instruction
 |_=>None end.
Lemma subgroup_runtime_for_bodies_equal:forall fuel iw types first second,
 (forall index carried memory,first index carried memory=second index carried memory) ->
 forall index upper stride carried memory,
 run_runtime_for fuel iw types first index upper stride carried memory=
 run_runtime_for fuel iw types second index upper stride carried memory.
Proof.
 induction fuel;intros iw types first second Same index upper stride carried memory;
 unfold run_runtime_for;cbn[run_typed_for];destruct(Z.ltb index upper);try reflexivity.
 destruct(signed_index_rangeb iw(Z.add index stride));[|reflexivity].
 rewrite(Same index carried memory).
 destruct(check_typed_region_result _ _)as[[values state]| | | |];cbn[bind_execution];try reflexivity.
 apply IHfuel;exact Same.
Qed.
Lemma subgroup_eval_for_bodies_equal:forall fuel iw types first second,
 (forall index carried memory,first index carried memory=second index carried memory) ->
 forall lo hi step carried memory,
 eval_runtime_for fuel iw types first lo hi step carried memory=
 eval_runtime_for fuel iw types second lo hi step carried memory.
Proof.
 intros fuel iw types first second Same lo hi step carried memory;unfold eval_runtime_for,eval_typed_for.
 destruct(ScalarSemantics.scalar_arguments_check _ _ _&&RuntimeTypes.runtime_arguments_check _ _ _);[|reflexivity].
 destruct lo,hi,step;try reflexivity;destruct(Z.ltb 0(signed_bits iw Index bits1));[|reflexivity].
 apply subgroup_runtime_for_bodies_equal;exact Same.
Qed.
Theorem subgroup_empty_control_execution:forall instruction plain,
 subgroup_empty_control instruction=Some plain ->forall iw cfg context fuel first second,
 (forall region canonical expected types env memory,subgroup_empty_region region=Some canonical ->
  first expected types region env memory=second expected types canonical env memory) ->
 forall env memory,
 eval_instruction_in_context iw cfg context fuel first instruction env memory=
 eval_instruction_in_context iw cfg context fuel second plain env memory.
Proof.
 intros instruction plain Checked iw cfg context fuel first second Runs env memory.
 destruct instruction;cbn[subgroup_empty_control]in Checked;try discriminate;
  try(injection Checked as <-;reflexivity).
 - destruct(strip_empty_overflow_operation operation)as[canonical|]eqn:Strip;[|discriminate].
   injection Checked as <-;unfold eval_instruction_in_context.
   destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalars env operands)as[values| | | |];cbn[bind_execution];try reflexivity.
   rewrite(strip_empty_overflow_operation_execution _ _ _ _ Strip);reflexivity.
 - destruct(subgroup_empty_region body)as[canonical|]eqn:Body;[|discriminate];injection Checked as <-.
   unfold eval_instruction_in_context.
   destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalar env lower)as[lo| | | |];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalar env upper)as[hi| | | |];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalar env step)as[stride| | | |];cbn[bind_execution];try reflexivity.
   destruct(lookup_bindings env initial)as[values| | | |];cbn[bind_execution];try reflexivity.
   destruct(Nat.eqb(List.length arguments)(List.length types)&&Nat.eqb(List.length results)(List.length types));[|reflexivity].
   assert(Loop:eval_runtime_for fuel iw types
    (fun index carried state=>bind_execution(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))
      (fun local=>first YieldExit types body local state))lo hi stride values memory=
    eval_runtime_for fuel iw types
    (fun index carried state=>bind_execution(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))
      (fun local=>second YieldExit types canonical local state))lo hi stride values memory).
   { apply subgroup_eval_for_bodies_equal;intros index carried state.
     destruct(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))as[local| | | |];cbn[bind_execution];try reflexivity.
     apply Runs;exact Body. }
   rewrite Loop;reflexivity.
Qed.
Theorem subgroup_empty_region_execution:forall fuel region plain,
 subgroup_empty_region region=Some plain ->forall iw cfg context expected types env memory,
 eval_region_in_context fuel iw cfg context expected types region env memory=
 eval_region_in_context fuel iw cfg context expected types plain env memory.
Proof.
 induction fuel;intros region plain Checked iw cfg context expected types env memory.
 - cbn[eval_region_in_context];reflexivity.
 - destruct region as[kind values|instruction following];cbn[subgroup_empty_region]in Checked.
   + injection Checked as <-;reflexivity.
   + destruct(subgroup_empty_control instruction)as[canonical|]eqn:Head;[|discriminate].
     destruct(subgroup_empty_region following)as[rest|]eqn:Tail;[|discriminate];injection Checked as <-.
     cbn[eval_region_in_context];destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution];try reflexivity.
     rewrite(subgroup_empty_control_execution _ _ Head iw cfg context fuel
      (eval_region_in_context fuel iw cfg context)(eval_region_in_context fuel iw cfg context)
      ltac:(intros;apply IHfuel;assumption)).
     destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)canonical env memory)
      as[[local state]| | | |];cbn[bind_execution];try reflexivity;apply IHfuel;exact Tail.
Qed.
Theorem subgroup_empty_prefix_execution:forall instructions plain,
 subgroup_empty_prefix instructions=Some plain ->forall fuel iw cfg context env memory,
 eval_instruction_prefix fuel iw cfg context instructions env memory=
 eval_instruction_prefix fuel iw cfg context plain env memory.
Proof.
 induction instructions;intros plain Checked fuel iw cfg context env memory.
 - injection Checked as <-;reflexivity.
 - cbn[subgroup_empty_prefix]in Checked.
   destruct(subgroup_empty_instruction a)as[canonical|]eqn:Head;[|discriminate].
   destruct(subgroup_empty_prefix instructions)as[rest|]eqn:Tail;[|discriminate].
   injection Checked as <-;cbn[eval_instruction_prefix].
   destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution];try reflexivity.
   destruct fuel;[reflexivity|].
   rewrite(subgroup_empty_instruction_execution _ _ Head).
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)canonical env memory)
    as[[local state]| | | |];cbn[bind_execution];try reflexivity.
   eapply IHinstructions;reflexivity.
Qed.
Theorem subgroup_empty_region_prefix_execution:forall instructions plain,
 subgroup_empty_prefix instructions=Some plain ->forall tail fuel iw cfg context expected types env memory,
 eval_region_in_context fuel iw cfg context expected types(fold_right RegionDo tail instructions)env memory=
 eval_region_in_context fuel iw cfg context expected types(fold_right RegionDo tail plain)env memory.
Proof.
 intros instructions plain Checked tail fuel iw cfg context expected types env memory.
 rewrite !region_prefix_execution,(subgroup_empty_prefix_execution _ _ Checked);reflexivity.
Qed.
