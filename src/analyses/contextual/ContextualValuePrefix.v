(** Generic checked prefixes retain their final scoped facts, including typed loops. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory MemoryTotality.
From Kcert.Analyses Require Import admission.ExactExportFacts contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree admission.AdmissionCertificate admission.MappedLoopAdmission admission.LoopAdmission admission.ProgramAdmission prefix.PrefixExecution admission.ConditionalAdmission admission.ValueRegionAdmission.
Import ListNotations.
Definition certify_contextual_value_instruction iw shape facts instruction :
 option(contextual_instruction_admission iw(launch_context_scope shape)facts instruction).
Proof.
 destruct instruction as[result operation operands|result view indices|view value indices|
 result view dimension|result source ty|result source offsets sizes steps ty|
 result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
 all:try(match goal with |-option(contextual_instruction_admission _ _ _ ?node)=>
   lazymatch node with
   |IfInstruction _ _ _ _ _=>fail
   |ForInstruction _ _ _ _ _ _ _ _ _=>fail
   |_=>exact(certify_contextual_launch_instruction iw shape facts node)
   end end).
 - destruct(same_yield_alias_operands yes no)as[aliases|]eqn:Alias.
   + destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
     destruct(admission_runtime_operands_check facts aliases types)eqn:Typed;[|exact None].
     destruct(admission_copy_exports facts results facts aliases)as[resultfacts|]eqn:Copy;[|exact None].
     destruct(same_yield_alias_shape _ _ _ Alias)as[-> ->].
     exact(Some(contextual_exact_alias iw(launch_context_scope shape)facts condition results types aliases resultfacts Boolean Typed Copy)).
   + destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Condition;[|exact None].
   destruct(admission_bind_typed facts results types)as[resultfacts|]eqn:Results;[|exact None].
   destruct(certify_contextual_mapped_value_tree iw shape YieldExit facts types yes)as[Yes|];[|exact None].
   destruct(certify_contextual_mapped_value_tree iw shape YieldExit facts types no)as[No|];[|exact None].
   exact(Some(contextual_typed_if iw(launch_context_scope shape)facts condition results types yes no resultfacts
   Condition Results(contextual_value_tree_admission _ _ _ _ _ _ Yes)(contextual_value_tree_admission _ _ _ _ _ _ No))).
 - destruct(derive_loop_geometry facts lower upper step)as[geometry|]eqn:Geometry;[|exact None].
   destruct(check_mapped_loop_geometry iw facts lower upper step geometry)eqn:Checked;[|exact None].
   destruct(admission_bind facts induction(AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry)))as[inductionfacts|]eqn:Induction;[|exact None].
   destruct(admission_bind_typed inductionfacts arguments types)as[localfacts|]eqn:Arguments;[|exact None].
   destruct(admission_bind_typed facts results types)as[resultfacts|]eqn:Results;[|exact None].
   destruct(admission_runtime_operands_check facts initial types)eqn:Initial;[|exact None].
   destruct(certify_contextual_mapped_value_tree iw shape YieldExit localfacts types body)as[Body|];[|exact None].
   exact(Some(contextual_typed_bounded_loop iw(launch_context_scope shape)facts lower upper step induction arguments initial results types body geometry
   inductionfacts localfacts resultfacts Checked Induction Arguments Results Initial(contextual_value_tree_admission _ _ _ _ _ _ Body))).
Defined.
Record checked_contextual_value_prefix iw shape facts instructions := {
 contextual_prefix_facts:admission_facts;
 contextual_prefix_budget:N;
 contextual_prefix_total:forall cfg context base env memory fuel,
 launch_context_scope shape context ->check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->memory_initialized_extension base memory ->
 (N.to_nat contextual_prefix_budget<=fuel)%nat ->
 exists remaining local final,eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final)) /\
 admission_environment_models iw cfg(execution_access_context context)base contextual_prefix_facts local /\memory_initialized_extension base final;
}.
Definition empty_contextual_value_prefix iw shape facts :checked_contextual_value_prefix iw shape facts [].
Proof.
 refine{|contextual_prefix_facts:=facts;contextual_prefix_budget:=0%N|}.
 intros cfg context base env memory fuel Scope Context Models Memory Budget;exists fuel,env,memory;auto.
Defined.
Definition compose_contextual_value_prefix iw shape facts instruction instructions
 (first:contextual_instruction_admission iw(launch_context_scope shape)facts instruction)
 (rest:checked_contextual_value_prefix iw shape(contextual_instruction_next _ _ _ _ first)instructions) :
 checked_contextual_value_prefix iw shape facts(instruction::instructions).
Proof.
 refine{|contextual_prefix_facts:=contextual_prefix_facts _ _ _ _ rest;
 contextual_prefix_budget:=N.succ(N.max(contextual_instruction_budget _ _ _ _ first)(contextual_prefix_budget _ _ _ _ rest))|}.
 intros cfg context base env memory fuel Scope Context Models Memory Budget.
 rewrite N2Nat.inj_succ,N2Nat.inj_max in Budget;destruct fuel as[|fuel];[lia|].
 destruct(contextual_instruction_total _ _ _ _ first cfg context base env memory fuel Scope Context Models Memory
 ltac:(pose proof(Nat.le_max_l(N.to_nat(contextual_instruction_budget _ _ _ _ first))(N.to_nat(contextual_prefix_budget _ _ _ _ rest)));lia))
 as[middle[state[Step[Next Initialized]]]].
 destruct(contextual_prefix_total _ _ _ _ rest cfg context base middle state fuel Scope Context Next Initialized
 ltac:(pose proof(Nat.le_max_r(N.to_nat(contextual_instruction_budget _ _ _ _ first))(N.to_nat(contextual_prefix_budget _ _ _ _ rest)));lia))
 as(remaining&local&final&Execute&FinalModels&FinalMemory).
 exists remaining,local,final;split;[|auto].
 cbn[eval_instruction_prefix];rewrite Context;cbn[bind_execution];rewrite Step;exact Execute.
Defined.
Fixpoint certify_contextual_value_prefix iw shape facts instructions {struct instructions} :
 option(checked_contextual_value_prefix iw shape facts instructions).
Proof.
 destruct instructions as[|instruction following];[exact(Some(empty_contextual_value_prefix iw shape facts))|].
 destruct(certify_contextual_value_instruction iw shape facts instruction)as[checked|];[|exact None].
 destruct(certify_contextual_value_prefix iw shape(contextual_instruction_next _ _ _ _ checked)following)as[rest|];[|exact None].
 exact(Some(compose_contextual_value_prefix iw shape facts instruction following checked rest)).
Defined.
