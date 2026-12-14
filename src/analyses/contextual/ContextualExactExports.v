(** Exact facts cross typed capture scopes. Index ranges and constants stay
    available after the scope exports its results. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.ExactExportFacts contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl readonly.ReadonlyRegion prefix.PrefixExecution admission.ConditionalAdmission execution.ScopedRegionApplication execution.StructuredEquality fusion.FusedSourceDecode.
Import ListNotations.
Definition admission_copy_exports:=Kcert.Analyses.admission.ExactExportFacts.admission_copy_exports.
Theorem admission_copy_exports_sound:forall results operands facts source next iw cfg context base env inner values,
 admission_copy_exports facts results source operands=Some next->
 admission_environment_models iw cfg context base facts env->admission_environment_models iw cfg context base source inner->
 lookup_bindings inner operands=Returned values->
 exists local,bind_runtime_values env results values=Returned local/\admission_environment_models iw cfg context base next local.
Proof. exact Kcert.Analyses.admission.ExactExportFacts.admission_copy_exports_sound. Qed.
Fixpoint readonly_primitive_chain_budget iw scope facts instructions final
 (tree:contextual_readonly_primitive_prefix iw scope facts instructions final):N:=match tree with
 |ReadonlyPrimitivePrefixEnd _ _ _=>1%N
 |ReadonlyPrimitivePrefixStep _ _ _ _ _ _ first _ _ rest=>N.succ(N.max(contextual_instruction_budget _ _ _ _ first)
 (readonly_primitive_chain_budget _ _ _ _ _ rest))end.
Theorem readonly_primitive_chain_total:forall iw scope facts instructions final
 (tree:contextual_readonly_primitive_prefix iw scope facts instructions final)cfg context base env memory fuel,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts env->memory_initialized_extension base memory->
 (N.to_nat(readonly_primitive_chain_budget _ _ _ _ _ tree)<=fuel)%nat->
 exists remaining local,eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,memory))/\
 admission_environment_models iw cfg(execution_access_context context)base final local/\(0<remaining)%nat.
Proof.
 intros iw scope facts instructions final tree;induction tree as[facts|facts instruction instructions final checked Primitive Readonly tree IHtree];intros cfg context base env memory fuel Scope Context Models Extension Budget.
 - cbn[readonly_primitive_chain_budget]in Budget;exists fuel,env;repeat split;try assumption;try reflexivity;cbn in Budget;lia.
 - cbn[readonly_primitive_chain_budget]in Budget;rewrite N2Nat.inj_succ,N2Nat.inj_max in Budget.
   destruct fuel as[|fuel];[lia|].
   destruct(contextual_instruction_total _ _ _ _ checked cfg context base env memory fuel Scope Context Models Extension
   ltac:(pose proof(Nat.le_max_l(N.to_nat(contextual_instruction_budget _ _ _ _ checked))
    (N.to_nat(readonly_primitive_chain_budget _ _ _ _ _ tree)));lia))as[local[state[Step[Next State]]]].
   assert(Same:state=memory)by(eapply readonly_primitive_memory;[exact Readonly|exact Step]);subst state.
   destruct(IHtree cfg context base local memory fuel Scope Context Next Extension
   ltac:(pose proof(Nat.le_max_r(N.to_nat(contextual_instruction_budget _ _ _ _ checked))
    (N.to_nat(readonly_primitive_chain_budget _ _ _ _ _ tree)));lia))as[remaining[terminal[Rest[Terminal Positive]]]].
   exists remaining,terminal;split;[cbn[eval_instruction_prefix];rewrite Context;cbn[bind_execution];rewrite Step;cbn[bind_execution];exact Rest|auto].
Qed.
Section Export.
Variable iw:index_width.
Variable scope:thread_execution_context->Prop.
Variable facts:admission_facts.
Variable condition:nat.
Variable results:list nat.
Variable types:list runtime_type.
Variable instructions:list structured_instruction.
Variable operands:list nat.
Variable checked:checked_readonly_primitive_prefix iw scope facts instructions.
Let finalfacts:=readonly_primitive_final_facts _ _ _ _ checked.
Variable next:admission_facts.
Hypothesis Boolean:admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true.
Hypothesis Typed:admission_runtime_operands_check finalfacts operands types=true.
Hypothesis Copy:admission_copy_exports facts results finalfacts operands=Some next.
Definition contextual_exact_exports:contextual_instruction_admission iw scope facts
 (IfInstruction condition results types(fold_right RegionDo(RegionEnd YieldExit operands)instructions)
 (fold_right RegionDo(RegionEnd YieldExit operands)instructions)).
Proof.
 refine{|contextual_instruction_budget:=readonly_primitive_chain_budget _ _ _ _ _(readonly_primitive_prefix_tree _ _ _ _ checked);
 contextual_instruction_next:=next|}.
 intros cfg context base env memory fuel Scope Context Models Extension Budget.
 destruct(readonly_primitive_chain_total _ _ _ _ _(readonly_primitive_prefix_tree _ _ _ _ checked)
 cfg context base env memory fuel Scope Context Models Extension Budget)as[remaining[inner[Prefix[Inner Positive]]]].
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _ Typed Inner)as[values[Values Defined]].
 destruct(admission_copy_exports_sound results operands facts finalfacts next iw cfg(execution_access_context context)base env inner values Copy Models Inner Values)as[local[Bind Local]].
 assert(Body:eval_region_in_context fuel iw cfg context YieldExit types
 (fold_right RegionDo(RegionEnd YieldExit operands)instructions)env memory=Returned(values,memory)).
 { rewrite region_prefix_execution,Prefix;cbn[bind_execution].
   destruct remaining;[lia|];cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb];
   unfold check_runtime_region_result,check_typed_region_result;rewrite Values;cbn[bind_execution];
   rewrite(defined_runtime_arguments_checked _ _ _ Defined);reflexivity. }
 destruct(admitted_boolean_lookup _ _ _ _ _ _ _ Boolean Models)as[bits[Condition Bits]].
 exists local,memory;split;[|auto].
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution];
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite Bits.
 destruct(bits=?0)%Z;rewrite Body;unfold check_typed_region_result;cbn[bind_execution];
 rewrite(defined_runtime_arguments_checked _ _ _ Defined);cbn[bind_execution];rewrite Bind;reflexivity.
Defined.
End Export.
Definition certify_contextual_exact_exports iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))facts instruction:
 option(contextual_instruction_admission iw scope facts instruction).
Proof.
 destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
 all:lazymatch goal with|-option(contextual_instruction_admission _ _ _(IfInstruction _ _ _ _ _))=>idtac|_=>exact None end.
 destruct(structured_region_eq_dec yes no)as[Same|Different];[subst no|exact None].
 destruct(fusion_split_readonly_setup yes)as[prefix tail]eqn:Split.
 destruct tail as[kind operands|instruction following];[|exact None].
 destruct kind;[|exact None].
 destruct(certify_readonly_primitive_prefix iw scope checker facts prefix)as[checked|];[|exact None].
 destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
 destruct(admission_runtime_operands_check(readonly_primitive_final_facts _ _ _ _ checked)operands types)eqn:Typed;[|exact None].
 destruct(admission_copy_exports facts results(readonly_primitive_final_facts _ _ _ _ checked)operands)as[next|]eqn:Copy;[|exact None].
 destruct(structured_region_eq_dec yes(fold_right RegionDo(RegionEnd YieldExit operands)prefix))as[Exact|Different];[subst yes|exact None].
 exact(Some(contextual_exact_exports iw scope facts condition results types prefix operands checked next Boolean Typed Copy)).
Defined.
