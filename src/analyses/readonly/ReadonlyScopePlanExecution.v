(** A checked finite source plan supplies every static premise of exact execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment vector.VectorScalarRenaming execution.RuntimeResultReadFrames memory.RenamedReadonlyChains memory.RenamedReadonlyCaptures memory.RenamedReadonlyScopeBody readonly.ReadonlyScopeSequentialCombination readonly.ReadonlyScopeLoop.
From Kcert.Analyses Require Import readonly.ReadonlyScopePlan.
Import ListNotations.
Definition readonly_scope_plan_candidate fresh source(plan:checked_readonly_scope_pair fresh source):=
 let bound:=readonly_scope_pair_bound(rsp_first _ _ plan)(rsp_second _ _ plan)in
 renamed_common_scope(rsp_condition _ _ plan)
 (vector_lane_rename bound fresh 0(readonly_scope_local_ids(rsp_first _ _ plan)))
 (vector_lane_rename bound fresh 1(readonly_scope_local_ids(rsp_second _ _ plan)))
 (rsm_arguments(rsp_first _ _ plan))(rsm_arguments(rsp_second _ _ plan))
 (rsm_input_types(rsp_first _ _ plan))(rsm_input_types(rsp_second _ _ plan))
 (rsm_operands(rsp_first _ _ plan))(rsm_operands(rsp_second _ _ plan))
 (rsp_left_mapped _ _ plan)(rsp_right_mapped _ _ plan)
 (rsm_outputs(rsp_first _ _ plan))(rsm_outputs(rsp_second _ _ plan)).
Definition readonly_scope_plan_cost fresh source(plan:checked_readonly_scope_pair fresh source):=
 (2+length(interleave_primitive_chains(rsp_left_mapped _ _ plan)(rsp_right_mapped _ _ plan)))%nat.
Theorem readonly_scope_plan_complete:forall fresh source(plan:checked_readonly_scope_pair fresh source)
 fuel iw cfg context parent memory values final,
 check_execution_context iw context=Returned tt->fresh_above_bound fresh parent->
 lookup_scalar parent(rsp_condition _ _ plan)=Returned(Bits(Integer W1)1%Z)->
 eval_region_in_context fuel iw cfg context YieldExit(rsm_types(rsp_first _ _ plan)++rsm_types(rsp_second _ _ plan))
 source parent memory=Returned(values,final)->
 final=memory/\eval_region_in_context(readonly_scope_plan_cost _ _ plan)iw cfg context YieldExit
 (rsm_types(rsp_first _ _ plan)++rsm_types(rsp_second _ _ plan))(readonly_scope_plan_candidate _ _ plan)parent memory=Returned(values,final).
Proof.
 intros fresh source plan fuel iw cfg context parent memory values final Context Empty Truth Execute.
 destruct plan as[condition first second Exact Fresh LeftArgs RightArgs LeftOutputs RightOutputs LeftResults Separate RightBound left_mapped right_mapped LeftChecked RightChecked].
 cbn[rsp_condition rsp_first rsp_second rsp_left_mapped rsp_right_mapped]in *.
 unfold readonly_scope_plan_candidate,readonly_scope_plan_cost;cbn.
 rewrite Exact in Execute.
 eapply renamed_common_scope_from_sequential_source;try eassumption.
Qed.
Theorem readonly_scope_plan_actual_for:
 forall fresh source(plan:checked_readonly_scope_pair fresh source)source_fuel target_fuel iw cfg context parent
 lower upper step induction arguments initial results memory local final,
 check_execution_context iw context=Returned tt->fresh_above_bound fresh parent->
 lookup_scalar parent(rsp_condition _ _ plan)=Returned(Bits(Integer W1)1%Z)->
 identities_below fresh(induction::arguments)->(source_fuel<=target_fuel)%nat->
 (readonly_scope_plan_cost _ _ plan<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results(rsm_types(rsp_first _ _ plan)++rsm_types(rsp_second _ _ plan))source)
 parent memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results(rsm_types(rsp_first _ _ plan)++rsm_types(rsp_second _ _ plan))
 (readonly_scope_plan_candidate _ _ plan))parent memory=Returned(local,final).
Proof.
 intros fresh source plan source_fuel target_fuel iw cfg context parent lower upper step induction arguments initial results memory local final
 Context Empty Truth Args Fuel Budget Execute.
 destruct plan as[condition first second Exact Fresh LeftArgs RightArgs LeftOutputs RightOutputs LeftResults Separate RightBound left_mapped right_mapped LeftChecked RightChecked].
 cbn[rsp_condition rsp_first rsp_second rsp_left_mapped rsp_right_mapped]in *.
 unfold readonly_scope_plan_candidate,readonly_scope_plan_cost in *;cbn in *.
 rewrite Exact in Execute.
 eapply combined_scope_actual_for_instruction with(source_fuel:=source_fuel)
 (right_results:=rsm_results second)(left_fallback:=rsm_fallback first)(right_fallback:=rsm_fallback second);try eassumption.
Qed.
