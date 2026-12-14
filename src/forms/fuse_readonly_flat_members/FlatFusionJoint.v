(** A finite scope plan replaces the actual fused loop, with source-derived entry facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.NormalizedSourceRewrite execution.RuntimeResultReadFrames execution.StructuredInstructionChain fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupFrames readonly.ReadonlyRegion readonly.ReadonlyScopePlan readonly.ReadonlyScopePlanExecution.
From Kcert.Analyses Require Import readonly.ReadonlyScopePlanReadonly.

Import ListNotations.
Definition flat_fusion_scope_ids bound phase:=let ids:=fusion_phase_ids bound phase in
 bound::(runtime_prefix_result_ids(fusion_phase_setup bound phase)++
 fusion_ids_induction ids::fusion_ids_first_arguments ids++fusion_ids_second_arguments ids).
Definition flat_fusion_scope_fresh bound phase:=S(fold_right Nat.max 0%nat(flat_fusion_scope_ids bound phase)).
Theorem flat_fusion_scope_ids_below:forall bound phase id,
 In id(flat_fusion_scope_ids bound phase)->(id<flat_fusion_scope_fresh bound phase)%nat.
Proof.
 intros bound phase id Member;unfold flat_fusion_scope_fresh.
 pose proof(normalized_rewrite_fold_max_bound _ _ Member);lia.
Qed.
Theorem flat_fusion_source_bound:forall bound phase,(bound<=flat_fusion_scope_fresh bound phase)%nat.
Proof. intros;pose proof(flat_fusion_scope_ids_below bound phase bound ltac:(left;reflexivity));lia. Qed.
Theorem flat_fusion_prepared_fresh:forall bound phase fuel iw cfg context parent prepared memory,
 check_execution_context iw context=Returned tt->fusion_environment_bounded bound parent->
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 RenamedReadonlyCaptures.fresh_above_bound(flat_fusion_scope_fresh bound phase)prepared.
Proof.
 intros bound phase fuel iw cfg context parent prepared memory Context Bounded Setup.
 eapply fusion_chain_bounded;[exact Context|exact Setup|exact Bounded|apply flat_fusion_source_bound|].
 apply Forall_forall;intros id Member;apply flat_fusion_scope_ids_below;right;apply in_or_app;left;exact Member.
Qed.
Theorem flat_fusion_loop_arguments_below:forall bound phase,
 identities_below(flat_fusion_scope_fresh bound phase)
 (fusion_ids_induction(fusion_phase_ids bound phase)::fusion_ids_first_arguments(fusion_phase_ids bound phase)++fusion_ids_second_arguments(fusion_phase_ids bound phase)).
Proof.
 intros;apply Forall_forall;intros id Member;apply flat_fusion_scope_ids_below;right;apply in_or_app;right;exact Member.
Qed.
Record checked_flat_fusion_joint bound phase:={
 ffj_scope:checked_readonly_scope_pair(flat_fusion_scope_fresh bound phase)(fusion_joint_body bound phase);
 ffj_condition:rsp_condition _ _ ffj_scope=fusion_ids_truth(fusion_phase_ids bound phase);
 ffj_types:rsm_types(rsp_first _ _ ffj_scope)++rsm_types(rsp_second _ _ ffj_scope)=
 fusion_member_types(fusion_phase_first phase)++fusion_member_types(fusion_phase_second phase)
}.
Definition certify_flat_fusion_joint bound phase:option(checked_flat_fusion_joint bound phase).
Proof.
 destruct(certify_readonly_scope_pair(flat_fusion_scope_fresh bound phase)(fusion_joint_body bound phase))as[plan|];[|exact None].
 destruct(Nat.eqb(rsp_condition _ _ plan)(fusion_ids_truth(fusion_phase_ids bound phase)))eqn:Condition;[|exact None].
 destruct(list_equalb runtime_type_eqb(rsm_types(rsp_first _ _ plan)++rsm_types(rsp_second _ _ plan))
 (fusion_member_types(fusion_phase_first phase)++fusion_member_types(fusion_phase_second phase)))eqn:Types;[|exact None].
 refine(Some{|ffj_scope:=plan;ffj_condition:=_;ffj_types:=_|}).
 - apply Nat.eqb_eq;exact Condition.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
Defined.
Definition flat_fusion_joint bound phase(plan:checked_flat_fusion_joint bound phase):=
 let ids:=fusion_phase_ids bound phase in let member:=fusion_phase_first phase in
 let rename:=fusion_exported_id(fusion_member_capture_ids member)(fusion_ids_first_exports ids)in
 ForInstruction(rename(fusion_member_lower member))(rename(fusion_member_upper member))(rename(fusion_member_step member))
 (fusion_ids_induction ids)(fusion_ids_first_arguments ids++fusion_ids_second_arguments ids)
 (fusion_exported_ids member(fusion_ids_first_exports ids)(fusion_member_initial member)++
 fusion_exported_ids(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_member_initial(fusion_phase_second phase)))
 (fusion_ids_first_results ids++fusion_ids_second_results ids)
 (fusion_member_types member++fusion_member_types(fusion_phase_second phase))
 (readonly_scope_plan_candidate _ _(ffj_scope _ _ plan)).
Theorem flat_fusion_joint_readonly:forall bound phase(plan:checked_flat_fusion_joint bound phase),
 readonly_instructionb(flat_fusion_joint _ _ plan)=true.
Proof. intros;unfold flat_fusion_joint;cbn[readonly_instructionb];apply readonly_scope_plan_candidate_readonly. Qed.
Theorem flat_fusion_joint_from_completed_setup:
 forall bound phase(plan:checked_flat_fusion_joint bound phase)iw cfg context setup_fuel old_fuel parent prepared after memory,
 check_execution_context iw context=Returned tt->fusion_environment_bounded bound parent->
 completed_instruction_chain setup_fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(fusion_ids_truth(fusion_phase_ids bound phase))=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context old_fuel(eval_region_in_context old_fuel iw cfg context)
 (fusion_joint_instruction bound phase)prepared memory=Returned(after,memory)->
 exists candidate_fuel,eval_instruction_in_context iw cfg context candidate_fuel(eval_region_in_context candidate_fuel iw cfg context)
 (flat_fusion_joint _ _ plan)prepared memory=Returned(after,memory).
Proof.
 intros bound phase plan iw cfg context setup_fuel old_fuel parent prepared after memory Context Bounded Setup Truth Execute.
 pose proof(flat_fusion_prepared_fresh _ _ _ _ _ _ _ _ _ Context Bounded Setup)as Empty.
 set(new_fuel:=Nat.max old_fuel(readonly_scope_plan_cost _ _(ffj_scope _ _ plan))).
 assert(PlanTruth:lookup_scalar prepared(rsp_condition _ _(ffj_scope _ _ plan))=Returned(Bits(Integer W1)1%Z)).
 { rewrite(ffj_condition _ _ plan);exact Truth. }
 pose proof(flat_fusion_loop_arguments_below bound phase)as Arguments.
 pose proof(ffj_types _ _ plan)as Types.
 exists new_fuel.
 unfold flat_fusion_joint,fusion_joint_instruction in *;cbn in Execute|-*.
 rewrite<-Types.
 eapply readonly_scope_plan_actual_for with(source_fuel:=old_fuel);try eassumption.
 - unfold new_fuel;apply Nat.le_max_l.
 - unfold new_fuel;apply Nat.le_max_r.
 - rewrite Types;exact Execute.
Qed.
