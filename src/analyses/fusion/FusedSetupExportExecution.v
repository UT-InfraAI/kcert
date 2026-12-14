(** The generated setup export completes from the source setup evaluation.
    Its public results have inferred runtime types and fresh identities. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix base.BoundedEnvironment execution.BoundedStructured scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution execution.StructuredInstructionChain execution.ScopedRegionApplication execution.ScopedPairedRegion execution.TerminalValueLoopExecution tiling.TiledRuntimeCallbacks.
From Kcert.Analyses Require Import fusion.FusedSetupExports fusion.FusedPhaseProgram.
Import ListNotations.
Theorem fusion_setup_export_from_source:forall bound truth member exported fuel iw cfg context
 source_parent candidate_parent memory source_local,
 check_execution_context iw context=Returned tt->
 forallb pure_prefix_instruction(fusion_member_setup member)=true->
 completed_instruction_chain fuel iw cfg context(fusion_member_setup member)source_parent memory source_local memory->
 structured_identity_bound_check bound(fold_right RegionDo
 (RegionEnd YieldExit(fusion_member_capture_ids member))(fusion_member_setup member))=true->
 environments_agree_below bound source_parent candidate_parent->
 lookup_scalar candidate_parent truth=Returned(Bits(Integer W1)1%Z)->
 NoDup exported->Forall(fun id=>(bound<=id)%nat)exported->
 (forall id,In id exported->candidate_parent id=None)->length exported=length(fusion_member_captures member)->
 exists values after,
 bind_runtime_values source_parent(fusion_member_capture_ids member)values=Returned source_local/\
 runtime_arguments_check iw(fusion_member_capture_types member)values=true/\
 eval_instruction_in_context iw cfg context(S fuel+length(fusion_member_setup member))
 (eval_region_in_context(S fuel+length(fusion_member_setup member))iw cfg context)
 (fusion_setup_export truth member exported)candidate_parent memory=Returned(after,memory)/\
 bind_runtime_values candidate_parent exported values=Returned after/\
 lookup_bindings after exported=Returned values/\environments_agree_below bound candidate_parent after.
Proof.
 intros bound truth member exported fuel iw cfg context source_parent candidate_parent memory source_local
 Context Pure Setup Bounded Agree Truth Unique Above Fresh Length.
 destruct(completed_fusion_setup_readback _ _ _ _ _ _ _ _ _ Pure Setup)as[_[values[SourceBind[Lookup Types]]]].
 change(runtime_arguments_check iw(fusion_member_capture_types member)values=true)in Types.
 assert(Body:eval_region_in_context(S fuel+length(fusion_member_setup member))iw cfg context YieldExit
 (fusion_member_capture_types member)(fold_right RegionDo
 (RegionEnd YieldExit(fusion_member_capture_ids member))(fusion_member_setup member))source_parent memory=Returned(values,memory)).
 { eapply completed_instruction_chain_region;[exact Context| |].
   - eapply completed_instruction_chain_more_fuel;[exact Setup|lia].
   - apply scoped_yield_known_bindings;[exact Context|exact Lookup|exact Types]. }
 assert(CandidateBody:eval_region_in_context(S fuel+length(fusion_member_setup member))iw cfg context YieldExit
 (fusion_member_capture_types member)(fold_right RegionDo
 (RegionEnd YieldExit(fusion_member_capture_ids member))(fusion_member_setup member))candidate_parent memory=Returned(values,memory)).
 { eapply scoped_region_complete with(scope:=fun id=>(id<bound)%nat);[|exact Agree|exact Body].
   apply(proj1(structured_identity_bound_check_spec _ _))in Bounded;exact Bounded. }
 assert(OutputLength:length exported=length values).
 { rewrite Length;pose proof(runtime_arguments_length _ _ _ Types)as Same;
   unfold fusion_member_capture_types in Same;rewrite length_map in Same;exact Same. }
 destruct(runtime_fresh_results_complete _ _ _ Unique Fresh OutputLength)as[after Bind].
 exists values,after;split;[exact SourceBind|];split;[exact Types|];split.
 - unfold fusion_setup_export,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Truth;cbn[bind_execution].
   unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite scoped_true_scalar_check;cbn[bind_execution].
   rewrite CandidateBody;cbn[Z.eqb check_runtime_region_result check_typed_region_result bind_execution].
   rewrite Types;cbn[bind_execution];rewrite Bind;reflexivity.
 - split;[exact Bind|];split;[eapply successful_runtime_results_readback;exact Bind|].
   eapply fresh_runtime_values_preserve_below;[exact Above|exact Bind].
Qed.
