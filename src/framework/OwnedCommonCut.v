(** Exact owned-stage refinement can use a common reachable state. A pass
    establishes the common state from its own compiled transformation law. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress OperationalConfluence BlockCommutation PhaseAdmission NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage.
From Kcert.Spec.machine Require Import CommonCut.

Section Owned.
Context target original original_selector schema(previous:checked_source_stage target original original_selector schema)
 first first_selector first_shape(before:admitted_owned_source_stage target original original_selector schema previous first first_selector first_shape)
 second second_selector second_shape(after:admitted_owned_source_stage target original original_selector schema previous second second_selector second_shape).
Hypothesis Common:forall input first_invocation second_invocation,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_prepare _ _ _ _ _ _ _ _ before input=Returned first_invocation->
 owned_stage_prepare _ _ _ _ _ _ _ _ after input=Returned second_invocation->
 exists cut,reachable_collective(prepared_initial first_invocation)cut /\reachable_collective(prepared_initial second_invocation)cut.
Theorem owned_common_cut_refinement:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ after input memory->owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 pose(FirstCertificate:=owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Prepared).
 pose(SecondCertificate:=owned_stage_certificate _ _ _ _ _ _ _ _ after _ _ Caller Initialized).
 destruct(Common _ _ _ Caller Prepared Initialized)as[cut[FirstCut SecondCut]].
 destruct(owned_stage_outcome_exists _ _ _ _ _ _ _ _ before input Caller)
 as[reference[reference_invocation[reference_schedule[reference_final[reference_events[ReferencePrepared[ReferenceRun[ReferenceFinished ReferenceResult]]]]]]]].
 rewrite Prepared in ReferencePrepared;injection ReferencePrepared as Same;subst reference_invocation.
 pose proof(admitted_common_cut_finished_results _ _(phase_operational _ FirstCertificate)(phase_operational _ SecondCertificate)cut reference_final final
 FirstCut SecondCut(run_trace_reachable _ _ _ _ _(ReachInitial _)ReferenceRun)ReferenceFinished
 (run_trace_reachable _ _ _ _ _(ReachInitial _)Run)Finished)as Equal.
 destruct Equal as[Settings[Capabilities[Threads[Memory Publications]]]].
 exists prior,reference_schedule,reference_final,reference_events;split;[exact Prepared|];split;[exact ReferenceRun|];split;[exact ReferenceFinished|].
 eapply byte_memory_equiv_trans;[|exact Result].
 intros id.
 rewrite(owned_stage_result_retirement_frame _ _ _ _ _ _ _ _ before input prior reference_final id Prepared),
 (owned_stage_result_retirement_frame _ _ _ _ _ _ _ _ after input invocation final id Initialized).
 exact(caller_result_equiv input _ _ Memory id).
Qed.
End Owned.
