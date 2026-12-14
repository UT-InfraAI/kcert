(** Actual preparations close the complete execution-prefix state simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace TraceAdmission PhaseAdmission
 StaticAttributions AttributedInvocation NormalizedInvocation Invocation LaunchCoverage Progress OperationalConfluence.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedMemoryRelation coalesce.CoalescedPoolInitialization memory.RootViewProvenance collective.RootViewCollective.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool CoalescedSourceProvenance CoalescedInvocationInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReachability.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedTraceOrdering.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPreparedTraces.
From Kcert.Framework Require Import CoalescedPreparedSimulation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPreparedLayouts CoalescedPreparedFrontiers.
From Kcert.Framework Require Import CoalescedPreparedAccess CoalescedPreparedStateAccess.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let roots:=map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)).
Let setup:=normalized_rewrite_fresh_base(cwp_function _ _ _ _ _ _ preparation).
Theorem coalesced_prepared_trace_order:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->phase_source_certificate(prepared_initial original_invocation)->
 forall schedule state events,run_trace schedule(prepared_initial parent_invocation)=Returned(state,events)->phase_ordered_trace events.
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate schedule state events Run.
 destruct(coalesced_prepared_run_trace_simulation _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment(phase_operational _ Certificate))
 as[pairs[Collected[Layout Simulation]]].
 destruct(Simulation _ _ _ Run)as[original_schedule[original_state[original_events[SourceRun[Aligned[Pool Memory]]]]]].
 pose proof(reference_trace_initial_accesses_valid _ _ _ _ _(run_trace_reference_memory _ _ _ _ SourceRun))as OldValid.
 pose proof(reference_trace_initial_accesses_valid _ _ _ _ _(run_trace_reference_memory _ _ _ _ Run))as NewValid.
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Parent)as[NewSettings NewCapabilities].
 rewrite OldSettings in OldValid;rewrite NewSettings in NewValid.
 eapply coalesced_phase_trace_order_transport with(old_memory:=collective_memory(prepared_initial original_invocation))
 (new_memory:=collective_memory(prepared_initial parent_invocation));
 [exact(cwp_launch _ _ _ _ _ _ preparation)|exact Layout| |exact Aligned|exact OldValid|exact NewValid|].
 - eapply coalesced_prepared_reachable_disjoint;[exact Parent|constructor].
 - exact(phase_source_order _ Certificate _ _ _ SourceRun).
Qed.
Theorem coalesced_prepared_phase_certificate:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->phase_source_certificate(prepared_initial original_invocation)->
 phase_source_certificate(prepared_initial parent_invocation).
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate.
 refine{|phase_operational:=_;phase_source_layouts:=_;phase_source_order:=_|}.
 - exact(coalesced_prepared_operational_certificate _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment(phase_operational _ Certificate)).
 - exact(coalesced_prepared_reachable_layouts _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment Certificate).
 - eapply coalesced_prepared_trace_order;[exact Original|exact Parent|exact Alignment|exact Certificate].
Qed.
End Preparation.
