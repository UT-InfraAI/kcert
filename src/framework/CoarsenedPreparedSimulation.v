(** The actual owned preparations supply all metadata for the complete prefix
    simulation. The retained source setup is part of the matching schedule. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress
 OperationalConfluence NormalizedInvocation StaticAttributions.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedCellState coarsen.CoarsenedWholeCells coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedInitialCell coalesce.CoalescedPoolInitialization coarsen.CoarsenedTraceSimulation coarsen.CoarsenedOwnerProjection execution.OwnerProjectedTrace coalesce.CoalescedReachability scheduling.WorkgroupMemoryContext scheduling.WorkgroupEntryTransport rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoarsenedPreparedMemory CoarsenedPreparedCells CoalescedPreparedSimulation CoalescedInvocationInitialization.
Import ListNotations.

Theorem owned_prepared_initial_nonprivate:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation ->
 memory_nonprivate_domains(collective_memory(prepared_initial invocation)).
Proof.
 intros target source selector shape preparation input invocation Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 rewrite(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Prepared).
 apply workgroup_initial_memory_nonprivate;exact Global.
Qed.

Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.
Let bound:=normalized_rewrite_fresh_base(cop_function _ _ _ _ _ _ preparation).
Let phase:=checked_source_phase _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation).
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let entries:=map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before))++
 map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)).
Definition coarsened_preparation_parents candidate index:=
 coarsened_parent_entry bound(coalesced_entry_at(collective_threads(prepared_initial candidate))index).
Definition coarsened_preparation_setups staged index member:=coalesced_entry_at staged(coarsened_source_index factor index member).
Definition coarsened_preparation_roots original index member:=
 coalesced_entry_at(collective_threads(prepared_initial original))(coarsened_source_index factor index member).
Definition coarsened_preparation_cells candidate staged:=
 coarsened_whole_cells bound limits cfg factor shape phase(coarsened_preparation_parents candidate)(coarsened_preparation_setups staged).
Definition coarsened_preparation_metadata original candidate staged:=forall index,
 (index<Z.to_nat(launch_participant_count(coarsened_launch factor shape)))%nat ->
 coarsened_cell_setup bound limits factor shape(launch_participant_context(coarsened_launch factor shape)(Z.of_nat index))phase
 (coarsened_preparation_parents candidate index)(coarsened_preparation_roots original index)(coarsened_preparation_setups staged index).

Theorem coarsened_prepared_run_trace_simulation:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 exists staged,coarsened_preparation_metadata original candidate staged /\
 forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events) ->
 exists source_schedule source_final source_events,
 run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events) /\
 owner_projected_trace(coarsened_owner factor)(fun block=>block)source_events events /\
 reachable_collective(prepared_initial original)source_final /\
 coarsened_preparation_cells candidate staged(collective_threads source_final)(collective_threads final) /\
 collective_memory final=collective_memory source_final /\memory_nonprivate_domains(collective_memory source_final).
Proof.
 intros input original candidate Old New Certificate.
 destruct(coarsened_preparation_initialized_cells target source selector shape before factor preparation input original candidate Certificate Old New)
 as[staged[prefix[Setup[Ready[Memory[Cells Metadata]]]]]].
 set(ready:=with_collective(prepared_initial original)staged(collective_memory(prepared_initial original))(collective_publications(prepared_initial original)))in *.
 destruct(coarsened_prepared_pool_orders _ _ _ _ _ _ _ _ _ _ Old New)as[OldOrder NewOrder].
 assert(AllMetadata:coarsened_preparation_metadata original candidate staged).
 { intros index Range.
   destruct(coalesced_pool_lookup_exists(collective_threads(prepared_initial candidate))index
   ltac:(rewrite(coalesced_pool_order_length _ _ NewOrder);exact Range))as[physical Selected].
   pose proof(Metadata index physical Selected)as Facts.
   rewrite(coalesced_pool_order_context _ _ _ _ NewOrder Selected)in Facts.
   unfold coarsened_preparation_parents,coarsened_preparation_roots,coarsened_preparation_setups.
   rewrite(coalesced_entry_at_lookup _ _ _ Selected);exact Facts. }
 exists staged;split;[exact AllMetadata|];intros schedule final events Run.
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Old)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ New)as[NewSettings NewCapabilities].
 assert(Domains:memory_nonprivate_domains(collective_memory ready)).
 { unfold ready;cbn[with_collective collective_memory];eapply owned_prepared_initial_nonprivate;exact Old. }
 destruct(coarsened_actual_prefix_simulated bound limits cfg factor shape phase entries
 (coarsened_preparation_parents candidate)(coarsened_preparation_roots original)(coarsened_preparation_setups staged)
 (prepared_initial original)Certificate(checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation))AllMetadata
 schedule ready(prepared_initial candidate)final events Ready ltac:(exact OldSettings)NewSettings
 ltac:(unfold ready;cbn[with_collective collective_capabilities];rewrite OldCapabilities,NewCapabilities;reflexivity)
 Memory Domains Cells Run)as[suffix[source_final[source_events[Source[Projected Complete]]]]].
 exists(prefix++suffix),source_final,source_events;split.
 - rewrite run_trace_append,Setup;cbn[bind_execution];rewrite Source;reflexivity.
 - split;[exact Projected|exact Complete].
Qed.
Theorem coarsened_prepared_reachable_simulated:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 forall state,reachable_collective(prepared_initial candidate)state ->
 exists staged source_state,coarsened_preparation_metadata original candidate staged /\
 reachable_collective(prepared_initial original)source_state /\
 coarsened_preparation_cells candidate staged(collective_threads source_state)(collective_threads state) /\
 collective_memory state=collective_memory source_state /\memory_nonprivate_domains(collective_memory source_state).
Proof.
 intros input original candidate Old New Certificate state Reach.
 destruct(coarsened_prepared_run_trace_simulation input original candidate Old New Certificate)as[staged[Metadata Simulation]].
 destruct(reachable_collective_has_trace _ _ Reach)as[schedule[events Run]].
 destruct(Simulation _ _ _ Run)as[source_schedule[source_final[source_events[Source[Projected Complete]]]]].
 exists staged,source_final;split;[exact Metadata|exact Complete].
Qed.
End Preparation.
