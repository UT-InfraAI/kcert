(** Every complete coarsened execution has a complete original execution with
    exactly the same final memory. Completion follows from shared admission. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence StaticScratch AttributedInvocation Interleaving Barrier Trace Progress OperationalConfluence NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Forms.coarsen_participants Require Import CoarsenedCellSafety.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoarsenedPreparedSimulation.
From Kcert.Forms.coarsen_participants Require Import CoarsenedPreparedAdmission.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:BinNums.Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.

Theorem coarsened_prepared_complete_execution:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 exists schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events) /\collective_finished final.
Proof.
 intros input original candidate Old New Certificate.
 destruct(admitted_complete_reference_exists _
 (coarsened_prepared_operational_certificate _ _ _ _ _ _ preparation _ _ _ Old New Certificate))
 as[schedule[final[events[Run[Finished Rest]]]]];exists schedule,final,events;auto.
Qed.

Theorem coarsened_prepared_complete_refinement:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events) ->collective_finished final ->
 exists source_schedule source_final source_events,
 run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events) /\
 collective_finished source_final /\collective_memory final=collective_memory source_final.
Proof.
 intros input original candidate Old New Certificate schedule final events Run Finished.
 destruct(coarsened_prepared_run_trace_simulation _ _ _ _ _ _ preparation _ _ _ Old New Certificate)as[staged[Metadata Simulation]].
 destruct(Simulation _ _ _ Run)as[source_schedule[source_final[source_events[Source[Projected[Ready[Cells[Memory Domains]]]]]]]].
 exists source_schedule,source_final,source_events;split;[exact Source|];split;[|exact Memory].
 eapply coarsened_whole_finished;[exact(cop_launch _ _ _ _ _ _ preparation)|exact Cells|exact Finished].
Qed.
Theorem coarsened_prepared_retired_output:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events) ->collective_finished final ->
 exists source_schedule source_final source_events,
 run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events) /\collective_finished source_final /\
 byte_memory_equiv
 (caller_result input(retire_scratch(collective_memory source_final)(invocation_reservations(input_instances(owned_source_input _ _ _ _ before input)))))
 (caller_result input(retire_scratch(collective_memory final)(invocation_reservations(input_instances(owned_source_input _ _ _ _ after input))))).
Proof.
 intros input original candidate Old New Certificate schedule final events Run Finished.
 destruct(coarsened_prepared_complete_refinement _ _ _ Old New Certificate _ _ _ Run Finished)
 as[source_schedule[source_final[source_events[Source[Done Memory]]]]].
 exists source_schedule,source_final,source_events;split;[exact Source|];split;[exact Done|];intro id.
 rewrite(owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ Old),
 (owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ New),Memory;exact(byte_memory_equiv_refl _ id).
Qed.
End Preparation.
