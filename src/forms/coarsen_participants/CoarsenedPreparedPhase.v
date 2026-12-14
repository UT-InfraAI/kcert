(** Actual owned coarsening transports ordered traces and constructs the
    complete phase certificate from the source certificate and finite layouts. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier Trace Progress PhaseAdmission OperationalConfluence NormalizedInvocation.
From Kcert.Analyses Require Import coarsen.CoarsenedOwnerProjection execution.OwnerProjectedTrace.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoarsenedPreparedSimulation.
From Kcert.Forms.coarsen_participants Require Import CoarsenedPreparedAdmission CoarsenedPreparedLayouts.

Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:BinNums.Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.

Theorem coarsened_prepared_trace_order:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 phase_source_certificate(prepared_initial original) ->
 forall schedule state events,run_trace schedule(prepared_initial candidate)=Returned(state,events) ->phase_ordered_trace events.
Proof.
 intros input original candidate Old New Certificate schedule state events Run.
 destruct(coarsened_prepared_run_trace_simulation _ _ _ _ _ _ preparation _ _ _ Old New(phase_operational _ Certificate))
 as[staged[Metadata Simulation]].
 destruct(Simulation _ _ _ Run)as[source_schedule[source_final[source_events[Source[Projected Complete]]]]].
 eapply(owner_projected_phase_order(coarsened_owner factor)(fun block=>block)(coarsened_owner_block factor));
 [exact Projected|exact(phase_source_order _ Certificate _ _ _ Source)].
Qed.

Theorem coarsened_prepared_phase_certificate:forall
 (layouts:checked_coarsened_entry_layouts _ _ _ _ _ _ preparation)schema input original candidate,
 owned_source_callers _ _ _ _ schema before input ->
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 phase_source_certificate(prepared_initial original) ->phase_source_certificate(prepared_initial candidate).
Proof.
 intros layouts schema input original candidate Caller Old New Certificate.
 refine{|phase_operational:=_;phase_source_layouts:=_;phase_source_order:=_|}.
 - exact(coarsened_prepared_operational_certificate _ _ _ _ _ _ preparation _ _ _ Old New(phase_operational _ Certificate)).
 - intros state Reach;exact(proj2(coarsened_prepared_reachable_uniform_layouts _ _ _ _ _ _ preparation layouts schema input candidate Caller New state Reach)).
 - eapply coarsened_prepared_trace_order;[exact Old|exact New|exact Certificate].
Qed.
End Preparation.
