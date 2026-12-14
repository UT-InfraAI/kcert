(** Exact participant coarsening preserves the caller domain and owned-stage outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence Barrier Trace PhaseAdmission AttributedInvocation NormalizedInvocation.
From Kcert.Framework Require Import SourceInputContract SourceLaunch SourceFamily OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
From Kcert.Forms.coarsen_participants Require Import CoarsenedPreparedPhase CoarsenedPreparedCompletion CoarsenedPreparedLayouts.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch.
Section Stage.
Variable target:baseline_target.
Variable original:normalized_module.
Variable original_selector:kernel_selector.
Variable schema:Kcert.Spec.problem.InputContract.input_contract_schema.
Variable previous:checked_source_stage target original original_selector schema.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:admitted_owned_source_stage target original original_selector schema previous source selector shape.
Variable factor:Z.
Let before_preparation:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before_preparation factor.
Variable layouts:checked_coarsened_entry_layouts _ _ _ _ _ _ preparation.
Definition coarsened_owned_stage:admitted_owned_source_stage target original original_selector schema previous
 (cop_source _ _ _ _ _ _ preparation)selector(coarsened_launch factor shape).
Proof.
 refine{|owned_stage_preparation:=cop_prepared _ _ _ _ _ _ preparation;owned_stage_parameter_preservation:=_|}.
 - rewrite(cop_signature _ _ _ _ _ _ preparation);exact(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before).
 - intros input invocation Caller Initialized.
   destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
   refine(coarsened_prepared_phase_certificate _ _ _ _ _ _ preparation layouts schema _ _ _ _ Original Initialized
    (owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original)).
   apply(proj1(owned_source_domain_transport _ _ _ _ previous _ _ _ before_preparation
   (owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before)input));exact Caller.
Defined.
Theorem coarsened_owned_stage_signature:
 decoded_function_parameters(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ coarsened_owned_stage))=
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation).
Proof. exact(cop_signature _ _ _ _ _ _ preparation). Qed.
Theorem coarsened_owned_stage_refines:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ coarsened_owned_stage input memory->owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
 destruct(coarsened_prepared_retired_output _ _ _ _ _ _ preparation _ _ _ Original Initialized
 (phase_operational _(owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original))_ _ _ Run Finished)
 as[old_schedule[old_final[old_events[OldRun[OldFinished Equal]]]]].
 exists old_invocation,old_schedule,old_final,old_events;split;[exact Original|];split;[exact OldRun|];split;[exact OldFinished|].
 eapply byte_memory_equiv_trans;[exact Equal|exact Result].
Qed.
End Stage.
