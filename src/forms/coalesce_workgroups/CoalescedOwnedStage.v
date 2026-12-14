(** Exact coalescing preserves the caller domain and owned-stage outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence Barrier Trace PhaseAdmission AttributedInvocation NormalizedInvocation.
From Kcert.Framework Require Import SourceInputContract SourceLaunch SourceFamily OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPreparedPhase CoalescedPreparedOutput.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch.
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
Variable groups:Z.
Let before_preparation:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before_preparation groups.
Hypothesis Alignment:config_alignment(source_contract_memory target)Store32=4%Z.
Definition coalesced_owned_stage:admitted_owned_source_stage target original original_selector schema previous
 (cwp_source _ _ _ _ _ _ preparation)selector(coalesced_launch groups shape).
Proof.
 refine{|owned_stage_preparation:=cwp_prepared _ _ _ _ _ _ preparation;owned_stage_parameter_preservation:=_|}.
 - rewrite(cwp_signature _ _ _ _ _ _ preparation);exact(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before).
 - intros input invocation Caller Initialized.
   destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
   exact(coalesced_prepared_phase_certificate _ _ _ _ _ _ preparation _ _ _ Original Initialized Alignment
    (owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original)).
Defined.
Theorem coalesced_owned_stage_signature:
 decoded_function_parameters(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ coalesced_owned_stage))=
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation).
Proof. exact(cwp_signature _ _ _ _ _ _ preparation). Qed.
Theorem coalesced_owned_stage_refines:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ coalesced_owned_stage input memory->owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[old_invocation Original].
 destruct(coalesced_prepared_retired_output _ _ _ _ _ _ preparation _ _ _ Original Initialized Alignment
 (phase_operational _(owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Original))_ _ _ Run Finished)
 as[old_schedule[old_final[old_events[OldRun[OldFinished Equal]]]]].
 exists old_invocation,old_schedule,old_final,old_events;split;[exact Original|];split;[exact OldRun|];split;[exact OldFinished|].
 eapply byte_memory_equiv_trans;[exact Equal|exact Result].
Qed.
End Stage.
