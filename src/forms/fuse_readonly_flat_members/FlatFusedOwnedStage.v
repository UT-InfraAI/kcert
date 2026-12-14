(** Exact readonly fusion keeps the admitted caller domain and retired output. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress PhaseAdmission OperationalConfluence
 AttributedInvocation NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Framework Require Import SourceInputContract SourceLaunch SourceFamily OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedOwnedPreparation FlatFusedOwnedLaunchPreparation.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedPreparedPhase.
From Kcert.Framework Require Import OwnedLaunchRewrite.
Import ListNotations.
Definition flat_fusion_phase_certificate_from_evidence:=complete_launch_certificate_from_evidence.
Section Stage.
Variable target:baseline_target.
Variable original:normalized_module.
Variable original_selector:kernel_selector.
Variable schema:input_contract_schema.
Variable previous:checked_source_stage target original original_selector schema.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:admitted_owned_source_stage target original original_selector schema previous source selector shape.
Let before_preparation:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Variable preparation:checked_flat_fused_owned_launch_preparation target source selector shape before_preparation schema.
Let rewrite:=fflp_preparation _ _ _ _ _ _ preparation.
Let after:=ffop_prepared _ _ _ _ _ rewrite.
Theorem flat_fused_owned_caller_contract:forall input,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 input_contract_valid(source_contract_index target)(source_contract_memory target)
 (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before_preparation)))schema(input_values input)(input_caller input).
Proof. exact(owned_launch_rewrite_caller_contract _ _ _ _ _ _ _ _ before). Qed.
Definition flat_fused_owned_stage:admitted_owned_source_stage target original original_selector schema previous
 (ffop_source _ _ _ _ _ rewrite)selector shape.
Proof. exact(complete_launch_rewrite_owned_stage target original original_selector schema previous source selector shape before
 (ffop_source _ _ _ _ _ rewrite)after(ffop_signature _ _ _ _ _ rewrite)
 (flat_fused_prepared_complete_launch_laws _ _ _ _ _ _ preparation)). Defined.
Theorem flat_fused_owned_stage_refines:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ flat_fused_owned_stage input memory->owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof. exact(complete_launch_rewrite_owned_refines target original original_selector schema previous source selector shape before
 (ffop_source _ _ _ _ _ rewrite)after(ffop_signature _ _ _ _ _ rewrite)
 (flat_fused_prepared_complete_launch_laws _ _ _ _ _ _ preparation)). Qed.
End Stage.
