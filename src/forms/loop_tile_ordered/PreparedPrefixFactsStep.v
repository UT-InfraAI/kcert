(** Compiler-internal prefix laws construct the next exact owned stage.
    Public pass requests supply finite syntax and parameters. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceFamily SourceLaunch OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import OwnedLaunchRewrite PreparedPrefixPreparation PreparedPrefixTransport.
From Kcert.Forms.loop_tile_ordered Require Import PreparedPrefixFactsTransport.
From Kcert.Framework Require Import OwnedExactStep.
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
Variable next:normalized_module.
Variable bound:nat.
Variable compiled:checked_prepared_prefix_facts target source selector shape(owned_stage_preparation _ _ _ _ _ _ _ _ before)schema next bound.
Let preparation:=cpf_preparation _ _ _ _ _ _ _ _ compiled.
Definition prepared_prefix_facts_owned_stage:admitted_owned_source_stage target original original_selector schema previous next selector shape:=
 complete_launch_rewrite_owned_stage target original original_selector schema previous source selector shape before next
 (ppr_after _ _ _ _ _ _ _ _ preparation)(ppr_signature _ _ _ _ _ _ _ _ preparation)
 (prepared_prefix_facts_complete_launch_laws _ _ _ _ _ _ _ _ compiled).
Theorem prepared_prefix_facts_owned_stage_refines:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->owned_stage_outcome _ _ _ _ _ _ _ _ prepared_prefix_facts_owned_stage input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof. exact(complete_launch_rewrite_owned_refines target original original_selector schema previous source selector shape before next
 (ppr_after _ _ _ _ _ _ _ _ preparation)(ppr_signature _ _ _ _ _ _ _ _ preparation)
 (prepared_prefix_facts_complete_launch_laws _ _ _ _ _ _ _ _ compiled)). Qed.
End Stage.
Definition prepared_prefix_facts_owned_exact_step target(session:source_session target)original original_selector previous source shape
 (owned:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)shape)
 next bound(compiled:checked_prepared_prefix_facts target source(session_selector _ session)shape
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned)(session_schema _ session)next bound):
 @exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned):=
 owned_rewrite_exact_step target session original original_selector previous source shape owned next shape
 (prepared_prefix_facts_owned_stage _ _ _ _ _ _ _ _ owned _ _ compiled)
 (ppr_signature _ _ _ _ _ _ _ _ (cpf_preparation _ _ _ _ _ _ _ _ compiled))
 (prepared_prefix_facts_owned_stage_refines _ _ _ _ _ _ _ _ owned _ _ compiled).
