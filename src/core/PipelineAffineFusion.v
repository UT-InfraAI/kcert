(** Binds the checked affine gather to the original producer in exact pipeline fusion. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import AffineGatherSource SameIndexMemory.
From Kcert.Framework Require Import SourcePipeline SourcePipelineFusion.
From Kcert.Core Require Import PipelineFusion.
Import ListNotations.

Definition pipeline_affine_layout_checkb target (producer : source_pipeline_component target) layout :=
  let kernel := pipeline_component_kernel target producer in
  alf_gather_checkb (decoded_function_parameters kernel) (decoded_body (decoded_function_region kernel)) layout.

Definition pipeline_affine_fusion_check target (producer consumer fused : source_pipeline_component target) layout later :=
  if pipeline_affine_layout_checkb target producer layout
  then pipeline_fusion_check3 target producer consumer fused false later
  else None.

Theorem pipeline_affine_fusion_layout : forall target (producer consumer fused : source_pipeline_component target)
    layout later position,
  pipeline_affine_fusion_check target producer consumer fused layout later = Some position ->
  pipeline_affine_layout_checkb target producer layout = true.
Proof.
  intros target producer consumer fused layout later position.
  unfold pipeline_affine_fusion_check; destruct (pipeline_affine_layout_checkb target producer layout);
  intros H; [reflexivity|discriminate].
Qed.

Theorem pipeline_affine_fusion_sound : forall target (producer consumer fused : source_pipeline_component target)
    layout later position values entries argsA argsB argsF memoryF,
  pipeline_affine_fusion_check target producer consumer fused layout later = Some position ->
  source_pipeline_arguments target [producer;consumer] values = Some [argsA;argsB] ->
  bind_pipeline_arguments (pipeline_arguments _ fused) values = Some argsF ->
  source_pipeline_callers target [producer;consumer] [argsA;argsB] entries ->
  pipeline_component_callers target fused argsF entries ->
  pipeline_component_outcome target false fused argsF entries memoryF ->
  exists memory view,
    source_pipeline_outcome target false [producer;consumer] [argsA;argsB] entries memory /\
    argument_view argsA position = Some view /\ byte_memory_equiv_outside (view_allocation view) memory memoryF.
Proof.
  intros target producer consumer fused layout later position values entries argsA argsB argsF memoryF Check.
  unfold pipeline_affine_fusion_check in Check.
  destruct (pipeline_affine_layout_checkb target producer layout); [|discriminate].
  exact (pipeline_fusion_check3_sound target producer consumer fused false later position
    values entries argsA argsB argsF memoryF Check).
Qed.
