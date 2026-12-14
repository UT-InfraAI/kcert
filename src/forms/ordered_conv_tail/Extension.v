(** Exact output-fold mapping of the checked single-store convolution with an
    arbitrary checked affine [ScalarEpilogue] tail (#1551 Phase 2 / M3).
    The native plan is verified again against the immutable original stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import OrderedTileConv OrderedTileGemm.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation memory.NativeIndexBounds
  integer.SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvTailTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedConvTailPlan.
From Kcert.Emit Require Import ContractBoundsPrinter OrderedConvTailText.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.

Definition ct_requestb (parameters : pass_parameters) : bool :=
  match parameter_sites parameters, parameter_strings parameters with
  | [], [] => true
  | _, _ => false
  end.

Definition checked_ordered_conv_tail_extension target source selector schema
    (checked : checked_source_stage target source selector schema)
    (parameters : pass_parameters)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched]; [|exact None].
  destruct (ct_requestb parameters &&
    match source_contract_index target with Index64 => true | Index32 => false end);
    [|exact None].
  destruct (gt_requested_tile (parameter_integers parameters)) as [[tile blocks]|]; [|exact None].
  pose (stage := SerialSourceStage serial).
  pose (params := checked_parameters _ _ _ _ stage).
  pose (body := checked_body _ _ _ _ stage).
  destruct (ct_source_recipe params body)
    as [[[[[[[syntax ids] cs] [[[input weight] output] rows]] epilogue] trailing] views]|];
    [|exact None].
  destruct (native_index_upper Index64 (map snd params) schema rows) as [upper|]; [|exact None].
  pose (shape := oc_gemm_shape cs (Z.to_nat (upper - 1))).
  destruct (gt_validb shape tile &&
    gt_print_tileb (target_static_workgroup_bytes target) tile &&
    gt_print_layoutb (target_static_workgroup_bytes target) shape tile);
    [|exact None].
  destruct (warp_fold_outer_site source) as [site|]; [|exact None].
  destruct (checked_output_fold_extension target source selector schema stage
    {| parameter_sites := [site];
       parameter_integers := [tc_fast_z (gt_grid shape tile); tc_fast_z (gt_threads tile)];
       parameter_strings := [] |}) as [step|];
    [|exact None].
  pose (mapped := step_source _ _ _ _ _ step).
  pose (origin := {| subgroup_origin_index := source_contract_index target;
                     subgroup_origin_parameters := params;
                     subgroup_origin_body := body;
                     subgroup_origin_workgroup_bytes := target_static_workgroup_bytes target;
                     subgroup_origin_optin_workgroup_bytes := 0%nat |}).
  destruct (contract_native_bound_plan Index64 params schema mapped) as [sites|]; [|exact None].
  destruct (oct_selected_module (Some origin) 64 (parameter_integers parameters)
    (native_noalias_mask (map snd params) schema) sites mapped);
    [exact (Some step)|exact None].
Defined.

Definition ordered_conv_tail_extension target selector schema
    : source_extension target selector schema :=
  {| source_extension_name := "contraction.ordered_fp32_conv_tail";
     source_extension_version := 1;
     source_extension_stage := NormalizedGpuStage;
     source_extension_apply := fun source checked parameters =>
       checked_ordered_conv_tail_extension _ _ _ _ checked parameters |}.

Theorem ordered_conv_tail_complete_memory :
  forall target source selector schema checked parameters step,
    checked_ordered_conv_tail_extension target source selector schema checked parameters = Some step ->
    checked_source_refinement target source (step_source _ _ _ _ _ step)
      selector schema checked (step_checked _ _ _ _ _ step).
Proof.
  intros; exact (step_refinement _ _ _ _ _ step).
Qed.
