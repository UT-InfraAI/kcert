(** Map the checked K=16 dot tile onto independent output owners. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceFamily.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
From Kcert.Forms.loop_output_fold Require Import Extension.
Import ListNotations.
Open Scope Z_scope.

Definition bfloat_dot_stage_origin target source selector schema
    (stage : checked_source_stage target source selector schema) :=
  {|subgroup_origin_index := source_contract_index target;
    subgroup_origin_parameters := checked_parameters _ _ _ _ stage;
    subgroup_origin_body := checked_body _ _ _ _ stage;
    subgroup_origin_workgroup_bytes := target_static_workgroup_bytes target;
    subgroup_origin_optin_workgroup_bytes := Z.to_nat (target_optin_workgroup_bytes target)|}.

Definition bfloat_dot_extension schedule target selector schema : source_extension target selector schema :=
  {|source_extension_name := bfloat_dot_pass_name schedule;
    source_extension_version := 1;
    source_extension_stage := NormalizedGpuStage;
    source_extension_apply := fun source checked parameters =>
      match bfloat_dot_target target, parameter_integers parameters, parameter_strings parameters with
      | Some rows, [], [] =>
        let origin := bfloat_dot_stage_origin target source selector schema checked in
        match bfloat_dot_columns schedule rows origin with
        | Some _ => checked_output_fold_extension target source selector schema checked
            {|parameter_sites := parameter_sites parameters;
              parameter_integers := [1; bfloat_dot_threads rows]; parameter_strings := []|}
        | None => None end
      | _, _, _ => None end|}.
