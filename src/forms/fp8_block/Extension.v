(** Map the checked blockwise-scaled E4M3 tile onto independent output owners (#1549). *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceFamily.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import Fp8BlockRecipe.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.bfloat_dot Require Import Extension.
Import ListNotations.
Open Scope Z_scope.

Definition fp8_block_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name := fp8_block_pass_name;
    source_extension_version := 1;
    source_extension_stage := NormalizedGpuStage;
    source_extension_apply := fun source checked parameters =>
      match fp8_block_target target, parameter_integers parameters, parameter_strings parameters with
      | Some rows, [], [] =>
        let origin := bfloat_dot_stage_origin target source selector schema checked in
        match fp8_block_shape rows origin with
        | Some _ => checked_output_fold_extension target source selector schema checked
            {|parameter_sites := parameter_sites parameters;
              parameter_integers := [1; fp8_block_threads]; parameter_strings := []|}
        | None => None end
      | _, _, _ => None end|}.
