(** [contraction.tf32_row_conv_epilogue/v1]: a bias-free generalized TF32 convolution source whose fold result
    passes through a general scalar epilogue before its single store (Tf32ConvEpilogueTemplate.v) keeps its exact
    scalar reference through the proved [loop.map_output_folds] mapping, with blocks of [tg_block_threads] threads,
    as [contraction.tf32_mma] maps the convolution template.

    The integer is the persistent grid. The pass changes no meaning: the stage is exact. Native emission for a
    handle this pass produced, in a session whose contract's value premises discharge the operand guard, selects
    the row-run kernel with the epilogue printed at its output stores (emit/Tf32RowConvEpiloguePrinter.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvEpilogueTemplate.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.tf32_mma Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** The source plan: the checked epilogue template and a caller bound on the row count. *)
Definition tge_source_plan (parameters:list (nat*runtime_type)) schema body : option tg_shape :=
  match tge_check_source parameters schema body with
  | Some (syntax,ids,s,(input,weight,output,rows),epilogue,views)=>
    match native_index_upper Index64 (map snd parameters) schema rows with
    | Some upper=>if 0<?upper then Some s else None
    | None=>None end
  | None=>None end.

Definition checked_tf32_row_conv_epilogue_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (tge_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  exact (tc_map_stage target source selector schema serial parameters tg_block_threads).
Defined.
Definition tf32_row_conv_epilogue_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_row_conv_epilogue";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_row_conv_epilogue_extension _ _ _ _ checked parameters|}.

(** The step is the proved output-fold mapping: complete-memory refinement. *)
Theorem tf32_row_conv_epilogue_complete_memory : forall target source selector schema checked parameters step,
  checked_tf32_row_conv_epilogue_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_row_conv_epilogue_refuses_malformed : forall target source selector schema checked parameters,
  tc_requestb parameters=false -> checked_tf32_row_conv_epilogue_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_tf32_row_conv_epilogue_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
