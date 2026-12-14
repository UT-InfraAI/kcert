(** [contraction.tf32_row_conv_interleave/v1]: a bias-free generalized TF32 convolution source whose fold result
    passes through a general scalar epilogue and is stored at its phase-interleaved index (Tf32ConvInterleaveTemplate.v)
    keeps its exact scalar reference unchanged.

    The integer is the persistent grid. The pass keeps the serial source (no output mapping admits the interleaved
    store; the native kernel is the printer's), so the stage is exact. Native emission for a
    handle this pass produced, in a session whose contract's value premises discharge the operand guard, selects
    the row-run kernel with the epilogue and the interleaved store printed at its output stores
    (emit/Tf32RowConvInterleavePrinter.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvEpilogueTemplate Tf32ConvInterleaveTemplate.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.tf32_mma Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** The source plan: the checked epilogue template and a caller bound on the row count. *)
Definition tgi_source_plan (parameters:list (nat*runtime_type)) schema body : option tg_shape :=
  match tgi_check_source parameters schema body with
  | Some (syntax,ids,s,(input,weight,output,rows),epilogue,views,_)=>
    match native_index_upper Index64 (map snd parameters) schema rows with
    | Some upper=>if 0<?upper then Some s else None
    | None=>None end
  | None=>None end.

Definition checked_tf32_row_conv_interleave_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (tgi_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  exact (Some {|step_source:=source;step_checked:=SerialSourceStage serial;step_parameters:=eq_refl;
    step_refinement:=checked_source_refinement_refl _ _ _ _ (SerialSourceStage serial)|}).
Defined.
Definition tf32_row_conv_interleave_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_row_conv_interleave";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_row_conv_interleave_extension _ _ _ _ checked parameters|}.

(** The step keeps the serial source (the output-fold mapping admits only the row-major store): complete-memory
    refinement by reflexivity. Native emission prints the row-run kernel at the requested grid. *)
Theorem tf32_row_conv_interleave_complete_memory : forall target source selector schema checked parameters step,
  checked_tf32_row_conv_interleave_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_row_conv_interleave_refuses_malformed : forall target source selector schema checked parameters,
  tc_requestb parameters=false -> checked_tf32_row_conv_interleave_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_tf32_row_conv_interleave_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
