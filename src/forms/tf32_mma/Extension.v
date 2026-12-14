(** [contraction.tf32_mma/v1] (#366): a source that spells the TF32 Conv1d
    contraction explicitly (operands rounded by the integer graph
    [tf32-rna/v1], FP32 FMA accumulation) keeps its exact scalar reference
    through the proved [loop.map_output_folds] mapping, with one block of
    [32*OC/16] threads per persistent tile owner and [grid] blocks.

    The pass changes no meaning: the stage is exact. Native emission selects
    the TF32 tensor-core kernel of emit/Tf32MmaPrinter.v only in a session
    bound to the policy [a100-tf32-mma/v1]; its numerical refinement carries
    the device premise [a100_mma_tf32_numerical_conformance] as a hypothesis.
    Every other source, and every strict session, is unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition tc_requestb parameters := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid],[]=>(0<?grid)&&(grid<=?65535) | _,_,_=>false end.
Definition tc_request_grid parameters := match parameter_integers parameters with [grid]=>grid | _=>1 end.
(** The source plan: the checked TF32 template and a caller bound on the row count. *)
Definition tc_source_plan (parameters:list (nat*runtime_type)) schema body : option tc_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=tc_propose syntax in
    match tc_source_shape syntax ids with
    | Some s=>if tc_source_checkb syntax ids s then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some upper=>if 0<?upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
(** The 2D and 3D source plan (generalized template): the checked template and a caller bound
    on the row count. The stage maps with blocks of [tg_block_threads] threads. *)
Definition tg_block_threads : Z := 128.
Definition tg_source_plan (parameters:list (nat*runtime_type)) schema body : option tg_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=tg_propose syntax in
    match tg_source_shape syntax ids with
    | Some s=>if tg_source_checkb syntax ids s then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some upper=>if 0<?upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
(** The strided transposed (phase) source plan (#442): the checked phase template and a caller
    bound on the row count. The stage maps with blocks of [tg_block_threads] threads. *)
Definition tq_source_plan (parameters:list (nat*runtime_type)) schema body : option tq_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=tq_propose syntax in
    match tq_source_shape syntax ids with
    | Some s=>if tq_source_checkb syntax ids s then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some upper=>if 0<?upper then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.
(** The mapped stage of a template: [loop.map_output_folds] over the outer site, [threads] per block. *)
Definition tc_map_stage target source selector schema (serial:checked_serial_source target source selector schema)
  (parameters:pass_parameters) (threads:Z) : option (source_step target source selector schema (SerialSourceStage serial)) :=
  match warp_fold_outer_site source with
  | Some site=>checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tc_request_grid parameters;threads];parameter_strings:=[]|}
  | None=>None end.
Definition checked_tf32_mma_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|].
  - exact (tc_map_stage target source selector schema serial parameters (Z.of_nat (32*tc_warps s))).
  - destruct (tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
      (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|].
    + exact (tc_map_stage target source selector schema serial parameters tg_block_threads).
    + destruct (tq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
        (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
      exact (tc_map_stage target source selector schema serial parameters tg_block_threads).
Defined.
Definition tf32_mma_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_mma";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_mma_extension _ _ _ _ checked parameters|}.
Theorem tf32_mma_refuses_malformed : forall target source selector schema checked parameters,
  tc_requestb parameters=false -> checked_tf32_mma_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_tf32_mma_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** Every source outside the three templates is refused. *)
Theorem tf32_mma_refuses_other_sources : forall target source selector schema serial parameters,
  tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  tq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_mma_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Other General Phase;unfold checked_tf32_mma_extension.
  destruct (_ && _);[|reflexivity];rewrite Other,General,Phase;reflexivity.
Qed.
(** A generalized-template source maps exactly as before: [tg_block_threads] per block. *)
Theorem tf32_mma_conv_stage : forall target source selector schema serial parameters s,
  tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=Some s ->
  checked_tf32_mma_extension target source selector schema (SerialSourceStage serial) parameters=
  tc_map_stage target source selector schema serial parameters tg_block_threads.
Proof.
  intros target source selector schema serial parameters s Request Other Plan;unfold checked_tf32_mma_extension.
  rewrite Request,Other,Plan;reflexivity.
Qed.
(** A phase-template source (#442) maps with [tg_block_threads] per block. *)
Theorem tf32_mma_phase_stage : forall target source selector schema serial parameters s,
  tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  tq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=Some s ->
  checked_tf32_mma_extension target source selector schema (SerialSourceStage serial) parameters=
  tc_map_stage target source selector schema serial parameters tg_block_threads.
Proof.
  intros target source selector schema serial parameters s Request Other General Plan;unfold checked_tf32_mma_extension.
  rewrite Request,Other,General,Plan;reflexivity.
Qed.
(** A Conv1d template source maps exactly as before (#366): [32*OC/16] threads per block. *)
Theorem tf32_mma_conv1d_stage : forall target source selector schema serial parameters s,
  tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end=true ->
  tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=Some s ->
  checked_tf32_mma_extension target source selector schema (SerialSourceStage serial) parameters=
  tc_map_stage target source selector schema serial parameters (Z.of_nat (32*tc_warps s)).
Proof.
  intros target source selector schema serial parameters s Request Plan;unfold checked_tf32_mma_extension.
  rewrite Request,Plan;reflexivity.
Qed.
