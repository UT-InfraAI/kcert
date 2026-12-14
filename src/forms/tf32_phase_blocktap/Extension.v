(** Registered block-tap phase convolution ([contraction.tf32_phase_blocktap], DESIGN_blocktap.md).
    The pass maps the [packed_conv] stage of the exact [pack_phase_weights] expand exactly
    (complete-memory refinement of the existing output-fold mapping) with 256-thread blocks, and refuses
    unless the stage is printable by emit/Tf32PhaseBlockTapPrinter.v (every selection condition except
    the value premises, which come from the session): checked packed recipe, immutable source, caller
    bound, no-alias output, printable shape and band. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses Require Import integer.SubgroupNativeOrigin base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseBlockTapRecipe.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import ContractBoundsPrinter.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Forms.tf32_mma Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
Import ListNotations.
Open Scope string_scope.

Definition tb_block_threads : Z := 256.
Definition tbx_native_candidateb schema origin source :=
 match contract_native_bound_plan Index64 (subgroup_origin_parameters origin) schema source,tqs_single_function source with
 | Some sites,Some function=>match tb_native_plan_core (Some origin) 64
     (native_noalias_mask (map snd (subgroup_origin_parameters origin)) schema) sites function with
   | Some _=>true | None=>false end
 | _,_=>false end.
Definition checked_tf32_phase_blocktap_extension target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (tc_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
 destruct (tb_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (tc_map_stage target source selector schema serial parameters tb_block_threads) as [step|];[|exact None].
 pose (origin:={|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_body:=checked_body _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=0%nat|}).
 destruct (tbx_native_candidateb schema origin (step_source _ _ _ _ _ step));[|exact None].
 exact (Some step).
Defined.
Definition tf32_phase_blocktap_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_phase_blocktap";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_phase_blocktap_extension _ _ _ _ checked parameters|}.
Theorem tf32_phase_blocktap_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_phase_blocktap_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_phase_blocktap_signature_retained : forall target source selector schema checked parameters step,
 checked_tf32_phase_blocktap_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
Theorem tf32_phase_blocktap_refuses_malformed : forall target source selector schema checked parameters,
 tc_requestb parameters=false -> checked_tf32_phase_blocktap_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_tf32_phase_blocktap_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
