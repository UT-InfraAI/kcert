(** Registered phase-convolution staging. The serial annotation has no execution semantics;
    complete-memory refinement is certified, then the existing exact output mapping is composed.
    Native eligibility additionally checks the immutable source, caller bounds, no-alias output,
    selectable phase geometry, four-slot row containment and conservative 32-bit headroom. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses Require Import integer.SubgroupNativeOrigin base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import ContractBoundsPrinter.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Forms.tf32_mma Require Import Extension.
Import ListNotations.
Open Scope string_scope.

Definition tqs_mark_operation operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.phase_staging",IntegerLiteral 1 (NormalizedInteger 32 Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition tqs_mark_function function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (tqs_mark_operation operation) region) following))))
   else None
 | _=>None end end.
Definition tqs_mark_source source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match tqs_mark_function function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.
Definition tqs_compose_steps target source selector schema checked
 (first:source_step target source selector schema checked)
 (second:source_step target (step_source _ _ _ _ _ first) selector schema (step_checked _ _ _ _ _ first))
 :source_step target source selector schema checked.
Proof.
 refine {|step_source:=step_source _ _ _ _ _ second;step_checked:=step_checked _ _ _ _ _ second;
   step_parameters:=eq_trans (step_parameters _ _ _ _ _ first) (step_parameters _ _ _ _ _ second)|}.
 eapply checked_source_refinement_trans;[exact (step_parameters _ _ _ _ _ first)|
   exact (step_refinement _ _ _ _ _ first)|exact (step_refinement _ _ _ _ _ second)].
Defined.
Definition tqs_single_function source := match module_items source with
 | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function|_=>None end
 | _=>None end.
Definition tqs_native_candidateb schema origin source :=
 match contract_native_bound_plan Index64 (subgroup_origin_parameters origin) schema source,
   tqs_single_function source with
 | Some sites,Some function=>tq_staged_selectedb (Some origin) 64
   (native_noalias_mask (map snd (subgroup_origin_parameters origin)) schema) sites function
 | _,_=>false end.
Definition checked_tf32_phase_staged_extension target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (tc_requestb parameters);[|exact None].
 destruct (tq_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (tqs_mark_source source) as [marked|];[|exact None].
 destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
 destruct (checked_tf32_mma_extension target (step_source _ _ _ _ _ first) selector schema
   (step_checked _ _ _ _ _ first) parameters) as [second|];[|exact None].
 pose (origin:={|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_body:=checked_body _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=0%nat|}).
 destruct (tqs_native_candidateb schema origin (step_source _ _ _ _ _ second));[|exact None].
 exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
Defined.
Definition tf32_phase_staged_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_phase_staged";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_phase_staged_extension _ _ _ _ checked parameters|}.
Theorem tf32_phase_staged_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_phase_staged_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_phase_staged_signature_retained : forall target source selector schema checked parameters step,
 checked_tf32_phase_staged_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
