(** Explicit three-component TF32 direct convolution. The serial source
    keeps its meaning: the checked step adds an advisory slot-count annotation
    and applies the existing exact output mapping. Native arithmetic is
    separately selected only under finite-value premises and its new budget. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import Tf32ConvContraction SplitTf32Conv.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter.
From Kcert.Forms.tf32_mma Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Definition t3_request parameters : option (Z*nat) :=
  match parameter_sites parameters,parameter_strings parameters,parameter_integers parameters with
  | [],[],[grid;slots]=>if (0<?grid)%Z && (grid<=?65535)%Z && (Z.eqb slots 128 || Z.eqb slots 256)
    then Some (grid,Z.to_nat slots) else None
  | _,_,_=>None end.
Definition t3_mark_operation slots operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.split_tf32_conv",IntegerLiteral (Z.of_nat slots) (NormalizedInteger 32 Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition t3_mark_function slots function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (t3_mark_operation slots operation) region) following))))
   else None
 | _=>None end end.
Definition t3_mark_source slots source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match t3_mark_function slots function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.

Definition t3_native_candidateb schema origin source :=
 match contract_native_bound_plan Index64 (subgroup_origin_parameters origin) schema source,tqs_single_function source with
 | Some sites,Some function=>match t3_candidate_plan_of (Some origin) 64
     (native_noalias_mask (map snd (subgroup_origin_parameters origin)) schema) sites function with
   | Some _=>true | None=>false end
 | _,_=>false end.
Definition checked_split_tf32_conv_extension target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (t3_request parameters) as [[grid slots]|];[|exact None].
 (* the target declares the TF32 m16n8k8 instruction for its architecture (#561; on A100, ["sm_80"]) *)
 destruct (target_capableb capability_tf32_mma_m16n8k8 target);[|exact None].
 destruct (tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (t3_classb shape);[|exact None].
 destruct (t3_mark_source slots source) as [marked|];[|exact None].
 destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
 destruct (checked_tf32_mma_extension target (step_source _ _ _ _ _ first) selector schema
   (step_checked _ _ _ _ _ first)
   {|parameter_sites:=[];parameter_integers:=[grid];parameter_strings:=[]|}) as [second|];[|exact None].
 pose (origin:={|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_body:=checked_body _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=0%nat|}).
 destruct (t3_native_candidateb schema origin (step_source _ _ _ _ _ second));[|exact None].
 exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
Defined.
Definition split_tf32_conv_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.split_tf32_conv";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_split_tf32_conv_extension _ _ _ _ checked parameters|}.
Theorem split_tf32_conv_complete_memory : forall target source selector schema checked parameters step,
 checked_split_tf32_conv_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem split_tf32_conv_signature_retained : forall target source selector schema checked parameters step,
 checked_split_tf32_conv_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
Theorem split_tf32_conv_refuses_malformed : forall target source selector schema checked parameters,
 t3_request parameters=None -> checked_split_tf32_conv_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_split_tf32_conv_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
