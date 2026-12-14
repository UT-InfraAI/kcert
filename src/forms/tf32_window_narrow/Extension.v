(** Registered 32-bit index TF32 direct convolution (#544).
    [contraction.tf32_window_narrow [grid]] is an explicit alternative to [contraction.tf32_mma [grid]] for a source of
    the padded unit-stride direct class (emit/Tf32ConvPrinter.v, [tg_splitb]). It adds its own typed advisory
    annotation [kcert.window_narrow = 1 : i32] to the serial outer loop ([twn_mark_source]), certifies complete-memory
    refinement of that serial step, and composes the existing exact output mapping of [contraction.tf32_mma]. The
    annotation has no execution semantics; native selection reads it ([tg_narrow_requestedb]) and prints the kernel of
    the same plan, recipe and machine (spec/machine/Tf32ConvContraction.v) with 32-bit arithmetic indices, under the
    checked headroom of [tg_narrow_selectedb]. Since #1446 C a request of the class outside the 32-bit class (one-row
    tiles, or no headroom) is admitted too ([tg_free_window_requestedb]): under discharging value premises it prints
    the 64-bit guard-free kernel of the same plan, and otherwise what the unmarked stage prints. Every other
    source, an annotated outer loop and a malformed request are refused; unannotated stages are unchanged
    ([tg_unmarked_function_keeps_original_emission]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses Require Import integer.SubgroupNativeOrigin base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter.
From Kcert.Forms.tf32_mma Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
Import ListNotations.
Open Scope string_scope.

(** The annotation: one attribute on an outer [scf.for] that has none. *)
Definition twn_mark_operation operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.window_narrow",IntegerLiteral 1 (NormalizedInteger 32 Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition twn_mark_function function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (twn_mark_operation operation) region) following))))
   else None
 | _=>None end end.
Definition twn_mark_source source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match twn_mark_function function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.

(** The mapped source selects the narrow kernel at its caller bounds. *)
Definition twn_native_candidateb schema origin source :=
 match contract_native_bound_plan Index64 (subgroup_origin_parameters origin) schema source,
   tqs_single_function source with
 | Some sites,Some function=>tg_free_window_requestedb (Some origin) 64
   (native_noalias_mask (map snd (subgroup_origin_parameters origin)) schema) sites function
 | _,_=>false end.

Definition checked_tf32_window_narrow_extension target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (tc_requestb parameters);[|exact None].
 destruct (tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [_|];[exact None|].
 destruct (tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (tg_splitb shape);[|exact None].
 destruct (twn_mark_source source) as [marked|];[|exact None].
 destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
 destruct (checked_tf32_mma_extension target (step_source _ _ _ _ _ first) selector schema
   (step_checked _ _ _ _ _ first) parameters) as [second|];[|exact None].
 pose (origin:={|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_body:=checked_body _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=Z.to_nat (target_optin_workgroup_bytes target)|}).
 (* the origin of native emission ([source_api_native_origin]), as in forms/tf32_window_prerounded (#1446): the
    target's opt-in shared memory admits the dynamic-arena geometries of the pipelined class (K >= 1024), which the
    static limit alone refused; [tg_native_workgroup_limit] tries the static limit first, so every stage admitted
    before selects the same geometry *)
 destruct (twn_native_candidateb schema origin (step_source _ _ _ _ _ second));[|exact None].
 exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
Defined.
Definition tf32_window_narrow_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_window_narrow";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_window_narrow_extension _ _ _ _ checked parameters|}.
Theorem tf32_window_narrow_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_window_narrow_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_window_narrow_signature_retained : forall target source selector schema checked parameters step,
 checked_tf32_window_narrow_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
Theorem tf32_window_narrow_refuses_malformed : forall target source selector schema checked parameters,
 tc_requestb parameters=false -> checked_tf32_window_narrow_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_tf32_window_narrow_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** A source outside the generalized template, or of a shape outside the padded unit-stride class, is refused. *)
Theorem tf32_window_narrow_requires_split_shape : forall target source selector schema serial parameters step,
 checked_tf32_window_narrow_extension target source selector schema (SerialSourceStage serial) parameters=Some step ->
 exists shape,tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))=Some shape /\ tg_splitb shape=true.
Proof.
 intros target source selector schema serial parameters step Accepted;unfold checked_tf32_window_narrow_extension in Accepted.
 destruct (tc_requestb parameters);[|discriminate].
 destruct (tc_source_plan _ _ _);[discriminate|].
 destruct (tg_source_plan _ _ _) as [shape|];[|discriminate].
 destruct (tg_splitb shape) eqn:Class;[|discriminate].
 exists shape;split;[reflexivity|exact Class].
Qed.
