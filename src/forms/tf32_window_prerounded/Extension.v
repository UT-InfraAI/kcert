(** Registered pre-rounded, flag-gated TF32 direct convolution (design G2).
    [contraction.tf32_window_prerounded [grid]] is an explicit alternative to [contraction.tf32_mma [grid]] for a
    source of the padded unit-stride direct class without a bias (emit/Tf32ConvPrinter.v, [tp_classb]). It adds its
    own typed advisory annotation [kcert.window_prerounded = 1 : i32] to the serial outer loop ([twp_mark_source]),
    certifies complete-memory refinement of that serial step, and composes the existing exact output mapping of
    [contraction.tf32_mma]. The annotation has no execution semantics; native selection reads it
    ([tp_requestedb]) and prints the flag-gated kernel of [tp_native_plan_of], whose machine is
    spec/machine/Tf32ConvFlagged.v, never a kernel of [tg_native_plan_of]. The request is refused unless that kernel
    is selected. [contraction.tf32_window_prerounded_periodic] performs the same checked mapping with annotation mode 2.
    Native selection additionally checks the period, table saving and i32 chunk headroom.
    Every other source, an annotated outer loop and a malformed request are refused; unannotated stages
    are unchanged ([tg_unmarked_function_keeps_original_emission]). *)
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
Definition twp_mark_operation (periodic:bool) operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.window_prerounded",IntegerLiteral (if periodic then 2 else 1) (NormalizedInteger 32 Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition twp_mark_function periodic function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (twp_mark_operation periodic operation) region) following))))
   else None
 | _=>None end end.
Definition twp_mark_source periodic source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match twp_mark_function periodic function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.

(** The mapped source selects the flag-gated kernel at its caller bounds. *)
Definition twp_native_candidateb (periodic:bool) schema origin source :=
 match contract_native_bound_plan Index64 (subgroup_origin_parameters origin) schema source,
   tqs_single_function source with
 | Some sites,Some function=>match tp_native_plan_of (Some origin) 64
   (native_noalias_mask (map snd (subgroup_origin_parameters origin)) schema) sites function with
   | Some _=>Bool.eqb (tp_periodic_requestedb function) periodic | None=>false end
 | _,_=>false end.

Definition checked_twp_extension (periodic:bool) target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (tc_requestb parameters);[|exact None].
 destruct (tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [_|];[exact None|].
 destruct (tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (tg_splitb shape && negb (tg_bias shape));[|exact None].
 destruct (twp_mark_source periodic source) as [marked|];[|exact None].
 destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
 destruct (checked_tf32_mma_extension target (step_source _ _ _ _ _ first) selector schema
   (step_checked _ _ _ _ _ first) parameters) as [second|];[|exact None].
 pose (origin:={|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_body:=checked_body _ _ _ _ (SerialSourceStage serial);
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=Z.to_nat (target_optin_workgroup_bytes target)|}).
 (* the origin of native emission ([source_api_native_origin]): the target's opt-in shared memory admits the
    dynamic-arena geometries of the pipelined class *)
 destruct (twp_native_candidateb periodic schema origin (step_source _ _ _ _ _ second));[|exact None].
 exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
Defined.
Definition checked_tf32_window_prerounded_extension := checked_twp_extension false.
Definition checked_tf32_window_prerounded_periodic_extension := checked_twp_extension true.
Definition tf32_window_prerounded_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_window_prerounded";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_window_prerounded_extension _ _ _ _ checked parameters|}.
Definition tf32_window_prerounded_periodic_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_window_prerounded_periodic";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_window_prerounded_periodic_extension _ _ _ _ checked parameters|}.

Theorem tf32_window_prerounded_periodic_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_window_prerounded_periodic_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_window_prerounded_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_window_prerounded_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_window_prerounded_signature_retained : forall target source selector schema checked parameters step,
 checked_tf32_window_prerounded_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
Theorem tf32_window_prerounded_refuses_malformed : forall target source selector schema checked parameters,
 tc_requestb parameters=false -> checked_tf32_window_prerounded_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_tf32_window_prerounded_extension,checked_twp_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
