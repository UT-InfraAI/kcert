(** Registered packed row-run TF32 convolution tiles (#534).
    [contraction.tf32_row_packed [grid]] is an explicit alternative to [contraction.tf32_mma [grid]] for a source of
    the row-run class (emit/Tf32RowConvPrinter.v, [tr_classb]). It adds its own typed advisory annotation
    [kcert.row_packed = 1 : i32] to the serial outer loop ([trp_mark_source]), certifies complete-memory refinement
    of that serial step, and composes the existing exact output mapping of [contraction.tf32_mma]. The annotation has
    no execution semantics; native selection reads it ([tr_packed_requestedb]) and prints the packed-slot kernel of
    spec/machine/Tf32ConvPacked.v, whose refinement is [Tf32RowConvRefinement.source_api_tf32_row_conv_packed_refinement].
    Every other source, an annotated outer loop and a malformed request are refused; unannotated stages are unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck SourceInputContract.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Forms.tf32_mma Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
Import ListNotations.
Open Scope string_scope.

(** The annotation: one attribute on an outer [scf.for] that has none. *)
Definition trp_mark_operation operation : normalized_primitive :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;
   primitive_attributes:=[("kcert.row_packed",IntegerLiteral 1 (NormalizedInteger 32 Signless))];
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition trp_mark_function function : option normalized_function :=
 match function_body function with NormalizedRegion header body=>
 let '(prefix,tail):=wf_take_primitives body in
 match tail with NormalizedDo (NormalizedForInstruction operation region) following=>
   if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
    Some (operand_function_body function (NormalizedRegion header
      (wf_primitives_body prefix (NormalizedDo (NormalizedForInstruction (trp_mark_operation operation) region) following))))
   else None
 | _=>None end end.
Definition trp_mark_source source : option normalized_module :=
 match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
 match trp_mark_function function with
 | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
   {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 | None=>None end | _=>None end | _=>None end.

Definition checked_tf32_row_packed_extension target source selector schema
 (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
 : option (source_step target source selector schema checked).
Proof.
 destruct checked as [serial|launched];[|exact None].
 destruct (tc_requestb parameters);[|exact None].
 destruct (tc_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [_|];[exact None|].
 destruct (tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))) as [shape|];[|exact None].
 destruct (tr_classb shape);[|exact None].
 destruct (trp_mark_source source) as [marked|];[|exact None].
 destruct (certify_source_step target source selector schema (SerialSourceStage serial) marked) as [first|];[|exact None].
 destruct (checked_tf32_mma_extension target (step_source _ _ _ _ _ first) selector schema
   (step_checked _ _ _ _ _ first) parameters) as [second|];[|exact None].
 exact (Some (tqs_compose_steps _ _ _ _ _ first second)).
Defined.
Definition tf32_row_packed_extension target selector schema : source_extension target selector schema :=
 {|source_extension_name:="contraction.tf32_row_packed";source_extension_version:=1;
   source_extension_stage:=NormalizedGpuStage;
   source_extension_apply:=fun source checked parameters=>checked_tf32_row_packed_extension _ _ _ _ checked parameters|}.
Theorem tf32_row_packed_complete_memory : forall target source selector schema checked parameters step,
 checked_tf32_row_packed_extension target source selector schema checked parameters=Some step ->
 checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_row_packed_signature_retained : forall target source selector schema checked parameters step,
 checked_tf32_row_packed_extension target source selector schema checked parameters=Some step ->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_parameters _ _ _ _ _ step). Qed.
Theorem tf32_row_packed_refuses_malformed : forall target source selector schema checked parameters,
 tc_requestb parameters=false -> checked_tf32_row_packed_extension target source selector schema checked parameters=None.
Proof.
 intros target source selector schema checked parameters Malformed;unfold checked_tf32_row_packed_extension.
 destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** A source outside the generalized template, or of a shape outside the row-run class, is refused. *)
Theorem tf32_row_packed_requires_row_run_shape : forall target source selector schema serial parameters step,
 checked_tf32_row_packed_extension target source selector schema (SerialSourceStage serial) parameters=Some step ->
 exists shape,tg_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
   (checked_body _ _ _ _ (SerialSourceStage serial))=Some shape /\ tr_classb shape=true.
Proof.
 intros target source selector schema serial parameters step Accepted;unfold checked_tf32_row_packed_extension in Accepted.
 destruct (tc_requestb parameters);[|discriminate].
 destruct (tc_source_plan _ _ _);[discriminate|].
 destruct (tg_source_plan _ _ _) as [shape|];[|discriminate].
 destruct (tr_classb shape) eqn:Class;[|discriminate].
 exists shape;split;[reflexivity|exact Class].
Qed.
