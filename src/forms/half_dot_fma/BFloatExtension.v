(** Fold a BF16 widening/multiply/add sequence into a guardable native macro. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedStructured NormalizedMacro
  NormalizedDeclarations NormalizedBFloatFma NormalizedFloating FloatingCompute.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck.
Import ListNotations.
Open Scope string_scope.

Definition bfloat_fma_strip_empty_fastmath code (operation:normalized_primitive) :=
  match unwrap_floating_attributes (primitive_attributes operation) with
  | Some attrs=>match decode_floating_attributes code attrs with
    | Some []=>{|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
        primitive_results:=primitive_results operation;primitive_attributes:=[];
        primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}
    | _=>operation end
  | None=>operation end.

Definition bfloat_fma_edit base body :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction lhs)
      (NormalizedDo (NormalizedPrimitiveInstruction rhs)
        (NormalizedDo (NormalizedPrimitiveInstruction product)
          (NormalizedDo (NormalizedPrimitiveInstruction add) tail)))=>
      let macro:={|bfloat_fma_extend_left:=bfloat_fma_strip_empty_fastmath FloatingExtendCode lhs;
        bfloat_fma_extend_right:=bfloat_fma_strip_empty_fastmath FloatingExtendCode rhs;
        bfloat_fma_product:=bfloat_fma_strip_empty_fastmath (FloatingBinaryCode ComputeMultiply) product;
        bfloat_fma_add:=bfloat_fma_strip_empty_fastmath (FloatingBinaryCode ComputeAdd) add;
        bfloat_fma_base:=base|} in
      if bfloat_fma_shapeb macro then Some (NormalizedMacroDo (NormalizedBFloatFmaMacro macro) tail) else None
  | _=>None end.

Definition bfloat_fma_extension target selector schema : source_extension target selector schema := {|
  source_extension_name:="floating.bf16-dot.fma";source_extension_version:=1;
  source_extension_stage:=NormalizedGpuStage;
  source_extension_apply:=fun source checked parameters=>
    match parameter_integers parameters,parameter_strings parameters with
    | [],[]=>match normalized_edit_source
        (fun function=>bfloat_fma_edit (normalized_rewrite_fresh_base function)) (parameter_sites parameters) source with
      | Some next=>certify_source_step target source selector schema checked next
      | None=>None end
    | _,_=>None end |}.

