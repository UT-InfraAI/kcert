(** * Non-synchronizing formatting helpers and function wrapper for TF32 convolution.
    Pure launch plans and geometry selectors live in [analyses/plans/Tf32ConvPlan.v]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Analyses.plans Require Export Tf32ConvPlan.
Import ListNotations.
Open Scope string_scope.

Definition tc_nat (n:nat) := normalized_decimal (tc_fast_z n).
Definition tc_line text := "      " ++ text ++ normalized_newline.
Definition tc_name text := "%ktc_" ++ text.
Definition tc_c (n:nat) := tc_name ("c" ++ tc_nat n).
Definition tc_join (lines:list string) := fold_right String.append "" lines.

Definition tc_native_function_text_with_workgroup (static:bool) flags source arguments parameters body declarations :=
  "    ""gpu.func""() <{" ++ normalized_native_argument_attributes flags ++ "function_type = (" ++
  normalized_join ", " parameters ++ ") -> ()}> ({" ++ normalized_newline ++
  "    ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++ body ++
  "    }) {sym_name = """ ++ function_symbol source ++ """, workgroup_attributions = " ++
  (if static then "3 : i64, workgroup_attrib_attrs = [{llvm.align = 16 : i64}, {llvm.align = 16 : i64}, {llvm.align = 4 : i64}], "
   else "0 : i64, ") ++
  normalized_join ", " declarations ++ "} : () -> ()" ++ normalized_newline.
Definition tc_native_function_text := tc_native_function_text_with_workgroup true.

