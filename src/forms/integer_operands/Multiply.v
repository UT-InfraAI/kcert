(** * Registered integer-multiply operand extension. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass.
From Kcert.Forms.integer_operands Require Import Certification.
Open Scope string_scope.
Definition multiply_operand_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="integer.multiply.swap";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_operand_extension _ _ _ _ checked "arith.muli" parameters|}.
