(** * Checked serial-source advisory loop-hint extension.
    Reintake retains the original contract. Decoded region equivalence supplies
    the existing universal complete-observation source-step refinement. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceStepCheck.
From Kcert.Forms.loop_unroll_hint Require Import Rewrite.
Open Scope string_scope.
Definition checked_unroll_hint_extension target source selector schema checked parameters :=
  match unroll_hint_source parameters source with
  | Some next=>certify_source_step target source selector schema checked next
  | None=>None end.
Definition unroll_hint_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="loop.unroll_hint";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_unroll_hint_extension _ _ _ _ checked parameters|}.
