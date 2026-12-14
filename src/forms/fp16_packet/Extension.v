(** * Public canonical FP16 packing through the shared source-step checker.
    Every accepted step retains universal serial admission and cumulative
    source refinement. Recognition alone cannot construct a certificate. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceStepCheck.
From Kcert.Forms.fp16_packet Require Import Rewrite.
Open Scope string_scope.

Definition checked_packet_extension target source selector schema
    (checked:checked_source_stage target source selector schema) parameters
    : option (source_step target source selector schema checked) :=
  match packet_rewrite_source parameters source with
  | Some next=>certify_source_step target source selector schema checked next
  | None=>None end.
Theorem checked_packet_extension_certified : forall target source selector schema checked parameters step,
  checked_packet_extension target source selector schema checked parameters=Some step ->
  exists next,packet_rewrite_source parameters source=Some next /\
    certify_source_step target source selector schema checked next=Some step.
Proof.
  intros target source selector schema checked parameters step E;unfold checked_packet_extension in E.
  destruct (packet_rewrite_source parameters source) as [next|] eqn:Erewrite;[exists next;auto|discriminate].
Qed.
Definition packet_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="memory.fp16.pack";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_packet_extension _ _ _ _ checked parameters|}.
