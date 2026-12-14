(** * Lift exact stage preservation to a source-bound numerical observation.
    External native observation correspondence remains an explicit premise.
    This theorem does not construct a numerical step coupling certificate. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import FloatingResult.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Framework Require Import SourceLaunch.

Definition source_stage_floating_result target source selector schema checked order slots input actual : Prop :=
  exists reference,source_stage_outcome target source selector schema checked input reference /\
    floating_memory_observation order (slots input) reference actual.

Theorem source_stage_floating_acceptance : forall target first second selector schema before after order slots,
  source_stage_refines target first second selector schema before after ->
  forall input actual,source_stage_callers target first selector schema before input ->
  source_stage_floating_result target second selector schema after order slots input actual ->
  source_stage_floating_result target first selector schema before order slots input actual.
Proof.
  intros target first second selector schema before after order slots Href input actual Hi [reference [Hout Ho]].
  exists reference;split;[apply Href;assumption|exact Ho].
Qed.

Theorem source_stage_floating_non_nan_exact : forall target source selector schema checked order slots input actual reference slot x y,
  source_stage_outcome target source selector schema checked input reference ->
  floating_memory_observation order (slots input) reference actual ->
  In slot (slots input) -> floating_slot_value order reference slot=Some x ->
  floating_slot_value order actual slot=Some y ->
  ~Kcert.Spec.ir.FloatingResult.floating_is_nan (output_format slot) x -> x=y.
Proof.
  intros target source selector schema checked order slots input actual reference slot x y Hout [_ [_ Ho]] Hin Ex Ey Hnan.
  destruct (Ho slot Hin) as [a [b [Ea [Eb Hr]]]];rewrite Ex in Ea;rewrite Ey in Eb.
  inversion Ea;inversion Eb;subst a b.
  eapply Kcert.Spec.ir.FloatingResult.floating_result_equiv_non_nan_exact;exact Hr || exact Hnan.
Qed.
