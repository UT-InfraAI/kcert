(** * Compose scheduling laws for complete source executions.
    A batch can mix caller-separated store moves with independent read-only
    moves. Every intermediate body uses the same original environment. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import execution.StructuredControlFrame rewrite.SequenceScheduling memory.LoadScheduling.
Inductive regions_batch_scheduled (P:runtime_environment->Prop) : structured_region->structured_region->Prop :=
  | BatchScheduledIdentity : forall body,regions_batch_scheduled P body body
  | BatchScheduledStore : forall first second,regions_scheduled P first second -> regions_batch_scheduled P first second
  | BatchScheduledReadonly : forall first second,regions_load_scheduled first second -> regions_batch_scheduled P first second
  | BatchScheduledTrans : forall first middle last,regions_batch_scheduled P first middle ->
      regions_batch_scheduled P middle last -> regions_batch_scheduled P first last.
Theorem batch_scheduled_regions_complete : forall P first second,
  environment_frame_property P -> regions_batch_scheduled P first second ->
  forall fuel iw cfg context kind types env memory values final,P env ->
  eval_region_in_context fuel iw cfg context kind types first env memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context kind types second env memory=Returned (values,final).
Proof.
  intros P first second Hframe H;induction H;intros.
  - assumption.
  - eapply scheduled_regions_complete;eassumption.
  - eapply load_scheduled_regions_complete;eassumption.
  - eapply IHregions_batch_scheduled2;[eassumption|eapply IHregions_batch_scheduled1;eassumption].
Qed.
