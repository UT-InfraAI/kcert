(** Floating equations and source integer provenance at one actual program point. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Analyses Require Import correspondence.SourcePointFacts correspondence.SourceCaptureTransfer
 correspondence.SourceScalarState base.FloatingDefinitionFacts affine.AffineGpuQueries.
Import ListNotations.
Definition source_floating_point_domain iw shape thread :
 source_point_domain iw (source_case_scope shape thread).
Proof.
 refine {|point_fact := (source_scalar_state * list structured_instruction)%type;
  point_models := fun cfg context state env memory =>
   source_scalar_models iw (source_case_row context) (source_case_column context) cfg context (fst state) env memory /\
   floating_definitions_models iw (snd state) env;
  point_drop_memory := fun state => (source_drop_loads (fst state), snd state);
  point_advance := fun state instruction =>
   (source_instruction_advance iw shape thread (fst state) instruction,
    floating_definitions_update (snd state) instruction)|}.
 - intros cfg context [scalars floating] env memory next state [Scalar Floating] Frame;cbn in *;split.
   + eapply source_drop_loads_frame;eassumption.
   + eapply Forall_impl;[|exact Floating];intros fact Model.
     eapply floating_definition_preserved;eassumption.
 - intros cfg context [scalars floating] instruction env memory next state fuel Scope [Scalar Floating] Execute;
   cbn in *;split.
   + eapply source_instruction_advance_sound;eassumption.
   + eapply floating_definitions_step;eassumption.
Defined.
Definition empty_source_floating_state : source_scalar_state * list structured_instruction := (empty_source_scalar_state, []).
Lemma empty_source_floating_models : forall iw shape thread cfg context env memory,
 point_models _ _ (source_floating_point_domain iw shape thread) cfg context empty_source_floating_state env memory.
Proof. intros;split;[apply source_scalar_empty_models|constructor]. Qed.
Definition certify_source_floating_point iw shape thread path body :=
 certify_source_point iw (source_case_scope shape thread) (source_floating_point_domain iw shape thread)
 empty_source_floating_state path body.
