(** A tracked exact gateway accepts only retained whole-memory refinement.
    Recipe zero or an empty numerical observation is never an exactness test. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory TrackedExecutionCatalog OwnedStageRepresentation NumericalExecutionPass ExactStageOutcomeTransport.
Import ListNotations.
Section ExactGateway.
Context {target} {session:source_session target} {policy} {relations}
 (context:@source_numerical_context target session policy relations).
Definition exact_tracked_catalog_apply extensions current proposal :=
 match apply_tracked_execution_catalog context extensions current proposal with
 | ExtensionAccepted next => match tracked_execution_exact context next with
   | Some _ => ExtensionAccepted next | None => ExtensionRejected UnprovedPassPremise end
 | ExtensionRejected reason => ExtensionRejected reason end.
Fixpoint exact_tracked_catalog_replay extensions current schedule := match schedule with
 | [] => match tracked_execution_exact context current with
   | Some _ => ExtensionAccepted current | None => ExtensionRejected UnprovedPassPremise end
 | proposal::following => match exact_tracked_catalog_apply extensions current proposal with
   | ExtensionAccepted next => exact_tracked_catalog_replay extensions next following
   | ExtensionRejected reason => ExtensionRejected reason end end.
Theorem exact_catalog_apply_retains_full_memory_evidence : forall extensions current proposal after,
 exact_tracked_catalog_apply extensions current proposal=ExtensionAccepted after ->
 exists history,tracked_execution_exact context after=Some history.
Proof.
 intros extensions current proposal after Applied;unfold exact_tracked_catalog_apply in Applied.
 destruct (apply_tracked_execution_catalog _ _ _ _) as [next|reason];[|discriminate].
 destruct (tracked_execution_exact context next) as [history|] eqn:Exact;[|discriminate].
 inversion Applied;subst;exists history;exact Exact.
Qed.
Theorem exact_catalog_replay_retains_full_memory_evidence : forall extensions schedule current after,
 exact_tracked_catalog_replay extensions current schedule=ExtensionAccepted after ->
 exists history,tracked_execution_exact context after=Some history.
Proof.
 intros extensions schedule;induction schedule as [|proposal following IH];intros current after Replayed.
 - cbn [exact_tracked_catalog_replay] in Replayed.
   destruct (tracked_execution_exact context current) as [history|] eqn:Exact;[|discriminate].
   inversion Replayed;subst;exists history;exact Exact.
 - cbn [exact_tracked_catalog_replay] in Replayed.
   destruct (exact_tracked_catalog_apply extensions current proposal) as [next|reason];[|discriminate].
   eapply IH;exact Replayed.
Qed.
Theorem exact_catalog_replay_complete_outcome_iff_original : forall extensions schedule current after,
 exact_tracked_catalog_replay extensions current schedule=ExtensionAccepted after ->
 forall input memory,
 source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
 (execution_stage_outcome _ _ _ _ (execution_handle_checked context (tracked_execution_core context after)) input memory <->
 source_stage_outcome _ _ _ _ (SerialSourceStage (session_admission _ session)) input memory).
Proof.
 intros extensions schedule current after Replayed input memory Caller.
 destruct (exact_catalog_replay_retains_full_memory_evidence _ _ _ _ Replayed) as [history Exact].
 eapply exact_current_stage_has_original_outcome_domain.
 - apply execution_handle_signature.
 - exact (retained_execution_exact context _ history).
 - exact Caller.
Qed.
End ExactGateway.
