(** Retained exact refinement transports original observations to the current admitted stage. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
From Kcert.Framework Require Import SourceFamily SourceLaunch OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Framework Require Import SerialOutcomeUniqueness.
Theorem execution_stage_outcome_byte_stable :forall target source selector schema
 (stage:checked_execution_stage target source selector schema)input first second,
 byte_memory_equiv first second ->execution_stage_outcome _ _ _ _ stage input first ->execution_stage_outcome _ _ _ _ stage input second.
Proof.
 intros target source selector schema[previous|original original_selector previous shape owned]input first second Equal Outcome;
 [eapply source_stage_outcome_stable|eapply owned_stage_outcome_stable];eassumption.
Qed.
Theorem exact_current_stage_retains_all_original_outcomes :forall target original current selector schema
 (initial:checked_serial_source target original selector schema)
 (stage:checked_execution_stage target current selector schema),
 execution_stage_parameters _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))=execution_stage_parameters _ _ _ _ stage ->
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))stage ->
 forall input memory,execution_stage_callers _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))input ->
 execution_stage_outcome _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))input memory ->
 execution_stage_outcome _ _ _ _ stage input memory.
Proof.
 intros target original current selector schema initial stage Signature Exact input memory Caller OriginalOutcome.
 assert(CurrentCaller:execution_stage_callers _ _ _ _ stage input).
 { apply(proj1(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))stage Signature input));exact Caller. }
 destruct(execution_stage_outcome_exists _ _ _ _ stage input CurrentCaller)as[other CurrentOutcome].
 pose proof(Exact input other Caller CurrentOutcome)as OtherOriginal.
 pose proof(admitted_serial_outcomes_are_byte_equivalent _ _ _ _ initial input other memory Caller OtherOriginal OriginalOutcome)as Equal.
 eapply execution_stage_outcome_byte_stable;[exact Equal|exact CurrentOutcome].
Qed.
Theorem exact_current_stage_has_original_outcome_domain :forall target original current selector schema
 (initial:checked_serial_source target original selector schema)
 (stage:checked_execution_stage target current selector schema),
 execution_stage_parameters _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))=execution_stage_parameters _ _ _ _ stage ->
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))stage ->
 forall input memory,execution_stage_callers _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))input ->
 (execution_stage_outcome _ _ _ _ stage input memory <->execution_stage_outcome _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))input memory).
Proof. intros;split;[apply H0;exact H1|apply exact_current_stage_retains_all_original_outcomes;assumption]. Qed.
Theorem original_numerical_refinement_transports_to_exact_current :forall premise order slots budget target original current candidate selector schema
 (initial:checked_serial_source target original selector schema)
 (stage:checked_execution_stage target current selector schema)(after:checked_execution_stage target candidate selector schema),
 execution_stage_parameters _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))=execution_stage_parameters _ _ _ _ stage ->
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))stage ->
 numerical_execution_refines premise order slots budget _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))after ->
 numerical_execution_refines premise order slots budget _ _ _ _ _ stage after.
Proof.
 intros premise order slots budget target original current candidate selector schema initial stage after Signature Exact Refines input actual Caller Premise Outcome.
 assert(OriginalCaller:execution_stage_callers _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))input).
 { apply(proj2(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage initial))stage Signature input));exact Caller. }
 destruct(Refines input actual OriginalCaller Premise Outcome)as[reference[Reference Observation]].
 exists reference;split;[eapply exact_current_stage_retains_all_original_outcomes;eassumption|exact Observation].
Qed.
