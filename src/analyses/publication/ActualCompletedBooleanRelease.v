(** A completed protocol participant must have crossed the actual release.
    This converts ordinary completion into concrete trace prefix provenance. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Analyses Require Import contextual.ContextualAdmission collective.SingleBarrierCollective publication.ActualReleasePrefix base.SuffixSourceScope.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanPublicationPool.
Import ListNotations.
Theorem checked_boolean_pre_control_is_not_finished:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin memory control,
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control->control<>ThreadFinished.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control Cap.
 destruct Cap as[memory facts done instructions env Syntax History Tree Writers InputScope Models Property Pending|memory control env Models FullHistory Typed Source Frame BindingFrame];[discriminate|].
 destruct Source as[Scope|Tail];[inversion Scope|inversion Tail];discriminate.
Qed.
Theorem completed_checked_boolean_pre_pool_is_released:forall iw cfg limits shape base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw(launch_context_scope shape)initial_facts source operand_prefix syntax)partial_view flag_view P origin state thread,
 checked_boolean_pre_pool iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin state->
 collective_finished state->In thread(collective_threads state)->single_barrier_released(block_of_thread thread)(collective_publications state)=true.
Proof.
 intros iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin state thread Pool Finished Member.
 destruct(single_barrier_released(block_of_thread thread)(collective_publications state))eqn:Released;[reflexivity|].
 pose proof(Pool thread Member Released)as Pre.
 pose proof(proj1(Forall_forall _ _)Finished thread Member)as[Done NoWait].
 exfalso;eapply checked_boolean_pre_control_is_not_finished;[exact Pre|exact Done].
Qed.
Theorem completed_boolean_participant_has_actual_release_prefix:forall iw cfg limits shape base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw(launch_context_scope shape)initial_facts source operand_prefix syntax)partial_view flag_view P origin
 schedule initial final events thread,
 checked_boolean_pre_pool iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin final->
 run_trace schedule initial=Returned(final,events)->collective_finished final->In thread(collective_threads final)->
 single_barrier_released(block_of_thread thread)(collective_publications initial)=false->
 actual_release_prefix(block_of_thread thread)schedule initial.
Proof.
 intros iw cfg limits shape base initial_facts source operand_prefix syntax checked partial_view flag_view P origin schedule initial final events thread Pool Run Finished Member Before.
 eapply actual_release_prefix_from_changed_block;[exact Run|exact Before|].
 eapply completed_checked_boolean_pre_pool_is_released;eassumption.
Qed.
