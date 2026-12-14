(** All-reachable owned event roles preserve complete original input
    allocations. Earlier outputs and scratch publications can still change. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents LaunchContext Interleaving Barrier Trace Progress FiniteMemory
 MemoryEquivalence Invocation.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import collective.BlockPoolConflicts correspondence.OwnedProtocolReadStability correspondence.OriginalInputOutputEvents readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_reachable_collective_has_trace:forall initial current,
 reachable_collective initial current->exists schedule events,run_trace schedule initial=Returned(current,events).
Proof.
 intros initial current Reach;induction Reach.
 - exists [],[];reflexivity.
 - destruct IHReach as[schedule[before Run]].
   exists(schedule++[action]),(before++events);rewrite run_trace_append,Run;cbn[bind_execution run_trace];rewrite H;cbn[bind_execution];rewrite app_nil_r;reflexivity.
Qed.

Theorem actual_owned_reachable_preserves_input_allocation:forall initial inputs output slot,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->owned_block_pool_event inputs output slot current event)->
 forall current id allocation,reachable_collective initial current->collective_memory initial id=Some allocation->
 allocation_domain allocation=GlobalDomain->In id inputs->~In output inputs->
 collective_memory current id=collective_memory initial id.
Proof.
 intros initial inputs output slot Roles current id allocation Reach Known Global Input Separate.
 destruct(actual_reachable_collective_has_trace _ _ Reach)as[schedule[events Run]].
 eapply actual_owned_run_preserves_input_allocation;[exact Roles|constructor|exact Run|exact Known|exact Global|exact Input|exact Separate].
Qed.

Lemma one_allocation_agreement_sym:forall first second id,
 one_allocation_agreement first second id->one_allocation_agreement second first id.
Proof.
 intros first second id Agree;unfold one_allocation_agreement in *;destruct(first id),(second id);try contradiction;[|exact I].
 destruct Agree as[Header Cells];split;[symmetry;exact Header|intros address;symmetry;apply Cells].
Qed.
Lemma one_allocation_agreement_trans:forall first middle last id,
 one_allocation_agreement first middle id->one_allocation_agreement middle last id->one_allocation_agreement first last id.
Proof.
 intros first middle last id Left Right;unfold one_allocation_agreement in *;
 destruct(first id),(middle id),(last id);try contradiction;[|exact I].
 destruct Left as[Header Cells],Right as[NextHeader NextCells];split;[congruence|intro address;rewrite Cells;apply NextCells].
Qed.

End OutputProfile.
