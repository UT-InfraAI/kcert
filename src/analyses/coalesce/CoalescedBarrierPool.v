(** A logical release batch has exactly the paired merged-block control effect. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier BlockCommutation.
From Kcert.Analyses Require Import coalesce.CoalescedBarrierBatch coalesce.CoalescedAnnotatedControl coalesce.CoalescedLaunch coalesce.CoalescedBarrierReadiness.
From Kcert.Analyses Require Import coalesce.CoalescedBarrierControl coalesce.CoalescedBarrierBlocks.
Import ListNotations.
Fixpoint coalesced_release_sequence blocks thread:=match blocks with
 |[]=>thread|block::rest=>coalesced_release_sequence rest(release_thread block thread)end.
Lemma coalesced_release_thread_unwaiting:forall block thread,
 collective_wait thread=None->release_thread block thread=thread.
Proof. intros;unfold release_thread;destruct(N.eqb _ _);[now rewrite H|reflexivity]. Qed.
Theorem coalesced_release_sequence_unwaiting:forall blocks thread,
 collective_wait thread=None->coalesced_release_sequence blocks thread=thread.
Proof.
 induction blocks as[|block rest IH];intros thread Waiting;[reflexivity|];cbn[coalesced_release_sequence].
 rewrite(coalesced_release_thread_unwaiting _ _ Waiting);apply IH;exact Waiting.
Qed.
Lemma coalesced_release_own_unwaiting:forall thread,collective_wait(release_thread(block_of_thread thread)thread)=None.
Proof. intros;unfold release_thread;rewrite N.eqb_refl;destruct(collective_wait thread)eqn:Waiting;[reflexivity|exact Waiting]. Qed.
Theorem coalesced_release_sequence_classification:forall blocks thread,
 coalesced_release_sequence blocks thread=
 if existsb(N.eqb(block_of_thread thread))blocks then release_thread(block_of_thread thread)thread else thread.
Proof.
 induction blocks as[|block rest IH];intros thread;cbn[coalesced_release_sequence existsb].
 - reflexivity.
 - destruct(N.eqb(block_of_thread thread)block)eqn:Same;cbn[orb].
   + apply N.eqb_eq in Same;subst block;apply coalesced_release_sequence_unwaiting;apply coalesced_release_own_unwaiting.
   + rewrite release_thread_other_block by(apply N.eqb_neq;exact Same);apply IH.
Qed.
Theorem coalesced_release_pool_as_map:forall blocks threads,
 coalesced_release_pool blocks threads=map(coalesced_release_sequence blocks)threads.
Proof.
 induction blocks as[|block rest IH];intros threads;cbn[coalesced_release_pool coalesced_release_sequence].
 - symmetry;apply map_id.
 - rewrite IH,map_map;reflexivity.
Qed.
Theorem coalesced_release_sequence_context:forall blocks thread,
 thread_context(collective_thread(coalesced_release_sequence blocks thread))=thread_context(collective_thread thread).
Proof.
 intros;rewrite coalesced_release_sequence_classification;destruct(existsb _ _);[apply release_thread_context|reflexivity].
Qed.
Section Coupling.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let controls:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let waits:=coalesced_translated_waits groups original physical setup roots source_entry parent_entry.
Definition coalesced_barrier_control_pair(first second:barrier_thread):Prop:=
 controls(thread_state(collective_thread first))(thread_state(collective_thread second)) /\
 collective_generation first=collective_generation second /\
 match collective_wait first,collective_wait second with
 |None,None=>True|Some old,Some new=>waits old new|_,_=>False end.
Theorem coalesced_control_pair_release_own:forall first second,
 coalesced_barrier_control_pair first second->
 coalesced_barrier_control_pair(release_thread(block_of_thread first)first)(release_thread(block_of_thread second)second).
Proof.
 intros first second[Control[Generation Waits]].
 destruct(collective_wait first)as[old|]eqn:Old, (collective_wait second)as[new|]eqn:New;try contradiction.
 - destruct(coalesced_barrier_release_controls _ _ _ _ _ _ _ _ _ _ _ Old New Generation Waits)as[Resumes[NextGeneration[OldNone NewNone]]].
   split;[exact Resumes|];split;[exact NextGeneration|rewrite OldNone,NewNone;exact I].
 - rewrite(coalesced_release_thread_unwaiting _ _ Old),(coalesced_release_thread_unwaiting _ _ New);split;[exact Control|];split;[exact Generation|rewrite Old,New;exact I].
Qed.
Theorem coalesced_control_pair_release_batch:forall blocks parent first second,
 coalesced_barrier_control_pair first second->
 existsb(N.eqb(block_of_thread first))blocks=N.eqb(block_of_thread second)parent->
 coalesced_barrier_control_pair(coalesced_release_sequence blocks first)(release_thread parent second).
Proof.
 intros blocks parent first second Related Selected;rewrite coalesced_release_sequence_classification,Selected.
 destruct(N.eqb(block_of_thread second)parent)eqn:Block.
 - apply N.eqb_eq in Block;subst parent;apply coalesced_control_pair_release_own;exact Related.
 - rewrite release_thread_other_block by(apply N.eqb_neq;exact Block);exact Related.
Qed.
Theorem coalesced_control_pair_merged_release:forall limits parent first second,
 checked_coalesced_launch limits groups original->coalesced_barrier_pair limits groups original first second->
 coalesced_barrier_control_pair first second->
 coalesced_barrier_control_pair(coalesced_release_sequence(coalesced_child_blocks groups parent)first)(release_thread parent second).
Proof.
 intros limits parent first second Checked Pair Related;eapply coalesced_control_pair_release_batch;[exact Related|].
 eapply coalesced_paired_block_selection;eassumption.
Qed.
End Coupling.
