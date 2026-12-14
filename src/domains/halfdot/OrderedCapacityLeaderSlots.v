(** Lane order and exact actual publication claims determine leader reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingValue FloatingMemoryTotality ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext Interleaving Barrier.
From Kcert.Analyses Require Import publication.WaitingPublishedWords.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads LeaderDecodedLoop.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
Import ListNotations.
Open Scope Z_scope.
Lemma actual_nth_published_slots_build_leader_sequence:forall iw cfg memory partial flag published start,
 (forall index item,nth_error published index=Some item->leader_published_slot iw cfg memory partial flag(start+Z.of_nat index)(fst item)(snd item))->
 leader_slots_from iw cfg memory partial flag start published.
Proof.
 intros iw cfg memory partial flag published;induction published as[|item published IH];intros start Slots;[exact I|].
 destruct item as[partial_value valid];cbn[leader_slots_from];split.
 - specialize(Slots 0%nat(partial_value,valid)eq_refl);cbn[fst snd]in Slots;replace(start+Z.of_nat 0)with start in Slots by lia;exact Slots.
 - apply IH;intros index value At.
   specialize(Slots(S index)value At).
   replace(start+Z.of_nat(S index))with(start+1+Z.of_nat index)in Slots by(rewrite Nat2Z.inj_succ;lia);exact Slots.
Qed.
Theorem actual_lane_order_and_publication_claims_derive_leader_slots:forall iw cfg state results partial flag block lanes ordered,
 capacity_lane_order results block lanes ordered->
 (forall result,In result results->floating_raw_valid Binary32(capacity_result_raw result)/\(capacity_result_flag result=0\/capacity_result_flag result=1))->
 exact_waiting_word_pool cfg(flat_map(canonical_capacity_claim_group partial flag)results)state->
 leader_slots_from iw cfg(collective_memory state)(partial block)(flag block)0(map capacity_result_published ordered).
Proof.
 intros iw cfg state results partial flag block lanes ordered Order Values Claims.
 apply actual_nth_published_slots_build_leader_sequence;intros index item At.
 rewrite nth_error_map in At;destruct(nth_error ordered index)as[result|]eqn:Known;cbn in At;try discriminate;injection At as Same;subst item.
 assert(Range:(index<lanes)%nat).
 { pose proof(Forall2_length Order)as Length;rewrite length_seq in Length.
   rewrite Length;apply nth_error_Some;rewrite Known;discriminate. }
 assert(Index:nth_error(seq 0 lanes)index=Some index).
 { rewrite nth_error_seq;assert(Bound:Nat.ltb index lanes=true)by(apply Nat.ltb_lt;exact Range);rewrite Bound;cbn;reflexivity. }
 destruct(actual_paired_nth_left _ _ _ _ _ _ _ Order Index)as[other[Other[Member Owner]]].
 rewrite Known in Other;injection Other as Same;subst other.
 destruct(actual_capacity_claim_group_has_exact_words cfg state partial flag results result Claims Member)as[Partial Flag].
 change(capacity_result_owner result={|context_block:=block;context_thread:=N.of_nat index|})in Owner.
 unfold capacity_result_owner in Owner;rewrite Owner in Partial,Flag;cbn[context_block context_thread]in Partial,Flag;rewrite nat_N_Z in Partial,Flag.
 destruct(Values result Member)as[Raw Boolean].
 unfold capacity_result_published,leader_published_slot;cbn[fst snd].
 split.
 - exists(capacity_result_raw result);split;[reflexivity|];split;[replace(0+Z.of_nat index)with(Z.of_nat index)by lia;exact Partial|].
   exact(proj2(floating_container_valid iw Binary32(capacity_result_raw result))Raw).
 - replace(0+Z.of_nat index)with(Z.of_nat index)by lia.
   destruct Boolean as[Zero|One];[rewrite Zero;rewrite Zero in Flag|rewrite One;rewrite One in Flag];cbn[leader_flag_raw];exact Flag.
Qed.
