(** Exact capacity words retain local raw values for post-barrier reads. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue FloatingMemoryTotality ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace BlockCommutation.
From Kcert.Analyses Require Import publication.BlockWordPublication publication.WaitingPublishedWords.
From Kcert.Analyses Require Import boolean.CanonicalBooleanArrivalClaims boolean.CanonicalBooleanCapacity.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Definition canonical_capacity_claim_group partial flag result:=canonical_boolean_word_claims
 (physical_access_context(thread_context(collective_thread(capacity_result_original result))))
 (partial(block_of_thread(capacity_result_original result)))(flag(block_of_thread(capacity_result_original result)))
 (capacity_result_raw result)(capacity_result_flag result).
Theorem exact_claim_pool_member_word:forall cfg claims state claim,
 exact_waiting_word_pool cfg claims state->In claim claims->
 initialized_word cfg(collective_memory state)(published_claim_allocation claim)(4*Z.of_N(context_thread(published_claim_owner claim)))(published_claim_raw claim).
Proof. intros cfg claims state claim Pool Member;apply(proj1(Forall_forall _ _)Pool)in Member;destruct Member as[Waiting[allocation[Known[Domain Word]]]];exact Word. Qed.
Theorem actual_capacity_claim_group_has_exact_words:forall cfg state partial flag results result,
 exact_waiting_word_pool cfg(flat_map(canonical_capacity_claim_group partial flag)results)state->In result results->
 let owner:=physical_access_context(thread_context(collective_thread(capacity_result_original result)))in
 initialized_word cfg(collective_memory state)(view_allocation(partial(context_block owner)))(4*Z.of_N(context_thread owner))(capacity_result_raw result) /\
 initialized_word cfg(collective_memory state)(view_allocation(flag(context_block owner)))(4*Z.of_N(context_thread owner))(capacity_result_flag result).
Proof.
 intros cfg state partial flag results result Pool Member owner;split.
 - eapply exact_claim_pool_member_word with(claim:={|published_claim_owner:=owner;published_claim_allocation:=view_allocation(partial(context_block owner));published_claim_raw:=capacity_result_raw result|});[exact Pool|apply in_flat_map;exists result;split;[exact Member|left;reflexivity]].
 - eapply exact_claim_pool_member_word with(claim:={|published_claim_owner:=owner;published_claim_allocation:=view_allocation(flag(context_block owner));published_claim_raw:=capacity_result_flag result|});[exact Pool|apply in_flat_map;exists result;split;[exact Member|right;left;reflexivity]].
Qed.
Theorem actual_release_keeps_exact_claim_pool:forall index state next events cfg claims,
 traced_action(ReleaseBlock index)state=Returned(next,events)->exact_waiting_word_pool cfg claims state->exact_waiting_word_pool cfg claims next.
Proof.
 intros index state next events cfg claims Release Pool;apply Forall_forall;intros claim Member.
 pose proof(proj1(Forall_forall _ _)Pool claim Member)as[Waiting[allocation[Known[Domain Word]]]].
 split;[eapply actual_action_preserves_published_owner_wait;[exact Waiting|exact Release]|].
 destruct(traced_release_origin _ _ _ _ Release)as[thread[wait[At[Wait[Guards[Uniform[Next Events]]]]]]];rewrite Next;exists allocation;repeat split;assumption.
Qed.
Theorem capacity_result_for_original_owner:forall initial results owner,
 map capacity_result_index results=seq 0(length(collective_threads initial))->
 (forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result))->
 In owner(collective_owners(collective_threads initial))->exists result,In result results /\physical_access_context(thread_context(collective_thread(capacity_result_original result)))=owner.
Proof.
 intros initial results owner Indices Originals Member;unfold collective_owners,pool_owners in Member;rewrite map_map in Member;apply in_map_iff in Member as[original[Owner OriginalMember]].
 apply In_nth_error in OriginalMember as[index At].
 assert(Index:In index(map capacity_result_index results)).
 { rewrite Indices;apply in_seq;split;[lia|];apply nth_error_Some;rewrite At;discriminate. }
 apply in_map_iff in Index as[result[Identity ResultMember]].
 pose proof(Originals result ResultMember)as Original;rewrite Identity,At in Original;injection Original as Same;subst original.
 exists result;split;assumption.
Qed.
Theorem actual_full_capacity_publishes_dense_arrays:forall iw cfg initial state results partial flag extent block,
 collective_valid initial->extent=dimensions_volume(launch_block(settings_shape(collective_settings initial)))->
 In block(map context_block(collective_owners(collective_threads initial)))->
 map capacity_result_index results=seq 0(length(collective_threads initial))->
 (forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result))->
 (forall result,In result results->floating_raw_valid Binary32(capacity_result_raw result) /\(capacity_result_flag result=0%Z\/capacity_result_flag result=1%Z))->
 exact_waiting_word_pool cfg(flat_map(canonical_capacity_claim_group partial flag)results)state->
 published_dense_word_array iw cfg(collective_memory state)(partial block)extent /\published_dense_word_array iw cfg(collective_memory state)(flag block)extent.
Proof.
 intros iw cfg initial state results partial flag extent block Valid Extent Block Indices Originals Values Pool.
 destruct Valid as[Interleaved[Full Capabilities]];pose proof(full_blocksb_sound _ _ _ Full Block)as[Length Complete].
 assert(Find:forall lane,0<=lane<extent->exists result,In result results /\
 physical_access_context(thread_context(collective_thread(capacity_result_original result)))={|context_block:=block;context_thread:=N.of_nat(Z.to_nat lane)|}).
 { intros lane Range;apply(capacity_result_for_original_owner initial results _ Indices Originals);apply Complete;rewrite Z2Nat.id by lia;rewrite <-Extent;lia. }
 split;intros lane Range;destruct(Find lane Range)as[result[Member Owner]];
 destruct(actual_capacity_claim_group_has_exact_words _ _ _ _ _ _ Pool Member)as[PartialWord FlagWord];rewrite Owner in PartialWord,FlagWord;cbn[context_block context_thread]in PartialWord,FlagWord;
 rewrite nat_N_Z,Z2Nat.id in PartialWord,FlagWord by lia;
 destruct(Values result Member)as[Raw Boolean].
 - exists(capacity_result_raw result);split;[exact PartialWord|exact(proj2(floating_container_valid iw Binary32(capacity_result_raw result))Raw)].
 - exists(capacity_result_flag result);split;[exact FlagWord|];destruct Boolean as[Zero|One];rewrite Zero ||rewrite One;unfold value_well_formed,scalar_modulus,scalar_bits;cbn;lia.
Qed.
