(** Actual participants can execute in any order. Full index coverage yields
    lane order; exact payload uniqueness binds local arithmetic to scratch words. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier ThreadStep BlockCommutation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace halfdot.ActualLaneIndices halfdot.ActualHalfProductPartition halfdot.OriginalOperandLookup base.StridedReductionPartition halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.OwnedBooleanCapacityStep boolean.CanonicalCapacityWords.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_local_published_trace := (actual_local_published_trace (product_cap:=product_cap)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Definition capacity_result_owner result:=physical_access_context(thread_context(collective_thread(capacity_result_original result))).
Definition capacity_result_published result:=
 (FloatingBinding(FloatBits Binary32(capacity_result_raw result)),Z.eqb(capacity_result_flag result)1).

Theorem covered_capacity_result_for_owner:forall initial results owner,
 (forall index,(index<length(collective_threads initial))%nat->In index(map capacity_result_index results))->
 (forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result))->
 In owner(collective_owners(collective_threads initial))->exists result,In result results/\capacity_result_owner result=owner.
Proof.
 intros initial results owner Coverage Originals Member.
 unfold collective_owners,pool_owners in Member;rewrite map_map in Member;apply in_map_iff in Member as[original[Owner OriginalMember]].
 apply In_nth_error in OriginalMember as[index At].
 assert(Range:(index<length(collective_threads initial))%nat)by(apply nth_error_Some;rewrite At;discriminate).
 apply Coverage in Range;apply in_map_iff in Range as[result[Identity Member]].
 pose proof(Originals result Member)as Same;rewrite Identity,At in Same;injection Same as Equal;subst original.
 exists result;split;[exact Member|exact Owner].
Qed.

Lemma forall_element_witnesses_have_ordered_list:forall A B(P:A->B->Prop)xs,
 (forall x,In x xs->exists y,P x y)->exists ys,Forall2 P xs ys.
Proof.
 intros A B P xs;induction xs as[|x xs IH];intro Witness.
 - exists [];constructor.
 - destruct(Witness x ltac:(left;reflexivity))as[y Head].
   destruct(IH ltac:(intros item Member;apply Witness;right;exact Member))as[ys Tail].
   exists(y::ys);constructor;assumption.
Qed.
Lemma actual_paired_nth_right:forall A B(P:A->B->Prop)xs ys index y,
 Forall2 P xs ys->nth_error ys index=Some y->exists x,nth_error xs index=Some x/\P x y.
Proof.
 intros A B P xs ys index y Paired;revert index y;induction Paired;intros index value At;destruct index;cbn in At;try discriminate.
 - inversion At;subst;exists x;split;[reflexivity|exact H].
 - destruct(IHPaired _ _ At)as[item[Known Relation]];exists item;split;assumption.
Qed.
Lemma actual_paired_nth_left:forall A B(P:A->B->Prop)xs ys index x,
 Forall2 P xs ys->nth_error xs index=Some x->exists y,nth_error ys index=Some y/\P x y.
Proof.
 intros A B P xs ys index x Paired;revert index x;induction Paired;intros index value At;destruct index;cbn in At;try discriminate.
 - inversion At;subst;exists y;split;[reflexivity|exact H].
 - destruct(IHPaired _ _ At)as[item[Known Relation]];exists item;split;assumption.
Qed.
Definition capacity_lane_order results block lanes ordered:=
 Forall2(fun lane result=>In result results/\capacity_result_owner result={|context_block:=block;context_thread:=N.of_nat lane|})(seq 0 lanes)ordered.

Theorem actual_covered_capacity_has_lane_order:forall initial results block lanes,
 collective_valid initial->Z.of_nat lanes=dimensions_volume(launch_block(settings_shape(collective_settings initial)))->
 In block(map context_block(collective_owners(collective_threads initial)))->
 (forall index,(index<length(collective_threads initial))%nat->In index(map capacity_result_index results))->
 (forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result))->
 exists ordered,capacity_lane_order results block lanes ordered/\length ordered=lanes.
Proof.
 intros initial results block lanes[Interleaved[Full Capabilities]]Extent Block Coverage Originals.
 destruct(full_blocksb_sound _ _ _ Full Block)as[Length Complete].
 assert(Find:forall lane,In lane(seq 0 lanes)->exists result,In result results/\capacity_result_owner result={|context_block:=block;context_thread:=N.of_nat lane|}).
 { intros lane Member;eapply covered_capacity_result_for_owner;[exact Coverage|exact Originals|apply Complete].
   apply in_seq in Member;rewrite <-Extent;lia. }
 destruct(forall_element_witnesses_have_ordered_list _ _ _ _ Find)as[ordered Ordered].
 exists ordered;split;[exact Ordered|pose proof(Forall2_length Ordered)as Same;rewrite length_seq in Same;symmetry;exact Same].
Qed.

Definition capacity_immutable_local_trace iw lanes count source_samples result samples:=
 actual_local_published_trace iw samples(capacity_result_published result)/\
 actual_lane_complete_indices lanes count(N.to_nat(context_thread(capacity_result_owner result)))samples/\
 source_half_operand_identity(original_operand_lookup source_samples)samples/\
 map actual_half_operand_pair samples=nth(N.to_nat(context_thread(capacity_result_owner result)))
 (strided_reduction_terms lanes(immutable_source_values(original_operand_lookup source_samples)count))[].

Theorem actual_payload_binds_immutable_local_arithmetic:forall iw cfg context syntax parent memory fuel raw flag expected_raw expected_flag samples,
 local_fp32_fold_trace iw local_fp32_zero true samples(FloatingBinding(FloatBits Binary32 raw))flag->
 actual_boolean_local_result_payload iw cfg context syntax parent memory fuel raw(if flag then 1 else 0)->
 actual_boolean_local_result_payload iw cfg context syntax parent memory fuel expected_raw expected_flag->
 actual_local_published_trace iw samples(FloatingBinding(FloatBits Binary32 expected_raw),Z.eqb expected_flag 1).
Proof.
 intros iw cfg context syntax parent memory fuel raw flag expected_raw expected_flag samples Trace Actual Claimed.
 destruct(actual_boolean_local_result_payload_unique _ _ _ _ _ _ _ _ _ _ _ Actual Claimed)as[Raw Flag].
 unfold actual_local_published_trace;cbn[fst snd];rewrite <-Raw,<-Flag;destruct flag;exact Trace.
Qed.

Theorem actual_ordered_capacity_arithmetic:forall iw lanes count source_samples results block ordered,
 (0<lanes)%nat->capacity_lane_order results block lanes ordered->
 (forall result,In result ordered->exists samples,capacity_immutable_local_trace iw lanes count source_samples result samples)->
 exists samples,length samples=lanes/\
 Forall2(actual_local_published_trace iw)samples(map capacity_result_published ordered)/\
 (forall lane bucket,nth_error samples lane=Some bucket->actual_lane_complete_indices lanes count lane bucket)/\
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples/\
 map(map actual_half_operand_pair)samples=strided_reduction_terms lanes(immutable_source_values(original_operand_lookup source_samples)count).
Proof.
 intros iw lanes count source_samples results block ordered Positive Ordered Witness.
 assert(Paired:exists samples,Forall2(fun result bucket=>capacity_immutable_local_trace iw lanes count source_samples result bucket)ordered samples).
 { apply forall_element_witnesses_have_ordered_list;exact Witness. }
 destruct Paired as[samples Paired].
 assert(OrderedLength:length ordered=lanes).
 { pose proof(Forall2_length Ordered)as Same;rewrite length_seq in Same;symmetry;exact Same. }
 assert(SampleLength:length samples=lanes)by(rewrite <-(Forall2_length Paired);exact OrderedLength).
 assert(Traces:Forall2(actual_local_published_trace iw)samples(map capacity_result_published ordered)).
 { clear -Paired;induction Paired as[|result bucket results buckets Head Tail IH].
   - constructor.
   - cbn[map];constructor;[exact(proj1 Head)|exact IH]. }
 assert(Identity:Forall(source_half_operand_identity(original_operand_lookup source_samples))samples).
 { clear -Paired;induction Paired as[|result bucket results buckets Head Tail IH].
   - constructor.
   - constructor;[exact(proj1(proj2(proj2 Head)))|exact IH]. }
 assert(Complete:forall lane bucket,nth_error samples lane=Some bucket->actual_lane_complete_indices lanes count lane bucket).
 { intros lane bucket At.
   assert(LaneRange:(lane<lanes)%nat)by(rewrite <-SampleLength;apply nth_error_Some;rewrite At;discriminate).
   assert(Index:nth_error(seq 0 lanes)lane=Some lane).
   { rewrite nth_error_seq;assert(Bound:Nat.ltb lane lanes=true)by(apply Nat.ltb_lt;exact LaneRange);rewrite Bound;cbn;reflexivity. }
   destruct(actual_paired_nth_right _ _ _ _ _ _ _ Paired At)as[result[Result Trace]].
   destruct(actual_paired_nth_left _ _ _ _ _ _ _ Ordered Index)as[other[Other[Member Owner]]].
   rewrite Result in Other;injection Other as Same;subst other.
   destruct Trace as[Published[Complete[Immutable Pairs]]];rewrite Owner in Complete;cbn[context_thread]in Complete;rewrite Nat2N.id in Complete;exact Complete. }
 exists samples;split;[exact SampleLength|]. split;[exact Traces|]. split;[exact Complete|]. split;[exact Identity|].
 eapply(actual_all_lane_values_are_source_partition _ actual_half_operand_pair(original_operand_lookup source_samples)lanes count samples);
 [exact Positive|exact SampleLength| |exact Identity].
 intros lane Range.
 assert(Known:nth_error samples lane=Some(nth lane samples[])).
 { apply nth_error_nth';rewrite SampleLength;exact Range. }
 exact(Complete lane(nth lane samples[])Known).
Qed.

End CapacityProductCap.
