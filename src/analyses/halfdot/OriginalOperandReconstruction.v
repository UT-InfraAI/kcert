(** Bounded lookup reconstructs the complete ordered immutable source sample
    list. Its count, norm, and finite flag therefore keep their source meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding ExecutionOutcome.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace halfdot.ActualHalfProductPartition.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
Import ListNotations.
Open Scope Z_scope.
Lemma source_index_sequence_shift:forall count start,
 seq(S start)count=map S(seq start count).
Proof. induction count;intros;cbn[seq map];[reflexivity|f_equal;apply IHcount]. Qed.
Lemma source_indexed_values_complete:forall A(values:list A)default,
 map(fun index=>nth index values default)(seq 0(length values))=values.
Proof.
 intros A values;induction values as[|head rest IH];intros default;[reflexivity|].
 cbn[length seq map nth];rewrite source_index_sequence_shift,map_map;cbn[nth].
 rewrite IH;reflexivity.
Qed.
Lemma source_pair_list_reconstruction:forall A B(samples:list(A*B)),
 combine(map fst samples)(map snd samples)=samples.
Proof. intros A B samples;induction samples as[|[first second]rest IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma source_indexed_pair_maps:forall A B C(first:A->B)(second:A->C)indices,
 map(fun index=>(first index,second index))indices=combine(map first indices)(map second indices).
Proof. intros A B C first second indices;induction indices;cbn;[reflexivity|rewrite IHindices;reflexivity]. Qed.
Theorem original_operand_lookup_values_complete:forall samples count,
 length samples=count->
 map(original_operand_lookup samples)(seq 0 count)=map snd samples.
Proof.
 intros samples count Length;subst count;unfold original_operand_lookup.
 rewrite <-(map_map (fun index=>nth index samples(0,(source_half_dot_zero,source_half_dot_zero)))snd(seq 0(length samples))).
 rewrite source_indexed_values_complete;reflexivity.
Qed.
Theorem original_operand_collector_indices:forall count form fuel iw cfg context parent induction carry lower memory samples,
 collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry lower memory=Returned samples->
 map fst samples=map(fun index=>lower+Z.of_nat index)(seq 0 count).
Proof.
 induction count as[|count IH];intros form fuel iw cfg context parent induction carry lower memory samples Collected.
 - cbn[collect_original_half_dot_operand_prefixes]in Collected;inversion Collected;reflexivity.
 - cbn[collect_original_half_dot_operand_prefixes]in Collected.
   destruct(observe_original_half_dot_operands form fuel iw cfg context parent induction carry lower memory)
   as[pair|reason| |reason|reason];cbn[bind_execution]in Collected;try discriminate.
   destruct(collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry(lower+1)memory)
   as[following|reason| |reason|reason]eqn:Rest;cbn[bind_execution]in Collected;try discriminate.
   inversion Collected;subst samples;cbn[seq map fst];rewrite Z.add_0_r.
   rewrite(IH _ _ _ _ _ _ _ _ _ _ _ Rest),source_index_sequence_shift,map_map.
   f_equal;apply map_ext;intro index;rewrite Nat2Z.inj_succ;lia.
Qed.
Theorem original_operand_lookup_reconstructs_samples:forall samples count,
 length samples=count->map fst samples=map Z.of_nat(seq 0 count)->
 immutable_source_operand_samples(original_operand_lookup samples)(seq 0 count)=samples.
Proof.
 intros samples count Length Indices;unfold immutable_source_operand_samples.
 rewrite source_indexed_pair_maps,(original_operand_lookup_values_complete _ _ Length),<-Indices.
 apply source_pair_list_reconstruction.
Qed.
Theorem actual_original_operand_lookup_reconstructs_samples:forall count form fuel iw cfg context parent induction carry memory samples,
 collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry 0 memory=Returned samples->
 immutable_source_operand_samples(original_operand_lookup samples)(seq 0 count)=samples/\length samples=count.
Proof.
 intros count form fuel iw cfg context parent induction carry memory samples Collected.
 pose proof(original_operand_collector_length _ _ _ _ _ _ _ _ _ _ _ _ Collected)as Length.
 split;[|exact Length];apply original_operand_lookup_reconstructs_samples;[exact Length|].
 pose proof(original_operand_collector_indices _ _ _ _ _ _ _ _ _ _ _ _ Collected)as Indices.
 cbn[Z.add]in Indices;exact Indices.
Qed.
