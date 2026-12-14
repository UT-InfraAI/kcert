From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace base.StridedReductionPartition base.RoundedReductionTree.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
From Kcert.Analyses.numerics Require Import FP32LocalGuards.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem actual_true_fold_source_product_lookup {product_cap:half_product_cap} : forall iw initial valid samples result final_flag source,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw initial valid samples result final_flag ->final_flag=true ->
 source_half_operand_identity source samples ->
 Forall(fun sample=>float_binding_product_units(actual_fp32_product sample)=Some(source_half_term_lookup source(Z.to_nat(fst sample))) /\
 source_half_term_defined source(Z.to_nat(fst sample)))samples.
Proof.
 intros iw initial valid samples result final_flag source Trace;induction Trace;intros Final Identity.
 - constructor.
 - inversion Identity as[|head tail Original TailIdentity];subst.
   destruct((local_fp32_fold_true_products (product_cap:=product_cap)) _ _ _ _ _ _ Trace eq_refl)as[NextTrue _].
   destruct((local_fp32_step_true_product (product_cap:=product_cap)) _ _ _ _ _ _ _ _ H NextTrue)as[_[a[b[A[B[Product Cap]]]]]].
   assert(Known:source_half_pair_term(source(Z.to_nat index))=Some(a*b)).
   { change((lhs,rhs)=source(Z.to_nat index))in Original;rewrite <-Original.
     unfold source_half_pair_term;cbn[fst snd];rewrite A,B;reflexivity. }
   constructor.
   + cbn[actual_fp32_product fst snd];unfold source_half_term_defined,source_half_term_lookup;rewrite Known;split;[exact Product|reflexivity].
   + apply IHTrace;[reflexivity|exact TailIdentity].
Qed.

Theorem actual_true_fold_original_terms {product_cap:half_product_cap} : forall iw initial valid samples result source,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw initial valid samples result true ->source_half_operand_identity source samples ->
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some(map(source_half_term_lookup source)(actual_lane_indices samples)) /\
 Forall(fun term=>Z.abs term<=(bounded_product_units product_cap))(map(source_half_term_lookup source)(actual_lane_indices samples)) /\
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products samples)
 (map(source_half_term_lookup source)(actual_lane_indices samples)) /\
 Forall(source_half_term_defined source)(actual_lane_indices samples).
Proof.
 intros iw initial valid samples result source Trace Identity.
 pose proof((actual_true_fold_source_product_lookup (product_cap:=product_cap)) _ _ _ _ _ _ _ Trace eq_refl Identity)as Lookup.
 destruct((local_fp32_fold_true_products (product_cap:=product_cap)) _ _ _ _ _ _ Trace eq_refl)as[_[terms[Terms[Caps Products]]]].
 assert(ProductLookup:Forall(fun sample=>float_binding_product_units(actual_fp32_product sample)=Some(source_half_term_lookup source(Z.to_nat(fst sample))))samples).
 { eapply Forall_impl;[|exact Lookup];intros sample[Known Defined];exact Known. }
 pose proof(actual_product_terms_index_lookup _ _ _ Products ProductLookup)as ->.
 repeat split;try assumption.
 unfold actual_lane_indices;apply Forall_map.
 eapply Forall_impl;[|exact Lookup];intros sample[Known Defined];exact Defined.
Qed.

Theorem actual_true_lane_original_terms_bounds {product_cap:half_product_cap} : forall iw initial valid samples result source lanes count lane,
 (local_fp32_fold_trace (product_cap:=product_cap)) iw initial valid samples result true ->source_half_operand_identity source samples ->
 (0<lanes)%nat ->(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane samples ->
 let original:=immutable_source_values(source_half_term_lookup source)count in
 let lane_terms:=nth lane(strided_reduction_terms lanes original)[] in
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some lane_terms /\
 (length lane_terms<=length original)%nat /\(reduction_terms_norm lane_terms<=reduction_terms_norm original)%Z.
Proof.
 intros iw initial valid samples result source lanes count lane Trace Identity Positive Lane Complete;cbn zeta.
 destruct((actual_true_fold_original_terms (product_cap:=product_cap)) _ _ _ _ _ _ Trace Identity)as[Terms Rest].
 destruct Complete as(Indices&Bounds&Stop).
 rewrite(actual_lane_indices_are_source_bucket _ _ _ _ Positive Lane Indices Bounds Stop),<-immutable_source_lane_by_index in Terms.
 split;[exact Terms|apply strided_reduction_lane_bounds;assumption].
Qed.

Theorem actual_true_all_lane_terms_match_executions {product_cap:half_product_cap} : forall iw samples source,
 Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples ->Forall(source_half_operand_identity source)samples ->
 Forall2(fun lane_samples terms=>
 half_dot_terms half_binding_units(local_fp32_operand_samples lane_samples)=Some terms /\
 Forall(fun term=>Z.abs term<=(bounded_product_units product_cap))terms /\
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products lane_samples)terms)
 samples(map(fun lane_samples=>map(source_half_term_lookup source)(actual_lane_indices lane_samples))samples).
Proof.
 intros iw samples source Guarded;induction Guarded;intros Identity;cbn;[constructor|].
 inversion Identity as[|head tail Lookup Rest];subst;constructor.
 - destruct H as(initial&valid&result&Trace).
   destruct((actual_true_fold_original_terms (product_cap:=product_cap)) _ _ _ _ _ _ Trace Lookup)as[Terms[Caps[Products Defined]]].
   repeat split;assumption.
 - apply IHGuarded;exact Rest.
Qed.

Theorem actual_true_all_lane_source_terms_defined {product_cap:half_product_cap} : forall iw lanes count samples source,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples ->Forall(source_half_operand_identity source)samples ->
 Forall(source_half_term_defined source)(seq 0 count).
Proof.
 intros iw lanes count samples source Positive Length Complete Guarded Identity.
 destruct(actual_all_lanes_cover_source_once _ _ _ Positive Length Complete)as[Coverage Unique].
 assert(Actual:Forall(source_half_term_defined source)(concat(actual_all_lane_indices samples))).
 { clear Length Complete Coverage Unique Positive;induction Guarded.
   - constructor.
   - inversion Identity as[|head tail Original RestIdentity];subst.
     destruct H as(initial&valid&result&Trace).
     destruct((actual_true_fold_original_terms (product_cap:=product_cap)) _ _ _ _ _ _ Trace Original)as[Terms[Caps[Products Defined]]].
     cbn[actual_all_lane_indices map concat];apply Forall_app;split;[exact Defined|apply IHGuarded;exact RestIdentity]. }
 eapply Permutation_Forall;[apply Permutation_sym;exact Coverage|exact Actual].
Qed.

Theorem actual_true_all_lane_original_partition {product_cap:half_product_cap} : forall iw lanes count samples source,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[]))->
 Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples ->Forall(source_half_operand_identity source)samples ->
 let original:=immutable_source_values(source_half_term_lookup source)count in
 let actual_terms:=map(fun lane_samples=>map(source_half_term_lookup source)(actual_lane_indices lane_samples))samples in
 half_dot_terms half_binding_units(immutable_source_operand_samples source(seq 0 count))=Some original /\
 actual_terms=strided_reduction_terms lanes original /\
 Permutation original(concat actual_terms) /\
 length(concat actual_terms)=length original /\
 reduction_terms_sum original=reduction_terms_sum(concat actual_terms) /\
 reduction_terms_norm original=reduction_terms_norm(concat actual_terms).
Proof.
 intros iw lanes count samples source Positive Length Complete Guarded Identity;cbn zeta.
 assert(Defined:Forall(source_half_term_defined source)(seq 0 count)).
 { eapply (actual_true_all_lane_source_terms_defined (product_cap:=product_cap));eassumption. }
 assert(Partition:map(fun lane_samples=>map(source_half_term_lookup source)(actual_lane_indices lane_samples))samples=
 strided_reduction_terms lanes(immutable_source_values(source_half_term_lookup source)count)).
 { rewrite immutable_source_partition_by_index,<- (actual_all_lanes_are_source_partition _ _ _ Positive Length Complete).
   unfold actual_all_lane_indices;rewrite map_map;reflexivity. }
 split;[apply immutable_source_defined_half_terms;exact Defined|].
 split;[exact Partition|];rewrite Partition;split.
 - apply strided_reduction_terms_complete;exact Positive.
 - split;[apply strided_reduction_terms_count;exact Positive|apply strided_reduction_original_sum_norm;exact Positive].
Qed.

Theorem actual_true_all_lane_original_product_caps {product_cap:half_product_cap} : forall iw lanes count samples source,
 (0<lanes)%nat ->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane(nth lane samples[])) ->
 Forall((actual_guarded_lane (product_cap:=product_cap)) iw)samples ->Forall(source_half_operand_identity source)samples ->
 Forall(fun term=>Z.abs term<=(bounded_product_units product_cap))(immutable_source_values(source_half_term_lookup source)count).
Proof.
 intros iw lanes count samples source Positive Length Complete Guarded Identity.
 destruct((actual_true_all_lane_original_partition (product_cap:=product_cap)) _ _ _ _ _ Positive Length Complete Guarded Identity)
 as(Terms&Partition&Coverage&Count&Sum&Norm).
 assert(Caps:Forall(fun term=>Z.abs term<=(bounded_product_units product_cap))
 (concat(map(fun lane_samples=>map(source_half_term_lookup source)(actual_lane_indices lane_samples))samples))).
 { clear Length Complete Positive Coverage Partition Count Sum Norm Terms.
   induction Guarded;cbn[map concat];[constructor|].
   inversion Identity as[|head tail Lookup Rest];subst.
   destruct H as(initial&valid&result&Trace).
   destruct((actual_true_fold_original_terms (product_cap:=product_cap)) _ _ _ _ _ _ Trace Lookup)as[Values[Cap[Products Defined]]].
   apply Forall_app;split;[exact Cap|apply IHGuarded;exact Rest]. }
 eapply Permutation_Forall;[apply Permutation_sym;exact Coverage|exact Caps].
Qed.
