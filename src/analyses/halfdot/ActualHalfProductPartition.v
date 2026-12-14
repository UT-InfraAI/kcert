(** Actual guarded products match source-indexed FP16 operand pairs.
    Prefix lookup identity is established by the compiled source transport. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace base.StridedReductionPartition base.RoundedReductionTree.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Definition actual_half_operand_pair(sample:Z*(runtime_binding*(runtime_binding*runtime_binding))) :=
 (fst(snd sample),fst(snd(snd sample))).
Definition actual_fp32_product(sample:Z*(runtime_binding*(runtime_binding*runtime_binding))) := snd(snd(snd sample)).
Definition source_half_pair_term(pair:runtime_binding*runtime_binding) :=
 match half_binding_units(fst pair),half_binding_units(snd pair)with
 |Some a,Some b=>Some(a*b)|_,_=>None end.
Definition source_half_term_lookup(source:nat->runtime_binding*runtime_binding)index :=
 match source_half_pair_term(source index)with Some term=>term|None=>0 end.
Definition source_half_operand_identity(source:nat->runtime_binding*runtime_binding)samples :=
 actual_sample_lookup_identity actual_half_operand_pair source samples.
Definition source_half_term_defined(source:nat->runtime_binding*runtime_binding)index :=
 source_half_pair_term(source index)=Some(source_half_term_lookup source index).
Theorem actual_half_operand_lane_identity : forall source lanes count lane samples,
 (0<lanes)%nat ->(lane<lanes)%nat ->actual_lane_complete_indices lanes count lane samples ->
 source_half_operand_identity source samples ->
 map actual_half_operand_pair samples=nth lane(strided_reduction_terms lanes(immutable_source_values source count))[].
Proof. intros;eapply actual_lane_values_match_source_bucket;eassumption. Qed.
Lemma actual_product_terms_index_lookup : forall samples terms(source:nat->Z),
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products samples)terms ->
 Forall(fun sample=>float_binding_product_units(actual_fp32_product sample)=Some(source(Z.to_nat(fst sample))))samples ->
 terms=map source(actual_lane_indices samples).
Proof.
 intros samples;induction samples as[|sample samples IH];intros terms source Products Lookup.
 - inversion Products;reflexivity.
 - inversion Products as[|product term products rest Units Following];subst.
   inversion Lookup as[|head tail Known Rest];subst.
   change(float_binding_product_units(actual_fp32_product sample)=Some term)in Units.
   rewrite Known in Units;inversion Units;subst term.
   cbn[actual_lane_indices map];f_equal;eapply IH;eassumption.
Qed.
Definition actual_guarded_lane iw samples := exists initial valid result,
 local_fp32_fold_trace iw initial valid samples result true.
Definition immutable_source_operand_samples(source:nat->runtime_binding*runtime_binding)indices :=
 map(fun index=>(Z.of_nat index,source index))indices.
Lemma half_dot_pair_term_cons : forall iw_index(pair:runtime_binding*runtime_binding)rest,
 half_dot_terms half_binding_units((iw_index,pair)::rest)=
 match source_half_pair_term pair,half_dot_terms half_binding_units rest with
 |Some term,Some terms=>Some(term::terms)|_,_=>None end.
Proof.
 intros;destruct pair as[lhs rhs];unfold source_half_pair_term;cbn[half_dot_terms fst snd].
 destruct(half_binding_units lhs), (half_binding_units rhs), (half_dot_terms half_binding_units rest);reflexivity.
Qed.
Theorem immutable_source_defined_half_terms : forall source indices,
 Forall(source_half_term_defined source)indices ->
 half_dot_terms half_binding_units(immutable_source_operand_samples source indices)=Some(map(source_half_term_lookup source)indices).
Proof.
 intros source indices Defined;induction Defined;cbn[immutable_source_operand_samples map];[reflexivity|].
 rewrite half_dot_pair_term_cons,H.
 fold(immutable_source_operand_samples source l);rewrite IHDefined;reflexivity.
Qed.

End CapacityProductCap.
