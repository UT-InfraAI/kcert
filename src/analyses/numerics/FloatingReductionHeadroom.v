(** Finite headroom derived from an enclosing source norm and count. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards.
From Kcert.Analyses.numerics Require Import FloatingReductionTree.
From Kcert.Spec.numerics Require Import FloatingArithmetic.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingComputeBridge FloatingGrid HalfProducts FloatingOutput.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
Import ListNotations.
Open Scope Z_scope.

Lemma tree_children_magnitude : forall left_terms right_terms left_count right_count left right,
 rounded_reduction_tree 16777216 0 left_terms left_count left ->
 rounded_reduction_tree 16777216 0 right_terms right_count right ->
 Z.abs(left+right)<=reduction_terms_norm(left_terms++right_terms)+
   accumulation_error_budget(left_count+right_count)16777216 0(reduction_terms_norm(left_terms++right_terms)).
Proof.
 intros left_terms right_terms left_count right_count left right Left Right.
 pose proof(rounded_tree_error 16777216 0 left_terms left_count left ltac:(lia) ltac:(lia) Left)as LeftError.
 pose proof(rounded_tree_error 16777216 0 right_terms right_count right ltac:(lia) ltac:(lia) Right)as RightError.
 pose proof(tree_budget_children left_count right_count 16777216 0
   (reduction_terms_norm left_terms)(reduction_terms_norm right_terms)ltac:(lia)ltac:(lia)
   (reduction_terms_norm_nonnegative left_terms)(reduction_terms_norm_nonnegative right_terms))as Error.
 pose proof(reduction_terms_sum_bounded(left_terms++right_terms))as Ideal.
 rewrite reduction_terms_sum_append,reduction_terms_norm_append in *.
 assert(Combined:Z.abs((left+right)-(reduction_terms_sum left_terms+reduction_terms_sum right_terms))<=
   accumulation_error_budget(left_count+right_count)16777216 0
     (reduction_terms_norm left_terms+reduction_terms_norm right_terms)).
 { replace((left+right)-(reduction_terms_sum left_terms+reduction_terms_sum right_terms))with
    ((left-reduction_terms_sum left_terms)+(right-reduction_terms_sum right_terms))by ring.
   pose proof(Z.abs_triangle(left-reduction_terms_sum left_terms)(right-reduction_terms_sum right_terms));lia. }
 replace(left+right)with(((left+right)-(reduction_terms_sum left_terms+reduction_terms_sum right_terms))+
   (reduction_terms_sum left_terms+reduction_terms_sum right_terms))by ring.
 pose proof(Z.abs_triangle((left+right)-(reduction_terms_sum left_terms+reduction_terms_sum right_terms))
   (reduction_terms_sum left_terms+reduction_terms_sum right_terms));lia.
Qed.

Theorem actual_fp32_tree_enclosing_join_headroom : forall iw left_terms right_terms left_count right_count left right total norm,
 fp32_dot_reduction_trace iw left_terms left_count left ->
 fp32_dot_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP16 total norm=true ->
 reference_below_overflow Binary32 NearestEven
   (numerical_binding_real left+numerical_binding_real right)%R=true.
Proof.
 intros iw left_terms right_terms left_count right_count left right total norm Left Right Count Norm Guard.
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Left)as[a[A LeftTree]].
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Right)as[b[B RightTree]].
 pose proof(tree_children_magnitude _ _ _ _ _ _ LeftTree RightTree)as Magnitude.
 pose proof(reduction_terms_norm_nonnegative(left_terms++right_terms))as Nonnegative.
 pose proof(tree_budget_precision_monotone(left_count+right_count)16777216 2048 0 8388608
  (reduction_terms_norm(left_terms++right_terms)) Nonnegative ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as Precision.
 pose proof(tree_budget_norm_monotone(left_count+right_count)2048 8388608
   (reduction_terms_norm(left_terms++right_terms))norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone(left_count+right_count)total 2048 8388608 norm Count
   ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_add_guard_headroom;[exact A|exact B|].
 unfold product_grid_guardb;apply Z.leb_le;lia.
Qed.

Theorem actual_fp32_tree_enclosing_output_headroom : forall iw terms count result total norm,
 fp32_dot_reduction_trace iw terms count result ->(count<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary16 DotFP16 total norm=true ->
 reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true.
Proof.
 intros iw terms count result total norm Trace Count Norm Guard.
 destruct(actual_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Numerical]].
 pose proof(fp32_tree_within_fp16_accumulation_budget _ _ _ Numerical)as Error.
 pose proof(reduction_terms_sum_bounded terms)as Ideal.
 pose proof(reduction_terms_norm_nonnegative terms)as Nonnegative.
 pose proof(tree_budget_norm_monotone count 2048 8388608(reduction_terms_norm terms)norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone count total 2048 8388608 norm Count ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_output_guard_headroom;[exact Units|].
 unfold product_grid_guardb;apply Z.leb_le.
 replace units with((units-reduction_terms_sum terms)+reduction_terms_sum terms)by ring.
 pose proof(Z.abs_triangle(units-reduction_terms_sum terms)(reduction_terms_sum terms));lia.
Qed.

Theorem actual_fp32_tree_guarded_join : forall iw left_terms right_terms left_count right_count left right result total norm,
 fp32_dot_reduction_trace iw left_terms left_count left ->
 fp32_dot_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP16 total norm=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 fp32_dot_reduction_trace iw(left_terms++right_terms)(S(left_count+right_count))result.
Proof.
 intros; eapply FP32DotJoin;[exact H|exact H0| |exact H4].
 eapply actual_fp32_tree_enclosing_join_headroom; eassumption.
Qed.

Lemma finite_reference_round_identity : forall f rounding(value:reference_value f),
 reference_round f rounding(reference_real f value)=reference_real f value.
Proof.
 intros;unfold reference_round;apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|].
 apply generic_format_FLT;apply Binary.FLT_format_B2R;apply reference_precision_positive.
Qed.

Theorem actual_fp32_zero_add_units : forall iw left right result units,
 float_binding_product_units left=Some units ->float_binding_product_units right=Some 0 ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 float_binding_product_units result=Some units.
Proof.
 intros iw left right result units Left Right Add.
 destruct(float_binding_product_units_invert _ _ Left)as[lraw[-> LUnits]].
 destruct(float_binding_product_units_invert _ _ Right)as[rraw[-> RUnits]].
 destruct(product_units_reference _ _ _ LUnits)as[LValid[LFinite LReal]].
 destruct(product_units_reference _ _ _ RUnits)as[RValid[RFinite RReal]].
 assert(Zero:reference_real Binary32(reference_from_bits Binary32 rraw)=0%R).
 { rewrite RReal,Rmult_0_l;reflexivity. }
 assert(Head:reference_below_overflow Binary32 NearestEven
   (reference_real Binary32(reference_from_bits Binary32 lraw)+reference_real Binary32(reference_from_bits Binary32 rraw))%R=true).
 { rewrite Zero,Rplus_0_r;unfold reference_below_overflow;rewrite finite_reference_round_identity.
   apply Rlt_bool_true;apply reference_real_magnitude. }
 destruct(eval_float_binary_bits _ _ _ _ _ _ _ Add)as[bits[-> Compute]].
 pose proof Compute as Reference;rewrite(floating_compute_binary_reference Binary32 NearestEven FloatingAdd)in Reference.
 apply floating_binary_decoded in Reference.
 destruct(reference_add_finite Binary32 NearestEven(reference_from_bits Binary32 lraw)
   (reference_from_bits Binary32 rraw)LFinite RFinite Head)as[Real Finite].
 assert(ResultReal:reference_real Binary32(reference_from_bits Binary32 bits)=
   (IZR units*bpow radix2(-48))%R).
 { rewrite Reference,Real,Zero,Rplus_0_r,finite_reference_round_identity;exact LReal. }
 cbn[float_binding_product_units];apply product_units_complete.
 - eapply floating_compute_binary_valid;exact Compute.
 - rewrite Reference;exact Finite.
 - exact ResultReal.
Qed.

Theorem actual_fp32_one_zero_add_units : forall iw left right result a b,
 float_binding_product_units left=Some a ->float_binding_product_units right=Some b ->
 (a=0 \/b=0) ->eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 float_binding_product_units result=Some(a+b).
Proof.
 intros iw left right result a b Left Right Zero Add.
 destruct(float_binding_product_units_invert _ _ Left)as[lraw[-> LUnits]].
 destruct(float_binding_product_units_invert _ _ Right)as[rraw[-> RUnits]].
 destruct(product_units_reference _ _ _ LUnits)as[LValid[LFinite LReal]].
 destruct(product_units_reference _ _ _ RUnits)as[RValid[RFinite RReal]].
 assert(ExactRound:reference_round Binary32 NearestEven
   (reference_real Binary32(reference_from_bits Binary32 lraw)+reference_real Binary32(reference_from_bits Binary32 rraw))%R=
   (reference_real Binary32(reference_from_bits Binary32 lraw)+reference_real Binary32(reference_from_bits Binary32 rraw))%R).
 { destruct Zero as[Zero|Zero].
   - rewrite Zero,Rmult_0_l in LReal;rewrite LReal,Rplus_0_l;apply finite_reference_round_identity.
   - rewrite Zero,Rmult_0_l in RReal;rewrite RReal,Rplus_0_r;apply finite_reference_round_identity. }
 assert(Head:reference_below_overflow Binary32 NearestEven
   (reference_real Binary32(reference_from_bits Binary32 lraw)+reference_real Binary32(reference_from_bits Binary32 rraw))%R=true).
 { unfold reference_below_overflow;rewrite ExactRound;apply Rlt_bool_true;destruct Zero as[Zero|Zero].
   - rewrite Zero,Rmult_0_l in LReal;rewrite LReal,Rplus_0_l;apply reference_real_magnitude.
   - rewrite Zero,Rmult_0_l in RReal;rewrite RReal,Rplus_0_r;apply reference_real_magnitude. }
 destruct(eval_float_binary_bits _ _ _ _ _ _ _ Add)as[bits[-> Compute]].
 pose proof Compute as Reference;rewrite(floating_compute_binary_reference Binary32 NearestEven FloatingAdd)in Reference.
 apply floating_binary_decoded in Reference.
 destruct(reference_add_finite Binary32 NearestEven(reference_from_bits Binary32 lraw)
   (reference_from_bits Binary32 rraw)LFinite RFinite Head)as[Real Finite].
 cbn[float_binding_product_units];apply product_units_complete.
 - eapply floating_compute_binary_valid;exact Compute.
 - rewrite Reference;exact Finite.
 - rewrite Reference,Real,ExactRound,LReal,RReal,plus_IZR;ring.
Qed.

Inductive seeded_fp32_reduction_trace iw : list Z ->nat ->runtime_binding ->Prop :=
| SeededFP32Product : forall terms count result,
 fp32_dot_reduction_trace iw terms count result ->seeded_fp32_reduction_trace iw terms count result
| SeededFP32Join : forall left_terms right_terms left_count right_count left right result,
 seeded_fp32_reduction_trace iw left_terms left_count left ->seeded_fp32_reduction_trace iw right_terms right_count right ->
 reference_below_overflow Binary32 NearestEven(numerical_binding_real left+numerical_binding_real right)%R=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 seeded_fp32_reduction_trace iw(left_terms++right_terms)(S(left_count+right_count))result
| SeededFP32ZeroRight : forall terms count left zero result,
 seeded_fp32_reduction_trace iw terms count left ->float_binding_product_units zero=Some 0 ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;zero]=Returned result ->
 seeded_fp32_reduction_trace iw terms count result
| SeededFP32ZeroLeft : forall terms count zero right result,
 float_binding_product_units zero=Some 0 ->seeded_fp32_reduction_trace iw terms count right ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[zero;right]=Returned result ->
 seeded_fp32_reduction_trace iw terms count result.

Theorem actual_seeded_fp32_tree_numerical_trace : forall iw terms count result,
 seeded_fp32_reduction_trace iw terms count result ->exists units,
 float_binding_product_units result=Some units /\rounded_reduction_tree 16777216 0 terms count units.
Proof.
 intros iw terms count result Trace.
 induction Trace as[terms count result Product|left_terms right_terms left_count right_count left right result
   Left IHLeft Right IHRight Head Add|terms count left zero result Left IHLeft Zero Add|
   terms count zero right result Zero Right IHRight Add].
 - eapply actual_fp32_tree_numerical_trace;exact Product.
 - destruct IHLeft as[a[A LeftTree]],IHRight as[b[B RightTree]].
   destruct(eval_float_add_product_units iw left right[left;right]result a b A B(or_introl eq_refl)Head Add)
     as[units[Units Error]].
   exists units;split;[exact Units|];eapply RoundedTreeJoin;[exact LeftTree|exact RightTree|].
   rewrite Z.mul_0_r,Z.add_0_r;exact Error.
 - destruct IHLeft as[units[Units Tree]].
   exists units;split;[eapply actual_fp32_zero_add_units;eassumption|exact Tree].
 - destruct IHRight as[units[Units Tree]].
   pose proof(actual_fp32_one_zero_add_units iw zero right result 0 units Zero Units(or_introl eq_refl)Add)as Result.
   rewrite Z.add_0_l in Result;exists units;auto.
Qed.

Theorem actual_seeded_fp32_tree_enclosing_join_headroom : forall iw left_terms right_terms left_count right_count left right total norm,
 seeded_fp32_reduction_trace iw left_terms left_count left ->
 seeded_fp32_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP16 total norm=true ->
 reference_below_overflow Binary32 NearestEven
   (numerical_binding_real left+numerical_binding_real right)%R=true.
Proof.
 intros iw left_terms right_terms left_count right_count left right total norm Left Right Count Norm Guard.
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Left)as[a[A LeftTree]].
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Right)as[b[B RightTree]].
 pose proof(tree_children_magnitude _ _ _ _ _ _ LeftTree RightTree)as Magnitude.
 pose proof(reduction_terms_norm_nonnegative(left_terms++right_terms))as Nonnegative.
 pose proof(tree_budget_precision_monotone(left_count+right_count)16777216 2048 0 8388608
  (reduction_terms_norm(left_terms++right_terms)) Nonnegative ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as Precision.
 pose proof(tree_budget_norm_monotone(left_count+right_count)2048 8388608
   (reduction_terms_norm(left_terms++right_terms))norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone(left_count+right_count)total 2048 8388608 norm Count
   ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_add_guard_headroom;[exact A|exact B|].
 unfold product_grid_guardb;apply Z.leb_le;lia.
Qed.

Theorem actual_seeded_fp32_tree_enclosing_output_headroom : forall iw terms count result total norm,
 seeded_fp32_reduction_trace iw terms count result ->(count<=total)%nat ->reduction_terms_norm terms<=norm ->
 dot_trace_guardb Binary16 DotFP16 total norm=true ->
 reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true.
Proof.
 intros iw terms count result total norm Trace Count Norm Guard.
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Numerical]].
 pose proof(fp32_tree_within_fp16_accumulation_budget _ _ _ Numerical)as Error.
 pose proof(reduction_terms_sum_bounded terms)as Ideal.
 pose proof(reduction_terms_norm_nonnegative terms)as Nonnegative.
 pose proof(tree_budget_norm_monotone count 2048 8388608(reduction_terms_norm terms)norm ltac:(lia) Norm)as NormOrder.
 pose proof(tree_budget_count_monotone count total 2048 8388608 norm Count ltac:(lia)ltac:(lia)ltac:(lia))as CountOrder.
 unfold dot_trace_guardb in Guard;apply Bool.andb_true_iff in Guard as[NonnegativeNorm Limit].
 apply Z.leb_le in Limit;unfold dot_accumulation_budget in Limit;cbn[dot_rounding_denominator dot_rounding_noise]in Limit.
 eapply binding_output_guard_headroom;[exact Units|].
 unfold product_grid_guardb;apply Z.leb_le.
 replace units with((units-reduction_terms_sum terms)+reduction_terms_sum terms)by ring.
 pose proof(Z.abs_triangle(units-reduction_terms_sum terms)(reduction_terms_sum terms));lia.
Qed.

Theorem actual_seeded_fp32_tree_guarded_join : forall iw left_terms right_terms left_count right_count left right result total norm,
 seeded_fp32_reduction_trace iw left_terms left_count left ->
 seeded_fp32_reduction_trace iw right_terms right_count right ->
 (left_count+right_count<=total)%nat ->reduction_terms_norm(left_terms++right_terms)<=norm ->
 dot_trace_guardb Binary32 DotFP16 total norm=true ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[left;right]=Returned result ->
 seeded_fp32_reduction_trace iw(left_terms++right_terms)(S(left_count+right_count))result.
Proof.
 intros; eapply SeededFP32Join;[exact H|exact H0| |exact H4].
 eapply actual_seeded_fp32_tree_enclosing_join_headroom; eassumption.
Qed.

Theorem actual_seeded_fp32_reordered_tree_stored_error : forall iw original reordered count result stored,
 Permutation original reordered ->seeded_fp32_reduction_trace iw reordered count result ->
 reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true ->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned stored ->
 exists units,half_binding_units stored=Some units /\Z.abs(16777216*units-reduction_terms_sum original)<=
 dot_stored_budget DotFP16(length original)(reduction_terms_norm original).
Proof.
 intros iw original reordered count result stored Order Trace Head Store.
 destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Tree]].
 destruct(fp32_reordered_tree_within_fp16_source_budget _ _ _ _ Order Tree)as[Count Error].
 eapply eval_float_truncate_final_rounding;[exact Units|exact Head|exact Store| |exact Error].
 apply reduction_terms_sum_bounded.
Qed.

Theorem actual_seeded_fp32_tree_stored_output_relation : forall iw tail initial samples accumulator original terms
  reordered count result candidate,
  half_dot_fold_trace iw tail initial samples accumulator ->
  half_dot_terms half_binding_units samples=Some terms ->
  float_binding_product_units initial=Some 0 ->
  dot_trace_guardb Binary32 DotFP32(length samples)(half_dot_term_norm terms)=true ->
  dot_trace_guardb Binary16 DotFP32(length samples)(half_dot_term_norm terms)=true ->
  eval_floating iw (FloatTruncate NearestEven)[accumulator]=Returned original ->
  Permutation terms reordered ->seeded_fp32_reduction_trace iw reordered count result ->
  reference_below_overflow Binary16 NearestEven(numerical_binding_real result)=true ->
  eval_floating iw (FloatTruncate NearestEven)[result]=Returned candidate ->
  exists reference actual,
    original=FloatingBinding(FloatBits Binary16 reference) /\
    candidate=FloatingBinding(FloatBits Binary16 actual) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16(length samples)(half_dot_term_norm terms))reference actual.
Proof.
  intros iw tail initial samples accumulator original terms reordered count result candidate
    Source Terms Initial SourceGuard SourceOutputGuard Original Order Tree CandidateHead Candidate.
  pose proof(half_dot_terms_length _ _ _ Terms)as Length.
  rewrite <-Length in SourceGuard,SourceOutputGuard.
  destruct(half_dot_actual_fold_stored_budget _ _ _ _ _ _ _ Source Terms Initial SourceGuard SourceOutputGuard Original)
    as [source_units [SourceUnits SourceError]].
  destruct(actual_seeded_fp32_reordered_tree_stored_error iw terms reordered count result candidate Order Tree CandidateHead Candidate)
    as [candidate_units [CandidateUnits CandidateError]].
  rewrite reduction_terms_original_sum,reduction_terms_original_norm,Length in CandidateError.
  destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Tree)as [units [Units Numerical]].
  pose proof(rounded_tree_leaf_and_join_count _ _ _ _ _ Numerical)as Count.
  pose proof(Permutation_length Order)as OrderLength.
  assert(Positive:(0<length samples)%nat)by lia.
  destruct(half_binding_units_invert _ _ SourceUnits)as [reference [Reference SourceRaw]].
  destruct(half_binding_units_invert _ _ CandidateUnits)as [actual [Actual CandidateRaw]].
  exists reference,actual;split;[exact Reference|];split;[exact Actual|].
  eapply finite_dot_result_budget;[exact Positive|apply half_dot_term_norm_nonnegative
    |eapply finite_units_valid;exact SourceRaw|eapply finite_units_valid;exact CandidateRaw
    |exact SourceRaw|exact CandidateRaw|exact SourceError|exact CandidateError].
Qed.
