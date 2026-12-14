From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotNumericalTrace halfdot.GuardedHalfDotSyntax prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport base.StridedReductionPartition base.RoundedReductionTree.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Domains.halfdot Require Import FP32LocalFor.
From Kcert.Test.ir Require Import FP32LocalRegression.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
From Kcert.Domains.halfdot Require Import ActualLoopSourceLookup.
From Kcert.Analyses.numerics Require Import ActualHalfProductPartitionNumerics FP32LocalGuards.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation LocalFP32Step := (LocalFP32Step (product_cap:=ProductCap128)).
Local Notation actual_guarded_lane := (actual_guarded_lane (product_cap:=ProductCap128)).
Local Notation actual_true_all_lane_original_partition := (actual_true_all_lane_original_partition (product_cap:=ProductCap128)).
Local Notation actual_true_all_lane_original_product_caps := (actual_true_all_lane_original_product_caps (product_cap:=ProductCap128)).
Local Notation actual_true_all_lane_source_terms_defined := (actual_true_all_lane_source_terms_defined (product_cap:=ProductCap128)).
Local Notation actual_true_all_lane_terms_match_executions := (actual_true_all_lane_terms_match_executions (product_cap:=ProductCap128)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=ProductCap128)).
Local Notation local_fp32_for_source_trace := (local_fp32_for_source_trace (product_cap:=ProductCap128)).
Local Notation local_fp32_generated_loop_source_trace := (local_fp32_generated_loop_source_trace (product_cap:=ProductCap128)).
Definition constant_half_source left right(_index:nat) :=
 (FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right)).
Definition partition_sample(index:Z) := (index,(local_half_one,(local_half_two,local_float_two))).
Definition partition_three_lanes : list local_fp32_samples :=
 [map partition_sample[0;3;6];map partition_sample[1;4;7];map partition_sample[2;5]].

Example partition_stride_32_partial_round :
 actual_lane_indices local_three_samples=nth 1(strided_reduction_indices 32 67)[].
Proof.
 eapply actual_lane_indices_are_source_bucket;[lia|lia|exact local_three_samples_use_stride_32| |].
 - repeat constructor;cbn;lia.
 - cbn[local_three_samples length];lia.
Qed.
Example partition_stride_32_short_last_lane :
 actual_lane_indices[partition_sample 31]=nth 31(strided_reduction_indices 32 33)[].
Proof. eapply actual_lane_indices_are_source_bucket;[lia|lia|repeat constructor|repeat constructor;cbn;lia|cbn;lia]. Qed.
Example partition_stride_32_empty_lane :
 actual_lane_indices[]=nth 31(strided_reduction_indices 32 3)[].
Proof. eapply actual_lane_indices_are_source_bucket;[lia|lia|constructor|constructor|cbn;lia]. Qed.
Example partition_stride_32_empty_source :
 actual_lane_indices[]=nth 0(strided_reduction_indices 32 0)[].
Proof. eapply actual_lane_indices_are_source_bucket;[lia|lia|constructor|constructor|cbn;lia]. Qed.
Example partition_full_empty_source :
 actual_all_lane_indices(repeat([]:local_fp32_samples)32)=strided_reduction_indices 32 0.
Proof. vm_compute;reflexivity. Qed.
Example partition_immutable_index_values_use_stable_order :
 strided_reduction_terms 3(immutable_source_values Z.of_nat 8)=[[0;3;6];[1;4;7];[2;5]].
Proof. vm_compute;reflexivity. Qed.
Example partition_signed_terms_preserve_sum_and_norm :
 let terms:=[-2;1;-3;0;4;-5;6;-7]in
 reduction_terms_sum terms=reduction_terms_sum(concat(strided_reduction_terms 3 terms)) /\
 reduction_terms_norm terms=reduction_terms_norm(concat(strided_reduction_terms 3 terms)).
Proof. apply strided_reduction_original_sum_norm;lia. Qed.
Example partition_nonnegative_general_endpoint :
 actual_lane_indices local_three_samples=nth(Z.to_nat 1)(strided_reduction_indices(Z.to_nat 32)(Z.to_nat 67))[].
Proof. eapply actual_nonnegative_lane_indices_source_bucket;try lia;[exact local_three_samples_use_stride_32|repeat constructor;cbn;lia|cbn[local_three_samples length];lia]. Qed.
Example partition_early_prefix_has_valid_indices :
 local_fp32_sample_indices 1 32[partition_sample 1] /\Forall(fun sample=>fst sample<66)[partition_sample 1].
Proof. split;repeat constructor;cbn;lia. Qed.
Example partition_early_prefix_lacks_complete_stop :
 ~actual_lane_complete_indices 32 66 1[partition_sample 1].
Proof. intros(_&_&Stop);cbn[partition_sample length]in Stop;lia. Qed.
Example partition_duplicate_index_cannot_supply_progression :
 ~local_fp32_sample_indices 1 32[partition_sample 1;partition_sample 1].
Proof. intros Trace;inversion Trace as[|? ? ? ? ? ? Tail];subst;inversion Tail. Qed.

Example partition_three_lanes_complete : forall lane,(lane<3)%nat ->
 actual_lane_complete_indices 3 8 lane(nth lane partition_three_lanes[]).
Proof.
 intros[|[|[|lane]]]Bound;[| | |lia];unfold actual_lane_complete_indices;
 cbn[partition_three_lanes partition_sample map nth];repeat split;try(repeat constructor;cbn;lia);cbn;lia.
Qed.
Example partition_three_lanes_exact_indices :
 actual_all_lane_indices partition_three_lanes=strided_reduction_indices 3 8.
Proof. eapply actual_all_lanes_are_source_partition;[lia|reflexivity|exact partition_three_lanes_complete]. Qed.
Example partition_three_lanes_complete_unique :
 Permutation(seq 0 8)(concat(actual_all_lane_indices partition_three_lanes)) /\
 NoDup(concat(actual_all_lane_indices partition_three_lanes)).
Proof. eapply actual_all_lanes_cover_source_once with(lanes:=3%nat);[lia|reflexivity|exact partition_three_lanes_complete]. Qed.
Example partition_missing_lane_fails_static_count : length(tl partition_three_lanes)<>3%nat.
Proof. discriminate. Qed.
Example partition_constant_original_identity :
 Forall(source_half_operand_identity(constant_half_source 15360 16384))partition_three_lanes.
Proof. repeat constructor;reflexivity. Qed.
Example partition_wrong_original_identity_rejected :
 ~source_half_operand_identity(constant_half_source 15360 15360)[partition_sample 0].
Proof. intros Identity;inversion Identity as[|? ? Head];discriminate Head. Qed.

Example partition_three_lanes_actual_guards :
 Forall(actual_guarded_lane Index64)partition_three_lanes.
Proof.
 unfold partition_three_lanes;repeat constructor;unfold actual_guarded_lane.
 - exists local_fp32_zero,true,local_float_six.
   eapply LocalFP32Step;[exact local_actual_one_product_step|].
   eapply LocalFP32Step;[exact local_actual_two_product_step|].
   eapply LocalFP32Step;[exact local_actual_third_product_step|constructor].
 - exists local_fp32_zero,true,local_float_six.
   eapply LocalFP32Step;[exact local_actual_one_product_step|].
   eapply LocalFP32Step;[exact local_actual_two_product_step|].
   eapply LocalFP32Step;[exact local_actual_third_product_step|constructor].
 - exists local_fp32_zero,true,local_float_four.
   eapply LocalFP32Step;[exact local_actual_one_product_step|].
   eapply LocalFP32Step;[exact local_actual_two_product_step|constructor].
Qed.
Example partition_collective_guard_derives_original_finiteness :
 Forall(source_half_term_defined(constant_half_source 15360 16384))(seq 0 8).
Proof.
 eapply actual_true_all_lane_source_terms_defined with(samples:=partition_three_lanes)(iw:=Index64)(lanes:=3%nat);
 [lia|reflexivity|exact partition_three_lanes_complete|exact partition_three_lanes_actual_guards|exact partition_constant_original_identity].
Qed.
Example partition_collective_guard_derives_original_product_caps :
 Forall(fun term=>Z.abs term<=half_product_guard_units)
 (immutable_source_values(source_half_term_lookup(constant_half_source 15360 16384))8).
Proof.
 eapply actual_true_all_lane_original_product_caps with(samples:=partition_three_lanes)(iw:=Index64)(lanes:=3%nat);
 [lia|reflexivity|exact partition_three_lanes_complete|exact partition_three_lanes_actual_guards|exact partition_constant_original_identity].
Qed.
Example partition_actual_products_preserve_original_terms :
 let source:=constant_half_source 15360 16384 in
 let original:=immutable_source_values(source_half_term_lookup source)8 in
 let terms:=map(fun samples=>map(source_half_term_lookup source)(actual_lane_indices samples))partition_three_lanes in
 half_dot_terms half_binding_units(immutable_source_operand_samples source(seq 0 8))=Some original /\
 terms=strided_reduction_terms 3 original /\Permutation original(concat terms) /\
 length(concat terms)=length original /\reduction_terms_sum original=reduction_terms_sum(concat terms) /\
 reduction_terms_norm original=reduction_terms_norm(concat terms).
Proof.
 apply actual_true_all_lane_original_partition with(iw:=Index64);
 [lia|reflexivity|exact partition_three_lanes_complete|exact partition_three_lanes_actual_guards|exact partition_constant_original_identity].
Qed.
Example partition_actual_product_correspondence :
 Forall2(fun samples terms=>half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms /\
 Forall(fun term=>Z.abs term<=half_product_guard_units)terms /\
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products samples)terms)
 partition_three_lanes(map(fun samples=>map(source_half_term_lookup(constant_half_source 15360 16384))(actual_lane_indices samples))partition_three_lanes).
Proof. eapply actual_true_all_lane_terms_match_executions;[exact partition_three_lanes_actual_guards|exact partition_constant_original_identity]. Qed.
Example partition_partial_lane_enclosed_count_norm :
 (length(map(source_half_term_lookup(constant_half_source 15360 16384))(actual_lane_indices local_three_samples))<=67)%nat /\
 reduction_terms_norm(map(source_half_term_lookup(constant_half_source 15360 16384))(actual_lane_indices local_three_samples))<=
 reduction_terms_norm(immutable_source_values(source_half_term_lookup(constant_half_source 15360 16384))67).
Proof.
 assert(Complete:actual_lane_complete_indices 32 67 1 local_three_samples).
 { unfold actual_lane_complete_indices;repeat split;[exact local_three_samples_use_stride_32|repeat constructor;cbn;lia|cbn[local_three_samples length];lia]. }
 pose proof(actual_lane_term_count_norm_containment(source_half_term_lookup(constant_half_source 15360 16384))32 67 1 local_three_samples
 ltac:(lia)ltac:(lia)Complete)as Bounds.
 unfold immutable_source_values in Bounds;rewrite length_map in Bounds;exact Bounds.
Qed.
Example partition_nan_is_not_a_defined_source_product :
 source_half_pair_term(constant_half_source 32256 15360 0)=None.
Proof. vm_compute;reflexivity. Qed.

Example partition_actual_runtime_retains_source_lookup : forall swapped left right fuel lane upper stride valid values final,
 local_run fuel swapped left right lane upper stride valid=Returned(values,final) ->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=local_memory /\
 local_fp32_fold_trace Index64 local_fp32_zero valid samples result flag /\local_fp32_sample_indices lane stride samples /\
 (length samples<=fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\upper<=lane+Z.of_nat(length samples)*stride /\
 source_half_operand_identity(constant_half_source left right)samples.
Proof.
 intros swapped left right fuel lane upper stride valid values final Execute.
 unfold local_run,local_body in Execute.
 eapply local_fp32_generated_loop_source_trace with(form:=local_form swapped)(ids:=local_ids)(parent:=local_parent left right)(induction:=14%nat);
 [apply local_shape_checked|reflexivity|reflexivity|reflexivity| |exact Execute].
 intros index seed flag state local Bind remaining operands Prefix.
 cbn[half_dot_prefix local_form eval_instruction_prefix]in Prefix;inversion Prefix;subst operands.
 exists left,right;split;[rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind);[reflexivity|cbn;intuition congruence]|].
 split;[rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind);[reflexivity|cbn;intuition congruence]|reflexivity].
Qed.
Example partition_nan_runtime_keeps_raw_identity_and_false_flag : forall result,
 local_run 1 false 32256 15360 0 1 32 true=Returned([result;guarded_dot_flag_binding false],local_memory) ->
 exists samples,source_half_operand_identity(constant_half_source 32256 15360)samples /\
 local_fp32_fold_trace Index64 local_fp32_zero true samples result false /\local_fp32_sample_indices 0 32 samples /\
 Forall(fun sample=>fst sample<1)samples /\1<=Z.of_nat(length samples)*32.
Proof.
 intros result Execute.
 destruct(partition_actual_runtime_retains_source_lookup _ _ _ _ _ _ _ _ _ _ Execute)
 as(samples&actual&flag&Values&Memory&Trace&Indices&Length&Bounds&Stop&Identity).
 inversion Values;subst actual;assert(flag=false)by(destruct flag;cbn[guarded_dot_flag_binding guarded_dot_flag_value]in Values;congruence);subst flag.
 exists samples;repeat split;assumption.
Qed.
Example partition_empty_runtime_keeps_identity_without_finite_operands :
 local_run 0 false 32256 31744 32 32 32 true=Returned([local_fp32_zero;guarded_dot_flag_binding true],local_memory) /\
 source_half_operand_identity(constant_half_source 32256 31744)[].
Proof. split;[apply local_fp32_empty_lane;lia|constructor]. Qed.

Example partition_actual_structured_for_lookup : forall local final,
 local_instruction_run 9 1 66 32=Returned(local,final) ->
 exists samples result flag,final=local_memory /\
 bind_runtime_values(local_instruction_parent 1 66 32)[20%nat;21%nat][result;guarded_dot_flag_binding flag]=Returned local /\
 local_fp32_fold_trace Index64 local_fp32_zero true samples result flag /\local_fp32_sample_indices 1 32 samples /\
 (length samples<=9)%nat /\Forall(fun sample=>fst sample<66)samples /\66<=1+Z.of_nat(length samples)*32 /\
 source_half_operand_identity(constant_half_source 15360 16384)samples.
Proof.
 intros local final Execute.
 unfold local_instruction_run in Execute.
 destruct(local_fp32_for_source_trace Index64 local_cfg local_context 9(local_instruction_parent 1 66 32)local_memory
 15 16 17 14 18 19 20 21(local_form false)local_ids 1 66 32 local_fp32_zero true local final
 (constant_half_source 15360 16384)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
 ltac:(reflexivity)ltac:(apply local_shape_checked)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)ltac:(
 intros index seed flag state bound Bind remaining operands Prefix;
 cbn[half_dot_prefix local_form eval_instruction_prefix]in Prefix;inversion Prefix;subst operands;
 exists 15360,16384;split;[rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind);[reflexivity|cbn;intuition congruence]|];
 split;[rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind);[reflexivity|cbn;intuition congruence]|reflexivity])Execute)
 as[Positive Actual];exact Actual.
Qed.
