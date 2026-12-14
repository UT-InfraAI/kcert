(** Actual successful local loops retain compiler-derived immutable operands.
    Source-prefix identity is a compiler transport obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution readonly.ReadonlyRegion readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotLoopCoupling execution.StructuredBindingFrame base.StridedReductionPartition.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Domains.halfdot Require Import FP32LocalFor.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=product_cap)).
Local Notation local_fp32_tail_execution_step := (local_fp32_tail_execution_step (product_cap:=product_cap)).
Definition original_half_prefix_lookup fuel iw cfg context form env memory index
 (source:nat->runtime_binding*runtime_binding) :=
 forall remaining operands,
 eval_instruction_prefix fuel iw cfg context(half_dot_prefix form)env memory=Returned(remaining,(operands,memory)) ->
 exists left right,
 operands(half_dot_left(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 left)) /\
 operands(half_dot_right(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 right)) /\
 (FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right))=source(Z.to_nat index).

Theorem original_half_prefix_lookup_transport : forall form fuel iw cfg context original candidate source_memory candidate_memory
 remaining operands left right index source,
 readonly_prefix_checkb(half_dot_prefix form)=true ->
 environments_agree_on(readonly_prefix_required_ids(half_dot_prefix form)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)])original candidate ->
 prefix_results_fresh(half_dot_prefix form)candidate ->memory_headers_equal source_memory candidate_memory ->
 prefix_load_memory_agreement iw cfg(execution_access_context context)(half_dot_prefix form)original source_memory candidate_memory ->
 eval_instruction_prefix fuel iw cfg context(half_dot_prefix form)original source_memory=Returned(remaining,(operands,source_memory)) ->
 operands(half_dot_left(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 left)) ->
 operands(half_dot_right(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 right)) ->
 (FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right))=source(Z.to_nat index) ->
 original_half_prefix_lookup fuel iw cfg context form candidate candidate_memory index source.
Proof.
 intros form fuel iw cfg context original candidate source_memory candidate_memory remaining operands left right index source
 Checked Agree Fresh Headers Reads Prefix Left Right Identity.
 destruct(local_fp32_original_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _
 Checked Agree Fresh Headers Reads Prefix Left Right)as(after&Actual&ALeft&ARight&Frame).
 intros actual_remaining actual_operands Execute;rewrite Actual in Execute;inversion Execute;subst.
 exists left,right;auto.
Qed.


Theorem local_fp32_form_execution_source_step : forall iw form ids fuel cfg context env memory values final seed valid index source,
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 env(half_dot_carry(half_dot_suffix form))=Some seed ->env(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid) ->
 env(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)) ->
 env(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)) ->
 original_half_prefix_lookup fuel iw cfg context form env memory index source ->
 eval_region_in_context fuel iw cfg context YieldExit local_fp32_types(local_fp32_form_region form ids)env memory=Returned(values,final) ->
 exists left right product result next_valid,values=[result;guarded_dot_flag_binding next_valid] /\final=memory /\
 local_fp32_step_trace iw seed valid(FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))product result next_valid /\
 (FloatingBinding(FloatBits Binary16 left),FloatingBinding(FloatBits Binary16 right))=source(Z.to_nat index).
Proof.
 intros iw form ids fuel cfg context env memory values final seed valid index source Checked Readonly Carry Valid Negative Positive Lookup Execute.
 unfold local_fp32_form_region in Execute.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute)as(remaining&operands&state&Prefix&Tail).
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ Readonly Prefix)as ->.
 destruct(Lookup remaining operands Prefix)as(left&right&Left&Right&Identity).
 assert(Carried:operands(half_dot_carry(half_dot_suffix form))=Some seed)by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(Validity:operands(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(Low:operands(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(High:operands(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)))by(eapply instruction_prefix_preserves_existing;eassumption).
 destruct(local_fp32_tail_execution_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Left Right Carried Validity Low High Tail)
 as(product&result&next_valid&Values&Memory&Trace).
 exists left,right,product,result,next_valid;repeat split;assumption.
Qed.

Theorem run_runtime_for_local_fp32_source_trace : forall fuel iw body iv upper step initial valid memory values final source,
 (forall index seed flag state returned next,
 body index[seed;guarded_dot_flag_binding flag]state=Returned(returned,next) ->
 next=state /\exists lhs rhs product result next_flag,returned=[result;guarded_dot_flag_binding next_flag] /\
 local_fp32_step_trace iw seed flag lhs rhs product result next_flag /\(lhs,rhs)=source(Z.to_nat index)) ->
 run_runtime_for fuel iw local_fp32_types body iv upper step[initial;guarded_dot_flag_binding valid]memory=Returned(values,final) ->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=memory /\
 local_fp32_fold_trace iw initial valid samples result flag /\local_fp32_sample_indices iv step samples /\
 (length samples<=fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\
 upper<=iv+Z.of_nat(length samples)*step /\source_half_operand_identity source samples.
Proof.
 induction fuel as[|fuel IH];intros iw body iv upper step initial valid memory values final source Body Execute;
 unfold run_runtime_for in Execute;cbn[run_typed_for]in Execute;destruct(iv<?upper)eqn:Active.
 - discriminate.
 - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;try constructor;
   apply Z.ltb_ge in Active;cbn;lia.
 - destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw local_fp32_types)
   (body iv[initial;guarded_dot_flag_binding valid]memory))as[[carried state]|reason| |reason|reason]eqn:Iteration;
   cbn[bind_execution]in Execute;try discriminate.
   pose proof(local_fp32_checked_result _ _ _ _ Iteration)as ReturnedBody.
   destruct(Body _ _ _ _ _ _ ReturnedBody)as[State[lhs[rhs[product[next[next_valid[Carried[Trace Identity]]]]]]]];subst state carried.
   destruct(IH _ _ _ _ _ _ _ _ _ _ _ Body Execute)as(samples&result&flag&Values&Memory&Following&Indices&Length&Bounds&Stop&Lookup).
   exists((iv,(lhs,(rhs,product)))::samples),result,flag.
   split;[exact Values|];split;[exact Memory|];split;[econstructor;eassumption|].
   split;[constructor;exact Indices|];split;[cbn[length];lia|].
   split;[constructor;[cbn;apply Z.ltb_lt;exact Active|exact Bounds]|].
   split;[cbn[length];rewrite Nat2Z.inj_succ;cbn in Stop;nia|].
   constructor;[exact Identity|exact Lookup].
 - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;try constructor;
   apply Z.ltb_ge in Active;cbn;lia.
Qed.

Theorem local_fp32_generated_loop_source_trace : forall body_fuel loop_fuel iw cfg context parent induction form ids lower upper step initial valid memory values final source,
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)) ->
 parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)) ->
 (forall index seed flag state local,
 bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag]=Returned local ->
 original_half_prefix_lookup body_fuel iw cfg context form local state index source) ->
 run_runtime_for loop_fuel iw local_fp32_types(local_fp32_loop_body body_fuel iw cfg context parent induction form ids)
 lower upper step[initial;guarded_dot_flag_binding valid]memory=Returned(values,final) ->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=memory /\
 local_fp32_fold_trace iw initial valid samples result flag /\local_fp32_sample_indices lower step samples /\
 (length samples<=loop_fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\
 upper<=lower+Z.of_nat(length samples)*step /\source_half_operand_identity source samples.
Proof.
 intros body_fuel loop_fuel iw cfg context parent induction form ids lower upper step initial valid memory values final source
 Checked Readonly Negative Positive Lookup Execute.
 eapply run_runtime_for_local_fp32_source_trace;[|exact Execute].
 intros index seed flag state returned next Body;unfold local_fp32_loop_body in Body.
 destruct(bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag])as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Body;try discriminate.
 destruct(guarded_half_dot_bound_seeds _ _ _ _ _ _ _ _ _ Bind)as[Carry Valid].
 assert(Low:local(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact Negative]).
 assert(High:local(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact Positive]).
 destruct(local_fp32_form_execution_source_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Readonly Carry Valid Low High
 (Lookup _ _ _ _ _ Bind)Body)as(left&right&product&result&next_flag&Values&Memory&Trace&Identity).
 split;[exact Memory|exists(FloatingBinding(FloatBits Binary16 left)),(FloatingBinding(FloatBits Binary16 right)),product,result,next_flag;auto].
Qed.

Theorem local_fp32_actual_lane_source_bucket : forall body_fuel loop_fuel iw cfg context parent induction form ids lanes count lane initial valid memory values final source,
 (0<lanes)%nat ->(lane<lanes)%nat ->
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)) ->
 parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)) ->
 (forall index seed flag state local,
 bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag]=Returned local ->
 original_half_prefix_lookup body_fuel iw cfg context form local state index source) ->
 run_runtime_for loop_fuel iw local_fp32_types(local_fp32_loop_body body_fuel iw cfg context parent induction form ids)
 (Z.of_nat lane)(Z.of_nat count)(Z.of_nat lanes)[initial;guarded_dot_flag_binding valid]memory=Returned(values,final) ->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=memory /\
 local_fp32_fold_trace iw initial valid samples result flag /\actual_lane_complete_indices lanes count lane samples /\
 source_half_operand_identity source samples /\
 actual_lane_indices samples=nth lane(strided_reduction_indices lanes count)[] /\
 map actual_half_operand_pair samples=nth lane(strided_reduction_terms lanes(immutable_source_values source count))[].
Proof.
 intros body_fuel loop_fuel iw cfg context parent induction form ids lanes count lane initial valid memory values final source
 Positive Lane Checked Readonly Negative High Lookup Execute.
 destruct(local_fp32_generated_loop_source_trace body_fuel loop_fuel iw cfg context parent induction form ids
 (Z.of_nat lane)(Z.of_nat count)(Z.of_nat lanes)initial valid memory values final source
 Checked Readonly Negative High Lookup Execute)as(samples&result&flag&Values&Memory&Trace&Indices&Length&Bounds&Stop&Identity).
 assert(Complete:actual_lane_complete_indices lanes count lane samples)by(repeat split;assumption).
 exists samples,result,flag;repeat split;try assumption.
 - destruct Complete as(I&B&S);eapply actual_lane_indices_are_source_bucket;eassumption.
 - eapply actual_half_operand_lane_identity;eassumption.
Qed.


Theorem local_fp32_for_source_trace : forall iw cfg context fuel parent memory lower_id upper_id stride_id induction zero_id true_id result_id flag_id
 form ids lower_raw upper_raw stride_raw initial valid local final source,
 lookup_scalar parent lower_id=Returned(Bits Index lower_raw) ->
 lookup_scalar parent upper_id=Returned(Bits Index upper_raw) ->
 lookup_scalar parent stride_id=Returned(Bits Index stride_raw) ->
 lookup_bindings parent[zero_id;true_id]=Returned[initial;guarded_dot_flag_binding valid] ->
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)) ->
 parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)) ->
 (forall index seed flag state bound,
 bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag]=Returned bound ->
 original_half_prefix_lookup fuel iw cfg context form bound state index source) ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (local_fp32_for_instruction lower_id upper_id stride_id induction zero_id true_id result_id flag_id form ids)
 parent memory=Returned(local,final) ->
 0<signed_bits iw Index stride_raw /\exists samples result flag,
 final=memory /\bind_runtime_values parent[result_id;flag_id][result;guarded_dot_flag_binding flag]=Returned local /\
 local_fp32_fold_trace iw initial valid samples result flag /\
 local_fp32_sample_indices(signed_bits iw Index lower_raw)(signed_bits iw Index stride_raw)samples /\
 (length samples<=fuel)%nat /\Forall(fun sample=>fst sample<signed_bits iw Index upper_raw)samples /\
 signed_bits iw Index upper_raw<=signed_bits iw Index lower_raw+Z.of_nat(length samples)*signed_bits iw Index stride_raw /\
 source_half_operand_identity source samples.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id stride_id induction zero_id true_id result_id flag_id
 form ids lower_raw upper_raw stride_raw initial valid local final source Lower Upper Stride Initial Checked Readonly Negative Positive Lookup Execute.
 destruct(local_fp32_for_actual_runtime iw cfg context fuel parent memory lower_id upper_id stride_id induction zero_id true_id result_id flag_id
 form ids lower_raw upper_raw stride_raw [initial;guarded_dot_flag_binding valid]local final Lower Upper Stride Initial Execute)
 as[Step[values[Run Bind]]].
 destruct(local_fp32_generated_loop_source_trace fuel fuel iw cfg context parent induction form ids
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)
 initial valid memory values final source Checked Readonly Negative Positive Lookup Run)
 as(samples&result&flag&Values&Memory&Trace&Indices&Length&Bounds&Stop&Identity).
 split;[exact Step|exists samples,result,flag;subst values;repeat split;assumption].
Qed.

End CapacityProductCap.
