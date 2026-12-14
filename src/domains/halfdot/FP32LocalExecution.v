(** Actual generated FP32 tail execution and original operand prefix transport. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeTypes RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFmaExecution prefix.PrefixExecution readonly.ReadonlyRegion halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotTailExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotLoopCoupling execution.StructuredBindingFrame.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=product_cap)).
Local Notation run_runtime_for_local_fp32_trace := (run_runtime_for_local_fp32_trace (product_cap:=product_cap)).
Theorem local_fp32_tail_sequence : forall tail ids fuel iw cfg context env memory values final,
 eval_region_in_context fuel iw cfg context YieldExit local_fp32_types(local_fp32_tail_region tail ids)env memory=Returned(values,final)->
 exists local result flag,mixed_scalar_floating_sequence iw(local_fp32_tail_instructions tail ids)env local /\
 local(half_dot_next tail)=Some result /\local(guarded_dot_next_ok ids)=Some flag /\values=[result;flag] /\final=memory.
Proof.
 intros tail ids fuel iw cfg context env memory values final Execute;unfold local_fp32_tail_region in Execute.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute)as(remaining&local&state&Prefix&Yield).
 destruct(mixed_scalar_floating_prefix_sequence(local_fp32_tail_instructions tail ids)_ _ _ _ _ _ _ _ _ ltac:(reflexivity)Prefix)as[Sequence ->].
 destruct(yield_two_returned _ _ _ _ _ _ _ _ _ _ _ Yield)as(result&flag&Result&Flag&Values&Memory).
 exists local,result,flag;repeat split;assumption.
Qed.
Theorem local_fp32_sequence_step : forall iw tail ids env local left right carry valid result flag,
  half_dot_tail_check tail=true ->
  env (half_dot_left tail)=Some (FloatingBinding (FloatBits Binary16 left)) ->
  env (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right)) ->
  env (half_dot_carry tail)=Some carry ->
  env (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  env (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  env (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  mixed_scalar_floating_sequence iw (local_fp32_tail_instructions tail ids) env local ->
  local (half_dot_next tail)=Some result ->local (guarded_dot_next_ok ids)=Some flag ->
  exists product_binding next_valid,flag=guarded_dot_flag_binding next_valid /\
    local_fp32_step_trace iw carry valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) product_binding result next_valid.
Proof.
  intros iw tail ids env local left right carry valid result flag Checked Left Right Carry Valid Negative Positive Sequence Result Flag.
  pose proof Checked as SourceChecked.
  unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked;
    destruct Checked as [[ProductPair _] _].
  unfold local_fp32_tail_instructions,half_dot_fma_common,local_fp32_guard_instructions in Sequence;cbn [app] in Sequence.
  inversion Sequence as [|? ? ? ? ? e1 ? a1 v1 L1 V1 B1 S1|];subst.
  inversion S1 as [|? ? ? ? ? e2 ? a2 v2 L2 V2 B2 S2|];subst.
  inversion S2 as [|? ? ? ? ? e3 ? a3 v3 L3 V3 B3 S3|];subst.
  inversion S3 as [|? ? ? ? ? e4 ? a4 v4 L4 V4 B4 S4|];subst.
  inversion S4 as [|? ? ? ? ? e5 ? a5 v5 L5 V5 B5 S5|];subst.
  inversion S5 as [| |? ? ? ? ? e6 ? a6 v6 L6 V6 B6 S6];subst.
  inversion S6 as [| |? ? ? ? ? e7 ? a7 v7 L7 V7 B7 S7];subst.
  inversion S7 as [|? ? ? ? ? e8 ? a8 v8 L8 V8 B8 S8|];subst.
  inversion S8;subst.
  destruct (lookup_one_binding _ _ _ L1) as [lhs [LeftLookup E1]].
  rewrite Left in LeftLookup;inversion LeftLookup;subst lhs a1.
  assert (RightKnown:e1 (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right))) by guard_known.
  destruct (lookup_one_binding _ _ _ L2) as [rhs [RightLookup E2]].
  rewrite RightKnown in RightLookup;inversion RightLookup;subst rhs a2.
  destruct (eval_float_extend_bits _ _ _ V1) as [el [Eleft _]];subst v1.
  destruct (eval_float_extend_bits _ _ _ V2) as [er [Eright _]];subst v2.
  assert (ExtendedLeft:e2 (half_dot_left_extended tail)=Some (FloatingBinding (FloatBits Binary32 el))) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B2) as ExtendedRight.
  pose proof (checked_pair_bindings _ _ _ _ _ _ _ ProductPair ExtendedLeft ExtendedRight L3) as MultBindings.
  pose proof (half_dot_checked_value_pair _ _ _ _ _ _ MultBindings) as MultPair.
  destruct (eval_binary32_pair_product_bits _ _ _ _ _ MultPair V3) as [product Eproduct];subst v3.
  assert (NegativeKnown:e3 (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B3) as ProductKnown.
  pose proof (lookup_two_known _ _ _ _ _ _ NegativeKnown ProductKnown L4) as E4;subst a4.
  destruct (eval_float_compare_bits_flag _ _ _ _ _ _ V4) as [lower Elower];subst v4.
  assert (ProductLater:e4 (half_dot_product tail)=Some (FloatingBinding (FloatBits Binary32 product))) by guard_known.
  assert (PositiveKnown:e4 (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))) by guard_known.
  pose proof (lookup_two_known _ _ _ _ _ _ ProductLater PositiveKnown L5) as E5;subst a5.
  destruct (eval_float_compare_bits_flag _ _ _ _ _ _ V5) as [upper Eupper];subst v5.
  assert (LowerKnown:e5 (guarded_dot_lower_ok ids)=Some (guarded_dot_flag_binding lower)) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B5) as UpperKnown.
  pose proof (lookup_two_scalars_known _ _ _ _ _ _ LowerKnown UpperKnown L6) as E6;subst a6.
  change (eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value lower;guarded_dot_flag_value upper]=Returned v6) in V6.
  rewrite guarded_dot_and_evaluates in V6;inversion V6;subst v6.
  assert (ValidKnown:e6 (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid)) by guard_known.
  pose proof (bind_fresh_lookup _ _ _ _ B6) as PairKnown.
  pose proof (lookup_two_scalars_known _ _ _ _ _ _ ValidKnown PairKnown L7) as E7;subst a7.
  change (eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value valid;guarded_dot_flag_value (lower&&upper)]=Returned v7) in V7.
  rewrite guarded_dot_and_evaluates in V7;inversion V7;subst v7.
  assert (CarryKnown:e7 (half_dot_carry tail)=Some carry) by guard_known.
  assert (FinalProduct:e7 (half_dot_product tail)=Some (FloatingBinding (FloatBits Binary32 product))) by guard_known.
  pose proof(lookup_two_known _ _ _ _ _ _ CarryKnown FinalProduct L8)as Args;subst a8.
  pose proof (bind_fresh_lookup _ _ _ _ B8) as NextKnown;rewrite NextKnown in Result;inversion Result;subst result.
  assert (FlagKnown:local (guarded_dot_next_ok ids)=Some (guarded_dot_flag_binding (valid&&(lower&&upper)))) by guard_known.
  rewrite FlagKnown in Flag;inversion Flag;subst flag.
  exists (FloatingBinding(FloatBits Binary32 product)),(valid&&(lower&&upper));split;[reflexivity|].
  unfold local_fp32_step_trace.
  exists (FloatingBinding (FloatBits Binary32 el)),(FloatingBinding (FloatBits Binary32 er)),a3,lower,upper,(lower&&upper).
  repeat split;try assumption;apply guarded_dot_and_evaluates.
Qed.

Theorem local_fp32_tail_execution_step : forall iw tail ids fuel cfg context env memory values final left right carry valid,
  half_dot_tail_check tail=true ->
  env (half_dot_left tail)=Some (FloatingBinding (FloatBits Binary16 left)) ->
  env (half_dot_right tail)=Some (FloatingBinding (FloatBits Binary16 right)) ->
  env (half_dot_carry tail)=Some carry ->
  env (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  env (guarded_dot_negative_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  env (guarded_dot_positive_constant ids)=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  eval_region_in_context fuel iw cfg context YieldExit local_fp32_types
    (local_fp32_tail_region tail ids) env memory=Returned (values,final) ->
  exists product_binding result next_valid,values=[result;guarded_dot_flag_binding next_valid] /\final=memory /\
    local_fp32_step_trace iw carry valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) product_binding result next_valid.
Proof.
  intros iw tail ids fuel cfg context env memory values final left right carry valid Checked Left Right Carry Valid Negative Positive Execute.
  destruct (local_fp32_tail_sequence _ _ _ _ _ _ _ _ _ _ Execute) as
    (local&result&flag&Sequence&Result&Flag&Values&Memory).
  destruct (local_fp32_sequence_step _ _ _ _ _ _ _ _ _ _ _ Checked Left Right Carry Valid Negative Positive Sequence Result Flag)
    as [product_binding [next_valid [FlagValue Trace]]].
  subst flag;exists product_binding,result,next_valid;repeat split;assumption.
Qed.


(** This endpoint is supplied by generic source admission and read-set transport. *)
Theorem local_fp32_original_prefix_transport : forall form fuel iw cfg context original candidate source_memory candidate_memory
 remaining operands left right,
 readonly_prefix_checkb(half_dot_prefix form)=true ->
 environments_agree_on(readonly_prefix_required_ids(half_dot_prefix form)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)])original candidate ->
 prefix_results_fresh(half_dot_prefix form)candidate ->memory_headers_equal source_memory candidate_memory ->
 prefix_load_memory_agreement iw cfg(execution_access_context context)(half_dot_prefix form)original source_memory candidate_memory ->
 eval_instruction_prefix fuel iw cfg context(half_dot_prefix form)original source_memory=Returned(remaining,(operands,source_memory))->
 operands(half_dot_left(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 left))->
 operands(half_dot_right(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 right))->
 exists after,eval_instruction_prefix fuel iw cfg context(half_dot_prefix form)candidate candidate_memory=
 Returned(remaining,(after,candidate_memory)) /\
 after(half_dot_left(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 left)) /\
 after(half_dot_right(half_dot_suffix form))=Some(FloatingBinding(FloatBits Binary16 right)) /\
 (forall id value,candidate id=Some value->after id=Some value).
Proof.
 intros form fuel iw cfg context original candidate source_memory candidate_memory remaining operands left right
 Checked Agree Fresh Headers Reads Prefix Left Right.
 destruct(checked_readonly_prefix_ordered_operands(half_dot_prefix form)fuel iw cfg context original candidate source_memory candidate_memory
 remaining operands source_memory(half_dot_left(half_dot_suffix form))(half_dot_right(half_dot_suffix form))
 (FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))
 Checked Agree Fresh Headers Reads Prefix Left Right)as[_ Result];exact Result.
Qed.
Theorem local_fp32_form_execution_step : forall iw form ids fuel cfg context env memory values final seed valid,
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 env(half_dot_carry(half_dot_suffix form))=Some seed ->env(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid)->
 env(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 env(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 original_half_prefix_raw fuel iw cfg context form env memory ->
 eval_region_in_context fuel iw cfg context YieldExit local_fp32_types(local_fp32_form_region form ids)env memory=Returned(values,final)->
 exists left right product result next_valid,values=[result;guarded_dot_flag_binding next_valid] /\final=memory /\
 local_fp32_step_trace iw seed valid(FloatingBinding(FloatBits Binary16 left))(FloatingBinding(FloatBits Binary16 right))product result next_valid.
Proof.
 intros iw form ids fuel cfg context env memory values final seed valid Checked Readonly Carry Valid Negative Positive Raw Execute.
 unfold local_fp32_form_region in Execute.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute)as(remaining&operands&state&Prefix&Tail).
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ Readonly Prefix)as ->.
 destruct(Raw remaining operands Prefix)as(left&right&Left&Right).
 assert(Carried:operands(half_dot_carry(half_dot_suffix form))=Some seed)by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(Validity:operands(guarded_dot_valid_carry ids)=Some(guarded_dot_flag_binding valid))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(Low:operands(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(High:operands(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)))by(eapply instruction_prefix_preserves_existing;eassumption).
 destruct(local_fp32_tail_execution_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Left Right Carried Validity Low High Tail)
 as(product&result&next_valid&Values&Memory&Trace).
 exists left,right,product,result,next_valid;repeat split;assumption.
Qed.
Definition local_fp32_loop_body fuel iw cfg context parent induction form ids :=
 fun index carried memory=>bind_execution
 (bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 (ScalarBinding(make_bits iw Index index)::carried))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit local_fp32_types(local_fp32_form_region form ids)local memory).
Theorem local_fp32_generated_loop_trace : forall body_fuel loop_fuel iw cfg context parent induction form ids lower upper step initial valid memory values final,
 half_dot_tail_check(half_dot_suffix form)=true ->forallb readonly_primitiveb(half_dot_prefix form)=true ->
 parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 (forall index seed flag state local,
 bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag]=Returned local ->
 original_half_prefix_raw body_fuel iw cfg context form local state)->
 run_runtime_for loop_fuel iw local_fp32_types(local_fp32_loop_body body_fuel iw cfg context parent induction form ids)
 lower upper step[initial;guarded_dot_flag_binding valid]memory=Returned(values,final)->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=memory /\
 local_fp32_fold_trace iw initial valid samples result flag /\local_fp32_sample_indices lower step samples /\
 (length samples<=loop_fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\
 upper<=lower+Z.of_nat(length samples)*step.
Proof.
 intros body_fuel loop_fuel iw cfg context parent induction form ids lower upper step initial valid memory values final
 Checked Readonly Negative Positive Raw Execute.
 eapply run_runtime_for_local_fp32_trace;[|exact Execute].
 intros index seed flag state returned next Body;unfold local_fp32_loop_body in Body.
 destruct(bind_runtime_values parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag])as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Body;try discriminate.
 destruct(guarded_half_dot_bound_seeds _ _ _ _ _ _ _ _ _ Bind)as[Carry Valid].
 assert(Low:local(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact Negative]).
 assert(High:local(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact Positive]).
 destruct(local_fp32_form_execution_step _ _ _ _ _ _ _ _ _ _ _ _ Checked Readonly Carry Valid Low High
 (Raw _ _ _ _ _ Bind)Body)as(left&right&product&result&next_flag&Values&Memory&Trace).
 split;[exact Memory|exists(FloatingBinding(FloatBits Binary16 left)),(FloatingBinding(FloatBits Binary16 right)),product,result,next_flag;auto].
Qed.

End CapacityProductCap.
