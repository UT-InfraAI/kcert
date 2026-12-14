From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold FloatingReductionTree.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotNumericalTrace base.RoundedReductionTree readonly.ReadonlyRegion halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotLoopCoupling prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic.
From Kcert.Domains.halfdot Require Import FP32LocalFor.
From Kcert.Analyses.numerics Require Import FP32LocalGuards.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation LocalFP32Step := (LocalFP32Step (product_cap:=ProductCap128)).
Local Notation local_fp32_fold_false_persistent := (local_fp32_fold_false_persistent (product_cap:=ProductCap128)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=ProductCap128)).
Local Notation local_fp32_fold_true_products := (local_fp32_fold_true_products (product_cap:=ProductCap128)).
Local Notation local_fp32_generated_loop_trace := (local_fp32_generated_loop_trace (product_cap:=ProductCap128)).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=ProductCap128)).
Local Notation local_fp32_zero_enclosing_reduction := (local_fp32_zero_enclosing_reduction (product_cap:=ProductCap128)).
Definition local_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition local_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition local_memory : byte_memory := fun _=>None.
Definition local_tail(swapped:bool):half_dot_tail := {|half_dot_carry:=0;half_dot_left:=1;half_dot_right:=2;
 half_dot_left_extended:=3;half_dot_right_extended:=4;half_dot_product:=5;half_dot_next:=6;
 half_dot_multiply_operands:=(if swapped then[4%nat;3%nat]else[3%nat;4%nat]);half_dot_add_operands:=[0%nat;5%nat]|}.
Definition local_ids : guarded_half_dot_ids := {|guarded_dot_valid_carry:=7;guarded_dot_negative_constant:=8;
 guarded_dot_positive_constant:=9;guarded_dot_lower_ok:=10;guarded_dot_upper_ok:=11;guarded_dot_pair_ok:=12;guarded_dot_next_ok:=13|}.
Definition local_parent left right : runtime_environment := fun id=>match id with
 |1%nat=>Some(FloatingBinding(FloatBits Binary16 left))|2%nat=>Some(FloatingBinding(FloatBits Binary16 right))
 |8%nat=>Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))
 |9%nat=>Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))|_=>None end.
Definition local_form swapped : half_dot_form := {|half_dot_prefix:=[];half_dot_suffix:=local_tail swapped|}.
Definition local_body swapped left right := local_fp32_loop_body 9 Index64 local_cfg local_context(local_parent left right)14(local_form swapped)local_ids.
Definition local_run fuel swapped left right lane upper stride valid := run_runtime_for fuel Index64 local_fp32_types
 (local_body swapped left right)lane upper stride[local_fp32_zero;guarded_dot_flag_binding valid]local_memory.
Definition local_summary (outcome:execution_outcome(list runtime_binding*byte_memory)) := match outcome with
 |Returned([FloatingBinding(FloatBits Binary32 raw);flag],_)=>Some(raw,flag)
 |_=>None end.
Example local_shape_is_readonly : forall swapped,readonly_regionb(local_fp32_form_region(local_form swapped)local_ids)=true.
Proof. intros [];reflexivity. Qed.
Example local_shape_checked : forall swapped,half_dot_tail_check(local_tail swapped)=true.
Proof. intros [];vm_compute;reflexivity. Qed.
Example local_fp32_one_product : local_run 1 false 15360 16384 0 1 32 true=
 Returned([FloatingBinding(FloatBits Binary32 1073741824);guarded_dot_flag_binding true],local_memory).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_three_strided_products : local_run 3 false 15360 16384 1 66 32 true=
 Returned([FloatingBinding(FloatBits Binary32 1086324736);guarded_dot_flag_binding true],local_memory).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_swapped_three_products : local_run 3 true 15360 16384 1 66 32 true=
 Returned([FloatingBinding(FloatBits Binary32 1086324736);guarded_dot_flag_binding true],local_memory).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_last_short_lane : local_run 1 false 15360 16384 31 33 32 true=
 Returned([FloatingBinding(FloatBits Binary32 1073741824);guarded_dot_flag_binding true],local_memory).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_empty_lane_no_fuel : local_run 0 false 15360 16384 32 32 32 true=
 Returned([local_fp32_zero;guarded_dot_flag_binding true],local_memory).
Proof. apply local_fp32_empty_lane;lia. Qed.
Example local_fp32_empty_lane_positive_fuel : local_run 4 false 32256 31744 20 19 32 true=
 Returned([local_fp32_zero;guarded_dot_flag_binding true],local_memory).
Proof. apply local_fp32_empty_lane;lia. Qed.
Example local_fp32_nan_guard_fails : local_summary(local_run 1 false 32256 15360 0 1 32 true)=
 Some(2143289344,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_infinity_guard_fails : local_summary(local_run 1 false 31744 15360 0 1 32 true)=
 Some(2139095040,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_negative_infinity_guard_fails : local_summary(local_run 1 false 64512 15360 0 1 32 true)=
 Some(4286578688,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_zero_infinity_guard_fails : local_summary(local_run 1 false 0 31744 0 1 32 true)=
 Some(2143289344,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_positive_boundary_guard : local_summary(local_run 1 false 22528 15360 0 1 32 true)=
 Some(1124073472,guarded_dot_flag_binding true).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_negative_boundary_guard : local_summary(local_run 1 false 55296 15360 0 1 32 true)=
 Some(3271557120,guarded_dot_flag_binding true).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_outside_boundary_guard : local_summary(local_run 1 false 22529 15360 0 1 32 true)=
 Some(1124081664,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_false_flag_stays_false : local_summary(local_run 3 false 15360 16384 1 66 32 false)=
 Some(1086324736,guarded_dot_flag_binding false).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_signed_zero_sum : local_summary(local_run 1 false 32768 15360 0 1 32 true)=
 Some(0,guarded_dot_flag_binding true).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_subnormal_operand : local_summary(local_run 1 false 1 15360 0 1 32 true)=
 Some(864026624,guarded_dot_flag_binding true).
Proof. vm_compute;reflexivity. Qed.
Example local_fp32_two_subnormal_operands : local_summary(local_run 1 false 1 1 0 1 32 true)=
 Some(662700032,guarded_dot_flag_binding true).
Proof. vm_compute;reflexivity. Qed.

Example local_fp32_generated_execution_trace : forall swapped left right fuel lane upper stride valid values final,
 local_run fuel swapped left right lane upper stride valid=Returned(values,final)->
 exists samples result flag,values=[result;guarded_dot_flag_binding flag] /\final=local_memory /\
 local_fp32_fold_trace Index64 local_fp32_zero valid samples result flag /\local_fp32_sample_indices lane stride samples /\
 (length samples<=fuel)%nat /\Forall(fun sample=>fst sample<upper)samples /\upper<=lane+Z.of_nat(length samples)*stride.
Proof.
 intros swapped left right fuel lane upper stride valid values final Execute.
 unfold local_run,local_body in Execute.
 eapply local_fp32_generated_loop_trace with(form:=local_form swapped)(ids:=local_ids)(parent:=local_parent left right)(induction:=14%nat);[apply local_shape_checked|reflexivity|reflexivity|reflexivity| |exact Execute].
 intros index seed flag state local Bind remaining operands Prefix.
 cbn[half_dot_prefix local_form eval_instruction_prefix]in Prefix;inversion Prefix;subst operands.
 exists left,right;split;rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind);[reflexivity|cbn;intuition congruence|reflexivity|cbn;intuition congruence].
Qed.
Example local_fp32_runtime_true_flag_supplies_finite_products : forall fuel left right lane upper stride result,
 local_run fuel false left right lane upper stride true=Returned([result;guarded_dot_flag_binding true],local_memory)->
 exists samples terms,local_fp32_sample_indices lane stride samples /\
 half_dot_terms half_binding_units(local_fp32_operand_samples samples)=Some terms /\
 Forall(fun term=>Z.abs term<=half_product_guard_units)terms /\
 Forall2(fun product term=>float_binding_product_units product=Some term)(local_fp32_products samples)terms.
Proof.
 intros fuel left right lane upper stride result Execute.
 destruct(local_fp32_generated_execution_trace _ _ _ _ _ _ _ _ _ _ Execute)as(samples&actual&flag&Values&Memory&Trace&Indices&Length&SampleBounds&Stop).
 inversion Values;subst actual;assert(flag=true)by(destruct flag;cbn[guarded_dot_flag_binding guarded_dot_flag_value]in Values;congruence);subst flag.
 destruct(local_fp32_fold_true_products _ _ _ _ _ _ Trace eq_refl)as[_[terms[Terms[Bounds Products]]]].
 exists samples,terms;auto.
Qed.

Definition local_half_one := FloatingBinding(FloatBits Binary16 15360).
Definition local_half_two := FloatingBinding(FloatBits Binary16 16384).
Definition local_float_two := FloatingBinding(FloatBits Binary32 1073741824).
Definition local_float_four := FloatingBinding(FloatBits Binary32 1082130432).
Definition local_float_six := FloatingBinding(FloatBits Binary32 1086324736).
Definition local_two_units : Z := 2*2^48.
Example local_actual_one_product_step : local_fp32_step_trace Index64 local_fp32_zero true
 local_half_one local_half_two local_float_two local_float_two true.
Proof.
 exists(FloatingBinding(FloatBits Binary32 1065353216)),local_float_two,
 [FloatingBinding(FloatBits Binary32 1065353216);local_float_two],true,true,true.
 repeat split;try(left;reflexivity);vm_compute;reflexivity.
Qed.
Example local_actual_two_product_step : local_fp32_step_trace Index64 local_float_two true
 local_half_one local_half_two local_float_two local_float_four true.
Proof.
 exists(FloatingBinding(FloatBits Binary32 1065353216)),local_float_two,
 [FloatingBinding(FloatBits Binary32 1065353216);local_float_two],true,true,true.
 repeat split;try(left;reflexivity);vm_compute;reflexivity.
Qed.
Example local_actual_third_product_step : local_fp32_step_trace Index64 local_float_four true
 local_half_one local_half_two local_float_two local_float_six true.
Proof.
 exists(FloatingBinding(FloatBits Binary32 1065353216)),local_float_two,
 [FloatingBinding(FloatBits Binary32 1065353216);local_float_two],true,true,true.
 repeat split;try(left;reflexivity);vm_compute;reflexivity.
Qed.
Definition local_three_samples : local_fp32_samples :=
 [(1,(local_half_one,(local_half_two,local_float_two)));
  (33,(local_half_one,(local_half_two,local_float_two)));
  (65,(local_half_one,(local_half_two,local_float_two)))].
Example local_three_samples_use_stride_32 : local_fp32_sample_indices 1 32 local_three_samples.
Proof. repeat constructor. Qed.
Example local_three_actual_products_trace : local_fp32_fold_trace Index64 local_fp32_zero true local_three_samples local_float_six true.
Proof.
 eapply LocalFP32Step;[exact local_actual_one_product_step|].
 eapply LocalFP32Step;[exact local_actual_two_product_step|].
 eapply LocalFP32Step;[exact local_actual_third_product_step|constructor].
Qed.
Example local_three_actual_products_are_original_half_products :
 half_dot_terms half_binding_units(local_fp32_operand_samples local_three_samples)=Some[local_two_units;local_two_units;local_two_units].
Proof. vm_compute;reflexivity. Qed.
Example local_three_actual_products_have_only_two_rounding_joins :
 seeded_fp32_reduction_trace Index64[local_two_units;local_two_units;local_two_units]2 local_float_six.
Proof.
 pose proof(local_fp32_zero_enclosing_reduction Index64 local_three_samples local_float_six
 [local_two_units;local_two_units;local_two_units]3(3*local_two_units)
 local_three_actual_products_trace local_three_actual_products_are_original_half_products
 ltac:(cbn;lia)ltac:(vm_compute;easy)ltac:(vm_compute;easy))as[Empty|Tree].
 - destruct Empty as[Empty _];discriminate.
 - exact Tree.
Qed.
Example local_one_actual_product_has_zero_rounding_joins :
 seeded_fp32_reduction_trace Index64[local_two_units]0 local_float_two.
Proof.
 assert(Trace:local_fp32_fold_trace Index64 local_fp32_zero true
 [(0,(local_half_one,(local_half_two,local_float_two)))]local_float_two true).
 { eapply LocalFP32Step;[exact local_actual_one_product_step|constructor]. }
 pose proof(local_fp32_zero_enclosing_reduction Index64 _ _[local_two_units]1 local_two_units Trace
 ltac:(vm_compute;easy)ltac:(cbn;lia)ltac:(vm_compute;easy)ltac:(vm_compute;easy))as[Empty|Tree].
 - destruct Empty as[Empty _];discriminate.
 - exact Tree.
Qed.
Example local_empty_reduction_has_exact_zero_witness : local_fp32_reduction_witness Index64[]local_fp32_zero.
Proof. left;auto. Qed.
Example local_false_trace_is_sticky : forall iw seed samples result flag,
 local_fp32_fold_trace iw seed false samples result flag ->flag=false.
Proof. intros;eapply local_fp32_fold_false_persistent;[exact H|reflexivity]. Qed.

Definition local_instruction_parent lane upper stride : runtime_environment := fun id=>match id with
 |15%nat=>Some(ScalarBinding(make_bits Index64 Index lane))
 |16%nat=>Some(ScalarBinding(make_bits Index64 Index upper))
 |17%nat=>Some(ScalarBinding(make_bits Index64 Index stride))
 |18%nat=>Some local_fp32_zero|19%nat=>Some(guarded_dot_flag_binding true)
 |_=>local_parent 15360 16384 id end.
Definition local_instruction_run fuel lane upper stride :=
 eval_instruction_in_context Index64 local_cfg local_context fuel(eval_region_in_context fuel Index64 local_cfg local_context)
 (local_fp32_for_instruction 15 16 17 14 18 19 20 21(local_form false)local_ids)
 (local_instruction_parent lane upper stride)local_memory.
Definition local_instruction_summary(outcome:execution_outcome(runtime_environment*byte_memory)) := match outcome with
 |Returned(env,_)=>Some(env 20%nat,env 21%nat)|_=>None end.
Example local_structured_for_stride_32 : local_instruction_summary(local_instruction_run 9 1 66 32)=
 Some(Some local_float_six,Some(guarded_dot_flag_binding true)).
Proof. vm_compute;reflexivity. Qed.
Example local_structured_for_empty_lane : local_instruction_summary(local_instruction_run 0 32 32 32)=
 Some(Some local_fp32_zero,Some(guarded_dot_flag_binding true)).
Proof. vm_compute;reflexivity. Qed.
Example local_structured_for_nonpositive_stride_rejected : local_instruction_summary(local_instruction_run 9 0 10 0)=None.
Proof. vm_compute;reflexivity. Qed.
Example local_runtime_fuel_exhaustion_preserved : local_run 0 false 15360 16384 0 1 32 true=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example local_structured_for_generated_readonly :
 readonly_regionb(RegionDo(local_fp32_for_instruction 15 16 17 14 18 19 20 21(local_form false)local_ids)
 (RegionEnd YieldExit[20%nat;21%nat]))=true.
Proof. apply local_fp32_for_readonly;reflexivity. Qed.
Example local_actual_trace_has_complete_stop : forall samples result flag,
 local_fp32_fold_trace Index64 local_fp32_zero true samples result flag ->
 local_fp32_sample_indices 1 32 samples ->
 Forall(fun sample=>fst sample<66)samples ->66<=1+Z.of_nat(length samples)*32 ->
 (3<=length samples)%nat.
Proof. intros;assert(3<=Z.of_nat(length samples))by nia;lia. Qed.
