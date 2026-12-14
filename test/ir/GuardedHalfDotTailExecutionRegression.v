From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotTailExecution.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
Import ListNotations.
Open Scope Z_scope.
Definition tail_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition tail_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition tail_memory : byte_memory := fun _=>None.
Definition canonical_tail (swapped:bool) : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=1;half_dot_right:=2;
  half_dot_left_extended:=3;half_dot_right_extended:=4;half_dot_product:=5;half_dot_next:=6;
  half_dot_multiply_operands:=(if swapped then [4%nat;3%nat] else [3%nat;4%nat]);half_dot_add_operands:=[0%nat;5%nat]|}.
Definition canonical_ids : guarded_half_dot_ids := {|guarded_dot_valid_carry:=7;
  guarded_dot_negative_constant:=8;guarded_dot_positive_constant:=9;
  guarded_dot_lower_ok:=10;guarded_dot_upper_ok:=11;guarded_dot_pair_ok:=12;guarded_dot_next_ok:=13|}.
Definition tail_env left right carry valid : runtime_environment := fun id=>match id with
  | 0%nat=>Some (FloatingBinding (FloatBits Binary16 carry))
  | 1%nat=>Some (FloatingBinding (FloatBits Binary16 left))
  | 2%nat=>Some (FloatingBinding (FloatBits Binary16 right))
  | 7%nat=>Some (guarded_dot_flag_binding valid)
  | 8%nat=>Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))
  | 9%nat=>Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))
  | _=>None end.
Definition tail_run swapped left right carry valid :=
  eval_region_in_context 9 Index64 tail_cfg tail_context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_tail_region (canonical_tail swapped) canonical_ids) (tail_env left right carry valid) tail_memory.

Example canonical_tail_checked : forall swapped,half_dot_tail_check (canonical_tail swapped)=true.
Proof. intros [];vm_compute;reflexivity. Qed.
Example canonical_tail_execution : tail_run false 15360 16384 0 true=
  Returned ([FloatingBinding (FloatBits Binary16 16384);guarded_dot_flag_binding true],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example swapped_tail_execution : tail_run true 15360 16384 0 true=
  Returned ([FloatingBinding (FloatBits Binary16 16384);guarded_dot_flag_binding true],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example nan_tail_execution : tail_run false 32256 15360 0 true=
  Returned ([FloatingBinding (FloatBits Binary16 32256);guarded_dot_flag_binding false],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example infinity_tail_execution : tail_run false 31744 15360 0 true=
  Returned ([FloatingBinding (FloatBits Binary16 31744);guarded_dot_flag_binding false],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example outside_bound_tail_execution : tail_run false 22529 15360 0 true=
  Returned ([FloatingBinding (FloatBits Binary16 22529);guarded_dot_flag_binding false],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example signed_zero_tail_execution : tail_run false 32768 15360 32768 true=
  Returned ([FloatingBinding (FloatBits Binary16 32768);guarded_dot_flag_binding true],tail_memory).
Proof. vm_compute;reflexivity. Qed.
Example false_carry_tail_execution : tail_run false 15360 16384 0 false=
  Returned ([FloatingBinding (FloatBits Binary16 16384);guarded_dot_flag_binding false],tail_memory).
Proof. vm_compute;reflexivity. Qed.

Example canonical_execution_supplies_step : forall swapped left right carry valid values final,
  tail_run swapped left right carry valid=Returned (values,final) ->
  exists result next_valid,values=[result;guarded_dot_flag_binding next_valid] /\final=tail_memory /\
    guarded_half_dot_step_trace Index64 (FloatingBinding (FloatBits Binary16 carry)) valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) result next_valid.
Proof.
  intros swapped left right carry valid values final Execute.
  apply (guarded_half_dot_tail_execution_step Index64 (canonical_tail swapped) canonical_ids 9
    tail_cfg tail_context (tail_env left right carry valid) tail_memory values final left right carry valid);
    [apply canonical_tail_checked|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Execute].
Qed.
Example canonical_prefix_wrapper_supplies_step : forall swapped left right carry valid values final,
  eval_region_in_context 9 Index64 tail_cfg tail_context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_form_region {|half_dot_prefix:=[];half_dot_suffix:=canonical_tail swapped|} canonical_ids)
    (tail_env left right carry valid) tail_memory=Returned (values,final) ->
  exists remaining operands result next_valid,
    eval_instruction_prefix 9 Index64 tail_cfg tail_context [] (tail_env left right carry valid) tail_memory=
      Returned (remaining,(operands,tail_memory)) /\
    values=[result;guarded_dot_flag_binding next_valid] /\final=tail_memory /\
    guarded_half_dot_step_trace Index64 (FloatingBinding (FloatBits Binary16 carry)) valid
      (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) result next_valid.
Proof.
  intros swapped left right carry valid values final Execute.
  apply (guarded_half_dot_form_execution_step Index64 {|half_dot_prefix:=[];half_dot_suffix:=canonical_tail swapped|}
    canonical_ids 9 tail_cfg tail_context (tail_env left right carry valid) tail_memory values final left right carry valid);
    try exact Execute;try reflexivity.
  - apply canonical_tail_checked.
  - intros remaining operands state Prefix;cbn [eval_instruction_prefix] in Prefix;inversion Prefix;subst;split;reflexivity.
Qed.

Print Assumptions tail_cfg.
Print Assumptions tail_context.
Print Assumptions tail_memory.
Print Assumptions canonical_tail.
Print Assumptions canonical_ids.
Print Assumptions tail_env.
Print Assumptions tail_run.
Print Assumptions canonical_tail_checked.
Print Assumptions canonical_tail_execution.
Print Assumptions swapped_tail_execution.
Print Assumptions nan_tail_execution.
Print Assumptions infinity_tail_execution.
Print Assumptions outside_bound_tail_execution.
Print Assumptions signed_zero_tail_execution.
Print Assumptions false_carry_tail_execution.
Print Assumptions canonical_execution_supplies_step.
Print Assumptions canonical_prefix_wrapper_supplies_step.
