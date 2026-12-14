From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding
  RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax readonly.ReadonlyRegion.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotOutput prefix.PrefixExecution execution.StructuredBindingFrame readonly.ReadonlyPrefixReadSetTransport halfdot.HalfDotSourceContextTrace.
From Kcert.Spec.machine Require Import AddressBinding.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Domains.halfdot Require Import GuardedHalfDotOutputExecution.
From Kcert.Domains.halfdot Require Import GuardedHalfDotDistinctFuel.
Import ListNotations.
Open Scope Z_scope.

Definition output_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition output_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition output_memory : byte_memory := fun _=>None.
Definition output_tail : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=1;half_dot_right:=2;
  half_dot_left_extended:=3;half_dot_right_extended:=4;half_dot_product:=5;half_dot_next:=6;
  half_dot_multiply_operands:=[3%nat;4%nat];half_dot_add_operands:=[0%nat;5%nat]|}.
Definition output_guard : guarded_half_dot_ids := {|guarded_dot_valid_carry:=7;
  guarded_dot_negative_constant:=8;guarded_dot_positive_constant:=9;guarded_dot_lower_ok:=10;
  guarded_dot_upper_ok:=11;guarded_dot_pair_ok:=12;guarded_dot_next_ok:=13|}.
Definition output_shape : guarded_half_dot_loop_shape := {|guarded_loop_lower:=16;guarded_loop_upper:=17;
  guarded_loop_step:=18;guarded_loop_induction:=14;guarded_loop_original_seed:=19;
  guarded_loop_original_result:=20;guarded_loop_form:={|half_dot_prefix:=[];half_dot_suffix:=output_tail|}|}.
Definition output_ids : guarded_half_dot_output_ids := {|guarded_output_half_zero:=21;guarded_output_true:=22;
  guarded_output_fast_half:=23;guarded_output_fast_valid:=24;guarded_output_wrapper_induction:=25;
  guarded_output_wrapper_carry:=26;guarded_output_choice:=27;guarded_output_fallback_half:=28|}.
Definition output_env count left right : runtime_environment := fun id=>match id with
  | 1%nat=>Some (FloatingBinding (FloatBits Binary16 left))
  | 2%nat=>Some (FloatingBinding (FloatBits Binary16 right))
  | 16%nat=>Some (ScalarBinding (make_bits Index64 Index 0))
  | 17%nat=>Some (ScalarBinding (make_bits Index64 Index count))
  | 18%nat=>Some (ScalarBinding (make_bits Index64 Index 1))
  | 19%nat=>Some (FloatingBinding (FloatBits Binary32 0))
  | _=>None end.
Definition output_source := RegionDo (guarded_half_dot_source_loop output_shape)
  (RegionDo (FloatingInstruction 29 (FloatTruncate NearestEven) [20%nat]) (RegionEnd YieldExit [29%nat])).
Definition output_candidate := guarded_half_dot_output_region output_shape output_guard output_ids 29
  (RegionEnd YieldExit [29%nat]).
Definition output_run count left right := eval_region_in_context 300 Index64 output_cfg output_context
  YieldExit [FloatingType Binary16] output_candidate (output_env count left right) output_memory.
Definition output_source_run count left right := eval_region_in_context 300 Index64 output_cfg output_context
  YieldExit [FloatingType Binary16] output_source (output_env count left right) output_memory.


Example output_actual_frame_normal:exists frame:guarded_output_actual_frame output_shape output_guard output_ids 29
 300 Index64 output_cfg output_context(output_env 3 15360 16384)output_memory
 [FloatingBinding(FloatBits Binary16 17920)]output_memory,True.
Proof. apply actual_guarded_output_frame;[reflexivity|vm_compute;reflexivity]. Qed.
Example output_actual_frame_empty:exists frame:guarded_output_actual_frame output_shape output_guard output_ids 29
 300 Index64 output_cfg output_context(output_env 0 32256 31744)output_memory
 [FloatingBinding(FloatBits Binary16 0)]output_memory,True.
Proof. apply actual_guarded_output_frame;[reflexivity|vm_compute;reflexivity]. Qed.
Example output_actual_frame_nan:exists frame:guarded_output_actual_frame output_shape output_guard output_ids 29
 300 Index64 output_cfg output_context(output_env 2 32256 16384)output_memory
 [FloatingBinding(FloatBits Binary16 32256)]output_memory,True.
Proof. apply actual_guarded_output_frame;[reflexivity|vm_compute;reflexivity]. Qed.
Example output_actual_frame_large:exists frame:guarded_output_actual_frame output_shape output_guard output_ids 29
 300 Index64 output_cfg output_context(output_env 2 22528 16384)output_memory
 [FloatingBinding(FloatBits Binary16 24576)]output_memory,True.
Proof. apply actual_guarded_output_frame;[reflexivity|vm_compute;reflexivity]. Qed.
Example output_actual_frame_infinity:output_run 2 31744 16384=output_source_run 2 31744 16384.
Proof. vm_compute;reflexivity. Qed.
Example output_actual_frame_zero_infinity:output_run 2 0 31744=output_source_run 2 0 31744.
Proof. vm_compute;reflexivity. Qed.
Example output_actual_frame_negative_zero:output_run 2 32768 15360=output_source_run 2 32768 15360.
Proof. vm_compute;reflexivity. Qed.
Example output_actual_frame_max_count:output_run 256 22528 15360=output_source_run 256 22528 15360.
Proof. vm_compute;reflexivity. Qed.
Example output_actual_frame_exhausted:output_run 3 15360 16384<>
 eval_region_in_context 6 Index64 output_cfg output_context YieldExit[FloatingType Binary16]
 output_candidate(output_env 3 15360 16384)output_memory.
Proof. vm_compute;discriminate. Qed.

Definition output_update(env:runtime_environment)id value:runtime_environment:=fun other=>
 if Nat.eqb other id then Some value else env other.
Definition output_source_after count left right accumulator:=output_update(output_env count left right)20%nat
 (FloatingBinding(FloatBits Binary32 accumulator)).
Definition output_source_truncated count left right accumulator stored:=output_update(output_source_after count left right accumulator)29%nat
 (FloatingBinding(FloatBits Binary16 stored)).
Definition output_source_loop_run count left right:=eval_instruction_in_context Index64 output_cfg output_context 50
 (eval_region_in_context 50 Index64 output_cfg output_context)(guarded_half_dot_source_loop output_shape)
 (output_env count left right)output_memory.
Definition output_source_truncate_run count left right accumulator:=eval_instruction_in_context Index64 output_cfg output_context 8
 (eval_region_in_context 8 Index64 output_cfg output_context)(FloatingInstruction 29(FloatTruncate NearestEven)[20%nat])
 (output_source_after count left right accumulator)output_memory.
Example original_actual_normal_loop:output_source_loop_run 3 15360 16384=
 Returned(output_source_after 3 15360 16384 1086324736,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_normal_truncate:output_source_truncate_run 3 15360 16384 1086324736=
 Returned(output_source_truncated 3 15360 16384 1086324736 17920,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_empty_loop:output_source_loop_run 0 32256 31744=
 Returned(output_source_after 0 32256 31744 0,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_empty_truncate:output_source_truncate_run 0 32256 31744 0=
 Returned(output_source_truncated 0 32256 31744 0 0,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_nan_loop:output_source_loop_run 2 32256 16384=
 Returned(output_source_after 2 32256 16384 2143289344,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_nan_truncate:output_source_truncate_run 2 32256 16384 2143289344=
 Returned(output_source_truncated 2 32256 16384 2143289344 32256,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_large_loop:output_source_loop_run 2 22528 16384=
 Returned(output_source_after 2 22528 16384 1140850688,output_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_actual_large_truncate:output_source_truncate_run 2 22528 16384 1140850688=
 Returned(output_source_truncated 2 22528 16384 1140850688 24576,output_memory).
Proof. vm_compute;reflexivity. Qed.
