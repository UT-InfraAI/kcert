From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding
  RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax readonly.ReadonlyRegion.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotOutput.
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
  (RegionDo (FloatingInstruction 29 (FloatTruncate NearestEven) [20%nat]) (RegionEnd ReturnExit [29%nat])).
Definition output_candidate := guarded_half_dot_output_region output_shape output_guard output_ids 29
  (RegionEnd ReturnExit [29%nat]).
Definition output_run count left right := eval_region_in_context 300 Index64 output_cfg output_context
  ReturnExit [FloatingType Binary16] output_candidate (output_env count left right) output_memory.
Definition output_source_run count left right := eval_region_in_context 300 Index64 output_cfg output_context
  ReturnExit [FloatingType Binary16] output_source (output_env count left right) output_memory.

Example complete_guarded_output_one : output_run 1 15360 16384=
  Returned ([FloatingBinding (FloatBits Binary16 16384)],output_memory).
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_two : output_run 2 15360 16384=
  Returned ([FloatingBinding (FloatBits Binary16 17408)],output_memory).
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_empty : output_run 0 32256 31744=
  Returned ([FloatingBinding (FloatBits Binary16 0)],output_memory).
Proof. vm_compute;reflexivity. Qed.
Example complete_original_output_empty : output_source_run 0 32256 31744=output_run 0 32256 31744.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_nan_fallback : output_run 2 32256 16384=output_source_run 2 32256 16384.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_infinity_fallback : output_run 2 31744 16384=output_source_run 2 31744 16384.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_zero_infinity : output_run 2 0 31744=output_source_run 2 0 31744.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_negative_zero : output_run 2 32768 15360=output_source_run 2 32768 15360.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_large_product_fallback : output_run 2 22528 16384=output_source_run 2 22528 16384.
Proof. vm_compute;reflexivity. Qed.
Example complete_guarded_output_boundary : output_run 256 22528 15360=output_source_run 256 22528 15360.
Proof. vm_compute;reflexivity. Qed.
Example fallback_retains_original_seed : guarded_loop_original_seed output_shape=19%nat.
Proof. reflexivity. Qed.
Example generated_selection_readonly : readonly_instructionb (guarded_half_dot_selection_loop output_shape output_ids 29)=true.
Proof. apply guarded_half_dot_selection_readonly;reflexivity. Qed.
Example generated_fast_readonly : readonly_instructionb (guarded_half_dot_fast_loop output_shape output_guard output_ids)=true.
Proof. apply guarded_half_dot_fast_readonly;reflexivity. Qed.
