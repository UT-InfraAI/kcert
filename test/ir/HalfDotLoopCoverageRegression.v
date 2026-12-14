(** Actual loop coverage, offset ranges, completion, and zero-length execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage.
Import ListNotations.
Open Scope Z_scope.

Definition coverage_tail : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[6%nat;5%nat];half_dot_add_operands:=[0%nat;7%nat]|}.
Definition coverage_form := {|half_dot_prefix:=[FloatingInstruction 3 (FloatConstant Binary16 15360) [];
  FloatingInstruction 4 (FloatConstant Binary16 16896) []];half_dot_suffix:=coverage_tail|}.
Definition coverage_body := half_dot_form_region coverage_form.
Definition coverage_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition coverage_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition coverage_parent : runtime_environment := fun _=>None.
Definition coverage_memory : byte_memory := fun _=>None.
Definition coverage_callback := half_dot_source_loop_body 8 Index64 coverage_cfg coverage_context
  coverage_parent 12 0 coverage_body.

Example coverage_description : describe_half_dot_body 0 coverage_body=Some coverage_form.
Proof. vm_compute;reflexivity. Qed.
Example coverage_offset_indices : half_dot_iteration_indices 5 3=[5;6;7].
Proof. reflexivity. Qed.
Example coverage_negative_indices : half_dot_iteration_indices (-2) 3=[-2;-1;0].
Proof. reflexivity. Qed.
Example coverage_active_count : Z.to_nat (8-5)=3%nat.
Proof. reflexivity. Qed.
Example coverage_reversed_count : Z.to_nat (5-8)=0%nat.
Proof. reflexivity. Qed.
Example coverage_offset_execution : run_runtime_for 3 Index64 [FloatingType Binary32]
  coverage_callback 5 8 1 [FloatingBinding (FloatBits Binary32 0)] coverage_memory=
  Returned ([FloatingBinding (FloatBits Binary32 1091567616)],coverage_memory).
Proof. vm_compute;reflexivity. Qed.
Example coverage_negative_execution : run_runtime_for 3 Index64 [FloatingType Binary32]
  coverage_callback (-2) 1 1 [FloatingBinding (FloatBits Binary32 0)] coverage_memory=
  Returned ([FloatingBinding (FloatBits Binary32 1091567616)],coverage_memory).
Proof. vm_compute;reflexivity. Qed.
Example coverage_missing_iteration_exhausts : run_runtime_for 2 Index64 [FloatingType Binary32]
  coverage_callback 5 8 1 [FloatingBinding (FloatBits Binary32 0)] coverage_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example coverage_empty_preserves_negative_zero : run_runtime_for 0 Index64 [FloatingType Binary32]
  coverage_callback 5 5 1 [FloatingBinding (FloatBits Binary32 2147483648)] coverage_memory=
  Returned ([FloatingBinding (FloatBits Binary32 2147483648)],coverage_memory).
Proof. vm_compute;reflexivity. Qed.
Example coverage_reversed_preserves_initial : run_runtime_for 0 Index64 [FloatingType Binary32]
  coverage_callback 8 5 1 [FloatingBinding (FloatBits Binary32 1065353216)] coverage_memory=
  Returned ([FloatingBinding (FloatBits Binary32 1065353216)],coverage_memory).
Proof. vm_compute;reflexivity. Qed.

Example coverage_actual_trace_has_every_index : exists samples,
  half_dot_fold_trace Index64 coverage_tail (FloatingBinding (FloatBits Binary32 0)) samples
    (FloatingBinding (FloatBits Binary32 1091567616)) /\
  map fst samples=[5;6;7] /\ length samples=3%nat /\ NoDup (map fst samples).
Proof.
  destruct (source_ordered_half_dot_coverage coverage_body 0 coverage_form 3 8 Index64 coverage_cfg
    coverage_context coverage_parent 12 5 8 (FloatingBinding (FloatBits Binary32 0))
    coverage_memory _ _ coverage_description coverage_offset_execution)
    as [samples [result [Ev [Em [Ht Hi]]]]].
  inversion Ev;subst result.
  exists samples;split;[exact Ht|];split;[exact Hi|];split.
  - exact (half_dot_coverage_count samples 5 8 Hi).
  - rewrite Hi;apply half_dot_iteration_indices_unique.
Qed.

Example coverage_actual_empty_trace : exists samples,
  half_dot_fold_trace Index64 coverage_tail (FloatingBinding (FloatBits Binary32 2147483648)) samples
    (FloatingBinding (FloatBits Binary32 2147483648)) /\ samples=[].
Proof.
  destruct (source_ordered_half_dot_coverage coverage_body 0 coverage_form 0 8 Index64 coverage_cfg
    coverage_context coverage_parent 12 5 5 (FloatingBinding (FloatBits Binary32 2147483648))
    coverage_memory _ _ coverage_description coverage_empty_preserves_negative_zero)
    as [samples [result [Ev [Em [Ht Hi]]]]].
  inversion Ev;subst result.
  pose proof (half_dot_coverage_count samples 5 5 Hi) as Hlength.
  destruct samples;cbn in Hlength;[exists [];auto|discriminate].
Qed.
