(** Source recognition, changed arithmetic, carry dependence, and actual execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Analyses Require Import base.AnalysisInterface halfdot.HalfDotForm halfdot.HalfDotExecution.
From Kcert.Domains.halfdot Require Import HalfDotAnalysis.
From Kcert.Analyses Require Import prefix.PrefixExecution.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution.
Import ListNotations.
Open Scope Z_scope.

Definition dot_tail : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[6%nat;5%nat];half_dot_add_operands:=[0%nat;7%nat]|}.
Definition dot_prefix := [FloatingInstruction 1 (FloatConstant Binary16 16384) [];
  FloatingInstruction 2 (FloatConstant Binary16 14336) [];
  FloatingInstruction 3 (FloatBinary Binary16 NearestEven ComputeMultiply) [1%nat;2%nat];
  FloatingInstruction 4 (FloatConstant Binary16 16896) []].
Definition dot_form := {|half_dot_prefix:=dot_prefix;half_dot_suffix:=dot_tail|}.
Definition dot_body := half_dot_form_region dot_form.
Definition dot_loop := ForInstruction 9 10 11 12 [0%nat] [13%nat] [14%nat] [FloatingType Binary32] dot_body.
Definition dot_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition dot_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition dot_env : runtime_environment := fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 0)) else None.
Definition dot_memory : byte_memory := fun _=>None.
Example dot_body_recognized : describe_half_dot_body 0 dot_body=Some dot_form.
Proof. vm_compute;reflexivity. Qed.
Example dot_loop_query : half_dot_step_check dot_loop tt tt=WitnessProved.
Proof. vm_compute;reflexivity. Qed.
Example dot_executed_values : eval_region_in_context 9 Index64 dot_cfg dot_context YieldExit [FloatingType Binary32]
  dot_body dot_env dot_memory=Returned ([FloatingBinding (FloatBits Binary32 1077936128)],dot_memory).
Proof. vm_compute;reflexivity. Qed.
Example dot_exhaustion_preserved : eval_region_in_context 8 Index64 dot_cfg dot_context YieldExit [FloatingType Binary32]
  dot_body dot_env dot_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Definition dot_add_first := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[5%nat;6%nat];half_dot_add_operands:=[7%nat;0%nat]|}.
Example dot_other_operand_order : describe_half_dot_tail 0 (half_dot_tail_region dot_add_first)=Some dot_add_first.
Proof. vm_compute;reflexivity. Qed.
Example dot_wrong_yield : describe_half_dot_body 0 (fold_right RegionDo (RegionEnd YieldExit [7%nat])
  (half_dot_tail_instructions dot_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_return_instead_of_yield : describe_half_dot_body 0 (fold_right RegionDo (RegionEnd ReturnExit [8%nat])
  (half_dot_tail_instructions dot_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_wrong_multiply : describe_half_dot_body 0 (RegionDo (FloatingInstruction 5 FloatExtend [3%nat])
  (RegionDo (FloatingInstruction 6 FloatExtend [4%nat])
  (RegionDo (FloatingInstruction 7 (FloatBinary Binary32 NearestEven ComputeAdd) [6%nat;5%nat])
  (RegionDo (FloatingInstruction 8 (FloatBinary Binary32 NearestEven ComputeAdd) [0%nat;7%nat]) (RegionEnd YieldExit [8%nat])))))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_wrong_rounding : describe_half_dot_body 0 (RegionDo (FloatingInstruction 5 FloatExtend [3%nat])
  (RegionDo (FloatingInstruction 6 FloatExtend [4%nat])
  (RegionDo (FloatingInstruction 7 (FloatBinary Binary32 TowardZero ComputeMultiply) [6%nat;5%nat])
  (RegionDo (FloatingInstruction 8 (FloatBinary Binary32 NearestEven ComputeAdd) [0%nat;7%nat]) (RegionEnd YieldExit [8%nat])))))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_changed_product_dependency : half_dot_tail_check {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[5%nat;5%nat];half_dot_add_operands:=[0%nat;7%nat]|}=false.
Proof. vm_compute;reflexivity. Qed.
Example dot_carry_dependent_dequantization : describe_half_dot_body 0
  (RegionDo (FloatingInstruction 3 (FloatTruncate NearestEven) [0%nat]) (half_dot_tail_region dot_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_carry_redefinition : describe_half_dot_body 0
  (RegionDo (FloatingInstruction 0 (FloatConstant Binary32 0) []) (half_dot_tail_region dot_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_store_in_prefix : describe_half_dot_body 0
  (RegionDo (StoreInstruction 15 3 [9%nat]) (half_dot_tail_region dot_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example dot_readonly_load_prefix : describe_half_dot_body 0
  (RegionDo (LoadInstruction 3 15 [9%nat]) (half_dot_tail_region dot_tail))=
  Some {|half_dot_prefix:=[LoadInstruction 3 15 [9%nat]];half_dot_suffix:=dot_tail|}.
Proof. vm_compute;reflexivity. Qed.
Example dot_wrong_carry_type : half_dot_step_check
  (ForInstruction 9 10 11 12 [0%nat] [13%nat] [14%nat] [FloatingType Binary16] dot_body) tt tt=WitnessUnproved.
Proof. vm_compute;reflexivity. Qed.
Example dot_inputs_come_from_source : exists remaining operands lhs rhs initial result,
  eval_instruction_prefix 9 Index64 dot_cfg dot_context dot_prefix dot_env dot_memory=Returned (remaining,(operands,dot_memory)) /\
  operands 3%nat=Some lhs /\ operands 4%nat=Some rhs /\ operands 0%nat=Some initial /\
  half_dot_scalar_trace Index64 dot_tail lhs rhs initial result /\
  [FloatingBinding (FloatBits Binary32 1077936128)]=[result].
Proof.
  destruct (described_half_dot_scalar_coupling _ _ _ _ _ _ _ _ _ _ _ dot_body_recognized dot_executed_values)
    as [remaining [operands [lhs [rhs [initial [result [Ep [Hl [Hr [Hi [Ht [Ev Em]]]]]]]]]]]].
  exists remaining,operands,lhs,rhs,initial,result;repeat split;assumption.
Qed.
Definition dot_parent : runtime_environment := fun _=>None.
Definition dot_source_iteration := half_dot_source_loop_body 9 Index64 dot_cfg dot_context dot_parent 12 0 dot_body.
Example dot_two_source_iterations : run_runtime_for 2 Index64 [FloatingType Binary32]
  dot_source_iteration 0 2 1 [FloatingBinding (FloatBits Binary32 0)] dot_memory=
  Returned ([FloatingBinding (FloatBits Binary32 1086324736)],dot_memory).
Proof. vm_compute;reflexivity. Qed.
Example dot_empty_fold_preserves_signed_zero : run_runtime_for 0 Index64 [FloatingType Binary32]
  dot_source_iteration 0 0 1 [FloatingBinding (FloatBits Binary32 2147483648)] dot_memory=
  Returned ([FloatingBinding (FloatBits Binary32 2147483648)],dot_memory).
Proof. vm_compute;reflexivity. Qed.
Example dot_complete_fold_has_source_trace : exists samples,
  half_dot_fold_trace Index64 dot_tail (FloatingBinding (FloatBits Binary32 0)) samples
    (FloatingBinding (FloatBits Binary32 1086324736)).
Proof.
  destruct (source_ordered_half_dot_trace dot_body 0 dot_form 2 9 Index64 dot_cfg dot_context dot_parent 12 0 2 1
    (FloatingBinding (FloatBits Binary32 0)) dot_memory _ _ dot_body_recognized dot_two_source_iterations)
    as [samples [result [Ev [Em Htrace]]]].
  inversion Ev;subst result;exists samples;exact Htrace.
Qed.
