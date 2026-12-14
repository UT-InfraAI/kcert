(** Executed source truncation and original ordered dot checks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace prefix.PrefixExecution.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Test.ir Require Import TraceFramesRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
From Kcert.Domains.halfdot Require Import ActualSourceTruncation.
Import ListNotations.
Open Scope Z_scope.
Definition numerical_source_environment raw:runtime_environment:=fun id=>
 if Nat.eqb id 7 then Some(FloatingBinding(FloatBits Binary32 raw))else None.
Definition numerical_source_postfix:=[FloatingInstruction 9 FloatExtend[8%nat]].
Definition numerical_source_truncation_prefix:=FloatingInstruction 8(FloatTruncate NearestEven)[7%nat]::numerical_source_postfix.
Definition numerical_source_truncation_run raw:=eval_instruction_prefix 2 Index64 a100_byte_memory_config output_context
 numerical_source_truncation_prefix(numerical_source_environment raw)trace_preinitialized_memory.
Definition numerical_source_truncation_environment raw:=match numerical_source_truncation_run raw with
 |Returned(_,(environment,_))=>environment|_=>numerical_source_environment raw end.
Definition numerical_source_truncation_final raw:=match numerical_source_truncation_run raw with
 |Returned(_,(_,memory))=>memory|_=>trace_preinitialized_memory end.
Example actual_source_negative_zero_truncation_prefix:
 numerical_source_truncation_run 2147483648=Returned(0%nat,(numerical_source_truncation_environment 2147483648,numerical_source_truncation_final 2147483648))/\
 numerical_source_truncation_environment 2147483648 8%nat=Some(FloatingBinding(FloatBits Binary16 32768)).
Proof. vm_compute;split;reflexivity. Qed.
Example actual_source_infinity_truncation_prefix:
 numerical_source_truncation_run 2139095040=Returned(0%nat,(numerical_source_truncation_environment 2139095040,numerical_source_truncation_final 2139095040))/\
 numerical_source_truncation_environment 2139095040 8%nat=Some(FloatingBinding(FloatBits Binary16 31744)).
Proof. vm_compute;split;reflexivity. Qed.
Example actual_source_nan_truncation_prefix:
 numerical_source_truncation_run 2143289505=Returned(0%nat,(numerical_source_truncation_environment 2143289505,numerical_source_truncation_final 2143289505))/\
 numerical_source_truncation_environment 2143289505 8%nat=Some(FloatingBinding(FloatBits Binary16 32256)).
Proof. vm_compute;split;reflexivity. Qed.
Example shared_actual_prefix_theorem_returns_exact_negative_zero_truncation:
 eval_floating Index64(FloatTruncate NearestEven)[FloatingBinding(FloatBits Binary32 2147483648)]=Returned(FloatingBinding(FloatBits Binary16 32768)).
Proof.
 exact(actual_truncation_prefix_matches_existing_store_binding Index64 a100_byte_memory_config output_context 2
 (numerical_source_environment 2147483648)trace_preinitialized_memory 8 7 numerical_source_postfix 0
 (numerical_source_truncation_environment 2147483648)(numerical_source_truncation_final 2147483648)
 (FloatingBinding(FloatBits Binary32 2147483648))32768 eq_refl
 (proj1 actual_source_negative_zero_truncation_prefix)(proj2 actual_source_negative_zero_truncation_prefix)).
Qed.
Example shared_actual_prefix_theorem_returns_exact_nan_truncation:
 eval_floating Index64(FloatTruncate NearestEven)[FloatingBinding(FloatBits Binary32 2143289505)]=Returned(FloatingBinding(FloatBits Binary16 32256)).
Proof.
 exact(actual_truncation_prefix_matches_existing_store_binding Index64 a100_byte_memory_config output_context 2
 (numerical_source_environment 2143289505)trace_preinitialized_memory 8 7 numerical_source_postfix 0
 (numerical_source_truncation_environment 2143289505)(numerical_source_truncation_final 2143289505)
 (FloatingBinding(FloatBits Binary32 2143289505))32256 eq_refl
 (proj1 actual_source_nan_truncation_prefix)(proj2 actual_source_nan_truncation_prefix)).
Qed.
Example source_truncation_prefix_keeps_preinitialized_output_bytes:
 output_cell(numerical_source_truncation_final 2143289505)4%nat 0=Some 99/\
 output_cell(numerical_source_truncation_final 2143289505)4%nat 30=Some 99.
Proof. vm_compute;split;reflexivity. Qed.
Definition numerical_original_ordered count x:=match operand_form,operand_find_source_dot operand_original_body with
 |Some form,Some body=>collect_original_half_dot form count 64 Index64 a100_byte_memory_config operand_context
 (operand_parent(Z.of_nat count))32 33 0(Z.of_nat count)source_half_dot_zero(operand_memory x false)
 |_,_=>Unsupported "missing original dot"end.
Example actual_original_ordered_two_term_dot_and_truncation:
 match numerical_original_ordered 2 operand_x_raw with
 |Returned(samples,(result,_))=>List.length samples=2%nat/\
 eval_floating Index64(FloatTruncate NearestEven)[result]=Returned(FloatingBinding(FloatBits Binary16 16416))
 |_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_original_empty_dot_and_truncation:
 match numerical_original_ordered 0 operand_x_raw with
 |Returned(samples,(result,_))=>samples=[]/\result=source_half_dot_zero/\
 eval_floating Index64(FloatTruncate NearestEven)[result]=Returned(FloatingBinding(FloatBits Binary16 0))
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_original_exceptional_dot_and_truncation:
 match numerical_original_ordered 2(fun _=>32273)with
 |Returned(samples,(result,_))=>source_half_dot_finiteb samples=false/\
 eval_floating Index64(FloatTruncate NearestEven)[result]=Returned(FloatingBinding(FloatBits Binary16 32256))
 |_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
