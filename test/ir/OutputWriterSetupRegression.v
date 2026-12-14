From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.RuntimeResultReadFrames readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import OutputWriterSetupBridge.
Import ListNotations.
Open Scope Z_scope.
Definition actual_extra_setup:=output_take_prefix 7 output_actual_remaining.
Definition actual_after_extra_setup:=output_drop_prefix 7 output_actual_remaining.
Example actual_full_remaining_setup_decomposition:
 output_actual_remaining=fold_right RegionDo actual_after_extra_setup actual_extra_setup.
Proof. vm_compute;reflexivity. Qed.
Example actual_extra_setup_does_not_write_source_output_index:
 index_writer_ids_absentb 59(runtime_prefix_result_ids actual_extra_setup)=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_extra_parent:=match eval_instruction_prefix 7 Index64 a100_byte_memory_config output_context actual_extra_setup output_parent output_memory with
 |Returned(_,(env,_))=>env|_=>output_parent end.
Example actual_extra_setup_executes:
 match eval_instruction_prefix 7 Index64 a100_byte_memory_config output_context actual_extra_setup output_parent output_memory with
 |Returned(0%nat,(_, _))=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_extra_setup_retains_coordinates_and_output_freshness:
 actual_extra_parent 22%nat=Some(ScalarBinding(Bits Index 0))/\actual_extra_parent 23%nat=Some(ScalarBinding(Bits Index 9))/\actual_extra_parent 59%nat=None/\
 actual_extra_parent 62%nat=Some(ScalarBinding(Bits Index 0)).
Proof. vm_compute;repeat split;reflexivity. Qed.
