(** The actual guard admits the active leader and excludes inactive work. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax prefix.PrefixExecution.
From Kcert.Test.ir Require Import CollectivePostReplayRegression.
From Kcert.Analyses Require Import correspondence.ActualActiveCanonicalGuard.
Import ListNotations.
Open Scope Z_scope.
Definition guard_roles:canonical_post_roles:={|
 canonical_partial_id:=20;canonical_flag_id:=21;canonical_extent:=32;
 canonical_tid_id:=0;canonical_zero_id:=1;canonical_lane_equal_id:=6;
 canonical_batch_valid_id:=7;canonical_column_valid_id:=8;canonical_middle_id:=9;canonical_condition_id:=10;
 canonical_batch_id:=2;canonical_batch_upper_id:=3;canonical_column_id:=4;canonical_column_upper_id:=5;
 canonical_input_views:=[];canonical_output_view:=22|}.
Definition guard_initial tid batch batch_upper column column_upper:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index tid))|1%nat=>Some(ScalarBinding(Bits Index 0))
 |2%nat=>Some(ScalarBinding(Bits Index batch))|3%nat=>Some(ScalarBinding(Bits Index batch_upper))
 |4%nat=>Some(ScalarBinding(Bits Index column))|5%nat=>Some(ScalarBinding(Bits Index column_upper))|_=>None end.
Definition guard_actual_result tid batch batch_upper column column_upper:=
 match eval_instruction_prefix 16 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))
 (canonical_guard_prefix guard_roles)(guard_initial tid batch batch_upper column column_upper)(fun _=>None)with
 |Returned(_, (env,_))=>match lookup_scalar env 10 with Returned value=>Some value|_=>None end|_=>None end.
Example actual_active_lane_zero_guard_is_true:guard_actual_result 0 0 1 9 16=Some(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example actual_nonleader_guard_is_false:guard_actual_result 3 0 1 9 16=Some(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_empty_batch_guard_is_false:guard_actual_result 0 0 0 9 16=Some(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_column_at_upper_bound_guard_is_false:guard_actual_result 0 0 1 16 16=Some(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
