(** Executed canonical guard cases with distinct role IDs and full empty domains. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import prefix.PrefixExecution.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import base.SelectedCanonicalGuard.
From Kcert.Analyses Require Import execution.SelectedCanonicalControl.
Import ListNotations.
Definition separate_guard_roles:canonical_post_roles:={|
 canonical_partial_id:=90;canonical_flag_id:=91;canonical_extent:=8;
 canonical_tid_id:=100;canonical_zero_id:=101;
 canonical_lane_equal_id:=110;canonical_batch_valid_id:=111;canonical_column_valid_id:=112;
 canonical_middle_id:=113;canonical_condition_id:=114;
 canonical_batch_id:=102;canonical_batch_upper_id:=103;canonical_column_id:=104;canonical_column_upper_id:=105;
 canonical_input_views:=[];canonical_output_view:=92|}.
Definition small_shape:Kcert.Spec.target.Launch.launch_shape:={|
 Kcert.Spec.target.Launch.launch_grid:={|Kcert.Spec.target.Launch.dim_x:=1;Kcert.Spec.target.Launch.dim_y:=1;Kcert.Spec.target.Launch.dim_z:=1|};
 Kcert.Spec.target.Launch.launch_block:={|Kcert.Spec.target.Launch.dim_x:=8;Kcert.Spec.target.Launch.dim_y:=1;Kcert.Spec.target.Launch.dim_z:=1|}|}.
Definition small_physical lane:Kcert.Spec.machine.LaunchContext.launch_context:={|
 Kcert.Spec.machine.LaunchContext.context_launch:=small_shape;
 Kcert.Spec.machine.LaunchContext.context_block_coordinates:={|Kcert.Spec.target.Launch.dim_x:=0;Kcert.Spec.target.Launch.dim_y:=0;Kcert.Spec.target.Launch.dim_z:=0|};
 Kcert.Spec.machine.LaunchContext.context_thread_coordinates:={|Kcert.Spec.target.Launch.dim_x:=lane;Kcert.Spec.target.Launch.dim_y:=0;Kcert.Spec.target.Launch.dim_z:=0|}|}.
Definition guard_environment lane batch batch_upper column column_upper:runtime_environment:=fun id=>match id with
 |100%nat=>Some(ScalarBinding(Bits Index lane))|101%nat=>Some(ScalarBinding(Bits Index 0))
 |102%nat=>Some(ScalarBinding(Bits Index batch))|103%nat=>Some(ScalarBinding(Bits Index batch_upper))
 |104%nat=>Some(ScalarBinding(Bits Index column))|105%nat=>Some(ScalarBinding(Bits Index column_upper))|_=>None end.
Definition empty_memory:byte_memory:=fun _=>None.
Definition actual_guard_flag lane batch batch_upper column column_upper:=bind_execution
 (eval_instruction_prefix 5 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(small_physical lane))
  (canonical_guard_prefix separate_guard_roles)(guard_environment lane batch batch_upper column column_upper)empty_memory)
 (fun '(remaining,(local,final))=>lookup_scalar local 114).
Example active_leader_has_selected_guard:actual_guard_flag 0 0 1 0 1=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example other_lane_has_unselected_guard:actual_guard_flag 7 0 1 0 1=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example batch_at_upper_has_unselected_guard:actual_guard_flag 0 1 1 0 1=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example column_at_upper_has_unselected_guard:actual_guard_flag 0 0 1 1 1=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example empty_batch_has_unselected_guard:actual_guard_flag 0 0 0 0 1=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example empty_columns_has_unselected_guard:actual_guard_flag 0 0 1 0 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example unsigned_high_bits_preserve_true_comparison:actual_guard_flag 0 0 1 9223372036854775808 9223372036854775809=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example unsigned_high_bits_at_upper_are_unselected:actual_guard_flag 0 0 1 9223372036854775808 9223372036854775808=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Definition awq_guard_roles:canonical_post_roles:={|
 canonical_partial_id:=60;canonical_flag_id:=61;canonical_extent:=32;
 canonical_tid_id:=62;canonical_zero_id:=7;
 canonical_lane_equal_id:=86;canonical_batch_valid_id:=87;canonical_column_valid_id:=88;
 canonical_middle_id:=89;canonical_condition_id:=90;
 canonical_batch_id:=20;canonical_batch_upper_id:=6;canonical_column_id:=23;canonical_column_upper_id:=13;
 canonical_input_views:=[0%nat;1%nat;2%nat;3%nat];canonical_output_view:=4|}.
Definition awq_guard_environment vectors:runtime_environment:=fun id=>match id with
 |62%nat=>Some(ScalarBinding(Bits Index 0))|7%nat=>Some(ScalarBinding(Bits Index 0))
 |20%nat=>Some(ScalarBinding(Bits Index 0))|6%nat=>Some(ScalarBinding(Bits Index 16))
 |23%nat=>Some(ScalarBinding(Bits Index 0))|13%nat=>Some(ScalarBinding(Bits Index vectors))|_=>None end.
Definition actual_awq_guard_flag vectors:=bind_execution
 (eval_instruction_prefix 5 Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(small_physical 0))
  (canonical_guard_prefix awq_guard_roles)(awq_guard_environment vectors)empty_memory)
 (fun '(remaining,(local,final))=>lookup_scalar local 90).
Example actual_awq_one_vector_selects:actual_awq_guard_flag 1=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_zero_vectors_does_not_select:actual_awq_guard_flag 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
