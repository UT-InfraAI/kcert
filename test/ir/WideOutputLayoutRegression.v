(** Joint launch admission, coordinate coverage, and scratch byte examples. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch vector.WideOutputLayout vector.WideOutputLaunch vector.WideOutputScratch.
Import ListNotations.
Open Scope Z_scope.
Definition wide_test_source : launch_shape :=
 {|launch_grid:={|dim_x:=512;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=256;dim_y:=1;dim_z:=1|}|}.
Example wide_joint_launch_is_64_by_1024 :
 wide_output_launch 8 8 2 wide_test_source =
 {|launch_grid:={|dim_x:=64;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1024;dim_y:=1;dim_z:=1|}|}.
Proof. vm_compute;reflexivity. Qed.
Example wide_joint_launch_is_admitted :
 wide_output_launch_check a100_launch_limits 8 8 2 wide_test_source=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_coalesce_first_intermediate_is_refused :
 launch_validb a100_launch_limits (coalesced_launch 8 wide_test_source)=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_does_not_drop_an_unpaired_column :
 wide_output_launch_check a100_launch_limits 8 8 3 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_does_not_drop_a_workgroup :
 wide_output_launch_check a100_launch_limits 8 3 2 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_does_not_drop_a_worker :
 wide_output_launch_check a100_launch_limits 7 8 2 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_checks_the_final_hardware_thread_limit :
 wide_output_launch_check a100_launch_limits 8 8 1 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_rejects_zero_member_count :
 wide_output_launch_check a100_launch_limits 8 8 0 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_rejects_negative_group_count :
 wide_output_launch_check a100_launch_limits 8 (-8) 2 wide_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example wide_other_dimensions_and_member_count_work :
 wide_output_launch_check a100_launch_limits 4 4 4 wide_test_source=true /\
 dim_x (launch_block (wide_output_launch 4 4 4 wide_test_source))=256.
Proof. vm_compute;split;reflexivity. Qed.
Example wide_last_member_reaches_last_original_participant :
 wide_source_block 8 8 2 32 63 1023 1=511 /\
 wide_source_thread 8 2 32 1023 1=255.
Proof. vm_compute;split;reflexivity. Qed.
Example wide_adjacent_members_share_the_reduction_worker :
 wide_source_thread 8 2 32 1023 0 / 8=31 /\
 wide_source_thread 8 2 32 1023 1 / 8=31.
Proof. vm_compute;split;reflexivity. Qed.
Example wide_adjacent_members_recover_adjacent_columns :
 8 * wide_source_block 8 8 2 32 17 689 0 + wide_source_thread 8 2 32 689 0 mod 8=1122 /\
 8 * wide_source_block 8 8 2 32 17 689 1 + wide_source_thread 8 2 32 689 1 mod 8=1123.
Proof. vm_compute;split;reflexivity. Qed.
Example wide_inverse_recovers_last_physical_member :
 511 / 8=63 /\ wide_physical_thread 8 8 2 32 511 255=1023 /\ wide_member 8 8 2 511 255=1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wide_layout_uses_every_logical_participant :
 512 * 256=64 * 1024 * 2.
Proof. reflexivity. Qed.
Example wide_scratch_last_word_is_2047 : wide_scratch_word 8 8 7 255=2047.
Proof. vm_compute;reflexivity. Qed.
Example wide_scratch_uses_worker_major_order :
 wide_scratch_word 8 8 3 (8 * 11 + 5)=64 * 11 + 8 * 3 + 5.
Proof. vm_compute;reflexivity. Qed.
Example wide_scratch_last_byte_is_8191 : wide_scratch_byte 8 8 7 1023=8191.
Proof. vm_compute;reflexivity. Qed.
Definition wide_test_cells:=write_bytes (fun _=>None) (4 * wide_scratch_word 8 8 7 255) [1;2;3;4].
Example wide_scratch_reads_all_four_original_bytes :
 read_bytes (wide_scratch_project 8 8 7 wide_test_cells) 1020 4=Returned [1;2;3;4].
Proof. vm_compute;reflexivity. Qed.
Example wide_scratch_other_group_remains_uninitialized :
 read_bytes (wide_scratch_project 8 8 6 wide_test_cells) 1020 4=
 read_bytes (fun _=>None) 1020 4.
Proof. vm_compute;reflexivity. Qed.
Example wide_scratch_other_word_remains_uninitialized :
 wide_scratch_project 8 8 7 wide_test_cells 1019=None.
Proof. vm_compute;reflexivity. Qed.
