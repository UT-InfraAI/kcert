(** Group arithmetic cases. These cases construct no vector candidate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses Require Import affine.GridStride affine.GroupedGridStride.
Import ListNotations.
Open Scope Z_scope.

Example zero_groups : group_count 4 0=0.
Proof. reflexivity. Qed.
Example short_group : group_count 4 3=1 /\ full_group_count 4 3=0 /\ group_tail_start 4 3=0.
Proof. repeat split;reflexivity. Qed.
Example complete_and_partial_group : full_group_count 4 17=4 /\ group_count 4 17=5 /\ group_tail_start 4 17=16.
Proof. repeat split;reflexivity. Qed.
Example consecutive_first_owner :
  map (group_lane_index 4 0) [0;1;2;3]=[0;1;2;3].
Proof. reflexivity. Qed.
Example consecutive_second_owner :
  map (group_lane_index 4 1) [0;1;2;3]=[4;5;6;7].
Proof. reflexivity. Qed.
Example second_round_consecutive :
  map (group_lane_index 4 (1+2*6)) [0;1;2;3]=[52;53;54;55].
Proof. reflexivity. Qed.
Example index_53_owner_round_lane : grouped_iteration 4 6 1 2 1 53.
Proof. unfold grouped_iteration,grid_stride_iteration,group_lane_index,group_base;cbn;repeat split;lia. Qed.
Example portable_index32_count : group_count 4 2147483647=536870912 /\ group_tail_start 4 2147483647=2147483644.
Proof. vm_compute;split;reflexivity. Qed.
Example aligned_native_pointer : group_address_aligned 4096 4 4=true.
Proof. reflexivity. Qed.
Example valid_scalar_pointer_residues :
  map (fun base=>group_address_aligned base 4 4) [4100;4104;4108]=[false;false;false].
Proof. reflexivity. Qed.
Example different_pointer_residues :
  List.forallb (fun base=>group_address_aligned base 4 4) [4096;4100]=false.
Proof. reflexivity. Qed.
