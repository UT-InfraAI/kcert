(** Complete physical lanes regroup into logical row/column residues. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.mapping Require Import RectangularLaneGroups RectangularLaunchGroups.
Open Scope Z_scope.
Example lane_row_includes_thread_row :
 lane_group_row_owner 3 2 4(rectangular_context 6 8 4 5)=3.
Proof. vm_compute;reflexivity. Qed.
Example lane_column_includes_block_column :
 lane_group_column_owner 3 4(rectangular_context 6 8 4 5)=5.
Proof. vm_compute;reflexivity. Qed.
Example logical_owner_recovers_physical_lane :
 lane_group_context 2 3 2 4 3 5=rectangular_context 6 8 4 5.
Proof. vm_compute;reflexivity. Qed.
Example complete_logical_pool_has_physical_count :
 List.length(lane_group_contexts 2 3 2 4)=48%nat.
Proof. vm_compute;reflexivity. Qed.
Example regrouped_pool_has_no_duplicate_contexts :
 NoDup(lane_group_contexts 2 3 2 4).
Proof. apply lane_group_contexts_unique;lia. Qed.
