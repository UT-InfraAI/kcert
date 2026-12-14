From Stdlib Require Import Lists.List Lia.
From Kcert.Analyses Require Import base.StridedReductionPartition.
From Kcert.Analyses Require Import execution.StridedReductionIteration.
Import ListNotations.
Open Scope nat_scope.

Example actual_three_product_lane_indices :
  strided_runtime_indices 3 1 66 32=[1;33;65].
Proof. vm_compute;reflexivity. Qed.
Example stopped_lane_matches_actual_source_bucket :
  strided_runtime_indices 3 1 66 32=nth 1(strided_reduction_indices 32 66)[].
Proof. apply strided_runtime_indices_are_source_lane;lia. Qed.
Example last_full_lane_matches_original_indices :
  strided_runtime_indices 8 31 256 32=nth 31(strided_reduction_indices 32 256)[].
Proof. apply strided_runtime_indices_are_source_lane;lia. Qed.
Example partial_round_matches_original_indices :
  strided_runtime_indices 2 0 33 32=nth 0(strided_reduction_indices 32 33)[].
Proof. apply strided_runtime_indices_are_source_lane;lia. Qed.
Example inactive_lane_needs_no_iterations :
  strided_runtime_indices 0 31 17 32=nth 31(strided_reduction_indices 32 17)[].
Proof. apply strided_runtime_indices_are_source_lane;lia. Qed.
Example larger_fuel_retains_exact_active_indices :
  strided_runtime_indices 256 0 256 32=[0;32;64;96;128;160;192;224].
Proof. vm_compute;reflexivity. Qed.
Example insufficient_fuel_misses_the_last_original_term :
  ~In 224(strided_runtime_indices 2 0 256 32).
Proof. vm_compute;intuition discriminate. Qed.
Example generic_non_power_of_two_stride :
  strided_runtime_indices 4 2 12 3=nth 2(strided_reduction_indices 3 12)[].
Proof. apply strided_runtime_indices_are_source_lane;lia. Qed.
Example zero_stride_repeats_an_index :
  strided_runtime_indices 3 0 2 0=[0;0;0].
Proof. reflexivity. Qed.
Example source_count_budget_works_for_all_actual_lane_counts :
  forall count lane,lane<32 ->
  strided_runtime_indices count lane count 32=nth lane(strided_reduction_indices 32 count)[].
Proof. intros;apply strided_runtime_source_count_fuel;lia. Qed.
