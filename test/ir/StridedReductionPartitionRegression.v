From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Analyses Require Import base.RoundedReductionTree.
From Kcert.Analyses Require Import base.StridedReductionPartition.
Import ListNotations.
Open Scope nat_scope.

Example thirty_two_lanes_visit_eight_products_each :
  map (@length nat)(strided_reduction_indices 32 256)=repeat 8 32.
Proof. vm_compute;reflexivity. Qed.
Example first_lane_keeps_source_order :
  nth 0(strided_reduction_indices 32 256)[]=[0;32;64;96;128;160;192;224].
Proof. vm_compute;reflexivity. Qed.
Example last_lane_keeps_source_order :
  nth 31(strided_reduction_indices 32 256)[]=[31;63;95;127;159;191;223;255].
Proof. vm_compute;reflexivity. Qed.
Example partial_final_round_stays_in_source_range :
  nth 0(strided_reduction_indices 32 33)[]=[0;32] /\
  nth 1(strided_reduction_indices 32 33)[]=[1] /\
  nth 31(strided_reduction_indices 32 33)[]=[31].
Proof. vm_compute;auto. Qed.
Example short_reduction_has_empty_lanes :
  nth 16(strided_reduction_indices 32 17)[]=[16] /\
  nth 17(strided_reduction_indices 32 17)[]=[] /\
  nth 31(strided_reduction_indices 32 17)[]=[].
Proof. vm_compute;auto. Qed.
Example empty_reduction_retains_complete_lane_table :
  strided_reduction_indices 32 0=repeat [] 32.
Proof. reflexivity. Qed.
Example arbitrary_product_values_reorder_with_their_indices :
  concat(strided_reduction_terms 3[10%Z;20%Z;30%Z;40%Z;50%Z])=[10%Z;40%Z;20%Z;50%Z;30%Z].
Proof. vm_compute;reflexivity. Qed.
Example equal_product_values_are_not_dropped :
  length(concat(strided_reduction_terms 32(repeat 7%Z 256)))=256.
Proof. apply strided_reduction_terms_count;lia. Qed.
Example every_original_index_has_exactly_one_lane :
  NoDup(concat(strided_reduction_indices 32 256)).
Proof. apply strided_reduction_indices_unique;lia. Qed.
Example negative_products_keep_original_norm :
  reduction_terms_norm(concat(strided_reduction_terms 2[1%Z;(-2)%Z;3%Z;(-4)%Z]))=10%Z.
Proof. vm_compute;reflexivity. Qed.
Example zero_lanes_cannot_preserve_nonempty_input :
  ~Permutation[1](concat(strided_reduction_indices 0 1)).
Proof. intro P;apply Permutation_length in P;vm_compute in P;discriminate. Qed.
