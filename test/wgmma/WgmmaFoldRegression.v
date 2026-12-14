From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders WgmmaFoldMoments.
From Kcert.Numerics.output Require Import WgmmaFoldPipeline.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Import ListNotations.
Open Scope nat_scope.

(** Three rows of a 126-wide conv output, column 2. The source-order
    sum (2^24 + 1) - 2^24 is zero. The two latter pixels share tile 1. *)
Definition fold_input (i : nat) : Z :=
  match i with 2 => 1266679808%Z | 128 => 1065353216%Z | 254 => 3414163456%Z | _ => 0%Z end.
Definition fold_chunks : list (list wfold_event) :=
  [[(2,fold_input 2)]; [(128,fold_input 128);(254,fold_input 254)]].
Definition fold_one := (1266679808,1468006400)%Z.
Definition fold_total := (0,1476395008)%Z.
Definition fold_packets := [[fold_one];[(1065353216,1065353216);(3414163456,1468006400)]]%Z.
Definition fold_verify := wfold_packet_check false 1 3 126 0 0 2 (fun _ x=>x) fold_input.

Example packets_replay : fold_verify fold_chunks fold_packets fold_total=true.
Proof. vm_compute. reflexivity. Qed.

Example reject_reassociated : fold_verify fold_chunks
  [[fold_one];[(policy_add (fold_input 128) (fold_input 254),1468006400%Z)]] fold_total=false.
Proof. vm_compute. reflexivity. Qed.

Example reject_bad_event : fold_verify [[(2,fold_input 2)];[(254,fold_input 254);(128,fold_input 128)]]
  fold_packets fold_total=false /\
  fold_verify [[(2,fold_input 2)];[(128,0%Z);(254,fold_input 254)]] fold_packets fold_total=false.
Proof. vm_compute. auto. Qed.

Example reject_bad_carries :
  let check := wfold_column_check false 1 3 126 0 0 2 (fun _ x=>x) fold_input fold_chunks in
  check [fold_one;fold_total] fold_total=true /\
  check [wfold_zero;fold_total] fold_total=false /\
  check [fold_one] fold_total=false /\
  check [fold_one;fold_total] wfold_zero=false.
Proof. vm_compute. auto. Qed.

Example extrema_words :
  wfold_min 2147483648 0=2147483648%Z /\ wfold_max 2147483648 0=2147483648%Z /\
  wfold_min 2143289345 2143289346=2143289345%Z /\
  wfold_max 2143289345 2143289346=2143289346%Z.
Proof. vm_compute. auto. Qed.

Example empty_and_stale :
  wfold_check Z.eq_dec (fun acc _ => acc) 0%Z [] fold_input [] [] 0%Z=true /\
  tc_log_word [(4,2%Z);(4,1%Z)] 4=Some 2%Z /\ tc_log_word [(4,1%Z)] 3=None.
Proof. vm_compute. auto. Qed.

Example batch_norm_layout :
  wfold_partial_site true 3 5 7 2 1 4=39 /\
  wfold_partial_site false 3 5 7 2 1 4=81 /\
  wfold_anchor true 5 2 7 2 1=14 /\ wfold_anchor false 5 2 7 2 1=154.
Proof. auto. Qed.

From Kcert.Analyses.numerics Require Import WgmmaFoldQuad.

(** Channel 8 belongs to quad lane 0; channel 2 belongs to lane 1.
    Lane order alone would return the later zero or NaN in these cases. *)
Definition quad_competing (first later : Z) k :=
  if Nat.eqb k 2 then first else if Nat.eqb k 8 then later else 1065353216%Z.

Example quad_first_negative_zero :
  wfold_quad_min (quad_competing 2147483648 0) = 2147483648%Z.
Proof. vm_compute; reflexivity. Qed.

Example quad_first_positive_zero :
  wfold_quad_min (quad_competing 0 2147483648) = 0%Z.
Proof. vm_compute; reflexivity. Qed.

Example quad_first_nan_payload :
  wfold_quad_min (quad_competing 2143289345 2143289346) = 2143289345%Z.
Proof. vm_compute; reflexivity. Qed.
