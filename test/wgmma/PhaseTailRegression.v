From Stdlib Require Import ZArith Lists.List.
From Kcert.Spec.numerics Require Import PolicySoftmaxWords.
From Kcert.Analyses.numerics Require Import PhaseTailLayout PhaseTailFold PhaseTailTree.
From Kcert.Policies.kernelbench_l2_bn_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_layernorm_transposed Require Import PhaseOrderPolicy.
Import ListNotations.
Open Scope nat_scope.

(** The selected width phase can start one word into a pitched physical row.
    Two adjacent local words land two logical positions apart. *)
Example cropped_width :
  let live:=pt_coords 2 2 3 in let stored:=pt_coords 3 3 4 in
  let offset:=pt_coords 1 0 1 in
  (pt_logical live 5 6, pt_logical live 5 7,
   pt_load live (fun _=>stored) (fun _=>offset) 2 (fun _ addr=>addr) 5 6,
   pt_load live (fun _=>stored) (fun _=>offset) 2 (fun _ addr=>addr) 5 7) =
  (73,75,97,98).
Proof. reflexivity. Qed.

(** The logical words are 2^24, 1, -2^24, 1. Folding even and odd words
    separately retains both units. Logical serial addition loses one. *)
Definition cancellation (p u:nat) : Z :=
  if Nat.eqb p 0 then (if Nat.eqb u 0 then 1266679808 else 3414163456)%Z else 1065353216%Z.

Example changed_rounding :
  policy_add_fold (fun j=>cancellation (j mod 2) (j/2)) 4=1065353216%Z /\
  pt_check 2 1 2 cancellation [0;1073741824]%Z 1073741824%Z=true.
Proof. vm_compute. auto. Qed.

Example reject_wrong_witness :
  pt_check 2 1 2 cancellation [1073741824;0]%Z 1073741824%Z=false /\
  pt_check 2 1 2 cancellation [0;1073741824]%Z 1065353216%Z=false /\
  pt_check 2 1 2 cancellation [1073741824]%Z 1073741824%Z=false.
Proof. vm_compute. auto. Qed.

(** Even words [1,3], odd words [2,4]. The computed mean is 2.5.
    Each parity's squared-deviation sum is 2.5. *)
Definition width_words p u : Z :=
  nth (2*u+p) [1065353216;1073741824;1077936128;1082130432]%Z 0%Z.

Example two_pass_moments :
  pt34_check 1 2 width_words 1082130432 [1082130432;1086324736]%Z 1092616192
    [1075838976;1075838976]%Z 1084227584=true.
Proof. vm_compute. reflexivity. Qed.

(** Slots [2^24, 1, -2^24, 1] give 2 when opposite halves meet first.
    The serial slot fold gives 1 for exactly the same partial words. *)
Definition tree_words (p u:nat) : Z :=
  nth (2*p+u) [1266679808;1065353216;3414163456;1065353216]%Z 0%Z.

Example tree_order_matters :
  let slots := pt_partials 2 2 1 tree_words in
  pt_tree_check 2 2 1 tree_words slots 1073741824=true /\
  pt_check 2 2 1 tree_words slots 1065353216=true /\
  pt_tree_check 2 2 1 tree_words slots 1065353216=false /\
  pt_tree_check 2 2 1 tree_words
    [3414163456;1065353216;1266679808;1065353216]%Z 1073741824=false /\
  pt_tree_check 2 2 1 tree_words (tl slots) 1073741824=false.
Proof. vm_compute. auto 6. Qed.

Example tree_slot_counts :
  pt_tree_check 1 1 1 tree_words [1266679808]%Z 1266679808=true /\
  pt_tree_check 0 1 0 tree_words [] 0=false /\
  pt_tree_check 2 3 0 tree_words [0;0;0;0;0;0]%Z 0=false.
Proof. vm_compute. auto. Qed.

(** The first tree's mean is 0.5. Replaying centered squares computed
    with the serial mean 0.25 fails even though the total rounds identically. *)
Example tree_center_uses_first_total :
  let sums := pt_partials 2 2 1 tree_words in
  pt34_tree_check 2 1 tree_words 1082130432 sums 1073741824
    [1468006400;1048576000;1468006400;1048576000]%Z 1476395008=true /\
  pt34_tree_check 2 1 tree_words 1082130432 sums 1073741824
    [1468006400;1058013184;1468006400;1058013184]%Z 1476395008=false.
Proof. vm_compute. auto. Qed.

(** Slots [0, 0, 2, 4096] give the same first total in either order.
    The serial sum of the four centered squares is one ULP larger. *)
Example square_tree_order_matters :
  let sums := [0;0;1073741824;1166016512]%Z in
  let z := fun p u => nth (2*p+u) sums 0%Z in
  let squares := [1233133570;1233133570;1233076260;1259336704]%Z in
  pt34_tree_check 2 1 z 1082130432 sums 1166020608 squares 1262481410=true /\
  pt34_check 2 1 z 1082130432 sums 1166020608 squares 1262481411=true /\
  pt34_tree_check 2 1 z 1082130432 sums 1166020608 squares 1262481411=false.
Proof. vm_compute. auto. Qed.

(** The same mean/root words are pinned in phase_order_tail.trace's CPU
    fixture. Count is the FP32 word for 4 and epsilon is the word for 1e-5. *)
Example tree_statistics_words :
  let statistics := fun z =>
    let m := pt34_tree_moments 2 1 z 1082130432 in
    (l2bn_mean_word (fst m) 1082130432, l2bn_denom_word (snd m) 1082130432 925353388) in
  statistics tree_words=(1056964608,1261765875)%Z /\
  statistics (fun p u => nth (2*p+u) [0;0;1073741824;1166016512]%Z 0%Z)=
    (1149243392,1155377819)%Z.
Proof. vm_compute. auto. Qed.
