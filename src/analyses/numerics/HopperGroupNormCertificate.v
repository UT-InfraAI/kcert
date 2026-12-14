(** Arithmetic certificate shared by the measured four- and sixteen-lane
    schedules. Only the lane-to-column map and the addition tree vary. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingHardwareWords
  HopperGroupNormArithmetic FloatingApproxRounding PolicyOperations PolicyChains PolicyNormalization PolicySums PolicyMoments.
From Kcert.Spec.profiles.h100_v0 Require Import Rsqrt.
From Kcert.Analyses.numerics Require Import WgmmaRnaGroupNormArithmetic HopperVectorGroupNormArithmetic.
Open Scope R_scope.

Record hgn_schedule := {
  hgn_column : nat -> nat -> nat -> nat;
  hgn_tree : nat -> wgrn_reduction;
  hgn_owner : nat -> nat;
  hgn_sum_cover : forall values lane,
    wgrn_reduction_real (fun l p=>values (hgn_column l p 0)+values (hgn_column l p 1))
      (hgn_tree lane)=policy_sum 64 values
}.

Definition hgn_quad_schedule : hgn_schedule.
Proof.
  refine {|hgn_column:=wgrn_group_index; hgn_tree:=fun lane=>wgrn_quad_tree (lane mod 4);
    hgn_owner:=fun column=>((column mod 8)/2)%nat|}.
  intros;apply wgrn_quad_real_channel_sum,Nat.mod_upper_bound;lia.
Defined.

Definition hgn_vector_schedule : hgn_schedule.
Proof.
  refine {|hgn_column:=hvg_pair_column; hgn_tree:=fun lane=>hvg_butterfly_tree 4 (lane mod 16);
    hgn_owner:=fun column=>(column/4)%nat|}.
  intros;apply hvg_group_exact_real_sum,Nat.mod_upper_bound;lia.
Defined.

Definition hgn_pair_inputs schedule (words:nat->Z) lane pair :=
  (words (hgn_column schedule lane pair 0),words (hgn_column schedule lane pair 1)).
Definition hgn_pair_ideal schedule (values:nat->R) lane pair :=
  values (hgn_column schedule lane pair 0)+values (hgn_column schedule lane pair 1).
Definition hgn_add_pair schedule words lane pair :=
  let '(x,y):=hgn_pair_inputs schedule words lane pair in policy_add x y.
Definition hgn_mean_sum schedule words lane :=
  wgrn_reduction_word (hgn_add_pair schedule words) (hgn_tree schedule lane).
Definition hgn_mean schedule words lane :=
  policy_multiply (hgn_mean_sum schedule words lane) wgrn_center_scale.
Definition hgn_center schedule words lane column :=
  policy_subtract (words column) (hgn_mean schedule words lane).
Definition hgn_sq_pair schedule words lane pair :=
  let x:=hgn_center schedule words lane (hgn_column schedule lane pair 0) in
  let y:=hgn_center schedule words lane (hgn_column schedule lane pair 1) in
  policy_fma y y (policy_multiply x x).
Definition hgn_square_sum schedule words lane :=
  wgrn_reduction_word (hgn_sq_pair schedule words) (hgn_tree schedule lane).
Definition hgn_shifted schedule words lane :=
  policy_fma (hgn_square_sum schedule words lane) wgrn_center_scale wgrn_epsilon.
Definition hgn_output schedule ops words lane column gain offset :=
  let z:=hgn_center schedule words lane column in
  let r:=wgrn_rsqrt ops (hgn_shifted schedule words lane) in
  policy_fma (policy_multiply z r) gain offset.

Definition hgn_pair_add_error (x y:Z) (ex ey:R) :=
  ex+ey+fp32_u*Rabs (fp32_word_real x+fp32_word_real y).

Lemma hgn_add_pair_bound : forall x y ideal_x ideal_y ex ey,
  policy_finite x -> policy_finite y ->
  Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow ->
  Rabs (fp32_word_real x-ideal_x)<=ex -> Rabs (fp32_word_real y-ideal_y)<=ey ->
  policy_finite (policy_add x y) /\
  Rabs (fp32_word_real (policy_add x y)-(ideal_x+ideal_y))<=hgn_pair_add_error x y ex ey.
Proof.
  intros x y i j ex ey X Y Room E1 E2.
  destruct (policy_add_relative x y X Y Room) as [F [_ Round]].
  split;[exact F|].
  unfold hgn_pair_add_error.
  set (a:=fp32_word_real x) in *;set (b:=fp32_word_real y) in *.
  set (r:=fp32_word_real (policy_add x y)) in *.
  replace (r-(i+j)) with ((r-(a+b))+((a-i)+(b-j))) by ring.
  pose proof (Rabs_triang (r-(a+b)) ((a-i)+(b-j))).
  pose proof (Rabs_triang (a-i) (b-j));lra.
Qed.

Definition hgn_room (v:R) := Rabs v<=policy_overflow.

Definition hgn_bound (word:Z) (limit:R) :=
  policy_finite word /\ Rabs (fp32_word_real word)<=limit.

Lemma hgn_bound_weaken : forall word a b,hgn_bound word a -> a<=b -> hgn_bound word b.
Proof. unfold hgn_bound;intros ? ? ? [? ?] ?;split;[assumption|lra]. Qed.

Lemma hgn_small_round : forall actual exact limit,
  1<=limit -> Rabs exact<=limit ->
  Rabs (actual-exact)<=fp32_u*Rabs exact+policy_tiny -> Rabs actual<=2*limit.
Proof.
  intros a x limit L X Round.
  replace a with ((a-x)+x) at 1 by ring.
  pose proof (Rabs_triang (a-x) x).
  rewrite fp32_u_value,policy_tiny_value in Round;lra.
Qed.

Lemma hgn_sum_room : forall x y a b,
  hgn_bound x a -> hgn_bound y b -> a+b<=policy_overflow ->
  hgn_room (fp32_word_real x+fp32_word_real y).
Proof.
  unfold hgn_bound,hgn_room;intros x y a b [_ A] [_ B] F.
  pose proof (Rabs_triang (fp32_word_real x) (fp32_word_real y));lra.
Qed.

Lemma hgn_add_bounded : forall x y a b,
  hgn_bound x a -> hgn_bound y b -> 1<=a+b<=policy_overflow ->
  hgn_bound (policy_add x y) (2*(a+b)).
Proof.
  intros x y a b X Y Bounds.
  assert (Room:hgn_room (fp32_word_real x+fp32_word_real y)) by
    (apply (hgn_sum_room _ _ a b X Y);lra).
  destruct (policy_add_relative _ _ (proj1 X) (proj1 Y) Room) as [F [_ Error]].
  split;[exact F|].
  apply (hgn_small_round _ (fp32_word_real x+fp32_word_real y));[lra| |
    pose proof policy_constants_positive;lra].
  destruct X,Y;pose proof (Rabs_triang (fp32_word_real x) (fp32_word_real y));lra.
Qed.

Fixpoint hgn_depth tree :=
  match tree with
  | WgrnZero | WgrnPair _ _=>O
  | WgrnJoin a b=>S (Nat.max (hgn_depth a) (hgn_depth b))
  end.

Lemma hgn_pow_four_ge_one : forall n,1<=4^n.
Proof. induction n;cbn;lra. Qed.

Lemma hgn_tree_bound : forall tree words limit depth,
  (hgn_depth tree<=depth)%nat ->
  (forall l p,hgn_bound (words l p) limit) ->
  1<=limit -> limit*4^depth<=policy_overflow ->
  wgrn_reduction_room words tree /\ hgn_bound (wgrn_reduction_word words tree) (limit*4^depth).
Proof.
  induction tree as [|l p|a IHa b IHb];intros words limit depth H Leaf Limit Room;cbn in H.
  - split;[exact I|].
    destruct policy_zero_finite as [Finite Value];split;[exact Finite|].
    change (Rabs (fp32_word_real 0%Z)<=limit*4^depth).
    rewrite Value,Rabs_R0.
    pose proof (hgn_pow_four_ge_one depth);nra.
  - split;[exact (proj1 (Leaf l p))|].
    apply (hgn_bound_weaken _ limit);[apply Leaf|].
    rewrite <- (Rmult_1_r limit) at 1.
    apply Rmult_le_compat_l;[lra|apply hgn_pow_four_ge_one].
  - destruct depth as [|d];[lia|].
    pose proof (hgn_pow_four_ge_one d) as Growth.
    assert (G:1<=limit*4^d) by nra.
    cbn [pow] in Room.
    destruct (IHa words limit d ltac:(lia) Leaf Limit ltac:(nra)) as [RA A].
    destruct (IHb words limit d ltac:(lia) Leaf Limit ltac:(nra)) as [RB B].
    cbn [wgrn_reduction_room wgrn_reduction_word pow].
    split.
    + split;[exact RA|split;[exact RB|eapply hgn_sum_room;[exact A|exact B|nra]]].
    + replace (limit*(4*4^d)) with (2*(limit*4^d+limit*4^d)) by ring.
      apply hgn_add_bounded;[exact A|exact B|nra].
Qed.

Definition hgn_mean_leaf_error schedule words (error:nat->R) lane pair :=
  let i:=hgn_column schedule lane pair 0 in
  let j:=hgn_column schedule lane pair 1 in
  hgn_pair_add_error (words i) (words j) (error i) (error j).

Definition hgn_scale_error sum offset accumulated :=
  fp32_u*Rabs (sum/64+offset)+policy_tiny+accumulated/64.
Definition hgn_mean_error schedule words errors lane :=
  hgn_scale_error (fp32_word_real (hgn_mean_sum schedule words lane)) 0
    (wgrn_reduction_budget (hgn_add_pair schedule words)
      (hgn_mean_leaf_error schedule words errors) (hgn_tree schedule lane)).

Definition hgn_center_error schedule words errors lane column :=
  fp32_u*Rabs (fp32_word_real (words column)-fp32_word_real (hgn_mean schedule words lane))+
    errors column+hgn_mean_error schedule words errors lane.

Definition hgn_square_leaf_error schedule words values errors lane pair :=
  let i:=hgn_column schedule lane pair 0 in
  let j:=hgn_column schedule lane pair 1 in
  let x:=hgn_center schedule words lane i in
  let y:=hgn_center schedule words lane j in
  let a:=fp32_word_real x in let b:=fp32_word_real y in
  fp32_u*Rabs (b*b+fp32_word_real (policy_multiply x x))+policy_tiny+
  fp32_u*Rabs (a*a)+policy_tiny+
  Rabs (a+wgrn_ideal_center values i)*hgn_center_error schedule words errors lane i+
  Rabs (b+wgrn_ideal_center values j)*hgn_center_error schedule words errors lane j.

Definition hgn_variance_error schedule words values errors lane :=
  hgn_scale_error (fp32_word_real (hgn_square_sum schedule words lane)) (fp32_word_real wgrn_epsilon)
    (wgrn_reduction_budget (hgn_sq_pair schedule words)
      (hgn_square_leaf_error schedule words values errors) (hgn_tree schedule lane)).

Definition hgn_value_room schedule words :=
  forall l p,let '(x,y):=hgn_pair_inputs schedule words l p in
    hgn_room (fp32_word_real x+fp32_word_real y).
Definition hgn_center_room schedule (words:nat->Z) :=
  forall l j,hgn_room (fp32_word_real (words j)-fp32_word_real (hgn_mean schedule words l)).
Definition hgn_square_room schedule words :=
  forall l p,
  let x:=hgn_center schedule words l (hgn_column schedule l p 0) in
  let y:=hgn_center schedule words l (hgn_column schedule l p 1) in
  let a:=fp32_word_real x in let b:=fp32_word_real y in
  hgn_room (a*a) /\ hgn_room (b*b+fp32_word_real (policy_multiply x x)).

Lemma hgn_mean_bound : forall schedule words exact errors,
  (forall j,policy_finite (words j) /\ Rabs (fp32_word_real (words j)-exact j)<=errors j) ->
  hgn_value_room schedule words ->
  forall lane,wgrn_reduction_room (hgn_add_pair schedule words) (hgn_tree schedule lane) ->
  hgn_room (fp32_word_real (hgn_mean_sum schedule words lane)/64) ->
  policy_finite (hgn_mean schedule words lane) /\
  Rabs (fp32_word_real (hgn_mean schedule words lane)-policy_mean 64 exact)<=hgn_mean_error schedule words errors lane.
Proof.
  intros S W V E Prefix PairRoom lane TreeRoom ScaleRoom.
  assert (Leaf:forall l p,Rabs (fp32_word_real (hgn_add_pair S W l p)-hgn_pair_ideal S V l p)
    <=hgn_mean_leaf_error S W E l p).
  { intros l p;unfold hgn_add_pair,hgn_pair_inputs,hgn_pair_ideal,hgn_mean_leaf_error.
    specialize (PairRoom l p);cbn in PairRoom.
    apply (proj2 (hgn_add_pair_bound _ _ _ _ _ _ (proj1 (Prefix _)) (proj1 (Prefix _)) PairRoom
      (proj2 (Prefix _)) (proj2 (Prefix _)))). }
  destruct (wgrn_reduction_error _ _ _ _ TreeRoom Leaf) as [Finite Sum].
  fold (hgn_mean_sum S W lane) in Sum.
  unfold hgn_pair_ideal in Sum;rewrite hgn_sum_cover in Sum.
  destruct wgrn_center_scale_valid as [FV Vscale].
  set (s:=hgn_mean_sum S W lane) in *.
  assert (Factor:fp32_word_real s*fp32_word_real wgrn_center_scale=fp32_word_real s/64)
    by (rewrite Vscale;unfold Rdiv;ring).
  destruct (policy_multiply_error s wgrn_center_scale Finite FV ltac:(rewrite Factor;exact ScaleRoom))
    as [F [_ Round]].
  rewrite Factor in Round.
  unfold hgn_mean,hgn_mean_error,hgn_scale_error,policy_mean;fold s.
  split;[exact F|].
  replace (INR 64) with (64:R) by (cbn;ring).
  pose proof (wgrn_scaled_reduction_error _ _
    (fp32_word_real (policy_multiply s wgrn_center_scale)) 0 _
    (fp32_u*Rabs (fp32_word_real s/64)+policy_tiny) Sum) as H.
  rewrite !Rplus_0_r in H;rewrite Rplus_0_r;apply H,Round.
Qed.

Lemma hgn_center_bound : forall schedule words exact errors lane column,
  policy_finite (words column) ->
  Rabs (fp32_word_real (words column)-exact column)<=errors column ->
  policy_finite (hgn_mean schedule words lane) ->
  Rabs (fp32_word_real (hgn_mean schedule words lane)-policy_mean 64 exact)<=hgn_mean_error schedule words errors lane ->
  hgn_room (fp32_word_real (words column)-fp32_word_real (hgn_mean schedule words lane)) ->
  policy_finite (hgn_center schedule words lane column) /\
  Rabs (fp32_word_real (hgn_center schedule words lane column)-wgrn_ideal_center exact column)
    <=hgn_center_error schedule words errors lane column.
Proof.
  intros S W V E l j F X M A H.
  destruct (policy_subtract_relative _ _ F M H) as [Finite [_ Round]].
  split;[exact Finite|].
  unfold wgrn_ideal_center,hgn_center_error.
  exact (wgrn_center_error _ _ _ _ _ _ _ _ Round X A).
Qed.

Lemma hgn_variance_bound : forall schedule words exact errors,
  (forall l j,policy_finite (hgn_center schedule words l j) /\
    Rabs (fp32_word_real (hgn_center schedule words l j)-wgrn_ideal_center exact j)
      <=hgn_center_error schedule words errors l j) ->
  hgn_square_room schedule words ->
  forall lane,wgrn_reduction_room (hgn_sq_pair schedule words) (hgn_tree schedule lane) ->
  hgn_room (fp32_word_real (hgn_square_sum schedule words lane)/64+fp32_word_real wgrn_epsilon) ->
  policy_finite (hgn_shifted schedule words lane) /\
  Rabs (fp32_word_real (hgn_shifted schedule words lane)-(policy_variance 64 exact+fp32_word_real wgrn_epsilon))
    <=hgn_variance_error schedule words exact errors lane.
Proof.
  intros S W V E Center SquareRoom lane TreeRoom ScaleRoom.
  assert (Leaf:forall l p,Rabs (fp32_word_real (hgn_sq_pair S W l p)-hgn_pair_ideal S (wgrn_ideal_square V) l p)
    <=hgn_square_leaf_error S W V E l p).
  { intros l p;unfold hgn_sq_pair,hgn_pair_ideal,wgrn_ideal_square,hgn_square_leaf_error.
    specialize (SquareRoom l p) as [A B].
    apply (proj2 (wgrn_square_pair_error _ _ _ _ _ _ (proj1 (Center _ _)) (proj1 (Center _ _))
      A B (proj2 (Center _ _)) (proj2 (Center _ _)))). }
  destruct (wgrn_reduction_error _ _ _ _ TreeRoom Leaf) as [Finite Sum].
  fold (hgn_square_sum S W lane) in Sum.
  unfold hgn_pair_ideal in Sum;rewrite hgn_sum_cover in Sum.
  destruct wgrn_center_scale_valid as [Scale SV];destruct wgrn_epsilon_valid as [Eps EV].
  set (s:=hgn_square_sum S W lane) in *.
  assert (Factor:fp32_word_real s*fp32_word_real wgrn_center_scale=fp32_word_real s/64)
    by (rewrite SV;unfold Rdiv;ring).
  destruct (policy_fma_error s wgrn_center_scale wgrn_epsilon Finite Scale Eps
    ltac:(rewrite Factor;exact ScaleRoom)) as [F [_ Round]].
  rewrite Factor in Round.
  unfold hgn_shifted,hgn_variance_error,hgn_scale_error,policy_variance;fold s.
  split;[exact F|].
  replace (INR 64) with (64:R) by (cbn;ring).
  apply (wgrn_scaled_reduction_error _ _ _ _ _ _ Sum Round).
Qed.

Lemma hgn_product_limit : forall x y a b,
  Rabs x<=a -> Rabs y<=b -> Rabs (x*y)<=a*b.
Proof.
  intros x y a b X Y;rewrite Rabs_mult.
  apply Rmult_le_compat;pose proof (Rabs_pos x);pose proof (Rabs_pos y);lra.
Qed.

Lemma hgn_multiply_bounded : forall x y a b limit,
  hgn_bound x a -> hgn_bound y b -> a*b<=limit -> 1<=limit<=policy_overflow ->
  hgn_bound (policy_multiply x y) (2*limit).
Proof.
  intros x y a b limit [X A] [Y B] Upper Limits.
  pose proof (hgn_product_limit _ _ _ _ A B) as Product.
  destruct (policy_multiply_error x y X Y ltac:(lra)) as [F [_ Error]].
  split;[exact F|eapply hgn_small_round;[lra| |exact Error];lra].
Qed.

Lemma hgn_fma_bounded : forall x y z a b c limit,
  hgn_bound x a -> hgn_bound y b -> hgn_bound z c ->
  a*b+c<=limit -> 1<=limit<=policy_overflow ->
  hgn_bound (policy_fma x y z) (2*limit).
Proof.
  intros x y z a b c limit [X A] [Y B] [Z C] Upper Limits.
  pose proof (hgn_product_limit _ _ _ _ A B) as Product.
  pose proof (Rabs_triang (fp32_word_real x*fp32_word_real y) (fp32_word_real z)).
  destruct (policy_fma_error x y z X Y Z ltac:(lra)) as [F [_ Error]].
  split;[exact F|eapply hgn_small_round;[lra| |exact Error];lra].
Qed.

Lemma hgn_subtract_limit : forall x y a b,
  hgn_bound x a -> hgn_bound y b -> Rabs (fp32_word_real x-fp32_word_real y)<=a+b.
Proof.
  intros x y a b [_ X] [_ Y].
  pose proof (Rabs_triang (fp32_word_real x) (-fp32_word_real y)) as Diff.
  rewrite Rabs_Ropp in Diff;unfold Rminus;lra.
Qed.

Lemma hgn_subtract_bounded : forall x y a b limit,
  hgn_bound x a -> hgn_bound y b -> a+b<=limit -> 1<=limit<=policy_overflow ->
  hgn_bound (policy_subtract x y) (2*limit).
Proof.
  intros x y a b limit X Y Upper Limits.
  pose proof (hgn_subtract_limit _ _ _ _ X Y) as Diff.
  destruct (policy_subtract_relative x y (proj1 X) (proj1 Y) ltac:(lra)) as [F [_ Error]].
  split;[exact F|].
  apply (hgn_small_round _ (fp32_word_real x-fp32_word_real y));try lra.
  pose proof policy_constants_positive;lra.
Qed.

Lemma hgn_scale_bounded : hgn_bound wgrn_center_scale (1/64).
Proof.
  destruct wgrn_center_scale_valid as [F V];split;[exact F|rewrite V,Rabs_pos_eq;lra].
Qed.

Lemma hgn_epsilon_bounded : hgn_bound wgrn_epsilon 1.
Proof.
  destruct wgrn_epsilon_valid as [F P];split;[exact F|].
  unfold wgrn_epsilon;rewrite Rabs_pos_eq by exact (Rlt_le _ _ P).
  rewrite <- (proj2 policy_one_finite).
  apply fp32_positive_real_nondecreasing;unfold policy_one;lia.
Qed.

Lemma hgn_quad_depth : forall l,(hgn_depth (hgn_tree hgn_quad_schedule l)<=10)%nat.
Proof. intros;change (10<=10)%nat;lia. Qed.

Lemma hgn_vector_depth : forall l,(hgn_depth (hgn_tree hgn_vector_schedule l)<=10)%nat.
Proof. intros;change (5<=10)%nat;lia. Qed.

Fixpoint hgn_pair_count tree :=
  match tree with
  | WgrnZero=>O
  | WgrnPair _ _=>1%nat
  | WgrnJoin a b=>(hgn_pair_count a+hgn_pair_count b)%nat
  end.

Fixpoint hgn_join_count tree :=
  match tree with
  | WgrnZero | WgrnPair _ _=>O
  | WgrnJoin a b=>S (hgn_join_count a+hgn_join_count b)
  end.

Lemma hgn_quad_tree_counts : forall l,
  hgn_pair_count (hgn_tree hgn_quad_schedule l)=32%nat /\
  hgn_join_count (hgn_tree hgn_quad_schedule l)=35%nat.
Proof. split;reflexivity. Qed.

Lemma hgn_vector_tree_counts : forall l,
  hgn_pair_count (hgn_tree hgn_vector_schedule l)=32%nat /\
  hgn_join_count (hgn_tree hgn_vector_schedule l)=31%nat.
Proof. split;reflexivity. Qed.

Lemma hgn_mean_headroom : forall S W,
  (forall l,(hgn_depth (hgn_tree S l)<=10)%nat) ->
  (forall j,hgn_bound (W j) 16) ->
  hgn_value_room S W /\ forall l,
    wgrn_reduction_room (hgn_add_pair S W) (hgn_tree S l) /\
    hgn_room (fp32_word_real (hgn_mean_sum S W l)/64) /\
    hgn_bound (hgn_mean S W l) 2097152.
Proof.
  intros S W Depth WBound;split.
  - intros l p;unfold hgn_pair_inputs.
    apply (hgn_sum_room _ _ 16 16);try apply WBound;unfold policy_overflow;lra.
  - intros l.
    assert (Leaves:forall k p,hgn_bound (hgn_add_pair S W k p) 64).
    { intros k p;unfold hgn_add_pair,hgn_pair_inputs.
      replace 64 with (2*(16+16)) by ring.
      apply hgn_add_bounded;try apply WBound;unfold policy_overflow;lra. }
    destruct (hgn_tree_bound (hgn_tree S l) (hgn_add_pair S W) 64 10 (Depth l) Leaves ltac:(lra)
      ltac:(cbn [pow];unfold policy_overflow;lra)) as [Tree Sum].
    change (hgn_bound (hgn_mean_sum S W l) (64*4^10)) in Sum.
    split;[exact Tree|split].
    + unfold hgn_room,Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/64)) by lra.
      destruct Sum as [_ B];cbn [pow] in B;unfold policy_overflow;nra.
    + unfold hgn_mean.
      replace 2097152 with (2*1048576) by ring.
      apply (hgn_multiply_bounded _ _ (64*4^10) (1/64));try assumption;try exact hgn_scale_bounded;
        cbn [pow];unfold policy_overflow;lra.
Qed.

Lemma hgn_center_headroom : forall S W,
  (forall j,hgn_bound (W j) 16) ->
  (forall l,hgn_bound (hgn_mean S W l) 2097152) ->
  hgn_center_room S W /\ forall l j,hgn_bound (hgn_center S W l j) 8388608.
Proof.
  intros S W Words Means;split.
  - intros l j;unfold hgn_room.
    pose proof (hgn_subtract_limit _ _ _ _ (Words j) (Means l));unfold policy_overflow;lra.
  - intros l j;unfold hgn_center.
    replace 8388608 with (2*4194304) by ring.
    apply (hgn_subtract_bounded _ _ 16 2097152);try (apply Words || apply Means);
      unfold policy_overflow;lra.
Qed.

Lemma hgn_square_headroom : forall S W,
  (forall l,(hgn_depth (hgn_tree S l)<=10)%nat) ->
  (forall l j,hgn_bound (hgn_center S W l j) 8388608) ->
  hgn_square_room S W /\ forall l,
    wgrn_reduction_room (hgn_sq_pair S W) (hgn_tree S l) /\
    hgn_room (fp32_word_real (hgn_square_sum S W l)/64+fp32_word_real wgrn_epsilon).
Proof.
  intros S W Depth Center.
  assert (Square:forall l j,hgn_bound (policy_multiply (hgn_center S W l j) (hgn_center S W l j))
    140737488355328).
  { intros l j;replace 140737488355328 with (2*70368744177664) by ring.
    apply (hgn_multiply_bounded _ _ 8388608 8388608);try apply Center;unfold policy_overflow;lra. }
  split.
  - intros l p x y a b;split;unfold hgn_room.
    + pose proof (hgn_product_limit _ _ _ _ (proj2 (Center l (hgn_column S l p 0)))
        (proj2 (Center l (hgn_column S l p 0)))) as H.
      unfold a,x;unfold policy_overflow;lra.
    + pose proof (hgn_product_limit _ _ _ _ (proj2 (Center l (hgn_column S l p 1)))
        (proj2 (Center l (hgn_column S l p 1)))) as H.
      pose proof (proj2 (Square l (hgn_column S l p 0))) as X.
      pose proof (Rabs_triang (b*b) (fp32_word_real (policy_multiply x x))) as Sep.
      unfold b,y,x in *;unfold policy_overflow;lra.
  - intros l.
    assert (Leaf:forall k p,hgn_bound (hgn_sq_pair S W k p) 562949953421312).
    { intros k p;unfold hgn_sq_pair.
      replace 562949953421312 with (2*281474976710656) by ring.
      apply (hgn_fma_bounded _ _ _ 8388608 8388608 140737488355328);
        try (apply Center || apply Square);unfold policy_overflow;lra. }
    destruct (hgn_tree_bound (hgn_tree S l) (hgn_sq_pair S W) 562949953421312 10
      (Depth l) Leaf ltac:(lra) ltac:(cbn [pow];unfold policy_overflow;lra)) as [T B].
    split;[exact T|].
    change (hgn_bound (hgn_square_sum S W l) (562949953421312*4^10)) in B.
    unfold hgn_room;pose proof (proj2 hgn_epsilon_bounded).
    pose proof (Rabs_triang (fp32_word_real (hgn_square_sum S W l)/64) (fp32_word_real wgrn_epsilon)) as Exact.
    unfold Rdiv in Exact;rewrite Rabs_mult,(Rabs_pos_eq (/64)) in Exact by lra.
    pose proof (proj2 B) as Abs;cbn [pow] in Abs;unfold policy_overflow;nra.
Qed.

Definition hgn_output_budget S ops W V E lane column gain offset :=
  let z:=hgn_center S W lane column in
  let shifted:=hgn_shifted S W lane in
  let inverse:=wgrn_rsqrt ops shifted in
  wgrn_affine_local_budget z inverse gain offset+
  Rabs (fp32_word_real gain)*
    wgrn_normalizer_budget (fp32_word_real z) (wgrn_ideal_center V column)
      (fp32_word_real shifted) (policy_variance 64 V+fp32_word_real wgrn_epsilon)
      (hgn_center_error S W E lane column) (hgn_variance_error S W V E lane).

Theorem hgn_source_prefix_group_bound : forall S ops W V E lane j gain offset,
  (forall l,(hgn_depth (hgn_tree S l)<=10)%nat) ->
  (forall i,hgn_bound (W i) 16 /\ Rabs (fp32_word_real (W i)-V i)<=E i) ->
  hgn_bound gain 8 -> hgn_bound offset 8 ->
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  h100_rsqrt_fp32_normal (hgn_shifted S W lane) ->
  hgn_bound (wgrn_rsqrt ops (hgn_shifted S W lane)) 8 ->
  policy_finite (hgn_output S ops W lane j gain offset) /\
  Rabs (fp32_word_real (hgn_output S ops W lane j gain offset)-
    (wgrn_ideal_center V j/sqrt (policy_variance 64 V+fp32_word_real wgrn_epsilon)*fp32_word_real gain+
      fp32_word_real offset))<=hgn_output_budget S ops W V E lane j gain offset.
Proof.
  intros S ops W V E lane j gain offset Depth Prefix Gain Offset Native Range Inverse.
  assert (Words:forall i,hgn_bound (W i) 16) by (intros;apply Prefix).
  destruct (hgn_mean_headroom S W Depth Words) as [PairRoom Means].
  destruct (hgn_center_headroom S W Words (fun l=>proj2 (proj2 (Means l)))) as [CRoom CRanges].
  destruct (hgn_square_headroom S W Depth CRanges) as [SquareRoom Squares].
  assert (Centers:forall l i,policy_finite (hgn_center S W l i) /\
    Rabs (fp32_word_real (hgn_center S W l i)-wgrn_ideal_center V i)<=hgn_center_error S W E l i).
  { intros l i.
    destruct (Means l) as [Tree [Scale _]].
    destruct (hgn_mean_bound S W V E (fun i=>conj (proj1 (Words i)) (proj2 (Prefix i))) PairRoom l Tree Scale)
      as [Mean ME].
    apply hgn_center_bound;try assumption;[apply Words|apply Prefix|apply CRoom]. }
  destruct (Squares lane) as [SquareTree SquareScale].
  destruct (hgn_variance_bound S W V E Centers SquareRoom lane SquareTree SquareScale) as [_ Variance].
  destruct (hopper_rsqrt_permitted_error _ _ (Native _ _ Range eq_refl)) as [Shifted [_ Rel]].
  destruct (Centers lane j) as [CF CE].
  set (z:=hgn_center S W lane j) in *;set (r:=wgrn_rsqrt ops (hgn_shifted S W lane)) in *.
  pose proof (hgn_product_limit _ _ _ _ (proj2 (CRanges lane j)) (proj2 Inverse)) as Product.
  fold z r in Product.
  assert (NRoom:Rabs (fp32_word_real z*fp32_word_real r)<=policy_overflow) by (unfold policy_overflow;lra).
  assert (ProductBound:hgn_bound (policy_multiply z r) 134217728).
  { replace 134217728 with (2*67108864) by ring.
    apply (hgn_multiply_bounded _ _ 8388608 8);try assumption;[apply CRanges|unfold policy_overflow;lra|
      unfold policy_overflow;lra]. }
  pose proof (hgn_product_limit _ _ _ _ (proj2 ProductBound) (proj2 Gain)) as Scaled.
  pose proof (Rabs_triang (fp32_word_real (policy_multiply z r)*fp32_word_real gain) (fp32_word_real offset)).
  assert (ARoom:Rabs (fp32_word_real (policy_multiply z r)*fp32_word_real gain+fp32_word_real offset)
    <=policy_overflow) by (pose proof (proj2 Offset);unfold policy_overflow;lra).
  assert (IdealPositive:0<policy_variance 64 V+fp32_word_real wgrn_epsilon).
  { pose proof (policy_variance_nonneg 64 V ltac:(lia));pose proof (proj2 wgrn_epsilon_valid);lra. }
  apply (wgrn_affine_with_normalizer_budget z r gain offset
    (wgrn_ideal_center V j/sqrt (policy_variance 64 V+fp32_word_real wgrn_epsilon))
    (wgrn_normalizer_budget (fp32_word_real z) (wgrn_ideal_center V j)
      (fp32_word_real (hgn_shifted S W lane)) (policy_variance 64 V+fp32_word_real wgrn_epsilon)
      (hgn_center_error S W E lane j) (hgn_variance_error S W V E lane)));
    try solve [assumption|apply Inverse|apply Gain|apply Offset].
  apply wgrn_normalizer_error;assumption.
Qed.

Lemma hgn_quad_mean_word : forall W l,(l<4)%nat -> hgn_mean hgn_quad_schedule W l=wgrn_mean W l.
Proof.
  intros W l L;unfold hgn_mean,hgn_mean_sum,wgrn_mean.
  change (hgn_tree hgn_quad_schedule l) with (wgrn_quad_tree (l mod 4)).
  rewrite Nat.mod_small,wgrn_quad_tree_word by exact L;reflexivity.
Qed.

Lemma hgn_lane_tree_words_eq : forall values other l n,
  (forall p,(p<n)%nat -> values l p=other l p) ->
  wgrn_reduction_word values (wgrn_lane_tree l n)=wgrn_reduction_word other (wgrn_lane_tree l n).
Proof.
  intros values other l n;induction n;intros E;cbn;[reflexivity|].
  rewrite IHn by (intros;apply E;lia).
  rewrite (E n) by lia;reflexivity.
Qed.

Lemma hgn_quad_shifted_word : forall W l,(l<4)%nat ->
  hgn_shifted hgn_quad_schedule W l=wgrn_variance_plus_epsilon W l.
Proof.
  intros W l L.
  unfold hgn_shifted,hgn_square_sum,wgrn_variance_plus_epsilon.
  change (hgn_tree hgn_quad_schedule l) with (wgrn_quad_tree (l mod 4)).
  rewrite Nat.mod_small by exact L.
  change (policy_fma (wgrn_reduction_word (hgn_sq_pair hgn_quad_schedule W) (wgrn_quad_tree l))
    wgrn_center_scale wgrn_epsilon=
    policy_fma (wgrn_butterfly_sum (fun lane=>wgrn_lane_pairs (wgrn_square_pair W lane)) l)
      wgrn_center_scale wgrn_epsilon).
  rewrite <-(wgrn_quad_tree_word (wgrn_square_pair W) l).
  assert (Lane:forall lane,(lane<4)%nat -> forall p,
    hgn_sq_pair hgn_quad_schedule W lane p=wgrn_square_pair W lane p).
  { intros lane Lane p;unfold hgn_sq_pair,hgn_center,wgrn_square_pair,wgrn_centered.
    rewrite hgn_quad_mean_word by exact Lane;reflexivity. }
  assert (Leaf:forall lane,(lane<4)%nat ->
    wgrn_reduction_word (hgn_sq_pair hgn_quad_schedule W) (wgrn_lane_tree lane 8)=
    wgrn_reduction_word (wgrn_square_pair W) (wgrn_lane_tree lane 8)).
  { intros;apply hgn_lane_tree_words_eq;intros;apply Lane;assumption. }
  assert (Intra:forall a d,(a<4)%nat -> (d<4)%nat -> (Nat.lxor a d<4)%nat).
  { intros a d A D;destruct a as [|[|[|[|a]]]];try lia;
      destruct d as [|[|[|[|d]]]];try lia;compute;lia. }
  unfold wgrn_quad_tree;cbn [wgrn_reduction_word].
  rewrite (Leaf l L),(Leaf (Nat.lxor l 1)),(Leaf (Nat.lxor l 2)),(Leaf (Nat.lxor (Nat.lxor l 2) 1));
    try reflexivity;repeat (apply Intra);lia.
Qed.

Lemma hgn_quad_output_word : forall ops W l j gain offset,(l<4)%nat ->
  hgn_output hgn_quad_schedule ops W l j gain offset=wgrn_group_output ops W l j gain offset.
Proof.
  intros;unfold hgn_output,wgrn_group_output,hgn_center,wgrn_centered.
  rewrite hgn_quad_shifted_word,hgn_quad_mean_word by assumption;reflexivity.
Qed.

Fixpoint hgn_vector_bfly_word (value:nat->Z) depth lane :=
  match depth with
  | O=>value lane
  | S prev=>policy_add (hgn_vector_bfly_word value prev lane)
      (hgn_vector_bfly_word value prev (Nat.lxor lane (2^(3-prev))%nat))
  end.

Lemma hgn_vector_bfly_word_at : forall values depth lane,
  wgrn_reduction_word values (hvg_butterfly_tree depth lane)=
  hgn_vector_bfly_word (fun l=>policy_add (values l 0%nat) (values l 1%nat)) depth lane.
Proof.
  intros values depth;induction depth;intros lane;cbn [hvg_butterfly_tree hgn_vector_bfly_word
    hvg_lane_pair_tree wgrn_reduction_word];[reflexivity|now rewrite !IHdepth].
Qed.

Lemma hgn_vector_bfly_congr : forall f g depth lane,
  (forall l,f l=g l) ->
  hgn_vector_bfly_word f depth lane=hgn_vector_bfly_word g depth lane.
Proof.
  intros f g depth;induction depth;intros;cbn;[auto|now rewrite !IHdepth].
Qed.

Theorem hgn_vector_word_order : forall W l,(l<16)%nat ->
  hgn_mean_sum hgn_vector_schedule W l=
    hgn_vector_bfly_word (fun k=>policy_add
      (policy_add (W (4*k)%nat) (W (4*k+1)%nat))
      (policy_add (W (4*k+2)%nat) (W (4*k+3)%nat))) 4 l /\
  hgn_square_sum hgn_vector_schedule W l=
    hgn_vector_bfly_word (fun k=>policy_add
      (hgn_sq_pair hgn_vector_schedule W k 0) (hgn_sq_pair hgn_vector_schedule W k 1)) 4 l.
Proof.
  intros W l L;unfold hgn_mean_sum,hgn_square_sum.
  change (hgn_tree hgn_vector_schedule l) with (hvg_butterfly_tree 4 (l mod 16)).
  rewrite Nat.mod_small by exact L;rewrite !hgn_vector_bfly_word_at.
  split;[|reflexivity].
  apply hgn_vector_bfly_congr;intros k.
  unfold hgn_add_pair,hgn_pair_inputs;cbn [hgn_column hgn_vector_schedule].
  unfold hvg_pair_column.
  replace (4*k+2*0+0)%nat with (4*k)%nat by lia.
  replace (4*k+2*0+1)%nat with (4*k+1)%nat by lia.
  replace (4*k+2*1+0)%nat with (4*k+2)%nat by lia.
  replace (4*k+2*1+1)%nat with (4*k+3)%nat by lia.
  reflexivity.
Qed.
