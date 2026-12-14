(** * Depth collapse of a transposed convolution followed by a depth mean (#1636).

    [ConvTranspose3d] followed by [mean(dim=D)] is a linear map of the input,
    so the depth mean can be pushed through the convolution.  This file proves
    the real identity for arbitrary shapes and every per-axis stride, padding,
    dilation and output depth (output padding only changes the output depth
    [O]):

    - [ct_depth_sum]: summing one depth tap over the [O] output depths gives
      the [ct_plane] of that tap: the sum of the input planes whose output
      depth lands inside [0, O);
    - [ct_collapse_mean]: the depth mean of the 3-D transposed convolution is
      the bias plus a 2-D transposed convolution over [IC * KD] channels, with
      input channel [c * KD + kd] the plane of tap [kd] of input channel [c]
      and weight [w c kd], divided by [O];
    - [ct_collapse_mean_no_crop]: when no tap is cropped
      ([ct_no_crop_b]: zero depth padding and every input depth reaches an
      output depth, which holds for every PyTorch output size with zero depth
      padding), every plane is the full depth sum, so the mean is the bias
      plus a 2-D transposed convolution over [IC] channels of the depth-summed
      input and the tap-summed weights, divided by [O].  This is the
      [W2d = sum_kd W3d / D] rewrite of #1636.

    The FP32 bound of the collapsed computation is in [DepthCollapseFp32]. *)
From Stdlib Require Import Reals.Reals Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Kcert.Spec.numerics Require Import PolicySums.
Open Scope R_scope.

(** ** 1. Transposed-convolution axes and taps *)

(** One spatial axis of a transposed convolution: input extent, stride,
    padding and dilation. *)
Record ct_axis := {
  ax_in : nat;
  ax_stride : nat;
  ax_pad : nat;
  ax_dil : nat
}.

(** The output coordinate reached by input [i] through tap [k], before the
    padding is removed: [o + pad = i * stride + k * dil]. *)
Definition ct_reach (a:ct_axis) (k i:nat) : nat := (i*ax_stride a+k*ax_dil a)%nat.

(** PyTorch's transposed convolution along one axis: output [o] receives
    input [i] through tap [k] exactly when [i * stride + k * dil = o + pad]. *)
Definition ct_tap (a:ct_axis) (k o:nat) (f:nat->R) : R :=
  policy_sum (ax_in a) (fun i=>if Nat.eqb (ct_reach a k i) (o+ax_pad a) then f i else 0).

(** The depth plane of tap [k]: the inputs whose output coordinate lands
    inside [0, O). *)
Definition ct_in_range (a:ct_axis) (O k i:nat) : bool :=
  ((ax_pad a <=? ct_reach a k i) && (ct_reach a k i <? O+ax_pad a))%nat.
Definition ct_plane (a:ct_axis) (O k:nat) (f:nat->R) : R :=
  policy_sum (ax_in a) (fun i=>if ct_in_range a O k i then f i else 0).

Ltac ct_bools :=
  repeat match goal with
  | |- context[(?x <=? ?y)%nat] => destruct (Nat.leb_spec x y)
  | |- context[(?x <? ?y)%nat] => destruct (Nat.ltb_spec x y)
  | |- context[Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y)
  end; cbn [andb orb negb].

Lemma policy_sum_zero : forall n,policy_sum n (fun _=>0)=0.
Proof. intros n;rewrite policy_sum_const;ring. Qed.

(** A single output coordinate [c] is hit by exactly one [o < O] iff it lies in
    [pad, O + pad). *)
Lemma ct_indicator_sum : forall O c p (v:R),
  policy_sum O (fun o=>if Nat.eqb c (o+p) then v else 0)=
  if ((p <=? c) && (c <? O+p))%nat then v else 0.
Proof.
  induction O as [|O IH];intros c p v;cbn [policy_sum].
  - ct_bools;try (exfalso;lia);reflexivity.
  - rewrite IH;ct_bools;try (exfalso;lia);ring.
Qed.

Theorem ct_depth_sum : forall a O k f,
  policy_sum O (fun o=>ct_tap a k o f)=ct_plane a O k f.
Proof.
  intros a O k f;unfold ct_tap,ct_plane.
  rewrite policy_sum_swap;apply policy_sum_ext;intros i _.
  apply ct_indicator_sum.
Qed.

(** Masked sums commute with each other. *)
Lemma masked_sum_swap : forall n m (b1:nat->bool) (b2:nat->bool) (F:nat->nat->R),
  policy_sum n (fun i=>if b1 i then policy_sum m (fun j=>if b2 j then F i j else 0) else 0)=
  policy_sum m (fun j=>if b2 j then policy_sum n (fun i=>if b1 i then F i j else 0) else 0).
Proof.
  intros n m b1 b2 F.
  transitivity (policy_sum n (fun i=>policy_sum m (fun j=>if b1 i then if b2 j then F i j else 0 else 0))).
  - apply policy_sum_ext;intros i _;destruct (b1 i);[reflexivity|symmetry;apply policy_sum_zero].
  - rewrite policy_sum_swap;apply policy_sum_ext;intros j _.
    destruct (b2 j);[apply policy_sum_ext;intros i _;destruct (b1 i);reflexivity|].
    transitivity (policy_sum n (fun _=>0));[apply policy_sum_ext;intros i _;destruct (b1 i);reflexivity|].
    apply policy_sum_zero.
Qed.

Lemma ct_plane_tap : forall ad O kd ah kh oh (F:nat->nat->R),
  ct_plane ad O kd (fun d=>ct_tap ah kh oh (fun h=>F d h))=
  ct_tap ah kh oh (fun h=>ct_plane ad O kd (fun d=>F d h)).
Proof. intros;unfold ct_plane,ct_tap;apply masked_sum_swap. Qed.

Lemma ct_tap_scale : forall a k o c f,ct_tap a k o (fun i=>c*f i)=c*ct_tap a k o f.
Proof.
  intros;unfold ct_tap;rewrite <-policy_sum_scale;apply policy_sum_ext;intros i _.
  destruct (Nat.eqb _ _);ring.
Qed.

Lemma ct_plane_ext : forall a O k f g,(forall i,(i<ax_in a)%nat -> f i=g i) ->
  ct_plane a O k f=ct_plane a O k g.
Proof.
  intros a O k f g Same;unfold ct_plane;apply policy_sum_ext;intros i I;rewrite Same by exact I;reflexivity.
Qed.

Lemma ct_tap_ext : forall a k o f g,(forall i,(i<ax_in a)%nat -> f i=g i) ->
  ct_tap a k o f=ct_tap a k o g.
Proof.
  intros a k o f g Same;unfold ct_tap;apply policy_sum_ext;intros i I;rewrite Same by exact I;reflexivity.
Qed.

(** ** 2. The models *)

(** One output channel of [ConvTranspose3d] (groups = 1) at output
    [(od, oh, ow)]: [w c kd kh kw] is that output channel's weight slice and
    [x c d h v] one batch of the input. *)
Definition ct3_output (IC KD KH KW:nat) (ad ah aw:ct_axis)
  (x:nat->nat->nat->nat->R) (w:nat->nat->nat->nat->R) (bias:R) (od oh ow:nat) : R :=
  bias+policy_sum IC (fun c=>policy_sum KD (fun kd=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
    w c kd kh kw*ct_tap ad kd od (fun d=>ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>x c d h v))))))).

(** [mean(dim=D)] of the [O] output depths. *)
Definition ct3_depth_mean IC KD KH KW ad ah aw x w bias (O oh ow:nat) : R :=
  policy_sum O (fun od=>ct3_output IC KD KH KW ad ah aw x w bias od oh ow)/INR O.

(** One output channel of [ConvTranspose2d] (groups = 1). *)
Definition ct2_output (IC KH KW:nat) (ah aw:ct_axis)
  (x:nat->nat->nat->R) (w:nat->nat->nat->R) (bias:R) (oh ow:nat) : R :=
  bias+policy_sum IC (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
    w c kh kw*ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>x c h v))))).

(** The collapsed operands: channel [c * KD + kd] of the 2-D problem. *)
Definition collapse_input KD ad O (x:nat->nat->nat->nat->R) : nat->nat->nat->R :=
  fun ch h v=>ct_plane ad O (ch mod KD) (fun d=>x (ch/KD)%nat d h v).
Definition collapse_weight KD (w:nat->nat->nat->nat->R) : nat->nat->nat->R :=
  fun ch kh kw=>w (ch/KD)%nat (ch mod KD) kh kw.

(** ** 3. The identity *)

Lemma ct3_depth_sum_unbiased : forall IC KD KH KW ad ah aw x w O oh ow,
  policy_sum O (fun od=>ct3_output IC KD KH KW ad ah aw x w 0 od oh ow)=
  policy_sum IC (fun c=>policy_sum KD (fun kd=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
    w c kd kh kw*ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>
      ct_plane ad O kd (fun d=>x c d h v))))))).
Proof.
  intros IC KD KH KW ad ah aw x w O oh ow;unfold ct3_output.
  transitivity (policy_sum O (fun od=>policy_sum IC (fun c=>policy_sum KD (fun kd=>policy_sum KH (fun kh=>
    policy_sum KW (fun kw=>w c kd kh kw*ct_tap ad kd od (fun d=>ct_tap ah kh oh (fun h=>
      ct_tap aw kw ow (fun v=>x c d h v)))))))));
   [apply policy_sum_ext;intros;ring|].
  rewrite policy_sum_swap;apply policy_sum_ext;intros c _.
  rewrite policy_sum_swap;apply policy_sum_ext;intros kd _.
  rewrite policy_sum_swap;apply policy_sum_ext;intros kh _.
  rewrite policy_sum_swap;apply policy_sum_ext;intros kw _.
  rewrite policy_sum_scale,ct_depth_sum;f_equal.
  rewrite ct_plane_tap;apply ct_tap_ext;intros h _.
  apply ct_plane_tap.
Qed.

Lemma ct3_depth_sum_bias : forall IC KD KH KW ad ah aw x w bias O oh ow,
  policy_sum O (fun od=>ct3_output IC KD KH KW ad ah aw x w bias od oh ow)=
  INR O*bias+policy_sum O (fun od=>ct3_output IC KD KH KW ad ah aw x w 0 od oh ow).
Proof.
  intros;unfold ct3_output;rewrite !policy_sum_plus,!policy_sum_const;ring.
Qed.

(** The depth mean as the bias plus a 2-D transposed convolution over the
    [IC * KD] collapsed channels, divided by [O]. *)
Theorem ct_collapse_mean : forall IC KD KH KW ad ah aw x w bias O oh ow,
  (0<O)%nat -> (0<KD)%nat ->
  ct3_depth_mean IC KD KH KW ad ah aw x w bias O oh ow=
  bias+ct2_output (IC*KD) KH KW ah aw (collapse_input KD ad O x) (collapse_weight KD w) 0 oh ow/INR O.
Proof.
  intros IC KD KH KW ad ah aw x w bias O oh ow O0 KD0;unfold ct3_depth_mean.
  rewrite ct3_depth_sum_bias,ct3_depth_sum_unbiased.
  assert (Flat:ct2_output (IC*KD) KH KW ah aw (collapse_input KD ad O x) (collapse_weight KD w) 0 oh ow=
    policy_sum IC (fun c=>policy_sum KD (fun kd=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
      w c kd kh kw*ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>
        ct_plane ad O kd (fun d=>x c d h v)))))))).
  { unfold ct2_output;rewrite Rplus_0_l,policy_sum_split.
    apply policy_sum_ext;intros c _;apply policy_sum_ext;intros kd Kd.
    unfold collapse_input,collapse_weight.
    assert (Q:((c*KD+kd)/KD=c)%nat) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
    assert (M:((c*KD+kd) mod KD=kd)%nat).
    { rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;lia. }
    rewrite Q,M;reflexivity. }
  rewrite Flat.
  assert (NZ:INR O<>0) by (apply not_0_INR;lia).
  field;exact NZ.
Qed.

(** ** 4. No cropped taps: the issue's [W2d = sum_kd W3d / D] form *)

Definition ct_covers (a:ct_axis) (O KD:nat) : Prop :=
  forall k i,(k<KD)%nat -> (i<ax_in a)%nat -> ct_in_range a O k i=true.

(** Zero depth padding and the last input depth through the last tap still
    inside the output: every tap reaches the output.  With zero padding,
    PyTorch's output depth [(n - 1) * s + dil * (KD - 1) + output_padding + 1]
    always satisfies this. *)
Definition ct_no_crop_b (a:ct_axis) (O KD:nat) : bool :=
  (Nat.eqb (ax_pad a) 0 && ((ax_in a-1)*ax_stride a+(KD-1)*ax_dil a <? O))%nat.

Lemma ct_no_crop_covers : forall a O KD,ct_no_crop_b a O KD=true -> ct_covers a O KD.
Proof.
  intros a O KD H k i K I;unfold ct_no_crop_b in H;apply andb_true_iff in H as [P L].
  apply Nat.eqb_eq in P;apply Nat.ltb_lt in L.
  unfold ct_in_range,ct_reach;rewrite P.
  assert (A:(i*ax_stride a<=(ax_in a-1)*ax_stride a)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (B:(k*ax_dil a<=(KD-1)*ax_dil a)%nat) by (apply Nat.mul_le_mono_r;lia).
  ct_bools;try reflexivity;lia.
Qed.

Lemma ct_plane_full : forall a O k f,(forall i,(i<ax_in a)%nat -> ct_in_range a O k i=true) ->
  ct_plane a O k f=policy_sum (ax_in a) f.
Proof.
  intros a O k f Cov;unfold ct_plane;apply policy_sum_ext;intros i I;rewrite Cov by exact I;reflexivity.
Qed.

Lemma ct_tap_plus : forall a k o f g,ct_tap a k o (fun i=>f i+g i)=ct_tap a k o f+ct_tap a k o g.
Proof.
  intros;unfold ct_tap;rewrite <-policy_sum_plus;apply policy_sum_ext;intros i _.
  destruct (Nat.eqb _ _);ring.
Qed.

Lemma ct_tap_sum : forall a k o n (F:nat->nat->R),
  ct_tap a k o (fun i=>policy_sum n (fun j=>F j i))=policy_sum n (fun j=>ct_tap a k o (fun i=>F j i)).
Proof.
  intros a k o n F;unfold ct_tap.
  transitivity (policy_sum (ax_in a) (fun i=>policy_sum n (fun j=>
    if Nat.eqb (ct_reach a k i) (o+ax_pad a) then F j i else 0))).
  - apply policy_sum_ext;intros i _;destruct (Nat.eqb _ _);[reflexivity|symmetry;apply policy_sum_zero].
  - apply policy_sum_swap.
Qed.

(** The collapsed operands of the no-crop case: depth-summed input and
    tap-summed weights, [IC] channels. *)
Definition depth_sum_input (n:nat) (x:nat->nat->nat->nat->R) : nat->nat->nat->R :=
  fun c h v=>policy_sum n (fun d=>x c d h v).
Definition tap_sum_weight (KD:nat) (w:nat->nat->nat->nat->R) : nat->nat->nat->R :=
  fun c kh kw=>policy_sum KD (fun kd=>w c kd kh kw).

Theorem ct_collapse_mean_no_crop : forall IC KD KH KW ad ah aw x w bias O oh ow,
  (0<O)%nat -> ct_covers ad O KD ->
  ct3_depth_mean IC KD KH KW ad ah aw x w bias O oh ow=
  bias+ct2_output IC KH KW ah aw (depth_sum_input (ax_in ad) x) (tap_sum_weight KD w) 0 oh ow/INR O.
Proof.
  intros IC KD KH KW ad ah aw x w bias O oh ow O0 Cov;unfold ct3_depth_mean.
  rewrite ct3_depth_sum_bias,ct3_depth_sum_unbiased.
  assert (Body:policy_sum IC (fun c=>policy_sum KD (fun kd=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
      w c kd kh kw*ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>
        ct_plane ad O kd (fun d=>x c d h v)))))))=
    ct2_output IC KH KW ah aw (depth_sum_input (ax_in ad) x) (tap_sum_weight KD w) 0 oh ow).
  { unfold ct2_output;rewrite Rplus_0_l;apply policy_sum_ext;intros c _.
    transitivity (policy_sum KD (fun kd=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
      w c kd kh kw*ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>depth_sum_input (ax_in ad) x c h v)))))).
    { apply policy_sum_ext;intros kd Kd;apply policy_sum_ext;intros kh _;apply policy_sum_ext;intros kw _.
      f_equal;apply ct_tap_ext;intros h _;apply ct_tap_ext;intros v _.
      apply ct_plane_full;intros i I;apply Cov;assumption. }
    rewrite policy_sum_swap;apply policy_sum_ext;intros kh _.
    rewrite policy_sum_swap;apply policy_sum_ext;intros kw _.
    unfold tap_sum_weight.
    match goal with |- _=policy_sum KD ?F*?T=>rewrite (Rmult_comm (policy_sum KD F) T),<-(policy_sum_scale KD T F) end.
    apply policy_sum_ext;intros;ring. }
  rewrite Body.
  assert (NZ:INR O<>0) by (apply not_0_INR;lia).
  field;exact NZ.
Qed.

(** The decidable form used by the expansion checker. *)
Corollary ct_collapse_mean_no_crop_b : forall IC KD KH KW ad ah aw x w bias O oh ow,
  (0<O)%nat -> ct_no_crop_b ad O KD=true ->
  ct3_depth_mean IC KD KH KW ad ah aw x w bias O oh ow=
  bias+ct2_output IC KH KW ah aw (depth_sum_input (ax_in ad) x) (tap_sum_weight KD w) 0 oh ow/INR O.
Proof.
  intros IC KD KH KW ad ah aw x w bias O oh ow O0 H.
  apply ct_collapse_mean_no_crop;[exact O0|apply ct_no_crop_covers;exact H].
Qed.
