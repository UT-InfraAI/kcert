(** * Polynomial approximations of [erf] used by [fp32-erf-approx/v1].
    The coefficients are the exact values of the FP32 words of the graph.
    - Small path, [0 <= x <= 1]: [|x + x p(x^2) - erf x| <= 3.73e-9 x] and
      [erf x >= 0.8417 x].
    - Large path, [1 <= t <= 4]: [|1 + N(t - 5/2) - erf t| <= 1025*2^-36],
      on twelve certified pieces of width [1/4].
    - Tail, [t >= 4]: [|1 - erf t| <= 2^-25]. *)
From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs Reals.Reals Reals.Qreals Arith.Factorial
 Lists.List Lra Lia.
From Flocq.Core Require Import Raux.
From Kcert.Spec.numerics Require Import FloatingPolynomialCheck FloatingErfFunction FloatingErfCertificate.
Import ListNotations.
Open Scope R_scope.

(** The words [0x3e0375d4 0xbec0939f 0x3de7167c 0xbcdbfc87 0x3baa02d9
    0xba51fb80 0x38a4b519], lowest degree first. *)
Definition erf_small_coefficients : qpoly :=
 [(2153845#16777216)%Q;(-12620703#33554432)%Q;(3786143#33554432)%Q;(-14417031#536870912)%Q;
  (11141849#2147483648)%Q;(-107511#134217728)%Q;(10794265#137438953472)%Q].
(** The words [0xb9d55c4c 0x3b0ebff4 0xbbb271a3 0x3c08d5a2 0xbc0d462b
    0x3bc8308c 0xbb3753ba 0x3a12d147 0x398784b3 0xb98dc439 0x38aa6850
    0x3794533b 0xb7844584 0x3508b914 0x35708dfd], lowest degree first. *)
Definition erf_large_negated : qpoly :=
 [(-3495699#8589934592)%Q;(2338813#1073741824)%Q;(-11694499#2147483648)%Q;(4483793#536870912)%Q;
  (-9258539#1073741824)%Q;(3279907#536870912)%Q;(-6007261#2147483648)%Q;(9621831#17179869184)%Q;
  (8881331#34359738368)%Q;(-9290809#34359738368)%Q;(697989#8589934592)%Q;(9720635#549755813888)%Q;
  (-2167137#137438953472)%Q;(2240069#4398046511104)%Q;(15764989#17592186044416)%Q].

(** ** Small path. *)
Definition erf_small_degree := 14%nat.
Definition erf_small_epsilon : Q := 1#268435456.
Definition erf_small_jlow : Q := 746#1000.
Lemma erf_small_series_holds : erf_model_ok 0 erf_small_degree=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_small_check_holds : erf_small_check erf_small_coefficients erf_small_epsilon erf_small_jlow erf_small_degree 16=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_small_constants :
 Qle_bool (small_absolute erf_small_epsilon erf_small_degree) (373#100000000000)=true /\
 Qle_bool (8417#10000) (small_lower erf_small_jlow erf_small_degree)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem erf_small_approximation : forall x,0<=x<=1 ->
 Rabs (x+x*qpoly_eval erf_small_coefficients (x*x)-erf x)<=373/100000000000*x /\ 8417/10000*x<=erf x.
Proof.
 intros x Range.
 destruct (erf_small_sound _ _ _ _ _ erf_small_series_holds erf_small_check_holds x Range) as [Abs Low].
 destruct erf_small_constants as [A L];apply Qle_bool_imp_le,Qle_Rle in A,L.
 replace (Q2R (373#100000000000)) with (373/100000000000) in A by (unfold Q2R;cbn;field).
 replace (Q2R (8417#10000)) with (8417/10000) in L by (unfold Q2R;cbn;field).
 split.
 - eapply Rle_trans;[exact Abs|];apply Rmult_le_compat_r;lra.
 - eapply Rle_trans;[|exact Low];apply Rmult_le_compat_r;lra.
Qed.

(** ** Large path. *)
Definition erf_large_center : Q := 5#2.
Definition erf_large_bound : Q := 1025#68719476736.
Definition erf_large_piece (k:nat) : erf_piece := {|
 piece_center:=(Z.of_nat (9+2*k)#8)%Q;piece_depth:=3;piece_half:=1;piece_degree:=14;
 piece_epsilon:=1#67108864;piece_fuel:=12|}.
Lemma erf_series_holds : erf_model_ok 0 erf_series_order=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece0 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 0)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece1 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece2 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 2)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece3 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 3)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece4 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece5 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 5)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece6 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 6)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece7 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 7)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece8 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece9 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 9)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece10 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 10)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece11 : erf_piece_check erf_large_negated erf_large_center erf_large_bound (erf_large_piece 11)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erf_large_piece_range : forall k t,
 (1+INR k/4<=t<=5/4+INR k/4) ->
 Q2R (piece_center (erf_large_piece k))-Q2R (piece_radius (erf_large_piece k))<=t<=
 Q2R (piece_center (erf_large_piece k))+Q2R (piece_radius (erf_large_piece k)).
Proof.
 intros k t Range.
 assert (C:Q2R (piece_center (erf_large_piece k))=(9+2*INR k)/8).
 { cbn [piece_center erf_large_piece];unfold Q2R;cbn [Qnum Qden].
   rewrite <-INR_IZR_INZ,plus_INR,mult_INR;cbn [INR];field. }
 assert (R:Q2R (piece_radius (erf_large_piece k))=/8).
 { rewrite piece_radius_value;cbn [piece_half piece_depth erf_large_piece pow];field. }
 rewrite C,R;split;lra.
Qed.
Theorem erf_large_approximation : forall t,1<=t<=4 ->
 Rabs (1+qpoly_eval erf_large_negated (t-5/2)-erf t)<=1025/68719476736.
Proof.
 intros t Range.
 replace (5/2) with (Q2R erf_large_center) by (unfold Q2R;cbn;field).
 replace (1025/68719476736) with (Q2R erf_large_bound) by (unfold Q2R;cbn;field).
 assert (Cover:exists k,(k<12)%nat /\ 1+INR k/4<=t<=5/4+INR k/4).
 { destruct (Rle_lt_dec t (5/4)) as [L0|G0];[exists 0%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (6/4)) as [L1|G1];[exists 1%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (7/4)) as [L2|G2];[exists 2%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (8/4)) as [L3|G3];[exists 3%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (9/4)) as [L4|G4];[exists 4%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (10/4)) as [L5|G5];[exists 5%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (11/4)) as [L6|G6];[exists 6%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (12/4)) as [L7|G7];[exists 7%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (13/4)) as [L8|G8];[exists 8%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (14/4)) as [L9|G9];[exists 9%nat;cbn;split;[lia|lra]|].
   destruct (Rle_lt_dec t (15/4)) as [L10|G10];[exists 10%nat;cbn;split;[lia|lra]|].
   exists 11%nat;cbn;split;[lia|lra]. }
 destruct Cover as [k [Bound Piece]].
 apply (erf_piece_sound erf_large_negated erf_large_center erf_large_bound (erf_large_piece k) erf_series_holds);
  [|apply erf_large_piece_range;exact Piece].
 destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]];
  [exact erf_large_piece0|exact erf_large_piece1|exact erf_large_piece2|exact erf_large_piece3|
   exact erf_large_piece4|exact erf_large_piece5|exact erf_large_piece6|exact erf_large_piece7|
   exact erf_large_piece8|exact erf_large_piece9|exact erf_large_piece10|exact erf_large_piece11|lia].
Qed.

(** ** Tail. *)
Definition erf_tail_exp_center : Q := qpoly_qeval (exp_qpoly exp_center_order) (-16)%Q.
Definition erf_tail_exp_radius : Q := (erf_qpow 16 (S exp_center_order)/zfactorial_q (S exp_center_order))%Q.
Lemma erf_tail_constants :
 Qle_bool (1-(1#33554432)) (erf_value_center 4 erf_series_order-erf_value_radius 4 erf_series_order)=true /\
 Qle_bool (erf_value_center 4 erf_series_order+erf_value_radius 4 erf_series_order+
  (erf_scale_center+erf_scale_radius)*(erf_tail_exp_center+erf_tail_exp_radius)*(1#8)) (1+(1#33554432))=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem erf_tail_approximation : forall t,4<=t -> Rabs (1-erf t)<=/33554432.
Proof.
 intros t Far.
 pose proof (erf_value_enclosure 4 erf_series_order erf_series_holds) as Four.
 replace (Q2R 4) with 4 in Four by (unfold Q2R;cbn;field).
 pose proof erf_scale_enclosure as Scale.
 assert (Exp:Rabs (exp (-(4*4))-Q2R erf_tail_exp_center)<=Q2R erf_tail_exp_radius).
 { unfold erf_tail_exp_center,erf_tail_exp_radius;rewrite qpoly_qeval_value,exp_qpoly_value.
   replace (Q2R (-16)) with (-(4*4)) by (unfold Q2R;cbn;field).
   eapply Rle_trans;[apply exp_taylor_remainder|].
   rewrite Rmax_left by lra;rewrite exp_0,Rmult_1_l,Rabs_left by lra.
   rewrite Q2R_erf_qpow_div_fact;replace (Q2R 16) with (-(-(4*4))) by (unfold Q2R;cbn;field);lra. }
 destruct erf_tail_constants as [Low High];apply Qle_bool_imp_le,Qle_Rle in Low,High.
 repeat first [rewrite Q2R_minus in Low|rewrite Q2R_plus in Low].
 repeat first [rewrite Q2R_minus in High|rewrite Q2R_plus in High|rewrite Q2R_mult in High].
 replace (Q2R 1) with 1 in Low,High by (unfold Q2R;cbn;field).
 replace (Q2R (1#33554432)) with (/33554432) in Low,High by (unfold Q2R;cbn;field).
 replace (Q2R (1#8)) with (/8) in High by (unfold Q2R;cbn;field).
 apply Rabs_le_inv in Four,Scale,Exp.
 pose proof (erf_nondecreasing 4 t Far) as Mono.
 pose proof (erf_tail_upper t Far) as Tail.
 destruct erf_scale_center_nonneg as [K0 R0].
 assert (ScaleUp:erf_scale<=Q2R erf_scale_center+Q2R erf_scale_radius) by lra.
 assert (ExpUp:exp (-(4*4))<=Q2R erf_tail_exp_center+Q2R erf_tail_exp_radius) by lra.
 assert (Product:erf_scale*exp (-(4*4))<=(Q2R erf_scale_center+Q2R erf_scale_radius)*
  (Q2R erf_tail_exp_center+Q2R erf_tail_exp_radius)).
 { apply Rmult_le_compat;[apply Rlt_le,erf_scale_positive|apply Rlt_le,exp_pos|exact ScaleUp|exact ExpUp]. }
 apply Rabs_le;split;unfold Rdiv in *;lra.
Qed.
