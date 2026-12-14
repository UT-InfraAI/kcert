(** * End-to-end bounds of the KernelBench L2 conv logsumexp chains #58, #42, #92 and #43 against the exact real
    chains (#498).

    The channel logsumexp stage ([kernelbench_l2_common.reductions.channel_lse]) computes, at each position, from
    the [n] channel words [v c] of that position:
    - the exact maximum word [m] ([policy_row_max]: one of the words, bounding all of them, with range [R]);
    - the terms [policy_shifted_exp (v c) m] (the declared [fp32-exp-approx/v1] of [fl (v c - m)]);
    - their FP32 sum [S] from [+0] in increasing [c] ([policy_add_fold]: one packet of PolicySoftmaxWords.v);
    - [e = fl (L + m)] with [L = log_approx S] (the declared [fp32-log-approx/v1]).

    [l2l_lse_error]: if every channel word is within [D] of an exact real [vstar c], then [e] is within
    [D + policy_lse_own R ((1+u)^n - 1) n + u |L + m|] of [policy_lse n vstar] ([policy_lse_computed],
    [policy_lse_perturbation]). The chains then carry this envelope through each Model's epilogue with the
    transports of #483 ([PolicyTransport.v]) and the word lemmas of #485 (the stable sigmoid and tanh).

    As for #441, #483 and #489, that the stage sources compute these word functions is checked bitwise at every
    original-shape output (the problems' experiment.py), not proved from the source text; the premises (finite
    words, the maximum words, the range, no overflow) are checked by the certificates. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations PolicySoftmax
 PolicySoftmaxWords PolicyNormalization PolicyMoments.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_sigmoid_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
Open Scope R_scope.
Open Scope bool_scope.
Import ListNotations.

(** ** Constants *)
Definition l2l_three : Z := 1077936128.
Definition l2l_six : Z := 1086324736.
Definition l2l_ten : Z := 1092616192.
Lemma l2l_three_value : policy_finite l2l_three /\ fp32_word_real l2l_three=3.
Proof.
 split;[split;[unfold floating_raw_valid,l2l_three;cbn;lia|apply expa_constant_finite;unfold l2l_three;lia]|].
 unfold l2l_three;fp32_constant_value 12582912 4194304.
Qed.
Lemma l2l_six_value : policy_finite l2l_six /\ fp32_word_real l2l_six=6.
Proof.
 split;[split;[unfold floating_raw_valid,l2l_six;cbn;lia|apply expa_constant_finite;unfold l2l_six;lia]|].
 unfold l2l_six;fp32_constant_value 12582912 2097152.
Qed.
Lemma l2l_ten_value : policy_finite l2l_ten /\ fp32_word_real l2l_ten=10.
Proof.
 split;[split;[unfold floating_raw_valid,l2l_ten;cbn;lia|apply expa_constant_finite;unfold l2l_ten;lia]|].
 unfold l2l_ten;fp32_constant_value 10485760 1048576.
Qed.

(** ** The channel logsumexp word *)
Definition l2l_terms (v:nat->Z) (m:Z) : nat->Z := fun c=>policy_shifted_exp (v c) m.
Definition l2l_sum n (v:nat->Z) (m:Z) : Z := policy_add_fold (l2l_terms v m) n.
Definition l2l_log n (v:nat->Z) (m:Z) : Z := policy_log (l2l_sum n v m).
Definition l2l_lse n (v:nat->Z) (m:Z) : Z := policy_add (l2l_log n v m) m.
Definition l2l_gamma n := (1+fp32_u)^n-1.

(** The numerical side conditions at [n] channels and range [R]. *)
Definition l2l_side n R :=
 0<=R /\ fp32_u*R<1 /\ 0<=l2l_gamma n<1 /\ policy_term_low R+INR n*policy_exp_floor<1 /\
 policy_term_high R<=1 /\ (1+fp32_u)^n*(2*INR n)<=policy_overflow.

Definition l2l_lse_own n (Rg:R) (v:nat->Z) (m:Z) : R :=
 policy_lse_own Rg (l2l_gamma n) n+fp32_u*Rabs (fp32_word_real (l2l_log n v m)+fp32_word_real m).

Lemma l2l_sum_close : forall n v m R,l2l_side n R -> policy_row_max n v m R ->
 policy_finite (l2l_sum n v m) /\ policy_row_sum_close n v m (l2l_sum n v m) (l2l_gamma n).
Proof.
 intros n v m R [R0 [Small [G [D [Ch Room]]]]] Row.
 destruct (policy_row_facts n v m R Row Small) as [_ [_ [_ Terms]]].
 destruct Row as [_ [_ Rows]].
 assert (TB:forall j,(j<n)%nat -> 0<=policy_row_terms v m j<=2).
 { intros j J;destruct (Terms j J) as [_ [T0 [_ Ti]]];destruct (Rows j J) as [_ [Order _]].
   assert (A1:exp (policy_row_values v j-fp32_word_real m)<=1).
   { rewrite <-exp_0;apply policy_exp_monotone;unfold policy_row_values;lra. }
   assert (0<=exp (policy_row_values v j-fp32_word_real m)) by (left;apply exp_pos).
   pose proof (policy_term_bounds_nonneg R R0 Small) as [_ H0].
   assert ((1+policy_term_high R)*exp (policy_row_values v j-fp32_word_real m)<=2*1) by (apply Rmult_le_compat;lra).
   lra. }
 assert (Abs:policy_sum n (fun j=>Rabs (policy_row_terms v m j))=policy_sum n (policy_row_terms v m)).
 { apply policy_sum_ext;intros j J;apply Rabs_pos_eq,(TB j J). }
 assert (Bounded:policy_sum n (policy_row_terms v m)<=INR n*2) by (apply policy_sum_bounded;intros j J;apply (TB j J)).
 destruct (policy_transport_sum (l2l_terms v m) (policy_row_terms v m) 0 n ltac:(lra)) as [F E].
 - intros j J;exact (proj1 (Terms j J)).
 - intros j J;unfold l2l_terms,policy_row_terms;rewrite Rminus_diag,Rabs_R0;lra.
 - rewrite Abs,Rmult_0_r,Rplus_0_r.
   assert ((1+fp32_u)^n*policy_sum n (policy_row_terms v m)<=(1+fp32_u)^n*(2*INR n)).
   { apply Rmult_le_compat_l;[pose proof (policy_pow_ge_one fp32_u n ltac:(pose proof policy_constants_positive;lra));lra|lra]. }
   lra.
 - split;[exact F|].
   unfold policy_row_sum_close,l2l_sum,policy_add_fold,l2l_gamma.
   rewrite Abs,Rmult_0_r,Rplus_0_r in E;exact E.
Qed.

Theorem l2l_lse_error : forall n (v:nat->Z) m (vstar:nat->R) R D,(0<n)%nat -> l2l_side n R ->
 policy_row_max n v m R ->
 (forall c,(c<n)%nat -> Rabs (fp32_word_real (v c)-vstar c)<=D) ->
 Rabs (fp32_word_real (l2l_log n v m)+fp32_word_real m)<=policy_overflow ->
 policy_finite (l2l_lse n v m) /\
 Rabs (fp32_word_real (l2l_lse n v m)-policy_lse n vstar)<=D+l2l_lse_own n R v m.
Proof.
 intros n v m vstar R D N Side Row Close Room.
 destruct (l2l_sum_close n v m R Side Row) as [SF SC].
 destruct Side as [R0 [Small [G [Dn _]]]].
 destruct (policy_lse_computed n v m R _ _ N Row Small G Dn SF SC Room) as [F E].
 split;[exact F|].
 pose proof (policy_lse_perturbation n (policy_row_values v) vstar D N Close) as P.
 pose proof (policy_abs_sub_triangle (fp32_word_real (l2l_lse n v m)) (policy_lse n (policy_row_values v)) (policy_lse n vstar)).
 unfold l2l_lse_own,l2l_lse,l2l_log in *;lra.
Qed.

(** Channel words that are biased fma chains ([l2_linear]: a convolution word plus its bias). *)
Theorem l2l_lse_linear : forall n (a b:nat->nat->Z) K (bias:nat->Z) m R D,(0<n)%nat -> l2l_side n R ->
 (forall c k,(c<n)%nat -> (k<K)%nat -> policy_finite (a c k) /\ policy_finite (b c k)) ->
 (forall c,(c<n)%nat -> policy_finite (bias c) /\ l2_linear_room (a c) (b c) K (bias c) /\
   l2_linear_envelope (a c) (b c) K (bias c)<=D) ->
 policy_row_max n (fun c=>l2_linear (a c) (b c) K (bias c)) m R ->
 Rabs (fp32_word_real (l2l_log n (fun c=>l2_linear (a c) (b c) K (bias c)) m)+fp32_word_real m)<=policy_overflow ->
 policy_finite (l2l_lse n (fun c=>l2_linear (a c) (b c) K (bias c)) m) /\
 Rabs (fp32_word_real (l2l_lse n (fun c=>l2_linear (a c) (b c) K (bias c)) m)-
   policy_lse n (fun c=>l2_linear_exact (a c) (b c) K (bias c)))<=
  D+l2l_lse_own n R (fun c=>l2_linear (a c) (b c) K (bias c)) m.
Proof.
 intros n a b K bias m R D N Side Words Lin Row Room.
 apply l2l_lse_error;[exact N|exact Side|exact Row| |exact Room].
 intros c C;destruct (Lin c C) as [B [LR LE]].
 destruct (l2_linear_error (a c) (b c) K (bias c) (fun k Kk=>Words c k C Kk) B LR) as [_ E];lra.
Qed.

(** ** #58: [clamp (e * sigmoid (e + 3) / 6 - bias, -1, 1)] after the channel logsumexp *)
Definition l2l58_q (e:Z) : Z := policy_add e l2l_three.
Definition l2l58_s (e:Z) : Z := l2_sigmoid_word (l2l58_q e).
Definition l2l58_p (e:Z) : Z := policy_multiply (l2l58_s e) e.
Definition l2l58_d (e:Z) : Z := policy_divide (l2l58_p e) l2l_six.
Definition l2l58_o (e bias:Z) : Z := policy_subtract (l2l58_d e) bias.
Definition l2l58_out (e bias:Z) : Z := l2n_clamp_word l2_minus_one policy_one (l2l58_o e bias).
Definition l2l58_exact (lse bias:R) : R := policy_clamp (-1) 1 (lse*policy_sigmoid (lse+3)/6-bias).

(** The epilogue's carry of an envelope [E] of the logsumexp word [e]. *)
Definition l2l58_carry (e bias:Z) (E:R) : R :=
 let er:=fp32_word_real e in
 let Eq:=E+fp32_u*Rabs (er+3) in
 let Es:=Eq/4+l2_sigmoid_own in
 let Ep:=Rabs (fp32_word_real (l2l58_s e))*E+Rabs er*Es+Es*E+
   fp32_u*Rabs (fp32_word_real (l2l58_s e)*er)+policy_tiny in
 let Ed:=Ep/6+fp32_u*Rabs (fp32_word_real (l2l58_p e)/6)+policy_tiny in
 Ed+fp32_u*Rabs (fp32_word_real (l2l58_d e)-fp32_word_real bias).
Definition l2l58_room (e bias:Z) : Prop :=
 Rabs (fp32_word_real e+3)<=policy_overflow /\ Rabs (fp32_word_real (l2l58_q e))<=policy_overflow /\
 Rabs (fp32_word_real (l2l58_s e)*fp32_word_real e)<=policy_overflow /\
 Rabs (fp32_word_real (l2l58_p e)/6)<=policy_overflow /\
 Rabs (fp32_word_real (l2l58_d e)-fp32_word_real bias)<=policy_overflow.

Theorem l2l58_epilogue_error : forall e bias lse E,policy_finite e -> policy_finite bias -> l2l58_room e bias ->
 Rabs (fp32_word_real e-lse)<=E ->
 Rabs (fp32_word_real (l2l58_out e bias)-l2l58_exact lse (fp32_word_real bias))<=l2l58_carry e bias E.
Proof.
 intros e bias lse E EF BF [R1 [RQ [R2 [R3 R4]]]] Env.
 destruct l2l_three_value as [TF TV];destruct l2l_six_value as [SF SV].
 destruct (policy_transport_add_word e l2l_three lse E EF TF ltac:(rewrite TV;exact R1) Env) as [QF QE].
 rewrite TV in QE.
 destruct (l2_sigmoid_transport (l2l58_q e) (lse+3) _ QF RQ QE) as [SgF SgE].
 destruct (policy_transport_multiply (l2l58_s e) e (policy_sigmoid (lse+3)) lse _ _ SgF EF R2 SgE Env) as [PF PE].
 destruct (policy_transport_divide (l2l58_p e) l2l_six _ _ PF SF ltac:(rewrite SV;lra) ltac:(rewrite SV;exact R3) PE)
  as [DF DE].
 rewrite SV,(Rabs_pos_eq 6) in DE by lra.
 destruct (l2_transport_subtract_word (l2l58_d e) bias _ _ DF BF R4 DE) as [OF OE].
 destruct l2_minus_one_value as [MF MV];destruct policy_one_finite as [OnF OnV].
 destruct (l2n_clamp_word_real l2_minus_one policy_one (l2l58_o e bias) MF OnF OF ltac:(rewrite MV,OnV;lra)) as [_ CV].
 unfold l2l58_out;rewrite CV,MV,OnV.
 unfold l2l58_exact.
 replace (lse*policy_sigmoid (lse+3)/6) with (policy_sigmoid (lse+3)*lse/6) by (unfold Rdiv;ring).
 apply Rle_trans with (Rabs (fp32_word_real (l2l58_o e bias)-(policy_sigmoid (lse+3)*lse/6-fp32_word_real bias)));
  [apply policy_transport_clamp;lra|].
 unfold l2l58_carry,l2l58_o,l2l58_d,l2l58_p,l2l58_s,l2l58_q in *;cbv zeta;lra.
Qed.

(** #58 at one output position: the [n] channel words [y c + conv_bias c] (biased fma chains of the transposed
    convolution's present terms, [l2_linear]), their logsumexp, then the epilogue. *)
Definition l2l58_lse n (a b:nat->nat->Z) K (cb:nat->Z) m : Z := l2l_lse n (fun c=>l2_linear (a c) (b c) K (cb c)) m.
Definition l2l58_bound n (a b:nat->nat->Z) K (cb:nat->Z) m (Rg D:R) (bias:Z) : R :=
 l2l58_carry (l2l58_lse n a b K cb m) bias (D+l2l_lse_own n Rg (fun c=>l2_linear (a c) (b c) K (cb c)) m).

Theorem l2l58_chain_error : forall n (a b:nat->nat->Z) K (cb:nat->Z) m R D (bias:Z),(0<n)%nat -> l2l_side n R ->
 (forall c k,(c<n)%nat -> (k<K)%nat -> policy_finite (a c k) /\ policy_finite (b c k)) ->
 (forall c,(c<n)%nat -> policy_finite (cb c) /\ l2_linear_room (a c) (b c) K (cb c) /\
   l2_linear_envelope (a c) (b c) K (cb c)<=D) ->
 policy_row_max n (fun c=>l2_linear (a c) (b c) K (cb c)) m R ->
 Rabs (fp32_word_real (l2l_log n (fun c=>l2_linear (a c) (b c) K (cb c)) m)+fp32_word_real m)<=policy_overflow ->
 policy_finite bias -> l2l58_room (l2l58_lse n a b K cb m) bias ->
 Rabs (fp32_word_real (l2l58_out (l2l58_lse n a b K cb m) bias)-
   l2l58_exact (policy_lse n (fun c=>l2_linear_exact (a c) (b c) K (cb c))) (fp32_word_real bias))<=
  l2l58_bound n a b K cb m R D bias.
Proof.
 intros n a b K cb m R D bias N Side Words Lin Row Room BF Room2.
 destruct (l2l_lse_linear n a b K cb m R D N Side Words Lin Row Room) as [EF EE].
 exact (l2l58_epilogue_error _ bias _ _ EF BF Room2 EE).
Qed.

(** ** #42: the global mean of a stride-1, unpadded transposed convolution *)

(** The tap of a full transposed convolution along one axis: output [p] reads input [p - k] when it is one of the
    [n] inputs, else nothing. *)
Definition l2l42_tap (n k p:nat) (f:nat->R) : R := if ((k <=? p) && (p <? k+n))%nat then f (p-k)%nat else 0.

Lemma l2l42_tap_sum : forall n k m f,(k<=m)%nat -> policy_sum (n+m) (fun p=>l2l42_tap n k p f)=policy_sum n f.
Proof.
 intros n k m f K.
 replace (n+m)%nat with (k+(n+(m-k)))%nat by lia.
 rewrite policy_sum_add_range,policy_sum_add_range.
 rewrite (policy_sum_ext k _ (fun _=>0)) by (intros p P;unfold l2l42_tap;
   destruct (k <=? p)%nat eqn:E;[apply Nat.leb_le in E;lia|reflexivity]).
 rewrite (policy_sum_ext (m-k) _ (fun _=>0)) by (intros j J;unfold l2l42_tap;
   destruct ((k <=? k+(n+j)) && (k+(n+j) <? k+n))%nat eqn:E;[apply andb_true_iff in E;destruct E as [_ E];
   apply Nat.ltb_lt in E;lia|reflexivity]).
 rewrite (policy_sum_ext n _ f) by (intros j J;unfold l2l42_tap;
   replace ((k <=? k+j) && (k+j <? k+n))%nat with true by (symmetry;apply andb_true_iff;split;
     [apply Nat.leb_le;lia|apply Nat.ltb_lt;lia]);f_equal;lia).
 rewrite !policy_sum_const;cbn [INR];ring.
Qed.

Lemma l2l42_tap_linear : forall N n k p (G:nat->nat->R),
 policy_sum N (fun q=>l2l42_tap n k p (fun h=>G q h))=l2l42_tap n k p (fun h=>policy_sum N (fun q=>G q h)).
Proof.
 intros N n k p G;unfold l2l42_tap;destruct ((k <=? p) && (p <? k+n))%nat;[reflexivity|].
 rewrite policy_sum_const;ring.
Qed.

Lemma l2l42_sum_zero : forall N,policy_sum N (fun _=>0)=0.
Proof. intros N;rewrite policy_sum_const;ring. Qed.

(** The exact Model: output [(oc, ph, pw)] of the transposed convolution with [kk x kk] taps over [IC] input planes
    of [n x n] words [X ic h w], weights [W ic kh kw] (of output channel [oc]) and bias [cb], and its global mean
    over the [(n + kk - 1)^2] outputs. *)
Definition l2l42_conv IC n kk (X:nat->nat->nat->R) (W:nat->nat->nat->R) (cb:R) (ph pw:nat) : R :=
 cb+policy_sum IC (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>
  W ic kh kw*l2l42_tap n kh ph (fun h=>l2l42_tap n kw pw (fun w=>X ic h w))))).
Definition l2l42_mean IC n kk X W cb : R :=
 policy_sum (n+(kk-1)) (fun ph=>policy_sum (n+(kk-1)) (fun pw=>l2l42_conv IC n kk X W cb ph pw))/
  (INR (n+(kk-1))*INR (n+(kk-1))).

Theorem l2l42_mean_identity : forall IC n kk X W cb,(0<n)%nat -> (0<kk)%nat ->
 l2l42_mean IC n kk X W cb=cb+policy_sum IC (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>W ic kh kw))*
   policy_sum n (fun h=>policy_sum n (fun w=>X ic h w)))/(INR (n+(kk-1))*INR (n+(kk-1))).
Proof.
 intros IC n kk X W cb N Kk.
 set (M:=(n+(kk-1))%nat).
 assert (MP:0<INR M) by (apply lt_0_INR;unfold M;lia).
 unfold l2l42_mean,l2l42_conv;fold M.
 assert (Inner:forall ph,policy_sum M (fun pw=>cb+policy_sum IC (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>
   W ic kh kw*l2l42_tap n kh ph (fun h=>l2l42_tap n kw pw (fun w=>X ic h w))))))=
   INR M*cb+policy_sum IC (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>
    W ic kh kw*l2l42_tap n kh ph (fun h=>policy_sum M (fun pw=>l2l42_tap n kw pw (fun w=>X ic h w))))))).
 { intros ph;rewrite policy_sum_plus,policy_sum_const;f_equal.
   rewrite policy_sum_swap;apply policy_sum_ext;intros ic _.
   rewrite policy_sum_swap;apply policy_sum_ext;intros kh _.
   rewrite policy_sum_swap;apply policy_sum_ext;intros kw _.
   rewrite policy_sum_scale;f_equal;apply l2l42_tap_linear. }
 rewrite (policy_sum_ext M _ _ (fun ph _=>Inner ph)).
 assert (Double:forall ic kh kw,(kh<kk)%nat -> (kw<kk)%nat ->
   policy_sum M (fun ph=>l2l42_tap n kh ph (fun h=>policy_sum M (fun pw=>l2l42_tap n kw pw (fun w=>X ic h w))))=
   policy_sum n (fun h=>policy_sum n (fun w=>X ic h w))).
 { intros ic kh kw Kh Kw.
   transitivity (policy_sum M (fun ph=>l2l42_tap n kh ph (fun h=>policy_sum n (fun w=>X ic h w)))).
   - apply policy_sum_ext;intros ph _;unfold l2l42_tap at 1 3;destruct ((kh <=? ph) && (ph <? kh+n))%nat;[|reflexivity].
     unfold M;apply l2l42_tap_sum;lia.
   - unfold M;apply l2l42_tap_sum;lia. }
 rewrite policy_sum_plus,policy_sum_const.
 replace (INR M*(INR M*cb)) with (INR M*INR M*cb) by ring.
 rewrite (policy_sum_swap M IC).
 rewrite (policy_sum_ext IC _ (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>W ic kh kw))*
    policy_sum n (fun h=>policy_sum n (fun w=>X ic h w)))).
 - field;lra.
 - intros ic _.
   rewrite (policy_sum_swap M kk).
   rewrite Rmult_comm,<-policy_sum_scale;apply policy_sum_ext;intros kh Kh.
   rewrite (policy_sum_swap M kk).
   rewrite <-policy_sum_scale;apply policy_sum_ext;intros kw Kw.
   rewrite policy_sum_scale,(Double ic kh kw Kh Kw);ring.
Qed.

(** The words of the #42 pipeline for one batch: the plane sums [S ic] (packets of [n] columns of [n] rows: the
    partial and total stages), the tap sums [W ic oc], the products and their sum over [ic], [/ dw], [+ cb], [+ bias],
    the channel logsumexp over [OC] and [* 10]. *)
Definition l2l42_S (x:nat->nat->Z) n ic : Z := policy_packet_sum (x ic) n n.
Definition l2l42_W (w:nat->nat->nat->Z) T ic oc : Z := policy_add_fold (w ic oc) T.
Definition l2l42_t x w n T IC oc : Z := policy_add_fold (fun ic=>policy_multiply (l2l42_S x n ic) (l2l42_W w T ic oc)) IC.
Definition l2l42_q x w n T IC (dw:Z) oc : Z := policy_divide (l2l42_t x w n T IC oc) dw.
Definition l2l42_q1 x w n T IC dw (cb:nat->Z) oc : Z := policy_add (l2l42_q x w n T IC dw oc) (cb oc).
Definition l2l42_v x w n T IC dw cb (bias:nat->Z) oc : Z := policy_add (l2l42_q1 x w n T IC dw cb oc) (bias oc).
Definition l2l42_e x w n T IC dw cb bias OC m : Z := l2l_lse OC (l2l42_v x w n T IC dw cb bias) m.
Definition l2l42_out x w n T IC dw cb bias OC m : Z := policy_multiply (l2l42_e x w n T IC dw cb bias OC m) l2l_ten.

(** Exact values. *)
Definition l2l42_Sx (x:nat->nat->Z) n ic : R := policy_sum (n*n) (fun i=>fp32_word_real (x ic i)).
Definition l2l42_Wx (w:nat->nat->nat->Z) T ic oc : R := policy_sum T (fun t=>fp32_word_real (w ic oc t)).
Definition l2l42_vx x w n T IC (dw:Z) (cb bias:nat->Z) oc : R :=
 policy_sum IC (fun ic=>l2l42_Sx x n ic*l2l42_Wx w T ic oc)/fp32_word_real dw+fp32_word_real (cb oc)+fp32_word_real (bias oc).
Definition l2l42_exact x w n T IC dw cb bias OC : R := policy_lse OC (l2l42_vx x w n T IC dw cb bias)*10.

(** Envelopes. *)
Definition l2l42_ES x n ic : R := ((1+fp32_u)^(n+n)-1)*l2l42_Sx x n ic.
Definition l2l42_EW (w:nat->nat->nat->Z) T ic oc : R :=
 ((1+fp32_u)^T-1)*policy_sum T (fun t=>Rabs (fp32_word_real (w ic oc t))).
Definition l2l42_Ep x w n T ic oc : R :=
 let s:=fp32_word_real (l2l42_S x n ic) in let v:=fp32_word_real (l2l42_W w T ic oc) in
 Rabs s*l2l42_EW w T ic oc+Rabs v*l2l42_ES x n ic+l2l42_ES x n ic*l2l42_EW w T ic oc+fp32_u*Rabs (s*v)+policy_tiny.
Definition l2l42_Et x w n T IC (e:nat->R) oc : R :=
 ((1+fp32_u)^IC-1)*policy_sum IC (fun ic=>Rabs (l2l42_Sx x n ic*l2l42_Wx w T ic oc))+INR IC*(1+fp32_u)^IC*e oc.
Definition l2l42_Ev x w n T IC dw cb bias (e:nat->R) oc : R :=
 let t:=fp32_word_real (l2l42_t x w n T IC oc) in let d:=fp32_word_real dw in
 l2l42_Et x w n T IC e oc/Rabs d+fp32_u*Rabs (t/d)+policy_tiny+
 fp32_u*Rabs (fp32_word_real (l2l42_q x w n T IC dw oc)+fp32_word_real (cb oc))+
 fp32_u*Rabs (fp32_word_real (l2l42_q1 x w n T IC dw cb oc)+fp32_word_real (bias oc)).
Definition l2l42_bound x w n T IC dw cb bias OC m (Rg D:R) : R :=
 let e:=fp32_word_real (l2l42_e x w n T IC dw cb bias OC m) in
 Rabs 10*(D+l2l_lse_own OC Rg (l2l42_v x w n T IC dw cb bias) m)+fp32_u*Rabs (e*10)+policy_tiny.

Definition l2l42_premises (x:nat->nat->Z) (w:nat->nat->nat->Z) n T IC (dw:Z) (cb bias:nat->Z) OC (e:nat->R) :=
 (forall ic i,(ic<IC)%nat -> (i<n*n)%nat -> policy_finite (x ic i) /\ 0<=fp32_word_real (x ic i)<=2) /\
 (1+fp32_u)^(n+n)*(2*INR (n*n))<=policy_overflow /\
 (forall ic oc t,(ic<IC)%nat -> (oc<OC)%nat -> (t<T)%nat -> policy_finite (w ic oc t)) /\
 (forall ic oc,(ic<IC)%nat -> (oc<OC)%nat ->
   (1+fp32_u)^T*policy_sum T (fun t=>Rabs (fp32_word_real (w ic oc t)))+(INR T+1)*(1+fp32_u)^T*0<=policy_overflow /\
   Rabs (fp32_word_real (l2l42_S x n ic)*fp32_word_real (l2l42_W w T ic oc))<=policy_overflow /\
   l2l42_Ep x w n T ic oc<=e oc) /\
 (forall oc,(oc<OC)%nat -> 0<=e oc /\
   (1+fp32_u)^IC*policy_sum IC (fun ic=>Rabs (l2l42_Sx x n ic*l2l42_Wx w T ic oc))+(INR IC+1)*(1+fp32_u)^IC*e oc<=
    policy_overflow /\
   Rabs (fp32_word_real (l2l42_t x w n T IC oc)/fp32_word_real dw)<=policy_overflow /\
   Rabs (fp32_word_real (l2l42_q x w n T IC dw oc)+fp32_word_real (cb oc))<=policy_overflow /\
   Rabs (fp32_word_real (l2l42_q1 x w n T IC dw cb oc)+fp32_word_real (bias oc))<=policy_overflow /\
   policy_finite (cb oc) /\ policy_finite (bias oc)) /\
 policy_finite dw /\ fp32_word_real dw<>0.

Lemma l2l42_v_error : forall x w n T IC dw cb bias OC e,l2l42_premises x w n T IC dw cb bias OC e ->
 forall oc,(oc<OC)%nat -> policy_finite (l2l42_v x w n T IC dw cb bias oc) /\
  Rabs (fp32_word_real (l2l42_v x w n T IC dw cb bias oc)-l2l42_vx x w n T IC dw cb bias oc)<=
   l2l42_Ev x w n T IC dw cb bias e oc.
Proof.
 intros x w n T IC dw cb bias OC e [XW [XRoom [WW [Prod [Row [DF DN]]]]]] oc OCr.
 assert (SE:forall ic,(ic<IC)%nat -> policy_finite (l2l42_S x n ic) /\
   Rabs (fp32_word_real (l2l42_S x n ic)-l2l42_Sx x n ic)<=l2l42_ES x n ic).
 { intros ic ICr.
   destruct (policy_add_fold2_error (x ic) n n (fun i I=>XW ic i ICr I) XRoom) as [F E].
   split;[exact F|unfold l2l42_S,l2l42_ES,l2l42_Sx;exact E]. }
 assert (WE:forall ic,(ic<IC)%nat -> policy_finite (l2l42_W w T ic oc) /\
   Rabs (fp32_word_real (l2l42_W w T ic oc)-l2l42_Wx w T ic oc)<=l2l42_EW w T ic oc).
 { intros ic ICr.
   destruct (policy_transport_sum (w ic oc) (fun t=>fp32_word_real (w ic oc t)) 0 T ltac:(lra)
     (fun t Tt=>WW ic oc t ICr OCr Tt)) as [F E].
   - intros t _;rewrite Rminus_diag,Rabs_R0;lra.
   - exact (proj1 (Prod ic oc ICr OCr)).
   - split;[exact F|unfold l2l42_W,l2l42_EW,l2l42_Wx,policy_add_fold].
     rewrite Rmult_0_r,Rplus_0_r in E;exact E. }
 assert (PE:forall ic,(ic<IC)%nat ->
   policy_finite (policy_multiply (l2l42_S x n ic) (l2l42_W w T ic oc)) /\
   Rabs (fp32_word_real (policy_multiply (l2l42_S x n ic) (l2l42_W w T ic oc))-l2l42_Sx x n ic*l2l42_Wx w T ic oc)<=e oc).
 { intros ic ICr;destruct (SE ic ICr) as [SF SB];destruct (WE ic ICr) as [WF WB].
   destruct (Prod ic oc ICr OCr) as [_ [R1 Ep]].
   destruct (policy_transport_multiply _ _ _ _ _ _ SF WF R1 SB WB) as [F E].
   split;[exact F|unfold l2l42_Ep in Ep;cbv zeta in Ep;lra]. }
 destruct (Row oc OCr) as [E0 [TRoom [QRoom [Q1Room [VRoom [CF BF]]]]]].
 destruct (policy_transport_sum (fun ic=>policy_multiply (l2l42_S x n ic) (l2l42_W w T ic oc))
   (fun ic=>l2l42_Sx x n ic*l2l42_Wx w T ic oc) (e oc) IC E0 (fun ic I=>proj1 (PE ic I)) (fun ic I=>proj2 (PE ic I)) TRoom)
  as [TF TE].
 destruct (policy_transport_divide (l2l42_t x w n T IC oc) dw _ _ TF DF DN QRoom TE) as [QF QE].
 destruct (policy_transport_add_word _ (cb oc) _ _ QF CF Q1Room QE) as [Q1F Q1E].
 destruct (policy_transport_add_word _ (bias oc) _ _ Q1F BF VRoom Q1E) as [VF VE].
 split;[exact VF|].
 unfold l2l42_v,l2l42_q1,l2l42_q,l2l42_vx,l2l42_Ev,l2l42_Et,l2l42_t in *;cbv zeta;exact VE.
Qed.

Theorem l2l42_chain_error : forall x w n T IC dw cb bias OC m (e:nat->R) R D,(0<OC)%nat -> l2l_side OC R ->
 l2l42_premises x w n T IC dw cb bias OC e ->
 (forall oc,(oc<OC)%nat -> l2l42_Ev x w n T IC dw cb bias e oc<=D) ->
 policy_row_max OC (l2l42_v x w n T IC dw cb bias) m R ->
 Rabs (fp32_word_real (l2l_log OC (l2l42_v x w n T IC dw cb bias) m)+fp32_word_real m)<=policy_overflow ->
 Rabs (fp32_word_real (l2l42_e x w n T IC dw cb bias OC m)*10)<=policy_overflow ->
 Rabs (fp32_word_real (l2l42_out x w n T IC dw cb bias OC m)-l2l42_exact x w n T IC dw cb bias OC)<=
  l2l42_bound x w n T IC dw cb bias OC m R D.
Proof.
 intros x w n T IC dw cb bias OC m e R D N Side Prem Dv Row Room Room10.
 destruct (l2l_lse_error OC (l2l42_v x w n T IC dw cb bias) m (l2l42_vx x w n T IC dw cb bias) R D N Side Row)
  as [EF EE];[|exact Room|].
 - intros oc OCr;destruct (l2l42_v_error x w n T IC dw cb bias OC e Prem oc OCr) as [_ V];
   pose proof (Dv oc OCr);lra.
 - destruct l2l_ten_value as [TF TV].
   destruct (policy_transport_scale _ l2l_ten _ _ EF TF ltac:(rewrite TV;exact Room10) EE) as [_ OE].
   rewrite TV in OE;unfold l2l42_out,l2l42_exact,l2l42_bound;cbv zeta;exact OE.
Qed.

(** The exact chain is the Model's: [10 * lse_oc (mean_p conv (x, W, cb)[oc] + bias oc)], by [l2l42_mean_identity],
    when the divisor word is [(n + kk - 1)^2], the plane words are row-major ([x ic (h n + w)]) and the tap words
    are [w ic oc (kh kk + kw)]. *)
Theorem l2l42_exact_model : forall x w n kk IC dw (cb bias:nat->Z) OC,(0<n)%nat -> (0<kk)%nat ->
 fp32_word_real dw=INR (n+(kk-1))*INR (n+(kk-1)) ->
 l2l42_exact x w n (kk*kk) IC dw cb bias OC=
 policy_lse OC (fun oc=>l2l42_mean IC n kk (fun ic h w0=>fp32_word_real (x ic (h*n+w0)%nat))
   (fun ic kh kw=>fp32_word_real (w ic oc (kh*kk+kw)%nat)) (fp32_word_real (cb oc))+fp32_word_real (bias oc))*10.
Proof.
 intros x w n kk IC dw cb bias OC N K Dw.
 unfold l2l42_exact,policy_lse,policy_exp_sum;f_equal;f_equal;apply policy_sum_ext;intros oc _;f_equal.
 rewrite l2l42_mean_identity by assumption.
 unfold l2l42_vx,l2l42_Sx,l2l42_Wx;rewrite Dw.
 rewrite (policy_sum_ext IC (fun ic=>policy_sum (n*n) (fun i=>fp32_word_real (x ic i))*
   policy_sum (kk*kk) (fun t=>fp32_word_real (w ic oc t)))
  (fun ic=>policy_sum kk (fun kh=>policy_sum kk (fun kw=>fp32_word_real (w ic oc (kh*kk+kw)%nat)))*
   policy_sum n (fun h=>policy_sum n (fun w0=>fp32_word_real (x ic (h*n+w0)%nat))))).
 - unfold Rdiv;ring.
 - intros ic _;rewrite !policy_sum_split;ring.
Qed.

(** ** Elementwise words of the #43 and #92 epilogues *)

(** torch.relu: [0 > v -> 0 else v]. *)
Definition l2l_relu_word (v:Z) : Z := if Rlt_dec (fp32_word_real v) 0 then 0%Z else v.
Lemma l2l_relu_word_real : forall v,policy_finite v ->
 policy_finite (l2l_relu_word v) /\ fp32_word_real (l2l_relu_word v)=Rmax (fp32_word_real v) 0.
Proof.
 intros v V;unfold l2l_relu_word;destruct policy_zero_finite as [ZF ZV].
 destruct (Rlt_dec (fp32_word_real v) 0) as [Neg|Pos].
 - split;[exact ZF|rewrite ZV,Rmax_right;lra].
 - split;[exact V|rewrite Rmax_left;lra].
Qed.

(** PyTorch's hardswish: [s = t + 3], clamped to [[0, 6]] ([l2n_clamp_word]), then [(t * s) / 6]. *)
Definition l2l_hardswish_word (t:Z) : Z :=
 policy_divide (policy_multiply t (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three))) l2l_six.
Definition l2l_hardswish (x:R) : R := x*policy_clamp 0 6 (x+3)/6.
Definition l2l_hardswish_carry (t:Z) (E:R) : R :=
 let tr:=fp32_word_real t in let c:=fp32_word_real (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three)) in
 let Es:=E+fp32_u*Rabs (tr+3) in
 (Rabs tr*Es+Rabs c*E+E*Es+fp32_u*Rabs (tr*c)+policy_tiny)/6+
 fp32_u*Rabs (fp32_word_real (policy_multiply t (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three)))/6)+policy_tiny.
Definition l2l_hardswish_room (t:Z) : Prop :=
 Rabs (fp32_word_real t+3)<=policy_overflow /\
 Rabs (fp32_word_real t*fp32_word_real (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three)))<=policy_overflow /\
 Rabs (fp32_word_real (policy_multiply t (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three)))/6)<=policy_overflow.

Theorem l2l_hardswish_transport : forall t tstar E,policy_finite t -> l2l_hardswish_room t ->
 Rabs (fp32_word_real t-tstar)<=E ->
 policy_finite (l2l_hardswish_word t) /\
 Rabs (fp32_word_real (l2l_hardswish_word t)-l2l_hardswish tstar)<=l2l_hardswish_carry t E.
Proof.
 intros t tstar E TF [R1 [R2 R3]] Env.
 destruct l2l_three_value as [ThF ThV];destruct l2l_six_value as [SF SV];destruct policy_zero_finite as [ZF ZV].
 destruct (policy_transport_add_word t l2l_three tstar E TF ThF ltac:(rewrite ThV;exact R1) Env) as [AF AE].
 rewrite ThV in AE.
 destruct (l2n_clamp_word_real 0%Z l2l_six (policy_add t l2l_three) ZF SF AF ltac:(rewrite ZV,SV;lra)) as [CF CV].
 rewrite ZV,SV in CV.
 assert (CE:Rabs (fp32_word_real (l2n_clamp_word 0%Z l2l_six (policy_add t l2l_three))-policy_clamp 0 6 (tstar+3))<=
   E+fp32_u*Rabs (fp32_word_real t+3)) by (rewrite CV;apply Rle_trans with (2:=AE);apply policy_transport_clamp;lra).
 destruct (policy_transport_multiply t _ tstar _ _ _ TF CF R2 Env CE) as [PF PE].
 destruct (policy_transport_divide _ l2l_six _ _ PF SF ltac:(rewrite SV;lra) ltac:(rewrite SV;exact R3) PE) as [DF DE].
 rewrite SV,(Rabs_pos_eq 6) in DE by lra.
 split;[exact DF|].
 unfold l2l_hardswish_word,l2l_hardswish,l2l_hardswish_carry;cbv zeta;exact DE.
Qed.

(** The stable tanh word of #485 carries an envelope with Lipschitz constant 1. *)
Lemma l2l_tanh_transport : forall a astar E,policy_finite a -> Rabs (fp32_word_real a)<=bpow radix2 60 ->
 Rabs (fp32_word_real a-astar)<=E ->
 policy_finite (l2_tanh_word a) /\ Rabs (fp32_word_real (l2_tanh_word a)-tanh astar)<=E+l2_tanh_own (fp32_word_real a).
Proof.
 intros a astar E AF Big Env.
 destruct (l2_tanh_word_error a AF Big) as [F Own].
 split;[exact F|].
 pose proof (policy_activation_transport tanh 1 _ astar (fp32_word_real a) E _ ltac:(lra) policy_tanh_lipschitz Env Own);lra.
Qed.

(** ** #43: TF32 conv, [+ conv_bias], the 2 x 2 x 2 max pool, the channel logsumexp, relu *)
(** At one output position: channel [c] pools the lanes [lane c l] ([l <= 7]) of the conv words [y]. *)
Definition l2l43_pooled (y cb:nat->Z) (lane:nat->nat->nat) (c:nat) : Z :=
 l2n_max_word 7 (fun l=>policy_add (y (lane c l)) (cb c)).
Definition l2l43_out n (y cb:nat->Z) lane m : Z := l2l_relu_word (l2l_lse n (l2l43_pooled y cb lane) m).
Definition l2l43_exact n (X:nat->R) (cb:nat->Z) (lane:nat->nat->nat) : R :=
 Rmax (policy_lse n (fun c=>policy_max_fold 7 (fun l=>X (lane c l)+fp32_word_real (cb c)))) 0.

Theorem l2l43_lse_error : forall n (y cb:nat->Z) (lane:nat->nat->nat) m (X Ey:nat->R) R D,(0<n)%nat -> l2l_side n R ->
 (forall c l,(c<n)%nat -> (l<=7)%nat -> policy_finite (y (lane c l)) /\ policy_finite (cb c) /\
   Rabs (fp32_word_real (y (lane c l))+fp32_word_real (cb c))<=policy_overflow /\
   Rabs (fp32_word_real (y (lane c l))-X (lane c l))<=Ey (lane c l) /\
   Ey (lane c l)+fp32_u*Rabs (fp32_word_real (y (lane c l))+fp32_word_real (cb c))<=D) ->
 policy_row_max n (l2l43_pooled y cb lane) m R ->
 Rabs (fp32_word_real (l2l_log n (l2l43_pooled y cb lane) m)+fp32_word_real m)<=policy_overflow ->
 Rabs (fp32_word_real (l2l43_out n y cb lane m)-l2l43_exact n X cb lane)<=D+l2l_lse_own n R (l2l43_pooled y cb lane) m.
Proof.
 intros n y cb lane m X Ey R D N Side Lanes Row Room.
 assert (Pool:forall c,(c<n)%nat -> Rabs (fp32_word_real (l2l43_pooled y cb lane c)-
   policy_max_fold 7 (fun l=>X (lane c l)+fp32_word_real (cb c)))<=D).
 { intros c C.
   assert (LF:forall l,(l<=7)%nat -> policy_finite (policy_add (y (lane c l)) (cb c))).
   { intros l L;destruct (Lanes c l C L) as [YF [BF [R1 _]]];exact (proj1 (policy_add_relative _ _ YF BF R1)). }
   unfold l2l43_pooled;rewrite (proj2 (l2n_max_word_real 7 _ LF)).
   apply policy_transport_max_fold;intros l L.
   destruct (Lanes c l C L) as [YF [BF [R1 [E1 E2]]]].
   destruct (policy_transport_add_word _ _ _ _ YF BF R1 E1) as [_ E];lra. }
 destruct (l2l_lse_error n (l2l43_pooled y cb lane) m _ R D N Side Row Pool Room) as [EF EE].
 destruct (l2l_relu_word_real _ EF) as [_ RV].
 unfold l2l43_out,l2l43_exact;rewrite RV.
 apply policy_transport_relu;exact EE.
Qed.

(** With the TF32 convolution stage of #486 ([l2n_conv_stage]: [tg_published_exact] under the device premise). *)
Theorem l2l43_chain_error : forall s w x (b oc p:nat->nat) n (y cb:nat->Z) (lane:nat->nat->nat) m R D,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 l2n_conv_related s w x b oc p y -> (0<n)%nat -> l2l_side n R ->
 (forall c l,(c<n)%nat -> (l<=7)%nat -> policy_finite (cb c) /\
   Rabs (fp32_word_real (y (lane c l))+fp32_word_real (cb c))<=policy_overflow /\
   l2n_conv_envelope s w x b oc p (lane c l)+fp32_u*Rabs (fp32_word_real (y (lane c l))+fp32_word_real (cb c))<=D) ->
 policy_row_max n (l2l43_pooled y cb lane) m R ->
 Rabs (fp32_word_real (l2l_log n (l2l43_pooled y cb lane) m)+fp32_word_real m)<=policy_overflow ->
 Rabs (fp32_word_real (l2l43_out n y cb lane m)-l2l43_exact n (l2n_conv_exact s w x b oc p) cb lane)<=
  D+l2l_lse_own n R (l2l43_pooled y cb lane) m.
Proof.
 intros s w x b oc p n y cb lane m R D Terms WV XV WS XS Related N Side Lanes Row Room.
 destruct (l2n_conv_stage s w x b oc p y Terms WV XV WS XS Related) as [YF Conv].
 apply (l2l43_lse_error n y cb lane m _ (l2n_conv_envelope s w x b oc p) R D N Side);[|exact Row|exact Room].
 intros c l C L;destruct (Lanes c l C L) as [BF [R1 E]].
 split;[apply YF|split;[exact BF|split;[exact R1|split;[apply Conv|exact E]]]].
Qed.

(** ** #92: exact conv, [+ conv_bias], GroupNorm, tanh, hardswish, [+ z], the channel logsumexp *)
(** Flat index [i] of the convolution output [[B*C, P]]: channel [l2n_channel C P i], GroupNorm slice [i / Pg]
    ([Pg = (C/G) P] contiguous words). *)
Definition l2l92_z C P (y cb:nat->Z) : nat->Z := fun i=>policy_add (y i) (cb (l2n_channel C P i)).
Definition l2l92_nv C P Pg (y cb mean denom:nat->Z) : nat->Z :=
 fun i=>policy_normalized_word (l2l92_z C P y cb i) (mean (i/Pg)%nat) (denom (i/Pg)%nat).
Definition l2l92_sc C P Pg (y cb mean denom gamma:nat->Z) : nat->Z :=
 fun i=>policy_multiply (l2l92_nv C P Pg y cb mean denom i) (gamma (l2n_channel C P i)).
Definition l2l92_a C P Pg (y cb mean denom gamma beta:nat->Z) : nat->Z :=
 fun i=>policy_add (l2l92_sc C P Pg y cb mean denom gamma i) (beta (l2n_channel C P i)).
Definition l2l92_r C P Pg (y cb mean denom gamma beta:nat->Z) : nat->Z :=
 fun i=>policy_add (l2l_hardswish_word (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i))) (l2l92_z C P y cb i).
Definition l2l92_out C P Pg (y cb mean denom gamma beta:nat->Z) (m:nat->Z) (o:nat) : Z :=
 l2l_lse C (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o).

Definition l2l92_stages (eps:R) C P Pg (y cb mean denom gamma:nat->Z) (B:nat->R) (beta:nat->Z) : list policy_stage :=
 let ch:=fun (v:nat->Z) i=>v (l2n_channel C P i) in
 [l2n_add_stage (l2n_real (ch cb)) (fun i=>fp32_u*Rabs (fp32_word_real (y i)+fp32_word_real (ch cb i)));
  {|policy_stage_exact:=policy_norm_exact eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit l2n_zero;
    policy_stage_carry:=fun E i=>policy_norm_carry eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit
      (l2n_real (l2l92_z C P y cb)) E i+B i|};
  l2n_scale_stage (l2n_real (ch gamma))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2l92_nv C P Pg y cb mean denom i)*fp32_word_real (ch gamma i))+policy_tiny);
  l2n_add_stage (l2n_real (ch beta))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2l92_sc C P Pg y cb mean denom gamma i)+fp32_word_real (ch beta i)))].

(** The exact real chain: [X] the exact convolution; [astar] the exact GroupNorm affine words, [zstar = X + cb]. *)
Definition l2l92_astar eps C P Pg y cb mean denom gamma B beta (X:nat->R) : nat->R :=
 policy_chain_exact (l2l92_stages eps C P Pg y cb mean denom gamma B beta) X.
Definition l2l92_rstar eps C P Pg y cb mean denom gamma B beta (X:nat->R) : nat->R :=
 fun i=>l2l_hardswish (tanh (l2l92_astar eps C P Pg y cb mean denom gamma B beta X i))+
  (X i+fp32_word_real (cb (l2n_channel C P i))).
Definition l2l92_exact eps C P Pg y cb mean denom gamma B beta X (o:nat) : R :=
 policy_lse C (fun c=>l2l92_rstar eps C P Pg y cb mean denom gamma B beta X (l2n_lane C P o c)).

(** The element envelope of [r] from the input envelope [E0] of the convolution words. *)
Definition l2l92_Er eps C P Pg y cb mean denom gamma B beta (E0:nat->R) (i:nat) : R :=
 let a:=l2l92_a C P Pg y cb mean denom gamma beta i in
 let Ea:=policy_chain_carry (l2l92_stages eps C P Pg y cb mean denom gamma B beta) E0 i in
 let Et:=Ea+l2_tanh_own (fp32_word_real a) in
 let Ez:=E0 i+fp32_u*Rabs (fp32_word_real (y i)+fp32_word_real (cb (l2n_channel C P i))) in
 let h:=l2l_hardswish_word (l2_tanh_word a) in
 l2l_hardswish_carry (l2_tanh_word a) Et+Ez+fp32_u*Rabs (fp32_word_real h+fp32_word_real (l2l92_z C P y cb i)).

Theorem l2l92_element_error : forall (y cb mean denom gamma beta:nat->Z) (eps:R) C P Pg (B X E0:nat->R),
 (0<Pg)%nat -> 0<eps ->
 (forall i,policy_finite (y i)) -> policy_envelope (l2n_real y) X E0 ->
 (forall c,policy_finite (cb c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 (forall i,Rabs (fp32_word_real (y i)+fp32_word_real (cb (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_nv C P Pg y cb mean denom i)*fp32_word_real (gamma (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_sc C P Pg y cb mean denom gamma i)+fp32_word_real (beta (l2n_channel C P i)))<=
    policy_overflow /\
   Rabs (fp32_word_real (l2l92_a C P Pg y cb mean denom gamma beta i))<=bpow radix2 60 /\
   l2l_hardswish_room (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)) /\
   Rabs (fp32_word_real (l2l_hardswish_word (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)))+
     fp32_word_real (l2l92_z C P y cb i))<=policy_overflow) ->
 (forall i,policy_finite (l2l92_nv C P Pg y cb mean denom i)) ->
 policy_envelope (l2n_real (l2l92_nv C P Pg y cb mean denom))
  (policy_norm_exact eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit l2n_zero (l2n_real (l2l92_z C P y cb))) B ->
 forall i,policy_finite (l2l92_r C P Pg y cb mean denom gamma beta i) /\
  Rabs (fp32_word_real (l2l92_r C P Pg y cb mean denom gamma beta i)-l2l92_rstar eps C P Pg y cb mean denom gamma B beta X i)<=
   l2l92_Er eps C P Pg y cb mean denom gamma B beta E0 i.
Proof.
 intros y cb mean denom gamma beta eps C P Pg B X E0 PG E YF Conv Params Room NVF Budget.
 set (ch:=fun (v:nat->Z) i=>v (l2n_channel C P i)).
 assert (ZF:forall i,policy_finite (l2l92_z C P y cb i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [Bi _].
   exact (proj1 (policy_add_relative _ _ (YF i) Bi (proj1 (Room i)))). }
 assert (SF:forall i,policy_finite (l2l92_sc C P Pg y cb mean denom gamma i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [_ [Gi _]].
   exact (proj1 (policy_multiply_error _ _ (NVF i) Gi (proj1 (proj2 (Room i))))). }
 assert (AF:forall i,policy_finite (l2l92_a C P Pg y cb mean denom gamma beta i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [_ [_ Bi]].
   exact (proj1 (policy_add_relative _ _ (SF i) Bi (proj1 (proj2 (proj2 (Room i)))))). }
 assert (Chain:policy_chain (l2l92_stages eps C P Pg y cb mean denom gamma B beta) (l2n_real y)
   (l2n_real (l2l92_a C P Pg y cb mean denom gamma beta))).
 { unfold l2l92_stages;cbv zeta.
   eapply PolicyChainStep;[apply (l2n_add_carries y (ch cb));intros i;destruct (Params (l2n_channel C P i));
     split;[apply YF|split;[assumption|apply Room]]|].
   eapply PolicyChainStep.
   { apply (policy_norm_budget_stage eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit l2n_zero
       (l2n_real (l2l92_z C P y cb)) (l2n_real (l2l92_nv C P Pg y cb mean denom)) B E PG PG Budget). }
   eapply PolicyChainStep;[apply (l2n_scale_carries (l2l92_nv C P Pg y cb mean denom) (ch gamma));intros i;
     destruct (Params (l2n_channel C P i)) as [_ [Gi _]];split;[apply NVF|split;[exact Gi|apply Room]]|].
   eapply PolicyChainStep;[apply (l2n_add_carries (l2l92_sc C P Pg y cb mean denom gamma) (ch beta));intros i;
     destruct (Params (l2n_channel C P i)) as [_ [_ Bi]];split;[apply SF|split;[exact Bi|apply Room]]|].
   apply PolicyChainEnd. }
 pose proof (policy_chain_error _ _ _ Chain _ _ Conv) as Aenv.
 intros i.
 destruct (Room i) as [R1 [R2 [R3 [R4 [R5 R6]]]]].
 destruct (l2l_tanh_transport _ _ _ (AF i) R4 (Aenv i)) as [TF TE].
 destruct (l2l_hardswish_transport _ _ _ TF R5 TE) as [HF HE].
 destruct (Params (l2n_channel C P i)) as [Bi _].
 destruct (policy_transport_add_word (y i) (cb (l2n_channel C P i)) (X i) (E0 i) (YF i) Bi R1 (Conv i)) as [_ ZE].
 destruct (policy_transport_add _ _ _ _ _ _ HF (ZF i) R6 HE ZE) as [RF RE].
 split;[exact RF|].
 unfold l2l92_r,l2l92_rstar,l2l92_Er,l2l92_astar;cbv zeta.
 unfold l2l92_z in RE|-*;exact RE.
Qed.

(** The output at position [o]: the channel logsumexp of the lanes [l2n_lane C P o c]. The conv words are fma
    chains ([policy_fma_chain_error]: [E0 = l2_conv_envelope8], the exact [X = policy_product_sum]). *)
Theorem l2l92_chain_error : forall (a b:nat->nat->Z) K (y cb mean denom gamma beta m:nat->Z) (eps:R) C P Pg (B:nat->R) R D,
 (forall i,y i=policy_fma_chain (a i) (b i) K) ->
 (forall i k,(k<K)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) -> (forall i,l2_conv_room8 (a i) (b i) K) ->
 (0<C)%nat -> (0<Pg)%nat -> 0<eps -> l2l_side C R ->
 (forall c,policy_finite (cb c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 (forall i,Rabs (fp32_word_real (y i)+fp32_word_real (cb (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_nv C P Pg y cb mean denom i)*fp32_word_real (gamma (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2l92_sc C P Pg y cb mean denom gamma i)+fp32_word_real (beta (l2n_channel C P i)))<=
    policy_overflow /\
   Rabs (fp32_word_real (l2l92_a C P Pg y cb mean denom gamma beta i))<=bpow radix2 60 /\
   l2l_hardswish_room (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)) /\
   Rabs (fp32_word_real (l2l_hardswish_word (l2_tanh_word (l2l92_a C P Pg y cb mean denom gamma beta i)))+
     fp32_word_real (l2l92_z C P y cb i))<=policy_overflow) ->
 (forall i,policy_finite (l2l92_nv C P Pg y cb mean denom i)) ->
 policy_envelope (l2n_real (l2l92_nv C P Pg y cb mean denom))
  (policy_norm_exact eps (policy_contiguous Pg) (policy_contiguous Pg) l2n_unit l2n_zero (l2n_real (l2l92_z C P y cb))) B ->
 forall o,(forall c,(c<C)%nat ->
   l2l92_Er eps C P Pg y cb mean denom gamma B beta (fun i=>l2_conv_envelope8 (a i) (b i) K) (l2n_lane C P o c)<=D) ->
 policy_row_max C (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o) R ->
 Rabs (fp32_word_real (l2l_log C (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o))+
   fp32_word_real (m o))<=policy_overflow ->
 Rabs (fp32_word_real (l2l92_out C P Pg y cb mean denom gamma beta m o)-
   l2l92_exact eps C P Pg y cb mean denom gamma B beta (fun i=>policy_product_sum (a i) (b i) K) o)<=
  D+l2l_lse_own C R (fun c=>l2l92_r C P Pg y cb mean denom gamma beta (l2n_lane C P o c)) (m o).
Proof.
 intros a b K y cb mean denom gamma beta m eps C P Pg B R D Words Terms Rooms N PG E Side Params Room NVF Budget o Dv Row Lr.
 assert (YF:forall i,policy_finite (y i)) by (intros i;rewrite Words;exact (proj1 (policy_fma_chain_error _ _ K (Terms i) (Rooms i)))).
 assert (Conv:policy_envelope (l2n_real y) (fun i=>policy_product_sum (a i) (b i) K) (fun i=>l2_conv_envelope8 (a i) (b i) K)).
 { intros i;unfold l2n_real;rewrite Words.
   exact (proj2 (policy_fma_chain_error _ _ K (Terms i) (Rooms i))). }
 destruct (l2l_lse_error C _ (m o) (fun c=>l2l92_rstar eps C P Pg y cb mean denom gamma B beta
   (fun i=>policy_product_sum (a i) (b i) K) (l2n_lane C P o c)) R D N Side Row) as [_ OE];[|exact Lr|].
 - intros c Cc;destruct (l2l92_element_error y cb mean denom gamma beta eps C P Pg B _ _ PG E YF Conv Params Room NVF
     Budget (l2n_lane C P o c)) as [_ RE];pose proof (Dv c Cc);lra.
 - exact OE.
Qed.
