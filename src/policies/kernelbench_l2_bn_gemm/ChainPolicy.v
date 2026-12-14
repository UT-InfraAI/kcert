(** * End-to-end bounds of the KernelBench L2 GEMM + BatchNorm chains #41 and #97 against the exact real chains (#495).

    The pipelines (bench/problems/kernelbench_l2_gemm, problems [p41], [p97]) compute, at the flat index [i] of the
    [M, C] GEMM output (column [c = i mod C]):
    - the exact ordered FP32 GEMM word plus the Linear bias, [z i = l2_linear (a i) (b i) K (bias c)]
      (kernelbench_l2_sigmoid_gemm/ChainPolicy.v), within [l2_linear_envelope] of the exact [x W^T + b];
    - the BatchNorm1d training statistics of each column [c] over its [M] words [z (j C + c)], in two passes
      (kernelbench_l2_gemm [column_statistics], #480):
      - [t1 c], an FP32 sum of the column words; the mean word [m c = t1 c / D];
      - [t2 c], an FP32 sum of the words [(z - m c) * (z - m c)] ([policy_moment_square] with shift [m c]);
        the denominator word [d c = sqrt (t2 c / D + eps)];
    - the normalized word [(z i - m c) / d c] ([policy_normalized_word]), then [* gamma c] and [+ beta c];
    - #41: the GELU word of #485 ([l2_gelu_word], the declared erf), then ReLU;
    - #97: [+ bias2], [/ dv] ([dv] the word of the Model's [divide_value]) and the swish [q * sigmoid q] with the
      stable sigmoid word of #485 ([l2_sigmoid_word], the declared exp).

    (a) The two-pass statistics ([l2bn_two_pass_mean], [l2bn_two_pass_scale]). The sums enter only through the
    premises [|t1 - sum z| <= A1] and [|t2 - sum q| <= A2], as in PolicyMoments.v (#490). The mean word is within
    [Dmu = A1/n + u |t1/n| + 2^-150] of the mean of the words. With the shift [m] the second moment
    [sum (z - m)^2 / n] is [variance + (mean - m)^2] ([policy_shifted_variance]), so the computed variance word is
    within [policy_second_error + Dmu^2] of the variance; the scale error then follows as in
    [policy_moments_scale]. [l2bn_norm_budget] gives the normalized word's budget by [policy_moments_normalize].

    (b) The chains ([l2bn41_chain_error], [l2bn97_chain_error]). [policy_chain_error] composes, from the GEMM
    envelope: the normalization as the budget stage [policy_norm_budget_stage] (column groups [l2bn_columns], the
    batch-norm grouping at [P = 1]: [l2bn_columns_batch_norm]), the [gamma] and [beta] transports, then the GELU
    transport ([l2_gelu_transport], Lipschitz 13/10) and ReLU, or the bias, division and swish transports
    ([l2_sigmoid_transport], [policy_transport_multiply]). [l2bn41_exact_model] and [l2bn97_exact_model] state the
    exact chains in the Model's own terms.

    The premises are the library's no-overflow premises [|.| <= 2^127] on each operation, [|v| <= 2^60] before the
    GELU, [0 <= t2 / D] (the computed second-moment word), [0 < eps] and the finiteness of the caller words. The
    words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (kernelbench_l2_gemm/run.py), not proved from the source text (as for #1, #31, #485 and #486). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz Arith.PeanoNat.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations
 PolicyNormalization PolicyMoments.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_sigmoid_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
Import ListNotations.
Open Scope R_scope.

(** ** The two-pass statistics of one group *)
Definition l2bn_mean_word (t1 count:Z) : Z := policy_divide t1 count.
Definition l2bn_denom_word (t2 count eps:Z) : Z := policy_sqrt (policy_add (policy_divide t2 count) eps).
Definition l2bn_mean_error (n:nat) (A1 t1:R) : R := A1/INR n+fp32_u*Rabs (t1/INR n)+policy_tiny.
Definition l2bn_scale_error (n:nat) (A2 Sa2 t2 Dmu sec eps sh S:R) : R :=
 fp32_u*sqrt sh+policy_tiny+(policy_second_error n A2 Sa2 t2+Dmu*Dmu+fp32_u*(sec+eps))/S.

(** The premises of one group of [n] words [z j]: the sums [t1], [t2] within [A1], [A2] of the exact sums of
    the words and of the computed squared deviations from the mean word. *)
Definition l2bn_premises (n:nat) (z:nat->Z) (t1 t2 count eps:Z) (A1 A2:R) : Prop :=
 (0<n)%nat /\ policy_finite t1 /\ policy_finite t2 /\ policy_finite count /\ policy_finite eps /\
 fp32_word_real count=INR n /\ 0<fp32_word_real eps /\
 (forall j,(j<n)%nat -> policy_finite (z j) /\ Rabs (policy_shifted z (l2bn_mean_word t1 count) j)<=policy_overflow /\
   Rabs (fp32_word_real (policy_moment_term z (l2bn_mean_word t1 count) j)*
     fp32_word_real (policy_moment_term z (l2bn_mean_word t1 count) j))<=policy_overflow) /\
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (z j)))<=A1 /\
 Rabs (fp32_word_real t2-policy_sum n (fun j=>fp32_word_real (policy_moment_square z (l2bn_mean_word t1 count) j)))<=A2 /\
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow /\
 Rabs (fp32_word_real t2/fp32_word_real count)<=policy_overflow /\
 0<=fp32_word_real (policy_divide t2 count) /\
 Rabs (fp32_word_real (policy_divide t2 count)+fp32_word_real eps)<=policy_overflow.

Theorem l2bn_two_pass_mean : forall n (z:nat->Z) t1 count A1,(0<n)%nat ->
 policy_finite t1 -> policy_finite count -> fp32_word_real count=INR n ->
 Rabs (fp32_word_real t1-policy_sum n (fun j=>fp32_word_real (z j)))<=A1 ->
 Rabs (fp32_word_real t1/fp32_word_real count)<=policy_overflow ->
 policy_finite (l2bn_mean_word t1 count) /\
 Rabs (fp32_word_real (l2bn_mean_word t1 count)-policy_mean n (fun j=>fp32_word_real (z j)))<=
  l2bn_mean_error n A1 (fp32_word_real t1).
Proof.
 intros n z t1 count A1 N T C Count Sum Room.
 pose proof (policy_group_count n N) as NP.
 destruct (policy_divide_error t1 count T C ltac:(rewrite Count;lra) Room) as [F [_ E]].
 split;[exact F|].
 rewrite Count in E.
 set (s:=policy_sum n (fun j=>fp32_word_real (z j))) in *.
 assert (Scaled:Rabs (fp32_word_real t1/INR n-s/INR n)<=A1/INR n).
 { replace (fp32_word_real t1/INR n-s/INR n) with ((fp32_word_real t1-s)*/INR n) by (field;lra).
   rewrite Rabs_mult,(Rabs_pos_eq (/INR n)) by (left;apply Rinv_0_lt_compat;lra).
   unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Sum]. }
 unfold l2bn_mean_word,l2bn_mean_error,policy_mean;fold s.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide t1 count)) (fp32_word_real t1/INR n) (s/INR n));lra.
Qed.

Theorem l2bn_two_pass_scale : forall n (z:nat->Z) t1 t2 count eps A1 A2,
 l2bn_premises n z t1 t2 count eps A1 A2 ->
 policy_finite (l2bn_denom_word t2 count eps) /\ 0<fp32_word_real (l2bn_denom_word t2 count eps) /\
 Rabs (fp32_word_real (l2bn_denom_word t2 count eps)-policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j)))<=
  l2bn_scale_error n A2
   (policy_sum n (fun j=>policy_shifted z (l2bn_mean_word t1 count) j*policy_shifted z (l2bn_mean_word t1 count) j))
   (fp32_word_real t2) (l2bn_mean_error n A1 (fp32_word_real t1)) (fp32_word_real (policy_divide t2 count))
   (fp32_word_real eps) (fp32_word_real (policy_add (policy_divide t2 count) eps))
   (policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j))).
Proof.
 intros n z t1 t2 count eps A1 A2 [N [T1 [T2 [C [Ep [Count [EpsPos [Words [S1 [S2 [R1 [R2 [Sec0 RS]]]]]]]]]]]]].
 unfold l2bn_denom_word.
 pose proof (policy_group_count n N) as NP.
 pose proof policy_constants_positive as [U [Tiny _]].
 assert (UB:fp32_u<1/1000) by (rewrite fp32_u_value;lra).
 destruct (l2bn_two_pass_mean n z t1 count A1 N T1 C Count S1 R1) as [MF ME].
 set (m:=l2bn_mean_word t1 count) in *.
 destruct (policy_moments_second n z m t2 count A2 N MF T2 C Count Words S2 R2) as [SecF SecE].
 set (sec:=policy_divide t2 count) in *.
 set (Sa2:=policy_sum n (fun j=>policy_shifted z m j*policy_shifted z m j)) in *.
 set (Esec:=policy_second_error n A2 Sa2 (fp32_word_real t2)) in *.
 set (Dmu:=l2bn_mean_error n A1 (fp32_word_real t1)) in *.
 assert (Alpha:policy_sum n (policy_shifted z m)/INR n=policy_mean n (fun j=>fp32_word_real (z j))-fp32_word_real m)
  by (apply policy_shifted_sum,N).
 assert (Var:policy_variance n (fun j=>fp32_word_real (z j))=
   Sa2/INR n-(policy_sum n (policy_shifted z m)/INR n)*(policy_sum n (policy_shifted z m)/INR n))
  by (apply policy_shifted_variance,N).
 set (alpha:=policy_sum n (policy_shifted z m)/INR n) in *.
 set (sigma2:=policy_variance n (fun j=>fp32_word_real (z j))) in *.
 assert (S0:0<=sigma2) by (apply policy_variance_nonneg,N).
 assert (AD:alpha*alpha<=Dmu*Dmu).
 { assert (AA:Rabs alpha<=Dmu) by (rewrite Alpha,Rabs_minus_sym;exact ME).
   pose proof (Rabs_pos alpha);pose proof (Rsqr_abs alpha) as Sq;unfold Rsqr in Sq;nra. }
 assert (A0:0<=alpha*alpha) by nra.
 assert (SecVar:Rabs (fp32_word_real sec-sigma2)<=Esec+Dmu*Dmu).
 { rewrite Var.
   replace (fp32_word_real sec-(Sa2/INR n-alpha*alpha)) with ((fp32_word_real sec-Sa2/INR n)+alpha*alpha) by ring.
   pose proof (Rabs_triang (fp32_word_real sec-Sa2/INR n) (alpha*alpha)) as Tr.
   rewrite (Rabs_pos_eq (alpha*alpha)) in Tr by lra;lra. }
 destruct (policy_add_relative sec eps SecF Ep RS) as [ShF [_ ShE]].
 set (sh:=policy_add sec eps) in *.
 rewrite (Rabs_pos_eq (fp32_word_real sec+fp32_word_real eps)) in ShE by lra.
 assert (Sh0:0<fp32_word_real sh) by (apply policy_abs_bounds in ShE;nra).
 set (S:=policy_scale (fp32_word_real eps) n (fun j=>fp32_word_real (z j))) in *.
 assert (SP:0<S) by (apply policy_scale_positive;[exact N|exact EpsPos]).
 assert (SS:S*S=sigma2+fp32_word_real eps) by (apply policy_scale_square;[exact N|lra]).
 assert (ShExact:Rabs (fp32_word_real sh-(sigma2+fp32_word_real eps))<=
   Esec+Dmu*Dmu+fp32_u*(fp32_word_real sec+fp32_word_real eps)).
 { pose proof (policy_abs_sub_triangle (fp32_word_real sh) (fp32_word_real sec+fp32_word_real eps) (sigma2+fp32_word_real eps)).
   replace (fp32_word_real sec+fp32_word_real eps-(sigma2+fp32_word_real eps)) with (fp32_word_real sec-sigma2) in * by ring;lra. }
 assert (Root:Rabs (sqrt (fp32_word_real sh)-S)<=(Esec+Dmu*Dmu+fp32_u*(fp32_word_real sec+fp32_word_real eps))/S).
 { pose proof (sqrt_pos (fp32_word_real sh)) as R0.
   pose proof (sqrt_sqrt (fp32_word_real sh) ltac:(lra)) as RR.
   replace (sqrt (fp32_word_real sh)-S) with ((fp32_word_real sh-(sigma2+fp32_word_real eps))/(sqrt (fp32_word_real sh)+S))
    by (rewrite <-SS,<-RR at 1;field;lra).
   unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/(sqrt (fp32_word_real sh)+S))) by (left;apply Rinv_0_lt_compat;lra).
   apply Rmult_le_compat;[apply Rabs_pos|left;apply Rinv_0_lt_compat;lra|exact ShExact|apply Rinv_le_contravar;lra]. }
 destruct (policy_sqrt_error sh ShF ltac:(lra)) as [DF [_ DE]].
 assert (DenPos:0<fp32_word_real (policy_sqrt sh)).
 { destruct (policy_sqrt_error sh ShF ltac:(lra)) as [_ [Value _]];rewrite Value.
   assert (Normal:bpow radix2 (-126)<=Rabs (sqrt (fp32_word_real sh))).
   { rewrite Rabs_pos_eq by apply sqrt_pos.
     assert (Small:bpow radix2 (-149)<=fp32_word_real sh).
     { apply (generic_format_ge_bpow radix2 (FLT_exp (-149) 24));[intros e;unfold FLT_exp;lia|exact Sh0|apply policy_word_format]. }
     assert (Pow:bpow radix2 (-126)*bpow radix2 (-126)<=bpow radix2 (-149)) by (rewrite <-bpow_plus;apply bpow_le;lia).
     pose proof (bpow_ge_0 radix2 (-126)).
     rewrite <-(sqrt_square (bpow radix2 (-126))) by lra;apply sqrt_le_1_alt;lra. }
   pose proof (fp32_round_normal_error _ Normal) as E;rewrite (Rabs_pos_eq (sqrt (fp32_word_real sh))) in E by apply sqrt_pos.
   apply policy_abs_bounds in E.
   assert (0<sqrt (fp32_word_real sh)) by (apply sqrt_lt_R0;lra).
   nra. }
 split;[exact DF|split;[exact DenPos|]].
 unfold l2bn_scale_error;fold Esec.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_sqrt sh)) (sqrt (fp32_word_real sh)) S);lra.
Qed.

(** ** The column groups of an [M, C] tensor *)
Definition l2bn_columns (M C:nat) : policy_grouping :=
 {|policy_group_size:=M;policy_group_member:=fun c j=>(j*C+c)%nat;policy_group_of:=fun i=>(i mod C)%nat|}.
(** They are the batch-norm grouping of PolicyNormalization.v with [P = 1]. *)
Lemma l2bn_columns_batch_norm : forall M C,
 policy_group_size (l2bn_columns M C)=policy_group_size (policy_batch_norm_grouping M C 1) /\
 (forall c j,policy_group_member (l2bn_columns M C) c j=policy_group_member (policy_batch_norm_grouping M C 1) c j) /\
 (forall i,policy_group_of (l2bn_columns M C) i=policy_group_of (policy_batch_norm_grouping M C 1) i).
Proof.
 intros M C;unfold l2bn_columns,policy_batch_norm_grouping;
  cbn [policy_group_size policy_group_member policy_group_of];split;[lia|split].
 - intros c j;rewrite ?Nat.div_1_r,?Nat.mod_1_r;lia.
 - intros i;rewrite ?Nat.div_1_r;reflexivity.
Qed.
Lemma l2bn_columns_member : forall M C i,(0<C)%nat -> (i<M*C)%nat ->
 policy_group_member (l2bn_columns M C) (policy_group_of (l2bn_columns M C) i) (i/C)=i /\
 (i/C<policy_group_size (l2bn_columns M C))%nat.
Proof.
 intros M C i CP I;unfold l2bn_columns;cbn [policy_group_size policy_group_member policy_group_of];split;[pose proof (Nat.div_mod_eq i C);lia|apply Nat.Div0.div_lt_upper_bound;lia].
Qed.

Definition l2bn_column (C:nat) (z:nat->Z) (c:nat) : nat->Z := fun j=>z (j*C+c)%nat.
Definition l2bn_mean (C:nat) (t1:nat->Z) (count:Z) (i:nat) : Z := l2bn_mean_word (t1 (i mod C)%nat) count.
Definition l2bn_denom (C:nat) (t2:nat->Z) (count eps:Z) (i:nat) : Z := l2bn_denom_word (t2 (i mod C)%nat) count eps.
Definition l2bn_nv (C:nat) (z t1 t2:nat->Z) (count eps:Z) : nat->Z :=
 fun i=>policy_normalized_word (z i) (l2bn_mean C t1 count i) (l2bn_denom C t2 count eps i).

(** Every column satisfies [l2bn_premises]; every element has room for its difference and quotient. *)
Definition l2bn_stat_premises (M C:nat) (z t1 t2:nat->Z) (count eps:Z) (A1 A2:nat->R) : Prop :=
 (forall c,(c<C)%nat -> l2bn_premises M (l2bn_column C z c) (t1 c) (t2 c) count eps (A1 c) (A2 c)) /\
 (forall i,policy_finite (z i) /\ Rabs (fp32_word_real (z i)-fp32_word_real (l2bn_mean C t1 count i))<=policy_overflow /\
   Rabs (fp32_word_real (policy_subtract (z i) (l2bn_mean C t1 count i))/
     fp32_word_real (l2bn_denom C t2 count eps i))<=policy_overflow).

(** The budget of the normalized word against the exact normalization of the words [z] it read. *)
Definition l2bn_budget (M C:nat) (z t1 t2:nat->Z) (count eps:Z) (A1 A2:nat->R) : nat->R :=
 fun i=>let c:=(i mod C)%nat in let zc:=l2bn_column C z c in let m:=l2bn_mean_word (t1 c) count in
  let S:=policy_scale (fp32_word_real eps) M (fun j=>fp32_word_real (zc j)) in
  let Dmu:=l2bn_mean_error M (A1 c) (fp32_word_real (t1 c)) in
  policy_normalize_error (fp32_word_real (z i)) (fp32_word_real m) (fp32_word_real (l2bn_denom_word (t2 c) count eps))
   (fp32_word_real (policy_subtract (z i) m)) Dmu
   (l2bn_scale_error M (A2 c) (policy_sum M (fun j=>policy_shifted zc m j*policy_shifted zc m j)) (fp32_word_real (t2 c))
     Dmu (fp32_word_real (policy_divide (t2 c) count)) (fp32_word_real eps)
     (fp32_word_real (policy_add (policy_divide (t2 c) count) eps)) S) S.

Theorem l2bn_norm_budget : forall M C (z t1 t2:nat->Z) count eps (A1 A2:nat->R),(0<C)%nat ->
 l2bn_stat_premises M C z t1 t2 count eps A1 A2 ->
 (forall i,policy_finite (l2bn_nv C z t1 t2 count eps i)) /\
 policy_envelope (l2n_real (l2bn_nv C z t1 t2 count eps))
  (policy_norm_exact (fp32_word_real eps) (l2bn_columns M C) (l2bn_columns M C) l2n_unit l2n_zero (l2n_real z))
  (l2bn_budget M C z t1 t2 count eps A1 A2).
Proof.
 intros M C z t1 t2 count eps A1 A2 CP [Columns Words].
 assert (Each:forall i,policy_finite (l2bn_nv C z t1 t2 count eps i) /\
   Rabs (fp32_word_real (l2bn_nv C z t1 t2 count eps i)-
     policy_norm_exact (fp32_word_real eps) (l2bn_columns M C) (l2bn_columns M C) l2n_unit l2n_zero (l2n_real z) i)<=
   l2bn_budget M C z t1 t2 count eps A1 A2 i).
 { intros i;set (c:=(i mod C)%nat).
   assert (Cc:(c<C)%nat) by (apply Nat.mod_upper_bound;lia).
   pose proof (Columns c Cc) as Prem.
   destruct Prem as [N [T1 [_ [Co [_ [Count [EpsPos [_ [S1 [_ [R1 _]]]]]]]]]]].
   destruct (l2bn_two_pass_mean M (l2bn_column C z c) (t1 c) count (A1 c) N T1 Co Count S1 R1) as [MF ME].
   destruct (l2bn_two_pass_scale M (l2bn_column C z c) (t1 c) (t2 c) count eps (A1 c) (A2 c) (Columns c Cc)) as [DF [DP DE]].
   destruct (Words i) as [ZF [W1 W2]].
   assert (SP:0<policy_scale (fp32_word_real eps) M (fun j=>fp32_word_real (l2bn_column C z c j)))
    by (apply policy_scale_positive;[exact N|exact EpsPos]).
   destruct (policy_moments_normalize (z i) (l2bn_mean_word (t1 c) count) (l2bn_denom_word (t2 c) count eps) _ _ _ _
     ZF MF DF DP SP ME DE W1 W2) as [NF NE].
   split;[exact NF|].
   unfold policy_norm_exact,policy_norm_value,policy_group_values,l2n_unit,l2n_zero,l2n_real,l2bn_columns.
   cbn [policy_group_size policy_group_member policy_group_of];fold c.
   rewrite Rmult_1_l,Rplus_0_r.
   exact NE. }
 split;[intros i;exact (proj1 (Each i))|intros i;exact (proj2 (Each i))].
Qed.

Lemma l2bn_chain_exact_app : forall first second x,
 policy_chain_exact (first++second) x=policy_chain_exact second (policy_chain_exact first x).
Proof. induction first as [|s rest IH];intros second x;cbn;[reflexivity|apply IH]. Qed.

(** ** The stages after the normalization *)
Definition l2bn_ch (C:nat) (v:nat->Z) : nat->Z := fun i=>v (i mod C)%nat.

Definition l2bn_gelu_stage (x:nat->Z) : policy_stage :=
 {|policy_stage_exact:=fun v i=>policy_gelu_erf (v i);
   policy_stage_carry:=fun E i=>13/10*E i+l2_gelu_own (fp32_word_real (x i))|}.
Lemma l2bn_gelu_carries : forall x:nat->Z,(forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i))<=bpow radix2 60) ->
 policy_stage_carries (l2bn_gelu_stage x) (l2n_real x) (l2n_real (fun i=>l2_gelu_word (x i))).
Proof.
 intros x Words xstar E Envelope i;cbn.
 destruct (Words i) as [X B].
 destruct (l2_gelu_transport (x i) (xstar i) (E i) X B (Envelope i)) as [_ T];exact T.
Qed.

Lemma l2bn_relu_carries : forall x:nat->Z,(forall i,policy_finite (x i)) ->
 policy_stage_carries l2_relu_stage (l2n_real x) (l2n_real (fun i=>l2_relu_word (x i))).
Proof. intros x Words;exact (l2_relu_carries x Words). Qed.

Definition l2bn_div_stage (d:R) (rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i/d;policy_stage_carry:=fun E i=>E i/Rabs d+rounding i|}.
Lemma l2bn_div_carries : forall (x:nat->Z) (dv:Z),policy_finite dv -> fp32_word_real dv<>0 ->
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i)/fp32_word_real dv)<=policy_overflow) ->
 policy_stage_carries (l2bn_div_stage (fp32_word_real dv) (fun i=>fp32_u*Rabs (fp32_word_real (x i)/fp32_word_real dv)+policy_tiny))
  (l2n_real x) (l2n_real (fun i=>policy_divide (x i) dv)).
Proof.
 intros x dv D Nonzero Words xstar E Envelope i.
 unfold l2bn_div_stage;cbn [policy_stage_exact policy_stage_carry].
 destruct (Words i) as [X R].
 destruct (policy_transport_divide (x i) dv (xstar i) (E i) X D Nonzero R (Envelope i)) as [_ T].
 unfold l2n_real;lra.
Qed.

(** The swish [v * sigmoid v] of one perturbed word. *)
Definition l2bn_swish_stage (x:nat->Z) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i*policy_sigmoid (v i);
   policy_stage_carry:=fun E i=>
    Rabs (fp32_word_real (x i))*(E i/4+l2_sigmoid_own)+Rabs (fp32_word_real (l2_sigmoid_word (x i)))*E i+
    E i*(E i/4+l2_sigmoid_own)+fp32_u*Rabs (fp32_word_real (x i)*fp32_word_real (l2_sigmoid_word (x i)))+policy_tiny|}.
Lemma l2bn_swish_carries : forall x:nat->Z,
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i))<=policy_overflow /\
   Rabs (fp32_word_real (x i)*fp32_word_real (l2_sigmoid_word (x i)))<=policy_overflow) ->
 policy_stage_carries (l2bn_swish_stage x) (l2n_real x) (l2n_real (fun i=>policy_multiply (x i) (l2_sigmoid_word (x i)))).
Proof.
 intros x Words xstar E Envelope i;cbn.
 destruct (Words i) as [X [R RQ]].
 destruct (l2_sigmoid_transport (x i) (xstar i) (E i) X R (Envelope i)) as [SF S].
 destruct (policy_transport_multiply (x i) (l2_sigmoid_word (x i)) (xstar i) (policy_sigmoid (xstar i)) (E i)
   (E i/4+l2_sigmoid_own) X SF RQ (Envelope i) S) as [_ T].
 exact T.
Qed.

(** ** The GEMM, the batch norm and its affine map *)
Definition l2bn_z (a b:nat->nat->Z) K C (bias:nat->Z) : nat->Z := fun i=>l2_linear (a i) (b i) K (bias (i mod C)%nat).
Definition l2bn_x (a b:nat->nat->Z) K C (bias:nat->Z) : nat->R := fun i=>l2_linear_exact (a i) (b i) K (bias (i mod C)%nat).
Definition l2bn_e0 (a b:nat->nat->Z) K C (bias:nat->Z) : nat->R := fun i=>l2_linear_envelope (a i) (b i) K (bias (i mod C)%nat).
Definition l2bn_scaled (C:nat) (nv gamma:nat->Z) : nat->Z := fun i=>policy_multiply (nv i) (gamma (i mod C)%nat).
Definition l2bn_affine (C:nat) (nv gamma beta:nat->Z) : nat->Z :=
 fun i=>policy_add (l2bn_scaled C nv gamma i) (beta (i mod C)%nat).

Definition l2bn_stages (eps:R) (M C:nat) (z nv gamma beta:nat->Z) (B:nat->R) : list policy_stage :=
 [{|policy_stage_exact:=policy_norm_exact eps (l2bn_columns M C) (l2bn_columns M C) l2n_unit l2n_zero;
    policy_stage_carry:=fun E i=>policy_norm_carry eps (l2bn_columns M C) (l2bn_columns M C) l2n_unit (l2n_real z) E i+B i|};
  l2n_scale_stage (l2n_real (l2bn_ch C gamma))
   (fun i=>fp32_u*Rabs (fp32_word_real (nv i)*fp32_word_real (gamma (i mod C)%nat))+policy_tiny);
  l2n_add_stage (l2n_real (l2bn_ch C beta))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2bn_scaled C nv gamma i)+fp32_word_real (beta (i mod C)%nat)))].

(** The exact batch norm of the Model, from the exact GEMM [X]. *)
Definition l2bn_model_bn (eps:R) (M C:nat) (gamma beta:nat->Z) (X:nat->R) (i:nat) : R :=
 fp32_word_real (gamma (i mod C)%nat)*
  ((X i-policy_mean M (fun j=>X (j*C+i mod C)%nat))/policy_scale eps M (fun j=>X (j*C+i mod C)%nat))+
 fp32_word_real (beta (i mod C)%nat).

Lemma l2bn_stages_exact : forall eps M C z nv gamma beta B X i,
 policy_chain_exact (l2bn_stages eps M C z nv gamma beta B) X i=l2bn_model_bn eps M C gamma beta X i.
Proof.
 intros;unfold l2bn_stages,l2bn_model_bn;cbn [policy_chain_exact policy_stage_exact].
 unfold l2n_scale_stage,l2n_add_stage;cbn [policy_stage_exact].
 unfold policy_norm_exact,policy_norm_value,policy_group_values,l2n_unit,l2n_zero,l2n_real,l2bn_ch,l2bn_columns.
 cbn [policy_group_size policy_group_member policy_group_of].
 ring.
Qed.

(** The normalization prefix: from the computed GEMM words [z] to the affine words. *)
Theorem l2bn_prefix_chain : forall M C (z t1 t2 gamma beta:nat->Z) count eps (A1 A2:nat->R),(0<C)%nat ->
 l2bn_stat_premises M C z t1 t2 count eps A1 A2 ->
 (forall c,policy_finite (gamma c) /\ policy_finite (beta c)) ->
 (forall i,Rabs (fp32_word_real (l2bn_nv C z t1 t2 count eps i)*fp32_word_real (gamma (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_scaled C (l2bn_nv C z t1 t2 count eps) gamma i)+fp32_word_real (beta (i mod C)%nat))<=
    policy_overflow) ->
 (forall i,policy_finite (l2bn_affine C (l2bn_nv C z t1 t2 count eps) gamma beta i)) /\
 policy_chain (l2bn_stages (fp32_word_real eps) M C z (l2bn_nv C z t1 t2 count eps) gamma beta
   (l2bn_budget M C z t1 t2 count eps A1 A2)) (l2n_real z) (l2n_real (l2bn_affine C (l2bn_nv C z t1 t2 count eps) gamma beta)).
Proof.
 intros M C z t1 t2 gamma beta count eps A1 A2 CP Stat Params Room.
 destruct (l2bn_norm_budget M C z t1 t2 count eps A1 A2 CP Stat) as [NVF Budget].
 destruct (proj1 Stat 0%nat CP) as [N [_ [_ [_ [_ [_ [EpsPos _]]]]]]].
 set (nv:=l2bn_nv C z t1 t2 count eps) in *.
 assert (GF:forall i,policy_finite (l2bn_scaled C nv gamma i)).
 { intros i;exact (proj1 (policy_multiply_error _ _ (NVF i) (proj1 (Params _)) (proj1 (Room i)))). }
 assert (AF:forall i,policy_finite (l2bn_affine C nv gamma beta i)).
 { intros i;exact (proj1 (policy_add_relative _ _ (GF i) (proj2 (Params _)) (proj2 (Room i)))). }
 split;[exact AF|].
 unfold l2bn_stages.
 eapply PolicyChainStep.
 { apply (policy_norm_budget_stage (fp32_word_real eps) (l2bn_columns M C) (l2bn_columns M C) l2n_unit l2n_zero
     (l2n_real z) (l2n_real nv) _ EpsPos N N Budget). }
 eapply PolicyChainStep;[apply (l2n_scale_carries nv (l2bn_ch C gamma));intros i;
   split;[apply NVF|split;[apply Params|apply Room]]|].
 eapply PolicyChainStep;[apply (l2n_add_carries (l2bn_scaled C nv gamma) (l2bn_ch C beta));intros i;
   split;[apply GF|split;[apply Params|apply Room]]|].
 apply PolicyChainEnd.
Qed.

Lemma l2bn_gemm_envelope : forall (a b:nat->nat->Z) K C (bias:nat->Z),
 (forall i k,(k<K)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) -> (forall c,policy_finite (bias c)) ->
 (forall i,l2_linear_room (a i) (b i) K (bias (i mod C)%nat)) ->
 (forall i,policy_finite (l2bn_z a b K C bias i)) /\
 policy_envelope (l2n_real (l2bn_z a b K C bias)) (l2bn_x a b K C bias) (l2bn_e0 a b K C bias).
Proof.
 intros a b K C bias Words B Room.
 split;intros i;destruct (l2_linear_error (a i) (b i) K (bias (i mod C)%nat) (Words i) (B _) (Room i)) as [F E];
  [exact F|exact E].
Qed.

(** ** #41: GEMM, BatchNorm1d (training), GELU, ReLU *)
Definition l2bn41_out (a b:nat->nat->Z) K C (bias gamma beta t1 t2:nat->Z) (count eps:Z) : nat->Z :=
 fun i=>l2_relu_word (l2_gelu_word
   (l2bn_affine C (l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps) gamma beta i)).
Definition l2bn41_stages (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps:Z) (A1 A2:nat->R) :=
 let z:=l2bn_z a b K C bias in let nv:=l2bn_nv C z t1 t2 count eps in
 l2bn_stages (fp32_word_real eps) M C z nv gamma beta (l2bn_budget M C z t1 t2 count eps A1 A2)++
 [l2bn_gelu_stage (l2bn_affine C nv gamma beta);l2_relu_stage].
Definition l2bn41_exact a b K M C bias gamma beta t1 t2 count eps A1 A2 : nat->R :=
 policy_chain_exact (l2bn41_stages a b K M C bias gamma beta t1 t2 count eps A1 A2) (l2bn_x a b K C bias).
Definition l2bn41_bound a b K M C bias gamma beta t1 t2 count eps A1 A2 : nat->R :=
 policy_chain_carry (l2bn41_stages a b K M C bias gamma beta t1 t2 count eps A1 A2) (l2bn_e0 a b K C bias).

(** The exact chain is the Model's: [relu (gelu (BN (x W^T + b)))] with the batch statistics. *)
Theorem l2bn41_exact_model : forall a b K M C bias gamma beta t1 t2 count eps A1 A2 i,
 l2bn41_exact a b K M C bias gamma beta t1 t2 count eps A1 A2 i=
 Rmax (policy_gelu_erf (l2bn_model_bn (fp32_word_real eps) M C gamma beta (l2bn_x a b K C bias) i)) 0.
Proof.
 intros;unfold l2bn41_exact,l2bn41_stages;cbv zeta.
 rewrite l2bn_chain_exact_app.
 cbn [policy_chain_exact policy_stage_exact l2bn_gelu_stage l2_relu_stage].
 rewrite l2bn_stages_exact.
 reflexivity.
Qed.

Theorem l2bn41_chain_error : forall (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps:Z) (A1 A2:nat->R),
 (0<C)%nat ->
 (forall i k,(k<K)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) ->
 (forall c,policy_finite (bias c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 (forall i,l2_linear_room (a i) (b i) K (bias (i mod C)%nat)) ->
 l2bn_stat_premises M C (l2bn_z a b K C bias) t1 t2 count eps A1 A2 ->
 (forall i,let nv:=l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps in
   Rabs (fp32_word_real (nv i)*fp32_word_real (gamma (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_scaled C nv gamma i)+fp32_word_real (beta (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_affine C nv gamma beta i))<=bpow radix2 60) ->
 forall i,Rabs (fp32_word_real (l2bn41_out a b K C bias gamma beta t1 t2 count eps i)-
   l2bn41_exact a b K M C bias gamma beta t1 t2 count eps A1 A2 i)<=
  l2bn41_bound a b K M C bias gamma beta t1 t2 count eps A1 A2 i.
Proof.
 intros a b K M C bias gamma beta t1 t2 count eps A1 A2 CP Words Params Room Stat Room2.
 cbv zeta in Room2.
 destruct (l2bn_gemm_envelope a b K C bias Words (fun c=>proj1 (Params c)) Room) as [ZF Conv].
 set (z:=l2bn_z a b K C bias) in *.
 destruct (l2bn_prefix_chain M C z t1 t2 gamma beta count eps A1 A2 CP Stat (fun c=>proj2 (Params c))
   (fun i=>conj (proj1 (Room2 i)) (proj1 (proj2 (Room2 i))))) as [AF Prefix].
 set (v:=l2bn_affine C (l2bn_nv C z t1 t2 count eps) gamma beta) in *.
 assert (Tail:policy_chain [l2bn_gelu_stage v;l2_relu_stage] (l2n_real v) (l2n_real (fun i=>l2_relu_word (l2_gelu_word (v i))))).
 { eapply PolicyChainStep;[apply l2bn_gelu_carries;intros i;exact (conj (AF i) (proj2 (proj2 (Room2 i))))|].
   eapply PolicyChainStep;[apply l2bn_relu_carries;intros i;exact (proj1 (l2_gelu_word_error _ (AF i) (proj2 (proj2 (Room2 i)))))|].
   apply PolicyChainEnd. }
 pose proof (policy_chain_app _ _ _ _ _ Prefix Tail) as Chain.
 intros i;exact (policy_chain_error _ _ _ Chain _ _ Conv i).
Qed.

(** ** #97: GEMM, BatchNorm1d (training), + bias2, / dv, swish *)
Definition l2bn97_q (a b:nat->nat->Z) K C (bias gamma beta t1 t2:nat->Z) (count eps bias2 dv:Z) : nat->Z :=
 fun i=>policy_divide (policy_add (l2bn_affine C (l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps) gamma beta i) bias2) dv.
Definition l2bn97_out a b K C bias gamma beta t1 t2 count eps bias2 dv : nat->Z :=
 fun i=>let q:=l2bn97_q a b K C bias gamma beta t1 t2 count eps bias2 dv i in policy_multiply q (l2_sigmoid_word q).
Definition l2bn97_stages (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps bias2 dv:Z) (A1 A2:nat->R) :=
 let z:=l2bn_z a b K C bias in let nv:=l2bn_nv C z t1 t2 count eps in let v:=l2bn_affine C nv gamma beta in
 l2bn_stages (fp32_word_real eps) M C z nv gamma beta (l2bn_budget M C z t1 t2 count eps A1 A2)++
 [l2n_add_stage (fun _=>fp32_word_real bias2) (fun i=>fp32_u*Rabs (fp32_word_real (v i)+fp32_word_real bias2));
  l2bn_div_stage (fp32_word_real dv)
   (fun i=>fp32_u*Rabs (fp32_word_real (policy_add (v i) bias2)/fp32_word_real dv)+policy_tiny);
  l2bn_swish_stage (l2bn97_q a b K C bias gamma beta t1 t2 count eps bias2 dv)].
Definition l2bn97_exact a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 : nat->R :=
 policy_chain_exact (l2bn97_stages a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2) (l2bn_x a b K C bias).
Definition l2bn97_bound a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 : nat->R :=
 policy_chain_carry (l2bn97_stages a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2) (l2bn_e0 a b K C bias).

(** The exact chain is the Model's: [q * sigmoid q] with [q = (BN (x W^T + b) + bias2) / dv]. *)
Theorem l2bn97_exact_model : forall a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 i,
 l2bn97_exact a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 i=
 let q:=(l2bn_model_bn (fp32_word_real eps) M C gamma beta (l2bn_x a b K C bias) i+fp32_word_real bias2)/fp32_word_real dv in
 q*policy_sigmoid q.
Proof.
 intros;unfold l2bn97_exact,l2bn97_stages;cbv zeta.
 rewrite l2bn_chain_exact_app.
 cbn [policy_chain_exact policy_stage_exact l2bn_div_stage l2bn_swish_stage].
 unfold l2n_add_stage;cbn [policy_stage_exact].
 rewrite l2bn_stages_exact.
 reflexivity.
Qed.

Theorem l2bn97_chain_error : forall (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps bias2 dv:Z)
 (A1 A2:nat->R),
 (0<C)%nat ->
 (forall i k,(k<K)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) ->
 (forall c,policy_finite (bias c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 policy_finite bias2 -> policy_finite dv -> fp32_word_real dv<>0 ->
 (forall i,l2_linear_room (a i) (b i) K (bias (i mod C)%nat)) ->
 l2bn_stat_premises M C (l2bn_z a b K C bias) t1 t2 count eps A1 A2 ->
 (forall i,let nv:=l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps in let v:=l2bn_affine C nv gamma beta in
   let q:=l2bn97_q a b K C bias gamma beta t1 t2 count eps bias2 dv in
   Rabs (fp32_word_real (nv i)*fp32_word_real (gamma (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_scaled C nv gamma i)+fp32_word_real (beta (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (v i)+fp32_word_real bias2)<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (v i) bias2)/fp32_word_real dv)<=policy_overflow /\
   Rabs (fp32_word_real (q i))<=policy_overflow /\
   Rabs (fp32_word_real (q i)*fp32_word_real (l2_sigmoid_word (q i)))<=policy_overflow) ->
 forall i,Rabs (fp32_word_real (l2bn97_out a b K C bias gamma beta t1 t2 count eps bias2 dv i)-
   l2bn97_exact a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 i)<=
  l2bn97_bound a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 i.
Proof.
 intros a b K M C bias gamma beta t1 t2 count eps bias2 dv A1 A2 CP Words Params B2 D Nonzero Room Stat Room2.
 cbv zeta in Room2.
 destruct (l2bn_gemm_envelope a b K C bias Words (fun c=>proj1 (Params c)) Room) as [ZF Conv].
 destruct (l2bn_prefix_chain M C (l2bn_z a b K C bias) t1 t2 gamma beta count eps A1 A2 CP Stat (fun c=>proj2 (Params c))
   (fun i=>conj (proj1 (Room2 i)) (proj1 (proj2 (Room2 i))))) as [AF Prefix].
 set (v:=l2bn_affine C (l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps) gamma beta) in *.
 set (q:=l2bn97_q a b K C bias gamma beta t1 t2 count eps bias2 dv) in *.
 assert (PF:forall i,policy_finite (policy_add (v i) bias2)).
 { intros i;exact (proj1 (policy_add_relative _ _ (AF i) B2 (proj1 (proj2 (proj2 (Room2 i)))))). }
 assert (QF:forall i,policy_finite (q i)).
 { intros i;exact (proj1 (policy_divide_error _ _ (PF i) D Nonzero (proj1 (proj2 (proj2 (proj2 (Room2 i))))))). }
 assert (Tail:policy_chain
   [l2n_add_stage (fun _=>fp32_word_real bias2) (fun i=>fp32_u*Rabs (fp32_word_real (v i)+fp32_word_real bias2));
    l2bn_div_stage (fp32_word_real dv)
     (fun i=>fp32_u*Rabs (fp32_word_real (policy_add (v i) bias2)/fp32_word_real dv)+policy_tiny);
    l2bn_swish_stage q]
   (l2n_real v) (l2n_real (fun i=>policy_multiply (q i) (l2_sigmoid_word (q i))))).
 { eapply PolicyChainStep;[apply (l2n_add_carries v (fun _=>bias2));intros i;
     exact (conj (AF i) (conj B2 (proj1 (proj2 (proj2 (Room2 i))))))|].
   eapply PolicyChainStep;[apply (l2bn_div_carries (fun i=>policy_add (v i) bias2) dv D Nonzero);intros i;
     exact (conj (PF i) (proj1 (proj2 (proj2 (proj2 (Room2 i))))))|].
   eapply PolicyChainStep;[apply (l2bn_swish_carries q);intros i;
     exact (conj (QF i) (proj2 (proj2 (proj2 (proj2 (Room2 i))))))|].
   apply PolicyChainEnd. }
 pose proof (policy_chain_app _ _ _ _ _ Prefix Tail) as Chain.
 intros i;exact (policy_chain_error _ _ _ Chain _ _ Conv i).
Qed.
