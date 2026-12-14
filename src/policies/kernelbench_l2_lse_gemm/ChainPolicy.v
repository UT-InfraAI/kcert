(** * End-to-end bounds of KernelBench L2 #22, #64 and #84 against the exact real chains (#498).

    The pipelines are those of the shared module [kernelbench_l2_gemm] ([p22], [p64], [p84]). Their words are:
    - the GEMM-plus-bias words: [l2s_linear_word] (#22, #64; kernelbench_l2_softmax) or [l2bn_z] (#84;
      kernelbench_l2_bn_gemm), the ordered FP32 GEMM from +0 then [+ b c];
    - #22: [* 2] (the Model's [scale_factor]), [v + v], then the clamp as the source's two selections
      ([l2g_hardtanh_word]: [v <= lo ? lo : v], then [hi <= r ? hi : r]);
    - the row logsumexp of PolicySoftmaxWords.v ([l2s_lse_row]): the row maximum, the packet row sum of
      [exp(v - max)] (declared [fp32-exp-approx/v1]), then [log(sum) + max] (declared [fp32-log-approx/v1]);
    - #22: [y * mish(y)] with the mish word [l2g_mish_word]: [y * tanh(log1p(exp y))], with the declared exp and
      [fp32-log1p-approx/v1] and the stable tanh word of #485 ([l2_tanh_word]);
    - #64: LeakyReLU twice ([l2g_leaky_word], the source's [v <= 0 ? v * s : v]) and GELU twice ([l2_gelu_word], the
      declared erf);
    - #84: the BatchNorm1d training chain of #495 ([l2bn_affine] over the two-pass statistics), [scale * z] with the
      one-element parameter word, then the three-pass softmax of PolicySoftmaxWords.v ([l2s_softmax_row]).

    Own bounds:
    - [l2g_mish_word_error]: [|M - mish y| <= |y| (tanh_own s + 2^-20 ln(1 + e) + 2^-19) + u |y t| + 2^-150] for
      [|y| <= 80], with [e], [s], [t] the exp, log1p and tanh words: the declared exp (relative [2^-20]), the log1p
      profile ([fp32_log1p_approx_finite_accuracy], relative [2^-20]), [|ln(1+E) - ln(1+X)| <= 2 rho] for
      [|E - X| <= rho X] ([l2g_ln1p_close]), the tanh word ([l2_tanh_word_error]) and [policy_tanh_lipschitz];
    - [l2g_leaky_own]: the leaky word is within [u |leaky v| + 2^-150] of [leaky v].

    Composition ([policy_chain_error]):
    - [l2_22_chain_error]: [* 2 -> double -> clamp -> logsumexp -> x * mish(x)]; the last stage
      ([l2g_mish_product_stage]) carries [E] by [policy_mish_lipschitz] (8/5) and [policy_transport_multiply];
    - [l2_64_chain_error]: [logsumexp -> leaky -> leaky -> GELU -> GELU] (Lipschitz 1, 1, 13/10, 13/10);
    - [l2_84_chain_error]: #84's end-to-end certificate: the #495 normalization prefix [l2bn_prefix_chain] (the
      BatchNorm logit envelope), the scale transport, then the softmax stage [policy_softmax_stage] with the own
      bound of [l2s_softmax_row].
    [l2_22_exact_model], [l2_64_exact_model] and [l2_84_exact_model] state the exact chains in the Model's terms.

    The row maximum words, the ranges and the no-overflow premises are checked by certificate.py at every output;
    that the pipeline's words are these word functions is checked bitwise against the independent trace (as for
    #441, #483 and #489: not proved from the source text). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingLogSoftware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound FloatingLogBound FloatingLogAccuracy PolicySums PolicyOperations PolicyChains PolicyTransport
 PolicyActivations PolicySoftmax PolicySoftmaxWords PolicyNormalization PolicyMoments.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_sigmoid_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_norm_chain Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_bn_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.
Import ListNotations.
Open Scope R_scope.

(** ** The clamp selections *)
Definition l2g_hardtanh_word (lo hi v:Z) : Z :=
 let r:=if Rle_dec (fp32_word_real v) (fp32_word_real lo) then lo else v in
 if Rle_dec (fp32_word_real hi) (fp32_word_real r) then hi else r.

Lemma l2g_hardtanh_real : forall lo hi v,policy_finite lo -> policy_finite hi -> policy_finite v ->
 fp32_word_real lo<=fp32_word_real hi ->
 policy_finite (l2g_hardtanh_word lo hi v) /\
 fp32_word_real (l2g_hardtanh_word lo hi v)=policy_clamp (fp32_word_real lo) (fp32_word_real hi) (fp32_word_real v).
Proof.
 intros lo hi v L H V Order;unfold l2g_hardtanh_word,policy_clamp.
 destruct (Rle_dec (fp32_word_real v) (fp32_word_real lo)) as [Below|NotBelow].
 - rewrite (Rmax_right (fp32_word_real v)) by lra.
   destruct (Rle_dec (fp32_word_real hi) (fp32_word_real lo)).
   + split;[exact H|rewrite Rmin_right;lra].
   + split;[exact L|rewrite Rmin_left;lra].
 - rewrite (Rmax_left (fp32_word_real v)) by lra.
   destruct (Rle_dec (fp32_word_real hi) (fp32_word_real v)).
   + split;[exact H|rewrite Rmin_right;lra].
   + split;[exact V|rewrite Rmin_left;lra].
Qed.

Lemma l2g_hardtanh_carries : forall lo hi (x:nat->Z),policy_finite lo -> policy_finite hi ->
 fp32_word_real lo<=fp32_word_real hi -> (forall i,policy_finite (x i)) ->
 policy_stage_carries (l2n_clamp_stage (fp32_word_real lo) (fp32_word_real hi)) (l2n_real x)
  (l2n_real (fun i=>l2g_hardtanh_word lo hi (x i))).
Proof.
 intros lo hi x L H Order Words xstar E Envelope i;unfold l2n_clamp_stage;cbn [policy_stage_exact policy_stage_carry];unfold l2n_real.
 rewrite (proj2 (l2g_hardtanh_real lo hi (x i) L H (Words i) Order));apply policy_transport_clamp,Envelope.
Qed.

(** ** [v + v] *)
Definition l2g_double_stage (rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i+v i;policy_stage_carry:=fun E i=>E i+E i+rounding i|}.

Lemma l2g_double_carries : forall x:nat->Z,
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i)+fp32_word_real (x i))<=policy_overflow) ->
 policy_stage_carries (l2g_double_stage (fun i=>fp32_u*Rabs (fp32_word_real (x i)+fp32_word_real (x i))))
  (l2n_real x) (l2n_real (fun i=>policy_add (x i) (x i))).
Proof.
 intros x Words xstar E Envelope i;unfold l2g_double_stage;cbn [policy_stage_exact policy_stage_carry];unfold l2n_real.
 destruct (Words i) as [X R].
 destruct (policy_transport_add (x i) (x i) (xstar i) (xstar i) (E i) (E i) X X R (Envelope i) (Envelope i)) as [_ T].
 exact T.
Qed.

(** ** LeakyReLU, the source's selection [v <= 0 ? v * s : v] *)
Definition l2g_leaky_word (s x:Z) : Z := if Rle_dec (fp32_word_real x) 0 then policy_multiply x s else x.

Lemma l2g_leaky_own : forall s x,policy_finite s -> policy_finite x ->
 Rabs (fp32_word_real x*fp32_word_real s)<=policy_overflow ->
 policy_finite (l2g_leaky_word s x) /\
 Rabs (fp32_word_real (l2g_leaky_word s x)-policy_leaky (fp32_word_real s) (fp32_word_real x))<=
  fp32_u*Rabs (policy_leaky (fp32_word_real s) (fp32_word_real x))+policy_tiny.
Proof.
 intros s x S X Bound.
 pose proof policy_constants_positive as [U0 [T0 _]].
 unfold l2g_leaky_word,policy_leaky.
 destruct (Rle_dec (fp32_word_real x) 0) as [Neg|Pos].
 - destruct (policy_multiply_error x s X S Bound) as [Finite [_ Error]].
   split;[exact Finite|].
   destruct (Rle_dec 0 (fp32_word_real x)) as [Z0|Lt].
   + assert (Zx:fp32_word_real x=0) by lra.
     rewrite Zx in Error|-*;rewrite Rmult_0_l,Rabs_R0,Rmult_0_r,Rplus_0_l in Error.
     rewrite Rabs_R0,Rmult_0_r,Rplus_0_l;exact Error.
   + rewrite (Rmult_comm (fp32_word_real s));exact Error.
 - destruct (Rle_dec 0 (fp32_word_real x)) as [_|Lt];[|lra].
   split;[exact X|rewrite Rminus_diag,Rabs_R0;pose proof (Rabs_pos (fp32_word_real x));nra].
Qed.

Definition l2g_leaky_stage (s:R) (x:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>policy_leaky s (v i);
   policy_stage_carry:=fun E i=>Rmax 1 s*E i+(fp32_u*Rabs (policy_leaky s (x i))+policy_tiny)|}.

Lemma l2g_leaky_carries : forall (s:Z) (x:nat->Z),policy_finite s -> 0<=fp32_word_real s ->
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i)*fp32_word_real s)<=policy_overflow) ->
 policy_stage_carries (l2g_leaky_stage (fp32_word_real s) (l2n_real x)) (l2n_real x)
  (l2n_real (fun i=>l2g_leaky_word s (x i))).
Proof.
 intros s x S Positive Words xstar E Envelope i;unfold l2g_leaky_stage;cbn [policy_stage_exact policy_stage_carry];unfold l2n_real.
 destruct (Words i) as [X R].
 destruct (l2g_leaky_own s (x i) S X R) as [_ Own].
 eapply Rle_trans;[apply (policy_transport_step (policy_leaky (fp32_word_real s)) (Rmax 1 (fp32_word_real s)) (xstar i)
   (fp32_word_real (x i)) (E i) _ fp32_u policy_tiny)|lra].
 - pose proof (Rmax_l 1 (fp32_word_real s));lra.
 - apply policy_leaky_lipschitz;exact Positive.
 - pose proof (Envelope i) as Ei;unfold l2n_real in Ei;exact Ei.
 - exact Own.
Qed.

(** ** GELU as a map stage (#485's word and transport) *)
Definition l2g_gelu_stage (x:nat->Z) : policy_stage :=
 policy_map_stage policy_gelu_erf (13/10) (fun i=>l2_gelu_own (fp32_word_real (x i))).

Lemma l2g_gelu_carries : forall x:nat->Z,(forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i))<=bpow radix2 60) ->
 policy_stage_carries (l2g_gelu_stage x) (l2n_real x) (l2n_real (fun i=>l2_gelu_word (x i))).
Proof.
 intros x Words;apply policy_map_stage_carries;[lra|exact policy_gelu_erf_lipschitz|].
 intros i;destruct (Words i) as [X B];exact (proj2 (l2_gelu_word_error (x i) X B)).
Qed.

(** ** The mish word *)
Definition l2g_log1p (x:Z) : Z := match fp32_log1p_approx x with Some r=>r | None=>0%Z end.

Lemma l2g_log1p_word : forall x,policy_finite x -> -1<fp32_word_real x ->
 policy_finite (l2g_log1p x) /\
 Rabs (fp32_word_real (l2g_log1p x)-ln (1+fp32_word_real x))<=/1048576*Rabs (ln (1+fp32_word_real x)).
Proof.
 intros x [Valid Finite] Above.
 destruct (fp32_log1p_approx_defined x Valid) as [r [Computed RV]].
 destruct (fp32_log1p_approx_finite_accuracy x r Valid Finite Above Computed) as [RF E].
 unfold l2g_log1p;rewrite Computed;split;[split;[exact RV|exact RF]|exact E].
Qed.

Lemma l2g_div_le : forall a b c,0<b -> a<=c*b -> a/b<=c.
Proof.
 intros a b c B H;apply Rmult_le_reg_r with b;[exact B|].
 unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra.
Qed.

(** [|ln (1 + E) - ln (1 + X)| <= 2 rho] when [E] is within [rho X] of [X > 0], [rho <= 1/2]. *)
Lemma l2g_ln1p_close : forall E X rho,0<X -> 0<=rho<=1/2 -> Rabs (E-X)<=rho*X ->
 0<E /\ Rabs (ln (1+E)-ln (1+X))<=2*rho.
Proof.
 intros E X rho XP Rho Close.
 apply Rabs_le_inv in Close.
 assert (EP:(1-rho)*X<=E) by lra.
 assert (0<E) by nra.
 split;[assumption|].
 destruct (logp_ln_diff (1+E) (1+X) ltac:(lra) ltac:(lra)) as [Low High].
 assert (H1:(1+E-(1+X))/(1+X)<=2*rho) by (apply l2g_div_le;nra).
 assert (H2:(1+X-(1+E))/(1+E)<=2*rho) by (apply l2g_div_le;nra).
 assert (H3:(1+E-(1+X))/(1+E)= -((1+X-(1+E))/(1+E))) by (field;lra).
 apply Rabs_le;lra.
Qed.

(** [ln (1 + exp y) <= 1 + |y|]. *)
Lemma l2g_softplus_upper : forall y,ln (1+exp y)<=1+Rabs y.
Proof.
 intros y.
 assert (A:exp y<=exp (Rabs y)) by (apply policy_exp_monotone;apply Rle_abs).
 assert (B:1<=exp (Rabs y)) by (rewrite <-exp_0;apply policy_exp_monotone;apply Rabs_pos).
 pose proof (exp_pos y).
 apply Rle_trans with (ln (2*exp (Rabs y))).
 - apply logl_ln_le;lra.
 - rewrite ln_mult,ln_exp by (try lra;apply exp_pos).
   pose proof (ln1p_upper 1 ltac:(lra)) as L2;replace (1+1) with 2 in L2 by ring;lra.
Qed.

Definition l2g_mish_word (y:Z) : Z := policy_multiply y (l2_tanh_word (l2g_log1p (policy_exp y))).
Definition l2g_mish_own (y e s t:R) : R :=
 Rabs y*(l2_tanh_own s+/1048576*ln (1+e)+/524288)+fp32_u*Rabs (y*t)+policy_tiny.

Theorem l2g_mish_word_error : forall y,policy_finite y -> Rabs (fp32_word_real y)<=80 ->
 let e:=policy_exp y in let s:=l2g_log1p e in let t:=l2_tanh_word s in
 policy_finite (l2g_mish_word y) /\ 0<fp32_word_real e /\
 Rabs (fp32_word_real (l2g_mish_word y)-policy_mish (fp32_word_real y))<=
  l2g_mish_own (fp32_word_real y) (fp32_word_real e) (fp32_word_real s) (fp32_word_real t).
Proof.
 intros y YF YB e s t.
 destruct (l2s_exp_word y YF YB) as [EF EE];fold e in EF,EE.
 pose proof (exp_pos (fp32_word_real y)) as XP.
 assert (Rho:0<=policy_exp_relative<=1/2) by (unfold policy_exp_relative;lra).
 destruct (l2g_ln1p_close (fp32_word_real e) (exp (fp32_word_real y)) policy_exp_relative XP Rho EE) as [EP Ln].
 destruct (l2g_log1p_word e EF ltac:(lra)) as [SF SE];fold s in SF,SE.
 assert (L0:0<=ln (1+fp32_word_real e)) by (rewrite <-ln_1;apply logl_ln_le;lra).
 rewrite (Rabs_pos_eq (ln (1+fp32_word_real e))) in SE by exact L0.
 pose proof (l2g_softplus_upper (fp32_word_real y)) as Up.
 assert (Ls:ln (1+fp32_word_real e)<=82) by (unfold policy_exp_relative in Ln;apply Rabs_le_inv in Ln;lra).
 assert (SB:Rabs (fp32_word_real s)<=bpow radix2 60).
 { assert (Bp:bpow radix2 60=1152921504606846976) by reflexivity;rewrite Bp.
   apply Rabs_le_inv in SE;apply Rabs_le;lra. }
 destruct (l2_tanh_word_error s SF SB) as [TF TE];fold t in TF,TE.
 assert (Close:Rabs (fp32_word_real s-policy_softplus (fp32_word_real y))<=
   /1048576*ln (1+fp32_word_real e)+/524288).
 { unfold policy_softplus.
   pose proof (policy_abs_sub_triangle (fp32_word_real s) (ln (1+fp32_word_real e)) (ln (1+exp (fp32_word_real y)))).
   unfold policy_exp_relative in Ln;lra. }
 assert (Tc:Rabs (fp32_word_real t-tanh (policy_softplus (fp32_word_real y)))<=
   l2_tanh_own (fp32_word_real s)+/1048576*ln (1+fp32_word_real e)+/524288).
 { pose proof (policy_tanh_lipschitz (fp32_word_real s) (policy_softplus (fp32_word_real y))) as Lip.
   pose proof (policy_abs_sub_triangle (fp32_word_real t) (tanh (fp32_word_real s)) (tanh (policy_softplus (fp32_word_real y)))).
   lra. }
 assert (TB:Rabs (fp32_word_real t)<=2).
 { pose proof (policy_tanh_abs (policy_softplus (fp32_word_real y))).
   assert (l2_tanh_own (fp32_word_real s)<=/2).
   { assert (Sa:Rabs (fp32_word_real s)<=83) by (apply Rabs_le_inv in SE;apply Rabs_le;lra).
     unfold l2_tanh_own;rewrite fp32_u_value,policy_tiny_value;lra. }
   pose proof (Rabs_triang_inv (fp32_word_real t) (tanh (policy_softplus (fp32_word_real y)))).
   lra. }
 assert (Room:Rabs (fp32_word_real y*fp32_word_real t)<=policy_overflow).
 { rewrite Rabs_mult;unfold policy_overflow.
   assert (Rabs (fp32_word_real y)*Rabs (fp32_word_real t)<=80*2) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   lra. }
 assert (Y0:Rabs (fp32_word_real y-fp32_word_real y)<=0) by (rewrite Rminus_diag,Rabs_R0;lra).
 destruct (policy_transport_multiply y t (fp32_word_real y) (tanh (policy_softplus (fp32_word_real y))) 0 _ YF TF Room Y0 Tc)
  as [MF ME].
 split;[exact MF|split;[exact EP|]].
 unfold l2g_mish_word,l2g_mish_own,policy_mish;fold e s t.
 rewrite Rmult_0_r,Rplus_0_r,Rmult_0_l,Rplus_0_r in ME;exact ME.
Qed.

(** ** The stage [x * mish(x)] *)
Definition l2g_mish_product_stage (y M:nat->Z) (P:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i*policy_mish (v i);
   policy_stage_carry:=fun E i=>Rabs (fp32_word_real (y i))*(8/5*E i+P i)+Rabs (fp32_word_real (M i))*E i+
     E i*(8/5*E i+P i)+fp32_u*Rabs (fp32_word_real (y i)*fp32_word_real (M i))+policy_tiny|}.

Lemma l2g_mish_product_carries : forall (y M:nat->Z) (P:nat->R),
 (forall i,policy_finite (y i) /\ policy_finite (M i) /\
   Rabs (fp32_word_real (M i)-policy_mish (fp32_word_real (y i)))<=P i /\
   Rabs (fp32_word_real (y i)*fp32_word_real (M i))<=policy_overflow) ->
 policy_stage_carries (l2g_mish_product_stage y M P) (l2n_real y) (l2n_real (fun i=>policy_multiply (y i) (M i))).
Proof.
 intros y M P Words xstar E Envelope i;unfold l2g_mish_product_stage;cbn [policy_stage_exact policy_stage_carry];unfold l2n_real.
 destruct (Words i) as [YF [MF [Own Room]]].
 assert (Mc:Rabs (fp32_word_real (M i)-policy_mish (xstar i))<=8/5*E i+P i).
 { apply (policy_activation_transport policy_mish (8/5) (fp32_word_real (M i)) (xstar i) (fp32_word_real (y i)) (E i) (P i));
    [lra|exact policy_mish_lipschitz| |exact Own].
   pose proof (Envelope i) as Ei;unfold l2n_real in Ei;exact Ei. }
 destruct (policy_transport_multiply (y i) (M i) (xstar i) (policy_mish (xstar i)) (E i) _ YF MF Room (Envelope i) Mc)
  as [_ T];exact T.
Qed.

(** ** #22: [x * mish(x)] of [logsumexp (clamp (x W^T + b) * 2 + (x W^T + b) * 2)] over rows of [n] *)
Definition l2_22_a x w b n h i := policy_multiply (l2s_linear_word x w b n h i) l2_two.
Definition l2_22_d x w b n h i := policy_add (l2_22_a x w b n h i) (l2_22_a x w b n h i).
Definition l2_22_z lo hi x w b n h i := l2g_hardtanh_word lo hi (l2_22_d x w b n h i).
Definition l2_22_y lo hi x w b (m:nat->Z) n h J K r :=
 policy_add (policy_log (l2s_row_sum (l2_22_z lo hi x w b n h) m n J K r)) (m r).
Definition l2_22_out lo hi x w b m n h J K r :=
 policy_multiply (l2_22_y lo hi x w b m n h J K r) (l2g_mish_word (l2_22_y lo hi x w b m n h J K r)).
Definition l2_22_lse_own lo hi x w b m n h J K R r :=
 policy_lse_own R (l2s_gamma J K) n+
 fp32_u*Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_22_z lo hi x w b n h) m n J K r))+fp32_word_real (m r)).
Definition l2_22_mish_own lo hi x w b m n h J K r :=
 let y:=l2_22_y lo hi x w b m n h J K r in let e:=policy_exp y in let s:=l2g_log1p e in
 l2g_mish_own (fp32_word_real y) (fp32_word_real e) (fp32_word_real s) (fp32_word_real (l2_tanh_word s)).
Definition l2_22_stages lo hi x w b m n h J K R :=
 [l2n_scale_stage (l2n_real (fun _=>l2_two))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2s_linear_word x w b n h i)*fp32_word_real l2_two)+policy_tiny);
  l2g_double_stage (fun i=>fp32_u*Rabs (fp32_word_real (l2_22_a x w b n h i)+fp32_word_real (l2_22_a x w b n h i)));
  l2n_clamp_stage (fp32_word_real lo) (fp32_word_real hi);
  policy_lse_stage n (l2_22_lse_own lo hi x w b m n h J K R);
  l2g_mish_product_stage (l2_22_y lo hi x w b m n h J K) (fun r=>l2g_mish_word (l2_22_y lo hi x w b m n h J K r))
   (l2_22_mish_own lo hi x w b m n h J K)].
Definition l2_22_exact lo hi x w b m n h J K R :=
 policy_chain_exact (l2_22_stages lo hi x w b m n h J K R) (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x)).
Definition l2_22_bound lo hi x w b m n h J K R :=
 policy_chain_carry (l2_22_stages lo hi x w b m n h J K R) (l2s_linear_own x w b n h).

(** The exact chain is the Model's: [Y * mish Y], [Y = logsumexp (clamp (v * 2 + v * 2))], [v = x W^T + b]. *)
Theorem l2_22_exact_model : forall lo hi x w b m n h J K R r,
 l2_22_exact lo hi x w b m n h J K R r=
 let v:=policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x) in
 let Y:=policy_lse_rows n (fun j=>policy_clamp (fp32_word_real lo) (fp32_word_real hi) (v j*2+v j*2)) r in
 Y*policy_mish Y.
Proof.
 intros;unfold l2_22_exact,l2_22_stages.
 cbn [policy_chain_exact policy_stage_exact l2n_scale_stage l2g_double_stage l2n_clamp_stage policy_lse_stage
  l2g_mish_product_stage];unfold l2n_real;rewrite (proj2 l2_two_value);reflexivity.
Qed.

Theorem l2_22_chain_error : forall lo hi x w b m n h J K R,
 l2s_side n J K R ->
 policy_finite lo -> policy_finite hi -> fp32_word_real lo<=fp32_word_real hi ->
 (forall i,l2s_linear_premises x w b n h i) ->
 (forall i,Rabs (fp32_word_real (l2s_linear_word x w b n h i)*2)<=policy_overflow /\
   Rabs (fp32_word_real (l2_22_a x w b n h i)+fp32_word_real (l2_22_a x w b n h i))<=policy_overflow) ->
 (forall r,policy_row_max n (l2s_row (l2_22_z lo hi x w b n h) n r) (m r) R) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_22_z lo hi x w b n h) m n J K r))+
   fp32_word_real (m r))<=policy_overflow) ->
 (forall r,Rabs (fp32_word_real (l2_22_y lo hi x w b m n h J K r))<=80 /\
   Rabs (fp32_word_real (l2_22_y lo hi x w b m n h J K r)*
     fp32_word_real (l2g_mish_word (l2_22_y lo hi x w b m n h J K r)))<=policy_overflow) ->
 forall r,Rabs (fp32_word_real (l2_22_out lo hi x w b m n h J K r)-l2_22_exact lo hi x w b m n h J K R r)<=
  l2_22_bound lo hi x w b m n h J K R r.
Proof.
 intros lo hi x w b m n h J K R Side L H Order Lin Room Rows LseRoom Mish.
 assert (N:(0<n)%nat) by (destruct Side;assumption).
 destruct l2_two_value as [TF TV].
 set (v:=l2s_linear_word x w b n h).
 assert (VF:forall i,policy_finite (v i)) by (intros i;exact (proj1 (l2s_linear_bound x w b n h i (Lin i)))).
 assert (Start:policy_envelope (l2n_real v) (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x))
   (l2s_linear_own x w b n h)).
 { intros i;exact (proj2 (l2s_linear_bound x w b n h i (Lin i))). }
 assert (AF:forall i,policy_finite (l2_22_a x w b n h i)).
 { intros i;exact (proj1 (policy_multiply_error _ _ (VF i) TF ltac:(rewrite TV;exact (proj1 (Room i))))). }
 assert (DF:forall i,policy_finite (l2_22_d x w b n h i)).
 { intros i;exact (proj1 (policy_add_relative _ _ (AF i) (AF i) (proj2 (Room i)))). }
 assert (ZF:forall i,policy_finite (l2_22_z lo hi x w b n h i)).
 { intros i;exact (proj1 (l2g_hardtanh_real lo hi _ L H (DF i) Order)). }
 set (y:=l2_22_y lo hi x w b m n h J K).
 assert (YF:forall r,policy_finite (y r)).
 { intros r;exact (proj1 (l2s_lse_row _ m n J K R r Side (Rows r) (LseRoom r))). }
 assert (Chain:policy_chain (l2_22_stages lo hi x w b m n h J K R) (l2n_real v)
   (l2n_real (l2_22_out lo hi x w b m n h J K))).
 { unfold l2_22_stages.
   eapply PolicyChainStep.
   { apply (l2n_scale_carries v (fun _=>l2_two));intros i;split;[exact (VF i)|split;[exact TF|rewrite TV;exact (proj1 (Room i))]]. }
   eapply PolicyChainStep;[apply (l2g_double_carries (l2_22_a x w b n h));intros i;exact (conj (AF i) (proj2 (Room i)))|].
   eapply PolicyChainStep;[apply (l2g_hardtanh_carries lo hi (l2_22_d x w b n h) L H Order DF)|].
   eapply PolicyChainStep.
   { apply policy_lse_stage_carries;[exact N|].
     intros r;exact (proj2 (l2s_lse_row (l2_22_z lo hi x w b n h) m n J K R r Side (Rows r) (LseRoom r))). }
   eapply PolicyChainStep;[|apply PolicyChainEnd].
   apply (l2g_mish_product_carries y (fun r=>l2g_mish_word (y r)) (l2_22_mish_own lo hi x w b m n h J K)).
   intros r;destruct (Mish r) as [YB MR].
   destruct (l2g_mish_word_error (y r) (YF r) YB) as [MF [_ ME]].
   split;[exact (YF r)|split;[exact MF|split;[exact ME|exact MR]]]. }
 intros r;exact (policy_chain_error _ _ _ Chain _ _ Start r).
Qed.

(** ** #64: [gelu (gelu (leaky (leaky (logsumexp (x W^T + b)))))] over rows of [n] *)
Definition l2_64_y x w b (m:nat->Z) n h J K r :=
 policy_add (policy_log (l2s_row_sum (l2s_linear_word x w b n h) m n J K r)) (m r).
Definition l2_64_l1 (s:Z) x w b m n h J K r := l2g_leaky_word s (l2_64_y x w b m n h J K r).
Definition l2_64_l2 (s:Z) x w b m n h J K r := l2g_leaky_word s (l2_64_l1 s x w b m n h J K r).
Definition l2_64_g1 (s:Z) x w b m n h J K r := l2_gelu_word (l2_64_l2 s x w b m n h J K r).
Definition l2_64_out (s:Z) x w b m n h J K r := l2_gelu_word (l2_64_g1 s x w b m n h J K r).
Definition l2_64_lse_own x w b m n h J K R r :=
 policy_lse_own R (l2s_gamma J K) n+
 fp32_u*Rabs (fp32_word_real (policy_log (l2s_row_sum (l2s_linear_word x w b n h) m n J K r))+fp32_word_real (m r)).
Definition l2_64_stages (s:Z) x w b m n h J K R :=
 [policy_lse_stage n (l2_64_lse_own x w b m n h J K R);
  l2g_leaky_stage (fp32_word_real s) (l2n_real (l2_64_y x w b m n h J K));
  l2g_leaky_stage (fp32_word_real s) (l2n_real (l2_64_l1 s x w b m n h J K));
  l2g_gelu_stage (l2_64_l2 s x w b m n h J K);
  l2g_gelu_stage (l2_64_g1 s x w b m n h J K)].
Definition l2_64_exact (s:Z) x w b m n h J K R :=
 policy_chain_exact (l2_64_stages s x w b m n h J K R) (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x)).
Definition l2_64_bound (s:Z) x w b m n h J K R :=
 policy_chain_carry (l2_64_stages s x w b m n h J K R) (l2s_linear_own x w b n h).

Theorem l2_64_exact_model : forall s x w b m n h J K R r,
 l2_64_exact s x w b m n h J K R r=
 let Y:=policy_lse_rows n (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x)) r in
 policy_gelu_erf (policy_gelu_erf (policy_leaky (fp32_word_real s) (policy_leaky (fp32_word_real s) Y))).
Proof. intros;reflexivity. Qed.

Theorem l2_64_chain_error : forall s x w b m n h J K R,
 l2s_side n J K R ->
 policy_finite s -> 0<=fp32_word_real s ->
 (forall i,l2s_linear_premises x w b n h i) ->
 (forall r,policy_row_max n (l2s_row (l2s_linear_word x w b n h) n r) (m r) R) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2s_linear_word x w b n h) m n J K r))+
   fp32_word_real (m r))<=policy_overflow) ->
 (forall r,Rabs (fp32_word_real (l2_64_y x w b m n h J K r)*fp32_word_real s)<=policy_overflow /\
   Rabs (fp32_word_real (l2_64_l1 s x w b m n h J K r)*fp32_word_real s)<=policy_overflow /\
   Rabs (fp32_word_real (l2_64_l2 s x w b m n h J K r))<=bpow radix2 60 /\
   Rabs (fp32_word_real (l2_64_g1 s x w b m n h J K r))<=bpow radix2 60) ->
 forall r,Rabs (fp32_word_real (l2_64_out s x w b m n h J K r)-l2_64_exact s x w b m n h J K R r)<=
  l2_64_bound s x w b m n h J K R r.
Proof.
 intros s x w b m n h J K R Side S Positive Lin Rows LseRoom Room.
 assert (N:(0<n)%nat) by (destruct Side;assumption).
 set (v:=l2s_linear_word x w b n h).
 assert (Start:policy_envelope (l2n_real v) (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x))
   (l2s_linear_own x w b n h)).
 { intros i;exact (proj2 (l2s_linear_bound x w b n h i (Lin i))). }
 assert (YF:forall r,policy_finite (l2_64_y x w b m n h J K r)).
 { intros r;exact (proj1 (l2s_lse_row v m n J K R r Side (Rows r) (LseRoom r))). }
 assert (L1F:forall r,policy_finite (l2_64_l1 s x w b m n h J K r)).
 { intros r;exact (proj1 (l2g_leaky_own s _ S (YF r) (proj1 (Room r)))). }
 assert (L2F:forall r,policy_finite (l2_64_l2 s x w b m n h J K r)).
 { intros r;exact (proj1 (l2g_leaky_own s _ S (L1F r) (proj1 (proj2 (Room r))))). }
 assert (G1F:forall r,policy_finite (l2_64_g1 s x w b m n h J K r)).
 { intros r;exact (proj1 (l2_gelu_word_error _ (L2F r) (proj1 (proj2 (proj2 (Room r)))))). }
 assert (Chain:policy_chain (l2_64_stages s x w b m n h J K R) (l2n_real v) (l2n_real (l2_64_out s x w b m n h J K))).
 { unfold l2_64_stages.
   eapply PolicyChainStep.
   { apply policy_lse_stage_carries;[exact N|].
     intros r;exact (proj2 (l2s_lse_row v m n J K R r Side (Rows r) (LseRoom r))). }
   eapply PolicyChainStep;[apply (l2g_leaky_carries s (l2_64_y x w b m n h J K) S Positive);
     intros r;exact (conj (YF r) (proj1 (Room r)))|].
   eapply PolicyChainStep;[apply (l2g_leaky_carries s (l2_64_l1 s x w b m n h J K) S Positive);
     intros r;exact (conj (L1F r) (proj1 (proj2 (Room r))))|].
   eapply PolicyChainStep;[apply (l2g_gelu_carries (l2_64_l2 s x w b m n h J K));
     intros r;exact (conj (L2F r) (proj1 (proj2 (proj2 (Room r)))))|].
   eapply PolicyChainStep;[apply (l2g_gelu_carries (l2_64_g1 s x w b m n h J K));
     intros r;exact (conj (G1F r) (proj2 (proj2 (proj2 (Room r)))))|].
   apply PolicyChainEnd. }
 intros r;exact (policy_chain_error _ _ _ Chain _ _ Start r).
Qed.

(** ** #84: [softmax (scale * BN (x W^T + b))] over rows of [C], end to end *)
Definition l2_84_z (a b:nat->nat->Z) K C (bias gamma beta t1 t2:nat->Z) (count eps:Z) : nat->Z :=
 l2bn_affine C (l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps) gamma beta.
Definition l2_84_y a b K C bias gamma beta t1 t2 count eps (s:Z) : nat->Z :=
 fun i=>policy_multiply s (l2_84_z a b K C bias gamma beta t1 t2 count eps i).
Definition l2_84_out a b K C bias gamma beta t1 t2 count eps s (m:nat->Z) J K' : nat->Z :=
 fun i=>let y:=l2_84_y a b K C bias gamma beta t1 t2 count eps s in
  policy_divide (policy_shifted_exp (y i) (m (i/C)%nat)) (l2s_row_sum y m C J K' (i/C)%nat).

(** The product with the one-element parameter word [s], in the source's order [s * z]. *)
Definition l2_84_scale_stage (s:R) (rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>s*v i;policy_stage_carry:=fun E i=>Rabs s*E i+rounding i|}.

Lemma l2_84_scale_carries : forall (s:Z) (x:nat->Z),policy_finite s ->
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real s*fp32_word_real (x i))<=policy_overflow) ->
 policy_stage_carries (l2_84_scale_stage (fp32_word_real s) (fun i=>fp32_u*Rabs (fp32_word_real s*fp32_word_real (x i))+policy_tiny))
  (l2n_real x) (l2n_real (fun i=>policy_multiply s (x i))).
Proof.
 intros s x S Words xstar E Envelope i;unfold l2_84_scale_stage;cbn [policy_stage_exact policy_stage_carry];unfold l2n_real.
 destruct (Words i) as [X R].
 assert (S0:Rabs (fp32_word_real s-fp32_word_real s)<=0) by (rewrite Rminus_diag,Rabs_R0;lra).
 destruct (policy_transport_multiply s (x i) (fp32_word_real s) (xstar i) 0 (E i) S X R S0 (Envelope i)) as [_ T].
 rewrite Rmult_0_r,Rplus_0_r,Rmult_0_l,Rplus_0_r in T;lra.
Qed.

Definition l2_84_softmax_own a b K C bias gamma beta t1 t2 count eps s J K' Rg : nat->R :=
 fun i=>policy_softmax_alpha (policy_term_low Rg) (policy_term_high Rg) (l2s_gamma J K') policy_exp_floor C*
  policy_softmax_rows C (l2n_real (l2_84_y a b K C bias gamma beta t1 t2 count eps s)) i+
  policy_softmax_beta policy_exp_floor.
Definition l2_84_stages (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps s:Z) (A1 A2:nat->R) J K' Rg :=
 let z:=l2bn_z a b K C bias in let nv:=l2bn_nv C z t1 t2 count eps in let v:=l2bn_affine C nv gamma beta in
 l2bn_stages (fp32_word_real eps) M C z nv gamma beta (l2bn_budget M C z t1 t2 count eps A1 A2)++
 [l2_84_scale_stage (fp32_word_real s) (fun i=>fp32_u*Rabs (fp32_word_real s*fp32_word_real (v i))+policy_tiny);
  policy_softmax_stage C (l2n_real (l2_84_y a b K C bias gamma beta t1 t2 count eps s))
   (l2_84_softmax_own a b K C bias gamma beta t1 t2 count eps s J K' Rg)].
Definition l2_84_exact a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg : nat->R :=
 policy_chain_exact (l2_84_stages a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg) (l2bn_x a b K C bias).
Definition l2_84_bound a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg : nat->R :=
 policy_chain_carry (l2_84_stages a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg) (l2bn_e0 a b K C bias).

Lemma l2g_softmax_rows_ext : forall n (f g:nat->R) i,(forall j,f j=g j) ->
 policy_softmax_rows n f i=policy_softmax_rows n g i.
Proof.
 intros n f g i E;unfold policy_softmax_rows,policy_softmax,policy_exp_sum,policy_row.
 rewrite E,(policy_sum_ext _ (fun j=>exp (f ((i/n)*n+j)%nat)) (fun j=>exp (g ((i/n)*n+j)%nat)))
  by (intros j _;rewrite E;reflexivity).
 reflexivity.
Qed.

(** The exact chain is the Model's: [softmax (scale * BN (x W^T + b))] with the batch statistics. *)
Theorem l2_84_exact_model : forall a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg i,
 l2_84_exact a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg i=
 policy_softmax_rows C (fun j=>fp32_word_real s*l2bn_model_bn (fp32_word_real eps) M C gamma beta (l2bn_x a b K C bias) j) i.
Proof.
 intros;unfold l2_84_exact,l2_84_stages;cbv zeta.
 rewrite l2bn_chain_exact_app.
 cbn [policy_chain_exact policy_stage_exact l2_84_scale_stage policy_softmax_stage].
 apply l2g_softmax_rows_ext;intros j.
 rewrite l2bn_stages_exact;reflexivity.
Qed.

Theorem l2_84_chain_error : forall (a b:nat->nat->Z) K M C (bias gamma beta t1 t2:nat->Z) (count eps s:Z)
 (A1 A2:nat->R) (m:nat->Z) J K' Rg,
 l2s_side C J K' Rg ->
 (forall i k,(k<K)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) ->
 (forall c,policy_finite (bias c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 policy_finite s ->
 (forall i,l2_linear_room (a i) (b i) K (bias (i mod C)%nat)) ->
 l2bn_stat_premises M C (l2bn_z a b K C bias) t1 t2 count eps A1 A2 ->
 (forall i,let nv:=l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps in
   Rabs (fp32_word_real (nv i)*fp32_word_real (gamma (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_scaled C nv gamma i)+fp32_word_real (beta (i mod C)%nat))<=policy_overflow /\
   Rabs (fp32_word_real s*fp32_word_real (l2_84_z a b K C bias gamma beta t1 t2 count eps i))<=policy_overflow) ->
 (forall r,policy_row_max C (l2s_row (l2_84_y a b K C bias gamma beta t1 t2 count eps s) C r) (m r) Rg) ->
 forall i,Rabs (fp32_word_real (l2_84_out a b K C bias gamma beta t1 t2 count eps s m J K' i)-
   l2_84_exact a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg i)<=
  l2_84_bound a b K M C bias gamma beta t1 t2 count eps s A1 A2 J K' Rg i.
Proof.
 intros a b K M C bias gamma beta t1 t2 count eps s A1 A2 m J K' Rg Side Words Params SF Room Stat Room2 Rows.
 cbv zeta in Room2.
 assert (CP:(0<C)%nat) by (destruct Side;assumption).
 destruct (l2bn_gemm_envelope a b K C bias Words (fun c=>proj1 (Params c)) Room) as [ZF Conv].
 destruct (l2bn_prefix_chain M C (l2bn_z a b K C bias) t1 t2 gamma beta count eps A1 A2 CP Stat (fun c=>proj2 (Params c))
   (fun i=>conj (proj1 (Room2 i)) (proj1 (proj2 (Room2 i))))) as [AF Prefix].
 set (v:=l2bn_affine C (l2bn_nv C (l2bn_z a b K C bias) t1 t2 count eps) gamma beta) in *.
 set (y:=l2_84_y a b K C bias gamma beta t1 t2 count eps s).
 assert (Tail:policy_chain
   [l2_84_scale_stage (fp32_word_real s) (fun i=>fp32_u*Rabs (fp32_word_real s*fp32_word_real (v i))+policy_tiny);
    policy_softmax_stage C (l2n_real y) (l2_84_softmax_own a b K C bias gamma beta t1 t2 count eps s J K' Rg)]
   (l2n_real v) (l2n_real (l2_84_out a b K C bias gamma beta t1 t2 count eps s m J K'))).
 { eapply PolicyChainStep;[apply (l2_84_scale_carries s v SF);intros i;exact (conj (AF i) (proj2 (proj2 (Room2 i))))|].
   eapply PolicyChainStep;[|apply PolicyChainEnd].
   apply policy_softmax_stage_carries;[exact CP|].
   intros i;exact (proj2 (l2s_softmax_row y m C J K' Rg i Side (Rows (i/C)%nat))). }
 pose proof (policy_chain_app _ _ _ _ _ Prefix Tail) as Chain.
 intros i;exact (policy_chain_error _ _ _ Chain _ _ Conv i).
Qed.

(** ** The theorems at the original shapes: rows of [8192] (packets [256 x 32]), row range [R = 64] *)
Corollary l2_22_original : forall lo hi x w b m,
 policy_finite lo -> policy_finite hi -> fp32_word_real lo<=fp32_word_real hi ->
 (forall i,l2s_linear_premises x w b 8192 8192 i) ->
 (forall i,Rabs (fp32_word_real (l2s_linear_word x w b 8192 8192 i)*2)<=policy_overflow /\
   Rabs (fp32_word_real (l2_22_a x w b 8192 8192 i)+fp32_word_real (l2_22_a x w b 8192 8192 i))<=policy_overflow) ->
 (forall r,policy_row_max 8192 (l2s_row (l2_22_z lo hi x w b 8192 8192) 8192 r) (m r) 64) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_22_z lo hi x w b 8192 8192) m 8192 256 32 r))+
   fp32_word_real (m r))<=policy_overflow) ->
 (forall r,Rabs (fp32_word_real (l2_22_y lo hi x w b m 8192 8192 256 32 r))<=80 /\
   Rabs (fp32_word_real (l2_22_y lo hi x w b m 8192 8192 256 32 r)*
     fp32_word_real (l2g_mish_word (l2_22_y lo hi x w b m 8192 8192 256 32 r)))<=policy_overflow) ->
 forall r,Rabs (fp32_word_real (l2_22_out lo hi x w b m 8192 8192 256 32 r)-l2_22_exact lo hi x w b m 8192 8192 256 32 64 r)<=
  l2_22_bound lo hi x w b m 8192 8192 256 32 64 r.
Proof. intros lo hi x w b m;apply l2_22_chain_error;exact l2_99_side. Qed.

Corollary l2_64_original : forall s x w b m,
 policy_finite s -> 0<=fp32_word_real s ->
 (forall i,l2s_linear_premises x w b 8192 8192 i) ->
 (forall r,policy_row_max 8192 (l2s_row (l2s_linear_word x w b 8192 8192) 8192 r) (m r) 64) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2s_linear_word x w b 8192 8192) m 8192 256 32 r))+
   fp32_word_real (m r))<=policy_overflow) ->
 (forall r,Rabs (fp32_word_real (l2_64_y x w b m 8192 8192 256 32 r)*fp32_word_real s)<=policy_overflow /\
   Rabs (fp32_word_real (l2_64_l1 s x w b m 8192 8192 256 32 r)*fp32_word_real s)<=policy_overflow /\
   Rabs (fp32_word_real (l2_64_l2 s x w b m 8192 8192 256 32 r))<=bpow radix2 60 /\
   Rabs (fp32_word_real (l2_64_g1 s x w b m 8192 8192 256 32 r))<=bpow radix2 60) ->
 forall r,Rabs (fp32_word_real (l2_64_out s x w b m 8192 8192 256 32 r)-l2_64_exact s x w b m 8192 8192 256 32 64 r)<=
  l2_64_bound s x w b m 8192 8192 256 32 64 r.
Proof. intros s x w b m;apply l2_64_chain_error;exact l2_99_side. Qed.

Corollary l2_84_original : forall (a b:nat->nat->Z) (bias gamma beta t1 t2:nat->Z) (count eps s:Z) (A1 A2:nat->R) m,
 (forall i k,(k<8192)%nat -> policy_finite (a i k) /\ policy_finite (b i k)) ->
 (forall c,policy_finite (bias c) /\ policy_finite (gamma c) /\ policy_finite (beta c)) ->
 policy_finite s ->
 (forall i,l2_linear_room (a i) (b i) 8192 (bias (i mod 8192)%nat)) ->
 l2bn_stat_premises 1024 8192 (l2bn_z a b 8192 8192 bias) t1 t2 count eps A1 A2 ->
 (forall i,let nv:=l2bn_nv 8192 (l2bn_z a b 8192 8192 bias) t1 t2 count eps in
   Rabs (fp32_word_real (nv i)*fp32_word_real (gamma (i mod 8192)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (l2bn_scaled 8192 nv gamma i)+fp32_word_real (beta (i mod 8192)%nat))<=policy_overflow /\
   Rabs (fp32_word_real s*fp32_word_real (l2_84_z a b 8192 8192 bias gamma beta t1 t2 count eps i))<=policy_overflow) ->
 (forall r,policy_row_max 8192 (l2s_row (l2_84_y a b 8192 8192 bias gamma beta t1 t2 count eps s) 8192 r) (m r) 64) ->
 forall i,Rabs (fp32_word_real (l2_84_out a b 8192 8192 bias gamma beta t1 t2 count eps s m 256 32 i)-
   l2_84_exact a b 8192 1024 8192 bias gamma beta t1 t2 count eps s A1 A2 256 32 64 i)<=
  l2_84_bound a b 8192 1024 8192 bias gamma beta t1 t2 count eps s A1 A2 256 32 64 i.
Proof. intros a b bias gamma beta t1 t2 count eps s A1 A2 m;apply l2_84_chain_error;exact l2_99_side. Qed.
