(** * Numerical policy of the fused FP32 Winograd kernel of L1 #71 against the pinned criterion (#466).

    Every published word of the Winograd machine is the declared word [wg_value]
    (WinogradConvRefinement.source_api_winograd_conv_refinement), and
    [WinogradValueError.wg_value_error] bounds it against the exact transposed convolution:

      [|v - exact| <= ((1+u)^4 - 1) F|M| + (1+u)^4 F(CE)]

    with [CE] the chain error of [PolicyWinograd]. [cv71_bound] puts [F(CE)] in closed form over
    four per-output envelopes of the real transforms of the output's words (footprint sums [F]
    over the 3x3 transformed entries of the output):
    - [cv71_S]: [sum_ic Vb Ub] (the absolute-value products);
    - [cv71_P]: [sum_ic |exact partial sum up to ic|];
    - [cv71_Q]: [sum_ic Vb];
    - [cv71_M]: [|M|], the exact transformed-domain sums.

    [cv71_allclose]: an output of the #71 shape (32 input channels) whose words are finite and of
    magnitude at most 2^20, and whose envelopes are at most 42, 53, 700 and 3, satisfies
    [|v - exact| <= 1e-4], hence [|v - exact| <= 1e-4 + 1e-4 |exact|]: the pinned [allclose]
    against the exact real convolution.

    The envelopes are properties of the pinned inputs, not of the contract (as the non-negative
    domain of #7 in [kernelbench_split_tf32/NumericalPolicy.v]). The CPU calculator
    [winograd/certify_bound.py] evaluates them in FP64 with slack on every output of both pinned
    seeds: the maxima are 41.17, 52.05, 697.3 and 2.745. The proved per-output bound is at most
    0.204 of the criterion (evidence/winograd-bound-seed*.json). The signed weights make the
    relative term useless near cancelling outputs, so the certificate rests on the absolute
    [1e-4] alone. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Arith.PeanoNat.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicySums PolicyOperations PolicyChains
 PolicyWinograd.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.numerics Require Import WinogradValueError.
Open Scope R_scope.

(** The four envelopes of output [(p, q)] of channel sequences [dR] (patches) and [gR] (filters). *)
Definition cv71_S (dR gR:nat->nat->nat->R) n p q :=
  wg_footprint (fun a b=>policy_sum n (fun ic=>wa_V (dR ic) a b*wa_U (gR ic) a b)) p q.
Definition cv71_P (dR gR:nat->nat->nat->R) n p q :=
  wg_footprint (fun a b=>policy_sum n (fun ic=>Rabs (wg_partial dR gR a b ic))) p q.
Definition cv71_Q (dR:nat->nat->nat->R) n p q :=
  wg_footprint (fun a b=>policy_sum n (fun ic=>wa_V (dR ic) a b)) p q.
Definition cv71_M (dR gR:nat->nat->nat->R) n p q :=
  wg_footprint (fun a b=>Rabs (wr_M dR gR n a b)) p q.

Lemma cv71_footprint_linear : forall f1 f2 f3 c1 c2 c3 c4 p q,
  wg_footprint (fun a b=>c1*f1 a b+c2*f2 a b+c3*f3 a b+c4) p q=
  c1*wg_footprint f1 p q+c2*wg_footprint f2 p q+c3*wg_footprint f3 p q+9*c4.
Proof. intros;unfold wg_footprint;cbn [policy_sum];ring. Qed.

(** The chain error in closed form over the envelopes. *)
Theorem cv71_bound : forall (dR gR:nat->nat->nat->R) n p q,
  wg_footprint (wg_chain_error dR gR n) p q=
  (1+fp32_u)^n*(((1+fp32_u)^8-1)*cv71_S dR gR n p q+(1+fp32_u)^2*(4*policy_tiny)*cv71_Q dR n p q+
    fp32_u*cv71_P dR gR n p q+9*(INR n*policy_tiny)).
Proof.
  intros dR gR n p q.
  assert (E:forall a b,wg_chain_error dR gR n a b=(1+fp32_u)^n*(
    ((1+fp32_u)^8-1)*policy_sum n (fun ic=>wa_V (dR ic) a b*wa_U (gR ic) a b)+
    (1+fp32_u)^2*(4*policy_tiny)*policy_sum n (fun ic=>wa_V (dR ic) a b)+
    fp32_u*policy_sum n (fun ic=>Rabs (wg_partial dR gR a b ic))+INR n*policy_tiny)).
  { intros a b;unfold wg_chain_error,wg_term_error;f_equal.
    rewrite <-!policy_sum_scale,<-policy_sum_const,<-!policy_sum_plus.
    apply policy_sum_ext;intros;ring. }
  unfold cv71_S,cv71_Q,cv71_P,wg_footprint;cbn [policy_sum];rewrite !E;ring.
Qed.

Lemma cv71_pow4 : (1+fp32_u)^4-1<=5*fp32_u.
Proof. rewrite fp32_u_value;cbn [pow];lra. Qed.
Lemma cv71_pow8 : (1+fp32_u)^8-1<=9*fp32_u.
Proof. rewrite fp32_u_value;cbn [pow];lra. Qed.
Lemma cv71_pow2 : (1+fp32_u)^2<=2.
Proof. rewrite fp32_u_value;cbn [pow];lra. Qed.

Lemma cv71_waV : forall d a b,0<=wa_V d a b.
Proof.
  intros d a b;unfold wa_V;destruct (wg_bt a) as [[i1 i2] s1];destruct (wg_bt b) as [[j1 j2] s2].
  pose proof (Rabs_pos (d i1 j1));pose proof (Rabs_pos (d i2 j1));pose proof (Rabs_pos (d i1 j2));
  pose proof (Rabs_pos (d i2 j2));lra.
Qed.
Lemma cv71_waT : forall g a l,0<=wa_T g a l.
Proof.
  intros g a l;pose proof (Rabs_pos (g 0%nat l));pose proof (Rabs_pos (g 1%nat l));pose proof (Rabs_pos (g 2%nat l)).
  destruct a as [|[|[|a]]];cbn [wa_T];lra.
Qed.
Lemma cv71_waU : forall g a b,0<=wa_U g a b.
Proof.
  intros g a b;pose proof (cv71_waT g a 0);pose proof (cv71_waT g a 1);pose proof (cv71_waT g a 2).
  destruct b as [|[|[|b]]];cbn [wa_U];lra.
Qed.

Theorem cv71_allclose : forall s W X idx,
  let r:=(idx/wg_out_plane s)%nat in let p:=(idx mod wg_out_plane s)%nat in
  let oh:=(p/wg_out_w s)%nat in let ow:=(p mod wg_out_w s)%nat in
  let d:=fun ic=>wg_patch s X (r/wg_oc s) (oh/2) (ow/2) ic in let w:=fun ic=>wg_filter s W (r mod wg_oc s) ic in
  let dR:=fun ic=>wg_real (d ic) in let gR:=fun ic=>wg_real (w ic) in
  let exact:=wr_correlation dR gR (wg_ic s) (oh mod 2) (ow mod 2) in
  wg_ic s=32%nat ->
  (forall ic,(ic<wg_ic s)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (w ic) 3 3) ->
  cv71_S dR gR (wg_ic s) (oh mod 2) (ow mod 2)<=42 -> cv71_P dR gR (wg_ic s) (oh mod 2) (ow mod 2)<=53 ->
  cv71_Q dR (wg_ic s) (oh mod 2) (ow mod 2)<=700 -> cv71_M dR gR (wg_ic s) (oh mod 2) (ow mod 2)<=3 ->
  policy_finite (wg_value s W X idx) /\ Rabs (fp32_word_real (wg_value s W X idx)-exact)<=1/10000 /\
  Rabs (fp32_word_real (wg_value s W X idx)-exact)<=1/10000+1/10000*Rabs exact.
Proof.
  intros s W X idx r p oh ow d w dR gR exact N Words HS HP HQ HM.
  assert (L:INR (wg_ic s)<=wg_L) by (rewrite N;unfold wg_L;cbn;lra).
  assert (FE:policy_finite (wg_value s W X idx) /\
    Rabs (fp32_word_real (wg_value s W X idx)-exact)<=
    ((1+fp32_u)^4-1)*wg_footprint (fun a b=>Rabs (wr_M dR gR (wg_ic s) a b)) (oh mod 2) (ow mod 2)+
    (1+fp32_u)^4*wg_footprint (wg_chain_error dR gR (wg_ic s)) (oh mod 2) (ow mod 2))
    by exact (wg_value_error s W X idx L Words).
  destruct FE as [F E].
  rewrite cv71_bound in E.
  change (wg_footprint (fun a b=>Rabs (wr_M dR gR (wg_ic s) a b)) (oh mod 2) (ow mod 2)) with
    (cv71_M dR gR (wg_ic s) (oh mod 2) (ow mod 2)) in E.
  set (S:=cv71_S dR gR (wg_ic s) (oh mod 2) (ow mod 2)) in *;set (P:=cv71_P dR gR (wg_ic s) (oh mod 2) (ow mod 2)) in *;
  set (Q:=cv71_Q dR (wg_ic s) (oh mod 2) (ow mod 2)) in *;set (M:=cv71_M dR gR (wg_ic s) (oh mod 2) (ow mod 2)) in *.
  assert (S0:0<=S) by (unfold S,cv71_S,wg_footprint;repeat (apply policy_sum_nonneg;intros);
    apply Rmult_le_pos;[apply cv71_waV|apply cv71_waU]).
  assert (P0:0<=P) by (unfold P,cv71_P,wg_footprint;repeat (apply policy_sum_nonneg;intros);apply Rabs_pos).
  assert (Q0:0<=Q) by (unfold Q,cv71_Q,wg_footprint;repeat (apply policy_sum_nonneg;intros);apply cv71_waV).
  assert (M0:0<=M) by (unfold M,cv71_M,wg_footprint;repeat (apply policy_sum_nonneg;intros);apply Rabs_pos).
  pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
  pose proof cv71_pow4 as C4;pose proof cv71_pow8 as C8;pose proof cv71_pow2 as C2.
  assert (Y4:(1+fp32_u)^4<=1+5*fp32_u) by lra.
  assert (Yn:(1+fp32_u)^wg_ic s<=2) by (rewrite N;apply (wg_pow_channels 32);exact L||(unfold wg_L;cbn;lra)).
  assert (Yn0:1<=(1+fp32_u)^wg_ic s) by (apply policy_pow_ge_one;lra).
  assert (Ip:INR (wg_ic s)=32) by (rewrite N;cbn;lra).
  rewrite Ip in E.
  assert (Uv:fp32_u=/16777216) by exact fp32_u_value.
  assert (Tv:policy_tiny<=/1000000000000) by (unfold policy_tiny;rewrite fp32_tiny_value;lra).
  assert (Inner:((1+fp32_u)^8-1)*S+(1+fp32_u)^2*(4*policy_tiny)*Q+fp32_u*P+9*(32*policy_tiny)<=
    9*fp32_u*42+2*(4*policy_tiny)*700+fp32_u*53+9*(32*policy_tiny)).
  { assert (((1+fp32_u)^8-1)*S<=9*fp32_u*42) by
      (apply Rmult_le_compat;[pose proof (policy_pow_ge_one fp32_u 8);lra|exact S0|lra|exact HS]).
    assert ((1+fp32_u)^2*(4*policy_tiny)*Q<=2*(4*policy_tiny)*700) by
      (apply Rmult_le_compat;[pose proof (policy_pow_ge_one fp32_u 2);nra|exact Q0|nra|exact HQ]).
    assert (fp32_u*P<=fp32_u*53) by (apply Rmult_le_compat_l;lra).
    lra. }
  assert (Inner0:0<=((1+fp32_u)^8-1)*S+(1+fp32_u)^2*(4*policy_tiny)*Q+fp32_u*P+9*(32*policy_tiny)).
  { pose proof (policy_pow_ge_one fp32_u 8);pose proof (policy_pow_ge_one fp32_u 2);
    assert (0<=((1+fp32_u)^8-1)*S) by (apply Rmult_le_pos;lra).
    assert (0<=(1+fp32_u)^2*(4*policy_tiny)*Q) by (apply Rmult_le_pos;[apply Rmult_le_pos|];lra).
    assert (0<=fp32_u*P) by (apply Rmult_le_pos;lra);lra. }
  set (Jn:=((1+fp32_u)^8-1)*S+(1+fp32_u)^2*(4*policy_tiny)*Q+fp32_u*P+9*(32*policy_tiny)) in *.
  assert (B1:((1+fp32_u)^4-1)*M<=5*fp32_u*3) by
    (apply Rmult_le_compat;[pose proof (policy_pow_ge_one fp32_u 4);lra|exact M0|exact C4|exact HM]).
  assert (B2:(1+fp32_u)^4*((1+fp32_u)^wg_ic s*Jn)<=(1+5*fp32_u)*(2*(9*fp32_u*42+2*(4*policy_tiny)*700+fp32_u*53+9*(32*policy_tiny)))).
  { pose proof (policy_pow_ge_one fp32_u 4);apply Rmult_le_compat;[lra|nra|exact Y4|].
    apply Rmult_le_compat;[lra|exact Inner0|exact Yn|exact Inner]. }
  assert (Total:5*fp32_u*3+(1+5*fp32_u)*(2*(9*fp32_u*42+2*(4*policy_tiny)*700+fp32_u*53+9*(32*policy_tiny)))<=1/10000).
  { rewrite Uv;pose proof T0;lra. }
  split;[exact F|].
  assert (Abs:Rabs (fp32_word_real (wg_value s W X idx)-exact)<=1/10000) by lra.
  split;[exact Abs|pose proof (Rabs_pos exact);lra].
Qed.
