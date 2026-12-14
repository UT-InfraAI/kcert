(** * The published word of a TF32 convolution stage against the exact convolution, at a profile's allowances.

    [tg_published_exact] (Tf32ConvExact.v) bounds a word related to the declared source chain by the A100 budget
    ([tg_output_budget], 10 rounding allowances per k8 instruction) against the exact real convolution of the words
    read. [wpc_published_exact_at] is the same closed form for the budget [tg_output_budget_at params] of any TF32
    profile with the [8388608] denominator and [2^172] flush noise and at most 20 allowances ([wpc_profile]): the
    A100 ([10]), h100 [mma.sync] ([11]) and wgmma ([wgmma_tf32_documented_parameters], [20]) envelopes. The factor
    is [wpc_exact_factor allowances n]; the A100 one is its instance at 10 ([wpc_exact_factor_a100]), and the A100
    statements are unchanged. Used by the wgmma phase route (WgmmaPhaseConv.v). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy Tf32ConvExact.
Import ListNotations.
Open Scope R_scope.

(** ** The published word against the exact convolution, at a profile's allowances *)
Definition wpc_exact_factor (allowances n:nat) : R :=
 (2*tg_gamma 16777216 n+tg_gamma 8388608 (allowances*((n+7)/8)))*((1+sg_delta)*(1+sg_delta))+(2*sg_delta+sg_delta*sg_delta).
Lemma wpc_exact_factor_a100 : forall n,tg_exact_factor n=wpc_exact_factor 10 n.
Proof. reflexivity. Qed.
(** The TF32 profiles whose envelope this file covers: the A100, h100 [mma.sync] and wgmma ones. *)
Definition wpc_profile (params:mma_tf32_parameters) :=
 mma_tf32_denominator params=8388608%Z /\ mma_tf32_flush_noise params=(2^172)%Z /\
 (mma_tf32_rounding_allowances params<=20)%nat.
Lemma wpc_profile_wgmma : wpc_profile wgmma_tf32_documented_parameters.
Proof. repeat split;cbn;lia. Qed.
Lemma wpc_profile_a100 : wpc_profile a100_mma_tf32_envelope_parameters.
Proof. repeat split;cbn;lia. Qed.

Theorem wpc_published_exact_at : forall params,wpc_profile params ->
 forall s w x b oc p published,(tg_terms s<=tg_term_limit)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget_at params s w x b oc p) (tg_source_chain s w x b oc p) published ->
 policy_finite published /\
 Rabs (fp32_word_real published-tg_exact s w x b oc p)<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60).
Proof.
 intros params [Den [Noise Allow]] s w x b oc p published Terms WV XV WS XS Related.
 unfold tg_term_limit in Terms.
 set (ra:=mma_tf32_rounding_allowances params) in *.
 destruct (tg_small_source_error s w x b oc p Terms WV XV WS XS) as [us [Us Source]].
 destruct (tg_ideal_real s w x b oc p WV XV WS XS) as [Ideal NormReal].
 set (n:=tg_terms s) in *.
 set (T:=tg_norm s w x b oc p) in *.
 set (I:=tg_ideal s w x b oc p) in *.
 set (M:=tg_magnitude s w x b oc p) in *.
 set (E:=tg_exact s w x b oc p) in *.
 pose proof (tg_magnitude_nonneg s w x b oc p) as M0;fold M in M0.
 assert (T0:(0<=T)%Z) by (unfold T,tg_norm;rewrite <-(zsum_zero n);apply zsum_le;intros;apply Z.abs_nonneg).
 set (SB:=tf32_source_budget n T) in *.
 set (AB:=accumulation_error_budget (tg_steps s*ra) 8388608 (2^172) T).
 assert (OB:tg_output_budget_at params s w x b oc p=budget_ceil (SB+AB) mma_tf32_seed_scale).
 { unfold tg_output_budget_at,tc_budget,AB,SB,ra;rewrite Den,Noise;reflexivity. }
 set (u149:=bpow radix2 (-149)).
 set (u298:=bpow radix2 (-298)).
 assert (P149:0<u149) by apply bpow_gt_0.
 assert (P298:0<u298) by apply bpow_gt_0.
 assert (Scale:IZR mma_tf32_seed_scale*u298=u149).
 { unfold mma_tf32_seed_scale,u298,u149;change (IZR (2^149)) with (bpow radix2 149);rewrite <-bpow_plus;reflexivity. }
 destruct (fp32_units_real _ _ Us) as [_ SourceValue].
 assert (SrcIdeal:Rabs (fp32_word_real (tg_source_chain s w x b oc p)-IZR I*u298)<=IZR SB*u298).
 { rewrite SourceValue;fold u149;rewrite <-Scale.
   apply IZR_le in Source;rewrite abs_IZR,minus_IZR,mult_IZR in Source.
   replace (IZR us*(IZR mma_tf32_seed_scale*u298)-IZR I*u298) with ((IZR mma_tf32_seed_scale*IZR us-IZR I)*u298) by ring.
   rewrite Rabs_mult,(Rabs_pos_eq u298) by lra;apply Rmult_le_compat_r;lra. }
 assert (SB0:(0<=SB)%Z) by (apply accumulation_error_nonnegative;lia).
 assert (AB0:(0<=AB)%Z) by (apply accumulation_error_nonnegative;lia).
 assert (PubSrc:policy_finite published /\
   Rabs (fp32_word_real published-fp32_word_real (tg_source_chain s w x b oc p))<=(IZR SB+IZR AB)*u298+u149).
 { destruct Related as [Same|[us' [un [Us' [Un Close]]]]].
   - rewrite Same;split;[exact (tg_units_finite _ _ Us)|rewrite Rminus_diag,Rabs_R0].
     assert (0<=IZR SB) by (apply IZR_le;lia);assert (0<=IZR AB) by (apply IZR_le;lia);nra.
   - rewrite Us in Us';injection Us' as <-.
     split;[exact (tg_units_finite _ _ Un)|].
     destruct (fp32_units_real _ _ Un) as [_ PubValue].
     rewrite PubValue,SourceValue;fold u149.
     replace (IZR un*u149-IZR us*u149) with (-(IZR us-IZR un)*u149) by ring.
     rewrite Rabs_mult,Rabs_Ropp,(Rabs_pos_eq u149) by lra.
     rewrite OB in Close;apply IZR_le in Close;rewrite abs_IZR,minus_IZR in Close.
     pose proof (tg_ceil_real (SB+AB) mma_tf32_seed_scale ltac:(unfold mma_tf32_seed_scale;lia)) as C.
     rewrite plus_IZR in C.
     assert (Rabs (IZR us-IZR un)*u149<=(IZR (SB)+IZR AB)/IZR mma_tf32_seed_scale*u149+u149).
     { apply Rle_trans with (((IZR SB+IZR AB)/IZR mma_tf32_seed_scale+1)*u149);[apply Rmult_le_compat_r;lra|lra]. }
     assert (Div:(IZR SB+IZR AB)/IZR mma_tf32_seed_scale*u149=(IZR SB+IZR AB)*u298).
     { rewrite <-Scale;field;unfold mma_tf32_seed_scale;apply not_0_IZR;lia. }
     lra. }
 destruct PubSrc as [Finite PubSrc];split;[exact Finite|].
 assert (TR:IZR T*u298<=(1+sg_delta)*(1+sg_delta)*M+INR n*bpow radix2 (-78)) by exact NormReal.
 pose proof (tg_budget_real n 16777216 (2^148) T ltac:(lia) ltac:(lia) T0) as SBR;fold (tf32_source_budget n T) in SBR;fold SB in SBR.
 pose proof (tg_budget_real (tg_steps s*ra) 8388608 (2^172) T ltac:(lia) ltac:(lia) T0) as ABR.
 fold AB in ABR.
 change (IZR 16777216) with 16777216 in SBR;change (IZR 8388608) with 8388608 in ABR.
 fold (tg_gamma 16777216 n) in SBR.
 assert (StepsEq:(tg_steps s*ra=ra*((n+7)/8))%nat) by (unfold tg_steps,n;lia).
 rewrite StepsEq in ABR;fold (tg_gamma 8388608 (ra*((n+7)/8))) in ABR.
 set (g24:=tg_gamma 16777216 n) in *;set (g23:=tg_gamma 8388608 (ra*((n+7)/8))) in *.
 assert (Nlimit:INR n<=18432) by (replace 18432 with (INR 18432) by (rewrite INR_IZR_INZ;reflexivity);apply le_INR;exact Terms).
 assert (G24:0<=g24) by (apply tg_gamma_nonneg;lra).
 assert (G23:0<=g23) by (apply tg_gamma_nonneg;lra).
 assert (G24up:g24<=1/100).
 { apply Rle_trans with (tg_gamma 16777216 18432);[apply tg_gamma_monotone;[lra|exact Terms]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/16777216) 18432 ltac:(lra)
     ltac:(replace (INR 18432) with 18432 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G.
   replace (INR 18432) with 18432 in G by (rewrite INR_IZR_INZ;reflexivity);lra. }
 assert (G23up:g23<=1/100).
 { assert (Steps:(ra*((n+7)/8)<=20*2304)%nat).
   { assert (Q:((n+7)/8<2305)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
     apply Nat.mul_le_mono;lia. }
   assert (I46080:INR (20*2304)=46080) by (rewrite mult_INR;replace (INR 20) with 20 by (rewrite INR_IZR_INZ;reflexivity);
     replace (INR 2304) with 2304 by (rewrite INR_IZR_INZ;reflexivity);lra).
   apply Rle_trans with (tg_gamma 8388608 (20*2304));[apply tg_gamma_monotone;[lra|exact Steps]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/8388608) (20*2304) ltac:(lra) ltac:(rewrite I46080;lra)) as G.
   rewrite I46080 in G;lra. }
 assert (N24:16777216*(1+IZR (2^148))*u298<=bpow radix2 (-125)).
 { change (IZR (2^148)) with (bpow radix2 148).
   replace (16777216*(1+bpow radix2 148)*u298) with (bpow radix2 (-274)+bpow radix2 (-126)).
   2:{ unfold u298;change 16777216 with (bpow radix2 24);rewrite Rmult_plus_distr_l,Rmult_plus_distr_r,Rmult_1_r,<-!bpow_plus;reflexivity. }
   assert (bpow radix2 (-274)<=bpow radix2 (-126)) by (apply bpow_le;lia).
   assert (bpow radix2 (-125)=2*bpow radix2 (-126)) by (change 2 with (bpow radix2 1);rewrite <-bpow_plus;reflexivity).
   lra. }
 assert (N23:8388608*(1+IZR (2^172))*u298<=bpow radix2 (-102)).
 { change (IZR (2^172)) with (bpow radix2 172).
   replace (8388608*(1+bpow radix2 172)*u298) with (bpow radix2 (-275)+bpow radix2 (-103)).
   2:{ unfold u298;change 8388608 with (bpow radix2 23);rewrite Rmult_plus_distr_l,Rmult_plus_distr_r,Rmult_1_r,<-!bpow_plus;reflexivity. }
   assert (bpow radix2 (-275)<=bpow radix2 (-103)) by (apply bpow_le;lia).
   assert (bpow radix2 (-102)=2*bpow radix2 (-103)) by (change 2 with (bpow radix2 1);rewrite <-bpow_plus;reflexivity).
   lra. }
 assert (SBu:IZR SB*u298<=g24*(IZR T*u298)+g24*bpow radix2 (-125)).
 { apply Rle_trans with (g24*(IZR T+16777216*(1+IZR (2^148)))*u298);[apply Rmult_le_compat_r;lra|].
   assert (g24*(16777216*(1+IZR (2^148))*u298)<=g24*bpow radix2 (-125)) by (apply Rmult_le_compat_l;lra).
   lra. }
 assert (ABu:IZR AB*u298<=g23*(IZR T*u298)+g23*bpow radix2 (-102)).
 { apply Rle_trans with (g23*(IZR T+8388608*(1+IZR (2^172)))*u298);[apply Rmult_le_compat_r;lra|].
   assert (g23*(8388608*(1+IZR (2^172))*u298)<=g23*bpow radix2 (-102)) by (apply Rmult_le_compat_l;lra).
   lra. }
 assert (Tri:Rabs (fp32_word_real published-E)<=Rabs (fp32_word_real published-fp32_word_real (tg_source_chain s w x b oc p))+
   Rabs (fp32_word_real (tg_source_chain s w x b oc p)-IZR I*u298)+Rabs (IZR I*u298-E)).
 { set (a:=fp32_word_real published);set (c:=fp32_word_real (tg_source_chain s w x b oc p)).
   replace (a-E) with ((a-c)+(c-IZR I*u298)+(IZR I*u298-E)) by ring.
   pose proof (Rabs_triang ((a-c)+(c-IZR I*u298)) (IZR I*u298-E));pose proof (Rabs_triang (a-c) (c-IZR I*u298));lra. }
 assert (IdealU:Rabs (IZR I*u298-E)<=(2*sg_delta+sg_delta*sg_delta)*M+INR n*bpow radix2 (-78)) by exact Ideal.
 assert (Tsum:(2*g24+g23)*(IZR T*u298)<=(2*g24+g23)*((1+sg_delta)*(1+sg_delta)*M+INR n*bpow radix2 (-78)))
   by (apply Rmult_le_compat_l;lra).
 assert (Floor:(2*g24+g23)*(INR n*bpow radix2 (-78))+2*g24*bpow radix2 (-125)+g23*bpow radix2 (-102)+u149+
   INR n*bpow radix2 (-78)<=bpow radix2 (-60)).
 { assert (B78:INR n*bpow radix2 (-78)<=bpow radix2 (-63)).
   { apply Rle_trans with (32768*bpow radix2 (-78));[apply Rmult_le_compat_r;[apply bpow_ge_0|lra]|].
     change 32768 with (bpow radix2 15);rewrite <-bpow_plus;apply Req_le;reflexivity. }
   assert (bpow radix2 (-125)<=bpow radix2 (-63)) by (apply bpow_le;lia).
   assert (bpow radix2 (-102)<=bpow radix2 (-63)) by (apply bpow_le;lia).
   assert (u149<=bpow radix2 (-63)) by (apply bpow_le;lia).
   assert (bpow radix2 (-60)=8*bpow radix2 (-63)) by (change 8 with (bpow radix2 3);rewrite <-bpow_plus;reflexivity).
   pose proof (bpow_ge_0 radix2 (-63));pose proof (pos_INR n);pose proof (bpow_ge_0 radix2 (-78)).
   assert ((2*g24+g23)*(INR n*bpow radix2 (-78))<=1*bpow radix2 (-63))
     by (apply Rmult_le_compat;first [lra|apply Rmult_le_pos;lra]).
   assert (2*g24*bpow radix2 (-125)<=1*bpow radix2 (-63)) by (apply Rmult_le_compat;lra).
   assert (g23*bpow radix2 (-102)<=1*bpow radix2 (-63)) by (apply Rmult_le_compat;lra).
   lra. }
 unfold wpc_exact_factor;fold n;fold g24 g23.
 lra.
Qed.

