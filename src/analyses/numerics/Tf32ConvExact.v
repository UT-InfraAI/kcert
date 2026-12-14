(** * The TF32 convolution stage against the exact real convolution (#482).

    The stage relation of a 2D/3D TF32 convolution stage ([tg_stage_relation], and
    [tr_stage_relation] under the v2 value premises; numerics/output/Tf32PipelineStage.v) relates every
    published word to the declared source chain of its output:
    [tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) published].
    This module bounds such a word against the exact real convolution of the caller's FP32 words,

      [tg_exact s w x b oc p = sum over the inside terms k of w_k x_k],

    in closed form ([tg_published_exact_within_limit]): when every weight and input word is valid and small
    ([tc_words_small], the v2 premise [|x| < 2^56]) and there are at most 4608 terms,

      [|published - tg_exact| <= tg_exact_factor (tg_terms s) * tg_magnitude + 2^-60],

    with [tg_magnitude = sum over the inside terms of |w_k| |x_k|] and

      [tg_exact_factor n = (2 gamma_24(n) + gamma_23(10 ceil(n/8))) (1 + 2^-11)^2 + 2^-10 + 2^-22],

    where [gamma_d(m) = (1 + 2^-d)^m - 1]. The three parts are:
    - [tf32-rna/v1] of both operands ([sg_rna_real]): [2^-10 + 2^-22], relative to the magnitude;
    - the sequential source chain against the exact sum of the TF32 products
      ([tf32_chain_error]): [gamma_24(n)], counted twice;
    - the published word against the source word ([tg_output_budget]): the native
      [tc_a100_budget] [gamma_23(10 ceil(n/8))], plus one more [gamma_24(n)] and one unit [2^-149].
    [tg_exact_factor_576] evaluates the factor at 576 terms (a 3x3 window over 64 channels):
    [<= 1.132e-3].

    The device premise is not used here: it enters through the stage relation itself. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy.
Import ListNotations.
Open Scope R_scope.

(** ** The exact convolution of the caller words *)
Definition tg_exact s (w x:nat->Z) b oc p : R :=
 policy_sum (tg_terms s) (fun k=>if tg_insideb s p k then
   fp32_word_real (w (tg_weight_index s oc k))*fp32_word_real (x (tg_input_index s b p k)) else 0).
Definition tg_magnitude s (w x:nat->Z) b oc p : R :=
 policy_sum (tg_terms s) (fun k=>if tg_insideb s p k then
   Rabs (fp32_word_real (w (tg_weight_index s oc k)))*Rabs (fp32_word_real (x (tg_input_index s b p k))) else 0).
Definition tg_gamma (d:R) (m:nat) : R := (1+/d)^m-1.
Definition tg_exact_factor (n:nat) : R :=
 (2*tg_gamma 16777216 n+tg_gamma 8388608 (10*((n+7)/8)))*((1+sg_delta)*(1+sg_delta))+(2*sg_delta+sg_delta*sg_delta).

(** ** Accumulation budgets in closed form *)
Lemma tg_div_real : forall a d:Z,(0<d)%Z -> IZR (a/d)<=IZR a/IZR d.
Proof.
 intros a d D.
 pose proof (Z.mul_div_le a d D) as M;apply IZR_le in M;rewrite mult_IZR in M.
 assert (0<IZR d) by (apply IZR_lt;lia).
 apply Rmult_le_reg_l with (IZR d);[lra|].
 replace (IZR d*(IZR a/IZR d)) with (IZR a) by (field;lra);exact M.
Qed.
Lemma tg_ceil_real : forall n d:Z,(0<d)%Z -> IZR (budget_ceil n d)<=IZR n/IZR d+1.
Proof.
 intros n d D;unfold budget_ceil.
 pose proof (tg_div_real (n+d-1) d D) as E;rewrite minus_IZR,plus_IZR in E.
 assert (P:0<IZR d) by (apply IZR_lt;lia).
 replace ((IZR n+IZR d-1)/IZR d) with (IZR n/IZR d+1-/IZR d) in E by (field;lra).
 pose proof (Rinv_0_lt_compat _ P);lra.
Qed.
Theorem tg_budget_real : forall steps d noise norm,(0<d)%Z -> (0<=noise)%Z -> (0<=norm)%Z ->
 IZR (accumulation_error_budget steps d noise norm)<=((1+/IZR d)^steps-1)*(IZR norm+IZR d*(1+IZR noise)).
Proof.
 intros steps d noise norm D N T.
 assert (DP:0<IZR d) by (apply IZR_lt;lia).
 assert (NP:0<=IZR noise) by (apply IZR_le;lia).
 assert (TP:0<=IZR norm) by (apply IZR_le;lia).
 induction steps as [|n IH];[cbn;lra|].
 cbn [accumulation_error_budget].
 set (b:=accumulation_error_budget n d noise norm) in *.
 pose proof (tg_ceil_real (norm+b) d D) as C;rewrite plus_IZR in C.
 rewrite !plus_IZR;cbn [pow].
 set (p:=(1+/IZR d)^n) in *.
 set (K:=IZR norm+IZR d*(1+IZR noise)) in *.
 assert (E:(IZR norm+IZR b)/IZR d=IZR norm/IZR d+IZR b/IZR d) by (field;lra).
 assert (Kd:K/IZR d=IZR norm/IZR d+1+IZR noise) by (unfold K;field;lra).
 assert (Key:((1+/IZR d)*p-1)*K=(p-1)*K+(p-1)*K/IZR d+K/IZR d) by (field;lra).
 assert (B:IZR b/IZR d<=(p-1)*K/IZR d).
 { unfold Rdiv;apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact IH]. }
 lra.
Qed.
Lemma tg_gamma_nonneg : forall d m,0<d -> 0<=tg_gamma d m.
Proof.
 intros d m D;unfold tg_gamma;pose proof (policy_pow_ge_one (/d) m ltac:(left;apply Rinv_0_lt_compat;lra));lra.
Qed.
Lemma tg_gamma_monotone : forall d m n,0<d -> (m<=n)%nat -> tg_gamma d m<=tg_gamma d n.
Proof.
 intros d m n D L;unfold tg_gamma.
 pose proof (policy_pow_monotone (/d) m n ltac:(left;apply Rinv_0_lt_compat;lra) L);lra.
Qed.

(** ** The source chain under small words *)
Lemma tg_small_words : forall s w x b oc p k,tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 (floating_finiteb (tg_weight_word s w oc k)=true /\
  exists units,floating_finite_units Binary32 (tg_weight_word s w oc k)=Some units /\ (Z.abs units<=2^205)%Z) /\
 (floating_finiteb (tg_input_word s x b p k)=true /\
  exists units,floating_finite_units Binary32 (tg_input_word s x b p k)=Some units /\ (Z.abs units<=2^205)%Z).
Proof.
 intros s w x b oc p k WV XV WS XS;split;
  (edestruct tc_small_finite as [F U];[|eapply WS + eapply XS|split;[apply Bool.andb_true_iff in F;apply F|exact U]]);
  first [apply WV|apply XV].
Qed.

Lemma tg_small_source_error : forall s w x b oc p,(tg_terms s<=tg_term_limit)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 exists us,floating_finite_units Binary32 (tg_source_chain s w x b oc p)=Some us /\
 (Z.abs (mma_tf32_seed_scale*us-tg_ideal s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p))%Z.
Proof.
 intros s w x b oc p Terms WV XV WS XS.
 set (keep:=fun k=>tg_insideb s p k).
 set (L:=filter keep (seq 0 (tg_terms s))).
 set (a:=fun i=>tg_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tg_input_word s x b p (nth i L 0%nat)).
 assert (Chain:tg_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
 { unfold tg_source_chain,tg_source_step,tf32_chain_word.
   rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tg_weight_index s oc k)))
     (tf32_rna_word (x (tg_input_index s b p k))) acc)).
   fold L;rewrite tg_fold_nth;reflexivity. }
 assert (Units:forall i,(i<List.length L)%nat ->
   floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
 { intros i _;destruct (tg_small_words s w x b oc p (nth i L 0%nat) WV XV WS XS) as [[Wo _] [Xo _]].
   split;apply tc_finite_units;assumption. }
 assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)=tg_ideal s w x b oc p).
 { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k))%Z).
   unfold tg_ideal,tg_term_units;reflexivity. }
 assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)=tg_norm s w x b oc p).
 { rewrite tg_prefix_abs_sum;unfold a,c,L.
   rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k)))).
   unfold tg_norm,tg_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tg_insideb s p k);reflexivity. }
 assert (Len:(List.length L<=tg_terms s)%nat) by (unfold L;rewrite <-(length_seq (tg_terms s) 0) at 2;apply filter_length_le).
 assert (Term:forall k,(Z.abs (tg_term_units s w x b oc p k)<=2^410)%Z).
 { intros k;unfold tg_term_units;destruct (tg_insideb s p k);[|cbn;lia].
   destruct (tg_small_words s w x b oc p k WV XV WS XS) as [[_ [uw [Uw Bw]]] [_ [ux [Ux Bx]]]].
   unfold tc_units;rewrite Uw,Ux,Z.abs_mul.
   change (2^410)%Z with (2^205*2^205)%Z;apply Z.mul_le_mono_nonneg;lia. }
 assert (NormBound:(tg_norm s w x b oc p<=tf32_source_norm_limit)%Z).
 { unfold tg_norm.
   assert (Each:(zsum (tg_terms s) (fun k=>Z.abs (tg_term_units s w x b oc p k))<=zsum (tg_terms s) (fun _=>2^410))%Z)
     by (apply zsum_le;intros k _;apply Term).
   assert (Const:forall m,zsum m (fun _=>2^410)%Z=(Z.of_nat m*2^410)%Z) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
   rewrite Const in Each;unfold tf32_source_norm_limit.
   assert ((Z.of_nat (tg_terms s)*2^410<=18432*2^410)%Z) by (unfold tg_term_limit in Terms;apply Z.mul_le_mono_nonneg_r;lia).
   change (3*2^423)%Z with (24576*2^410)%Z;lia. }
 assert (Norm:(tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)<=tf32_source_norm_limit)%Z)
   by (rewrite Abs;exact NormBound).
 destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
   ltac:(unfold tf32_source_step_limit,tg_term_limit in *;lia) Norm) as [us [Units' Bound]].
 exists us;rewrite Chain;split;[exact Units'|].
 rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
 assert (Steps:(tf32_source_budget (List.length L) (tg_norm s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p))%Z).
 { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
   unfold tg_norm;rewrite <-(zsum_zero (tg_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
 lia.
Qed.

(** ** Real values of the TF32 products *)
Lemma tg_p298 : bpow radix2 (-298)=bpow radix2 (-149)*bpow radix2 (-149).
Proof. rewrite <-bpow_plus;reflexivity. Qed.
Lemma tg_rna_bound : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
 Rabs (fp32_word_real raw-fp32_word_real (tf32_rna_word raw))<=sg_delta*Rabs (fp32_word_real raw)+sg_tau /\
 Rabs (fp32_word_real (tf32_rna_word raw))<=bpow radix2 56 /\ Rabs (fp32_word_real raw)<=bpow radix2 57.
Proof.
 intros raw Valid Small.
 pose proof (sg_rna_real raw Valid Small) as R;unfold sg_residual in R.
 destruct (tc_small_units raw Valid Small) as [u [U B]].
 destruct (fp32_units_real _ _ U) as [_ Value].
 assert (Rounded:Rabs (fp32_word_real (tf32_rna_word raw))<=bpow radix2 56).
 { rewrite Value,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
   rewrite <-abs_IZR;apply IZR_le in B.
   replace (bpow radix2 56) with (IZR (2^205)*bpow radix2 (-149)).
   - apply Rmult_le_compat_r;[apply bpow_ge_0|exact B].
   - change (IZR (2^205)) with (bpow radix2 205);rewrite <-bpow_plus;reflexivity. }
 split;[exact R|split;[exact Rounded|]].
 destruct sg_constants_positive as [D0 T0].
 assert (Tau:sg_tau<=1) by (unfold sg_tau;change 1 with (bpow radix2 0);apply bpow_le;lia).
 assert (Two:bpow radix2 57=2*bpow radix2 56) by (change 2 with (bpow radix2 1);rewrite <-bpow_plus;reflexivity).
 assert (One:2<=bpow radix2 56) by (change 2 with (bpow radix2 1);apply bpow_le;lia).
 pose proof (Rabs_triang_inv (fp32_word_real raw) (fp32_word_real (tf32_rna_word raw))) as T.
 unfold sg_delta in *;lra.
Qed.

(** One product of rounded operands against the exact product, and its magnitude. *)
Lemma tg_product_real : forall a c ra rc,
 Rabs (a-ra)<=sg_delta*Rabs a+sg_tau -> Rabs (c-rc)<=sg_delta*Rabs c+sg_tau ->
 Rabs a<=bpow radix2 57 -> Rabs c<=bpow radix2 57 ->
 Rabs (ra*rc-a*c)<=(2*sg_delta+sg_delta*sg_delta)*(Rabs a*Rabs c)+bpow radix2 (-78) /\
 Rabs ra*Rabs rc<=(1+sg_delta)*(1+sg_delta)*(Rabs a*Rabs c)+bpow radix2 (-78).
Proof.
 intros a c ra rc Ea Ec Ba Bc.
 destruct sg_constants_positive as [D0 T0].
 assert (Dv:sg_delta=/2048) by reflexivity.
 assert (Tv:sg_tau*bpow radix2 59<=bpow radix2 (-78)) by (unfold sg_tau;rewrite <-bpow_plus;apply Req_le;reflexivity).
 assert (B57:bpow radix2 59=4*bpow radix2 57) by (change 4 with (bpow radix2 2);rewrite <-bpow_plus;reflexivity).
 assert (TT:sg_tau<=1) by (unfold sg_tau;change 1 with (bpow radix2 0);apply bpow_le;lia).
 assert (P57:0<=bpow radix2 57) by apply bpow_ge_0.
 pose proof (Rabs_pos a);pose proof (Rabs_pos c).
 assert (Ra:Rabs ra<=(1+sg_delta)*Rabs a+sg_tau).
 { pose proof (Rabs_triang_inv ra a) as T;rewrite Rabs_minus_sym in Ea;lra. }
 assert (Rc:Rabs rc<=(1+sg_delta)*Rabs c+sg_tau).
 { pose proof (Rabs_triang_inv rc c) as T;rewrite Rabs_minus_sym in Ec;lra. }
 pose proof (Rabs_pos ra);pose proof (Rabs_pos rc).
 assert (Mag:Rabs ra*Rabs rc<=((1+sg_delta)*Rabs a+sg_tau)*((1+sg_delta)*Rabs c+sg_tau))
   by (apply Rmult_le_compat;lra).
 assert (Small:sg_tau*((1+sg_delta)*(Rabs a+Rabs c)+sg_tau+Rabs a+sg_delta*Rabs a)<=bpow radix2 (-78)).
 { apply Rle_trans with (sg_tau*bpow radix2 59);[|exact Tv].
   apply Rmult_le_compat_l;[lra|].
   assert (2<=bpow radix2 57) by (change 2 with (bpow radix2 1);apply bpow_le;lia).
   unfold sg_delta in *;lra. }
 split.
 - replace (ra*rc-a*c) with ((ra-a)*rc+a*(rc-c)) by ring.
   pose proof (Rabs_triang ((ra-a)*rc) (a*(rc-c))).
   rewrite !Rabs_mult in H3.
   rewrite (Rabs_minus_sym ra a),(Rabs_minus_sym rc c) in H3.
   assert (Rabs (a-ra)*Rabs rc<=(sg_delta*Rabs a+sg_tau)*((1+sg_delta)*Rabs c+sg_tau))
     by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   assert (Rabs a*Rabs (c-rc)<=Rabs a*(sg_delta*Rabs c+sg_tau)) by (apply Rmult_le_compat_l;lra).
   assert (Rabs a*Rabs c*sg_tau*sg_delta>=0) by (apply Rle_ge;repeat apply Rmult_le_pos;lra).
   nra.
 - nra.
Qed.

Lemma tg_policy_sum_minus : forall n f g,policy_sum n f-policy_sum n g=policy_sum n (fun i=>f i-g i).
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite <-IH;ring]. Qed.

(** The ideal (the exact sum of the TF32 products) and the norm, in real numbers. *)
Lemma tg_ideal_real : forall s w x b oc p,tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 Rabs (IZR (tg_ideal s w x b oc p)*bpow radix2 (-298)-tg_exact s w x b oc p)<=
  (2*sg_delta+sg_delta*sg_delta)*tg_magnitude s w x b oc p+INR (tg_terms s)*bpow radix2 (-78) /\
 IZR (tg_norm s w x b oc p)*bpow radix2 (-298)<=
  (1+sg_delta)*(1+sg_delta)*tg_magnitude s w x b oc p+INR (tg_terms s)*bpow radix2 (-78).
Proof.
 intros s w x b oc p WV XV WS XS.
 set (n:=tg_terms s).
 assert (Each:forall k,
   let r:=if tg_insideb s p k then fp32_word_real (tg_weight_word s w oc k)*fp32_word_real (tg_input_word s x b p k) else 0 in
   let ar:=if tg_insideb s p k then Rabs (fp32_word_real (tg_weight_word s w oc k))*Rabs (fp32_word_real (tg_input_word s x b p k)) else 0 in
   let e:=if tg_insideb s p k then fp32_word_real (w (tg_weight_index s oc k))*fp32_word_real (x (tg_input_index s b p k)) else 0 in
   let m:=if tg_insideb s p k then Rabs (fp32_word_real (w (tg_weight_index s oc k)))*Rabs (fp32_word_real (x (tg_input_index s b p k))) else 0 in
   IZR (tg_term_units s w x b oc p k)*bpow radix2 (-298)=r /\
   IZR (Z.abs (tg_term_units s w x b oc p k))*bpow radix2 (-298)=ar /\
   Rabs (r-e)<=(2*sg_delta+sg_delta*sg_delta)*m+bpow radix2 (-78) /\
   ar<=(1+sg_delta)*(1+sg_delta)*m+bpow radix2 (-78)).
 { intros k r ar e m;unfold r,ar,e,m,tg_term_units;clear r ar e m.
   pose proof (bpow_gt_0 radix2 (-78)) as F0.
   destruct (tg_insideb s p k);[|cbn;rewrite Rmult_0_l,Rminus_0_r,Rabs_R0;
     destruct sg_constants_positive;repeat split;try lra].
   destruct (tg_small_words s w x b oc p k WV XV WS XS) as [[Wo [uw [Uw _]]] [Xo [ux [Ux _]]]].
   destruct (fp32_units_real _ _ Uw) as [_ Rw];destruct (fp32_units_real _ _ Ux) as [_ Rx].
   unfold tc_units;rewrite Uw,Ux.
   assert (Prod:IZR (uw*ux)*bpow radix2 (-298)=fp32_word_real (tg_weight_word s w oc k)*fp32_word_real (tg_input_word s x b p k))
     by (rewrite Rw,Rx,mult_IZR,tg_p298;ring).
   destruct (tg_rna_bound _ (WV (tg_weight_index s oc k)) (WS _)) as [Ew [_ Bw]].
   destruct (tg_rna_bound _ (XV (tg_input_index s b p k)) (XS _)) as [Ex [_ Bx]].
   fold (tg_weight_word s w oc k) in Ew;fold (tg_input_word s x b p k) in Ex.
   destruct (tg_product_real _ _ _ _ Ew Ex Bw Bx) as [Pe Pm].
   split;[exact Prod|split;[|split;[exact Pe|exact Pm]]].
   rewrite Z.abs_mul,mult_IZR,!abs_IZR,Rw,Rx,!Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
   rewrite tg_p298;ring. }
 assert (Ideal:IZR (tg_ideal s w x b oc p)*bpow radix2 (-298)=
   policy_sum n (fun k=>if tg_insideb s p k then fp32_word_real (tg_weight_word s w oc k)*fp32_word_real (tg_input_word s x b p k) else 0)).
 { unfold tg_ideal;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
   apply policy_sum_ext;intros k _;rewrite Rmult_comm;apply (Each k). }
 assert (Norm:IZR (tg_norm s w x b oc p)*bpow radix2 (-298)=
   policy_sum n (fun k=>if tg_insideb s p k then Rabs (fp32_word_real (tg_weight_word s w oc k))*Rabs (fp32_word_real (tg_input_word s x b p k)) else 0)).
 { unfold tg_norm;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
   apply policy_sum_ext;intros k _;rewrite Rmult_comm;apply (Each k). }
 split.
 - rewrite Ideal;unfold tg_exact;fold n;rewrite tg_policy_sum_minus.
   eapply Rle_trans;[apply policy_sum_abs_le with (Y:=fun k=>(2*sg_delta+sg_delta*sg_delta)*
     (if tg_insideb s p k then Rabs (fp32_word_real (w (tg_weight_index s oc k)))*Rabs (fp32_word_real (x (tg_input_index s b p k))) else 0)+
     bpow radix2 (-78));intros k _;apply (Each k)|].
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;unfold tg_magnitude;fold n;lra.
 - rewrite Norm.
   eapply Rle_trans;[apply policy_sum_le with (g:=fun k=>(1+sg_delta)*(1+sg_delta)*
     (if tg_insideb s p k then Rabs (fp32_word_real (w (tg_weight_index s oc k)))*Rabs (fp32_word_real (x (tg_input_index s b p k))) else 0)+
     bpow radix2 (-78));intros k _;apply (Each k)|].
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;unfold tg_magnitude;fold n;lra.
Qed.

(** ** The published word against the exact convolution *)
Lemma tg_units_finite : forall w u,floating_finite_units Binary32 w=Some u -> policy_finite w.
Proof.
 intros w u U;destruct (fp32_units_real w u U) as [F _];split;[|exact F].
 rewrite (floating_finite_units_ieee Binary32 eq_refl) in U;destruct (floating_raw_validb Binary32 w) eqn:V;[|discriminate].
 apply floating_raw_validb_spec;exact V.
Qed.
Lemma tg_magnitude_nonneg : forall s w x b oc p,0<=tg_magnitude s w x b oc p.
Proof.
 intros;unfold tg_magnitude;apply policy_sum_nonneg;intros k _;destruct (tg_insideb s p k);
  [apply Rmult_le_pos;apply Rabs_pos|lra].
Qed.

Theorem tg_published_exact_within_limit : forall s w x b oc p published,(tg_terms s<=tg_term_limit)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) published ->
 policy_finite published /\
 Rabs (fp32_word_real published-tg_exact s w x b oc p)<=
  tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60).
Proof.
 intros s w x b oc p published Terms WV XV WS XS Related.
 unfold tg_term_limit in Terms.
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
 set (AB:=tc_a100_budget (tg_steps s*10) T).
 assert (OB:tg_output_budget s w x b oc p=budget_ceil (SB+AB) mma_tf32_seed_scale) by reflexivity.
 (* real numbers *)
 set (u149:=bpow radix2 (-149)).
 set (u298:=bpow radix2 (-298)).
 assert (P149:0<u149) by apply bpow_gt_0.
 assert (P298:0<u298) by apply bpow_gt_0.
 assert (Scale:IZR mma_tf32_seed_scale*u298=u149).
 { unfold mma_tf32_seed_scale,u298,u149;change (IZR (2^149)) with (bpow radix2 149);rewrite <-bpow_plus;reflexivity. }
 destruct (fp32_units_real _ _ Us) as [_ SourceValue].
 (* |source - ideal| *)
 assert (SrcIdeal:Rabs (fp32_word_real (tg_source_chain s w x b oc p)-IZR I*u298)<=IZR SB*u298).
 { rewrite SourceValue;fold u149;rewrite <-Scale.
   apply IZR_le in Source;rewrite abs_IZR,minus_IZR,mult_IZR in Source.
   replace (IZR us*(IZR mma_tf32_seed_scale*u298)-IZR I*u298) with ((IZR mma_tf32_seed_scale*IZR us-IZR I)*u298) by ring.
   rewrite Rabs_mult,(Rabs_pos_eq u298) by lra;apply Rmult_le_compat_r;lra. }
 assert (SB0:(0<=SB)%Z) by (apply accumulation_error_nonnegative;lia).
 assert (AB0:(0<=AB)%Z) by (apply accumulation_error_nonnegative;lia).
 (* |published - source| *)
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
 (* the budgets in real numbers *)
 assert (TR:IZR T*u298<=(1+sg_delta)*(1+sg_delta)*M+INR n*bpow radix2 (-78)) by exact NormReal.
 pose proof (tg_budget_real n 16777216 (2^148) T ltac:(lia) ltac:(lia) T0) as SBR;fold (tf32_source_budget n T) in SBR;fold SB in SBR.
 pose proof (tg_budget_real (tg_steps s*10) 8388608 (2^172) T ltac:(lia) ltac:(lia) T0) as ABR.
 fold (tc_a100_budget (tg_steps s*10) T) in ABR;fold AB in ABR.
 change (IZR 16777216) with 16777216 in SBR;change (IZR 8388608) with 8388608 in ABR.
 fold (tg_gamma 16777216 n) in SBR.
 assert (StepsEq:(tg_steps s*10=10*((n+7)/8))%nat) by (unfold tg_steps,n;lia).
 rewrite StepsEq in ABR;fold (tg_gamma 8388608 (10*((n+7)/8))) in ABR.
 set (g24:=tg_gamma 16777216 n) in *;set (g23:=tg_gamma 8388608 (10*((n+7)/8))) in *.
 assert (G24:0<=g24) by (apply tg_gamma_nonneg;lra).
 assert (G23:0<=g23) by (apply tg_gamma_nonneg;lra).
 (* gamma bounds: n <= 18432 and 10 ceil(n/8) <= 23040 *)
 assert (Nlimit:INR n<=18432) by (replace 18432 with (INR 18432) by (rewrite INR_IZR_INZ;reflexivity);apply le_INR;exact Terms).
 assert (G24up:g24<=1/100).
 { apply Rle_trans with (tg_gamma 16777216 18432);[apply tg_gamma_monotone;[lra|exact Terms]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/16777216) 18432 ltac:(lra)
     ltac:(replace (INR 18432) with 18432 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G.
   replace (INR 18432) with 18432 in G by (rewrite INR_IZR_INZ;reflexivity);lra. }
 assert (G23up:g23<=1/100).
 { assert (Steps:(10*((n+7)/8)<=10*2304)%nat).
   { assert (Q:((n+7)/8<2305)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
     lia. }
   assert (I23040:INR (10*2304)=23040) by (rewrite mult_INR;replace (INR 10) with 10 by (rewrite INR_IZR_INZ;reflexivity);
     replace (INR 2304) with 2304 by (rewrite INR_IZR_INZ;reflexivity);lra).
   apply Rle_trans with (tg_gamma 8388608 (10*2304));[apply tg_gamma_monotone;[lra|exact Steps]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/8388608) (10*2304) ltac:(lra) ltac:(rewrite I23040;lra)) as G.
   rewrite I23040 in G;lra. }
 (* noise terms of the budgets *)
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
 (* collect *)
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
 unfold tg_exact_factor;fold n;fold g24 g23.
 lra.
Qed.

(** The original statement remains available to existing model proofs. *)
Theorem tg_published_exact : forall s w x b oc p published,(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) published ->
 policy_finite published /\
 Rabs (fp32_word_real published-tg_exact s w x b oc p)<=
  tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60).
Proof.
 intros s w x b oc p published Terms.
 apply tg_published_exact_within_limit;unfold tg_term_limit;lia.
Qed.

(** The factor at 576 terms (a 3x3 window over 64 input channels). *)
Theorem tg_exact_factor_576 : tg_exact_factor 576<=1132/1000000.
Proof.
 unfold tg_exact_factor,tg_gamma.
 change ((576+7)/8)%nat with 72%nat;change (10*72)%nat with 720%nat.
 pose proof (policy_gamma_bound (/16777216) 576 ltac:(lra)
   ltac:(replace (INR 576) with 576 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G1.
 pose proof (policy_gamma_bound (/8388608) 720 ltac:(lra)
   ltac:(replace (INR 720) with 720 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G2.
 replace (INR 576) with 576 in G1 by (rewrite INR_IZR_INZ;reflexivity).
 replace (INR 720) with 720 in G2 by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (policy_pow_ge_one (/16777216) 576 ltac:(lra)).
 pose proof (policy_pow_ge_one (/8388608) 720 ltac:(lra)).
 unfold sg_delta;nra.
Qed.
