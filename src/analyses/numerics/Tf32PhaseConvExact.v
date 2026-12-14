(** * The TF32 phase convolution stage against the exact real convolution (#496).

    The phase plan of a strided transposed convolution (#442, spec/machine/Tf32PhaseConvContraction.v)
    publishes, for every output, a word related to the declared source chain of its present terms by
    [tq_output_budget] ([source_api_tf32_phase_conv_refinement]; the pipeline stage relation
    [tq_stage_relation] of numerics/output/Tf32PipelineStage.v). This module restates that relation
    against the exact real transposed convolution of the caller's FP32 words,

      [tq_exact s w x b oc p = sum over the present terms k of w_k x_k],

    in the closed form of [tg_published_exact] (Tf32ConvExact.v, #483), with the same factor
    [tg_exact_factor] at [K = tq_terms s] ([tq_published_exact]): when every weight and input word is
    valid and small ([tc_words_small], [|x| < 2^56]) and there are at most 4096 terms,

      [|published - tq_exact| <= tg_exact_factor (tq_terms s) * tq_magnitude + 2^-60],

    with [tq_magnitude = sum over the present terms of |w_k| |x_k|]. The phase plan contracts an output
    over its phase class only, in [ceil(|terms(phase)|/8) <= ceil(K/8)] instructions; the factor is
    monotone in that count, so the stride-1 factor bounds it. #483's chain lemmas
    ([policy_chain_error] and the transport stages of spec/numerics/PolicyTransport.v) therefore compose
    with a phase stage exactly as with a 2D/3D convolution stage.

    The device premise is not used here: it enters through the stage relation itself. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape Tf32PhaseOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy Tf32ConvExact
 Tf32PhaseConvNumerics.
Import ListNotations.
Open Scope R_scope.

(** ** The exact transposed convolution of the caller words *)
Definition tq_exact s (w x:nat->Z) b oc p : R :=
 policy_sum (tq_terms s) (fun k=>if tq_insideb s p k then
   fp32_word_real (w (tq_weight_index s oc k))*fp32_word_real (x (tq_input_index s b p k)) else 0).
Definition tq_magnitude s (w x:nat->Z) b oc p : R :=
 policy_sum (tq_terms s) (fun k=>if tq_insideb s p k then
   Rabs (fp32_word_real (w (tq_weight_index s oc k)))*Rabs (fp32_word_real (x (tq_input_index s b p k))) else 0).

Lemma tq_magnitude_nonneg : forall s w x b oc p,0<=tq_magnitude s w x b oc p.
Proof.
 intros;unfold tq_magnitude;apply policy_sum_nonneg;intros k _;destruct (tq_insideb s p k);
  [apply Rmult_le_pos;apply Rabs_pos|lra].
Qed.

(** ** The source chain under small words *)
Lemma tq_small_words : forall s w x b oc p k,tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 (floating_finiteb (tq_weight_word s w oc k)=true /\
  exists units,floating_finite_units Binary32 (tq_weight_word s w oc k)=Some units /\ (Z.abs units<=2^205)%Z) /\
 (floating_finiteb (tq_input_word s x b p k)=true /\
  exists units,floating_finite_units Binary32 (tq_input_word s x b p k)=Some units /\ (Z.abs units<=2^205)%Z).
Proof.
 intros s w x b oc p k WV XV WS XS;split;
  (edestruct tc_small_finite as [F U];[|eapply WS + eapply XS|split;[apply Bool.andb_true_iff in F;apply F|exact U]]);
  first [apply WV|apply XV].
Qed.

Lemma tq_small_source_error : forall s w x b oc p,(tq_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 exists us,floating_finite_units Binary32 (tq_source_chain s w x b oc p)=Some us /\
 (Z.abs (mma_tf32_seed_scale*us-tq_ideal s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p))%Z.
Proof.
 intros s w x b oc p Terms WV XV WS XS.
 set (keep:=fun k=>tq_insideb s p k).
 set (L:=filter keep (seq 0 (tq_terms s))).
 set (a:=fun i=>tq_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tq_input_word s x b p (nth i L 0%nat)).
 assert (Chain:tq_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
 { unfold tq_source_chain,tq_source_step,tf32_chain_word.
   rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tq_weight_index s oc k)))
     (tf32_rna_word (x (tq_input_index s b p k))) acc)).
   fold L;rewrite tg_fold_nth;reflexivity. }
 assert (Units:forall i,(i<List.length L)%nat ->
   floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
 { intros i _;destruct (tq_small_words s w x b oc p (nth i L 0%nat) WV XV WS XS) as [[Wo _] [Xo _]].
   split;apply tc_finite_units;assumption. }
 assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)=tq_ideal s w x b oc p).
 { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k))%Z).
   unfold tq_ideal,tq_term_units;reflexivity. }
 assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)=tq_norm s w x b oc p).
 { rewrite tg_prefix_abs_sum;unfold a,c,L.
   rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k)))).
   unfold tq_norm,tq_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tq_insideb s p k);reflexivity. }
 assert (Len:(List.length L<=tq_terms s)%nat) by (unfold L;rewrite <-(length_seq (tq_terms s) 0) at 2;apply filter_length_le).
 assert (Term:forall k,(Z.abs (tq_term_units s w x b oc p k)<=2^410)%Z).
 { intros k;unfold tq_term_units;destruct (tq_insideb s p k);[|cbn;lia].
   destruct (tq_small_words s w x b oc p k WV XV WS XS) as [[_ [uw [Uw Bw]]] [_ [ux [Ux Bx]]]].
   unfold tc_units;rewrite Uw,Ux,Z.abs_mul.
   change (2^410)%Z with (2^205*2^205)%Z;apply Z.mul_le_mono_nonneg;lia. }
 assert (NormBound:(tq_norm s w x b oc p<=tf32_source_norm_limit)%Z).
 { unfold tq_norm.
   assert (Each:(zsum (tq_terms s) (fun k=>Z.abs (tq_term_units s w x b oc p k))<=zsum (tq_terms s) (fun _=>2^410))%Z)
     by (apply zsum_le;intros k _;apply Term).
   assert (Const:forall m,zsum m (fun _=>2^410)%Z=(Z.of_nat m*2^410)%Z) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
   rewrite Const in Each;unfold tf32_source_norm_limit.
   assert ((Z.of_nat (tq_terms s)*2^410<=4096*2^410)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   change (2^423)%Z with (8192*2^410)%Z;lia. }
 assert (Norm:(tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i))%Z (List.length L)<=tf32_source_norm_limit)%Z)
   by (rewrite Abs;exact NormBound).
 destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
   ltac:(unfold tf32_source_step_limit;lia) Norm) as [us [Units' Bound]].
 exists us;rewrite Chain;split;[exact Units'|].
 rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
 assert (Steps:(tf32_source_budget (List.length L) (tq_norm s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p))%Z).
 { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
   unfold tq_norm;rewrite <-(zsum_zero (tq_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
 lia.
Qed.

(** ** The ideal (the exact sum of the TF32 products) and the norm, in real numbers *)
Lemma tq_ideal_real : forall s w x b oc p,tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 Rabs (IZR (tq_ideal s w x b oc p)*bpow radix2 (-298)-tq_exact s w x b oc p)<=
  (2*sg_delta+sg_delta*sg_delta)*tq_magnitude s w x b oc p+INR (tq_terms s)*bpow radix2 (-78) /\
 IZR (tq_norm s w x b oc p)*bpow radix2 (-298)<=
  (1+sg_delta)*(1+sg_delta)*tq_magnitude s w x b oc p+INR (tq_terms s)*bpow radix2 (-78).
Proof.
 intros s w x b oc p WV XV WS XS.
 set (n:=tq_terms s).
 assert (Each:forall k,
   let r:=if tq_insideb s p k then fp32_word_real (tq_weight_word s w oc k)*fp32_word_real (tq_input_word s x b p k) else 0 in
   let ar:=if tq_insideb s p k then Rabs (fp32_word_real (tq_weight_word s w oc k))*Rabs (fp32_word_real (tq_input_word s x b p k)) else 0 in
   let e:=if tq_insideb s p k then fp32_word_real (w (tq_weight_index s oc k))*fp32_word_real (x (tq_input_index s b p k)) else 0 in
   let m:=if tq_insideb s p k then Rabs (fp32_word_real (w (tq_weight_index s oc k)))*Rabs (fp32_word_real (x (tq_input_index s b p k))) else 0 in
   IZR (tq_term_units s w x b oc p k)*bpow radix2 (-298)=r /\
   IZR (Z.abs (tq_term_units s w x b oc p k))*bpow radix2 (-298)=ar /\
   Rabs (r-e)<=(2*sg_delta+sg_delta*sg_delta)*m+bpow radix2 (-78) /\
   ar<=(1+sg_delta)*(1+sg_delta)*m+bpow radix2 (-78)).
 { intros k r ar e m;unfold r,ar,e,m,tq_term_units;clear r ar e m.
   pose proof (bpow_gt_0 radix2 (-78)) as F0.
   destruct (tq_insideb s p k);[|cbn;rewrite Rmult_0_l,Rminus_0_r,Rabs_R0;
     destruct sg_constants_positive;repeat split;try lra].
   destruct (tq_small_words s w x b oc p k WV XV WS XS) as [[Wo [uw [Uw _]]] [Xo [ux [Ux _]]]].
   destruct (fp32_units_real _ _ Uw) as [_ Rw];destruct (fp32_units_real _ _ Ux) as [_ Rx].
   unfold tc_units;rewrite Uw,Ux.
   assert (Prod:IZR (uw*ux)*bpow radix2 (-298)=fp32_word_real (tq_weight_word s w oc k)*fp32_word_real (tq_input_word s x b p k))
     by (rewrite Rw,Rx,mult_IZR,tg_p298;ring).
   destruct (tg_rna_bound _ (WV (tq_weight_index s oc k)) (WS _)) as [Ew [_ Bw]].
   destruct (tg_rna_bound _ (XV (tq_input_index s b p k)) (XS _)) as [Ex [_ Bx]].
   fold (tq_weight_word s w oc k) in Ew;fold (tq_input_word s x b p k) in Ex.
   destruct (tg_product_real _ _ _ _ Ew Ex Bw Bx) as [Pe Pm].
   split;[exact Prod|split;[|split;[exact Pe|exact Pm]]].
   rewrite Z.abs_mul,mult_IZR,!abs_IZR,Rw,Rx,!Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
   rewrite tg_p298;ring. }
 assert (Ideal:IZR (tq_ideal s w x b oc p)*bpow radix2 (-298)=
   policy_sum n (fun k=>if tq_insideb s p k then fp32_word_real (tq_weight_word s w oc k)*fp32_word_real (tq_input_word s x b p k) else 0)).
 { unfold tq_ideal;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
   apply policy_sum_ext;intros k _;rewrite Rmult_comm;apply (Each k). }
 assert (Norm:IZR (tq_norm s w x b oc p)*bpow radix2 (-298)=
   policy_sum n (fun k=>if tq_insideb s p k then Rabs (fp32_word_real (tq_weight_word s w oc k))*Rabs (fp32_word_real (tq_input_word s x b p k)) else 0)).
 { unfold tq_norm;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
   apply policy_sum_ext;intros k _;rewrite Rmult_comm;apply (Each k). }
 split.
 - rewrite Ideal;unfold tq_exact;fold n;rewrite tg_policy_sum_minus.
   eapply Rle_trans;[apply policy_sum_abs_le with (Y:=fun k=>(2*sg_delta+sg_delta*sg_delta)*
     (if tq_insideb s p k then Rabs (fp32_word_real (w (tq_weight_index s oc k)))*Rabs (fp32_word_real (x (tq_input_index s b p k))) else 0)+
     bpow radix2 (-78));intros k _;apply (Each k)|].
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;unfold tq_magnitude;fold n;lra.
 - rewrite Norm.
   eapply Rle_trans;[apply policy_sum_le with (g:=fun k=>(1+sg_delta)*(1+sg_delta)*
     (if tq_insideb s p k then Rabs (fp32_word_real (w (tq_weight_index s oc k)))*Rabs (fp32_word_real (x (tq_input_index s b p k))) else 0)+
     bpow radix2 (-78));intros k _;apply (Each k)|].
   rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;unfold tq_magnitude;fold n;lra.
Qed.

(** The instructions of an output's phase class are at most [ceil(K/8)]. *)
Lemma tq_phase_steps_le : forall s ph,(tq_phase_steps s ph<=(tq_terms s+7)/8)%nat.
Proof.
 intros s ph;unfold tq_phase_steps;apply Nat.Div0.div_le_mono;pose proof (tq_phase_count_le s ph);lia.
Qed.

(** ** The published word against the exact transposed convolution *)
Theorem tq_published_exact : forall s w x b oc p published,(tq_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tq_output_budget s w x b oc p) (tq_source_chain s w x b oc p) published ->
 policy_finite published /\
 Rabs (fp32_word_real published-tq_exact s w x b oc p)<=
  tg_exact_factor (tq_terms s)*tq_magnitude s w x b oc p+bpow radix2 (-60).
Proof.
 intros s w x b oc p published Terms WV XV WS XS Related.
 destruct (tq_small_source_error s w x b oc p Terms WV XV WS XS) as [us [Us Source]].
 destruct (tq_ideal_real s w x b oc p WV XV WS XS) as [Ideal NormReal].
 set (n:=tq_terms s) in *.
 set (T:=tq_norm s w x b oc p) in *.
 set (I:=tq_ideal s w x b oc p) in *.
 set (M:=tq_magnitude s w x b oc p) in *.
 set (E:=tq_exact s w x b oc p) in *.
 pose proof (tq_magnitude_nonneg s w x b oc p) as M0;fold M in M0.
 assert (T0:(0<=T)%Z) by (unfold T,tq_norm;rewrite <-(zsum_zero n);apply zsum_le;intros;apply Z.abs_nonneg).
 set (steps:=(tq_phase_steps s (tq_pos_phase s p)*10)%nat).
 set (SB:=tf32_source_budget n T) in *.
 set (AB:=tc_a100_budget steps T).
 assert (OB:tq_output_budget s w x b oc p=budget_ceil (SB+AB) mma_tf32_seed_scale) by reflexivity.
 set (u149:=bpow radix2 (-149)).
 set (u298:=bpow radix2 (-298)).
 assert (P149:0<u149) by apply bpow_gt_0.
 assert (P298:0<u298) by apply bpow_gt_0.
 assert (Scale:IZR mma_tf32_seed_scale*u298=u149).
 { unfold mma_tf32_seed_scale,u298,u149;change (IZR (2^149)) with (bpow radix2 149);rewrite <-bpow_plus;reflexivity. }
 destruct (fp32_units_real _ _ Us) as [_ SourceValue].
 (* |source - ideal| *)
 assert (SrcIdeal:Rabs (fp32_word_real (tq_source_chain s w x b oc p)-IZR I*u298)<=IZR SB*u298).
 { rewrite SourceValue;fold u149;rewrite <-Scale.
   apply IZR_le in Source;rewrite abs_IZR,minus_IZR,mult_IZR in Source.
   replace (IZR us*(IZR mma_tf32_seed_scale*u298)-IZR I*u298) with ((IZR mma_tf32_seed_scale*IZR us-IZR I)*u298) by ring.
   rewrite Rabs_mult,(Rabs_pos_eq u298) by lra;apply Rmult_le_compat_r;lra. }
 assert (SB0:(0<=SB)%Z) by (apply accumulation_error_nonnegative;lia).
 assert (AB0:(0<=AB)%Z) by (apply accumulation_error_nonnegative;lia).
 (* |published - source| *)
 assert (PubSrc:policy_finite published /\
   Rabs (fp32_word_real published-fp32_word_real (tq_source_chain s w x b oc p))<=(IZR SB+IZR AB)*u298+u149).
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
 pose proof (tg_budget_real steps 8388608 (2^172) T ltac:(lia) ltac:(lia) T0) as ABR.
 fold (tc_a100_budget steps T) in ABR;fold AB in ABR.
 change (IZR 16777216) with 16777216 in SBR;change (IZR 8388608) with 8388608 in ABR.
 fold (tg_gamma 16777216 n) in SBR.
 fold (tg_gamma 8388608 steps) in ABR.
 set (g24:=tg_gamma 16777216 n) in *;set (g23:=tg_gamma 8388608 (10*((n+7)/8))) in *.
 set (g23s:=tg_gamma 8388608 steps) in *.
 assert (G24:0<=g24) by (apply tg_gamma_nonneg;lra).
 assert (G23:0<=g23) by (apply tg_gamma_nonneg;lra).
 assert (G23s:0<=g23s) by (apply tg_gamma_nonneg;lra).
 assert (StepsLe:(steps<=10*((n+7)/8))%nat).
 { unfold steps,n;pose proof (tq_phase_steps_le s (tq_pos_phase s p));lia. }
 assert (G23le:g23s<=g23) by (apply tg_gamma_monotone;[lra|exact StepsLe]).
 (* gamma bounds: n <= 4096 and 10 ceil(n/8) <= 5120 *)
 assert (N4096:INR n<=4096) by (replace 4096 with (INR 4096) by (rewrite INR_IZR_INZ;reflexivity);apply le_INR;exact Terms).
 assert (G24up:g24<=1/100).
 { apply Rle_trans with (tg_gamma 16777216 4096);[apply tg_gamma_monotone;[lra|exact Terms]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/16777216) 4096 ltac:(lra)
     ltac:(replace (INR 4096) with 4096 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G.
   replace (INR 4096) with 4096 in G by (rewrite INR_IZR_INZ;reflexivity);lra. }
 assert (G23up:g23<=1/100).
 { assert (Steps:(10*((n+7)/8)<=10*512)%nat).
   { assert (Q:((n+7)/8<513)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
     lia. }
   assert (I5120:INR (10*512)=5120) by (rewrite mult_INR;replace (INR 10) with 10 by (rewrite INR_IZR_INZ;reflexivity);
     replace (INR 512) with 512 by (rewrite INR_IZR_INZ;reflexivity);lra).
   apply Rle_trans with (tg_gamma 8388608 (10*512));[apply tg_gamma_monotone;[lra|exact Steps]|].
   unfold tg_gamma;pose proof (policy_gamma_bound (/8388608) (10*512) ltac:(lra) ltac:(rewrite I5120;lra)) as G.
   rewrite I5120 in G;lra. }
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
 assert (T298:0<=IZR T*u298) by (apply Rmult_le_pos;[apply IZR_le;lia|lra]).
 assert (ABu:IZR AB*u298<=g23*(IZR T*u298)+g23*bpow radix2 (-102)).
 { apply Rle_trans with (g23s*(IZR T+8388608*(1+IZR (2^172)))*u298);[apply Rmult_le_compat_r;lra|].
   assert (g23s*(8388608*(1+IZR (2^172))*u298)<=g23s*bpow radix2 (-102)) by (apply Rmult_le_compat_l;lra).
   assert (g23s*(IZR T*u298)<=g23*(IZR T*u298)) by (apply Rmult_le_compat_r;lra).
   assert (g23s*bpow radix2 (-102)<=g23*bpow radix2 (-102)) by (apply Rmult_le_compat_r;[apply bpow_ge_0|lra]).
   lra. }
 (* collect *)
 assert (Tri:Rabs (fp32_word_real published-E)<=Rabs (fp32_word_real published-fp32_word_real (tq_source_chain s w x b oc p))+
   Rabs (fp32_word_real (tq_source_chain s w x b oc p)-IZR I*u298)+Rabs (IZR I*u298-E)).
 { set (a:=fp32_word_real published);set (c:=fp32_word_real (tq_source_chain s w x b oc p)).
   replace (a-E) with ((a-c)+(c-IZR I*u298)+(IZR I*u298-E)) by ring.
   pose proof (Rabs_triang ((a-c)+(c-IZR I*u298)) (IZR I*u298-E));pose proof (Rabs_triang (a-c) (c-IZR I*u298));lra. }
 assert (IdealU:Rabs (IZR I*u298-E)<=(2*sg_delta+sg_delta*sg_delta)*M+INR n*bpow radix2 (-78)) by exact Ideal.
 assert (Tsum:(2*g24+g23)*(IZR T*u298)<=(2*g24+g23)*((1+sg_delta)*(1+sg_delta)*M+INR n*bpow radix2 (-78)))
   by (apply Rmult_le_compat_l;lra).
 assert (Floor:(2*g24+g23)*(INR n*bpow radix2 (-78))+2*g24*bpow radix2 (-125)+g23*bpow radix2 (-102)+u149+
   INR n*bpow radix2 (-78)<=bpow radix2 (-60)).
 { assert (B78:INR n*bpow radix2 (-78)<=bpow radix2 (-66)).
   { apply Rle_trans with (4096*bpow radix2 (-78));[apply Rmult_le_compat_r;[apply bpow_ge_0|lra]|].
     change 4096 with (bpow radix2 12);rewrite <-bpow_plus;apply Req_le;reflexivity. }
   assert (bpow radix2 (-125)<=bpow radix2 (-66)) by (apply bpow_le;lia).
   assert (bpow radix2 (-102)<=bpow radix2 (-66)) by (apply bpow_le;lia).
   assert (u149<=bpow radix2 (-66)) by (apply bpow_le;lia).
   assert (bpow radix2 (-60)=64*bpow radix2 (-66)) by (change 64 with (bpow radix2 6);rewrite <-bpow_plus;reflexivity).
   pose proof (bpow_ge_0 radix2 (-66));pose proof (pos_INR n);pose proof (bpow_ge_0 radix2 (-78)).
   assert ((2*g24+g23)*(INR n*bpow radix2 (-78))<=1*bpow radix2 (-66))
     by (apply Rmult_le_compat;first [lra|apply Rmult_le_pos;lra]).
   assert (2*g24*bpow radix2 (-125)<=1*bpow radix2 (-66)) by (apply Rmult_le_compat;lra).
   assert (g23*bpow radix2 (-102)<=1*bpow radix2 (-66)) by (apply Rmult_le_compat;lra).
   lra. }
 unfold tg_exact_factor;fold n;fold g24 g23.
 lra.
Qed.

(** The factor in closed form, for the certificates: with [m = 10 ceil(K/8)] instruction allowances,
    [gamma_d(j) <= j 2^-d / (1 - j 2^-d)] ([policy_gamma_bound]). At the terms of the seven Level 2 transposed
    convolutions of #496 (576 for #2 and #44, 864 for #20 and #26, 432 for #74, 1728 for #100, 4000 for #78)
    it evaluates to about [1.132e-3], [1.211e-3], [1.093e-3], [1.443e-3] and [2.053e-3]. *)
Theorem tg_exact_factor_closed : forall n,(n<=4096)%nat ->
 tg_exact_factor n<=
  (2*(INR n*/16777216/(1-INR n*/16777216))+INR (10*((n+7)/8))*/8388608/(1-INR (10*((n+7)/8))*/8388608))*
   ((1+sg_delta)*(1+sg_delta))+(2*sg_delta+sg_delta*sg_delta).
Proof.
 intros n N;unfold tg_exact_factor,tg_gamma.
 assert (In:INR n<=4096) by (replace 4096 with (INR 4096) by (rewrite INR_IZR_INZ;reflexivity);apply le_INR;exact N).
 assert (Im:INR (10*((n+7)/8))<=5120).
 { assert (M:(10*((n+7)/8)<=10*512)%nat).
   { assert (Q:((n+7)/8<513)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia). lia. }
   apply le_INR in M;rewrite (mult_INR 10 512) in M;replace (INR 10) with 10 in M by (rewrite INR_IZR_INZ;reflexivity);
   replace (INR 512) with 512 in M by (rewrite INR_IZR_INZ;reflexivity);lra. }
 pose proof (pos_INR n) as P1;pose proof (pos_INR (10*((n+7)/8))) as P2.
 assert (S1:INR n*/16777216<1).
 { apply Rle_lt_trans with (4096*/16777216);[apply Rmult_le_compat_r;[lra|exact In]|lra]. }
 assert (S2:INR (10*((n+7)/8))*/8388608<1).
 { apply Rle_lt_trans with (5120*/8388608);[apply Rmult_le_compat_r;[lra|exact Im]|lra]. }
 pose proof (policy_gamma_bound (/16777216) n ltac:(lra) S1) as G1.
 pose proof (policy_gamma_bound (/8388608) (10*((n+7)/8)) ltac:(lra) S2) as G2.
 set (a:=(1+/16777216)^n) in *;set (b:=(1+/8388608)^(10*((n+7)/8))) in *.
 set (A:=INR n*/16777216/(1-INR n*/16777216)) in *.
 set (B:=INR (10*((n+7)/8))*/8388608/(1-INR (10*((n+7)/8))*/8388608)) in *.
 assert (D0:0<=(1+sg_delta)*(1+sg_delta)) by (destruct sg_constants_positive;nra).
 set (D:=(1+sg_delta)*(1+sg_delta)) in *.
 apply Rplus_le_compat_r;apply Rmult_le_compat_r;[exact D0|lra].
Qed.
