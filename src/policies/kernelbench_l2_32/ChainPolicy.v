(** * The end-to-end bound of KernelBench L2 #32 against the exact real chain (#485).

    The pipeline (workload.py) computes, for output [(b, p)] (image [b], pixel [p]):
    - stage 1, TF32: the CONV word [c k] of channel [k], related to its source chain by [tg_output_budget]
      ([tg_stage_relation] under the v2 premises); [tg_published_exact] (analyses/numerics/Tf32ConvExact.v)
      bounds it against the exact convolution [conv k] of the caller words by
      [E0 k = tg_exact_factor K * M k + 2^-60], where [M k] is the sum of [|w| |x|];
    - stage 2, exact: the channel words [l2_scaled32 (c k) (b0 k) = mul (add (c k) (b0 k)) 2] with strict
      nearest-even FP32 arithmetic, and their ordered minimum over [k = 0..n] ([l2_min_fold_word]: the
      accumulator is kept when [acc <= v], the [cmpf ole] / [select] fold of the source).

    The exact real chain is [policy_min_fold n (fun k => (conv k + b0 k) * 2)].

    - [l2_conv32_channel_error]: each channel word carries the TF32 envelope through the bias add
      ([policy_transport_add_word]) and the scale ([policy_transport_scale]):
      [|s k - (conv k + b0 k) 2| <= 2 (E0 k + u |c k + b0 k|) + u |2 a k| + 2^-150], with [a k = fl(c k + b0 k)];
    - [l2_conv32_chain_error]: the minimum fold carries any common envelope [e] of its operands
      ([policy_transport_min_fold]), so the output is within the largest channel envelope.

    The only premise beyond the stage relation and the v2 value premise is the library's no-overflow premise
    [|.| <= 2^127] on each operation.

    The words the stage-2 source computes are these word functions: this is checked bitwise at every original-shape
    output (experiment.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
Open Scope R_scope.

(** ** The words of stage 2 *)
Definition l2_scaled32 (c b0:Z) : Z := policy_multiply (policy_add c b0) l2_two.
Fixpoint l2_min_fold_word (n:nat) (s:nat->Z) : Z :=
 match n with O=>s O | S k=>l2_min_word (l2_min_fold_word k s) (s (S k)) end.

Lemma l2_min_fold_word_real : forall n s,(forall k,(k<=n)%nat -> policy_finite (s k)) ->
 policy_finite (l2_min_fold_word n s) /\
 fp32_word_real (l2_min_fold_word n s)=policy_min_fold n (fun k=>fp32_word_real (s k)).
Proof.
 induction n as [|n IH];intros s Finite;cbn [l2_min_fold_word policy_min_fold].
 - split;[apply Finite;lia|reflexivity].
 - destruct (IH s ltac:(intros k K;apply Finite;lia)) as [F V].
   destruct (l2_min_word_real _ _ F (Finite (S n) (le_n _))) as [F' V'].
   split;[exact F'|rewrite V',V,Rmin_comm;reflexivity].
Qed.

(** ** One channel: the TF32 envelope through the bias add and the scale *)
Definition l2_conv32_envelope s w x b oc p (c b0:Z) : R :=
 2*(tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)+
    fp32_u*Rabs (fp32_word_real c+fp32_word_real b0))+
 fp32_u*Rabs (fp32_word_real (policy_add c b0)*2)+policy_tiny.

Theorem l2_conv32_channel_error : forall s w x b oc p (c b0:Z),(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 policy_finite b0 ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c b0)*2)<=policy_overflow ->
 policy_finite (l2_scaled32 c b0) /\
 Rabs (fp32_word_real (l2_scaled32 c b0)-(tg_exact s w x b oc p+fp32_word_real b0)*2)<=
  l2_conv32_envelope s w x b oc p c b0.
Proof.
 intros s w x b oc p c b0 Terms WV XV WS XS Related B0 Room1 Room2.
 destruct l2_two_value as [TF TV].
 destruct (tg_published_exact s w x b oc p c Terms WV XV WS XS Related) as [CF Conv].
 destruct (policy_transport_add_word c b0 (tg_exact s w x b oc p) _ CF B0 Room1 Conv) as [AF Add].
 destruct (policy_transport_scale (policy_add c b0) l2_two _ _ AF TF ltac:(rewrite TV;exact Room2) Add) as [SF Scale].
 rewrite TV,(Rabs_pos_eq 2) in Scale by lra.
 split;[exact SF|unfold l2_scaled32,l2_conv32_envelope;lra].
Qed.

(** ** The output: the channel minimum *)
(** Output [(b, p)] reads channel [k] at [(b, k, p)] for [k = 0..n] (n = OC - 1 = 127). Any [e] that bounds every
    channel envelope bounds the output; the certificate takes the largest. *)
Theorem l2_conv32_chain_error : forall s w x (b p n:nat) (c b0:nat->Z) e,(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 (forall k,(k<=n)%nat -> tc_output_related (tg_output_budget s w x b k p) (tg_source_chain s w x b k p) (c k)) ->
 (forall k,(k<=n)%nat -> policy_finite (b0 k)) ->
 (forall k,(k<=n)%nat -> Rabs (fp32_word_real (c k)+fp32_word_real (b0 k))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (c k) (b0 k))*2)<=policy_overflow) ->
 (forall k,(k<=n)%nat -> l2_conv32_envelope s w x b k p (c k) (b0 k)<=e) ->
 policy_finite (l2_min_fold_word n (fun k=>l2_scaled32 (c k) (b0 k))) /\
 Rabs (fp32_word_real (l2_min_fold_word n (fun k=>l2_scaled32 (c k) (b0 k)))-
   policy_min_fold n (fun k=>(tg_exact s w x b k p+fp32_word_real (b0 k))*2))<=e.
Proof.
 intros s w x b p n c b0 e Terms WV XV WS XS Related Params Room Common.
 assert (Channel:forall k,(k<=n)%nat -> policy_finite (l2_scaled32 (c k) (b0 k)) /\
   Rabs (fp32_word_real (l2_scaled32 (c k) (b0 k))-(tg_exact s w x b k p+fp32_word_real (b0 k))*2)<=
    l2_conv32_envelope s w x b k p (c k) (b0 k)).
 { intros k K;destruct (Room k K) as [R1 R2].
   exact (l2_conv32_channel_error s w x b k p (c k) (b0 k) Terms WV XV WS XS (Related k K) (Params k K) R1 R2). }
 destruct (l2_min_fold_word_real n (fun k=>l2_scaled32 (c k) (b0 k)) ltac:(intros k K;exact (proj1 (Channel k K))))
  as [F V].
 split;[exact F|rewrite V].
 apply policy_transport_min_fold;intros k K.
 pose proof (proj2 (Channel k K));pose proof (Common k K);lra.
Qed.

(** At 576 terms (a 3x3 window over 64 channels), the TF32 factor is at most 1.132e-3. *)
Corollary l2_conv32_envelope_576 : forall s w x b oc p c b0,tg_terms s=576%nat ->
 l2_conv32_envelope s w x b oc p c b0<=
  2*(1132/1000000*tg_magnitude s w x b oc p+bpow radix2 (-60)+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0))+
  fp32_u*Rabs (fp32_word_real (policy_add c b0)*2)+policy_tiny.
Proof.
 intros s w x b oc p c b0 Terms;unfold l2_conv32_envelope;rewrite Terms.
 pose proof tg_exact_factor_576;pose proof (tg_magnitude_nonneg s w x b oc p).
 assert (tg_exact_factor 576*tg_magnitude s w x b oc p<=1132/1000000*tg_magnitude s w x b oc p)
  by (apply Rmult_le_compat_r;lra).
 lra.
Qed.
