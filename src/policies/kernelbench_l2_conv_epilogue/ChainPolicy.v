(** * The end-to-end bound of KernelBench L2 #1 and #31 against the exact real chain (#482).

    The pipeline (workload.py) computes, for output [i] of channel [ch i]:
    - stage 1, TF32: the CONV word [c i], related to its source chain by [tg_output_budget]
      ([tg_stage_relation] under the v2 premises); [tg_published_exact] (analyses/numerics/Tf32ConvExact.v)
      bounds it against the exact convolution [conv i] of the caller words by
      [E0 i = tg_exact_factor K * M i + 2^-60], where [M i] is the sum of [|w| |x|];
    - stage 2, exact: the epilogue words, with strict nearest-even FP32 arithmetic:
      - #1:  [l2_epilogue1 = add (relu (add c b0) ) b1], the [relu] word being [cmpf ole a 0 -> +0 else a];
      - #31: [l2_epilogue31 = mul (add (min (add c b0) 0.5) b1) 2], the [min] word being
        [cmpf ole 0.5 a -> 0.5 else a].

    The exact real chains are [Rmax (conv i + b0) 0 + b1] and [(Rmin (conv i + b0) (1/2) + b1) * 2].

    The epilogue ops are stages of PolicyTransport.v ([l2_add_stage], [l2_relu_stage], [l2_min_stage],
    [l2_scale_stage]); each carries an envelope by its transport lemma, and [policy_chain_error] composes them
    from the TF32 envelope [E0]:
    - [l2_conv1_chain_error]: [|out1 i - exact1 i| <= E0 i + u |c i + b0| + u |r i + b1|];
    - [l2_conv31_chain_error]: [|out31 i - exact31 i| <= 2 (E0 i + u |c i + b0| + u |m i + b1|) + u |2 s i| + 2^-150];
    where [r], [m] and [s] are the computed intermediate words. The only premise beyond the stage relation and the
    v2 value premise is the library's no-overflow premise [|.| <= 2^127] on each operation.

    The words the epilogue source computes are these word functions: this is checked bitwise at every original-shape
    output (experiment.py), not proved from the source text (as for the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
Import ListNotations.
Open Scope R_scope.

(** ** The selection words of the epilogue sources *)
Definition l2_relu_word (a:Z) : Z := if Rle_dec (fp32_word_real a) 0 then 0%Z else a.
Definition l2_min_word (c a:Z) : Z := if Rle_dec (fp32_word_real c) (fp32_word_real a) then c else a.
Definition l2_half : Z := 1056964608.
Definition l2_two : Z := 1073741824.
Lemma l2_half_value : policy_finite l2_half /\ fp32_word_real l2_half=1/2.
Proof.
 split;[split;[unfold floating_raw_valid,l2_half;cbn;lia|apply expa_constant_finite;unfold l2_half;lia]|].
 unfold l2_half;fp32_constant_value 8388608 16777216.
Qed.
Lemma l2_two_value : policy_finite l2_two /\ fp32_word_real l2_two=2.
Proof.
 split;[split;[unfold floating_raw_valid,l2_two;cbn;lia|apply expa_constant_finite;unfold l2_two;lia]|].
 unfold l2_two;fp32_constant_value 8388608 4194304.
Qed.
Lemma l2_relu_word_real : forall a,policy_finite a ->
 policy_finite (l2_relu_word a) /\ fp32_word_real (l2_relu_word a)=Rmax (fp32_word_real a) 0.
Proof.
 intros a A;unfold l2_relu_word;destruct (Rle_dec (fp32_word_real a) 0) as [N|P].
 - destruct policy_zero_finite as [Z0 V0];split;[exact Z0|rewrite V0,Rmax_right;lra].
 - split;[exact A|rewrite Rmax_left;lra].
Qed.
Lemma l2_min_word_real : forall c a,policy_finite c -> policy_finite a ->
 policy_finite (l2_min_word c a) /\ fp32_word_real (l2_min_word c a)=Rmin (fp32_word_real a) (fp32_word_real c).
Proof.
 intros c a C A;unfold l2_min_word;destruct (Rle_dec (fp32_word_real c) (fp32_word_real a)) as [L|G].
 - split;[exact C|rewrite Rmin_right;lra].
 - split;[exact A|rewrite Rmin_left;lra].
Qed.

Definition l2_epilogue1 (c b0 b1:Z) : Z := policy_add (l2_relu_word (policy_add c b0)) b1.
Definition l2_epilogue31 (c b0 b1:Z) : Z :=
 policy_multiply (policy_add (l2_min_word l2_half (policy_add c b0)) b1) l2_two.

(** ** The epilogue ops as stages *)
Definition l2_real (v:nat->Z) : nat->R := fun i=>fp32_word_real (v i).
Definition l2_add_stage (bias rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i+bias i;policy_stage_carry:=fun E i=>E i+rounding i|}.
Definition l2_relu_stage : policy_stage :=
 {|policy_stage_exact:=fun v i=>Rmax (v i) 0;policy_stage_carry:=fun E=>E|}.
Definition l2_min_stage (c:R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>Rmin (v i) c;policy_stage_carry:=fun E=>E|}.
Definition l2_scale_stage (c:R) (rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i*c;policy_stage_carry:=fun E i=>Rabs c*E i+rounding i|}.

Lemma l2_add_carries : forall (x b:nat->Z),
 (forall i,policy_finite (x i) /\ policy_finite (b i) /\ Rabs (fp32_word_real (x i)+fp32_word_real (b i))<=policy_overflow) ->
 policy_stage_carries (l2_add_stage (l2_real b) (fun i=>fp32_u*Rabs (fp32_word_real (x i)+fp32_word_real (b i))))
  (l2_real x) (l2_real (fun i=>policy_add (x i) (b i))).
Proof.
 intros x b Words xstar E Envelope i;cbn.
 destruct (Words i) as [X [B R]].
 destruct (policy_transport_add_word (x i) (b i) (xstar i) (E i) X B R (Envelope i)) as [_ T];exact T.
Qed.
Lemma l2_relu_carries : forall x:nat->Z,(forall i,policy_finite (x i)) ->
 policy_stage_carries l2_relu_stage (l2_real x) (l2_real (fun i=>l2_relu_word (x i))).
Proof.
 intros x Words xstar E Envelope i;cbn;unfold l2_real.
 rewrite (proj2 (l2_relu_word_real _ (Words i)));apply policy_transport_relu,Envelope.
Qed.
Lemma l2_min_carries : forall (c:Z) (x:nat->Z),policy_finite c -> (forall i,policy_finite (x i)) ->
 policy_stage_carries (l2_min_stage (fp32_word_real c)) (l2_real x) (l2_real (fun i=>l2_min_word c (x i))).
Proof.
 intros c x C Words xstar E Envelope i;cbn;unfold l2_real.
 rewrite (proj2 (l2_min_word_real _ _ C (Words i)));apply policy_transport_min_constant,Envelope.
Qed.
Lemma l2_scale_carries : forall (c:Z) (x:nat->Z),policy_finite c ->
 (forall i,policy_finite (x i) /\ Rabs (fp32_word_real (x i)*fp32_word_real c)<=policy_overflow) ->
 policy_stage_carries (l2_scale_stage (fp32_word_real c) (fun i=>fp32_u*Rabs (fp32_word_real (x i)*fp32_word_real c)+policy_tiny))
  (l2_real x) (l2_real (fun i=>policy_multiply (x i) c)).
Proof.
 intros c x C Words xstar E Envelope i.
 destruct (Words i) as [X R].
 destruct (policy_transport_scale (x i) c (xstar i) (E i) X C R (Envelope i)) as [_ T].
 change (Rabs (fp32_word_real (policy_multiply (x i) c)-xstar i*fp32_word_real c)<=
  Rabs (fp32_word_real c)*E i+(fp32_u*Rabs (fp32_word_real (x i)*fp32_word_real c)+policy_tiny));lra.
Qed.

(** ** The TF32 stage envelope *)
Definition l2_conv_exact s w x (b oc p:nat->nat) : nat->R := fun i=>tg_exact s w x (b i) (oc i) (p i).
Definition l2_conv_envelope s w x (b oc p:nat->nat) : nat->R :=
 fun i=>tg_exact_factor (tg_terms s)*tg_magnitude s w x (b i) (oc i) (p i)+bpow radix2 (-60).
(** Output [i] of the stage is output [(b i, oc i, p i)] of the convolution. *)
Definition l2_conv_related s w x (b oc p:nat->nat) (c:nat->Z) :=
 forall i,tc_output_related (tg_output_budget s w x (b i) (oc i) (p i)) (tg_source_chain s w x (b i) (oc i) (p i)) (c i).
Lemma l2_conv_stage : forall s w x b oc p c,(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> l2_conv_related s w x b oc p c ->
 (forall i,policy_finite (c i)) /\ policy_envelope (l2_real c) (l2_conv_exact s w x b oc p) (l2_conv_envelope s w x b oc p).
Proof.
 intros s w x b oc p c Terms WV XV WS XS Related.
 split;intros i;destruct (tg_published_exact s w x (b i) (oc i) (p i) (c i) Terms WV XV WS XS (Related i)) as [F B];
  [exact F|exact B].
Qed.

(** ** #1: relu(conv + b0) + b1 *)
Theorem l2_conv1_chain_error : forall s w x b oc p (c b0 b1:nat->Z),(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> l2_conv_related s w x b oc p c ->
 (forall i,policy_finite (b0 i) /\ policy_finite (b1 i)) ->
 (forall i,Rabs (fp32_word_real (c i)+fp32_word_real (b0 i))<=policy_overflow /\
   Rabs (fp32_word_real (l2_relu_word (policy_add (c i) (b0 i)))+fp32_word_real (b1 i))<=policy_overflow) ->
 forall i,policy_finite (l2_epilogue1 (c i) (b0 i) (b1 i)) /\
  Rabs (fp32_word_real (l2_epilogue1 (c i) (b0 i) (b1 i))-
   (Rmax (tg_exact s w x (b i) (oc i) (p i)+fp32_word_real (b0 i)) 0+fp32_word_real (b1 i)))<=
  tg_exact_factor (tg_terms s)*tg_magnitude s w x (b i) (oc i) (p i)+bpow radix2 (-60)+
  fp32_u*Rabs (fp32_word_real (c i)+fp32_word_real (b0 i))+
  fp32_u*Rabs (fp32_word_real (l2_relu_word (policy_add (c i) (b0 i)))+fp32_word_real (b1 i)).
Proof.
 intros s w x b oc p c b0 b1 Terms WV XV WS XS Related Params Room.
 destruct (l2_conv_stage s w x b oc p c Terms WV XV WS XS Related) as [CF Conv].
 set (a:=fun i=>policy_add (c i) (b0 i)).
 set (r:=fun i=>l2_relu_word (a i)).
 set (o:=fun i=>policy_add (r i) (b1 i)).
 assert (AF:forall i,policy_finite (a i)).
 { intros i;destruct (Params i) as [B0 _];exact (proj1 (policy_add_relative _ _ (CF i) B0 (proj1 (Room i)))). }
 assert (RF:forall i,policy_finite (r i)) by (intros i;exact (proj1 (l2_relu_word_real _ (AF i)))).
 assert (OF:forall i,policy_finite (o i)).
 { intros i;destruct (Params i) as [_ B1];exact (proj1 (policy_add_relative _ _ (RF i) B1 (proj2 (Room i)))). }
 set (stages:=[l2_add_stage (l2_real b0) (fun i=>fp32_u*Rabs (fp32_word_real (c i)+fp32_word_real (b0 i)));
   l2_relu_stage;
   l2_add_stage (l2_real b1) (fun i=>fp32_u*Rabs (fp32_word_real (r i)+fp32_word_real (b1 i)))]).
 assert (Chain:policy_chain stages (l2_real c) (l2_real o)).
 { eapply PolicyChainStep;[apply l2_add_carries;intros i;destruct (Params i);split;[apply CF|split;[assumption|apply Room]]|].
   eapply PolicyChainStep;[apply (l2_relu_carries a AF)|].
   eapply PolicyChainStep;[apply l2_add_carries;intros i;destruct (Params i);split;[apply RF|split;[assumption|apply Room]]|].
   apply PolicyChainEnd. }
 intros i;split;[exact (OF i)|].
 pose proof (policy_chain_error _ _ _ Chain _ _ Conv i) as E;cbn in E.
 unfold l2_real,l2_conv_envelope,l2_conv_exact in E.
 exact E.
Qed.

(** ** #31: (min(conv + b0, 0.5) + b1) * 2 *)
Theorem l2_conv31_chain_error : forall s w x b oc p (c b0 b1:nat->Z),(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> l2_conv_related s w x b oc p c ->
 (forall i,policy_finite (b0 i) /\ policy_finite (b1 i)) ->
 (forall i,Rabs (fp32_word_real (c i)+fp32_word_real (b0 i))<=policy_overflow /\
   Rabs (fp32_word_real (l2_min_word l2_half (policy_add (c i) (b0 i)))+fp32_word_real (b1 i))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (l2_min_word l2_half (policy_add (c i) (b0 i))) (b1 i))*2)<=policy_overflow) ->
 forall i,policy_finite (l2_epilogue31 (c i) (b0 i) (b1 i)) /\
  Rabs (fp32_word_real (l2_epilogue31 (c i) (b0 i) (b1 i))-
   (Rmin (tg_exact s w x (b i) (oc i) (p i)+fp32_word_real (b0 i)) (1/2)+fp32_word_real (b1 i))*2)<=
  2*(tg_exact_factor (tg_terms s)*tg_magnitude s w x (b i) (oc i) (p i)+bpow radix2 (-60)+
     fp32_u*Rabs (fp32_word_real (c i)+fp32_word_real (b0 i))+
     fp32_u*Rabs (fp32_word_real (l2_min_word l2_half (policy_add (c i) (b0 i)))+fp32_word_real (b1 i)))+
  fp32_u*Rabs (fp32_word_real (policy_add (l2_min_word l2_half (policy_add (c i) (b0 i))) (b1 i))*2)+policy_tiny.
Proof.
 intros s w x b oc p c b0 b1 Terms WV XV WS XS Related Params Room.
 destruct l2_half_value as [HF HV];destruct l2_two_value as [TF TV].
 destruct (l2_conv_stage s w x b oc p c Terms WV XV WS XS Related) as [CF Conv].
 set (a:=fun i=>policy_add (c i) (b0 i)).
 set (m:=fun i=>l2_min_word l2_half (a i)).
 set (t:=fun i=>policy_add (m i) (b1 i)).
 set (o:=fun i=>policy_multiply (t i) l2_two).
 assert (AF:forall i,policy_finite (a i)).
 { intros i;destruct (Params i) as [B0 _];exact (proj1 (policy_add_relative _ _ (CF i) B0 (proj1 (Room i)))). }
 assert (MF:forall i,policy_finite (m i)) by (intros i;exact (proj1 (l2_min_word_real _ _ HF (AF i)))).
 assert (SF:forall i,policy_finite (t i)).
 { intros i;destruct (Params i) as [_ B1];exact (proj1 (policy_add_relative _ _ (MF i) B1 (proj1 (proj2 (Room i))))). }
 assert (OR:forall i,Rabs (fp32_word_real (t i)*fp32_word_real l2_two)<=policy_overflow)
   by (intros i;rewrite TV;exact (proj2 (proj2 (Room i)))).
 set (stages:=[l2_add_stage (l2_real b0) (fun i=>fp32_u*Rabs (fp32_word_real (c i)+fp32_word_real (b0 i)));
   l2_min_stage (fp32_word_real l2_half);
   l2_add_stage (l2_real b1) (fun i=>fp32_u*Rabs (fp32_word_real (m i)+fp32_word_real (b1 i)));
   l2_scale_stage (fp32_word_real l2_two) (fun i=>fp32_u*Rabs (fp32_word_real (t i)*fp32_word_real l2_two)+policy_tiny)]).
 assert (Chain:policy_chain stages (l2_real c) (l2_real o)).
 { eapply PolicyChainStep;[apply l2_add_carries;intros i;destruct (Params i);split;[apply CF|split;[assumption|apply Room]]|].
   eapply PolicyChainStep;[apply (l2_min_carries l2_half a HF AF)|].
   eapply PolicyChainStep;[apply l2_add_carries;intros i;destruct (Params i);split;[apply MF|split;[assumption|apply Room]]|].
   eapply PolicyChainStep;[apply l2_scale_carries;[exact TF|intros i;split;[apply SF|apply OR]]|].
   apply PolicyChainEnd. }
 intros i;split.
 - exact (proj1 (policy_multiply_error _ _ (SF i) TF (OR i))).
 - pose proof (policy_chain_error _ _ _ Chain _ _ Conv i) as E;
   cbn [policy_chain_exact policy_chain_carry policy_stage_exact policy_stage_carry l2_add_stage l2_min_stage l2_scale_stage stages] in E.
   unfold l2_real,l2_conv_envelope,l2_conv_exact in E.
   rewrite HV,TV,(Rabs_pos_eq 2) in E by lra.
   unfold o,t,m,a in E;unfold l2_epilogue31;cbv beta in E|-*;lra.
Qed.

(** At 576 terms (both problems: a 3x3 window over 64 channels), the TF32 factor is at most 1.132e-3. *)
Corollary l2_conv_envelope_576 : forall s w x b oc p i,tg_terms s=576%nat ->
 l2_conv_envelope s w x b oc p i<=1132/1000000*tg_magnitude s w x (b i) (oc i) (p i)+bpow radix2 (-60).
Proof.
 intros s w x b oc p i Terms;unfold l2_conv_envelope;rewrite Terms.
 pose proof tg_exact_factor_576;pose proof (tg_magnitude_nonneg s w x (b i) (oc i) (p i)).
 apply Rplus_le_compat_r,Rmult_le_compat_r;lra.
Qed.
