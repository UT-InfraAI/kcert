(** * The end-to-end bounds of KernelBench L2 #79 and #15 against their exact real chains (#486).

    Both pipelines (workload.py, phase.py) compute, at the flat index [i] of their [N, C, P] convolution output
    (channel [l2n_channel C P i = (i / P) mod C]):
    - stage 1, TF32: the convolution word [y i], related to its source chain by [tg_output_budget];
      [tg_published_exact] (analyses/numerics/Tf32ConvExact.v) gives the envelope
      [E0 i = tg_exact_factor K * M i + 2^-60] around the exact convolution [X i] of the caller words, with
      [M i] the sum of [|w| |x|];
    - exact stages with strict nearest-even FP32 words.

    #79 ([l2n79_chain_error]): [z = (y + bias) * mult], instance norm (group [i / P], gamma 1, beta 0), clamp to
    [[lo, hi]], [* mult], and the maximum over the [C] channels of each output position [o]
    ([l2n_lane o c = ((o / P) C + c) P + o mod P]). The stages are those of PolicyTransport.v and
    PolicyNormalization.v; [policy_chain_error] composes them from [E0], and [policy_transport_max_fold] takes the
    maximum. The instance norm is the budget stage [policy_norm_budget_stage]: its result is within [B] of the exact
    normalization of the words [z] it read. [l2n79_norm_budget] gives [B] from the shifted-data statistics words
    (PolicyMoments.v, [policy_moments_statistics], [policy_moments_normalize]).

    #15 ([l2n15_chain_error]): the normalization of the convolution words with the slice mean (group [i / P]) and
    the batch-norm channel scale ([policy_batch_norm_grouping N C P]), times [gamma]. Against the exact chain of the
    model, BatchNorm of [X + bias] followed by the subtraction of the slice mean, [policy_center_after_norm] and
    [policy_norm_shift] show that the exact chain is this normalization of [X]: [beta] and the bias cancel.
    [l2n15_norm_budget] gives its budget from the slice-mean and channel-scale statistics words.

    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (experiment79.py, experiment15.py), not proved from the source text (as for #441 and #482). The partial
    sums [t1], [t2] of each group enter through the premises of [policy_moments_premises]; the experiments evaluate
    them with [policy_relative_fold_error] level by level ([((1+u)^L - 1)] for [L] additions on a path). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz Arith.PeanoNat.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyNormalization PolicyMoments.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics SplitTf32Policy Tf32ConvExact.
Import ListNotations.
Open Scope R_scope.

(** ** Words, indices and stages *)
Definition l2n_real (v:nat->Z) : nat->R := fun i=>fp32_word_real (v i).
Definition l2n_channel (C P i:nat) : nat := ((i/P) mod C)%nat.
Definition l2n_lane (C P o c:nat) : nat := (((o/P)*C+c)*P+o mod P)%nat.

(** The clamp source: [cmpf ogt lo, v -> lo else v], then [cmpf ogt r, hi -> hi else r]. *)
Definition l2n_clamp_word (lo hi v:Z) : Z :=
 let r:=if Rlt_dec (fp32_word_real v) (fp32_word_real lo) then lo else v in
 if Rlt_dec (fp32_word_real hi) (fp32_word_real r) then hi else r.
Lemma l2n_clamp_word_real : forall lo hi v,policy_finite lo -> policy_finite hi -> policy_finite v ->
 fp32_word_real lo<=fp32_word_real hi ->
 policy_finite (l2n_clamp_word lo hi v) /\
 fp32_word_real (l2n_clamp_word lo hi v)=policy_clamp (fp32_word_real lo) (fp32_word_real hi) (fp32_word_real v).
Proof.
 intros lo hi v L H V Order;unfold l2n_clamp_word,policy_clamp.
 destruct (Rlt_dec (fp32_word_real v) (fp32_word_real lo)) as [Below|NotBelow].
 - rewrite (Rmax_right (fp32_word_real v)) by lra.
   destruct (Rlt_dec (fp32_word_real hi) (fp32_word_real lo));[lra|split;[exact L|rewrite Rmin_left;lra]].
 - rewrite (Rmax_left (fp32_word_real v)) by lra.
   destruct (Rlt_dec (fp32_word_real hi) (fp32_word_real v)) as [Above|NotAbove].
   + split;[exact H|rewrite Rmin_right;lra].
   + split;[exact V|rewrite Rmin_left;lra].
Qed.

(** The channel maximum source, on finite words: from the first lane, a lane replaces the maximum unless it is at
    most the maximum. *)
Fixpoint l2n_max_word (n:nat) (f:nat->Z) : Z :=
 match n with O=>f O | S k=>if Rle_dec (fp32_word_real (f (S k))) (fp32_word_real (l2n_max_word k f)) then l2n_max_word k f
   else f (S k) end.
Lemma l2n_max_word_real : forall n f,(forall j,(j<=n)%nat -> policy_finite (f j)) ->
 policy_finite (l2n_max_word n f) /\ fp32_word_real (l2n_max_word n f)=policy_max_fold n (fun j=>fp32_word_real (f j)).
Proof.
 induction n as [|n IH];intros f Words;cbn [l2n_max_word policy_max_fold];[split;[apply Words;lia|reflexivity]|].
 destruct (IH f ltac:(intros;apply Words;lia)) as [F V].
 unfold Rmax;destruct (Rle_dec (fp32_word_real (f (S n))) (fp32_word_real (l2n_max_word n f))) as [Le|Gt];
  destruct (Rle_dec (policy_max_fold n (fun j=>fp32_word_real (f j))) (fp32_word_real (f (S n)))) as [Le'|Gt'];
  rewrite <-V in *.
 - split;[exact F|lra].
 - split;[exact F|reflexivity].
 - split;[apply Words;lia|reflexivity].
 - lra.
Qed.
Lemma l2n_max_fold_ge : forall n f j,(j<=n)%nat -> f j<=policy_max_fold n f.
Proof.
 induction n as [|n IH];intros f j J;cbn [policy_max_fold].
 - replace j with 0%nat by lia;lra.
 - destruct (Nat.eq_dec j (S n)) as [->|Other];[apply Rmax_r|].
   pose proof (IH f j ltac:(lia));pose proof (Rmax_l (policy_max_fold n f) (f (S n)));lra.
Qed.

Definition l2n_add_stage (bias rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i+bias i;policy_stage_carry:=fun E i=>E i+rounding i|}.
Definition l2n_scale_stage (c rounding:nat->R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>v i*c i;policy_stage_carry:=fun E i=>Rabs (c i)*E i+rounding i|}.
Definition l2n_clamp_stage (lo hi:R) : policy_stage :=
 {|policy_stage_exact:=fun v i=>policy_clamp lo hi (v i);policy_stage_carry:=fun E=>E|}.
Definition l2n_unit : nat->R := fun _=>1.
Definition l2n_zero : nat->R := fun _=>0.

Lemma l2n_add_carries : forall (x b:nat->Z),
 (forall i,policy_finite (x i) /\ policy_finite (b i) /\ Rabs (fp32_word_real (x i)+fp32_word_real (b i))<=policy_overflow) ->
 policy_stage_carries (l2n_add_stage (l2n_real b) (fun i=>fp32_u*Rabs (fp32_word_real (x i)+fp32_word_real (b i))))
  (l2n_real x) (l2n_real (fun i=>policy_add (x i) (b i))).
Proof.
 intros x b Words xstar E Envelope i;cbn.
 destruct (Words i) as [X [B R]].
 destruct (policy_transport_add_word (x i) (b i) (xstar i) (E i) X B R (Envelope i)) as [_ T];exact T.
Qed.
Lemma l2n_scale_carries : forall (x c:nat->Z),
 (forall i,policy_finite (x i) /\ policy_finite (c i) /\ Rabs (fp32_word_real (x i)*fp32_word_real (c i))<=policy_overflow) ->
 policy_stage_carries (l2n_scale_stage (l2n_real c) (fun i=>fp32_u*Rabs (fp32_word_real (x i)*fp32_word_real (c i))+policy_tiny))
  (l2n_real x) (l2n_real (fun i=>policy_multiply (x i) (c i))).
Proof.
 intros x c Words xstar E Envelope i.
 destruct (Words i) as [X [C R]].
 destruct (policy_transport_scale (x i) (c i) (xstar i) (E i) X C R (Envelope i)) as [_ T].
 change (Rabs (fp32_word_real (policy_multiply (x i) (c i))-xstar i*fp32_word_real (c i))<=
  Rabs (fp32_word_real (c i))*E i+(fp32_u*Rabs (fp32_word_real (x i)*fp32_word_real (c i))+policy_tiny));lra.
Qed.
Lemma l2n_clamp_carries : forall (lo hi:Z) (x:nat->Z),policy_finite lo -> policy_finite hi ->
 fp32_word_real lo<=fp32_word_real hi -> (forall i,policy_finite (x i)) ->
 policy_stage_carries (l2n_clamp_stage (fp32_word_real lo) (fp32_word_real hi)) (l2n_real x)
  (l2n_real (fun i=>l2n_clamp_word lo hi (x i))).
Proof.
 intros lo hi x L H Order Words xstar E Envelope i;cbn;unfold l2n_real.
 rewrite (proj2 (l2n_clamp_word_real lo hi (x i) L H (Words i) Order));apply policy_transport_clamp,Envelope.
Qed.

(** The maximum over [n+1] lanes [lane o c] of each output [o]. *)
Theorem l2n_max_carries : forall n (lane:nat->nat->nat) (a:nat->Z) (astar E:nat->R),
 (forall i,policy_finite (a i)) -> policy_envelope (l2n_real a) astar E ->
 forall o,Rabs (fp32_word_real (l2n_max_word n (fun c=>a (lane o c)))-policy_max_fold n (fun c=>astar (lane o c)))<=
  policy_max_fold n (fun c=>E (lane o c)).
Proof.
 intros n lane a astar E Words Envelope o.
 rewrite (proj2 (l2n_max_word_real n (fun c=>a (lane o c)) (fun j _=>Words _))).
 apply policy_transport_max_fold;intros c C.
 pose proof (Envelope (lane o c)) as Ec;pose proof (l2n_max_fold_ge n (fun c=>E (lane o c)) c C) as G;cbn in G.
 unfold l2n_real in Ec;lra.
Qed.

(** ** The TF32 stage *)
Definition l2n_conv_exact s w x (b oc p:nat->nat) : nat->R := fun i=>tg_exact s w x (b i) (oc i) (p i).
Definition l2n_conv_envelope s w x (b oc p:nat->nat) : nat->R :=
 fun i=>tg_exact_factor (tg_terms s)*tg_magnitude s w x (b i) (oc i) (p i)+bpow radix2 (-60).
Definition l2n_conv_related s w x (b oc p:nat->nat) (y:nat->Z) :=
 forall i,tc_output_related (tg_output_budget s w x (b i) (oc i) (p i)) (tg_source_chain s w x (b i) (oc i) (p i)) (y i).
Lemma l2n_conv_stage : forall s w x b oc p y,(tg_terms s<=4096)%nat ->
 tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> l2n_conv_related s w x b oc p y ->
 (forall i,policy_finite (y i)) /\ policy_envelope (l2n_real y) (l2n_conv_exact s w x b oc p) (l2n_conv_envelope s w x b oc p).
Proof.
 intros s w x b oc p y Terms WV XV WS XS Related.
 split;intros i;destruct (tg_published_exact s w x (b i) (oc i) (p i) (y i) Terms WV XV WS XS (Related i)) as [F B];
  [exact F|exact B].
Qed.

(** ** #79 *)
Definition l2n79_z1 C P (y bias:nat->Z) : nat->Z := fun i=>policy_add (y i) (bias (l2n_channel C P i)).
Definition l2n79_z C P (y bias mult:nat->Z) : nat->Z :=
 fun i=>policy_multiply (l2n79_z1 C P y bias i) (mult (l2n_channel C P i)).
Definition l2n79_nv C P (y bias mult mean denom:nat->Z) : nat->Z :=
 fun i=>policy_normalized_word (l2n79_z C P y bias mult i) (mean (i/P)%nat) (denom (i/P)%nat).
Definition l2n79_a C P (lo hi:Z) (y bias mult mean denom:nat->Z) : nat->Z :=
 fun i=>policy_multiply (l2n_clamp_word lo hi (l2n79_nv C P y bias mult mean denom i)) (mult (l2n_channel C P i)).
Definition l2n79_out C P (lo hi:Z) (y bias mult mean denom:nat->Z) : nat->Z :=
 fun o=>l2n_max_word (C-1) (fun c=>l2n79_a C P lo hi y bias mult mean denom (l2n_lane C P o c)).

Definition l2n79_stages (eps:R) C P (lo hi:Z) (y bias mult mean denom:nat->Z) (B:nat->R) : list policy_stage :=
 let ch:=fun (v:nat->Z) i=>v (l2n_channel C P i) in
 [l2n_add_stage (l2n_real (ch bias)) (fun i=>fp32_u*Rabs (fp32_word_real (y i)+fp32_word_real (ch bias i)));
  l2n_scale_stage (l2n_real (ch mult))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2n79_z1 C P y bias i)*fp32_word_real (ch mult i))+policy_tiny);
  {|policy_stage_exact:=policy_norm_exact eps (policy_contiguous P) (policy_contiguous P) l2n_unit l2n_zero;
    policy_stage_carry:=fun E i=>policy_norm_carry eps (policy_contiguous P) (policy_contiguous P) l2n_unit
      (l2n_real (l2n79_z C P y bias mult)) E i+B i|};
  l2n_clamp_stage (fp32_word_real lo) (fp32_word_real hi);
  l2n_scale_stage (l2n_real (ch mult))
   (fun i=>fp32_u*Rabs (fp32_word_real (l2n_clamp_word lo hi (l2n79_nv C P y bias mult mean denom i))*
     fp32_word_real (ch mult i))+policy_tiny)].
(** The exact real chain at each output, from the exact convolution [X], and the proved envelope. *)
Definition l2n79_exact eps C P lo hi y bias mult mean denom B (X:nat->R) : nat->R :=
 fun o=>policy_max_fold (C-1) (fun c=>policy_chain_exact (l2n79_stages eps C P lo hi y bias mult mean denom B) X
   (l2n_lane C P o c)).
Definition l2n79_bound eps C P lo hi y bias mult mean denom B (E0:nat->R) : nat->R :=
 fun o=>policy_max_fold (C-1) (fun c=>policy_chain_carry (l2n79_stages eps C P lo hi y bias mult mean denom B) E0
   (l2n_lane C P o c)).

Theorem l2n79_chain_error : forall s w x (y bias mult mean denom:nat->Z) (lo hi:Z) (eps:R) C P (B:nat->R),
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 l2n_conv_related s w x (fun i=>(i/P/C)%nat) (l2n_channel C P) (fun i=>(i mod P)%nat) y ->
 (0<C)%nat -> (0<P)%nat -> 0<eps ->
 (forall c,policy_finite (bias c) /\ policy_finite (mult c)) ->
 policy_finite lo -> policy_finite hi -> fp32_word_real lo<=fp32_word_real hi ->
 (forall i,Rabs (fp32_word_real (y i)+fp32_word_real (bias (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2n79_z1 C P y bias i)*fp32_word_real (mult (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2n_clamp_word lo hi (l2n79_nv C P y bias mult mean denom i))*
     fp32_word_real (mult (l2n_channel C P i)))<=policy_overflow) ->
 (forall i,policy_finite (l2n79_nv C P y bias mult mean denom i)) ->
 policy_envelope (l2n_real (l2n79_nv C P y bias mult mean denom))
  (policy_norm_exact eps (policy_contiguous P) (policy_contiguous P) l2n_unit l2n_zero (l2n_real (l2n79_z C P y bias mult))) B ->
 forall o,Rabs (fp32_word_real (l2n79_out C P lo hi y bias mult mean denom o)-
   l2n79_exact eps C P lo hi y bias mult mean denom B (l2n_conv_exact s w x (fun i=>(i/P/C)%nat) (l2n_channel C P) (fun i=>(i mod P)%nat)) o)<=
  l2n79_bound eps C P lo hi y bias mult mean denom B (l2n_conv_envelope s w x (fun i=>(i/P/C)%nat) (l2n_channel C P) (fun i=>(i mod P)%nat)) o.
Proof.
 intros s w x y bias mult mean denom lo hi eps C P B Terms WV XV WS XS Related CP PP E Params L H Order Room NVF Budget.
 destruct (l2n_conv_stage s w x _ _ _ y Terms WV XV WS XS Related) as [YF Conv].
 set (ch:=fun (v:nat->Z) i=>v (l2n_channel C P i)).
 assert (Z1F:forall i,policy_finite (l2n79_z1 C P y bias i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [Bi _].
   exact (proj1 (policy_add_relative _ _ (YF i) Bi (proj1 (Room i)))). }
 assert (ZF:forall i,policy_finite (l2n79_z C P y bias mult i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [_ Mi].
   exact (proj1 (policy_multiply_error _ _ (Z1F i) Mi (proj1 (proj2 (Room i))))). }
 assert (CLF:forall i,policy_finite (l2n_clamp_word lo hi (l2n79_nv C P y bias mult mean denom i)))
   by (intros i;exact (proj1 (l2n_clamp_word_real lo hi _ L H (NVF i) Order))).
 assert (AF:forall i,policy_finite (l2n79_a C P lo hi y bias mult mean denom i)).
 { intros i;destruct (Params (l2n_channel C P i)) as [_ Mi].
   exact (proj1 (policy_multiply_error _ _ (CLF i) Mi (proj2 (proj2 (Room i))))). }
 assert (Chain:policy_chain (l2n79_stages eps C P lo hi y bias mult mean denom B) (l2n_real y)
   (l2n_real (l2n79_a C P lo hi y bias mult mean denom))).
 { unfold l2n79_stages;cbv zeta.
   eapply PolicyChainStep;[apply (l2n_add_carries y (ch bias));intros i;destruct (Params (l2n_channel C P i));
     split;[apply YF|split;[assumption|apply Room]]|].
   eapply PolicyChainStep;[apply (l2n_scale_carries (l2n79_z1 C P y bias) (ch mult));intros i;
     destruct (Params (l2n_channel C P i));split;[apply Z1F|split;[assumption|apply Room]]|].
   eapply PolicyChainStep.
   { apply (policy_norm_budget_stage eps (policy_contiguous P) (policy_contiguous P) l2n_unit l2n_zero
       (l2n_real (l2n79_z C P y bias mult)) (l2n_real (l2n79_nv C P y bias mult mean denom)) B E PP PP Budget). }
   eapply PolicyChainStep;[apply (l2n_clamp_carries lo hi (l2n79_nv C P y bias mult mean denom) L H Order NVF)|].
   eapply PolicyChainStep;[apply (l2n_scale_carries (fun i=>l2n_clamp_word lo hi (l2n79_nv C P y bias mult mean denom i)) (ch mult));
     intros i;destruct (Params (l2n_channel C P i));split;[apply CLF|split;[assumption|apply Room]]|].
   apply PolicyChainEnd. }
 pose proof (policy_chain_error _ _ _ Chain _ _ Conv) as Out.
 intros o;unfold l2n79_out,l2n79_exact,l2n79_bound.
 exact (l2n_max_carries (C-1) (l2n_lane C P) _ _ _ AF Out o).
Qed.

(** The instance-norm budget from the statistics words of each instance [g = i / P]. *)
Definition l2n_group_words (P:nat) (z:nat->Z) (g:nat) : nat->Z := fun j=>z (g*P+j)%nat.
Definition l2n79_budget P (eps:R) (z mean denom k t1 t2 count epsw:nat->Z) (A1 A2:nat->R) : nat->R :=
 fun i=>let g:=(i/P)%nat in let zg:=l2n_group_words P z g in
  policy_normalize_error (fp32_word_real (z i)) (fp32_word_real (mean g)) (fp32_word_real (denom g))
   (fp32_word_real (policy_subtract (z i) (mean g)))
   (policy_mean_error P (A1 g) (policy_sum P (fun j=>Rabs (policy_shifted zg (k g) j))) (fp32_word_real (t1 g))
     (fp32_word_real (k g)) (fp32_word_real (policy_divide (t1 g) (count g))))
   (policy_scale_error P (A1 g) (A2 g) (policy_sum P (fun j=>Rabs (policy_shifted zg (k g) j)))
     (policy_sum P (fun j=>policy_shifted zg (k g) j*policy_shifted zg (k g) j)) (fp32_word_real (t1 g)) (fp32_word_real (t2 g))
     (fp32_word_real (policy_divide (t1 g) (count g))) (fp32_word_real (policy_divide (t2 g) (count g)))
     (fp32_word_real (policy_multiply (policy_divide (t1 g) (count g)) (policy_divide (t1 g) (count g))))
     (fp32_word_real (policy_moments_variance_word (t1 g) (t2 g) (count g))) (fp32_word_real (epsw g))
     (fp32_word_real (policy_moments_shifted_word (t1 g) (t2 g) (count g) (epsw g)))
     (policy_scale (fp32_word_real (epsw g)) P (fun j=>fp32_word_real (zg j))))
   (policy_scale (fp32_word_real (epsw g)) P (fun j=>fp32_word_real (zg j))).

Theorem l2n_instance_norm_budget : forall P (eps:R) (z mean denom k t1 t2 count epsw:nat->Z) (A1 A2:nat->R),
 (forall g,fp32_word_real (epsw g)=eps /\ mean g=policy_moments_mean_word (k g) (t1 g) (count g) /\
   denom g=policy_moments_denom_word (t1 g) (t2 g) (count g) (epsw g) /\
   policy_moments_premises P (l2n_group_words P z g) (k g) (t1 g) (t2 g) (count g) (epsw g) (A1 g) (A2 g)) ->
 (forall i,policy_finite (z i) /\ Rabs (fp32_word_real (z i)-fp32_word_real (mean (i/P)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (policy_subtract (z i) (mean (i/P)%nat))/fp32_word_real (denom (i/P)%nat))<=policy_overflow) ->
 (forall i,policy_finite (policy_normalized_word (z i) (mean (i/P)%nat) (denom (i/P)%nat))) /\
 policy_envelope (l2n_real (fun i=>policy_normalized_word (z i) (mean (i/P)%nat) (denom (i/P)%nat)))
  (policy_norm_exact eps (policy_contiguous P) (policy_contiguous P) l2n_unit l2n_zero (l2n_real z))
  (l2n79_budget P eps z mean denom k t1 t2 count epsw A1 A2).
Proof.
 intros P eps z mean denom k t1 t2 count epsw A1 A2 Groups Words.
 assert (Each:forall i,policy_finite (policy_normalized_word (z i) (mean (i/P)%nat) (denom (i/P)%nat)) /\
   Rabs (fp32_word_real (policy_normalized_word (z i) (mean (i/P)%nat) (denom (i/P)%nat))-
     policy_norm_exact eps (policy_contiguous P) (policy_contiguous P) l2n_unit l2n_zero (l2n_real z) i)<=
   l2n79_budget P eps z mean denom k t1 t2 count epsw A1 A2 i).
 { intros i;set (g:=(i/P)%nat).
   destruct (Groups g) as [Eps [Mean [Denom Prem]]].
   destruct (policy_moments_statistics _ _ _ _ _ _ _ _ _ Prem) as [MF [ME [DF [DP DE]]]].
   rewrite <-Mean in MF,ME;rewrite <-Denom in DF,DP,DE.
   rewrite Eps in DE.
   destruct (Words i) as [ZF [R1 R2]];fold g in R1,R2.
   assert (SP:0<policy_scale eps P (fun j=>fp32_word_real (l2n_group_words P z g j))).
   { apply policy_scale_positive;[exact (proj1 Prem)|].
     pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Prem)))))))) as EpsP;rewrite Eps in EpsP;exact EpsP. }
   destruct (policy_moments_normalize (z i) (mean g) (denom g) _ _ _ _ ZF MF DF DP SP ME DE R1 R2) as [NF NE].
   split;[exact NF|].
   unfold policy_norm_exact,policy_norm_value,l2n_unit,l2n_zero,l2n79_budget;fold g.
   unfold policy_group_values,l2n_group_words,l2n_real;cbn [policy_group_size policy_group_member policy_group_of policy_contiguous].
   rewrite Eps;fold g.
   replace (1*((fp32_word_real (z i)-policy_mean P (fun j=>fp32_word_real (z (g*P+j)%nat)))/
     policy_scale eps P (fun j=>fp32_word_real (z (g*P+j)%nat)))+0) with
    ((fp32_word_real (z i)-policy_mean P (fun j=>fp32_word_real (z (g*P+j)%nat)))/
     policy_scale eps P (fun j=>fp32_word_real (z (g*P+j)%nat))) by ring.
   exact NE. }
 split;[intros i;exact (proj1 (Each i))|intros i;exact (proj2 (Each i))].
Qed.

(** ** #15 *)
Definition l2n15_nv C P (y mean denom:nat->Z) : nat->Z :=
 fun i=>policy_normalized_word (y i) (mean (i/P)%nat) (denom (l2n_channel C P i)).
Definition l2n15_out C P (y mean denom gamma:nat->Z) : nat->Z :=
 fun i=>policy_multiply (l2n15_nv C P y mean denom i) (gamma (l2n_channel C P i)).
Definition l2n15_slice P := policy_contiguous P.
Definition l2n15_channel N C P := policy_batch_norm_grouping N C P.
(** The exact chain of the model: BatchNorm (batch statistics, [gamma], [beta]) of [X + bias], then the subtraction
    of the mean over each slice [(b, c)]. *)
Definition l2n15_model_exact (eps:R) N C P (gamma beta bias X:nat->R) : nat->R :=
 policy_center_exact (l2n15_slice P)
  (policy_norm_exact eps (l2n15_channel N C P) (l2n15_channel N C P) (fun i=>gamma (l2n_channel C P i))
    (fun i=>beta (l2n_channel C P i)) (fun i=>X i+bias (l2n_channel C P i))).

Lemma l2n15_slice_channel : forall C P i j,(0<P)%nat -> (j<policy_group_size (l2n15_slice P))%nat ->
 l2n_channel C P (policy_group_member (l2n15_slice P) (policy_group_of (l2n15_slice P) i) j)=l2n_channel C P i.
Proof. intros C P i j PP J;unfold l2n_channel;apply policy_contiguous_channel;[exact PP|exact J]. Qed.
Lemma l2n15_channel_channel : forall N C P i j,(0<C)%nat -> (0<P)%nat ->
 l2n_channel C P (policy_group_member (l2n15_channel N C P) (policy_group_of (l2n15_channel N C P) i) j)=l2n_channel C P i.
Proof.
 intros N C P i j CP PP;unfold l2n_channel,l2n15_channel.
 rewrite policy_batch_norm_channel;[reflexivity|exact PP|].
 cbn;apply Nat.mod_upper_bound;lia.
Qed.

(** The identity: the model's chain is the slice-centred normalization by the channel scale, without [beta] and
    the bias. *)
Theorem l2n15_exact_identity : forall eps N C P gamma beta bias X i,(0<N)%nat -> (0<C)%nat -> (0<P)%nat ->
 l2n15_model_exact eps N C P gamma beta bias X i=
  policy_norm_exact eps (l2n15_slice P) (l2n15_channel N C P) (fun k=>gamma (l2n_channel C P k)) l2n_zero X i.
Proof.
 intros eps N C P gamma beta bias X i NP CP PP;unfold l2n15_model_exact.
 rewrite policy_center_after_norm.
 - unfold l2n_zero;apply (policy_norm_shift eps (l2n15_slice P) (l2n15_channel N C P) _ _ X (fun k=>bias (l2n_channel C P k)) i).
   + cbn;exact PP.
   + cbn;nia.
   + intros j J;rewrite (l2n15_slice_channel C P i j PP J);reflexivity.
   + intros j J;rewrite (l2n15_channel_channel N C P i j CP PP);reflexivity.
 - cbn;exact PP.
 - intros j J;rewrite (l2n15_slice_channel C P i j PP J).
   split;[|split;reflexivity].
   unfold l2n15_channel,l2n15_slice;cbn [policy_group_of policy_batch_norm_grouping policy_contiguous].
   pose proof (l2n15_slice_channel C P i j PP J) as S;unfold l2n_channel in S;exact S.
Qed.

Theorem l2n15_chain_error : forall (shape:nat->tg_shape) (wv xv:nat->nat->Z) (bc occ pc:nat->nat) (phase:nat->nat)
  (y mean denom gamma:nat->Z) (eps:R) N C P (beta bias:nat->R) (B:nat->R),
 (forall r,(tg_terms (shape r)<=4096)%nat /\ tc_words_valid (wv r) /\ tc_words_valid (xv r) /\
   tc_words_small (wv r) /\ tc_words_small (xv r)) ->
 (forall i,tc_output_related (tg_output_budget (shape (phase i)) (wv (phase i)) (xv (phase i)) (bc i) (occ i) (pc i))
   (tg_source_chain (shape (phase i)) (wv (phase i)) (xv (phase i)) (bc i) (occ i) (pc i)) (y i)) ->
 (0<N)%nat -> (0<C)%nat -> (0<P)%nat -> 0<eps ->
 policy_envelope (l2n_real (l2n15_out C P y mean denom gamma))
  (policy_norm_exact eps (l2n15_slice P) (l2n15_channel N C P) (fun k=>fp32_word_real (gamma (l2n_channel C P k))) l2n_zero
    (l2n_real y)) B ->
 forall i,Rabs (fp32_word_real (l2n15_out C P y mean denom gamma i)-
   l2n15_model_exact eps N C P (fun c=>fp32_word_real (gamma c)) beta bias
    (fun k=>tg_exact (shape (phase k)) (wv (phase k)) (xv (phase k)) (bc k) (occ k) (pc k)) i)<=
  policy_norm_carry eps (l2n15_slice P) (l2n15_channel N C P) (fun k=>fp32_word_real (gamma (l2n_channel C P k)))
   (l2n_real y)
   (fun k=>tg_exact_factor (tg_terms (shape (phase k)))*tg_magnitude (shape (phase k)) (wv (phase k)) (xv (phase k)) (bc k) (occ k) (pc k)+
     bpow radix2 (-60)) i+B i.
Proof.
 intros shape wv xv bc occ pc phase y mean denom gamma eps N C P beta bias B Conv Related NP CP PP E Budget i.
 rewrite l2n15_exact_identity by assumption.
 assert (Envelope:policy_envelope (l2n_real y) (fun k=>tg_exact (shape (phase k)) (wv (phase k)) (xv (phase k)) (bc k) (occ k) (pc k))
   (fun k=>tg_exact_factor (tg_terms (shape (phase k)))*tg_magnitude (shape (phase k)) (wv (phase k)) (xv (phase k)) (bc k) (occ k) (pc k)+
     bpow radix2 (-60))).
 { intros k;destruct (Conv (phase k)) as [Terms [WV [XV [WS XS]]]].
   exact (proj2 (tg_published_exact _ _ _ _ _ _ (y k) Terms WV XV WS XS (Related k))). }
 assert (SP:(0<policy_group_size (l2n15_slice P))%nat) by (cbn;exact PP).
 assert (CPos:(0<policy_group_size (l2n15_channel N C P))%nat) by (cbn;nia).
 exact (policy_norm_budget_stage eps (l2n15_slice P) (l2n15_channel N C P) _ l2n_zero (l2n_real y)
   (l2n_real (l2n15_out C P y mean denom gamma)) B E SP CPos Budget _ _ Envelope i).
Qed.

(** The #15 budget: the slice-mean words, the channel-scale words, and the product by [gamma]. *)
Definition l2n15_budget N C P (eps:R) (y mean denom gamma ks t1s counts kc t1c t2c countc epsw:nat->Z)
  (A1s A1c A2c:nat->R) : nat->R :=
 fun i=>let g:=(i/P)%nat in let c:=l2n_channel C P i in
  let ys:=l2n_group_words P y g in let yc:=fun j=>y (policy_group_member (l2n15_channel N C P) c j) in
  let n:=l2n15_nv C P y mean denom i in
  Rabs (fp32_word_real (gamma c))*
  policy_normalize_error (fp32_word_real (y i)) (fp32_word_real (mean g)) (fp32_word_real (denom c))
   (fp32_word_real (policy_subtract (y i) (mean g)))
   (policy_mean_error P (A1s g) (policy_sum P (fun j=>Rabs (policy_shifted ys (ks g) j))) (fp32_word_real (t1s g))
     (fp32_word_real (ks g)) (fp32_word_real (policy_divide (t1s g) (counts g))))
   (policy_scale_error (N*P) (A1c c) (A2c c) (policy_sum (N*P) (fun j=>Rabs (policy_shifted yc (kc c) j)))
     (policy_sum (N*P) (fun j=>policy_shifted yc (kc c) j*policy_shifted yc (kc c) j)) (fp32_word_real (t1c c))
     (fp32_word_real (t2c c)) (fp32_word_real (policy_divide (t1c c) (countc c))) (fp32_word_real (policy_divide (t2c c) (countc c)))
     (fp32_word_real (policy_multiply (policy_divide (t1c c) (countc c)) (policy_divide (t1c c) (countc c))))
     (fp32_word_real (policy_moments_variance_word (t1c c) (t2c c) (countc c))) (fp32_word_real (epsw c))
     (fp32_word_real (policy_moments_shifted_word (t1c c) (t2c c) (countc c) (epsw c)))
     (policy_scale eps (N*P) (fun j=>fp32_word_real (yc j))))
   (policy_scale eps (N*P) (fun j=>fp32_word_real (yc j)))+
  fp32_u*Rabs (fp32_word_real n*fp32_word_real (gamma c))+policy_tiny.

Theorem l2n15_norm_budget : forall N C P (eps:R) (y mean denom gamma ks t1s counts kc t1c t2c countc epsw:nat->Z)
  (A1s A1c A2c:nat->R),
 (0<C)%nat -> (0<P)%nat ->
 (forall g,mean g=policy_moments_mean_word (ks g) (t1s g) (counts g) /\
   (0<P)%nat /\ policy_finite (ks g) /\ policy_finite (t1s g) /\ policy_finite (counts g) /\ fp32_word_real (counts g)=INR P /\
   (forall j,(j<P)%nat -> policy_finite (l2n_group_words P y g j) /\
     Rabs (policy_shifted (l2n_group_words P y g) (ks g) j)<=policy_overflow) /\
   Rabs (fp32_word_real (t1s g)-policy_sum P (fun j=>fp32_word_real (policy_moment_term (l2n_group_words P y g) (ks g) j)))<=A1s g /\
   Rabs (fp32_word_real (t1s g)/fp32_word_real (counts g))<=policy_overflow /\
   Rabs (fp32_word_real (ks g)+fp32_word_real (policy_divide (t1s g) (counts g)))<=policy_overflow) ->
 (forall c,fp32_word_real (epsw c)=eps /\ denom c=policy_moments_denom_word (t1c c) (t2c c) (countc c) (epsw c) /\
   policy_moments_premises (N*P) (fun j=>y (policy_group_member (l2n15_channel N C P) c j)) (kc c) (t1c c) (t2c c)
    (countc c) (epsw c) (A1c c) (A2c c)) ->
 (forall i,policy_finite (y i) /\ policy_finite (gamma (l2n_channel C P i)) /\
   Rabs (fp32_word_real (y i)-fp32_word_real (mean (i/P)%nat))<=policy_overflow /\
   Rabs (fp32_word_real (policy_subtract (y i) (mean (i/P)%nat))/fp32_word_real (denom (l2n_channel C P i)))<=policy_overflow /\
   Rabs (fp32_word_real (l2n15_nv C P y mean denom i)*fp32_word_real (gamma (l2n_channel C P i)))<=policy_overflow) ->
 policy_envelope (l2n_real (l2n15_out C P y mean denom gamma))
  (policy_norm_exact eps (l2n15_slice P) (l2n15_channel N C P) (fun k=>fp32_word_real (gamma (l2n_channel C P k))) l2n_zero
    (l2n_real y))
  (l2n15_budget N C P eps y mean denom gamma ks t1s counts kc t1c t2c countc epsw A1s A1c A2c).
Proof.
 intros N C P eps y mean denom gamma ks t1s counts kc t1c t2c countc epsw A1s A1c A2c CP PP Slices Channels Words i.
 set (g:=(i/P)%nat);set (c:=l2n_channel C P i).
 destruct (Slices g) as [Mean [_ [K [T [Cn [Count [SW [S1 [R1 RM]]]]]]]]].
 destruct (policy_moments_mean P (l2n_group_words P y g) (ks g) (t1s g) (counts g) (A1s g) PP K T Cn Count SW S1 R1 RM)
  as [MF ME].
 rewrite <-Mean in MF,ME.
 destruct (Channels c) as [Eps [Denom Prem]].
 destruct (policy_moments_statistics _ _ _ _ _ _ _ _ _ Prem) as [_ [_ [DF [DP DE]]]].
 rewrite <-Denom in DF,DP,DE;rewrite Eps in DE.
 destruct (Words i) as [YF [GF [Q1 [Q2 Q3]]]];fold g c in Q1,Q2,Q3.
 assert (SP:0<policy_scale eps (N*P) (fun j=>fp32_word_real (y (policy_group_member (l2n15_channel N C P) c j)))).
 { apply policy_scale_positive;[exact (proj1 Prem)|].
   pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Prem)))))))) as EpsP;rewrite Eps in EpsP;exact EpsP. }
 destruct (policy_moments_normalize (y i) (mean g) (denom c) _ _ _ _ YF MF DF DP SP ME DE Q1 Q2) as [NF NE].
 destruct (policy_transport_scale (l2n15_nv C P y mean denom i) (gamma c) _ _ NF GF Q3 NE) as [_ T3].
 unfold l2n_real,l2n15_out,policy_norm_exact,policy_norm_value,l2n_zero,l2n15_budget;fold g c.
 unfold policy_group_values,l2n_group_words in *;cbn [policy_group_size policy_group_member policy_group_of l2n15_slice policy_contiguous] in *.
 fold g c.
 change (policy_group_of (l2n15_channel N C P) i) with c.
 change (policy_group_size (l2n15_channel N C P)) with (N*P)%nat.
 rewrite Eps.
 unfold l2n15_nv in T3;fold g c in T3.
 replace (fp32_word_real (gamma c)*((fp32_word_real (y i)-policy_mean P (fun j=>fp32_word_real (y (g*P+j)%nat)))/
   policy_scale eps (N*P) (fun j=>fp32_word_real (y (policy_group_member (l2n15_channel N C P) c j))))+0) with
  ((fp32_word_real (y i)-policy_mean P (fun j=>fp32_word_real (y (g*P+j)%nat)))/
   policy_scale eps (N*P) (fun j=>fp32_word_real (y (policy_group_member (l2n15_channel N C P) c j)))*fp32_word_real (gamma c)) by ring.
 unfold l2n15_nv;fold g c.
 lra.
Qed.

(** ** The TF32 factors of the three convolutions: 81 terms (#79), 64 and 128 terms (#15) *)
Theorem l2n_tf32_factor_81 : tg_exact_factor 81<=1/1000.
Proof.
 unfold tg_exact_factor,tg_gamma.
 change ((81+7)/8)%nat with 11%nat;change (10*11)%nat with 110%nat.
 pose proof (policy_gamma_bound (/16777216) 81 ltac:(lra)
   ltac:(replace (INR 81) with 81 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G1.
 pose proof (policy_gamma_bound (/8388608) 110 ltac:(lra)
   ltac:(replace (INR 110) with 110 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G2.
 replace (INR 81) with 81 in G1 by (rewrite INR_IZR_INZ;reflexivity).
 replace (INR 110) with 110 in G2 by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (policy_pow_ge_one (/16777216) 81 ltac:(lra)).
 pose proof (policy_pow_ge_one (/8388608) 110 ltac:(lra)).
 unfold sg_delta;nra.
Qed.
Theorem l2n_tf32_factor_64 : tg_exact_factor 64<=995/1000000.
Proof.
 unfold tg_exact_factor,tg_gamma.
 change ((64+7)/8)%nat with 8%nat;change (10*8)%nat with 80%nat.
 pose proof (policy_gamma_bound (/16777216) 64 ltac:(lra)
   ltac:(replace (INR 64) with 64 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G1.
 pose proof (policy_gamma_bound (/8388608) 80 ltac:(lra)
   ltac:(replace (INR 80) with 80 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G2.
 replace (INR 64) with 64 in G1 by (rewrite INR_IZR_INZ;reflexivity).
 replace (INR 80) with 80 in G2 by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (policy_pow_ge_one (/16777216) 64 ltac:(lra)).
 pose proof (policy_pow_ge_one (/8388608) 80 ltac:(lra)).
 unfold sg_delta;nra.
Qed.
Theorem l2n_tf32_factor_128 : tg_exact_factor 128<=1012/1000000.
Proof.
 unfold tg_exact_factor,tg_gamma.
 change ((128+7)/8)%nat with 16%nat;change (10*16)%nat with 160%nat.
 pose proof (policy_gamma_bound (/16777216) 128 ltac:(lra)
   ltac:(replace (INR 128) with 128 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G1.
 pose proof (policy_gamma_bound (/8388608) 160 ltac:(lra)
   ltac:(replace (INR 160) with 160 by (rewrite INR_IZR_INZ;reflexivity);lra)) as G2.
 replace (INR 128) with 128 in G1 by (rewrite INR_IZR_INZ;reflexivity).
 replace (INR 160) with 160 in G2 by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (policy_pow_ge_one (/16777216) 128 ltac:(lra)).
 pose proof (policy_pow_ge_one (/8388608) 160 ltac:(lra)).
 unfold sg_delta;nra.
Qed.
