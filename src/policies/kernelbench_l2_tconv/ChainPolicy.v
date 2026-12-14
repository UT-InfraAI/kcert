(** * The end-to-end bounds of the seven Level 2 transposed-convolution chains against the exact real chains (#496).

    Every pipeline (stages.py) starts with the TF32 phase convolution stage: each published word [c] of output
    [(b, oc, p)] is related to the declared source chain by [tq_output_budget] (the stage relation
    [tq_stage_relation], Tf32PipelineStage.tq_mixed_stage_sound). [tq_published_exact]
    (analyses/numerics/Tf32PhaseConvExact.v) bounds it against the exact real transposed convolution [tq_exact] of
    the caller words by

      [E0 = tg_exact_factor K * tq_magnitude + 2^-60]   ([l2t_E0]),

    when the caller words are valid and below [2^56] and [K <= 4096]. The later stages are exact; each op is one
    nearest-even FP32 operation whose word function is defined here ([l2t_low] and [l2t_high] are torch.clamp's
    selections [cmpf ogt lo, v] and [cmpf ogt v, hi], [l2t_leaky] is [cmpf ogt v, 0 -> v else v * s], and the max fold
    is [l2_max_fold_word] of #485). Each op carries the envelope by its transport lemma of
    spec/numerics/PolicyTransport.v:
    - an add of an exact word: [e + u|a + b|] ([policy_transport_add_word]); of two perturbed words:
      [e1 + e2 + u|a + b|] ([policy_transport_add]);
    - a product: [|a| e2 + |b| e1 + e1 e2 + u|a b| + 2^-150] ([policy_transport_multiply]); with an exact word [c]:
      [|c| e + u|a c| + 2^-150] ([policy_transport_scale]); a quotient by an exact word: [e/|c| + u|a/c| + 2^-150];
    - the clamps carry [e] ([policy_transport_max_constant], [policy_transport_min_constant]); leaky with a slope
      in [[0, 1]] carries [e + u|leaky(a)| + 2^-150] ([l2t_leaky_transport]);
    - a max fold carries any common envelope of its operands ([policy_transport_max_fold]); an FP32 sum from [+0]
      of [n] operands within [e] of exact terms [y] is within [((1+u)^n - 1) sum |y| + n (1+u)^n e]
      ([policy_transport_sum], [l2_fold_envelope]).

    The theorems [l2t_conv2_error] ... [l2t_conv44_error] compose them. Their bounds are expressions of the computed
    words; experiment.py evaluates them at every original-shape output in FP64 (the certificate). The premises beyond
    the stage relation and the value premise are the library's no-overflow premises [|.| <= 2^127] on each operation.
    The words the later stage sources compute are these word functions: this is checked bitwise at every
    original-shape output (experiment.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441).

    For #78 the exact chain is the max over the 6x6x6 windows: MaxPool3d(2) then MaxPool3d(3) in floor mode compose
    to exactly those windows, and the max of maxes is the max over their union. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound FloatingErfAccuracy FloatingUnits PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact Tf32PhaseConvNumerics
 Tf32PhaseConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
Open Scope R_scope.

(** ** The TF32 phase stage *)
Definition l2t_words s (w x:nat->Z) : Prop :=
 (tq_terms s<=4096)%nat /\ tc_words_valid w /\ tc_words_valid x /\ tc_words_small w /\ tc_words_small x.
Definition l2t_related s w x b oc p (c:Z) : Prop :=
 tc_output_related (tq_output_budget s w x b oc p) (tq_source_chain s w x b oc p) c.
Definition l2t_E0 s w x b oc p : R := tg_exact_factor (tq_terms s)*tq_magnitude s w x b oc p+bpow radix2 (-60).
Lemma l2t_conv : forall s w x b oc p c,l2t_words s w x -> l2t_related s w x b oc p c ->
 policy_finite c /\ Rabs (fp32_word_real c-tq_exact s w x b oc p)<=l2t_E0 s w x b oc p.
Proof. intros s w x b oc p c [T [WV [XV [WS XS]]]] R;exact (tq_published_exact s w x b oc p c T WV XV WS XS R). Qed.

(** ** Constant words *)
Definition l2t_three : Z := 1077936128.
Definition l2t_six : Z := 1086324736.
Definition l2t_m1 : Z := 3212836864.
Definition l2t_slope : Z := 1045220557.
Definition l2t_n65536 : Z := 1199570944.
Lemma l2t_three_value : policy_finite l2t_three /\ fp32_word_real l2t_three=3.
Proof.
 split;[split;[unfold floating_raw_valid,l2t_three;cbn;lia|apply expa_constant_finite;unfold l2t_three;lia]|].
 unfold l2t_three;fp32_constant_value 12582912 4194304.
Qed.
Lemma l2t_six_value : policy_finite l2t_six /\ fp32_word_real l2t_six=6.
Proof.
 split;[split;[unfold floating_raw_valid,l2t_six;cbn;lia|apply expa_constant_finite;unfold l2t_six;lia]|].
 unfold l2t_six;fp32_constant_value 12582912 2097152.
Qed.
Lemma l2t_m1_value : policy_finite l2t_m1 /\ fp32_word_real l2t_m1= -1.
Proof.
 split;[split;[unfold floating_raw_valid,l2t_m1;cbn;lia|apply expa_negative_constant_finite;unfold l2t_m1;lia]|].
 exact erfa_minus_one_value.
Qed.
(** The FP32 word of 0.2, leaky_relu's slope in its FP32 opmath. *)
Lemma l2t_slope_value : policy_finite l2t_slope /\ fp32_word_real l2t_slope=13421773/67108864.
Proof.
 split;[split;[unfold floating_raw_valid,l2t_slope;cbn;lia|apply expa_constant_finite;unfold l2t_slope;lia]|].
 unfold l2t_slope;fp32_constant_value 13421773 67108864.
Qed.
Lemma l2t_n65536_value : policy_finite l2t_n65536 /\ fp32_word_real l2t_n65536=65536.
Proof.
 split;[split;[unfold floating_raw_valid,l2t_n65536;cbn;lia|apply expa_constant_finite;unfold l2t_n65536;lia]|].
 unfold fp32_word_real,l2t_n65536;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp].
 change (bpow radix2 (-7)) with (/128);field.
Qed.

(** ** The selections and leaky *)
Definition l2t_low (lo v:Z) : Z := if Rlt_dec (fp32_word_real v) (fp32_word_real lo) then lo else v.
Definition l2t_high (hi v:Z) : Z := if Rlt_dec (fp32_word_real hi) (fp32_word_real v) then hi else v.
Definition l2t_leaky (s v:Z) : Z := if Rlt_dec 0 (fp32_word_real v) then v else policy_multiply v s.

Lemma l2t_low_transport : forall lo v v0 e,policy_finite lo -> policy_finite v -> Rabs (fp32_word_real v-v0)<=e ->
 policy_finite (l2t_low lo v) /\ Rabs (fp32_word_real (l2t_low lo v)-Rmax v0 (fp32_word_real lo))<=e.
Proof.
 intros lo v v0 e LO V E;pose proof (policy_transport_max_constant _ _ (fp32_word_real lo) _ E) as M.
 unfold l2t_low;destruct (Rlt_dec (fp32_word_real v) (fp32_word_real lo)) as [L|G].
 - split;[exact LO|rewrite Rmax_right in M by lra;exact M].
 - split;[exact V|rewrite Rmax_left in M by lra;exact M].
Qed.
Lemma l2t_high_transport : forall hi v v0 e,policy_finite hi -> policy_finite v -> Rabs (fp32_word_real v-v0)<=e ->
 policy_finite (l2t_high hi v) /\ Rabs (fp32_word_real (l2t_high hi v)-Rmin v0 (fp32_word_real hi))<=e.
Proof.
 intros hi v v0 e HI V E;pose proof (policy_transport_min_constant _ _ (fp32_word_real hi) _ E) as M.
 unfold l2t_high;destruct (Rlt_dec (fp32_word_real hi) (fp32_word_real v)) as [L|G].
 - split;[exact HI|rewrite Rmin_right in M by lra;exact M].
 - split;[exact V|rewrite Rmin_left in M by lra;exact M].
Qed.
Theorem l2t_leaky_transport : forall sw v v0 e,policy_finite sw -> 0<=fp32_word_real sw<=1 -> policy_finite v ->
 Rabs (fp32_word_real v*fp32_word_real sw)<=policy_overflow -> Rabs (fp32_word_real v-v0)<=e ->
 policy_finite (l2t_leaky sw v) /\
 Rabs (fp32_word_real (l2t_leaky sw v)-policy_leaky (fp32_word_real sw) v0)<=
  e+fp32_u*Rabs (policy_leaky (fp32_word_real sw) (fp32_word_real v))+policy_tiny.
Proof.
 intros sw v v0 e S [S0 S1] V Room E.
 pose proof policy_constants_positive as [U0 [T0 _]].
 assert (Own:policy_finite (l2t_leaky sw v) /\
   Rabs (fp32_word_real (l2t_leaky sw v)-policy_leaky (fp32_word_real sw) (fp32_word_real v))<=
    fp32_u*Rabs (policy_leaky (fp32_word_real sw) (fp32_word_real v))+policy_tiny).
 { unfold l2t_leaky,policy_leaky;destruct (Rlt_dec 0 (fp32_word_real v)) as [P|N].
   - destruct (Rle_dec 0 (fp32_word_real v)) as [_|N];[|lra].
     split;[exact V|rewrite Rminus_diag,Rabs_R0;pose proof (Rabs_pos (fp32_word_real v));nra].
   - destruct (policy_multiply_error v sw V S Room) as [Finite [_ Error]].
     split;[exact Finite|].
     destruct (Rle_dec 0 (fp32_word_real v)) as [Z|_].
     + assert (Zero:fp32_word_real v=0) by lra.
       rewrite Zero,!Rmult_0_l in Error;rewrite Zero;exact Error.
     + rewrite (Rmult_comm (fp32_word_real sw));exact Error. }
 destruct Own as [Finite Own];split;[exact Finite|].
 pose proof (policy_transport_step (policy_leaky (fp32_word_real sw)) (Rmax 1 (fp32_word_real sw)) v0 (fp32_word_real v) e
   _ fp32_u policy_tiny ltac:(pose proof (Rmax_l 1 (fp32_word_real sw));lra) (policy_leaky_lipschitz _ S0) E Own) as T.
 rewrite Rmax_left in T by lra;lra.
Qed.

(** ** #100: clamp(conv + b0, min = -1) / 2 *)
Definition l2t_v100 (c b0:Z) : Z := l2t_low l2t_m1 (policy_add c b0).
Definition l2t_out100 (c b0:Z) : Z := policy_divide (l2t_v100 c b0) l2_two.
Theorem l2t_conv100_error : forall s w x b oc p c b0,l2t_words s w x -> l2t_related s w x b oc p c -> policy_finite b0 ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v100 c b0)/2)<=policy_overflow ->
 policy_finite (l2t_out100 c b0) /\
 Rabs (fp32_word_real (l2t_out100 c b0)-Rmax (tq_exact s w x b oc p+fp32_word_real b0) (-1)/2)<=
  (l2t_E0 s w x b oc p+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0))/2+
  fp32_u*Rabs (fp32_word_real (l2t_v100 c b0)/2)+policy_tiny.
Proof.
 intros s w x b oc p c b0 Words Related B0 R1 R2.
 destruct l2_two_value as [TF TV];destruct l2t_m1_value as [MF MV].
 destruct (l2t_conv s w x b oc p c Words Related) as [CF Conv].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [AF Add].
 destruct (l2t_low_transport l2t_m1 _ _ _ MF AF Add) as [LF Low];rewrite MV in Low.
 destruct (policy_transport_divide _ l2_two _ _ LF TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact R2) Low) as [DF Div].
 rewrite TV,(Rabs_pos_eq 2) in Div by lra.
 split;[exact DF|exact Div].
Qed.

(** ** #2: clamp(clamp(conv + b0 + bias, 0, 1) * 2, 0, 1) / 2 *)
Definition l2t_a2 (c b0 bias:Z) : Z := l2t_high policy_one (l2t_low 0%Z (policy_add (policy_add c b0) bias)).
Definition l2t_b2 (c b0 bias:Z) : Z := l2t_high policy_one (l2t_low 0%Z (policy_multiply (l2t_a2 c b0 bias) l2_two)).
Definition l2t_out2 (c b0 bias:Z) : Z := policy_divide (l2t_b2 c b0 bias) l2_two.
Definition l2t_exact2 (y b0 bias:R) : R := Rmin (Rmax (Rmin (Rmax (y+b0+bias) 0) 1*2) 0) 1/2.
Definition l2t_bound2 (E0:R) (c b0 bias:Z) : R :=
 (2*(E0+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0)+
     fp32_u*Rabs (fp32_word_real (policy_add c b0)+fp32_word_real bias))+
  fp32_u*Rabs (fp32_word_real (l2t_a2 c b0 bias)*2)+policy_tiny)/2+
 fp32_u*Rabs (fp32_word_real (l2t_b2 c b0 bias)/2)+policy_tiny.
Theorem l2t_conv2_error : forall s w x b oc p c b0 bias,l2t_words s w x -> l2t_related s w x b oc p c ->
 policy_finite b0 -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add c b0)+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_a2 c b0 bias)*2)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_b2 c b0 bias)/2)<=policy_overflow ->
 policy_finite (l2t_out2 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out2 c b0 bias)-l2t_exact2 (tq_exact s w x b oc p) (fp32_word_real b0) (fp32_word_real bias))<=
  l2t_bound2 (l2t_E0 s w x b oc p) c b0 bias.
Proof.
 intros s w x b oc p c b0 bias Words Related B0 B1 R1 R2 R3 R4.
 destruct l2_two_value as [TF TV];destruct policy_one_finite as [OF OV];destruct policy_zero_finite as [ZF ZV].
 destruct (l2t_conv s w x b oc p c Words Related) as [CF Conv].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [AF Add].
 destruct (policy_transport_add_word _ bias _ _ AF B1 R2 Add) as [AF2 Add2].
 destruct (l2t_low_transport 0%Z _ _ _ ZF AF2 Add2) as [LF Low];rewrite ZV in Low.
 destruct (l2t_high_transport policy_one _ _ _ OF LF Low) as [HF High];rewrite OV in High.
 destruct (policy_transport_scale _ l2_two _ _ HF TF ltac:(rewrite TV;exact R3) High) as [MF Mul].
 rewrite TV,(Rabs_pos_eq 2) in Mul by lra.
 destruct (l2t_low_transport 0%Z _ _ _ ZF MF Mul) as [LF2 Low2];rewrite ZV in Low2.
 destruct (l2t_high_transport policy_one _ _ _ OF LF2 Low2) as [HF2 High2];rewrite OV in High2.
 destruct (policy_transport_divide _ l2_two _ _ HF2 TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact R4) High2) as [DF Div].
 rewrite TV,(Rabs_pos_eq 2) in Div by lra.
 split;[exact DF|].
 unfold l2t_out2,l2t_exact2,l2t_bound2,l2t_b2,l2t_a2.
 exact Div.
Qed.

(** ** #20: o = conv + b0, then ((o + bias) + o) * o + o *)
Definition l2t_o (c b0:Z) : Z := policy_add c b0.
Definition l2t_v1_20 (c b0 bias:Z) : Z := policy_add (l2t_o c b0) bias.
Definition l2t_v2_20 (c b0 bias:Z) : Z := policy_add (l2t_v1_20 c b0 bias) (l2t_o c b0).
Definition l2t_v3_20 (c b0 bias:Z) : Z := policy_multiply (l2t_v2_20 c b0 bias) (l2t_o c b0).
Definition l2t_out20 (c b0 bias:Z) : Z := policy_add (l2t_v3_20 c b0 bias) (l2t_o c b0).
Definition l2t_exact20 (y b0 bias:R) : R := let o:=y+b0 in ((o+bias)+o)*o+o.
Definition l2t_E1 (E0:R) (c b0:Z) : R := E0+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0).
Definition l2t_E3_20 (E0:R) (c b0 bias:Z) : R :=
 l2t_E1 E0 c b0+fp32_u*Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real bias)+l2t_E1 E0 c b0+
 fp32_u*Rabs (fp32_word_real (l2t_v1_20 c b0 bias)+fp32_word_real (l2t_o c b0)).
Definition l2t_E4_20 (E0:R) (c b0 bias:Z) : R :=
 Rabs (fp32_word_real (l2t_v2_20 c b0 bias))*l2t_E1 E0 c b0+Rabs (fp32_word_real (l2t_o c b0))*l2t_E3_20 E0 c b0 bias+
 l2t_E3_20 E0 c b0 bias*l2t_E1 E0 c b0+
 fp32_u*Rabs (fp32_word_real (l2t_v2_20 c b0 bias)*fp32_word_real (l2t_o c b0))+policy_tiny.
Definition l2t_bound20 (E0:R) (c b0 bias:Z) : R :=
 l2t_E4_20 E0 c b0 bias+l2t_E1 E0 c b0+
 fp32_u*Rabs (fp32_word_real (l2t_v3_20 c b0 bias)+fp32_word_real (l2t_o c b0)).
Theorem l2t_conv20_error : forall s w x b oc p c b0 bias,l2t_words s w x -> l2t_related s w x b oc p c ->
 policy_finite b0 -> policy_finite bias ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v1_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v2_20 c b0 bias)*fp32_word_real (l2t_o c b0))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v3_20 c b0 bias)+fp32_word_real (l2t_o c b0))<=policy_overflow ->
 policy_finite (l2t_out20 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out20 c b0 bias)-l2t_exact20 (tq_exact s w x b oc p) (fp32_word_real b0) (fp32_word_real bias))<=
  l2t_bound20 (l2t_E0 s w x b oc p) c b0 bias.
Proof.
 intros s w x b oc p c b0 bias Words Related B0 B1 R1 R2 R3 R4 R5.
 destruct (l2t_conv s w x b oc p c Words Related) as [CF Conv].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [OF O].
 fold (l2t_o c b0) in OF,O.
 destruct (policy_transport_add_word _ bias _ _ OF B1 R2 O) as [V1F V1].
 fold (l2t_v1_20 c b0 bias) in V1F,V1.
 destruct (policy_transport_add _ _ _ _ _ _ V1F OF R3 V1 O) as [V2F V2].
 fold (l2t_v2_20 c b0 bias) in V2F,V2.
 destruct (policy_transport_multiply _ _ _ _ _ _ V2F OF R4 V2 O) as [V3F V3].
 fold (l2t_v3_20 c b0 bias) in V3F,V3.
 destruct (policy_transport_add _ _ _ _ _ _ V3F OF R5 V3 O) as [V4F V4].
 split;[exact V4F|].
 unfold l2t_out20,l2t_exact20,l2t_bound20,l2t_E4_20,l2t_E3_20,l2t_E1;cbv zeta.
 unfold l2t_out20 in V4;exact V4.
Qed.

(** ** #26: v = conv + b0 + add, then v * hardswish(v) with hardswish(v) = (v * clamp(v + 3, 0, 6)) / 6 *)
Definition l2t_v26 (c b0 a:Z) : Z := policy_add (l2t_o c b0) a.
Definition l2t_m26 (c b0 a:Z) : Z := l2t_high l2t_six (l2t_low 0%Z (policy_add (l2t_v26 c b0 a) l2t_three)).
Definition l2t_p26 (c b0 a:Z) : Z := policy_multiply (l2t_v26 c b0 a) (l2t_m26 c b0 a).
Definition l2t_h26 (c b0 a:Z) : Z := policy_divide (l2t_p26 c b0 a) l2t_six.
Definition l2t_out26 (c b0 a:Z) : Z := policy_multiply (l2t_v26 c b0 a) (l2t_h26 c b0 a).
Definition l2t_exact26 (y b0 a:R) : R := let v:=y+b0+a in v*(v*Rmin (Rmax (v+3) 0) 6/6).
Definition l2t_E2_26 (E0:R) (c b0 a:Z) : R :=
 l2t_E1 E0 c b0+fp32_u*Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real a).
Definition l2t_E3_26 (E0:R) (c b0 a:Z) : R :=
 l2t_E2_26 E0 c b0 a+fp32_u*Rabs (fp32_word_real (l2t_v26 c b0 a)+3).
Definition l2t_E4_26 (E0:R) (c b0 a:Z) : R :=
 Rabs (fp32_word_real (l2t_v26 c b0 a))*l2t_E3_26 E0 c b0 a+Rabs (fp32_word_real (l2t_m26 c b0 a))*l2t_E2_26 E0 c b0 a+
 l2t_E2_26 E0 c b0 a*l2t_E3_26 E0 c b0 a+
 fp32_u*Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_m26 c b0 a))+policy_tiny.
Definition l2t_E5_26 (E0:R) (c b0 a:Z) : R :=
 l2t_E4_26 E0 c b0 a/6+fp32_u*Rabs (fp32_word_real (l2t_p26 c b0 a)/6)+policy_tiny.
Definition l2t_bound26 (E0:R) (c b0 a:Z) : R :=
 Rabs (fp32_word_real (l2t_v26 c b0 a))*l2t_E5_26 E0 c b0 a+Rabs (fp32_word_real (l2t_h26 c b0 a))*l2t_E2_26 E0 c b0 a+
 l2t_E2_26 E0 c b0 a*l2t_E5_26 E0 c b0 a+
 fp32_u*Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_h26 c b0 a))+policy_tiny.
Theorem l2t_word26_error : forall X E c b0 a,policy_finite c -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite b0 -> policy_finite a ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)+3)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_m26 c b0 a))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_p26 c b0 a)/6)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_h26 c b0 a))<=policy_overflow ->
 policy_finite (l2t_out26 c b0 a) /\
 Rabs (fp32_word_real (l2t_out26 c b0 a)-l2t_exact26 X (fp32_word_real b0) (fp32_word_real a))<=
  l2t_bound26 E c b0 a.
Proof.
 intros X E c b0 a CF Conv B0 A R1 R2 R3 R4 R5 R6.
 destruct l2t_three_value as [F3 V3];destruct l2t_six_value as [F6 V6];destruct policy_zero_finite as [ZF ZV].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [OF O];fold (l2t_o c b0) in OF,O.
 destruct (policy_transport_add_word _ a _ _ OF A R2 O) as [VF V];fold (l2t_v26 c b0 a) in VF,V.
 destruct (policy_transport_add_word _ l2t_three _ _ VF F3 ltac:(rewrite V3;exact R3) V) as [TF T].
 rewrite V3 in T.
 destruct (l2t_low_transport 0%Z _ _ _ ZF TF T) as [LF L];rewrite ZV in L.
 destruct (l2t_high_transport l2t_six _ _ _ F6 LF L) as [MF M];rewrite V6 in M;fold (l2t_m26 c b0 a) in MF,M.
 destruct (policy_transport_multiply _ _ _ _ _ _ VF MF R4 V M) as [PF P];fold (l2t_p26 c b0 a) in PF,P.
 destruct (policy_transport_divide _ l2t_six _ _ PF F6 ltac:(rewrite V6;lra) ltac:(rewrite V6;exact R5) P) as [HF H].
 rewrite V6,(Rabs_pos_eq 6) in H by lra;fold (l2t_h26 c b0 a) in HF,H.
 destruct (policy_transport_multiply _ _ _ _ _ _ VF HF R6 V H) as [OutF Out].
 split;[exact OutF|].
 unfold l2t_exact26,l2t_bound26,l2t_E5_26,l2t_E4_26,l2t_E3_26,l2t_E2_26,l2t_E1;cbv zeta.
 unfold l2t_out26;exact Out.
Qed.

Theorem l2t_conv26_error : forall s w x b oc p c b0 a,l2t_words s w x -> l2t_related s w x b oc p c ->
 policy_finite b0 -> policy_finite a ->
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_o c b0)+fp32_word_real a)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)+3)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_m26 c b0 a))<=policy_overflow ->
 Rabs (fp32_word_real (l2t_p26 c b0 a)/6)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_v26 c b0 a)*fp32_word_real (l2t_h26 c b0 a))<=policy_overflow ->
 policy_finite (l2t_out26 c b0 a) /\
 Rabs (fp32_word_real (l2t_out26 c b0 a)-l2t_exact26 (tq_exact s w x b oc p) (fp32_word_real b0) (fp32_word_real a))<=
  l2t_bound26 (l2t_E0 s w x b oc p) c b0 a.
Proof.
 intros s w x b oc p c b0 a Words Related.
 destruct (l2t_conv s w x b oc p c Words Related) as [CF Conv].
 exact (l2t_word26_error _ _ c b0 a CF Conv).
Qed.

(** ** #74: maxpool2(leaky(leaky(conv + b0) * m)), slope 0.2 *)
Definition l2t_lane74 (c b0 m:Z) : Z := l2t_leaky l2t_slope (policy_multiply (l2t_leaky l2t_slope (policy_add c b0)) m).
Definition l2t_lane74_exact (y b0 m:R) : R :=
 policy_leaky (13421773/67108864) (policy_leaky (13421773/67108864) (y+b0)*m).
Definition l2t_lane74_envelope (E0:R) (c b0 m:Z) : R :=
 let a:=policy_add c b0 in let l1:=l2t_leaky l2t_slope a in let q:=policy_multiply l1 m in
 Rabs (fp32_word_real m)*(l2t_E1 E0 c b0+fp32_u*Rabs (policy_leaky (13421773/67108864) (fp32_word_real a))+policy_tiny)+
 fp32_u*Rabs (fp32_word_real l1*fp32_word_real m)+policy_tiny+
 fp32_u*Rabs (policy_leaky (13421773/67108864) (fp32_word_real q))+policy_tiny.
Definition l2t_lane74_room (c b0 m:Z) : Prop :=
 let a:=policy_add c b0 in let l1:=l2t_leaky l2t_slope a in let q:=policy_multiply l1 m in
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow /\
 Rabs (fp32_word_real a*fp32_word_real l2t_slope)<=policy_overflow /\
 Rabs (fp32_word_real l1*fp32_word_real m)<=policy_overflow /\
 Rabs (fp32_word_real q*fp32_word_real l2t_slope)<=policy_overflow.
Theorem l2t_lane74_error : forall s w x b oc p c b0 m,l2t_words s w x -> l2t_related s w x b oc p c ->
 policy_finite b0 -> policy_finite m -> l2t_lane74_room c b0 m ->
 policy_finite (l2t_lane74 c b0 m) /\
 Rabs (fp32_word_real (l2t_lane74 c b0 m)-l2t_lane74_exact (tq_exact s w x b oc p) (fp32_word_real b0) (fp32_word_real m))<=
  l2t_lane74_envelope (l2t_E0 s w x b oc p) c b0 m.
Proof.
 intros s w x b oc p c b0 m Words Related B0 M [R1 [R2 [R3 R4]]].
 destruct l2t_slope_value as [SF SV].
 assert (S01:0<=fp32_word_real l2t_slope<=1) by (rewrite SV;lra).
 destruct (l2t_conv s w x b oc p c Words Related) as [CF Conv].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [AF Add].
 destruct (l2t_leaky_transport l2t_slope _ _ _ SF S01 AF R2 Add) as [L1F L1];rewrite SV in L1.
 destruct (policy_transport_scale _ m _ _ L1F M R3 L1) as [QF Q].
 destruct (l2t_leaky_transport l2t_slope _ _ _ SF S01 QF R4 Q) as [L2F L2];rewrite SV in L2.
 split;[exact L2F|unfold l2t_lane74,l2t_lane74_exact,l2t_lane74_envelope,l2t_E1;cbv zeta;exact L2].
Qed.
(** A window of eight lanes (positions [p l]): the max fold carries any common envelope. *)
Theorem l2t_conv74_error : forall s w x b oc (p:nat->nat) (c:nat->Z) b0 m e,l2t_words s w x ->
 (forall l,(l<=7)%nat -> l2t_related s w x b oc (p l) (c l)) -> policy_finite b0 -> policy_finite m ->
 (forall l,(l<=7)%nat -> l2t_lane74_room (c l) b0 m) ->
 (forall l,(l<=7)%nat -> l2t_lane74_envelope (l2t_E0 s w x b oc (p l)) (c l) b0 m<=e) ->
 policy_finite (l2_max_fold_word 7 (fun l=>l2t_lane74 (c l) b0 m)) /\
 Rabs (fp32_word_real (l2_max_fold_word 7 (fun l=>l2t_lane74 (c l) b0 m))-
   policy_max_fold 7 (fun l=>l2t_lane74_exact (tq_exact s w x b oc (p l)) (fp32_word_real b0) (fp32_word_real m)))<=e.
Proof.
 intros s w x b oc p c b0 m e Words Related B0 M Room Common.
 assert (Lane:forall l,(l<=7)%nat -> _) by (intros l L;exact (l2t_lane74_error s w x b oc (p l) (c l) b0 m Words
   (Related l L) B0 M (Room l L))).
 destruct (l2_max_fold_word_real 7 (fun l=>l2t_lane74 (c l) b0 m) ltac:(intros l L;exact (proj1 (Lane l L)))) as [F V].
 split;[exact F|rewrite V].
 apply policy_transport_max_fold;intros l L.
 pose proof (proj2 (Lane l L));pose proof (Common l L);lra.
Qed.

(** ** #78: sum over the 64 channels of the max over the 6x6x6 window of conv + b0 *)
(** Channel [k] (of [n] summed channels) reads lanes [l <= 215] at positions [p l]. *)
Definition l2t_pool78 (c:nat->nat->Z) (b0:nat->Z) (k:nat) : Z := l2_max_fold_word 215 (fun l=>policy_add (c k l) (b0 k)).
Definition l2t_pool78_exact s w x b (p:nat->nat) (b0:nat->Z) (k:nat) : R :=
 policy_max_fold 215 (fun l=>tq_exact s w x b k (p l)+fp32_word_real (b0 k)).
Theorem l2t_conv78_error : forall s w x b (p:nat->nat) (c:nat->nat->Z) (b0:nat->Z) n e,l2t_words s w x ->
 (forall k l,(k<n)%nat -> (l<=215)%nat -> l2t_related s w x b k (p l) (c k l)) ->
 (forall k,(k<n)%nat -> policy_finite (b0 k)) ->
 (forall k l,(k<n)%nat -> (l<=215)%nat -> Rabs (fp32_word_real (c k l)+fp32_word_real (b0 k))<=policy_overflow) ->
 0<=e -> (forall k l,(k<n)%nat -> (l<=215)%nat -> l2t_E1 (l2t_E0 s w x b k (p l)) (c k l) (b0 k)<=e) ->
 l2_fold_room n (l2t_pool78_exact s w x b p b0) e ->
 policy_finite (l2_add_fold n (l2t_pool78 c b0)) /\
 Rabs (fp32_word_real (l2_add_fold n (l2t_pool78 c b0))-policy_sum n (l2t_pool78_exact s w x b p b0))<=
  l2_fold_envelope n (l2t_pool78_exact s w x b p b0) e.
Proof.
 intros s w x b p c b0 n e Words Related B0 Room E0 Common FoldRoom.
 assert (Pool:forall k,(k<n)%nat -> policy_finite (l2t_pool78 c b0 k) /\
   Rabs (fp32_word_real (l2t_pool78 c b0 k)-l2t_pool78_exact s w x b p b0 k)<=e).
 { intros k K.
   assert (Lane:forall l,(l<=215)%nat -> policy_finite (policy_add (c k l) (b0 k)) /\
     Rabs (fp32_word_real (policy_add (c k l) (b0 k))-(tq_exact s w x b k (p l)+fp32_word_real (b0 k)))<=e).
   { intros l L;destruct (l2t_conv s w x b k (p l) (c k l) Words (Related k l K L)) as [CF Conv].
     destruct (policy_transport_add_word _ _ _ _ CF (B0 k K) (Room k l K L) Conv) as [AF Add].
     split;[exact AF|pose proof (Common k l K L);unfold l2t_E1 in *;lra]. }
   destruct (l2_max_fold_word_real 215 (fun l=>policy_add (c k l) (b0 k)) ltac:(intros l L;exact (proj1 (Lane l L))))
     as [F V].
   split;[exact F|unfold l2t_pool78,l2t_pool78_exact;rewrite V].
   apply policy_transport_max_fold;intros l L;exact (proj2 (Lane l L)). }
 unfold l2_add_fold,l2_fold_envelope.
 apply policy_transport_sum;[exact E0|intros k K;exact (proj1 (Pool k K))|intros k K;exact (proj2 (Pool k K))|exact FoldRoom].
Qed.

(** ** #44: (sum over the plane of (conv + b0) * 0.5) / 65536, then / 1 *)
(** Column [w] of channel [oc] sums lanes [h < hn] at positions [p w h]; the plane sum folds the [wn] columns. *)
Definition l2t_q44 (c:nat->nat->Z) (b0:Z) (w h:nat) : Z := policy_multiply (policy_add (c w h) b0) l2_half.
Definition l2t_partial44 (c:nat->nat->Z) (b0:Z) (hn:nat) (w:nat) : Z := l2_add_fold hn (l2t_q44 c b0 w).
Definition l2t_total44 (c:nat->nat->Z) (b0:Z) (hn wn:nat) : Z := l2_add_fold wn (l2t_partial44 c b0 hn).
Definition l2t_mean44 (c:nat->nat->Z) (b0:Z) (hn wn:nat) : Z := policy_divide (l2t_total44 c b0 hn wn) l2t_n65536.
Definition l2t_out44 (c:nat->nat->Z) (b0:Z) (hn wn:nat) : Z := policy_divide (l2t_mean44 c b0 hn wn) policy_one.
Definition l2t_q44_exact s w x b oc (p:nat->nat->nat) (b0:Z) (col h:nat) : R :=
 (tq_exact s w x b oc (p col h)+fp32_word_real b0)*(1/2).
Definition l2t_partial44_exact s w x b oc p b0 hn (col:nat) : R := policy_sum hn (l2t_q44_exact s w x b oc p b0 col).
Definition l2t_out44_exact s w x b oc p b0 hn wn : R := policy_sum wn (l2t_partial44_exact s w x b oc p b0 hn)/65536/1.
Definition l2t_q44_envelope s w x b oc (p:nat->nat->nat) (c:nat->nat->Z) (b0:Z) (col h:nat) : R :=
 (l2t_E1 (l2t_E0 s w x b oc (p col h)) (c col h) b0)/2+
 fp32_u*Rabs (fp32_word_real (policy_add (c col h) b0)*(1/2))+policy_tiny.
Definition l2t_bound44 (c:nat->nat->Z) (b0:Z) (hn wn:nat) (E2:R) : R :=
 (E2/65536+fp32_u*Rabs (fp32_word_real (l2t_total44 c b0 hn wn)/65536)+policy_tiny)/1+
 fp32_u*Rabs (fp32_word_real (l2t_mean44 c b0 hn wn)/1)+policy_tiny.
Theorem l2t_conv44_error : forall s w x b oc (p:nat->nat->nat) (c:nat->nat->Z) b0 hn wn (e1:nat->R) e2,
 l2t_words s w x -> (forall col h,(col<wn)%nat -> (h<hn)%nat -> l2t_related s w x b oc (p col h) (c col h)) ->
 policy_finite b0 ->
 (forall col h,(col<wn)%nat -> (h<hn)%nat -> Rabs (fp32_word_real (c col h)+fp32_word_real b0)<=policy_overflow /\
   Rabs (fp32_word_real (policy_add (c col h) b0)*(1/2))<=policy_overflow) ->
 (forall col,(col<wn)%nat -> 0<=e1 col /\ l2_fold_room hn (l2t_q44_exact s w x b oc p b0 col) (e1 col) /\
   forall h,(h<hn)%nat -> l2t_q44_envelope s w x b oc p c b0 col h<=e1 col) ->
 0<=e2 -> l2_fold_room wn (l2t_partial44_exact s w x b oc p b0 hn) e2 ->
 (forall col,(col<wn)%nat -> l2_fold_envelope hn (l2t_q44_exact s w x b oc p b0 col) (e1 col)<=e2) ->
 Rabs (fp32_word_real (l2t_total44 c b0 hn wn)/65536)<=policy_overflow ->
 Rabs (fp32_word_real (l2t_mean44 c b0 hn wn)/1)<=policy_overflow ->
 policy_finite (l2t_out44 c b0 hn wn) /\
 Rabs (fp32_word_real (l2t_out44 c b0 hn wn)-l2t_out44_exact s w x b oc p b0 hn wn)<=
  l2t_bound44 c b0 hn wn (l2_fold_envelope wn (l2t_partial44_exact s w x b oc p b0 hn) e2).
Proof.
 intros s w x b oc p c b0 hn wn e1 e2 Words Related B0 Room Columns E2 Room2 Partials Room3 Room4.
 destruct l2_half_value as [HF HV];destruct l2t_n65536_value as [NF NV];destruct policy_one_finite as [OF OV].
 assert (Q:forall col h,(col<wn)%nat -> (h<hn)%nat -> policy_finite (l2t_q44 c b0 col h) /\
   Rabs (fp32_word_real (l2t_q44 c b0 col h)-l2t_q44_exact s w x b oc p b0 col h)<=l2t_q44_envelope s w x b oc p c b0 col h).
 { intros col h W H;destruct (Room col h W H) as [R1 R2].
   destruct (l2t_conv s w x b oc (p col h) (c col h) Words (Related col h W H)) as [CF Conv].
   destruct (policy_transport_add_word _ b0 _ _ CF B0 R1 Conv) as [AF Add].
   destruct (policy_transport_scale _ l2_half _ _ AF HF ltac:(rewrite HV;exact R2) Add) as [MF Mul].
   rewrite HV,(Rabs_pos_eq (1/2)) in Mul by lra.
   split;[exact MF|unfold l2t_q44,l2t_q44_exact,l2t_q44_envelope,l2t_E1].
   replace ((l2t_E0 s w x b oc (p col h)+fp32_u*Rabs (fp32_word_real (c col h)+fp32_word_real b0))/2) with
     (1/2*(l2t_E0 s w x b oc (p col h)+fp32_u*Rabs (fp32_word_real (c col h)+fp32_word_real b0))) by field.
   exact Mul. }
 assert (P:forall col,(col<wn)%nat -> policy_finite (l2t_partial44 c b0 hn col) /\
   Rabs (fp32_word_real (l2t_partial44 c b0 hn col)-l2t_partial44_exact s w x b oc p b0 hn col)<=e2).
 { intros col W;destruct (Columns col W) as [E1 [FoldRoom Common]].
   destruct (policy_transport_sum (l2t_q44 c b0 col) (l2t_q44_exact s w x b oc p b0 col) (e1 col) hn E1
     ltac:(intros h H;exact (proj1 (Q col h W H)))
     ltac:(intros h H;pose proof (proj2 (Q col h W H));pose proof (Common h H);lra) FoldRoom) as [F B].
   split;[exact F|pose proof (Partials col W);unfold l2_fold_envelope in *;unfold l2t_partial44,l2t_partial44_exact,l2_add_fold;lra]. }
 destruct (policy_transport_sum (l2t_partial44 c b0 hn) (l2t_partial44_exact s w x b oc p b0 hn) e2 wn E2
   ltac:(intros col W;exact (proj1 (P col W))) ltac:(intros col W;exact (proj2 (P col W))) Room2) as [TF T].
 fold (l2_add_fold wn (l2t_partial44 c b0 hn)) in TF,T;fold (l2t_total44 c b0 hn wn) in TF,T.
 fold (l2_fold_envelope wn (l2t_partial44_exact s w x b oc p b0 hn) e2) in T.
 destruct (policy_transport_divide _ l2t_n65536 _ _ TF NF ltac:(rewrite NV;lra) ltac:(rewrite NV;exact Room3) T) as [DF D].
 rewrite NV,(Rabs_pos_eq 65536) in D by lra;fold (l2t_mean44 c b0 hn wn) in DF,D.
 destruct (policy_transport_divide _ policy_one _ _ DF OF ltac:(rewrite OV;lra) ltac:(rewrite OV;exact Room4) D) as [OutF Out].
 rewrite OV,(Rabs_pos_eq 1) in Out by lra.
 split;[exact OutF|unfold l2t_out44,l2t_out44_exact,l2t_bound44;exact Out].
Qed.
