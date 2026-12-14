(** * End-to-end bounds of KernelBench L2 #99 and #45 against the exact real chains (#489).

    #99 ([addmm -> gelu -> softmax], [1024 x 8192 x 8192]) and #45 ([addmm -> sigmoid -> addmm -> logsumexp],
    [16384 x 2048 -> 4096 -> 1024]) are pipelines of the shared module [kernelbench_l2_gemm]. Their words are:
    - the GEMM-plus-bias words [l2s_linear_word]: the ordered FP32 GEMM, from +0 one [fma] per increasing [k]
      ([policy_fma_chain]), then [+ b c];
    - GELU ([l2s_gelu_word]): [(v * 0.5) * (1 + erf_approx (v * fl(1/sqrt 2)))], with the declared
      [fp32-erf-approx/v1];
    - sigmoid ([l2s_sigmoid_word]): the shared stable sigmoid of #485 ([l2_sigmoid_word]: [exp(v) / (1 + exp(v))]
      for [v < 0], else [1 / (1 + exp(v * -1))]), with the declared [fp32-exp-approx/v1];
    - the three-pass softmax and the logsumexp of PolicySoftmaxWords.v over rows of [J K] values, whose row
      sum is the packet sum [policy_packet_sum] (the partial folds over [J = 256] packets of [K] values, then
      the final fold).

    Own bounds:
    - [l2s_linear_bound]: [|v - (sum x w + b)| <= gamma_h sum |x w| + h (1+u)^h 2^-150 + u |c + b|]
      ([policy_fma_chain_error], [policy_add_relative]);
    - [l2s_gelu_own]: [|g - gelu v| <= 2^-20 (|v| + v^2) + 2^-140] for [|v| <= 1024] (the erf profile, the erf
      Lipschitz constant [2/sqrt pi <= 1.1284], and [|fl(1/sqrt 2) - 1/sqrt 2| <= 2^-26]);
    - [l2s_sigmoid_own]: [|s - sigmoid v| <= 2.3e-6] ([l2_sigmoid_word_error] of #485).

    Composition ([policy_chain_error], from the GEMM envelope of the first linear stage):
    - [l2_99_chain_error]: [GELU (13/10-Lipschitz) -> softmax];
    - [l2_45_chain_error]: [sigmoid (1/4-Lipschitz) -> linear (GEMM2 + bias) -> logsumexp].

    The row maximum words are premises ([policy_row_max]: one of the row's words and an upper bound of all of
    them); experiment.py checks them at every row, and checks bitwise that the pipeline's words are these word
    functions (as for #441 and #483: not proved from the source text). [l2_99_side] and [l2_45_side] discharge
    the numerical side conditions at the original shapes. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingApproxSoftware FloatingErfSoftware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput
 FloatingUnits FloatingApproxRounding FloatingExpApproxBound FloatingExpApproximation FloatingErfFunction FloatingErfAccuracy
 PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations PolicySoftmax PolicySoftmaxWords.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
Import ListNotations.
Open Scope R_scope.

(** ** Constants *)
Definition l2s_half : Z := 1056964608.
Definition l2s_rsqrt2 : Z := 1060439283.
Definition l2s_minus_one : Z := 3212836864.
Definition l2s_rsqrt2_real : R := 11863283/16777216.

Lemma l2s_constants :
 (policy_finite l2s_half /\ fp32_word_real l2s_half=1/2) /\
 (policy_finite l2s_rsqrt2 /\ fp32_word_real l2s_rsqrt2=l2s_rsqrt2_real) /\
 (policy_finite l2s_minus_one /\ fp32_word_real l2s_minus_one= -1).
Proof.
 split;[|split].
 - split;[split;[unfold floating_raw_valid,l2s_half;cbn;lia|apply expa_constant_finite;unfold l2s_half;lia]|].
   exact expa_half_value.
 - split;[split;[unfold floating_raw_valid,l2s_rsqrt2;cbn;lia|apply expa_constant_finite;unfold l2s_rsqrt2;lia]|].
   unfold l2s_rsqrt2,l2s_rsqrt2_real;fp32_constant_value 11863283 16777216.
 - split;[split;[unfold floating_raw_valid,l2s_minus_one;cbn;lia|apply expa_negative_constant_finite;unfold l2s_minus_one;lia]|].
   unfold l2s_minus_one,fp32_word_real;rewrite <-compute_decode_real;cbn -[bpow IZR];unfold F2R;cbn [Fnum Fexp].
   change (bpow radix2 _) with (/8388608);field.
Qed.

Lemma l2s_rsqrt2_close : Rabs (l2s_rsqrt2_real-/sqrt 2)<=/67108864.
Proof.
 destruct policy_sqrt2 as [S2 S1].
 assert (Inv:/sqrt 2=sqrt 2/2).
 { apply Rmult_eq_reg_l with (sqrt 2);[|lra].
   rewrite Rinv_r by lra;unfold Rdiv;rewrite <-Rmult_assoc,S2;lra. }
 rewrite Inv;unfold l2s_rsqrt2_real.
 set (s:=sqrt 2) in *.
 assert (Lo:2*(11863283/16777216)<=s) by nra.
 assert (Hi:s<=2*(11863283/16777216)+/33554432) by nra.
 apply Rabs_le;lra.
Qed.

(** ** The declared erf and exp words *)
Definition l2s_erf (x:Z) : Z := match fp32_erf_approx x with Some r=>r | None=>0%Z end.

Theorem l2s_erf_word : forall raw,policy_finite raw ->
 policy_finite (l2s_erf raw) /\
 Rabs (fp32_word_real (l2s_erf raw)-erf (fp32_word_real raw))<=/4194304*Rabs (erf (fp32_word_real raw))+policy_tiny.
Proof.
 intros raw [Valid Finite].
 unfold l2s_erf,fp32_erf_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude _].
 assert (Four:4*fp32_u=/4194304) by (rewrite fp32_u_value;field).
 unfold fp32_erf_approx_graph,policy_tiny.
 destruct (raw mod 2147483648 <? 1065353216)%Z eqn:Small.
 - apply Z.ltb_lt in Small;destruct (fp32_erf_small_core raw Valid Small) as [y [Same [YV [YF Bound]]]].
   rewrite Same;split;[split;[exact YV|exact YF]|rewrite <-Four;exact Bound].
 - apply Z.ltb_ge in Small;destruct (fp32_erf_large_core raw Valid ltac:(lia)) as [y [Same [YV [YF Bound]]]].
   rewrite Same;split;[split;[exact YV|exact YF]|rewrite <-Four;exact Bound].
Qed.

Lemma l2s_erf_lipschitz : policy_lipschitz erf (11284/10000).
Proof.
 apply (policy_lipschitz_derivative erf (fun t=>erf_scale*erf_gauss t));[exact erf_derivable|].
 intros c;pose proof erf_scale_positive;pose proof policy_erf_scale_upper.
 assert (G:0<erf_gauss c<=1).
 { unfold erf_gauss;split;[apply exp_pos|rewrite <-exp_0;apply policy_exp_monotone;nra]. }
 rewrite Rabs_mult,(Rabs_pos_eq erf_scale),(Rabs_pos_eq (erf_gauss c)) by lra.
 replace (11284/10000) with (11284/10000*1) by ring.
 apply Rmult_le_compat;lra.
Qed.

Lemma l2s_exp_in_range : forall raw,policy_finite raw -> Rabs (fp32_word_real raw)<=80 -> expa_in_range raw.
Proof.
 intros raw [Valid Finite] Small.
 destruct (fp32_signed_magnitude_reference raw Valid Finite) as [Magnitude [_ [_ Abs]]].
 assert (Below:(raw mod 2147483648<1118699520)%Z).
 { destruct (Z_lt_le_dec (raw mod 2147483648) 1118699520) as [L|G];[exact L|exfalso].
   pose proof (fp32_positive_real_nondecreasing 1118699520 (raw mod 2147483648) ltac:(lia)) as Order.
   rewrite expa_underflow_value,Abs in Order;lra. }
 unfold floating_raw_valid in Valid;cbn in Valid.
 pose proof (Z.div_mod raw 2147483648 ltac:(lia));pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)).
 unfold expa_in_range;split;[nia|intros [B C]].
 assert (raw/2147483648=0)%Z by nia.
 nia.
Qed.

Theorem l2s_exp_word : forall raw,policy_finite raw -> Rabs (fp32_word_real raw)<=80 ->
 policy_finite (policy_exp raw) /\
 Rabs (fp32_word_real (policy_exp raw)-exp (fp32_word_real raw))<=policy_exp_relative*exp (fp32_word_real raw).
Proof.
 intros raw RF Small.
 pose proof (l2s_exp_in_range raw RF Small) as InRange;destruct RF as [Valid Finite].
 destruct (expa_graph_core raw Valid Finite InRange) as [y [Same [Word [YF Bound]]]].
 unfold policy_exp,fp32_exp_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);rewrite Same.
 split;[split;[unfold floating_raw_valid;cbn;lia|exact YF]|].
 unfold expa_relative in Bound;fold policy_exp_relative in Bound;exact Bound.
Qed.

Lemma l2s_exp16 : exp 16<=43046721.
Proof.
 replace 16 with (INR 16*1) by (cbn;ring).
 rewrite exp_natural_multiple.
 apply Rle_trans with (3^16);[apply pow_incr;split;[left;apply exp_pos|exact exp_le_3]|cbn;lra].
Qed.

(** ** GELU *)
Definition l2s_gelu_word (v:Z) : Z :=
 policy_multiply (policy_multiply v l2s_half) (policy_add policy_one (l2s_erf (policy_multiply v l2s_rsqrt2))).
Definition l2s_gelu_floor : R := /1393796574908163946345982392040522594123776.
Definition l2s_gelu_bound (v:R) : R := /1048576*(Rabs v+v*v)+l2s_gelu_floor.

Theorem l2s_gelu_own : forall v,policy_finite v -> Rabs (fp32_word_real v)<=1024 ->
 policy_finite (l2s_gelu_word v) /\
 Rabs (fp32_word_real (l2s_gelu_word v)-policy_gelu_erf (fp32_word_real v))<=l2s_gelu_bound (fp32_word_real v).
Proof.
 intros v VF VB.
 pose proof policy_constants_positive as [U [Tiny _]].
 destruct l2s_constants as [[HF HV] [[CF CV] _]].
 destruct policy_one_finite as [OF OV].
 set (V:=fp32_word_real v) in *.
 pose proof (Rabs_pos V) as A0.
 assert (Cr:l2s_rsqrt2_real=11863283/16777216) by reflexivity.
 assert (R1:Rabs (V*fp32_word_real l2s_rsqrt2)<=policy_overflow).
 { rewrite CV,Rabs_mult,(Rabs_pos_eq l2s_rsqrt2_real) by (rewrite Cr;lra);rewrite Cr;unfold policy_overflow;nra. }
 destruct (policy_multiply_error v l2s_rsqrt2 VF CF R1) as [ZF [_ ZE]].
 fold V in ZE.
 destruct (l2s_erf_word _ ZF) as [EF EE].
 assert (R2:Rabs (V*fp32_word_real l2s_half)<=policy_overflow).
 { rewrite HV,Rabs_mult,(Rabs_pos_eq (1/2)) by lra;unfold policy_overflow;nra. }
 destruct (policy_multiply_error v l2s_half VF HF R2) as [HhF [_ HE]].
 fold V in HE.
 set (Zr:=fp32_word_real (policy_multiply v l2s_rsqrt2)) in *.
 set (Er:=fp32_word_real (l2s_erf (policy_multiply v l2s_rsqrt2))) in *.
 set (Hr:=fp32_word_real (policy_multiply v l2s_half)) in *.
 pose proof (policy_erf_abs Zr) as EA;unfold policy_erf_slack in EA.
 assert (EB:Rabs Er<=1+/33554432+(/4194304*(1+/33554432)+policy_tiny)).
 { pose proof (Rabs_triang_inv Er (erf Zr)).
   assert (/4194304*Rabs (erf Zr)<=/4194304*(1+/33554432)) by (apply Rmult_le_compat_l;lra).
   lra. }
 rewrite policy_tiny_value in *.
 assert (R3:Rabs (fp32_word_real policy_one+Er)<=policy_overflow).
 { rewrite OV;pose proof (Rabs_triang 1 Er);rewrite Rabs_R1 in H;unfold policy_overflow;lra. }
 destruct (policy_add_relative policy_one (l2s_erf (policy_multiply v l2s_rsqrt2)) OF EF R3) as [WF [_ WE]].
 fold Er in WE.
 set (Wr:=fp32_word_real (policy_add policy_one (l2s_erf (policy_multiply v l2s_rsqrt2)))) in *.
 rewrite OV in WE.
 assert (OneE:Rabs (1+Er)<=2000001/1000000).
 { pose proof (Rabs_triang 1 Er);rewrite Rabs_R1 in H;lra. }
 assert (WB:Rabs Wr<=2000002/1000000).
 { pose proof (Rabs_triang_inv Wr (1+Er)) as Tri.
   assert (Uw:fp32_u*Rabs (1+Er)<=fp32_u*(2000001/1000000)) by (apply Rmult_le_compat_l;lra).
   rewrite fp32_u_value in Uw,WE;lra. }
 rewrite HV in HE.
 assert (HA:Rabs (V*(1/2))=Rabs V/2) by (rewrite Rabs_mult,(Rabs_pos_eq (1/2)) by lra;field).
 rewrite HA in HE.
 assert (HB:Rabs Hr<=Rabs V/2*(1+fp32_u)+/1427247692705959881058285969449495136382746624).
 { pose proof (Rabs_triang_inv Hr (V*(1/2)));rewrite HA in H;lra. }
 assert (R4:Rabs (Hr*Wr)<=policy_overflow).
 { rewrite Rabs_mult;rewrite fp32_u_value in HB.
   assert (0<=Rabs Hr<=1024) by (split;[apply Rabs_pos|lra]).
   assert (Rabs Hr*Rabs Wr<=1024*3) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   unfold policy_overflow;lra. }
 destruct (policy_multiply_error _ _ HhF WF R4) as [YF [_ YE]].
 fold Hr Wr in YE;rewrite policy_tiny_value in YE.
 unfold l2s_gelu_word;split;[exact YF|].
 set (Yr:=fp32_word_real (policy_multiply (policy_multiply v l2s_half)
   (policy_add policy_one (l2s_erf (policy_multiply v l2s_rsqrt2))))) in *.
 rewrite CV in ZE.
 set (A:=Rabs V) in *.
 set (t:=/1427247692705959881058285969449495136382746624) in *.
 set (es:=erf (V/sqrt 2)).
 (* the erf argument *)
 assert (K1:Rabs (Zr-V/sqrt 2)<=A*/8388608+t).
 { assert (C1:Rabs (V*l2s_rsqrt2_real-V/sqrt 2)<=A*/67108864).
   { replace (V*l2s_rsqrt2_real-V/sqrt 2) with (V*(l2s_rsqrt2_real-/sqrt 2)) by (unfold Rdiv;ring).
     rewrite Rabs_mult;fold A;apply Rmult_le_compat_l;[unfold A;apply Rabs_pos|exact l2s_rsqrt2_close]. }
   assert (C2:Rabs (V*l2s_rsqrt2_real)<=A*(11863283/16777216)).
   { rewrite Rabs_mult,(Rabs_pos_eq l2s_rsqrt2_real) by (rewrite Cr;lra);rewrite Cr;fold A;lra. }
   assert (C3:fp32_u*Rabs (V*l2s_rsqrt2_real)<=fp32_u*(A*(11863283/16777216))) by (apply Rmult_le_compat_l;lra).
   pose proof (policy_abs_sub_triangle Zr (V*l2s_rsqrt2_real) (V/sqrt 2)).
   rewrite fp32_u_value in *;lra. }
 assert (K2:Rabs (erf Zr-es)<=11284/10000*(A*/8388608+t)).
 { pose proof (l2s_erf_lipschitz Zr (V/sqrt 2)) as L.
   assert (11284/10000*Rabs (Zr-V/sqrt 2)<=11284/10000*(A*/8388608+t)) by (apply Rmult_le_compat_l;lra).
   unfold es;lra. }
 assert (K4:Rabs (Er-erf Zr)<=/4194304*(1+/33554432)+t).
 { assert (/4194304*Rabs (erf Zr)<=/4194304*(1+/33554432)) by (apply Rmult_le_compat_l;lra).
   lra. }
 assert (K5:Rabs (Wr-(1+Er))<=fp32_u*(2000001/1000000)).
 { assert (fp32_u*Rabs (1+Er)<=fp32_u*(2000001/1000000)) by (apply Rmult_le_compat_l;lra).
   lra. }
 assert (Ew:Rabs (Wr-(1+es))<=4/10000000+14/100000000*A+3*t).
 { replace (Wr-(1+es)) with ((Wr-(1+Er))+(Er-erf Zr)+(erf Zr-es)) by ring.
   pose proof (Rabs_triang ((Wr-(1+Er))+(Er-erf Zr)) (erf Zr-es)).
   pose proof (Rabs_triang (Wr-(1+Er)) (Er-erf Zr)).
   rewrite fp32_u_value in K5.
   assert (0<=t) by (unfold t;lra).
   lra. }
 (* assembling *)
 unfold policy_gelu_erf;fold es.
 replace (Yr-V/2*(1+es)) with ((Yr-Hr*Wr)+(Hr-V*(1/2))*Wr+V/2*(Wr-(1+es))) by field.
 pose proof (Rabs_triang ((Yr-Hr*Wr)+(Hr-V*(1/2))*Wr) (V/2*(Wr-(1+es)))) as T1.
 pose proof (Rabs_triang (Yr-Hr*Wr) ((Hr-V*(1/2))*Wr)) as T2.
 rewrite Rabs_mult in T1,T2.
 assert (VA:Rabs (V/2)=A/2) by (unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/2)) by lra;unfold A;ring).
 rewrite VA in T1.
 assert (0<=t) by (unfold t;lra).
 assert (P1:Rabs (Hr-V*(1/2))*Rabs Wr<=(fp32_u*(A/2)+t)*(2000002/1000000)).
 { apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|lra|lra]. }
 assert (P2:A/2*Rabs (Wr-(1+es))<=A/2*(4/10000000+14/100000000*A+3*t)).
 { apply Rmult_le_compat_l;lra. }
 assert (P3:fp32_u*Rabs (Hr*Wr)<=fp32_u*((A/2*(1+fp32_u)+t)*(2000002/1000000))).
 { apply Rmult_le_compat_l;[lra|rewrite Rabs_mult;apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|lra|lra]]. }
 assert (AA:V*V=A*A) by (unfold A;rewrite <-Rabs_mult;symmetry;apply Rabs_pos_eq;nra).
 unfold l2s_gelu_bound,l2s_gelu_floor;rewrite AA;fold A.
 assert (At:A*t<=A*/1000000000000) by (apply Rmult_le_compat_l;[unfold A;apply Rabs_pos|unfold t;lra]).
 assert (AAt:0<=A*A) by nra.
 rewrite fp32_u_value in *.
 unfold t in *;nra.
Qed.

(** ** Sigmoid: the shared stable sigmoid word of #485 ([kernelbench_l2_65], [l2_sigmoid_word_error]) *)
Definition l2s_sigmoid_word (v:Z) : Z := l2_sigmoid_word v.
Definition l2s_sigmoid_bound : R := l2_sigmoid_own.

Theorem l2s_sigmoid_own : forall v,policy_finite v -> Rabs (fp32_word_real v)<=16 ->
 policy_finite (l2s_sigmoid_word v) /\
 Rabs (fp32_word_real (l2s_sigmoid_word v)-policy_sigmoid (fp32_word_real v))<=l2s_sigmoid_bound.
Proof.
 intros v VF VB;apply l2_sigmoid_word_error;[exact VF|unfold policy_overflow;lra].
Qed.

(** ** GEMM plus bias *)
Definition l2s_reals (x:nat->Z) : nat->R := fun i=>fp32_word_real (x i).
Definition l2s_gemm_word (x w:nat->Z) (n h i:nat) : Z :=
 policy_fma_chain (fun k=>x ((i/n)%nat*h+k)%nat) (fun k=>w ((i mod n)%nat*h+k)%nat) h.
Definition l2s_linear_word (x w b:nat->Z) (n h i:nat) : Z := policy_add (l2s_gemm_word x w n h i) (b (i mod n)%nat).
Definition l2s_abs_products (x w:nat->Z) (n h i:nat) : R :=
 policy_product_abs (fun k=>x ((i/n)%nat*h+k)%nat) (fun k=>w ((i mod n)%nat*h+k)%nat) h.
Definition l2s_linear_own (x w b:nat->Z) (n h i:nat) : R :=
 ((1+fp32_u)^h-1)*l2s_abs_products x w n h i+INR h*(1+fp32_u)^h*policy_tiny+
 fp32_u*Rabs (fp32_word_real (l2s_gemm_word x w n h i)+fp32_word_real (b (i mod n)%nat)).
Definition l2s_linear_premises (x w b:nat->Z) (n h i:nat) : Prop :=
 (forall k,(k<h)%nat -> policy_finite (x ((i/n)%nat*h+k)%nat) /\ policy_finite (w ((i mod n)%nat*h+k)%nat)) /\
 policy_finite (b (i mod n)%nat) /\
 (1+fp32_u)^h*l2s_abs_products x w n h i+(INR h+1)*(1+fp32_u)^h*policy_tiny<=policy_overflow /\
 Rabs (fp32_word_real (l2s_gemm_word x w n h i)+fp32_word_real (b (i mod n)%nat))<=policy_overflow.

Theorem l2s_linear_bound : forall x w b n h i,l2s_linear_premises x w b n h i ->
 policy_finite (l2s_linear_word x w b n h i) /\
 Rabs (fp32_word_real (l2s_linear_word x w b n h i)-policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x) i)<=
  l2s_linear_own x w b n h i.
Proof.
 intros x w b n h i [Words [BF [Room Room2]]].
 destruct (policy_fma_chain_error _ _ h Words Room) as [CF CE].
 destruct (policy_add_relative _ _ CF BF Room2) as [VF [_ VE]].
 split;[exact VF|].
 unfold l2s_linear_word,l2s_linear_own,l2s_abs_products,policy_linear,l2s_reals,l2s_gemm_word in *.
 unfold policy_product_sum in CE;cbv beta in CE|-*.
 set (C:=policy_fma_chain (fun k=>x ((i/n)%nat*h+k)%nat) (fun k=>w ((i mod n)%nat*h+k)%nat) h) in *.
 set (Sum:=policy_sum h (fun k=>fp32_word_real (x ((i/n)%nat*h+k)%nat)*fp32_word_real (w ((i mod n)%nat*h+k)%nat))) in *.
 set (B:=fp32_word_real (b (i mod n)%nat)) in *.
 set (V:=fp32_word_real (policy_add C (b (i mod n)%nat))) in *.
 replace (V-(Sum+B)) with ((V-(fp32_word_real C+B))+(fp32_word_real C-Sum)) by ring.
 pose proof (Rabs_triang (V-(fp32_word_real C+B)) (fp32_word_real C-Sum)).
 lra.
Qed.

(** ** Rows of the packet layout *)
Definition l2s_row (y:nat->Z) n r : nat->Z := fun j=>y (r*n+j)%nat.
Definition l2s_row_sum (y:nat->Z) (m:nat->Z) n J K r : Z :=
 policy_packet_sum (fun j=>policy_shifted_exp (y (r*n+j)%nat) (m r)) J K.
Definition l2s_gamma J K := (1+fp32_u)^(J+K)-1.

(** The numerical side conditions at a row width [n = J K] and range [R]. *)
Definition l2s_side n J K R :=
 (0<n)%nat /\ n=(J*K)%nat /\ 0<=R /\ fp32_u*R<1 /\ 0<=l2s_gamma J K<1 /\
 policy_term_low R+INR n*policy_exp_floor<1 /\ policy_term_high R<=1 /\
 policy_softmax_high (policy_term_low R) (policy_term_high R) (l2s_gamma J K) policy_exp_floor n<=2 /\
 (1+fp32_u)^(J+K)*(2*INR n)<=policy_overflow.

Lemma l2s_row_close : forall y m n J K R r,l2s_side n J K R -> policy_row_max n (l2s_row y n r) (m r) R ->
 policy_row_sum_close n (l2s_row y n r) (m r) (l2s_row_sum y m n J K r) (l2s_gamma J K) /\
 policy_finite (l2s_row_sum y m n J K r).
Proof.
 intros y m n J K R r [N [Shape [R0 [Small [G [D [Ch [High Room]]]]]]]] Row.
 destruct (policy_row_facts n (l2s_row y n r) (m r) R Row Small) as [_ [_ [_ Terms]]].
 destruct Row as [_ [_ Rows]].
 destruct (policy_add_fold2_error (fun j=>policy_shifted_exp (y (r*n+j)%nat) (m r)) J K) as [F E].
 - intros j Jj;rewrite <-Shape in Jj.
   destruct (Terms j Jj) as [TF [T0 [_ Ti]]].
   destruct (Rows j Jj) as [_ [Order _]].
   assert (A1:exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))<=1).
   { rewrite <-exp_0;apply policy_exp_monotone;unfold policy_row_values;lra. }
   assert (0<=exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))) by (left;apply exp_pos).
   pose proof (policy_term_bounds_nonneg R R0 Small) as [_ H0].
   assert ((1+policy_term_high R)*exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))<=2*1)
    by (apply Rmult_le_compat;lra).
   unfold policy_row_terms,l2s_row in *;split;[exact TF|split;lra].
 - rewrite <-Shape;exact Room.
 - split;[|exact F].
   rewrite <-Shape in E;unfold policy_row_sum_close,policy_row_terms,l2s_row_sum,l2s_gamma,l2s_row;exact E.
Qed.

Theorem l2s_softmax_row : forall y m n J K R i,l2s_side n J K R -> policy_row_max n (l2s_row y n (i/n)%nat) (m (i/n)%nat) R ->
 policy_finite (policy_divide (policy_shifted_exp (y i) (m (i/n)%nat)) (l2s_row_sum y m n J K (i/n)%nat)) /\
 Rabs (fp32_word_real (policy_divide (policy_shifted_exp (y i) (m (i/n)%nat)) (l2s_row_sum y m n J K (i/n)%nat))-
   policy_softmax_rows n (l2s_reals y) i)<=
  policy_softmax_alpha (policy_term_low R) (policy_term_high R) (l2s_gamma J K) policy_exp_floor n*
   policy_softmax_rows n (l2s_reals y) i+policy_softmax_beta policy_exp_floor.
Proof.
 intros y m n J K R i Side Row.
 destruct (l2s_row_close y m n J K R (i/n)%nat Side Row) as [Close SF].
 destruct Side as [N [_ [_ [Small [G [D [_ [High _]]]]]]]].
 pose proof (policy_softmax_computed n (l2s_row y n (i/n)%nat) (m (i/n)%nat) R _ _ (i mod n)%nat (policy_mod_lt n i N) Row Small G D High
   SF Close) as [OF OE].
 assert (Index:l2s_row y n (i/n)%nat (i mod n)%nat=y i).
 { unfold l2s_row;f_equal;pose proof (Nat.div_mod_eq i n);nia. }
 rewrite Index in OF,OE;split;[exact OF|exact OE].
Qed.

Theorem l2s_lse_row : forall y m n J K R r,l2s_side n J K R -> policy_row_max n (l2s_row y n r) (m r) R ->
 Rabs (fp32_word_real (policy_log (l2s_row_sum y m n J K r))+fp32_word_real (m r))<=policy_overflow ->
 policy_finite (policy_add (policy_log (l2s_row_sum y m n J K r)) (m r)) /\
 Rabs (fp32_word_real (policy_add (policy_log (l2s_row_sum y m n J K r)) (m r))-policy_lse_rows n (l2s_reals y) r)<=
  policy_lse_own R (l2s_gamma J K) n+fp32_u*Rabs (fp32_word_real (policy_log (l2s_row_sum y m n J K r))+fp32_word_real (m r)).
Proof.
 intros y m n J K R r Side Row Room.
 destruct (l2s_row_close y m n J K R r Side Row) as [Close SF].
 destruct Side as [N [_ [_ [Small [G [D _]]]]]].
 exact (policy_lse_computed n (l2s_row y n r) (m r) R _ _ N Row Small G D SF Close Room).
Qed.

(** ** #99: [softmax (gelu (x W^T + b))] over rows of [n] *)
Definition l2_99_v x w b n h i := l2s_linear_word x w b n h i.
Definition l2_99_g x w b n h i := l2s_gelu_word (l2_99_v x w b n h i).
Definition l2_99_out x w b (m:nat->Z) n h J K i :=
 policy_divide (policy_shifted_exp (l2_99_g x w b n h i) (m (i/n)%nat)) (l2s_row_sum (l2_99_g x w b n h) m n J K (i/n)%nat).
Definition l2_99_exact x w b n h i :=
 policy_softmax_rows n (fun j=>policy_gelu_erf (policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x) j)) i.
Definition l2_99_envelope x w b n h j :=
 13/10*l2s_linear_own x w b n h j+l2s_gelu_bound (fp32_word_real (l2_99_v x w b n h j)).
Definition l2_99_bound x w b n h J K R i :=
 (exp (2*policy_row_delta n (l2_99_envelope x w b n h) (i/n)%nat)-1)*policy_softmax_rows n (l2s_reals (l2_99_g x w b n h)) i+
 (policy_softmax_alpha (policy_term_low R) (policy_term_high R) (l2s_gamma J K) policy_exp_floor n*
   policy_softmax_rows n (l2s_reals (l2_99_g x w b n h)) i+policy_softmax_beta policy_exp_floor).

Theorem l2_99_chain_error : forall x w b m n h J K R,
 l2s_side n J K R ->
 (forall i,l2s_linear_premises x w b n h i) ->
 (forall i,Rabs (fp32_word_real (l2_99_v x w b n h i))<=1024) ->
 (forall r,policy_row_max n (l2s_row (l2_99_g x w b n h) n r) (m r) R) ->
 forall i,Rabs (fp32_word_real (l2_99_out x w b m n h J K i)-l2_99_exact x w b n h i)<=l2_99_bound x w b n h J K R i.
Proof.
 intros x w b m n h J K R Side Lin Small Rows.
 assert (N:(0<n)%nat) by (destruct Side;assumption).
 set (vR:=l2s_reals (l2_99_v x w b n h)).
 set (gR:=l2s_reals (l2_99_g x w b n h)).
 set (oR:=l2s_reals (l2_99_out x w b m n h J K)).
 set (lin:=policy_linear n h (l2s_reals w) (l2s_reals b) (l2s_reals x)).
 assert (Start:policy_envelope vR lin (l2s_linear_own x w b n h)).
 { intros i;exact (proj2 (l2s_linear_bound x w b n h i (Lin i))). }
 assert (VF:forall i,policy_finite (l2_99_v x w b n h i)) by (intros i;exact (proj1 (l2s_linear_bound x w b n h i (Lin i)))).
 set (Pg:=fun i=>l2s_gelu_bound (vR i)).
 set (Bs:=fun i=>policy_softmax_alpha (policy_term_low R) (policy_term_high R) (l2s_gamma J K) policy_exp_floor n*
   policy_softmax_rows n gR i+policy_softmax_beta policy_exp_floor).
 assert (Chain:policy_chain [policy_map_stage policy_gelu_erf (13/10) Pg;policy_softmax_stage n gR Bs] vR oR).
 { apply PolicyChainStep with gR.
   - apply policy_map_stage_carries;[lra|exact policy_gelu_erf_lipschitz|].
     intros i;exact (proj2 (l2s_gelu_own _ (VF i) (Small i))).
   - apply PolicyChainStep with oR;[|apply PolicyChainEnd].
     apply policy_softmax_stage_carries;[exact N|].
     intros i;exact (proj2 (l2s_softmax_row (l2_99_g x w b n h) m n J K R i Side (Rows (i/n)%nat))). }
 intros i;exact (policy_chain_error _ _ _ Chain lin _ Start i).
Qed.

(** ** #45: [logsumexp (sigmoid (x W1^T + b1) W2^T + b2)] over rows of [n2] *)
Definition l2_45_v1 x w1 b1 n1 h1 i := l2s_linear_word x w1 b1 n1 h1 i.
Definition l2_45_s x w1 b1 n1 h1 i := l2s_sigmoid_word (l2_45_v1 x w1 b1 n1 h1 i).
Definition l2_45_v2 x w1 b1 w2 b2 n1 h1 n2 i := l2s_linear_word (l2_45_s x w1 b1 n1 h1) w2 b2 n2 n1 i.
Definition l2_45_out x w1 b1 w2 b2 (m:nat->Z) n1 h1 n2 J K r :=
 policy_add (policy_log (l2s_row_sum (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) m n2 J K r)) (m r).
Definition l2_45_exact x w1 b1 w2 b2 n1 h1 n2 r :=
 policy_lse_rows n2 (policy_linear n2 n1 (l2s_reals w2) (l2s_reals b2)
  (fun k=>policy_sigmoid (policy_linear n1 h1 (l2s_reals w1) (l2s_reals b1) (l2s_reals x) k))) r.
Definition l2_45_envelope x w1 b1 w2 b2 n1 h1 n2 i :=
 policy_sum n1 (fun k=>(1/4*l2s_linear_own x w1 b1 n1 h1 ((i/n2)%nat*n1+k)%nat+l2s_sigmoid_bound)*
   Rabs (l2s_reals w2 ((i mod n2)%nat*n1+k)%nat))+
 l2s_linear_own (l2_45_s x w1 b1 n1 h1) w2 b2 n2 n1 i.
Definition l2_45_bound x w1 b1 w2 b2 m n1 h1 n2 J K R r :=
 policy_row_delta n2 (l2_45_envelope x w1 b1 w2 b2 n1 h1 n2) r+
 (policy_lse_own R (l2s_gamma J K) n2+
  fp32_u*Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) m n2 J K r))+fp32_word_real (m r))).

Theorem l2_45_chain_error : forall x w1 b1 w2 b2 m n1 h1 n2 J K R,
 l2s_side n2 J K R ->
 (forall i,l2s_linear_premises x w1 b1 n1 h1 i) ->
 (forall i,Rabs (fp32_word_real (l2_45_v1 x w1 b1 n1 h1 i))<=16) ->
 (forall i,l2s_linear_premises (l2_45_s x w1 b1 n1 h1) w2 b2 n2 n1 i) ->
 (forall r,policy_row_max n2 (l2s_row (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) n2 r) (m r) R) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) m n2 J K r))+
   fp32_word_real (m r))<=policy_overflow) ->
 forall r,Rabs (fp32_word_real (l2_45_out x w1 b1 w2 b2 m n1 h1 n2 J K r)-l2_45_exact x w1 b1 w2 b2 n1 h1 n2 r)<=
  l2_45_bound x w1 b1 w2 b2 m n1 h1 n2 J K R r.
Proof.
 intros x w1 b1 w2 b2 m n1 h1 n2 J K R Side Lin1 Small Lin2 Rows Room.
 assert (N:(0<n2)%nat) by (destruct Side;assumption).
 set (v1R:=l2s_reals (l2_45_v1 x w1 b1 n1 h1)).
 set (sR:=l2s_reals (l2_45_s x w1 b1 n1 h1)).
 set (v2R:=l2s_reals (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2)).
 set (oR:=l2s_reals (l2_45_out x w1 b1 w2 b2 m n1 h1 n2 J K)).
 set (lin1:=policy_linear n1 h1 (l2s_reals w1) (l2s_reals b1) (l2s_reals x)).
 assert (Start:policy_envelope v1R lin1 (l2s_linear_own x w1 b1 n1 h1)).
 { intros i;exact (proj2 (l2s_linear_bound x w1 b1 n1 h1 i (Lin1 i))). }
 assert (VF:forall i,policy_finite (l2_45_v1 x w1 b1 n1 h1 i))
  by (intros i;exact (proj1 (l2s_linear_bound x w1 b1 n1 h1 i (Lin1 i)))).
 set (B2:=l2s_linear_own (l2_45_s x w1 b1 n1 h1) w2 b2 n2 n1).
 set (Bl:=fun r=>policy_lse_own R (l2s_gamma J K) n2+
  fp32_u*Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) m n2 J K r))+fp32_word_real (m r))).
 assert (Chain:policy_chain [policy_map_stage policy_sigmoid (1/4) (fun _=>l2s_sigmoid_bound);
   policy_linear_stage n2 n1 (l2s_reals w2) (l2s_reals b2) B2;policy_lse_stage n2 Bl] v1R oR).
 { apply PolicyChainStep with sR.
   - apply policy_map_stage_carries;[lra|exact policy_sigmoid_lipschitz|].
     intros i;exact (proj2 (l2s_sigmoid_own _ (VF i) (Small i))).
   - apply PolicyChainStep with v2R.
     + apply policy_linear_stage_carries.
       intros i;exact (proj2 (l2s_linear_bound _ w2 b2 n2 n1 i (Lin2 i))).
     + apply PolicyChainStep with oR;[|apply PolicyChainEnd].
       apply policy_lse_stage_carries;[exact N|].
       intros r;exact (proj2 (l2s_lse_row (l2_45_v2 x w1 b1 w2 b2 n1 h1 n2) m n2 J K R r Side (Rows r) (Room r))). }
 intros r;exact (policy_chain_error _ _ _ Chain lin1 _ Start r).
Qed.

(** ** The side conditions at the original shapes *)
Lemma l2s_div_le : forall a b c,0<b -> a<=c*b -> a/b<=c.
Proof.
 intros a b c B H;apply Rmult_le_reg_r with b;[exact B|].
 unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra.
Qed.
Lemma l2s_inr_le : forall n k:nat,(n<=k)%nat -> INR n<=IZR (Z.of_nat k).
Proof. intros n k L;rewrite <-INR_IZR_INZ;apply le_INR,L. Qed.

Lemma l2s_side_original : forall n J K,(0<n)%nat -> n=(J*K)%nat -> (J+K<=300)%nat -> (n<=8192)%nat ->
 l2s_side n J K 64.
Proof.
 intros n J K N Shape JK Nn.
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 assert (UV:fp32_u=/16777216) by exact fp32_u_value.
 assert (RV:policy_exp_relative=/1048576) by reflexivity.
 assert (FV:policy_exp_floor=/42535295865117307932921825928971026432) by exact policy_exp_floor_value.
 pose proof (l2s_inr_le _ _ JK) as I300;change (IZR (Z.of_nat 300)) with 300 in I300.
 pose proof (l2s_inr_le _ _ Nn) as I8192;change (IZR (Z.of_nat 8192)) with 8192 in I8192.
 assert (I1:1<=INR n) by (apply (le_INR 1);lia).
 assert (P300:(1+fp32_u)^(J+K)<=(1+fp32_u)^300) by (apply policy_pow_monotone;[lra|exact JK]).
 assert (G300:(1+fp32_u)^300-1<=INR 300*fp32_u/(1-INR 300*fp32_u)).
 { apply policy_gamma_bound;[lra|].
   rewrite INR_IZR_INZ;change (IZR (Z.of_nat 300)) with 300;rewrite UV;lra. }
 rewrite INR_IZR_INZ in G300;change (IZR (Z.of_nat 300)) with 300 in G300.
 replace (300*fp32_u/(1-300*fp32_u)) with (300/16776916) in G300 by (rewrite UV;field).
 pose proof (policy_pow_ge_one fp32_u (J+K) ltac:(lra)) as P1.
 assert (Gam:0<=l2s_gamma J K<=300/16776916) by (unfold l2s_gamma;lra).
 assert (TL:policy_term_low 64<=/100000) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TL0:0<=policy_term_low 64) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TH:policy_term_high 64<=/100000).
 { unfold policy_term_high;rewrite RV,UV.
   assert ((1+/1048576)/(1-/16777216*64)<=1+/100000) by (apply l2s_div_le;lra).
   lra. }
 assert (TH0:0<=policy_term_high 64) by (exact (proj2 (policy_term_bounds_nonneg 64 ltac:(lra) ltac:(rewrite UV;lra)))).
 assert (NF:INR n*policy_exp_floor<=8192*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
 rewrite FV in NF.
 unfold l2s_side;split;[exact N|split;[exact Shape|split;[lra|split;[rewrite UV;lra|split;[lra|split]]]]].
 - rewrite FV;lra.
 - split;[lra|split].
   + unfold policy_softmax_high;apply l2s_div_le.
     * apply Rmult_lt_0_compat;rewrite ?FV;lra.
     * assert (D1:9/10<=1-l2s_gamma J K) by lra.
       assert (D2:9/10<=1-policy_term_low 64-INR n*policy_exp_floor) by (rewrite FV;lra).
       assert (9/10*(9/10)<=(1-l2s_gamma J K)*(1-policy_term_low 64-INR n*policy_exp_floor))
        by (apply Rmult_le_compat;lra).
       lra.
   + apply Rle_trans with ((1+300/16776916)*(2*8192)).
     * apply Rmult_le_compat;[lra|lra|lra|lra].
     * unfold policy_overflow;lra.
Qed.

Corollary l2_99_side : l2s_side 8192 256 32 64.
Proof.
 apply l2s_side_original;[apply Nat.ltb_lt|idtac|apply Nat.leb_le|apply Nat.leb_le];vm_compute;reflexivity.
Qed.
Corollary l2_45_side : l2s_side 1024 256 4 64.
Proof.
 apply l2s_side_original;[apply Nat.ltb_lt|idtac|apply Nat.leb_le|apply Nat.leb_le];vm_compute;reflexivity.
Qed.

(** The theorems at the original shapes: #99 at [n = h = 8192] (packets [256 x 32]), #45 at [n1 = 4096],
    [h1 = 2048], [n2 = 1024] (packets [256 x 4]); the row range premise is [R = 64]. *)
Corollary l2_99_original : forall x w b m,
 (forall i,l2s_linear_premises x w b 8192 8192 i) ->
 (forall i,Rabs (fp32_word_real (l2_99_v x w b 8192 8192 i))<=1024) ->
 (forall r,policy_row_max 8192 (l2s_row (l2_99_g x w b 8192 8192) 8192 r) (m r) 64) ->
 forall i,Rabs (fp32_word_real (l2_99_out x w b m 8192 8192 256 32 i)-l2_99_exact x w b 8192 8192 i)<=
  l2_99_bound x w b 8192 8192 256 32 64 i.
Proof. intros x w b m;apply l2_99_chain_error;exact l2_99_side. Qed.
Corollary l2_45_original : forall x w1 b1 w2 b2 m,
 (forall i,l2s_linear_premises x w1 b1 4096 2048 i) ->
 (forall i,Rabs (fp32_word_real (l2_45_v1 x w1 b1 4096 2048 i))<=16) ->
 (forall i,l2s_linear_premises (l2_45_s x w1 b1 4096 2048) w2 b2 1024 4096 i) ->
 (forall r,policy_row_max 1024 (l2s_row (l2_45_v2 x w1 b1 w2 b2 4096 2048 1024) 1024 r) (m r) 64) ->
 (forall r,Rabs (fp32_word_real (policy_log (l2s_row_sum (l2_45_v2 x w1 b1 w2 b2 4096 2048 1024) m 1024 256 4 r))+
   fp32_word_real (m r))<=policy_overflow) ->
 forall r,Rabs (fp32_word_real (l2_45_out x w1 b1 w2 b2 m 4096 2048 1024 256 4 r)-l2_45_exact x w1 b1 w2 b2 4096 2048 1024 r)<=
  l2_45_bound x w1 b1 w2 b2 m 4096 2048 1024 256 4 64 r.
Proof. intros x w1 b1 w2 b2 m;apply l2_45_chain_error;exact l2_45_side. Qed.
