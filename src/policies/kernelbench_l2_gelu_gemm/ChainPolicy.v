(** * The GELU word bound and the end-to-end bound of KernelBench L2 #98 against the exact real chain (#485).

    The GELU word is the source of [kernelbench_l2_gemm/stages.emit_gelu] (L1 #26):
    [g = fl (fl (v * 1/2) * fl (1 + erf~ (fl (v * c))))], with [c] the FP32 word nearest [1/sqrt 2] and [erf~] the
    declared [fp32-erf-approx/v1] ([fp32_erf_approx_finite_accuracy]: within [2^-22 |erf| + 2^-150]).

    - [l2_gelu_word_error]: [|g - gelu x| <= 5e-7 |x| + 5e-8 x^2 + 2^-100] for every finite word [x] of magnitude at
      most [2^60]. The proof uses [|c - 1/sqrt 2| <= 2^-26], the Lipschitz constant [erf_scale <= 1.1284] of [erf]
      ([policy_lipschitz_derivative] with [erf_derivable]) and one rounding per strict operation.
    - [l2_gelu_transport]: with [policy_gelu_erf_lipschitz] (13/10) and [policy_activation_transport].
    - [l2_gemm98_error]: #98 is [max_j (gelu (mean_16 (x W^T + b)) * 2)] over [jn] pooled positions of a row; the exact
      GEMM, the window mean, the GELU, the scale and the max fold compose by the transports of PolicyTransport.v.

    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (kernelbench_l2_gemm/run.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingErfSoftware.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound FloatingErfFunction FloatingErfAccuracy FloatingSubtraction PolicySums PolicyOperations PolicyChains
 PolicyTransport
 PolicyActivations.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_sigmoid_gemm Require Import ChainPolicy.
Open Scope R_scope.

(** ** Constants *)
Definition l2_isqrt2 : Z := 1060439283.
Lemma l2_isqrt2_value : policy_finite l2_isqrt2 /\ fp32_word_real l2_isqrt2=11863283/16777216.
Proof.
 split;[split;[unfold floating_raw_valid,l2_isqrt2;cbn;lia|apply expa_constant_finite;unfold l2_isqrt2;lia]|].
 unfold l2_isqrt2;fp32_constant_value 11863283 16777216.
Qed.
Lemma l2_isqrt2_close : Rabs (11863283/16777216-/sqrt 2)<=/67108864.
Proof.
 pose proof policy_sqrt2 as [S2 Lo].
 assert (Hi:sqrt 2<=141421357/100000000).
 { destruct (Rle_dec (sqrt 2) (141421357/100000000)) as [L|G];[exact L|nra]. }
 assert (Lo':141421356/100000000<=sqrt 2).
 { destruct (Rle_dec (141421356/100000000) (sqrt 2)) as [L|G];[exact L|nra]. }
 assert (Eq:11863283/16777216-/sqrt 2=(11863283/16777216*sqrt 2-1)*/sqrt 2) by (field;lra).
 rewrite Eq,Rabs_mult,(Rabs_pos_eq (/sqrt 2)) by (left;apply Rinv_0_lt_compat;lra).
 apply Rmult_le_reg_r with (sqrt 2);[lra|].
 rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra.
 apply Rabs_le;split;nra.
Qed.

Lemma l2_erf_lipschitz : policy_lipschitz erf (11284/10000).
Proof.
 apply (policy_lipschitz_weaken _ erf_scale);[exact policy_erf_scale_upper|].
 apply (policy_lipschitz_derivative erf (fun x=>erf_scale*erf_gauss x) erf_scale erf_derivable).
 intros x;unfold erf_gauss;pose proof erf_scale_positive;pose proof (exp_pos (-(x*x))).
 assert (exp (-(x*x))<=1) by (rewrite <-exp_0;apply policy_exp_monotone;pose proof (Rle_0_sqr x);unfold Rsqr in *;lra).
 rewrite Rabs_pos_eq by nra;nra.
Qed.

(** ** The GELU word *)
Definition policy_erf_word (z:Z) : Z := match fp32_erf_approx z with Some r=>r | None=>0%Z end.
Definition l2_gelu_using (erf_word:Z->Z) (v:Z) : Z :=
 policy_multiply (policy_multiply v l2_half) (policy_add policy_one (erf_word (policy_multiply v l2_isqrt2))).
Definition l2_gelu_word := l2_gelu_using policy_erf_word.
Definition l2_gelu_own (x:R) : R := 5/10000000*Rabs x+5/100000000*(x*x)+bpow radix2 (-100).

Lemma l2_erf_word_error : forall z,policy_finite z ->
 policy_finite (policy_erf_word z) /\
 Rabs (fp32_word_real (policy_erf_word z)-erf (fp32_word_real z))<=/4194304*Rabs (erf (fp32_word_real z))+policy_tiny.
Proof.
 intros z [Valid Finite].
 destruct (fp32_erf_approx_defined z Valid) as [r [Some' _]].
 destruct (fp32_erf_approx_finite_accuracy z r Valid Finite Some') as [RF B].
 unfold policy_erf_word;rewrite Some'.
 split;[split;[exact (fp32_erf_approx_valid z r Some')|exact RF]|exact B].
Qed.

Definition l2_erf_relative (hardware:bool) : R := if hardware then /131072 else /4194304.
Definition l2_gelu_envelope (hardware:bool) (x:R) : R :=
 (if hardware then 5/1000000 else 5/10000000)*Rabs x+5/100000000*(x*x)+bpow radix2 (-100).

Theorem l2_gelu_using_error : forall hardware erf_word,
 (forall z,policy_finite z -> policy_finite (erf_word z) /\
  Rabs (fp32_word_real (erf_word z)-erf (fp32_word_real z))<=
    l2_erf_relative hardware*Rabs (erf (fp32_word_real z))+policy_tiny) ->
 forall v,policy_finite v -> Rabs (fp32_word_real v)<=bpow radix2 60 ->
 policy_finite (l2_gelu_using erf_word v) /\
 Rabs (fp32_word_real (l2_gelu_using erf_word v)-policy_gelu_erf (fp32_word_real v))<=
 l2_gelu_envelope hardware (fp32_word_real v).
Proof.
 intros hardware erf_word Erf v V Big.
 set (x:=fp32_word_real v) in *.
 set (ax:=Rabs x) in *.
 assert (Ax:0<=ax) by apply Rabs_pos.
 assert (Bp:bpow radix2 60=1152921504606846976) by reflexivity.
 rewrite Bp in Big.
 pose proof fp32_u_value as Uv.
 assert (Tiny:0<policy_tiny<=/10000000000000000000000000000000000000000) by (rewrite policy_tiny_value;lra).
 assert (Ovf:policy_overflow=170141183460469231731687303715884105728) by reflexivity.
 destruct l2_isqrt2_value as [CF CV].
 destruct l2_half_value as [HF HV].
 destruct policy_one_finite as [OF OV].
 pose proof policy_sqrt2 as [S2 S2lo].
 (* z = fl (x c) *)
 assert (Rz:Rabs (x*fp32_word_real l2_isqrt2)<=policy_overflow).
 { rewrite CV,Rabs_mult,(Rabs_pos_eq (11863283/16777216)) by lra;fold ax;rewrite Ovf;lra. }
 destruct (policy_multiply_error v l2_isqrt2 V CF Rz) as [ZF [_ Zc]];fold x in Zc.
 set (z:=fp32_word_real (policy_multiply v l2_isqrt2)) in *.
 rewrite CV in Zc;rewrite Rabs_mult,(Rabs_pos_eq (11863283/16777216)) in Zc by lra;fold ax in Zc.
 assert (Dz:Rabs (z-x/sqrt 2)<=ax*(/67108864+fp32_u*(11863283/16777216))+policy_tiny).
 { replace (z-x/sqrt 2) with ((z-x*(11863283/16777216))+x*(11863283/16777216-/sqrt 2)) by (field;lra).
   pose proof (Rabs_triang (z-x*(11863283/16777216)) (x*(11863283/16777216-/sqrt 2))).
   rewrite Rabs_mult in H.
   pose proof l2_isqrt2_close;fold ax in H.
   assert (ax*Rabs (11863283/16777216-/sqrt 2)<=ax*/67108864) by (apply Rmult_le_compat_l;lra).
   rewrite Uv in *. lra. }
 (* E = erf~ z *)
 destruct (Erf _ ZF) as [EF Ec];fold z in Ec.
 set (E:=fp32_word_real (erf_word (policy_multiply v l2_isqrt2))) in *.
 pose proof (policy_erf_abs z) as Ez.
 unfold policy_erf_slack in Ez.
 pose proof (l2_erf_lipschitz z (x/sqrt 2)) as Lz.
 assert (DE:Rabs (E-erf (x/sqrt 2))<=l2_erf_relative hardware*(1+/33554432)+policy_tiny+
   11284/10000*(ax*(/67108864+fp32_u*(11863283/16777216))+policy_tiny)).
 { pose proof (Rabs_triang (E-erf z) (erf z-erf (x/sqrt 2))).
   replace (E-erf z+(erf z-erf (x/sqrt 2))) with (E-erf (x/sqrt 2)) in H by ring.
   assert (11284/10000*Rabs (z-x/sqrt 2)<=11284/10000*(ax*(/67108864+fp32_u*(11863283/16777216))+policy_tiny))
     by (apply Rmult_le_compat_l;lra).
   destruct hardware;cbn [l2_erf_relative] in *;lra. }
 (* w = fl (1 + E) *)
 assert (Eabs:Rabs E<=2).
 { pose proof (Rabs_triang (E-erf z) (erf z)) as T;replace (E-erf z+erf z) with E in T by ring;destruct hardware;cbn [l2_erf_relative] in *;lra. }
 assert (Rw:Rabs (fp32_word_real policy_one+E)<=policy_overflow).
 { rewrite OV;pose proof (Rabs_triang 1 E);rewrite Rabs_R1 in H;rewrite Ovf;lra. }
 destruct (policy_add_relative policy_one _ OF EF Rw) as [WF [_ Wc]].
 set (w:=fp32_word_real (policy_add policy_one (erf_word (policy_multiply v l2_isqrt2)))) in *.
 rewrite OV in Wc;fold E in Wc.
 assert (Ws:Rabs (1+erf (x/sqrt 2))<=2+/33554432) by
   (pose proof (policy_erf_abs (x/sqrt 2));unfold policy_erf_slack in H;pose proof (Rabs_triang 1 (erf (x/sqrt 2)));
    rewrite Rabs_R1 in H0;lra).
 assert (DW:Rabs (w-(1+erf (x/sqrt 2)))<=l2_erf_relative hardware*(1+/33554432)+policy_tiny+
   11284/10000*(ax*(/67108864+fp32_u*(11863283/16777216))+policy_tiny)+fp32_u*3).
 { pose proof (Rabs_triang (w-(1+E)) ((1+E)-(1+erf (x/sqrt 2)))).
   replace (w-(1+E)+((1+E)-(1+erf (x/sqrt 2)))) with (w-(1+erf (x/sqrt 2))) in H by ring.
   replace ((1+E)-(1+erf (x/sqrt 2))) with (E-erf (x/sqrt 2)) in H by ring.
   pose proof (Rabs_triang 1 E);rewrite Rabs_R1 in H0.
   assert (fp32_u*Rabs (1+E)<=fp32_u*3) by (apply Rmult_le_compat_l;[rewrite Uv;lra|lra]).
   lra. }
 assert (Wabs:Rabs w<=4).
 { pose proof (Rabs_triang (w-(1+E)) (1+E)) as T;replace (w-(1+E)+(1+E)) with w in T by ring.
   pose proof (Rabs_triang 1 E) as T1;rewrite Rabs_R1 in T1.
   assert (fp32_u*Rabs (1+E)<=fp32_u*3) by (apply Rmult_le_compat_l;[rewrite Uv;lra|lra]).
   rewrite Uv in *;lra. }
 (* h = fl (x / 2) *)
 assert (Rh:Rabs (x*fp32_word_real l2_half)<=policy_overflow).
 { rewrite HV,Rabs_mult,(Rabs_pos_eq (1/2)) by lra;fold ax;rewrite Ovf;lra. }
 destruct (policy_multiply_error v l2_half V HF Rh) as [HF' [_ Hc]];fold x in Hc.
 set (h:=fp32_word_real (policy_multiply v l2_half)) in *.
 rewrite HV,Rabs_mult,(Rabs_pos_eq (1/2)) in Hc by lra;fold ax in Hc.
 assert (Habs:Rabs h<=ax*(1/2)*(1+fp32_u)+policy_tiny).
 { pose proof (Rabs_triang (h-x*(1/2)) (x*(1/2)));replace (h-x*(1/2)+x*(1/2)) with h in H by ring.
   rewrite Rabs_mult,(Rabs_pos_eq (1/2)) in H by lra;fold ax in H;lra. }
 (* g = fl (h w) *)
 assert (Rg:Rabs (h*w)<=policy_overflow).
 { rewrite Rabs_mult.
   assert (Rabs h*Rabs w<=(ax*(1/2)*(1+fp32_u)+policy_tiny)*4) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   rewrite Ovf,Uv in *;lra. }
 destruct (policy_multiply_error _ _ HF' WF Rg) as [GF [_ Gc]].
 fold h w in Gc.
 split;[exact GF|].
 unfold l2_gelu_using;fold h w.
 unfold policy_gelu_erf,l2_gelu_envelope;fold x;fold ax.
 set (D:=l2_erf_relative hardware*(1+/33554432)+policy_tiny+11284/10000*(ax*(/67108864+fp32_u*(11863283/16777216))+policy_tiny)+fp32_u*3)
  in DW.
 (* |h w - x/2 (1 + erf)| <= |h| |w - W| + |W| |h - x/2| *)
 assert (Prod:Rabs (h*w-x/2*(1+erf (x/sqrt 2)))<=
   (ax*(1/2)*(1+fp32_u)+policy_tiny)*D+(2+/33554432)*(fp32_u*(ax*(1/2))+policy_tiny)).
 { replace (h*w-x/2*(1+erf (x/sqrt 2))) with (h*(w-(1+erf (x/sqrt 2)))+(1+erf (x/sqrt 2))*(h-x*(1/2))) by field.
   pose proof (Rabs_triang (h*(w-(1+erf (x/sqrt 2)))) ((1+erf (x/sqrt 2))*(h-x*(1/2)))).
   rewrite !Rabs_mult in H.
   assert (Rabs h*Rabs (w-(1+erf (x/sqrt 2)))<=(ax*(1/2)*(1+fp32_u)+policy_tiny)*D)
     by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   assert (Rabs (1+erf (x/sqrt 2))*Rabs (h-x*(1/2))<=(2+/33554432)*(fp32_u*(ax*(1/2))+policy_tiny))
     by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   lra. }
 assert (Own:fp32_u*Rabs (h*w)<=fp32_u*((ax*(1/2)*(1+fp32_u)+policy_tiny)*4)).
 { apply Rmult_le_compat_l;[rewrite Uv;lra|rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;lra]. }
 pose proof (Rabs_triang (fp32_word_real (policy_multiply (policy_multiply v l2_half) (policy_add policy_one
   (erf_word (policy_multiply v l2_isqrt2))))-h*w) (h*w-x/2*(1+erf (x/sqrt 2)))) as Tri.
 replace (fp32_word_real (policy_multiply (policy_multiply v l2_half) (policy_add policy_one
   (erf_word (policy_multiply v l2_isqrt2))))-h*w+(h*w-x/2*(1+erf (x/sqrt 2)))) with
  (fp32_word_real (policy_multiply (policy_multiply v l2_half) (policy_add policy_one
   (erf_word (policy_multiply v l2_isqrt2))))-x/2*(1+erf (x/sqrt 2))) in Tri by ring.
 assert (B100:bpow radix2 (-100)=/1267650600228229401496703205376) by reflexivity.
 rewrite B100.
 unfold D in Prod.
 assert (Sq:Rabs x*Rabs x=x*x) by (rewrite <-Rabs_mult;apply Rabs_pos_eq;nra).
 fold ax in Sq.
 rewrite Uv in *.
 assert (Tp:policy_tiny*ax<=/10000000000000000000000000000000000000000*ax) by (destruct Tiny;apply Rmult_le_compat_r;lra).
 assert (Tt:policy_tiny*policy_tiny<=/10000000000000000000000000000000000000000*policy_tiny) by (destruct Tiny;apply Rmult_le_compat_r;lra).
 rewrite <-Sq.
 assert (0<=ax*ax) by (apply Rmult_le_pos;lra).
 destruct hardware;cbn [l2_erf_relative] in *;lra.
Qed.

Theorem l2_gelu_word_error : forall v,policy_finite v -> Rabs (fp32_word_real v)<=bpow radix2 60 ->
 policy_finite (l2_gelu_word v) /\
 Rabs (fp32_word_real (l2_gelu_word v)-policy_gelu_erf (fp32_word_real v))<=l2_gelu_own (fp32_word_real v).
Proof. exact (l2_gelu_using_error false policy_erf_word l2_erf_word_error). Qed.

Theorem l2_gelu_transport : forall v x0 e,policy_finite v -> Rabs (fp32_word_real v)<=bpow radix2 60 ->
 Rabs (fp32_word_real v-x0)<=e ->
 policy_finite (l2_gelu_word v) /\
 Rabs (fp32_word_real (l2_gelu_word v)-policy_gelu_erf x0)<=13/10*e+l2_gelu_own (fp32_word_real v).
Proof.
 intros v x0 e V Big E.
 destruct (l2_gelu_word_error v V Big) as [F Own].
 split;[exact F|].
 exact (policy_activation_transport policy_gelu_erf (13/10) _ x0 (fp32_word_real v) e _ ltac:(lra)
   policy_gelu_erf_lipschitz E Own).
Qed.

(** ** #98: max_j (gelu (mean_16 (x W^T + b)) * 2)

    [a j l] and [b j l] are the GEMM terms of lane [l] of pooled position [j] of the row, [bias j l] its bias word. *)
Definition l2_mean98 (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) j :=
 policy_divide (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l))) l2_n16.
Definition l2_g98 a b K bias j := policy_multiply (l2_gelu_word (l2_mean98 a b K bias j)) l2_two.
Definition l2_out98 a b K bias jn := l2_max_fold_word jn (l2_g98 a b K bias).
Definition l2_mean98_exact (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) j :=
 policy_sum 16 (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l))/16.
Definition l2_out98_exact a b K bias jn := policy_max_fold jn (fun j=>policy_gelu_erf (l2_mean98_exact a b K bias j)*2).
Definition l2_mean98_envelope (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) (j:nat) (e1:R) : R :=
 l2_fold_envelope 16 (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l)) e1/16+
 fp32_u*Rabs (fp32_word_real (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l)))/16)+policy_tiny.
Definition l2_g98_envelope (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) (j:nat) (e1:R) : R :=
 2*(13/10*l2_mean98_envelope a b K bias j e1+l2_gelu_own (fp32_word_real (l2_mean98 a b K bias j)))+
 fp32_u*Rabs (fp32_word_real (l2_gelu_word (l2_mean98 a b K bias j))*2)+policy_tiny.

Theorem l2_gemm98_error : forall (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) jn (e1:nat->R) e,
 (forall j l t,(t<K)%nat -> policy_finite (a j l t) /\ policy_finite (b j l t)) -> (forall j l,policy_finite (bias j l)) ->
 (forall j l,l2_linear_room (a j l) (b j l) K (bias j l)) ->
 (forall j,0<=e1 j /\ l2_fold_room 16 (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l)) (e1 j) /\
   Rabs (fp32_word_real (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l)))/16)<=policy_overflow /\
   Rabs (fp32_word_real (l2_mean98 a b K bias j))<=bpow radix2 60 /\
   Rabs (fp32_word_real (l2_gelu_word (l2_mean98 a b K bias j))*2)<=policy_overflow /\
   forall l,(l<16)%nat -> l2_linear_envelope (a j l) (b j l) K (bias j l)<=e1 j) ->
 (forall j,(j<=jn)%nat -> l2_g98_envelope a b K bias j (e1 j)<=e) ->
 policy_finite (l2_out98 a b K bias jn) /\
 Rabs (fp32_word_real (l2_out98 a b K bias jn)-l2_out98_exact a b K bias jn)<=e.
Proof.
 intros a b K bias jn e1 e Words B Room E1 Common.
 destruct l2_n16_value as [NF NV].
 destruct l2_two_value as [TF TV].
 assert (G:forall j,policy_finite (l2_g98 a b K bias j) /\
   Rabs (fp32_word_real (l2_g98 a b K bias j)-policy_gelu_erf (l2_mean98_exact a b K bias j)*2)<=
    l2_g98_envelope a b K bias j (e1 j)).
 { intros j;destruct (E1 j) as [Pos [R [R16 [Big [R2 Lanes]]]]].
   assert (LW:forall l,(l<16)%nat -> policy_finite (l2_linear (a j l) (b j l) K (bias j l)) /\
     Rabs (fp32_word_real (l2_linear (a j l) (b j l) K (bias j l))-l2_linear_exact (a j l) (b j l) K (bias j l))<=e1 j).
   { intros l L;destruct (l2_linear_error (a j l) (b j l) K (bias j l) (fun t T=>Words j l t T) (B j l) (Room j l))
       as [F Close];split;[exact F|pose proof (Lanes l L);lra]. }
   assert (R16':Rabs (fp32_word_real (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l)))/
     fp32_word_real l2_n16)<=policy_overflow) by (rewrite NV;exact R16).
   destruct (l2_window_mean (fun l=>l2_linear (a j l) (b j l) K (bias j l))
     (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l)) 16 l2_n16 (e1 j) Pos R NF ltac:(rewrite NV;lra) LW R16')
    as [MF M].
   rewrite NV,(Rabs_pos_eq 16) in M by lra.
   assert (Ew:policy_divide (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l))) l2_n16=
     l2_mean98 a b K bias j) by (unfold l2_mean98;reflexivity).
   assert (Ex:policy_sum 16 (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l))/16=l2_mean98_exact a b K bias j)
     by (unfold l2_mean98_exact;reflexivity).
   assert (Ee:l2_fold_envelope 16 (fun l=>l2_linear_exact (a j l) (b j l) K (bias j l)) (e1 j)/16+
     fp32_u*Rabs (fp32_word_real (l2_add_fold 16 (fun l=>l2_linear (a j l) (b j l) K (bias j l)))/16)+policy_tiny=
     l2_mean98_envelope a b K bias j (e1 j)) by (unfold l2_mean98_envelope;reflexivity).
   rewrite Ew in MF;rewrite Ew,Ex,Ee in M.
   destruct (l2_gelu_transport (l2_mean98 a b K bias j) (l2_mean98_exact a b K bias j)
     (l2_mean98_envelope a b K bias j (e1 j)) MF Big M) as [GF Gc].
   destruct (policy_transport_scale (l2_gelu_word (l2_mean98 a b K bias j)) l2_two
     (policy_gelu_erf (l2_mean98_exact a b K bias j)) _ GF TF ltac:(rewrite TV;exact R2) Gc) as [OF O].
   rewrite TV,(Rabs_pos_eq 2) in O by lra.
   split;[exact OF|unfold l2_g98,l2_g98_envelope;exact O]. }
 destruct (l2_max_fold_word_real jn (l2_g98 a b K bias) ltac:(intros j _;exact (proj1 (G j)))) as [F V].
 split;[exact F|unfold l2_out98,l2_out98_exact;rewrite V].
 apply policy_transport_max_fold;intros j J.
 pose proof (proj2 (G j));pose proof (Common j J);lra.
Qed.

(** ** #51: gelu (mean (x W^T + b - s)) + x *)
Definition l2_n8192 : Z := 1174405120.
Lemma l2_n8192_value : policy_finite l2_n8192 /\ fp32_word_real l2_n8192=8192.
Proof.
 split;[split;[unfold floating_raw_valid,l2_n8192;cbn;lia|apply expa_constant_finite;unfold l2_n8192;lia]|].
 unfold l2_n8192;fp32_constant_value 8388608 1024.
Qed.

(** The difference of two words rounds once (the subtraction instance of [policy_add_relative]). *)
Lemma l2_subtract_relative : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x-fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_subtract x y) /\
 Rabs (fp32_word_real (policy_subtract x y)-(fp32_word_real x-fp32_word_real y))<=
  fp32_u*Rabs (fp32_word_real x-fp32_word_real y).
Proof.
 intros x y X Y Bound;unfold policy_subtract.
 pose proof (policy_binary_some ComputeSubtract x y X Y) as Computed.
 destruct (compute_subtract_finite_rounded Binary32 NearestEven x y _ (proj2 X) (proj2 Y)
   (fp32_below_overflow _ Bound) Computed) as [Value [Finite _]].
 change (fp32_word_real (policy_binary ComputeSubtract x y)=fp32_round (fp32_word_real x-fp32_word_real y)) in Value.
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 rewrite Value;replace (fp32_word_real x-fp32_word_real y) with (fp32_word_real x+-fp32_word_real y) by ring.
 apply policy_round_sum_relative;[apply policy_word_format|apply generic_format_opp,policy_word_format].
Qed.
Lemma l2_transport_subtract_word : forall x c x0 e,policy_finite x -> policy_finite c ->
 Rabs (fp32_word_real x-fp32_word_real c)<=policy_overflow -> Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (policy_subtract x c) /\
 Rabs (fp32_word_real (policy_subtract x c)-(x0-fp32_word_real c))<=e+fp32_u*Rabs (fp32_word_real x-fp32_word_real c).
Proof.
 intros x c x0 e X C Bound E.
 destruct (l2_subtract_relative x c X C Bound) as [F R].
 split;[exact F|].
 pose proof (Rabs_triang (fp32_word_real (policy_subtract x c)-(fp32_word_real x-fp32_word_real c))
   ((fp32_word_real x-fp32_word_real c)-(x0-fp32_word_real c))) as T.
 replace ((fp32_word_real x-fp32_word_real c)-(x0-fp32_word_real c)) with (fp32_word_real x-x0) in T by ring.
 replace (fp32_word_real (policy_subtract x c)-(fp32_word_real x-fp32_word_real c)+(fp32_word_real x-x0)) with
  (fp32_word_real (policy_subtract x c)-(x0-fp32_word_real c)) in T by ring.
 lra.
Qed.

(** [a j k], [b j k], [bias j k] and [s j k] are the GEMM terms, bias and subtrahend words of the [k]-th element of
    packet [j] of the row; [xw] is the residual input word of the output. *)
Definition l2_v51 (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) j k :=
 policy_subtract (l2_linear (a j k) (b j k) K (bias j k)) (s j k).
Definition l2_t51 (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn :=
 l2_add_fold jn (fun j=>l2_add_fold kn (l2_v51 a b K bias s j)).
Definition l2_m51 (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn :=
 policy_divide (l2_t51 a b K bias s kn jn) l2_n8192.
Definition l2_g51 (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn := l2_gelu_word (l2_m51 a b K bias s kn jn).
Definition l2_out51 (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn (xw:Z) :=
 policy_add xw (l2_g51 a b K bias s kn jn).
Definition l2_v51_exact (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) j k :=
 l2_linear_exact (a j k) (b j k) K (bias j k)-fp32_word_real (s j k).
Definition l2_p51_exact (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn j := policy_sum kn (l2_v51_exact a b K bias s j).
Definition l2_t51_exact (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn :=
 policy_sum jn (l2_p51_exact a b K bias s kn).
Definition l2_m51_exact (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn := l2_t51_exact a b K bias s kn jn/8192.
Definition l2_out51_exact (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn (xw:Z) :=
 fp32_word_real xw+policy_gelu_erf (l2_m51_exact a b K bias s kn jn).
Definition l2_v51_envelope (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) j k : R :=
 l2_linear_envelope (a j k) (b j k) K (bias j k)+
 fp32_u*Rabs (fp32_word_real (l2_linear (a j k) (b j k) K (bias j k))-fp32_word_real (s j k)).
Definition l2_m51_envelope (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn (e2:R) : R :=
 l2_fold_envelope jn (l2_p51_exact a b K bias s kn) e2/8192+
 fp32_u*Rabs (fp32_word_real (l2_t51 a b K bias s kn jn)/8192)+policy_tiny.
Definition l2_out51_envelope (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn (e2:R) (xw:Z) : R :=
 13/10*l2_m51_envelope a b K bias s kn jn e2+l2_gelu_own (fp32_word_real (l2_m51 a b K bias s kn jn))+
 fp32_u*Rabs (fp32_word_real xw+fp32_word_real (l2_g51 a b K bias s kn jn)).

Theorem l2_gemm51_error : forall (a b:nat->nat->nat->Z) K (bias s:nat->nat->Z) kn jn (e1:nat->R) e2 (xw:Z),
 (forall j k t,(t<K)%nat -> policy_finite (a j k t) /\ policy_finite (b j k t)) ->
 (forall j k,policy_finite (bias j k) /\ policy_finite (s j k)) -> policy_finite xw ->
 (forall j k,l2_linear_room (a j k) (b j k) K (bias j k) /\
   Rabs (fp32_word_real (l2_linear (a j k) (b j k) K (bias j k))-fp32_word_real (s j k))<=policy_overflow) ->
 (forall j,0<=e1 j /\ l2_fold_room kn (l2_v51_exact a b K bias s j) (e1 j) /\
   forall k,(k<kn)%nat -> l2_v51_envelope a b K bias s j k<=e1 j) ->
 0<=e2 -> l2_fold_room jn (l2_p51_exact a b K bias s kn) e2 ->
 (forall j,(j<jn)%nat -> l2_fold_envelope kn (l2_v51_exact a b K bias s j) (e1 j)<=e2) ->
 Rabs (fp32_word_real (l2_t51 a b K bias s kn jn)/8192)<=policy_overflow ->
 Rabs (fp32_word_real (l2_m51 a b K bias s kn jn))<=bpow radix2 60 ->
 Rabs (fp32_word_real xw+fp32_word_real (l2_g51 a b K bias s kn jn))<=policy_overflow ->
 policy_finite (l2_out51 a b K bias s kn jn xw) /\
 Rabs (fp32_word_real (l2_out51 a b K bias s kn jn xw)-l2_out51_exact a b K bias s kn jn xw)<=
  l2_out51_envelope a b K bias s kn jn e2 xw.
Proof.
 intros a b K bias s kn jn e1 e2 xw Words P X Room E1 E2pos E2room E2 R1 Big R3.
 destruct l2_n8192_value as [NF NV].
 assert (V:forall j k,policy_finite (l2_v51 a b K bias s j k) /\
   Rabs (fp32_word_real (l2_v51 a b K bias s j k)-l2_v51_exact a b K bias s j k)<=l2_v51_envelope a b K bias s j k).
 { intros j k;destruct (Room j k) as [RL RS];destruct (P j k) as [B S].
   destruct (l2_linear_error (a j k) (b j k) K (bias j k) (fun t T=>Words j k t T) B RL) as [LF L].
   exact (l2_transport_subtract_word _ (s j k) _ _ LF S RS L). }
 assert (Pt:forall j,policy_finite (l2_add_fold kn (l2_v51 a b K bias s j)) /\
   Rabs (fp32_word_real (l2_add_fold kn (l2_v51 a b K bias s j))-l2_p51_exact a b K bias s kn j)<=
    l2_fold_envelope kn (l2_v51_exact a b K bias s j) (e1 j)).
 { intros j;destruct (E1 j) as [Pos [R Common]].
   apply (policy_transport_sum (l2_v51 a b K bias s j) (l2_v51_exact a b K bias s j) (e1 j) kn Pos
     (fun k _=>proj1 (V j k)));[|exact R].
   intros k Kk;pose proof (proj2 (V j k));pose proof (Common k Kk);lra. }
 assert (T:policy_finite (l2_t51 a b K bias s kn jn) /\
   Rabs (fp32_word_real (l2_t51 a b K bias s kn jn)-l2_t51_exact a b K bias s kn jn)<=
    l2_fold_envelope jn (l2_p51_exact a b K bias s kn) e2).
 { unfold l2_t51,l2_t51_exact.
   apply (policy_transport_sum (fun j=>l2_add_fold kn (l2_v51 a b K bias s j)) (l2_p51_exact a b K bias s kn) e2 jn
     E2pos (fun j _=>proj1 (Pt j)));[|exact E2room].
   intros j J;pose proof (proj2 (Pt j));pose proof (E2 j J);lra. }
 destruct T as [TF Tc].
 assert (M:policy_finite (l2_m51 a b K bias s kn jn) /\
   Rabs (fp32_word_real (l2_m51 a b K bias s kn jn)-l2_m51_exact a b K bias s kn jn)<=
    l2_m51_envelope a b K bias s kn jn e2).
 { unfold l2_m51,l2_m51_exact,l2_m51_envelope.
   destruct (policy_transport_divide _ l2_n8192 _ _ TF NF ltac:(rewrite NV;lra) ltac:(rewrite NV;exact R1) Tc)
    as [MF Mc].
   rewrite NV,(Rabs_pos_eq 8192) in Mc by lra.
   split;[exact MF|exact Mc]. }
 destruct M as [MF Mc].
 destruct (l2_gelu_transport (l2_m51 a b K bias s kn jn) (l2_m51_exact a b K bias s kn jn)
   (l2_m51_envelope a b K bias s kn jn e2) MF Big Mc) as [GF G].
 assert (Xc:Rabs (fp32_word_real xw-fp32_word_real xw)<=0) by (rewrite Rminus_diag,Rabs_R0;lra).
 destruct (policy_transport_add xw (l2_g51 a b K bias s kn jn) (fp32_word_real xw)
   (policy_gelu_erf (l2_m51_exact a b K bias s kn jn)) 0 _ X GF R3 Xc G) as [OF O].
 split;[exact OF|unfold l2_out51,l2_out51_exact,l2_out51_envelope;lra].
Qed.
