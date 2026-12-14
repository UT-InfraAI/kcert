(** * The end-to-end bound of KernelBench L2 #65 against the exact real chain (#485).

    The pipeline (workload.py) computes, for image [b]:
    - stage 1 (exact FP32 conv): every conv word is the ordered FMA chain from [+0] of its [K = 72] terms
      ([policy_fma_chain], bounded by [policy_fma_chain_error]);
    - stage 2 (pool): per channel [c] and pooled position [(h, w)], the FP32 sum from [+0] of the 16 lane words
      [add conv b0], [/ 16], then the stable sigmoid word [l2_sigmoid_word]: with [e = exp(-|t|)] by the declared
      [fp32-exp-approx/v1] exponential, [e / (1 + e)] for [t < 0] and [1 / (1 + e)] otherwise;
    - stages 3-5: the FP32 sums from [+0] over the 64 channels, the 95 pooled rows and the 95 pooled columns.

    The exact real chain is [sum_w sum_h sum_c sigmoid ((sum_l (conv + b0 c)) / 16)].

    - [l2_sigmoid_word_error]: the sigmoid word is within [2.3e-6] of [policy_sigmoid] of its input word, from
      [policy_exp_nonpositive] (the declared exponential's bound at a nonpositive argument) and one rounding per
      strict operation; the negation [t * -1] is exact ([l2_negate_exact]).
    - [l2_sigmoid_transport]: with [policy_sigmoid_lipschitz] (1/4) and [policy_activation_transport]
      (PolicyActivations.v), an input within [e] of [x0] gives a word within [e / 4 + 2.3e-6] of [sigmoid x0].
    - [l2_conv65_chain_error]: the transports of PolicyTransport.v ([policy_transport_add_word],
      [policy_transport_sum], [policy_transport_divide]) compose the whole chain for any common envelopes
      [e1] (per window), [e2] (per position, over its channels), [e3] (per column, over its rows) and [e4]
      (over the columns); the certificate (experiment.py) takes the maxima.

    The premises are the library's no-overflow premises [|.| <= 2^127] and the finiteness of the caller words.
    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (experiment.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound FloatingErfAccuracy PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
Open Scope R_scope.

(** ** Constants *)
Definition l2_minus_one : Z := 3212836864.
Lemma l2_minus_one_value : policy_finite l2_minus_one /\ fp32_word_real l2_minus_one= -1.
Proof.
 split;[split;[unfold floating_raw_valid,l2_minus_one;cbn;lia|apply expa_negative_constant_finite;unfold l2_minus_one;lia]|].
 exact erfa_minus_one_value.
Qed.
Definition l2_n16 : Z := 1098907648.
Lemma l2_n16_value : policy_finite l2_n16 /\ fp32_word_real l2_n16=16.
Proof.
 split;[split;[unfold floating_raw_valid,l2_n16;cbn;lia|apply expa_constant_finite;unfold l2_n16;lia]|].
 unfold l2_n16;fp32_constant_value 8388608 524288.
Qed.

Lemma l2_negate_exact : forall x,policy_finite x -> Rabs (fp32_word_real x)<=policy_overflow ->
 policy_finite (policy_multiply x l2_minus_one) /\ fp32_word_real (policy_multiply x l2_minus_one)= -fp32_word_real x.
Proof.
 intros x X Room;destruct l2_minus_one_value as [MF MV].
 assert (R:Rabs (fp32_word_real x*fp32_word_real l2_minus_one)<=policy_overflow).
 { rewrite MV;replace (fp32_word_real x* -1) with (-fp32_word_real x) by ring;rewrite Rabs_Ropp;exact Room. }
 destruct (policy_multiply_error x l2_minus_one X MF R) as [F [V _]].
 split;[exact F|rewrite V,MV].
 replace (fp32_word_real x* -1) with (-fp32_word_real x) by ring.
 apply policy_round_format,generic_format_opp,policy_word_format.
Qed.

(** ** The stable sigmoid word *)
Definition l2_sigmoid_word (x:Z) : Z :=
 if Rlt_dec (fp32_word_real x) 0 then policy_divide (policy_exp x) (policy_add policy_one (policy_exp x))
 else policy_divide policy_one (policy_add policy_one (policy_exp (policy_multiply x l2_minus_one))).
Definition l2_sigmoid_own : R := 23/10000000.

(** At a nonpositive argument [t]: [n / (1 + e)] with [n = e] or [n = 1] is within [l2_sigmoid_own] of the exact
    [n* / (1 + exp t)]. *)
Lemma l2_sigmoid_core : forall t (negative:bool),policy_finite t -> fp32_word_real t<=0 ->
 policy_finite (policy_divide (if negative then policy_exp t else policy_one) (policy_add policy_one (policy_exp t))) /\
 Rabs (fp32_word_real (policy_divide (if negative then policy_exp t else policy_one) (policy_add policy_one (policy_exp t)))-
   (if negative then exp (fp32_word_real t) else 1)/(1+exp (fp32_word_real t)))<=l2_sigmoid_own.
Proof.
 intros t negative T Nonpositive.
 destruct (policy_exp_nonpositive t T Nonpositive) as [EF [E0 [El Eu]]].
 destruct policy_one_finite as [OF OV].
 set (E:=fp32_word_real (policy_exp t)) in *.
 set (et:=exp (fp32_word_real t)) in *.
 assert (Et:0<et<=1).
 { split;[apply exp_pos|unfold et;rewrite <-exp_0;apply policy_exp_monotone;exact Nonpositive]. }
 assert (Rho:policy_exp_relative=/1048576) by reflexivity.
 assert (Floor:policy_exp_floor=/42535295865117307932921825928971026432) by exact policy_exp_floor_value.
 pose proof fp32_u_value as Uv.
 assert (Ovf:policy_overflow=170141183460469231731687303715884105728) by reflexivity.
 assert (Eclose:Rabs (E-et)<=/1048576+/42535295865117307932921825928971026432).
 { apply Rabs_le;rewrite Rho,Floor in *;lra. }
 assert (Room:Rabs (fp32_word_real policy_one+E)<=policy_overflow).
 { rewrite OV,Rabs_pos_eq by lra;rewrite Ovf,Rho in *;lra. }
 destruct (policy_add_relative policy_one (policy_exp t) OF EF Room) as [DF [_ Dclose]].
 set (D:=fp32_word_real (policy_add policy_one (policy_exp t))) in *.
 fold E in Dclose;rewrite OV,(Rabs_pos_eq (1+E)) in Dclose by lra.
 assert (Dlow:1-fp32_u<=D) by (apply Rabs_le_inv in Dclose;rewrite Uv in *;lra).
 set (n:=if negative then policy_exp t else policy_one).
 assert (NF:policy_finite n) by (unfold n;destruct negative;assumption).
 set (nr:=fp32_word_real n).
 set (ns:=if negative then et else 1).
 assert (Nclose:Rabs (nr-ns)<=/1048576+/42535295865117307932921825928971026432 /\ 0<=ns<=1 /\ 0<=nr<=2).
 { assert (Eup:E<=2) by (rewrite Rho in Eu;lra).
   unfold nr,ns,n;destruct negative.
   - fold E;split;[exact Eclose|split;lra].
   - rewrite OV,Rminus_diag,Rabs_R0;split;[pose proof (Rinv_0_lt_compat 1048576);
       pose proof (Rinv_0_lt_compat 42535295865117307932921825928971026432);lra|split;lra]. }
 destruct Nclose as [Nclose [Ns Nr]].
 assert (Dpos:0<D) by (rewrite Uv in Dlow;lra).
 assert (Qroom:Rabs (nr/D)<=policy_overflow).
 { rewrite Rabs_pos_eq by (apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
   apply Rle_trans with (2*/(1-fp32_u)).
   - unfold Rdiv;apply Rmult_le_compat;[lra|left;apply Rinv_0_lt_compat;lra|lra|apply Rinv_le_contravar;rewrite Uv in *;lra].
   - rewrite Uv,Ovf;apply Rle_trans with 3;[|lra].
     apply Rmult_le_reg_r with (1-/16777216);[lra|rewrite Rmult_assoc,Rinv_l by lra;lra]. }
 destruct (policy_divide_error n (policy_add policy_one (policy_exp t)) NF DF ltac:(fold D;lra) Qroom)
  as [SF [_ Sclose]].
 split;[exact SF|].
 fold nr D in Sclose;fold n.
 change (if negative then exp (fp32_word_real t) else 1) with ns.
 (* |nr / D - ns / (1 + et)| *)
 set (w:=ns/(1+et)).
 assert (W:0<=w<=1).
 { unfold w;split;[apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|].
   apply Rmult_le_reg_r with (1+et);[lra|unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra]. }
 assert (Split:nr/D-ns/(1+et)=((nr-ns)+w*(1+et-D))*/D) by (unfold w;field;split;lra).
 assert (Num:Rabs ((nr-ns)+w*(1+et-D))<=2*(/1048576+/42535295865117307932921825928971026432)+fp32_u*3).
 { assert (Wx:Rabs (w*(1+et-D))<=Rabs (1+et-D)).
   { rewrite Rabs_mult,(Rabs_pos_eq w) by lra;rewrite <-(Rmult_1_l (Rabs (1+et-D))) at 2;
     apply Rmult_le_compat_r;[apply Rabs_pos|lra]. }
   pose proof (Rabs_triang (nr-ns) (w*(1+et-D))).
   assert (Dx:Rabs (1+et-D)<=Rabs (E-et)+fp32_u*(1+E)).
   { replace (1+et-D) with (-(E-et)+((1+E)-D)) by ring;
     pose proof (Rabs_triang (-(E-et)) ((1+E)-D));rewrite Rabs_Ropp in *;
     rewrite Rabs_minus_sym in Dclose;lra. }
   assert (Eup:E<=2) by (rewrite Rho in Eu;lra).
   rewrite Uv in *;lra. }
 assert (InvD:0</D<=/(1-fp32_u)) by (split;[apply Rinv_0_lt_compat;lra|apply Rinv_le_contravar;rewrite Uv in *;lra]).
 assert (Quot:Rabs (nr/D-ns/(1+et))<=(2*(/1048576+/42535295865117307932921825928971026432)+fp32_u*3)*/(1-fp32_u)).
 { rewrite Split,Rabs_mult,(Rabs_pos_eq (/D)) by lra.
   apply Rmult_le_compat;[apply Rabs_pos|lra|exact Num|lra]. }
 assert (Own:Rabs (nr/D)<=2*/(1-fp32_u)).
 { rewrite Rabs_pos_eq by (apply Rmult_le_pos;[lra|lra]);unfold Rdiv;apply Rmult_le_compat;lra. }
 pose proof (Rabs_triang (fp32_word_real (policy_divide n (policy_add policy_one (policy_exp t)))-nr/D) (nr/D-ns/(1+et)))
  as Tri.
 replace (fp32_word_real (policy_divide n (policy_add policy_one (policy_exp t)))-nr/D+(nr/D-ns/(1+et))) with
  (fp32_word_real (policy_divide n (policy_add policy_one (policy_exp t)))-ns/(1+et)) in Tri by ring.
 assert (Tiny:policy_tiny<=/10000000000) by (rewrite policy_tiny_value;lra).
 unfold l2_sigmoid_own.
 assert (Inv:/(1-fp32_u)<=1+/8000000) by (rewrite Uv;apply Rmult_le_reg_r with (1-/16777216);
   [lra|rewrite Rinv_l by lra;lra]).
 assert (Quot':Rabs (nr/D-ns/(1+et))<=(2*(/1048576+/42535295865117307932921825928971026432)+fp32_u*3)*(1+/8000000)).
 { eapply Rle_trans;[exact Quot|apply Rmult_le_compat_l;[rewrite Uv;lra|exact Inv]]. }
 assert (Own':Rabs (nr/D)<=2*(1+/8000000)) by (eapply Rle_trans;[exact Own|lra]).
 fold w in Tri,Quot';rewrite Uv in *;lra.
Qed.

Theorem l2_sigmoid_word_error : forall x,policy_finite x -> Rabs (fp32_word_real x)<=policy_overflow ->
 policy_finite (l2_sigmoid_word x) /\
 Rabs (fp32_word_real (l2_sigmoid_word x)-policy_sigmoid (fp32_word_real x))<=l2_sigmoid_own.
Proof.
 intros x X Room;unfold l2_sigmoid_word;destruct (Rlt_dec (fp32_word_real x) 0) as [N|P].
 - destruct (l2_sigmoid_core x true X ltac:(lra)) as [F B];split;[exact F|].
   replace (policy_sigmoid (fp32_word_real x)) with (exp (fp32_word_real x)/(1+exp (fp32_word_real x)));[exact B|].
   unfold policy_sigmoid;rewrite exp_Ropp;pose proof (exp_pos (fp32_word_real x));field;split;lra.
 - destruct (l2_negate_exact x X Room) as [TF TV].
   destruct (l2_sigmoid_core (policy_multiply x l2_minus_one) false TF ltac:(rewrite TV;lra)) as [F B].
   split;[exact F|].
   rewrite TV in B;replace (policy_sigmoid (fp32_word_real x)) with (1/(1+exp (-fp32_word_real x)));[exact B|].
   unfold policy_sigmoid;field;pose proof (exp_pos (-fp32_word_real x));lra.
Qed.

Theorem l2_sigmoid_transport : forall x x0 e,policy_finite x -> Rabs (fp32_word_real x)<=policy_overflow ->
 Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (l2_sigmoid_word x) /\
 Rabs (fp32_word_real (l2_sigmoid_word x)-policy_sigmoid x0)<=e/4+l2_sigmoid_own.
Proof.
 intros x x0 e X Room E.
 destruct (l2_sigmoid_word_error x X Room) as [F Own].
 split;[exact F|].
 pose proof (policy_activation_transport policy_sigmoid (1/4) _ x0 (fp32_word_real x) e l2_sigmoid_own
   ltac:(lra) policy_sigmoid_lipschitz E Own);lra.
Qed.

(** A window mean: the FP32 sum from [+0] of [n] perturbed words, divided by an exact nonzero word. *)
Lemma l2_window_mean : forall (lane:nat->Z) (y:nat->R) (n:nat) (d:Z) e,0<=e -> l2_fold_room n y e ->
 policy_finite d -> fp32_word_real d<>0 ->
 (forall l,(l<n)%nat -> policy_finite (lane l) /\ Rabs (fp32_word_real (lane l)-y l)<=e) ->
 Rabs (fp32_word_real (l2_add_fold n lane)/fp32_word_real d)<=policy_overflow ->
 policy_finite (policy_divide (l2_add_fold n lane) d) /\
 Rabs (fp32_word_real (policy_divide (l2_add_fold n lane) d)-policy_sum n y/fp32_word_real d)<=
  l2_fold_envelope n y e/Rabs (fp32_word_real d)+fp32_u*Rabs (fp32_word_real (l2_add_fold n lane)/fp32_word_real d)+
  policy_tiny.
Proof.
 intros lane y n d e Pos Room D Nonzero Lanes R.
 destruct (policy_transport_sum lane y e n Pos (fun l L=>proj1 (Lanes l L)) (fun l L=>proj2 (Lanes l L)) Room)
  as [WF Window].
 exact (policy_transport_divide _ d _ _ WF D Nonzero R Window).
Qed.

(** ** The whole chain for one image

    [a c h w l] and [b c h w l] are the term weights and inputs of the conv output of lane [l] of the window at pooled
    position [(h, w)] of channel [c]; [K] is the term count, [cn], [hn] and [wn] the channel, pooled-row and
    pooled-column counts. *)
Definition l2_lane65 (a b:nat->nat->nat->nat->nat->Z) (b0:nat->Z) K c h w l :=
 policy_add (policy_fma_chain (a c h w l) (b c h w l) K) (b0 c).
Definition l2_avg65 a b b0 K c h w := policy_divide (l2_add_fold 16 (l2_lane65 a b b0 K c h w)) l2_n16.
Definition l2_s65 a b b0 K c h w := l2_sigmoid_word (l2_avg65 a b b0 K c h w).
Definition l2_q65 a b b0 K cn h w := l2_add_fold cn (fun c=>l2_s65 a b b0 K c h w).
Definition l2_h65 a b b0 K cn hn w := l2_add_fold hn (fun h=>l2_q65 a b b0 K cn h w).
Definition l2_out65 a b b0 K cn hn wn := l2_add_fold wn (l2_h65 a b b0 K cn hn).

Definition l2_lane65_exact (a b:nat->nat->nat->nat->nat->Z) (b0:nat->Z) K c h w l :=
 policy_product_sum (a c h w l) (b c h w l) K+fp32_word_real (b0 c).
Definition l2_avg65_exact a b b0 K c h w := policy_sum 16 (l2_lane65_exact a b b0 K c h w)/16.
Definition l2_s65_exact a b b0 K c h w := policy_sigmoid (l2_avg65_exact a b b0 K c h w).
Definition l2_q65_exact a b b0 K cn h w := policy_sum cn (fun c=>l2_s65_exact a b b0 K c h w).
Definition l2_h65_exact a b b0 K cn hn w := policy_sum hn (fun h=>l2_q65_exact a b b0 K cn h w).
Definition l2_out65_exact a b b0 K cn hn wn := policy_sum wn (l2_h65_exact a b b0 K cn hn).

Definition l2_lane65_envelope (a b:nat->Z) K (b0:Z) : R :=
 l2_conv_envelope8 a b K+fp32_u*Rabs (fp32_word_real (policy_fma_chain a b K)+fp32_word_real b0).
(** The envelope of the sigmoid input: the window sum, its division by 16. *)
Definition l2_avg65_envelope a b b0 K c h w e1 : R :=
 l2_fold_envelope 16 (l2_lane65_exact a b b0 K c h w) e1/16+
 fp32_u*Rabs (fp32_word_real (l2_add_fold 16 (l2_lane65 a b b0 K c h w))/16)+policy_tiny.

Theorem l2_conv65_chain_error : forall (a b:nat->nat->nat->nat->nat->Z) (b0:nat->Z) (K cn hn wn:nat)
 (e1:nat->nat->nat->R) (e2:nat->nat->R) (e3:nat->R) (e4:R),
 (forall c h w l k,(k<K)%nat -> policy_finite (a c h w l k) /\ policy_finite (b c h w l k)) ->
 (forall c,policy_finite (b0 c)) ->
 (forall c h w l,l2_conv_room8 (a c h w l) (b c h w l) K /\
   Rabs (fp32_word_real (policy_fma_chain (a c h w l) (b c h w l) K)+fp32_word_real (b0 c))<=policy_overflow) ->
 (forall c h w,0<=e1 c h w /\ l2_fold_room 16 (l2_lane65_exact a b b0 K c h w) (e1 c h w) /\
   Rabs (fp32_word_real (l2_add_fold 16 (l2_lane65 a b b0 K c h w))/16)<=policy_overflow /\
   Rabs (fp32_word_real (l2_avg65 a b b0 K c h w))<=policy_overflow /\
   forall l,(l<16)%nat -> l2_lane65_envelope (a c h w l) (b c h w l) K (b0 c)<=e1 c h w) ->
 (forall h w,0<=e2 h w /\ l2_fold_room cn (fun c=>l2_s65_exact a b b0 K c h w) (e2 h w) /\
   forall c,(c<cn)%nat -> l2_avg65_envelope a b b0 K c h w (e1 c h w)/4+l2_sigmoid_own<=e2 h w) ->
 (forall w,0<=e3 w /\ l2_fold_room hn (fun h=>l2_q65_exact a b b0 K cn h w) (e3 w) /\
   forall h,(h<hn)%nat -> l2_fold_envelope cn (fun c=>l2_s65_exact a b b0 K c h w) (e2 h w)<=e3 w) ->
 0<=e4 -> l2_fold_room wn (l2_h65_exact a b b0 K cn hn) e4 ->
 (forall w,(w<wn)%nat -> l2_fold_envelope hn (fun h=>l2_q65_exact a b b0 K cn h w) (e3 w)<=e4) ->
 policy_finite (l2_out65 a b b0 K cn hn wn) /\
 Rabs (fp32_word_real (l2_out65 a b b0 K cn hn wn)-l2_out65_exact a b b0 K cn hn wn)<=
  l2_fold_envelope wn (l2_h65_exact a b b0 K cn hn) e4.
Proof.
 intros a b b0 K cn hn wn e1 e2 e3 e4 Words B0 Lanes E1 E2 E3 E4pos E4room E4.
 destruct l2_n16_value as [NF NV].
 (* the lanes *)
 assert (L:forall c h w l,policy_finite (l2_lane65 a b b0 K c h w l) /\
   Rabs (fp32_word_real (l2_lane65 a b b0 K c h w l)-l2_lane65_exact a b b0 K c h w l)<=
    l2_lane65_envelope (a c h w l) (b c h w l) K (b0 c)).
 { intros c h w l;destruct (Lanes c h w l) as [Room R1].
   destruct (policy_fma_chain_error (a c h w l) (b c h w l) K (fun k Kk=>Words c h w l k Kk) Room) as [CF Conv].
   exact (policy_transport_add_word _ (b0 c) _ _ CF (B0 c) R1 Conv). }
 (* the windows and the division *)
 assert (A:forall c h w,policy_finite (l2_avg65 a b b0 K c h w) /\
   Rabs (fp32_word_real (l2_avg65 a b b0 K c h w)-l2_avg65_exact a b b0 K c h w)<=
    l2_avg65_envelope a b b0 K c h w (e1 c h w)).
 { intros c h w;destruct (E1 c h w) as [Pos [Room [R16 [_ Common]]]].
   assert (LW:forall l,(l<16)%nat -> policy_finite (l2_lane65 a b b0 K c h w l) /\
     Rabs (fp32_word_real (l2_lane65 a b b0 K c h w l)-l2_lane65_exact a b b0 K c h w l)<=e1 c h w).
   { intros l Ll;split;[exact (proj1 (L c h w l))|pose proof (proj2 (L c h w l));pose proof (Common l Ll);lra]. }
   assert (R16':Rabs (fp32_word_real (l2_add_fold 16 (l2_lane65 a b b0 K c h w))/fp32_word_real l2_n16)<=
     policy_overflow) by (rewrite NV;exact R16).
   destruct (l2_window_mean (l2_lane65 a b b0 K c h w) (l2_lane65_exact a b b0 K c h w) 16 l2_n16 (e1 c h w)
     Pos Room NF ltac:(rewrite NV;lra) LW R16') as [DF Divide].
   rewrite NV,(Rabs_pos_eq 16) in Divide by lra.
   split;[exact DF|unfold l2_avg65_envelope,l2_avg65_exact,l2_fold_envelope;exact Divide]. }
 (* the sigmoid *)
 assert (S:forall c h w,policy_finite (l2_s65 a b b0 K c h w) /\
   Rabs (fp32_word_real (l2_s65 a b b0 K c h w)-l2_s65_exact a b b0 K c h w)<=
    l2_avg65_envelope a b b0 K c h w (e1 c h w)/4+l2_sigmoid_own).
 { intros c h w;destruct (A c h w) as [F Close].
   exact (l2_sigmoid_transport _ _ _ F (proj1 (proj2 (proj2 (proj2 (E1 c h w))))) Close). }
 (* the channel sums *)
 assert (Q:forall h w,policy_finite (l2_q65 a b b0 K cn h w) /\
   Rabs (fp32_word_real (l2_q65 a b b0 K cn h w)-l2_q65_exact a b b0 K cn h w)<=
    l2_fold_envelope cn (fun c=>l2_s65_exact a b b0 K c h w) (e2 h w)).
 { intros h w;destruct (E2 h w) as [Pos [Room Common]].
   apply (policy_transport_sum (fun c=>l2_s65 a b b0 K c h w) (fun c=>l2_s65_exact a b b0 K c h w) (e2 h w) cn Pos
     (fun c _=>proj1 (S c h w)));[|exact Room].
   intros c C;pose proof (proj2 (S c h w));pose proof (Common c C);lra. }
 (* the row sums *)
 assert (H:forall w,policy_finite (l2_h65 a b b0 K cn hn w) /\
   Rabs (fp32_word_real (l2_h65 a b b0 K cn hn w)-l2_h65_exact a b b0 K cn hn w)<=
    l2_fold_envelope hn (fun h=>l2_q65_exact a b b0 K cn h w) (e3 w)).
 { intros w;destruct (E3 w) as [Pos [Room Common]].
   apply (policy_transport_sum (fun h=>l2_q65 a b b0 K cn h w) (fun h=>l2_q65_exact a b b0 K cn h w) (e3 w) hn Pos
     (fun h _=>proj1 (Q h w)));[|exact Room].
   intros h Hh;pose proof (proj2 (Q h w));pose proof (Common h Hh);lra. }
 (* the column sum *)
 apply (policy_transport_sum (l2_h65 a b b0 K cn hn) (l2_h65_exact a b b0 K cn hn) e4 wn E4pos
   (fun w _=>proj1 (H w)));[|exact E4room].
 intros w W;pose proof (proj2 (H w));pose proof (E4 w W);lra.
Qed.
