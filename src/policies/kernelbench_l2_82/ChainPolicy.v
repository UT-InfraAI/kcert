(** * The end-to-end bound of KernelBench L2 #82 against the exact real chain (#485).

    The pipeline (workload.py) computes, for pooled output [(r, p)] of channel [c]:
    - stage 1 (exact FP32 conv): the 16 window words, ordered FMA chains ([policy_fma_chain_error]);
    - stage 2 (pool): their max fold [m] ([l2_max_fold_word 15]), then [o = fl (fl (tanh~ (fl (m + b0)) * 2) + b)],
      with the stable tanh word [l2_tanh_word]: [t = fl (+-2 x)] ([-2|x|]), [e = exp~ t] (declared), [q = fl (fl (1 - e)
      / fl (1 + e))], and [q * -1] for [x < 0].

    The exact real chain is the Model's: [max_l (tanh (conv_l + b0) * 2 + b)].
    - [l2_max_fold_monotone]: a nondecreasing [g] commutes with the max fold, so the chain equals
      [tanh (max_l conv_l + b0) * 2 + b] ([g] is nondecreasing by [policy_nondecreasing_derivative]); the source
      evaluates [g] once per window.
    - [l2_tanh_word_error]: the tanh word is within [2.5e-6 + u |x| + 2^-150] of [tanh x] (the declared exponential at a
      nonpositive argument, [policy_exp_nonpositive], one rounding per strict operation, the 1/2-Lipschitz
      dependence on the rounded argument via [policy_tanh_lipschitz]).
    - [l2_conv82_chain_error] composes [policy_transport_max_fold], [policy_transport_add_word], the tanh transport
      ([policy_activation_transport], [policy_tanh_lipschitz]) and [policy_transport_scale].

    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (experiment.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
Open Scope R_scope.

(** ** A nondecreasing function commutes with the max fold *)
Lemma l2_max_fold_monotone : forall (g:R->R) n f,(forall a b,a<=b -> g a<=g b) ->
 policy_max_fold n (fun l=>g (f l))=g (policy_max_fold n f).
Proof.
 intros g n f Mono;induction n as [|n IH];cbn [policy_max_fold];[reflexivity|].
 rewrite IH;unfold Rmax;destruct (Rle_dec (g (policy_max_fold n f)) (g (f (S n)))) as [L|G];
  destruct (Rle_dec (policy_max_fold n f) (f (S n))) as [L'|G'];try reflexivity.
 - apply Rle_antisym;[apply Mono;lra|exact L].
 - exfalso;apply G;apply Mono;exact L'.
Qed.
Lemma l2_tanh_nondecreasing : forall a b,a<=b -> tanh a<=tanh b.
Proof.
 apply (policy_nondecreasing_derivative tanh (fun x=>/(cosh x*cosh x)) policy_tanh_derivable).
 intros c;pose proof (policy_cosh_positive c);left;apply Rinv_0_lt_compat;nra.
Qed.

(** ** The stable tanh word *)
Definition l2_mtwo : Z := 3221225472.
Lemma l2_mtwo_value : policy_finite l2_mtwo /\ fp32_word_real l2_mtwo= -2.
Proof.
 split;[split;[unfold floating_raw_valid,l2_mtwo;cbn;lia|apply expa_negative_constant_finite;unfold l2_mtwo;lia]|].
 unfold l2_mtwo;fp32_constant_value 8388608 4194304.
Qed.
Definition l2_tanh_core (t:Z) : Z :=
 policy_divide (policy_subtract policy_one (policy_exp t)) (policy_add policy_one (policy_exp t)).
Definition l2_tanh_word (x:Z) : Z :=
 if Rlt_dec (fp32_word_real x) 0 then policy_multiply (l2_tanh_core (policy_multiply x l2_two)) l2_minus_one
 else l2_tanh_core (policy_multiply x l2_mtwo).
Definition l2_tanh_own (x:R) : R := 25/10000000+fp32_u*Rabs x+policy_tiny.

Lemma l2_tanh_exp : forall y,tanh y=(1-exp (-2*y))/(1+exp (-2*y)).
Proof.
 intros y;unfold tanh,sinh,cosh.
 replace (-2*y) with (-y+-y) by ring;rewrite exp_plus.
 pose proof (exp_pos y);pose proof (exp_pos (-y)).
 assert (P:exp y*exp (-y)=1) by (rewrite <-exp_plus;replace (y+-y) with 0 by ring;apply exp_0).
 assert (Pq:exp y=/exp (-y)) by (apply Rmult_eq_reg_r with (exp (-y));[rewrite Rinv_l by lra;lra|lra]).
 rewrite Pq;field;split;[|lra].
 apply Rgt_not_eq;pose proof (Rinv_0_lt_compat (exp (-y)) H0);nra.
Qed.

(** At a nonpositive argument: [fl (fl (1 - e) / fl (1 + e))] is within [2.5e-6] of [(1 - exp t) / (1 + exp t)]. *)
Lemma l2_tanh_core_error : forall t,policy_finite t -> fp32_word_real t<=0 ->
 policy_finite (l2_tanh_core t) /\
 Rabs (fp32_word_real (l2_tanh_core t)-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))<=25/10000000.
Proof.
 intros t T Nonpositive.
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
 rewrite Rho,Floor in El;rewrite Rho in Eu.
 assert (Eclose:Rabs (E-et)<=/1048576+/42535295865117307932921825928971026432) by (apply Rabs_le;lra).
 assert (Eup:E<=2) by lra.
 (* N = fl (1 - E) *)
 assert (Rn:Rabs (fp32_word_real policy_one-E)<=policy_overflow) by (rewrite OV,Ovf;apply Rabs_le;lra).
 destruct (l2_subtract_relative policy_one (policy_exp t) OF EF Rn) as [NF Nc].
 set (N:=fp32_word_real (policy_subtract policy_one (policy_exp t))) in *.
 fold E in Nc;rewrite OV in Nc.
 assert (Nb:Rabs (1-E)<=1) by (apply Rabs_le;lra).
 assert (NcU:fp32_u*Rabs (1-E)<=fp32_u) by (rewrite <-(Rmult_1_r fp32_u) at 2;apply Rmult_le_compat_l;[rewrite Uv;lra|exact Nb]).
 (* D = fl (1 + E) *)
 assert (Rd:Rabs (fp32_word_real policy_one+E)<=policy_overflow) by (rewrite OV,Ovf;apply Rabs_le;lra).
 destruct (policy_add_relative policy_one (policy_exp t) OF EF Rd) as [DF [_ Dc]].
 set (D:=fp32_word_real (policy_add policy_one (policy_exp t))) in *.
 fold E in Dc;rewrite OV,(Rabs_pos_eq (1+E)) in Dc by lra.
 assert (DcU:fp32_u*(1+E)<=fp32_u*3) by (apply Rmult_le_compat_l;[rewrite Uv;lra|lra]).
 apply Rabs_le_inv in Dc.
 assert (Dlow:1-/16777216*3<=D) by (rewrite Uv in *;lra).
 assert (Dpos:0<D) by lra.
 (* the quotient *)
 assert (Qroom:Rabs (N/D)<=policy_overflow).
 { assert (Nabs:Rabs N<=2) by (pose proof (Rabs_triang (N-(1-E)) (1-E)) as Tr;
     replace (N-(1-E)+(1-E)) with N in Tr by ring;rewrite Uv in *;lra).
   unfold Rdiv;rewrite Rabs_mult,Rabs_inv,(Rabs_pos_eq D) by lra.
   apply Rle_trans with (2*/(1-/16777216*3)).
   - apply Rmult_le_compat;[apply Rabs_pos|left;apply Rinv_0_lt_compat;lra|exact Nabs|apply Rinv_le_contravar;lra].
   - rewrite Ovf;apply Rle_trans with 3;[|lra].
     apply Rmult_le_reg_r with (1-/16777216*3);[lra|rewrite Rmult_assoc,Rinv_l by lra;lra]. }
 destruct (policy_divide_error _ _ NF DF ltac:(fold D;lra) Qroom) as [QF [_ Qc]].
 fold N D in Qc.
 split;[exact QF|unfold l2_tanh_core;fold N D].
 set (ns:=1-et);set (w:=ns/(1+et)).
 assert (W:0<=w<=1).
 { unfold w,ns;split;[apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|].
   apply Rmult_le_reg_r with (1+et);[lra|unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra]. }
 assert (Split:N/D-(1-et)/(1+et)=((N-ns)+w*(1+et-D))*/D) by (unfold w,ns;field;split;lra).
 assert (Num:Rabs ((N-ns)+w*(1+et-D))<=2*(/1048576+/42535295865117307932921825928971026432)+/16777216*4).
 { assert (Wx:Rabs (w*(1+et-D))<=Rabs (1+et-D)).
   { rewrite Rabs_mult,(Rabs_pos_eq w) by lra;rewrite <-(Rmult_1_l (Rabs (1+et-D))) at 2.
     apply Rmult_le_compat_r;[apply Rabs_pos|lra]. }
   pose proof (Rabs_triang (N-ns) (w*(1+et-D))).
   assert (Nx:Rabs (N-ns)<=Rabs (E-et)+fp32_u).
   { unfold ns;replace (N-(1-et)) with ((N-(1-E))-(E-et)) by ring.
     pose proof (Rabs_triang (N-(1-E)) (-(E-et)));rewrite Rabs_Ropp in H0;
     replace (N-(1-E)+-(E-et)) with (N-(1-E)-(E-et)) in H0 by ring;lra. }
   assert (Dx:Rabs (1+et-D)<=Rabs (E-et)+fp32_u*3).
   { pose proof (Rle_abs (E-et)) as A1;pose proof (Rle_abs (-(E-et))) as A2;rewrite Rabs_Ropp in A2.
     apply Rabs_le;split;lra. }
   rewrite Uv in *;lra. }
 assert (InvD:0</D<=/(1-/16777216*3)) by (split;[apply Rinv_0_lt_compat;lra|apply Rinv_le_contravar;lra]).
 assert (Inv:/(1-/16777216*3)<=1+/4000000) by (apply Rmult_le_reg_r with (1-/16777216*3);
   [lra|rewrite Rinv_l by lra;lra]).
 assert (Quot:Rabs (N/D-(1-et)/(1+et))<=(2*(/1048576+/42535295865117307932921825928971026432)+/16777216*4)*
   (1+/4000000)).
 { rewrite Split,Rabs_mult,(Rabs_pos_eq (/D)) by lra.
   apply Rmult_le_compat;[apply Rabs_pos|lra|exact Num|lra]. }
 assert (Own:Rabs (N/D)<=2*(1+/4000000)).
 { assert (Nabs:Rabs N<=2) by (pose proof (Rabs_triang (N-(1-E)) (1-E)) as Tr;
     replace (N-(1-E)+(1-E)) with N in Tr by ring;rewrite Uv in *;lra).
   unfold Rdiv;rewrite Rabs_mult,Rabs_inv,(Rabs_pos_eq D) by lra.
   apply Rmult_le_compat;[apply Rabs_pos|left;apply Rinv_0_lt_compat;lra|exact Nabs|lra]. }
 pose proof (Rabs_triang (fp32_word_real (policy_divide (policy_subtract policy_one (policy_exp t))
   (policy_add policy_one (policy_exp t)))-N/D) (N/D-(1-et)/(1+et))) as Tri.
 replace (fp32_word_real (policy_divide (policy_subtract policy_one (policy_exp t)) (policy_add policy_one (policy_exp t)))-
   N/D+(N/D-(1-et)/(1+et))) with (fp32_word_real (policy_divide (policy_subtract policy_one (policy_exp t))
   (policy_add policy_one (policy_exp t)))-(1-et)/(1+et)) in Tri by ring.
 assert (Tiny:policy_tiny<=/10000000000) by (rewrite policy_tiny_value;lra).
 unfold w,ns in *;rewrite Uv in *;lra.
Qed.

Lemma l2_tanh_shift : forall a b,Rabs ((1-exp a)/(1+exp a)-(1-exp b)/(1+exp b))<=Rabs (a-b)/2.
Proof.
 intros a b.
 assert (G:forall v,(1-exp v)/(1+exp v)= -tanh (v/2)).
 { intros v;rewrite l2_tanh_exp;replace (-2*(v/2)) with (-v) by field.
   pose proof (exp_pos v);pose proof (exp_pos (-v)).
   rewrite exp_Ropp;field;repeat split;lra. }
 rewrite !G;replace (-tanh (a/2)- -tanh (b/2)) with (-(tanh (a/2)-tanh (b/2))) by ring;rewrite Rabs_Ropp.
 pose proof (policy_tanh_lipschitz (a/2) (b/2)) as L.
 replace (a/2-b/2) with ((a-b)*/2) in L by field.
 rewrite Rabs_mult,(Rabs_pos_eq (/2)) in L by lra;lra.
Qed.

Theorem l2_tanh_word_error : forall x,policy_finite x -> Rabs (fp32_word_real x)<=bpow radix2 60 ->
 policy_finite (l2_tanh_word x) /\ Rabs (fp32_word_real (l2_tanh_word x)-tanh (fp32_word_real x))<=l2_tanh_own (fp32_word_real x).
Proof.
 intros x X Big.
 assert (Bp:bpow radix2 60=1152921504606846976) by reflexivity.
 assert (Ovf:policy_overflow=170141183460469231731687303715884105728) by reflexivity.
 rewrite Bp in Big.
 pose proof fp32_u_value as Uv.
 assert (Tiny:0<=policy_tiny) by (rewrite policy_tiny_value;lra).
 unfold l2_tanh_word,l2_tanh_own;destruct (Rlt_dec (fp32_word_real x) 0) as [Neg|Pos].
 - destruct l2_two_value as [TF TV].
   assert (R:Rabs (fp32_word_real x*fp32_word_real l2_two)<=policy_overflow)
     by (rewrite TV,Rabs_mult,(Rabs_pos_eq 2),Ovf by lra;lra).
   destruct (policy_multiply_error x l2_two X TF R) as [AF [AV Ac]].
   set (t:=policy_multiply x l2_two) in *.
   assert (Tneg:fp32_word_real t<=0) by (rewrite AV;apply policy_round_nonpositive;rewrite TV;lra).
   destruct (l2_tanh_core_error t AF Tneg) as [CF C].
   assert (Rq:Rabs (fp32_word_real (l2_tanh_core t))<=policy_overflow).
   { apply Rabs_le_inv in C;assert (Rabs ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))<=1).
     { pose proof (exp_pos (fp32_word_real t));apply Rabs_le;split;
        [apply Rmult_le_reg_r with (1+exp (fp32_word_real t));[lra|unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra]|
         apply Rmult_le_reg_r with (1+exp (fp32_word_real t));[lra|unfold Rdiv;rewrite Rmult_assoc,Rinv_l by lra;lra]]. }
     apply Rabs_le_inv in H;apply Rabs_le;rewrite Ovf;lra. }
   destruct (l2_negate_exact _ CF Rq) as [NF NV].
   split;[exact NF|rewrite NV].
   rewrite TV in Ac.
   pose proof (l2_tanh_shift (fp32_word_real t) (fp32_word_real x*2)) as S.
   replace ((1-exp (fp32_word_real x*2))/(1+exp (fp32_word_real x*2))) with (-tanh (fp32_word_real x)) in S.
   2:{ rewrite l2_tanh_exp;replace (-2*fp32_word_real x) with (-(fp32_word_real x*2)) by ring;rewrite exp_Ropp.
       pose proof (exp_pos (fp32_word_real x*2));field;repeat split;try lra.
       }
   rewrite Rabs_mult,(Rabs_pos_eq 2) in Ac by lra.
   pose proof (Rabs_triang (fp32_word_real (l2_tanh_core t)-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))
     ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))- -tanh (fp32_word_real x))) as Tr.
   replace (fp32_word_real (l2_tanh_core t)-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))+
     ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))- -tanh (fp32_word_real x))) with
    (-(-fp32_word_real (l2_tanh_core t)-tanh (fp32_word_real x))) in Tr by ring.
   rewrite Rabs_Ropp in Tr.
   rewrite Uv in *;lra.
 - destruct l2_mtwo_value as [MF MV].
   assert (R:Rabs (fp32_word_real x*fp32_word_real l2_mtwo)<=policy_overflow)
     by (rewrite MV,Rabs_mult,(Rabs_left (-2)),Ovf by lra;lra).
   destruct (policy_multiply_error x l2_mtwo X MF R) as [AF [AV Ac]].
   set (t:=policy_multiply x l2_mtwo) in *.
   assert (Tneg:fp32_word_real t<=0) by (rewrite AV;apply policy_round_nonpositive;rewrite MV;lra).
   destruct (l2_tanh_core_error t AF Tneg) as [CF C].
   split;[exact CF|].
   rewrite MV in Ac.
   pose proof (l2_tanh_shift (fp32_word_real t) (fp32_word_real x* -2)) as S.
   replace ((1-exp (fp32_word_real x* -2))/(1+exp (fp32_word_real x* -2))) with (tanh (fp32_word_real x)) in S
    by (rewrite l2_tanh_exp;f_equal;f_equal;f_equal;ring).
   rewrite Rabs_mult,(Rabs_left (-2)) in Ac by lra.
   pose proof (Rabs_triang (fp32_word_real (l2_tanh_core t)-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t)))
     ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))-tanh (fp32_word_real x))) as Tr.
   replace (fp32_word_real (l2_tanh_core t)-(1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))+
     ((1-exp (fp32_word_real t))/(1+exp (fp32_word_real t))-tanh (fp32_word_real x))) with
    (fp32_word_real (l2_tanh_core t)-tanh (fp32_word_real x)) in Tr by ring.
   rewrite Uv in *;lra.
Qed.

(** ** The whole chain for one pooled output

    [a l] and [b l] are the terms of the conv word of window lane [l < 16]. *)
Definition l2_m82 (a b:nat->nat->Z) K := l2_max_fold_word 15 (fun l=>policy_fma_chain (a l) (b l) K).
Definition l2_out82 (a b:nat->nat->Z) K (b0 bias:Z) :=
 policy_add (policy_multiply (l2_tanh_word (policy_add (l2_m82 a b K) b0)) l2_two) bias.
Definition l2_out82_exact (a b:nat->nat->Z) K (b0 bias:Z) :=
 policy_max_fold 15 (fun l=>tanh (policy_product_sum (a l) (b l) K+fp32_word_real b0)*2+fp32_word_real bias).
Definition l2_out82_envelope (a b:nat->nat->Z) K (b0 bias:Z) (e:R) : R :=
 let v:=policy_add (l2_m82 a b K) b0 in let h:=l2_tanh_word v in
 2*((e+fp32_u*Rabs (fp32_word_real (l2_m82 a b K)+fp32_word_real b0))+l2_tanh_own (fp32_word_real v))+
 fp32_u*Rabs (fp32_word_real h*2)+policy_tiny+
 fp32_u*Rabs (fp32_word_real (policy_multiply h l2_two)+fp32_word_real bias).

Theorem l2_conv82_chain_error : forall (a b:nat->nat->Z) K (b0 bias:Z) e,
 (forall l k,(k<K)%nat -> policy_finite (a l k) /\ policy_finite (b l k)) -> policy_finite b0 -> policy_finite bias ->
 (forall l,(l<=15)%nat -> l2_conv_room8 (a l) (b l) K /\ l2_conv_envelope8 (a l) (b l) K<=e) ->
 Rabs (fp32_word_real (l2_m82 a b K)+fp32_word_real b0)<=policy_overflow ->
 Rabs (fp32_word_real (policy_add (l2_m82 a b K) b0))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_tanh_word (policy_add (l2_m82 a b K) b0))*2)<=policy_overflow ->
 Rabs (fp32_word_real (policy_multiply (l2_tanh_word (policy_add (l2_m82 a b K) b0)) l2_two)+fp32_word_real bias)<=
  policy_overflow ->
 policy_finite (l2_out82 a b K b0 bias) /\
 Rabs (fp32_word_real (l2_out82 a b K b0 bias)-l2_out82_exact a b K b0 bias)<=l2_out82_envelope a b K b0 bias e.
Proof.
 intros a b K b0 bias e Words B0 B Lanes R1 Big R2 R3.
 destruct l2_two_value as [TF TV].
 assert (C:forall l,(l<=15)%nat -> policy_finite (policy_fma_chain (a l) (b l) K) /\
   Rabs (fp32_word_real (policy_fma_chain (a l) (b l) K)-policy_product_sum (a l) (b l) K)<=e).
 { intros l L;destruct (Lanes l L) as [Room Env].
   destruct (policy_fma_chain_error (a l) (b l) K (fun k Kk=>Words l k Kk) Room) as [F E].
   unfold l2_conv_envelope8 in Env;split;[exact F|lra]. }
 destruct (l2_max_fold_word_real 15 (fun l=>policy_fma_chain (a l) (b l) K) (fun l L=>proj1 (C l L))) as [MF MV].
 assert (M:Rabs (fp32_word_real (l2_m82 a b K)-policy_max_fold 15 (fun l=>policy_product_sum (a l) (b l) K))<=e).
 { unfold l2_m82;rewrite MV;apply policy_transport_max_fold;intros l L;exact (proj2 (C l L)). }
 destruct (policy_transport_add_word _ b0 _ _ MF B0 R1 M) as [VF V].
 destruct (l2_tanh_word_error _ VF Big) as [HF H].
 pose proof (policy_activation_transport tanh 1 _ _ _ _ _ ltac:(lra) policy_tanh_lipschitz V H) as Ht.
 destruct (policy_transport_scale _ l2_two _ _ HF TF ltac:(rewrite TV;exact R2) Ht) as [SF S].
 rewrite TV,(Rabs_pos_eq 2) in S by lra.
 destruct (policy_transport_add_word _ bias _ _ SF B R3 S) as [OF O].
 split;[exact OF|].
 unfold l2_out82_exact.
 rewrite (l2_max_fold_monotone (fun v=>tanh (v+fp32_word_real b0)*2+fp32_word_real bias) 15
   (fun l=>policy_product_sum (a l) (b l) K)).
 - unfold l2_out82,l2_out82_envelope;cbv zeta;fold (l2_m82 a b K) in *;lra.
 - intros u v Uv;pose proof (l2_tanh_nondecreasing (u+fp32_word_real b0) (v+fp32_word_real b0) ltac:(lra));lra.
Qed.
