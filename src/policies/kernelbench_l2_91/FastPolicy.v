(** Numerical components of the direct phase softmax study. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproximation
  PolicySums PolicySoftmax PolicyActivations PolicyOperations PolicyTransport PolicyChains.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import HardwarePolicy.
Open Scope R_scope.

(** Output 2*q+r of a stride-two, pad-one transposed convolution reads
    input q+r-1+k with tap 3-r-2*k. The shared padded view has origin one. *)
Lemma l91_phase_coordinate : forall q r k : Z,
 (0<=r<2)%Z -> (0<=k<2)%Z ->
 (0<=3-r-2*k<4 /\ 2*(q+r-1+k)-1+(3-r-2*k)=2*q+r)%Z.
Proof. intros;lia. Qed.

Lemma l91_ratio_relative : forall e s exact total re rs,
 0<exact -> 0<total -> 0<=rs<1 ->
 Rabs (e-exact)<=re*exact -> Rabs (s-total)<=rs*total ->
 0<s /\ Rabs (e/s-exact/total)<=(re+rs)/(1-rs)*(exact/total).
Proof.
 intros e s x total re rs X T Range E S.
 pose proof (Rabs_pos (e-x));assert (RE:0<=re) by nra.
 assert (Low:(1-rs)*total<=s) by (apply Rabs_le_inv in S;nra).
 assert (Pos:0<s) by nra.
 split;[exact Pos|].
 assert (TX:0<=x/total) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]).
 assert (E1:Rabs ((e-x)+(x/total)*(total-s))<=(re+rs)*x).
 { pose proof (Rabs_triang (e-x) ((x/total)*(total-s))) as Q.
   replace (total-s) with (-(s-total)) in Q |- * by ring.
   rewrite Rabs_mult,Rabs_Ropp,(Rabs_pos_eq (x/total)) in Q by exact TX.
   assert (P:(x/total)*Rabs (s-total)<=(x/total)*(rs*total))
     by (apply Rmult_le_compat_l;assumption).
   replace (x/total*(rs*total)) with (rs*x) in P by (field;lra).
   lra. }
 replace (e/s-x/total) with (((e-x)+(x/total)*(total-s))/s) by (field;lra).
 unfold Rdiv at 1;rewrite Rabs_mult,(Rabs_pos_eq (/s)) by (left;apply Rinv_0_lt_compat;lra).
 assert (Inv:/s<=/((1-rs)*total)) by (apply Rinv_le_contravar;nra).
 eapply Rle_trans.
 - apply Rmult_le_compat;[apply Rabs_pos|left;apply Rinv_0_lt_compat;lra|exact E1|exact Inv].
 - right;field;lra.
Qed.

Theorem l91_softmax_component : forall n (z x:nat->R) i e s re rs d,
 (i<n)%nat -> 0<=d -> (forall j,(j<n)%nat -> Rabs (z j-x j)<=d) ->
 0<=rs<1 ->
 Rabs (e-exp (z i-1))<=re*exp (z i-1) ->
 Rabs (s-policy_exp_sum n (fun j=>z j-1))<=rs*policy_exp_sum n (fun j=>z j-1) ->
 0<s /\ Rabs (e/s-policy_softmax n x i)<=
 ((re+rs)/(1-rs)+exp (2*d)-1)*policy_softmax n z i.
Proof.
 intros n z x i e s re rs d I D Close RS E S.
 pose proof (exp_pos (z i-1)) as EP.
 pose proof (policy_exp_sum_positive n (fun j=>z j-1) ltac:(lia)) as SP.
 destruct (l91_ratio_relative e s _ _ re rs EP SP RS E S) as [P B].
 change (Rabs (e/s-policy_softmax n (fun j=>z j-1) i)<=
  (re+rs)/(1-rs)*policy_softmax n (fun j=>z j-1) i) in B.
 rewrite policy_softmax_shift in B.
 pose proof (policy_softmax_relative_perturbation n z x d i ltac:(lia) I D Close) as T.
 split;[exact P|].
 pose proof (Rabs_triang (e/s-policy_softmax n z i)
    (policy_softmax n z i-policy_softmax n x i)) as Tri.
 replace (e/s-policy_softmax n z i+(policy_softmax n z i-policy_softmax n x i))
  with (e/s-policy_softmax n x i) in Tri by ring.
 nra.
Qed.

Definition l91_sigmoid_quadratic s u :=
 s+s*(1-s)*u+s*(1-s)*(1-2*s)*(u*u/2).

Lemma l91_exp_degree_two : forall u,
 exp_polynomial u 2=1+u+u^2/2.
Proof.
 intros u;unfold exp_polynomial,exp_term.
 cbn [sum_f_R0 fact pow].
 rewrite !INR_IZR_INZ;cbn;field.
Qed.

Lemma l91_sigmoid_base : forall a u,
 let s:=policy_sigmoid a in
 policy_sigmoid (a+u)=s*exp u/(1+s*(exp u-1)).
Proof.
 intros a u s;unfold s,policy_sigmoid.
 replace (-(a+u)) with (-a + -u) by ring.
 rewrite exp_plus,(exp_Ropp u).
 pose proof (exp_pos (-a));pose proof (exp_pos u).
 field;repeat split;try lra;nra.
Qed.

(** The terminal polynomial has a uniform cubic remainder on the checked
    positive softmax range. This bound is independent of the learned bias. *)
Theorem l91_sigmoid_quadratic_error : forall a u,0<=u<=1/8 ->
 Rabs (policy_sigmoid (a+u)-l91_sigmoid_quadratic (policy_sigmoid a) u)<=u^3/3.
Proof.
 intros a u [U0 U1].
 set (s:=policy_sigmoid a).
 assert (S:0<=s<=1).
 { unfold s,policy_sigmoid;pose proof (exp_pos (-a));split.
   - left;apply Rinv_0_lt_compat;lra.
   - rewrite <-Rinv_1;apply Rinv_le_contravar;lra. }
 set (r:=exp u-1).
 set (err:=r-u-u^2/2).
 assert (R0:0<=r) by (unfold r;rewrite <-exp_0;pose proof (policy_exp_monotone 0 u U0);lra).
 pose proof (exp_positive_taylor_remainder u 2 ltac:(lra)) as E.
 rewrite l91_exp_degree_two in E.
 replace (exp u-(1+u+u^2/2)) with err in E by (unfold err,r;ring).
 replace (INR (fact 3)) with 6 in E by (cbn;lra).
 assert (EC:Rabs err<=u^3/5).
 { eapply Rle_trans;[exact E|].
   apply Rmult_le_reg_r with (1-u);[lra|].
   replace (/6*u^3/(1-u)*(1-u)) with (u^3/6) by (field;lra).
   assert (0<=u^3) by (apply pow_le;lra).
   assert (1/6<=(1-u)/5) by lra.
   nra. }
 assert (U2:0<=u^2) by (apply pow_le;lra).
 assert (U3:0<=u^3) by (apply pow_le;lra).
 assert (U4:u^3<=u^2/8) by nra.
 assert (U5:u^2<=u/8) by nra.
 assert (R1:r<=9*u/8).
 { apply Rabs_le_inv in EC;unfold err in EC;nra. }
 pose proof (l91_sigmoid_base a u) as Base.
 change (policy_sigmoid (a+u)=s*exp u/(1+s*(exp u-1))) in Base.
 replace (exp u) with (1+r) in Base by (unfold r;ring).
 replace (1+r-1) with r in Base by ring.
 rewrite Base;unfold l91_sigmoid_quadratic.
 set (A:=s*(1-s)).
 assert (AR:0<=A<=1/4) by (unfold A;pose proof (Rle_0_sqr (s-1/2));unfold Rsqr in *;nra).
 assert (DR:1<=1+s*r) by nra.
 set (D:=1+s*r) in *.
 assert (Delta:s*(1+r)/D-(s+A*u+A*(1-2*s)*(u*u/2))=
   A*(err-s*(u^2/2+err)*u-(1/2-s)*s*r*u^2)/D).
 { unfold A,D,err;field;nra. }
 rewrite Delta.
 assert (C0:Rabs (u^2/2+err)<=u^2/2+u^3/5).
 { eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_pos_eq;lra]. }
 assert (C1:Rabs (s*(u^2/2+err)*u)<=u^3*(1/2+1/40)).
 { rewrite !Rabs_mult,(Rabs_pos_eq s),(Rabs_pos_eq u) by lra.
   assert (W0:s*Rabs (u^2/2+err)<=Rabs (u^2/2+err))
     by (pose proof (Rabs_pos (u^2/2+err));nra).
   assert (W1:s*Rabs (u^2/2+err)*u<=(u^2/2+u^3/5)*u) by nra.
   assert (u^4<=u^3/8) by nra.
   nra. }
 assert (C2:Rabs ((1/2-s)*s*r*u^2)<=9*u^3/16).
 { rewrite !Rabs_mult,(Rabs_pos_eq s),(Rabs_pos_eq r),(Rabs_pos_eq (u^2)) by lra.
   assert (Half:Rabs (1/2-s)<=1/2) by (apply Rabs_le;lra).
   assert (F:Rabs (1/2-s)*s<=1/2) by (pose proof (Rabs_pos (1/2-s));nra).
   assert (FR:Rabs (1/2-s)*s*r<=9*u/16) by nra.
   nra. }
 assert (B:Rabs (err-s*(u^2/2+err)*u-(1/2-s)*s*r*u^2)<=4*u^3/3).
 { set (p:=s*(u^2/2+err)*u) in *;set (q:=(1/2-s)*s*r*u^2) in *.
   pose proof (Rabs_triang err (-p)) as X;pose proof (Rabs_triang (err+ -p) (-q)) as Y.
   rewrite !Rabs_Ropp in X,Y.
   replace (err+ -p+ -q) with (err-p-q) in Y by ring.
   lra. }
 unfold Rdiv;rewrite !Rabs_mult,(Rabs_pos_eq A),(Rabs_pos_eq (/D)) by
  (try lra;left;apply Rinv_0_lt_compat;lra).
 assert (I:/D<=1) by (rewrite <-Rinv_1;apply Rinv_le_contravar;lra).
 set (Etotal:=Rabs (err-s*(u^2/2+err)*u-(1/2-s)*s*r*u^2)) in *.
 assert (Pos:0<=Etotal) by (unfold Etotal;apply Rabs_pos).
 assert (P:A*Etotal<=u^3/3).
 { eapply Rle_trans with ((1/4)*(4*u^3/3)).
   - apply Rmult_le_compat;try lra.
   - right;field. }
 eapply Rle_trans with (A*Etotal);[|exact P].
 assert (P1:A*Etotal*/D<=A*Etotal*1) by (apply Rmult_le_compat_l;[nra|exact I]).
 rewrite Rmult_1_r in P1;exact P1.
Qed.

(** Each phase owns a different statistics slice in every batch. *)
Lemma l91_phase_statistics_disjoint : forall b b' j j' p p' P : nat,
 (0<P)%nat -> (j<4)%nat -> (j'<4)%nat -> (p<P)%nat -> (p'<P)%nat -> j<>j' ->
 ((4*b+j)*P+p<> (4*b'+j')*P+p')%nat.
Proof.
 intros b b' j j' p p' P Positive J J' Q Q' Distinct Alias.
 apply (f_equal (fun n=>Nat.div n P)) in Alias.
 rewrite !Nat.div_add_l in Alias by lia.
 rewrite (Nat.div_small p P Q),(Nat.div_small p' P Q') in Alias.
 lia.
Qed.

(** Transport the computed probability error through the pinned scaling and sigmoid. *)
Theorem l91_pinned_tail_bound : forall p p_ref bias actual E own,
 Rabs (p-p_ref)<=E ->
 Rabs (actual-policy_sigmoid (2*(p+bias)))<=own ->
 Rabs (actual-policy_sigmoid (2*(p_ref+bias)))<=E/2+own.
Proof.
 intros p ref bias actual E own Error Tail.
 pose proof (policy_sigmoid_lipschitz (2*(p+bias)) (2*(ref+bias))) as S.
 replace (2*(p+bias)-2*(ref+bias)) with (2*(p-ref)) in S by ring.
 rewrite Rabs_mult,(Rabs_pos_eq 2) in S by lra.
 pose proof (Rabs_triang (actual-policy_sigmoid (2*(p+bias)))
   (policy_sigmoid (2*(p+bias))-policy_sigmoid (2*(ref+bias)))) as T.
 replace (actual-policy_sigmoid (2*(p+bias))+
  (policy_sigmoid (2*(p+bias))-policy_sigmoid (2*(ref+bias))))
  with (actual-policy_sigmoid (2*(ref+bias))) in T by ring.
 lra.
Qed.

Definition l91_hw_probability e inverse := policy_multiply e inverse.
Definition l91_hw_probability_error e sum inverse :=
 let x:=fp32_word_real e in let d:=fp32_word_real sum in let i:=fp32_word_real inverse in
 Rabs x*l47_div_error (1/d)+fp32_u*Rabs (x*i)+policy_tiny.

Lemma l91_inverse_product : forall hw e sum inverse,
 fp32_hardware_documented hw -> policy_finite e -> policy_finite sum ->
 floating_hardware_binary_compute hw HardwareFP32DivV1 policy_one sum=Some inverse ->
 bpow radix2 (-126)<=Rabs (fp32_word_real sum)<bpow radix2 126 ->
 Rabs (1/fp32_word_real sum)<bpow radix2 128*(2097151/2097152) ->
 Rabs (fp32_word_real e*fp32_word_real inverse)<=policy_overflow ->
 policy_finite (l91_hw_probability e inverse) /\
 Rabs (fp32_word_real (l91_hw_probability e inverse)-fp32_word_real e/fp32_word_real sum)<=
 l91_hw_probability_error e sum inverse.
Proof.
 intros hw e sum inverse Doc EF SF D Range Room MulRoom.
 destruct policy_one_finite as [OF OV].
 destruct (l47_div_accuracy _ _ _ _ Doc OF SF D Range ltac:(rewrite OV;exact Room)) as [IF IE].
 rewrite OV in IE.
 destruct (policy_multiply_error _ _ EF IF MulRoom) as [F [_ R]].
 unfold l91_hw_probability,l91_hw_probability_error;split;[exact F|].
 set (x:=fp32_word_real e) in *;set (d:=fp32_word_real sum) in *.
 set (i:=fp32_word_real inverse) in *.
 set (p:=fp32_word_real (policy_multiply e inverse)) in *.
 pose proof (Rabs_triang (p-x*i) (x*(i-1/d))) as T.
 rewrite Rabs_mult in T.
 replace (p-x*i+x*(i-1/d)) with (p-x/d) in T by (unfold Rdiv;ring).
 pose proof (Rmult_le_compat_l (Rabs x) _ _ (Rabs_pos x) IE);lra.
Qed.

Definition l91_sigmoid_fmas p base slope curve := policy_fma (policy_fma curve p slope) p base.

Lemma l91_sigmoid_fma_error : forall p b l q,
 policy_finite p -> policy_finite b -> policy_finite l -> policy_finite q ->
 Rabs (fp32_word_real q*fp32_word_real p+fp32_word_real l)<=policy_overflow ->
 Rabs (fp32_word_real (policy_fma q p l)*fp32_word_real p+fp32_word_real b)<=policy_overflow ->
 policy_finite (l91_sigmoid_fmas p b l q) /\
 Rabs (fp32_word_real (l91_sigmoid_fmas p b l q)-
   ((fp32_word_real q*fp32_word_real p+fp32_word_real l)*fp32_word_real p+fp32_word_real b))<=
 Rabs (fp32_word_real p)*(fp32_u*Rabs (fp32_word_real q*fp32_word_real p+fp32_word_real l)+policy_tiny)+
 fp32_u*Rabs (fp32_word_real (policy_fma q p l)*fp32_word_real p+fp32_word_real b)+policy_tiny.
Proof.
 intros p b l q PF BF LF QF R1 R2.
 destruct (policy_fma_error _ _ _ QF PF LF R1) as [TF [_ T]].
 destruct (policy_fma_error _ _ _ TF PF BF R2) as [OF [_ O]].
 unfold l91_sigmoid_fmas;split;[exact OF|].
 set (x:=fp32_word_real p) in *;set (base:=fp32_word_real b) in *.
 set (exact:=fp32_word_real q*x+fp32_word_real l) in *.
 set (r:=fp32_word_real (policy_fma q p l)) in *.
 set (y:=fp32_word_real (policy_fma (policy_fma q p l) p b)) in *.
 pose proof (Rabs_triang (y-(r*x+base)) ((r-exact)*x)) as B.
 rewrite Rabs_mult in B.
 replace (y-(r*x+base)+(r-exact)*x) with (y-(exact*x+base)) in B by ring.
 pose proof (Rmult_le_compat_r (Rabs x) _ _ (Rabs_pos x) T) as Carry.
 nra.
Qed.

Lemma l91_phase_coordinate_complete : forall q r i t : Z,
 (0<=r<2)%Z -> (0<=t<4)%Z -> (2*i-1+t=2*q+r)%Z ->
 exists k : Z, (0<=k<2 /\ i=q+r-1+k /\ t=3-r-2*k)%Z.
Proof. intros;exists (i-q-r+1)%Z;lia. Qed.

Theorem l91_direct_model_certificate : forall n (z x:nat->R) i actual bias delta own,
 (i<n)%nat -> 0<=delta ->
 (forall j,(j<n)%nat -> Rabs (z j-x j)<=delta) ->
 Rabs (actual-policy_sigmoid (2*(policy_softmax n z i+bias)))<=own ->
 Rabs (actual-policy_sigmoid (2*(policy_softmax n x i+bias)))<=
 ((exp (2*delta)-1)*policy_softmax n z i)/2+own.
Proof.
 intros n z x i actual bias delta own I D Close Tail.
 apply (l91_pinned_tail_bound (policy_softmax n z i));[|exact Tail].
 apply policy_softmax_relative_perturbation;[lia|exact I|exact D|exact Close].
Qed.

From Kcert.Analyses.numerics Require Import WgmmaPhaseConv WgmmaPhaseWord.
Open Scope R_scope.

(** At a live spatial position the direct tail first adds the channel bias.
    Its interval [lo, hi] encloses the hardware exp/div and polynomial output
    on those published logits, as checked by the package interval evaluator. *)
Theorem l91_wgmma_original : forall ic oc h w wt x b oh ow (v cb:nat->Z) i bias actual lo hi delta,
 let z := fun c=>fp32_word_real (policy_add (v c) (cb c)) in
 let X := fun c=>wpc_exact ic oc h w 4 4 1 1 wt x b c oh ow + fp32_word_real (cb c) in
 let local := policy_sigmoid (2*(policy_softmax oc z i+bias)) in
 (i<oc)%nat -> 0<=delta ->
 (forall c,(c<oc)%nat ->
   wpc_phase_word ic oc h w 4 4 1 1 1 1 wt x b c oh ow (v c) /\ policy_finite (cb c) /\
   Rabs (fp32_word_real (v c)+fp32_word_real (cb c))<=policy_overflow /\
   wpc_output_error ic oc h w 4 4 1 1 wt x b c oh ow +
      fp32_u*Rabs (fp32_word_real (v c)+fp32_word_real (cb c))<=delta) ->
 lo<=actual<=hi ->
 Rabs (actual-policy_sigmoid (2*(policy_softmax oc X i+bias)))<=
 ((exp (2*delta)-1)*policy_softmax oc z i)/2+Rmax (Rabs (lo-local)) (Rabs (hi-local)).
Proof.
 intros ic oc h w wt x b oh ow v cb i bias actual lo hi delta z X local I D Each Interval.
 apply l91_direct_model_certificate; try assumption.
 - intros c C; destruct (Each c C) as (Stage & BF & Room & Upper).
   destruct (wpc_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Close].
   eapply Rle_trans; [exact (proj2 (policy_transport_add_word _ _ _ _ F BF Room Close))|exact Upper].
 - fold local; apply Rabs_le.
   pose proof (Rle_abs (hi-local)); pose proof (Rle_abs (-(lo-local))) as L.
   rewrite Rabs_Ropp in L.
   pose proof (Rmax_l (Rabs (lo-local)) (Rabs (hi-local))).
   pose proof (Rmax_r (Rabs (lo-local)) (Rabs (hi-local))); lra.
Qed.
