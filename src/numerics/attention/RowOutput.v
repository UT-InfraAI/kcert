(** * Normalizing the signed numerator of a tiled FP32 attention row. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicySums PolicyChains.
From Kcert.Numerics.online Require Import RescaledSum.
From Kcert.Numerics.attention Require Import SignedAccumulator RoundBudget TiledRow.
Open Scope R_scope.

Definition attention_relative : R := 37/10000.
Definition attention_absolute : R := 1/10^38.
Definition attention_output width score value tiles :=
 policy_divide (attention_run width score value tiles)
               (attention_run width score (fun _=>policy_one) tiles).

(** Both accumulator errors are expressed against their absolute masses.
    Divide only after proving that the computed denominator is positive. *)
Lemma attention_divide_bounded : forall n d X D A K B,
 attention_close n X A K B -> attention_close d D D K B ->
 1<=D -> A<=4*D -> 1<=K<=1+18/10000 -> 0<=B<=1/10^40 ->
 policy_finite (policy_divide n d) /\
 Rabs (fp32_word_real (policy_divide n d)-X/D)<=attention_relative*(A/D)+attention_absolute.
Proof.
 intros n d X D A K B [N [XA NE]] [Den [_ DE]] Dpos AD Kr Br.
 set (nw:=fp32_word_real n) in *. set (dw:=fp32_word_real d) in *.
 set (r:=18/10000:R).
 assert (A0:0<=A) by (pose proof (Rabs_pos X);lra).
 assert (Nerr:Rabs (nw-X)<=r*A+B).
 { eapply Rle_trans;[exact NE|]. apply Rplus_le_compat_r,Rmult_le_compat_r;unfold r;lra. }
 assert (Derr:Rabs (dw-D)<=r*D+B).
 { eapply Rle_trans;[exact DE|]. apply Rplus_le_compat_r,Rmult_le_compat_r;unfold r;lra. }
 apply Rabs_le_inv in DE.
 assert (Bsmall:B<=/1000000*D) by (cbn [pow] in Br;lra).
 assert (Dlo:998/1000*D<=dw).
 { apply Rabs_le_inv in Derr;unfold r in *;lra. }
 assert (Dp:0<dw) by lra.
 set (y:=X/D);set (a:=A/D).
 assert (YD:y*D=X) by (unfold y;field;lra).
 assert (AD':a*D=A) by (unfold a;field;lra).
 assert (aR:0<=a<=4).
 { split;apply Rmult_le_reg_r with D;lra. }
 assert (Yabs:Rabs y<=a).
 { apply Rmult_le_reg_r with D;[lra|].
   rewrite AD'. replace (Rabs y*D) with (Rabs (y*D)) by (rewrite Rabs_mult,(Rabs_pos_eq D) by lra;ring).
   rewrite YD;exact XA. }
 set (q:=nw/dw).
 assert (QW:q*dw=nw) by (unfold q;field;lra).
 assert (Diff:Rabs (q-y)*dw <= 2*r*A+5*B).
 { replace (Rabs (q-y)*dw) with (Rabs ((q-y)*dw)) by (rewrite Rabs_mult,(Rabs_pos_eq dw) by lra;ring).
   replace ((q-y)*dw) with ((nw-X)+y*(D-dw)) by (rewrite <-QW,<-YD;ring).
   eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_minus_sym D dw).
   assert (Yterm:Rabs y*Rabs (dw-D)<=a*(r*D+B)) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   assert (a*B<=4*B) by nra.
   replace (a*(r*D+B)) with (r*A+a*B) in Yterm by (rewrite <-AD';ring).
   lra. }
 assert (DiffBound:Rabs (q-y)<= 365/100000*a+6*B).
 { apply Rmult_le_reg_r with dw;[lra|]. eapply Rle_trans;[exact Diff|].
   eapply Rle_trans with ((365/100000*a+6*B)*(998/1000*D)).
   - unfold r;rewrite <-AD';assert (B<=B*D) by nra;nra.
   - apply Rmult_le_compat_l;lra. }
 assert (Qabs:Rabs q <= (1+365/100000)*a+6*B)
   by (pose proof (attention_abs_from_error q y);lra).
 destruct (policy_divide_error n d N Den ltac:(fold dw;lra)
   ltac:(fold nw dw q;unfold policy_overflow;cbn [pow] in Br;lra)) as [F [_ Round]].
 fold nw dw q in Round.
 split;[exact F|fold y a].
 set (output:=fp32_word_real (policy_divide n d)) in *.
 replace (output-y) with ((output-q)+(q-y)) by ring.
 eapply Rle_trans;[apply Rabs_triang|].
 unfold attention_relative,attention_absolute;rewrite fp32_u_value,policy_tiny_value in Round.
 cbn [pow] in Br |- *;lra.
Qed.

Definition attention_mean n score v :=
 attention_mass n score v 0 / attention_mass n score (fun _=>1) 0.

(** The denominator changes reference maximum by the online-softmax mass identity. *)
Lemma attention_denominator_shift : forall n s mu nu,
 attention_mass n s (fun _=>1) mu * exp (mu-nu) = attention_mass n s (fun _=>1) nu.
Proof.
 intros n s mu nu.
 assert (Unit:forall m,attention_mass n s (fun _=>1) m =
   policy_sum n (fun j=>exp (1*(fp32_word_real (s j)-m)))).
 { intros;unfold attention_mass;apply policy_sum_ext;intros;rewrite Rmult_1_l,Rmult_1_r;reflexivity. }
 rewrite !Unit. replace (exp (mu-nu)) with (exp (1*(mu-nu))) by (rewrite Rmult_1_l;reflexivity).
 apply (rescaled_mass_shift 1 n (fun j=>fp32_word_real (s j)) mu nu).
Qed.

Lemma attention_mean_shift : forall n score v mu, (0<n)%nat ->
 attention_mean n score v =
 attention_mass n score v mu / attention_mass n score (fun _=>1) mu.
Proof.
 intros n score v mu N;unfold attention_mean.
 rewrite <- (attention_mass_shift n score v 0 mu),
         <- (attention_denominator_shift n score 0 mu).
 assert (P:0<attention_mass n score (fun _=>1) 0).
 { unfold attention_mass;destruct n;[lia|]. cbn [policy_sum].
   assert (0<=policy_sum n (fun j=>exp (fp32_word_real (score j)-0)*1))
     by (apply policy_sum_nonneg;intros;pose proof (exp_pos (fp32_word_real (score i)-0));lra).
   pose proof (exp_pos (fp32_word_real (score n)-0));lra. }
 pose proof (exp_pos (0-mu));field;lra.
Qed.

Theorem attention_row_output_bounded : forall radius width tiles score value low, 0<=radius<=4 ->
 (forall t,(t<tiles)%nat -> (0<width t)%nat) -> (0<tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall j,(j<attention_count width tiles)%nat -> policy_finite (score j) /\
  low<=fp32_word_real (score j)<=low+33 /\
  policy_finite (value j) /\ Rabs (fp32_word_real (value j))<=radius) ->
 policy_finite (attention_output width score value tiles) /\
 Rabs (fp32_word_real (attention_output width score value tiles)-
      attention_mean (attention_count width tiles) score (fun j=>fp32_word_real (value j))) <=
 attention_relative*attention_mean (attention_count width tiles) score (fun j=>Rabs (fp32_word_real (value j)))+
 attention_absolute.
Proof.
 intros radius width tiles score value low Radius W [T T'] Size H.
 assert (Limits: (256+16384=16640)%nat) by (vm_compute;reflexivity).
 set (n:=(attention_count width tiles)%nat).
 set (mu:=fp32_word_real (attention_max width score tiles)).
 pose proof (attention_run_bound_bounded radius width score value tiles Radius T' Size W T low H tiles ltac:(lia)) as Num.
 destruct policy_one_finite as [One OneR].
 assert (OneInputs:forall j,(j<attention_count width tiles)%nat -> policy_finite (score j) /\
   low<=fp32_word_real (score j)<=low+33 /\ policy_finite policy_one /\ Rabs (fp32_word_real policy_one)<=1).
 { intros j J;destruct (H j J) as [F [R _]];rewrite OneR,Rabs_R1;auto with real. }
 pose proof (attention_run_bound_bounded 1 width score (fun _=>policy_one) tiles ltac:(lra) T' Size W T low OneInputs tiles ltac:(lia)) as Den.
 change (attention_close (attention_run width score (fun _=>policy_one) tiles)
   (attention_mass n score (fun _=>fp32_word_real policy_one) mu)
   (attention_mass n score (fun _=>Rabs (fp32_word_real policy_one)) mu)
   (attention_growth tiles (tiles+n)) (attention_floor tiles (tiles+n))) in Den.
 rewrite OneR,Rabs_R1 in Den.
 destruct (attention_maximum_bounded radius width score value tiles T' Size W T low H tiles ltac:(lia)) as [_ [_ [_ [j [J Eq]]]]].
 pose proof (attention_count_pos width tiles T W) as Nonempty.
 assert (Dpos:1<=attention_mass n score (fun _=>1) mu).
 { unfold attention_mass.
   assert (In:(j<n)%nat) by (unfold n;lia).
   replace 1 with (exp (fp32_word_real (score j)-mu)*1) at 1
     by (unfold mu;rewrite Eq,Rminus_diag,exp_0;ring).
   apply (policy_sum_term n (fun i=>exp (fp32_word_real (score i)-mu)*1) j In).
   intros i I;pose proof (exp_pos (fp32_word_real (score i)-mu));lra. }
 assert (AD:attention_mass n score (fun j=>Rabs (fp32_word_real (value j))) mu<=
            4*attention_mass n score (fun _=>1) mu).
 { unfold attention_mass;rewrite <-policy_sum_scale;apply policy_sum_le;intros i I.
   pose proof (proj2 (proj2 (proj2 (H i I)))) as V.
   pose proof (exp_pos (fp32_word_real (score i)-mu));nra. }
 assert (Npos:(0<n)%nat) by (unfold n;nia).
 unfold attention_output;fold n;rewrite !(attention_mean_shift n score _ mu Npos).
 apply attention_divide_bounded with (K:=attention_growth tiles (tiles+n)) (B:=attention_floor tiles (tiles+n));
   try assumption;[apply attention_growth_bounds|apply attention_floor_bounds];unfold n;nia.
Qed.

Theorem attention_row_output : forall width tiles score value low,
 (forall t,(t<tiles)%nat -> (0<width t)%nat) -> (0<tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall j,(j<attention_count width tiles)%nat -> policy_finite (score j) /\
  low<=fp32_word_real (score j)<=low+33 /\
  policy_finite (value j) /\ Rabs (fp32_word_real (value j))<=1) ->
 policy_finite (attention_output width score value tiles) /\
 Rabs (fp32_word_real (attention_output width score value tiles)-
      attention_mean (attention_count width tiles) score (fun j=>fp32_word_real (value j))) <=
 attention_relative*attention_mean (attention_count width tiles) score (fun j=>Rabs (fp32_word_real (value j)))+
 attention_absolute.
Proof. intros; eapply (attention_row_output_bounded 1); try eassumption; lra. Qed.

Lemma attention_divide : forall n d X D A K B,
 attention_close n X A K B -> attention_close d D D K B ->
 1<=D -> A<=D -> 1<=K<=1+18/10000 -> 0<=B<=1/10^40 ->
 policy_finite (policy_divide n d) /\
 Rabs (fp32_word_real (policy_divide n d)-X/D)<=attention_relative*(A/D)+attention_absolute.
Proof.
 intros n d X D A K B C Dclose Pos Mass Kg Bg.
 eapply attention_divide_bounded; try eassumption; lra.
Qed.
