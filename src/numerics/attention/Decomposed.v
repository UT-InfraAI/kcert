(** * Fused versus materialized attention on the same FP32 score words.

    The reference forms a max, shifted exponentials, their FP32 sum, one
    reciprocal, a probability vector and an ordered PV contraction. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproximation
 PolicyOperations PolicySums PolicySoftmax PolicyChains.
From Kcert.Numerics.online Require Import ThreePass RowTail ExpContract.
From Kcert.Numerics.attention Require Import SignedAccumulator TiledRow RowOutput.
Open Scope R_scope.

Lemma attention_mean_probabilities : forall n s v,
 attention_mean n s v = policy_sum n (fun j => row_exact n s j * v j).
Proof.
 intros n s v; unfold attention_mean, attention_mass, row_exact.
 assert (D:policy_sum n (fun j=>exp (fp32_word_real (s j)-0)*1)=policy_sum n (fun j=>exp (fp32_word_real (s j))))
  by (apply policy_sum_ext;intros;rewrite Rminus_0_r;ring).
 rewrite D;unfold Rdiv;rewrite Rmult_comm,<-policy_sum_scale.
 apply policy_sum_ext;intros;rewrite Rminus_0_r;ring.
Qed.

(** The exact row is a convex combination even when the stored values
    have an independent, non-unit magnitude bound. *)
Lemma attention_mean_magnitude : forall n score value radius, (0<n)%nat ->
 (forall j,(j<n)%nat -> Rabs (value j)<=radius) ->
 attention_mean n score (fun j=>Rabs (value j))<=radius.
Proof.
 intros n score value radius Pos Bound;rewrite attention_mean_probabilities.
 rewrite <-Rmult_1_r with (r:=radius).
 rewrite <- (policy_softmax_sum n (fun j=>fp32_word_real (score j)) Pos).
 change (policy_sum n (fun j => row_exact n score j * Rabs (value j))
    <= radius * policy_sum n (row_exact n score)).
 rewrite <-policy_sum_scale;apply policy_sum_le;intros j J.
 rewrite Rmult_comm with (r1:=radius);apply Rmult_le_compat_l.
 - left; exact (policy_softmax_positive n (fun i=>fp32_word_real (score i)) j Pos).
 - apply Bound; exact J.
Qed.

Lemma attention_mean_score_error : forall n score rounded value radius delta,
 (0<n)%nat -> 0<=radius -> 0<delta<1 ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 (forall j,(j<n)%nat -> Rabs (value j)<=radius) ->
 Rabs (attention_mean n rounded value - attention_mean n score value)
   <= (2*radius)*(delta/(2-delta)).
Proof.
 intros n score rounded value radius delta N R D S V.
 pose proof (policy_softmax_weighted_perturbation n
  (fun j=>fp32_word_real (score j)) (fun j=>fp32_word_real (rounded j))
  value delta (-radius) radius N ltac:(lra) S
  ltac:(intros;apply Rabs_le_inv;apply V;assumption)) as E.
 rewrite !attention_mean_probabilities; unfold row_exact, policy_softmax, policy_exp_sum in *.
 eapply Rle_trans;[exact E|].
 replace (radius- -radius) with (2*radius) by ring.
 rewrite Rmult_comm; apply Rmult_le_compat_l; [lra|apply policy_tanh_half_bound; lra].
Qed.

Lemma attention_reference_probability : forall n s j,
 (0<n<=16384)%nat -> row_finite n s -> (j<n)%nat ->
 let prob := three_output policy_exp n s j in
 policy_finite prob /\ Rabs (fp32_word_real prob-row_exact n s j) <=
 (1/1000)*row_exact n s j + 1/45000000.
Proof.
 intros n s j [N Size] Fin J prob.
 assert (Nreal:INR n<=16384) by (apply le_INR in Size;replace (INR 16384) with 16384 in Size by (rewrite INR_IZR_INZ;vm_compute;reflexivity);exact Size).
 pose proof (le_INR _ _ (Nat.le_pred_l n)) as Pred.
 assert (Count:INR n <= exp (INR 14)).
 { pose proof (exp_ineq1_le 1) as One.
   replace (INR 14) with (INR 14*1) by ring;rewrite exp_natural_multiple.
   eapply Rle_trans with (2^14);[cbn [pow];lra|apply pow_incr;lra]. }
 set (c:=three_load policy_exp_relative n 14).
 assert (C:0<=c<=98/100000).
 { unfold c,three_load,policy_exp_relative,row_sum_tiny;rewrite fp32_u_value.
   pose proof (pos_INR (Nat.pred n)); replace (INR 14) with 14 by (rewrite INR_IZR_INZ;reflexivity);lra. }
 destruct (three_softmax_bound _ _ _ _ _ _ approx_exp_contract N Count ltac:(fold c;lra) Fin J) as [F B].
 fold c in B;split;[exact F|].
 set (k:=(1+fp32_u)^2*(1+policy_exp_relative)/(1-c)).
 assert (K: k<=1+1/1000).
 { unfold k;apply row_div_le;[lra|]. unfold policy_exp_relative;rewrite fp32_u_value;cbn [pow];lra. }
 assert (A:row_absolute policy_exp_relative c<=1/45000000).
 { unfold row_absolute;fold k;rewrite fp32_u_value;lra. }
 assert (P:0<=row_exact n s j) by (left;exact (policy_softmax_positive n (fun j=>fp32_word_real (s j)) _ N)).
 eapply Rle_trans;[exact B|];apply Rplus_le_compat;[|exact A].
 apply Rmult_le_compat_r;[exact P|unfold row_relative;fold k;lra].
Qed.

Definition attention_reference n s v := policy_fma_chain (three_output policy_exp n s) v n.

Lemma attention_pv_error_bounded : forall radius n s prob v, 1<=radius<=4 ->
 (0<n<=16384)%nat ->
 (forall j,(j<n)%nat -> policy_finite (prob j) /\
   Rabs (fp32_word_real (prob j)-row_exact n s j)<=(1/1000)*row_exact n s j+1/45000000) ->
 (forall j,(j<n)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 policy_finite (policy_fma_chain prob v n) /\
 Rabs (fp32_word_real (policy_fma_chain prob v n) - attention_mean n s (fun j=>fp32_word_real (v j))) <= (24/10000)*radius.
Proof.
 intros radius n s prob v Radius [N Size] Prob V;rewrite attention_mean_probabilities.
 set (p:=row_exact n s) in *.
 assert (Pos:forall j,0<=p j) by (intros;left;exact (policy_softmax_positive n (fun j=>fp32_word_real (s j)) _ N)).
 assert (Sum:policy_sum n p=1) by (exact (policy_softmax_sum n (fun j=>fp32_word_real (s j)) N)).
 assert (Count:INR n<=16384) by (apply le_INR in Size;replace (INR 16384) with 16384 in Size by (rewrite INR_IZR_INZ;vm_compute;reflexivity);exact Size).
 set (vreal:=fun j=>fp32_word_real (v j)).
 assert (Norm:policy_product_abs prob v n<=radius*(1+1/1000+INR n/45000000)).
 { unfold policy_product_abs;apply Rle_trans with (policy_sum n (fun j=>radius*((1+1/1000)*p j+1/45000000))).
   - apply policy_sum_le;intros j J;destruct (Prob j J) as [_ B];destruct (V j J) as [_ Hv].
     rewrite Rabs_mult;pose proof (attention_abs_from_error (fp32_word_real (prob j)) (p j)) as Sz.
     rewrite (Rabs_pos_eq (p j)) in Sz by apply Pos.
     eapply Rle_trans with (((1+1/1000)*p j+1/45000000)*radius).
     + apply Rmult_le_compat; try apply Rabs_pos; lra.
     + right; ring.
   - rewrite policy_sum_scale,policy_sum_plus,policy_sum_scale,policy_sum_const,Sum;lra. }
 assert (Pert:Rabs (policy_product_sum prob v n-policy_sum n (fun j=>p j*vreal j))<=radius*(1/1000+INR n/45000000)).
 { unfold policy_product_sum;rewrite <-policy_softmax_sum_minus.
   eapply Rle_trans with (policy_sum n (fun j=>radius*((1/1000)*p j+1/45000000))).
   - apply policy_sum_abs_le;intros j J.
     replace (fp32_word_real (prob j)*fp32_word_real (v j)-p j*vreal j)
       with ((fp32_word_real (prob j)-p j)*vreal j) by (unfold vreal;ring).
     rewrite Rabs_mult;destruct (V j J) as [_ Hv];fold (vreal j) in Hv.
     destruct (Prob j J) as [_ B]; rewrite Rmult_comm with (r1:=radius).
     apply Rmult_le_compat; try apply Rabs_pos; assumption.
   - rewrite policy_sum_scale,policy_sum_plus,policy_sum_scale,policy_sum_const,Sum;lra. }
 set (g:=(1+fp32_u)^n).
 assert (G:1<=g<=1+1/1000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u n ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)) as Bound.
   assert (Ratio:INR n*fp32_u/(1-INR n*fp32_u)<=1/1000) by
      (apply row_div_le;rewrite fp32_u_value;lra);lra. }
 assert (Mag:g*policy_product_abs prob v n<=g*(4*(1+1/1000+16384/45000000))) by (apply Rmult_le_compat_l;[lra|];eapply Rle_trans;[exact Norm|];nra).
 assert (MassCap:policy_product_abs prob v n <= (1+1/1000+16384/45000000)*radius).
 { eapply Rle_trans;[exact Norm|]; rewrite (Rmult_comm (1+1/1000+16384/45000000) radius); apply Rmult_le_compat_l; lra. }
 assert (Abs:(g-1)*policy_product_abs prob v n <= (1/1000)*(1+1/1000+16384/45000000)*radius).
 { eapply Rle_trans with ((g-1)*((1+1/1000+16384/45000000)*radius)).
   - apply Rmult_le_compat_l; lra.
   - rewrite <-Rmult_assoc; apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra. }
 pose proof (pos_INR n).
 assert (Tiny:(INR n+1)*g*policy_tiny<=1/1000000).
 { rewrite policy_tiny_value;eapply Rle_trans with ((16384+1)*(1+1/1000)* _).
   apply Rmult_le_compat_r;[lra|apply Rmult_le_compat;lra]. lra. }
 destruct (policy_fma_chain_error prob v n ltac:(intros j J;split;[apply Prob|apply V];exact J)
   ltac:(fold g;unfold policy_overflow;lra)) as [F E].
 split;[exact F|]. fold g in E. fold vreal.
 set (a:=fp32_word_real (policy_fma_chain prob v n)) in *.
 set (b:=policy_product_sum prob v n) in *.
 set (y:=policy_sum n (fun j=>p j*vreal j)) in *.
 change (Rabs (a-y)<=(24/10000)*radius).
 replace (a-y) with ((a-b)+(b-y)) by ring;eapply Rle_trans;[apply Rabs_triang|].
 assert (INR n*g*policy_tiny <= (INR n+1)*g*policy_tiny)
   by (apply Rmult_le_compat_r;[rewrite policy_tiny_value;lra|apply Rmult_le_compat_r;lra]).
 assert (PertCap: Rabs (b-y)<=radius*(1/1000+16384/45000000)).
 { eapply Rle_trans; [exact Pert|]; apply Rmult_le_compat_l; lra. }
 lra.
Qed.

Lemma attention_pv_error : forall n s prob v,
 (0<n<=16384)%nat ->
 (forall j,(j<n)%nat -> policy_finite (prob j) /\
   Rabs (fp32_word_real (prob j)-row_exact n s j)<=(1/1000)*row_exact n s j+1/45000000) ->
 (forall j,(j<n)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1) ->
 policy_finite (policy_fma_chain prob v n) /\
 Rabs (fp32_word_real (policy_fma_chain prob v n) - attention_mean n s (fun j=>fp32_word_real (v j))) <= 24/10000.
Proof.
 intros n s prob v Size P V.
 destruct (attention_pv_error_bounded 1 n s prob v ltac:(lra) Size P V) as [F E].
 split; [exact F|lra].
Qed.

Lemma attention_reference_error : forall n s v,
 (0<n<=16384)%nat -> row_finite n s ->
 (forall j,(j<n)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1) ->
 policy_finite (attention_reference n s v) /\
 Rabs (fp32_word_real (attention_reference n s v) - attention_mean n s (fun j=>fp32_word_real (v j))) <= 24/10000.
Proof.
 intros n s v Size Fin V;unfold attention_reference.
 apply attention_pv_error;[exact Size| |exact V].
 intros j J;apply attention_reference_probability;assumption.
Qed.

Theorem attention_fused_vs_decomposed : forall width tiles score value low,
 (forall t,(t<tiles)%nat -> (0<width t)%nat) -> (0<tiles<=256)%nat ->
 (attention_count width tiles<=16384)%nat -> attention_inputs width tiles score value low ->
 let n:=attention_count width tiles in
 let fused:=attention_output width score value tiles in let staged:=attention_reference n score value in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=62/10000.
Proof.
 intros width tiles score value low W [T U] Size Inputs n fused staged.
 pose proof (attention_count_pos width tiles T W) as N;fold n in N,Size.
 destruct (attention_row_output width tiles score value low W (conj T U) Size Inputs) as [F B].
 destruct (attention_reference_error n score value (conj N Size) ltac:(intros j J;apply Inputs;exact J)
   ltac:(intros j J;apply Inputs;exact J)) as [S E].
 fold n fused in F,B;fold staged in S,E;split;[exact F|split;[exact S|]].
 assert (A:attention_mean n score (fun j=>Rabs (fp32_word_real (value j)))<=1).
 { rewrite attention_mean_probabilities;replace 1 with (policy_sum n (row_exact n score)) by (exact (policy_softmax_sum n (fun j=>fp32_word_real (score j)) N)).
   apply policy_sum_le;intros j J. destruct (Inputs j J) as [_ [_ [_ V]]].
   pose proof (policy_softmax_positive n (fun i=>fp32_word_real (score i)) j N) as P.
   change (0<row_exact n score j) in P; nra. }
 set (r:=attention_mean n score (fun j=>fp32_word_real (value j))) in *.
 replace (fp32_word_real fused-fp32_word_real staged) with ((fp32_word_real fused-r)+(r-fp32_word_real staged)) by ring.
 eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_minus_sym with (x:=r).
 unfold attention_relative,attention_absolute in B;cbn [pow] in B;lra.
Qed.

(** Separate the rounded output, score perturbation, and materialized-source
    error.  The final term can model either an ordered or a split-product PV. *)
Theorem attention_perturbed_output_error : forall keys score rounded v radius delta reference_error fused staged,
 (0<keys)%nat -> 1<=radius<=4 -> 0<delta<1 ->
 (forall j,(j<keys)%nat -> Rabs (fp32_word_real (v j))<=radius) ->
 (forall j,(j<keys)%nat -> Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 Rabs (fp32_word_real fused - attention_mean keys rounded (fun j=>fp32_word_real (v j)))
   <= attention_relative*attention_mean keys rounded (fun j=>Rabs (fp32_word_real (v j)))+attention_absolute ->
 Rabs (fp32_word_real staged - attention_mean keys score (fun j=>fp32_word_real (v j)))<=reference_error ->
 Rabs (fp32_word_real fused - fp32_word_real staged)
   <= attention_relative*radius + attention_absolute + (2*radius)*(delta/(2-delta)) + reference_error.
Proof.
 intros keys score rounded v radius delta referr fused staged N R D V S F E.
 pose proof (attention_mean_magnitude keys rounded (fun j=>fp32_word_real (v j)) radius N V) as A.
 pose proof (attention_mean_score_error keys score rounded (fun j=>fp32_word_real (v j)) radius delta N ltac:(lra) D S V) as M.
 apply Rabs_le_inv in F,E,M;apply Rabs_le.
 unfold attention_relative in *; lra.
Qed.
