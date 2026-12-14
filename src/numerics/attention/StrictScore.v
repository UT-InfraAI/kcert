(** * Operand contract for the strict scalar QK FMA chain.

    Bounding the operands before launch avoids materializing logits to check
    their range. Both signed and subnormal operands are permitted. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingUnits
 PolicyOperations PolicySums PolicyChains.
From Kcert.Numerics.attention Require Import Tile64 TiledRow RowOutput Decomposed.
Open Scope R_scope.

Lemma sdpa_value_premise : forall power w,
 value_premise_wordb power w=true ->
 policy_finite w /\ Rabs (fp32_word_real w) <= IZR (2^(power+149)) * bpow radix2 (-149).
Proof.
 intros power w;unfold value_premise_wordb.
 destruct (floating_finite_units Binary32 w) as [u|] eqn:Units;[|discriminate].
 intros Check;apply Z.ltb_lt in Check;apply IZR_lt in Check.
 destruct (finite_units_reference _ _ _ Units) as [F V];split.
 - split;[exact (finite_units_valid _ _ _ Units)|exact F].
 - change (fp32_word_real w=IZR u*bpow radix2 (-149)) in V.
   rewrite V,Rabs_mult,Rabs_pos_eq with (x:=bpow _ _),<-abs_IZR by (left;apply bpow_gt_0).
   apply Rmult_le_compat_r;[left;apply bpow_gt_0|lra].
Qed.

Lemma sdpa_strict_dot : forall d q k, (d<=128)%nat ->
 (forall i,(i<d)%nat -> policy_finite (q i) /\ Rabs (fp32_word_real (q i))<=1/4 /\
   policy_finite (k i) /\ Rabs (fp32_word_real (k i))<=1/4) ->
 policy_finite (policy_fma_chain q k d) /\ Rabs (fp32_word_real (policy_fma_chain q k d))<=9.
Proof.
 intros d q k D H.
 assert (C:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);exact D).
 assert (P:policy_product_abs q k d <= INR d*(1/16)).
 { apply policy_sum_bounded;intros i I;destruct (H i I) as [_ [Q [_ K]]].
   rewrite Rabs_mult;eapply Rle_trans with ((1/4)*(1/4));[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
 assert (S:Rabs (policy_product_sum q k d)<=policy_product_abs q k d).
 { apply policy_sum_abs_le;intros;right;reflexivity. }
 set (g:=(1+fp32_u)^d).
 assert (G:1<=g<=101/100).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u d ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)).
   assert (INR d*fp32_u/(1-INR d*fp32_u)<=1/100).
   { apply Rmult_le_reg_r with (1-INR d*fp32_u);[rewrite fp32_u_value;lra|].
     unfold Rdiv at 1;rewrite Rmult_assoc,Rinv_l by (rewrite fp32_u_value;lra);rewrite fp32_u_value;lra. }
   lra. }
 assert (M:g*policy_product_abs q k d<=g*8) by (apply Rmult_le_compat_l;lra).
 assert (E:(g-1)*policy_product_abs q k d<=(g-1)*8) by (apply Rmult_le_compat_l;lra).
 pose proof (pos_INR d) as D0.
 assert (Tiny:(INR d+1)*g<=129*(101/100)) by (apply Rmult_le_compat;lra).
 destruct (policy_fma_chain_error q k d ltac:(intros i I;destruct (H i I) as [Q [_ [K _]]];auto)
   ltac:(fold g;unfold policy_overflow;rewrite policy_tiny_value;lra)) as [F Bound].
 split;[exact F|]. fold g in Bound;rewrite policy_tiny_value in Bound.
 pose proof (SignedAccumulator.attention_abs_from_error (fp32_word_real (policy_fma_chain q k d)) (policy_product_sum q k d)).
 assert (INR d*g <= (INR d+1)*g) by (apply Rmult_le_compat_r;lra);lra.
Qed.

Theorem sdpa_strict_score : forall d q k scale,
 (d<=128)%nat -> (forall i,(i<d)%nat -> value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k i)=true) ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 let score:=sdpa_scaled_score scale (fun _=>policy_fma_chain q k d) O in
 policy_finite score /\ -16<=fp32_word_real score<=17.
Proof.
 intros d q k scale D Inputs Scale score.
 assert (Word:forall w,value_premise_wordb (-2) w=true -> policy_finite w /\ Rabs (fp32_word_real w)<=1/4).
 { intros w W;destruct (sdpa_value_premise (-2) w W) as [F B];split;[exact F|].
   change (Rabs (fp32_word_real w)<= 178405961588244985132285746181186892047843328 * /713623846352979940529142984724747568191373312) in B;lra. }
 destruct (sdpa_strict_dot d q k D ltac:(intros i I;destruct (Inputs i I) as [Q K];destruct (Word _ Q), (Word _ K);auto)) as [F B].
 unfold score,sdpa_scaled_score;destruct scale as [w|].
 - destruct (Scale w eq_refl) as [W V].
   assert (M:Rabs (fp32_word_real (policy_fma_chain q k d)*fp32_word_real w)<=9).
   { rewrite Rabs_mult;eapply Rle_trans with (9*1);[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
   destruct (policy_multiply_error _ _ F W ltac:(unfold policy_overflow;lra)) as [Fin [_ Err]].
   split;[exact Fin|];rewrite fp32_u_value,policy_tiny_value in Err; pose proof M as Mabs;apply Rabs_le_inv in Err,M;lra.
 - apply Rabs_le_inv in B;split;[exact F|lra].
Qed.

Theorem sdpa_strict_row : forall causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 let live:=sdpa_live_keys causal keys row in
 (forall j i,(j<live)%nat -> (i<d)%nat -> value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let score:=sdpa_scaled_score scale (fun j=>policy_fma_chain q (k j) d) in
 let fused:=attention_output (sdpa_key_width live) score v (sdpa_tiles live) in
 let staged:=attention_reference live score v in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=62/10000.
Proof.
 intros causal keys row d scale q k v [Row Size] D Scale live QK V score fused staged.
 apply (sdpa_tile64_row causal keys row scale (fun j=>policy_fma_chain q (k j) d) v (-16) Row Size).
 intros j J;destruct (sdpa_strict_score d q (k j) scale D ltac:(intros i I;apply QK;assumption) Scale) as [F Range].
 destruct (sdpa_value_premise 0 (v j) (V j J)) as [Fin Bound].
 change (Rabs (fp32_word_real (v j))<=713623846352979940529142984724747568191373312 * /713623846352979940529142984724747568191373312) in Bound.
 destruct scale;cbn [sdpa_scaled_score] in F, Range |- *; repeat split; try apply F; try apply Fin; lra.
Qed.
