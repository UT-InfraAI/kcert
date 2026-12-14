(** TF32-RNA Q/K operands with an ordered FP32 FMA accumulator.
    Includes signed subnormal inputs. No tensor-core error premise is used. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOperands.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingUnits
 PolicyOperations PolicySums PolicySelection PolicyChains PolicySoftmax PolicySoftmaxWords.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Policy.
From Kcert.Numerics.online Require Import RowTail ThreePass.
From Kcert.Numerics.attention Require Import SignedAccumulator RowOutput StrictScore Tile64 Decomposed DirectSoftmax SharedTile.
Open Scope R_scope.

(** The load, i32 add, mask and bitcast in the printer implement the RNA
    operation on every input admitted by the operand range. *)
Lemma sdpa_tf_staging_graph : forall raw, value_premise_wordb (-2) raw=true ->
 Z.land ((raw+4096) mod 4294967296) 4294959104 = tf32_rna_word raw.
Proof.
 intros raw H;destruct (sdpa_value_premise _ _ H) as [[Valid _] _].
 pose proof (value_premise_small (-2) raw ltac:(lia) H) as S.
 pose proof (tc_small_not_nan _ Valid S) as Nan.
 pose proof (tf32_non_nan_bound _ Valid Nan) as NoWrap.
 change (raw+4096<4294967296)%Z in NoWrap;change (0<=raw<4294967296)%Z in Valid.
 rewrite Z.mod_small by lia;unfold tf32_rna_word;rewrite Nan;reflexivity.
Qed.

Lemma sdpa_rna_input : forall w,value_premise_wordb (-2) w=true ->
 policy_finite w /\ Rabs (fp32_word_real w)<=1/4 /\ policy_finite (tf32_rna_word w) /\
 Rabs (fp32_word_real (tf32_rna_word w))<=251/1000 /\
 Rabs (fp32_word_real w-fp32_word_real (tf32_rna_word w))<=123/1000000.
Proof.
 intros w H;destruct (sdpa_value_premise _ _ H) as [F B].
 change (Rabs (fp32_word_real w)<=178405961588244985132285746181186892047843328 * /713623846352979940529142984724747568191373312) in B.
 pose proof (value_premise_small (-2) w ltac:(lia) H) as S.
 pose proof (sg_rna_real _ (proj1 F) S) as E;unfold sg_residual,sg_delta,sg_tau in E.
 change (bpow radix2 (-137)) with (/174224571863520493293247799005065324265472) in E.
 destruct (sw_rna_units _ (proj1 F) S) as [p [j [_ [U _]]]].
 destruct (finite_units_reference _ _ _ U) as [RF _].
 assert (A:Rabs (fp32_word_real (tf32_rna_word w)) <=
           Rabs (fp32_word_real w)+Rabs (fp32_word_real w-fp32_word_real (tf32_rna_word w))).
 { rewrite Rabs_minus_sym;replace (fp32_word_real (tf32_rna_word w)) with
    (fp32_word_real w+(fp32_word_real (tf32_rna_word w)-fp32_word_real w)) at 1 by ring;apply Rabs_triang. }
 repeat split;try apply F;try apply RF;try apply (finite_units_valid _ _ _ U);lra.
Qed.

Lemma sdpa_small_chain : forall q k d,(d<=128)%nat ->
 (forall i,(i<d)%nat -> policy_finite (q i) /\ Rabs (fp32_word_real (q i))<=251/1000 /\
                        policy_finite (k i) /\ Rabs (fp32_word_real (k i))<=251/1000) ->
 policy_finite (policy_fma_chain q k d) /\
 Rabs (fp32_word_real (policy_fma_chain q k d)-policy_product_sum q k d)<=1/10000 /\
 Rabs (fp32_word_real (policy_fma_chain q k d))<=9.
Proof.
 intros q k d D H;apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (pos_INR d) as Pos.
 assert (P:policy_product_abs q k d<=INR d*(251/1000* (251/1000))).
 { apply policy_sum_bounded;intros i I;destruct (H _ I) as [_ [Q [_ K]]].
   rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;assumption. }
 assert (A:Rabs (policy_product_sum q k d)<=policy_product_abs q k d)
   by (apply policy_sum_abs_le;intros;right;reflexivity).
 assert (AP:0<=policy_product_abs q k d) by (pose proof (Rabs_pos (policy_product_sum q k d));lra).
 set (g:=(1+fp32_u)^d).
 assert (G:1<=g<=1+1/100000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u d ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)).
   assert (INR d*fp32_u/(1-INR d*fp32_u)<=1/100000).
   { apply Rmult_le_reg_r with (1-INR d*fp32_u);[rewrite fp32_u_value;lra|].
     unfold Rdiv at 1;rewrite Rmult_assoc,Rinv_l by (rewrite fp32_u_value;lra);rewrite fp32_u_value;lra. } lra. }
 assert (B:g*policy_product_abs q k d<=(1+1/100000)*9) by (apply Rmult_le_compat;lra).
 assert (E:(g-1)*policy_product_abs q k d<=1/100000*9) by (apply Rmult_le_compat;lra).
 assert (T:(INR d+1)*g<=129*(1+1/100000)) by (apply Rmult_le_compat;lra).
 destruct (policy_fma_chain_error q k d ltac:(intros i I;destruct (H _ I) as [Q [_ [K _]]];auto)
    ltac:(fold g;unfold policy_overflow;rewrite policy_tiny_value;lra)) as [F Err].
 fold g in Err;rewrite policy_tiny_value in Err.
 pose proof (SignedAccumulator.attention_abs_from_error (fp32_word_real (policy_fma_chain q k d)) (policy_product_sum q k d)).
 assert (INR d*g<=(INR d+1)*g) by (apply Rmult_le_compat_r;lra).
 split;[exact F|split;lra].
Qed.

Definition sdpa_tf_score d q k := policy_fma_chain (fun i=>tf32_rna_word (q i)) (fun i=>tf32_rna_word (k i)) d.

Lemma sdpa_tf_score_error : forall d q k,(d<=128)%nat ->
 (forall i,(i<d)%nat -> value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k i)=true) ->
 let strict:=policy_fma_chain q k d in let rounded:=sdpa_tf_score d q k in
 policy_finite rounded /\ Rabs (fp32_word_real rounded)<=9 /\
 Rabs (fp32_word_real rounded-fp32_word_real strict)<=81/10000.
Proof.
 intros d q k D W strict rounded.
 set (qr:=fun i=>tf32_rna_word (q i));set (kr:=fun i=>tf32_rna_word (k i)).
 destruct (sdpa_small_chain q k d D ltac:(intros i I;destruct (W i I) as [Q K];
   destruct (sdpa_rna_input _ Q) as [F [B _]],(sdpa_rna_input _ K) as [G [C _]];split;[exact F|split;[lra|split;[exact G|lra]]])) as [S [Es _]].
 destruct (sdpa_small_chain qr kr d D ltac:(intros i I;destruct (W i I) as [Q K];
   destruct (sdpa_rna_input _ Q) as [_ [_ [F [B _]]]],(sdpa_rna_input _ K) as [_ [_ [G [C _]]]];auto)) as [R [Er Br]].
 change (policy_finite rounded) in R;change (Rabs (fp32_word_real rounded)<=9) in Br.
 split;[exact R|split;[exact Br|]].
 set (X:=policy_product_sum q k d);set (Y:=policy_product_sum qr kr d).
 fold X strict in Es;change (Rabs (fp32_word_real rounded-Y)<=1/10000) in Er.
 assert (E:Rabs (Y-X)<=INR d*(123/1000000*(251/1000+1/4))).
 { unfold X,Y,policy_product_sum;rewrite <-policy_softmax_sum_minus.
   eapply Rle_trans;[apply policy_sum_abs_le;intros;right;reflexivity|].
   apply policy_sum_bounded;intros i I;destruct (W i I) as [Q K].
   destruct (sdpa_rna_input _ Q) as [_ [Bq [_ [_ Eq]]]], (sdpa_rna_input _ K) as [_ [_ [_ [Bk Ek]]]].
   change (Rabs (fp32_word_real (kr i))<=251/1000) in Bk.
   change (Rabs (fp32_word_real (q i)-fp32_word_real (qr i))<=123/1000000) in Eq.
   change (Rabs (fp32_word_real (k i)-fp32_word_real (kr i))<=123/1000000) in Ek.
   set (a:=fp32_word_real (q i)) in *;set (b:=fp32_word_real (k i)) in *.
   set (c:=fp32_word_real (qr i)) in *;set (f:=fp32_word_real (kr i)) in *.
   replace (c*f-a*b) with (-(a-c)*f+a*(-(b-f))) by ring.
   eapply Rle_trans;[apply Rabs_triang|];rewrite !Rabs_mult,!Rabs_Ropp.
   assert (Rabs (a-c)*Rabs f<=123/1000000*(251/1000)) by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
   assert (Rabs a*Rabs (b-f)<=1/4*(123/1000000)) by (apply Rmult_le_compat;try apply Rabs_pos;assumption).
   lra. }
 apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity).
 apply Rabs_le_inv in Es,Er,E;apply Rabs_le;lra.
Qed.

Lemma sdpa_perturbed_materialized_row_bounded : forall radius keys score rounded v low delta budget,
 1<=radius<=4 ->
 0<delta<1 -> attention_relative*radius+attention_absolute+(2*radius)*(delta/(2-delta))+(24/10000)*radius<=budget ->
 (0<keys<=16384)%nat ->
 (forall j,(j<keys)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 (forall j,(j<keys)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<= low+33) ->
 (forall j,(j<keys)%nat -> policy_finite (rounded j) /\ (low<=fp32_word_real (rounded j)<= low+33) /\
   Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 let fused:=attention_output (sdpa_key_width keys) rounded v (sdpa_tiles keys) in
 let staged:=policy_fma_chain (sdpa_safe_probability keys score) v keys in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=budget.
Proof.
 intros radius keys score rounded v low delta budget Radius Delta Budget K Values Strict Scores fused staged.
 destruct (sdpa_tile_geometry keys K) as [T [W Count]].
 destruct (attention_row_output_bounded radius (sdpa_key_width keys) (sdpa_tiles keys) rounded v low ltac:(lra)
   ltac:(intros;apply W;assumption) T ltac:(rewrite Count;lia)
   ltac:(rewrite Count;intros j J;destruct (Scores _ J) as [F [B _]];
         split;[exact F|split;[exact B|apply Values;exact J]])) as [F B].
 rewrite Count in B;fold fused in F,B.
 destruct (attention_pv_error_bounded radius keys score (sdpa_safe_probability keys score) v Radius K
   ltac:(intros j J;rewrite sdpa_safe_finite by (try lia;intros;apply Strict;assumption);
         apply (sdpa_direct_probability_error keys score low);auto) Values) as [S E].
 change (policy_finite staged) in S;change (Rabs (fp32_word_real staged-attention_mean keys score (fun j=>fp32_word_real (v j)))<=(24/10000)*radius) in E.
 split;[exact F|split;[exact S|]].
 eapply Rle_trans;[|exact Budget].
 eapply attention_perturbed_output_error;try eassumption;
   [lia|intros;apply Values;lia|intros;apply Scores;assumption].
Qed.

Lemma sdpa_perturbed_materialized_row : forall keys score rounded v low delta budget,
 0<delta<1 -> 611/100000+2*(delta/(2-delta))<=budget ->
 (0<keys<=16384)%nat ->
 (forall j,(j<keys)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1) ->
 (forall j,(j<keys)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<= low+33) ->
 (forall j,(j<keys)%nat -> policy_finite (rounded j) /\ (low<=fp32_word_real (rounded j)<= low+33) /\
   Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 let fused:=attention_output (sdpa_key_width keys) rounded v (sdpa_tiles keys) in
 let staged:=policy_fma_chain (sdpa_safe_probability keys score) v keys in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=budget.
Proof.
 intros; eapply (sdpa_perturbed_materialized_row_bounded 1); try eassumption; unfold attention_relative,attention_absolute; cbn [pow]; lra.
Qed.

(** A constant scaling word operates after the score dot. For causal rows the
    decomposed reference uses the same structurally live key prefix. *)
Theorem sdpa_tf_scaled_prefix_row : forall causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 let live:=sdpa_live_keys causal keys row in
 (forall j i,(j<live)%nat -> (i<d)%nat ->
   value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let score:=sdpa_scaled_score scale (fun j=>policy_fma_chain q (k j) d) in
 let rounded:=sdpa_scaled_score scale (fun j=>sdpa_tf_score d q (k j)) in
 let fused:=attention_output (sdpa_key_width live) rounded v (sdpa_tiles live) in
 let staged:=policy_fma_chain (sdpa_safe_probability live score) v live in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=144/10000.
Proof.
 intros causal keys row d scale q k v K D Scale live QK V score rounded fused staged.
 apply (sdpa_perturbed_materialized_row _ _ _ _ (-16) (82/10000));[lra|lra| | | |].
 - unfold live,sdpa_live_keys;destruct causal;lia.
 - intros j J;destruct (sdpa_value_premise 0 _ (V _ J)) as [F B];split;[exact F|].
   change (Rabs (fp32_word_real (v j))<=713623846352979940529142984724747568191373312 * /713623846352979940529142984724747568191373312) in B;lra.
 - intros j J;destruct (sdpa_strict_score d q (k j) scale D ltac:(intros;apply QK;assumption) Scale) as [F B].
   destruct scale;cbn [sdpa_scaled_score] in F,B;unfold score;cbn [sdpa_scaled_score];split;[exact F|lra|exact F|lra].
 - intros j J;destruct (sdpa_tf_score_error d q (k j) D ltac:(intros;apply QK;assumption)) as [T [Bt Et]].
   destruct (sdpa_strict_score d q (k j) None D ltac:(intros;apply QK;assumption) ltac:(discriminate)) as [S Bs].
   cbn [sdpa_scaled_score] in S,Bs.
   unfold score,rounded;destruct scale as [w|];cbn [sdpa_scaled_score].
   + destruct (Scale w eq_refl) as [F B].
     assert (MulT:Rabs (fp32_word_real (sdpa_tf_score d q (k j))*fp32_word_real w)<=9).
     { rewrite Rabs_mult;eapply Rle_trans with (9*1);[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
     assert (MulS:Rabs (fp32_word_real (policy_fma_chain q (k j) d)*fp32_word_real w)<=17).
     { rewrite Rabs_mult;eapply Rle_trans with (17*1);[apply Rmult_le_compat;try apply Rabs_pos;try exact B;apply Rabs_le;lra|lra]. }
     destruct (policy_multiply_error _ _ T F ltac:(unfold policy_overflow;lra)) as [Tr [_ Ter]].
     destruct (policy_multiply_error _ _ S F ltac:(unfold policy_overflow;lra)) as [_ [_ Ser]].
     assert (DE:Rabs ((fp32_word_real (sdpa_tf_score d q (k j))-fp32_word_real (policy_fma_chain q (k j) d))*fp32_word_real w)<=81/10000).
     { rewrite Rabs_mult;eapply Rle_trans with (81/10000*1);[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
     rewrite fp32_u_value,policy_tiny_value in Ter,Ser;pose proof MulT as TRange;apply Rabs_le_inv in Ter,Ser,TRange,DE.
     rewrite Rmult_minus_distr_r in DE;split;[exact Tr|split;[lra|apply Rabs_le;lra]].
   + apply Rabs_le_inv in Bt;split;[exact T|split;lra].
Qed.

Theorem sdpa_tf_vs_strict_online : forall causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 let live:=sdpa_live_keys causal keys row in
 (forall j i,(j<live)%nat -> (i<d)%nat ->
   value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let word dot:=attention_output (sdpa_key_width live) (sdpa_scaled_score scale dot) v (sdpa_tiles live) in
 Rabs (fp32_word_real (word (fun j=>sdpa_tf_score d q (k j)))-
       fp32_word_real (word (fun j=>policy_fma_chain q (k j) d)))<=206/10000.
Proof.
 intros causal keys row d scale q k v K D Scale live QK V word.
 destruct (sdpa_tf_scaled_prefix_row causal keys row d scale q k v K D Scale QK V) as [_ [_ E]].
 destruct (sdpa_strict_direct_prefix causal keys row d scale q k v K D Scale QK V) as [_ [_ S]].
 fold live in E,S;cbn zeta in E,S;apply Rabs_le_inv in E,S;unfold word;apply Rabs_le;lra.
Qed.
