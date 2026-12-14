(** * The direct e/sum normalization used by the GH200 L3 materialized graph. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicySums PolicySelection PolicyChains PolicySoftmax PolicySoftmaxWords.
From Kcert.Numerics.online Require Import ThreePass RowTail.
From Kcert.Numerics.attention Require Import SignedAccumulator Decomposed.
Open Scope R_scope.

Definition sdpa_direct_term n score j := policy_shifted_exp (score j) (three_maximum n score).
Definition sdpa_direct_probability n score j :=
 policy_divide (sdpa_direct_term n score j) (policy_add_fold (sdpa_direct_term n score) n).

Theorem sdpa_direct_probability_error : forall n score low i,
 (0<n<=16384)%nat -> (i<n)%nat ->
 (forall j,(j<n)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 policy_finite (sdpa_direct_probability n score i) /\
 Rabs (fp32_word_real (sdpa_direct_probability n score i)-row_exact n score i)<=
 (1/1000)*row_exact n score i + 1/45000000.
Proof.
 intros n score low i [N Size] I Row.
 set (m:=three_maximum n score).
 destruct (three_maximum_exact n score N ltac:(intros j J;apply Row;exact J)) as [Fin [Top [hit [Hit Eq]]]].
 fold m in Fin,Top,Eq.
 assert (Range:policy_row_max n score m 33).
 { split;[exact Fin|split;[exists hit;auto|]]. intros j J;destruct (Row j J) as [F R].
   destruct (Row hit Hit) as [_ H];pose proof (Top j J);split;[exact F|];lra. }
 set (t:=sdpa_direct_term n score);set (y:=fun j=>fp32_word_real (t j)).
 assert (Terms:forall j,(j<n)%nat -> policy_finite (t j) /\ 0<=y j<=2).
 { intros j J;destruct Range as [M [_ R]]. destruct (R j J) as [F [Less Span]].
   destruct (attention_shifted_weight _ _ F M ltac:(lra)) as [FT [YP E]].
   assert (Exp:exp (fp32_word_real (score j)-fp32_word_real m)<=1)
     by (rewrite <-exp_0;apply policy_exp_monotone;lra).
   cbn zeta in E,FT,YP. change (policy_finite (t j)) in FT;change (0<=y j) in YP.
   change (Rabs (y j - exp (fp32_word_real (score j)-fp32_word_real m)) <= attention_weight_error * exp (fp32_word_real (score j)-fp32_word_real m)) in E.
   apply Rabs_le_inv in E;unfold attention_weight_error in E;split;[exact FT|lra]. }
 assert (Count:INR n<=16384) by (apply le_INR in Size;replace (INR 16384) with 16384 in Size by (rewrite INR_IZR_INZ;vm_compute;reflexivity);exact Size).
 assert (Sum:0<=policy_sum n y<=INR n*2) by (split;[apply policy_sum_nonneg|apply policy_sum_bounded];intros;apply Terms;assumption).
 set (g:=(1+fp32_u)^n).
 assert (G:1<=g<=1+98/100000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u n ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)) as B.
   assert (INR n*fp32_u/(1-INR n*fp32_u)<=98/100000) by (apply row_div_le;rewrite fp32_u_value;lra);lra. }
 assert (Mag:g*policy_sum n y<=g*(16384*2)) by (apply Rmult_le_compat_l;lra).
 destruct (policy_add_fold_error t y y 0 0 n ltac:(lra) ltac:(lra)
   ltac:(intros;apply Terms;assumption) ltac:(intros;rewrite Rabs_pos_eq;[lra|apply Terms;assumption])
   ltac:(intros;unfold y;rewrite Rminus_diag,Rabs_R0;lra)
   ltac:(fold g;unfold policy_overflow;lra)) as [SF SE].
 set (den:=policy_add_fold t n).
 change (policy_finite den) in SF;fold g in SE.
 assert (Close:policy_row_sum_close n score m den (98/100000)).
 { unfold policy_row_sum_close;change (Rabs (fp32_word_real den-policy_sum n y)<=(98/100000)*policy_sum n y).
   change (Rabs (fp32_word_real den-policy_sum n y)<=(g*(1+0)-1)*policy_sum n y+INR n*g*0) in SE.
   eapply Rle_trans;[exact SE|]. rewrite !Rmult_0_r,Rplus_0_r,Rplus_0_r,Rmult_1_r;apply Rmult_le_compat_r;lra. }
 set (cl:=policy_term_low 33);set (ch:=policy_term_high 33).
 assert (CL:0<=cl<=3/1000000) by (unfold cl,policy_term_low,policy_exp_relative;rewrite fp32_u_value;lra).
 assert (CH:0<=ch<=3/1000000) by (unfold ch,policy_term_high,policy_exp_relative;rewrite fp32_u_value;lra).
 pose proof (pos_INR n).
 assert (Floor:0<=INR n*policy_exp_floor<=1/10^30) by (rewrite policy_exp_floor_value;cbn [pow];lra).
 assert (HI:policy_softmax_high cl ch (98/100000) policy_exp_floor n <= 1+99/100000).
 { unfold policy_softmax_high;apply row_div_le;lra. }
 assert (LO:1-99/100000 <= policy_softmax_low cl ch (98/100000)).
 { unfold policy_softmax_low;apply row_le_div;lra. }
 destruct (policy_softmax_computed n score m 33 den (98/100000) i I Range ltac:(rewrite fp32_u_value;lra)
   ltac:(lra) ltac:(fold cl;lra) ltac:(fold cl ch;lra) SF Close) as [F B].
 split;[exact F|].
 eapply Rle_trans;[exact B|]. apply Rplus_le_compat.
 - change (policy_softmax_alpha cl ch (98/100000) policy_exp_floor n*row_exact n score i <= (1/1000)*row_exact n score i).
   apply Rmult_le_compat_r;[left;exact (policy_softmax_positive n (fun j=>fp32_word_real (score j)) _ N)|].
   unfold policy_softmax_alpha;apply Rmax_lub;rewrite fp32_u_value;lra.
 - unfold policy_softmax_beta;rewrite policy_exp_floor_value,policy_tiny_value;lra.
Qed.

From Kcert.Numerics.attention Require Import TiledRow RowOutput.

Definition sdpa_direct_reference n s v := policy_fma_chain (sdpa_direct_probability n s) v n.

Theorem sdpa_fused_vs_direct : forall width tiles score value low,
 (forall t,(t<tiles)%nat -> (0<width t)%nat) -> (0<tiles<=256)%nat ->
 (attention_count width tiles<=16384)%nat -> attention_inputs width tiles score value low ->
 let n:=attention_count width tiles in
 let fused:=attention_output width score value tiles in let staged:=sdpa_direct_reference n score value in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=62/10000.
Proof.
 intros width tiles score value low W [T U] Size Inputs n fused staged.
 pose proof (attention_count_pos width tiles T W) as N;fold n in N,Size.
 destruct (attention_row_output width tiles score value low W (conj T U) Size Inputs) as [F B].
 destruct (attention_pv_error n score (sdpa_direct_probability n score) value (conj N Size)
   ltac:(intros j J;apply (sdpa_direct_probability_error n score low);[auto|exact J|intros;split;apply Inputs;assumption])
   ltac:(intros j J;apply Inputs;exact J)) as [S E].
 fold n fused in F,B;change (policy_finite staged) in S.
 change (Rabs (fp32_word_real staged - attention_mean n score (fun j=>fp32_word_real (value j))) <= 24/10000) in E.
 split;[exact F|split;[exact S|]].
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

(** _safe_softmax selects zero only when the computed row maximum equals
    -infinity. The range contract makes that branch unreachable. *)
From Kcert.Spec.ir Require Import FloatingConversions.
Definition sdpa_safe_probability n score j :=
 let m:=three_maximum n score in
 if (policy_compare FloatOrderedLessEqual m policy_negative_infinity &&
     policy_compare FloatOrderedLessEqual policy_negative_infinity m)%bool
 then 0%Z else sdpa_direct_probability n score j.

Lemma sdpa_safe_finite : forall n score, (0<n)%nat ->
 (forall j,(j<n)%nat -> policy_finite (score j)) ->
 forall j,sdpa_safe_probability n score j=sdpa_direct_probability n score j.
Proof.
 intros n score N Fin j;unfold sdpa_safe_probability.
 destruct (three_maximum_exact n score N Fin) as [M _].
 rewrite policy_compare_above_negative_infinity by exact M;reflexivity.
Qed.

From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Numerics.attention Require Import Tile64 StrictScore SharedTile.
Open Scope R_scope.
Theorem sdpa_dense_materialized_row : forall keys d q k v,
 (0<keys<=16384)%nat -> (d<=128)%nat ->
 (forall j i,(j<keys)%nat -> (i<d)%nat ->
   value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k j i)=true) ->
 (forall j,(j<keys)%nat -> value_premise_wordb 0 (v j)=true) ->
 let score j:=policy_fma_chain q (k j) d in
 let fused:=attention_output (sdpa_key_width keys) score v (sdpa_tiles keys) in
 let staged:=policy_fma_chain (sdpa_safe_probability keys score) v keys in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=62/10000.
Proof.
 intros keys d q k v K D QK V score fused staged.
 assert (Inputs:forall j,(j<keys)%nat -> policy_finite (score j) /\ -16<=fp32_word_real (score j)<=17 /\
   policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1).
 { intros j J;destruct (sdpa_strict_score d q (k j) None D ltac:(intros i I;apply QK;assumption)
     ltac:(discriminate)) as [F Range].
   destruct (sdpa_value_premise 0 (v j) (V j J)) as [Fin Bound];cbn [sdpa_scaled_score] in F, Range.
   change (Rabs (fp32_word_real (v j))<=713623846352979940529142984724747568191373312 * /713623846352979940529142984724747568191373312) in Bound.
   unfold score;repeat split;try apply F;try apply Fin;lra. }
 destruct (sdpa_tile_geometry keys K) as [T [W Count]].
 pose proof (sdpa_fused_vs_direct (sdpa_key_width keys) (sdpa_tiles keys) score v (-16)
   ltac:(intros;apply W;assumption) T ltac:(rewrite Count;lia)
   ltac:(unfold attention_inputs;rewrite Count;replace (-16+33) with 17 by lra;exact Inputs)) as B.
 cbn zeta in B;rewrite Count in B.
 assert (Same:staged=sdpa_direct_reference keys score v).
 { apply sdpa_fma_ext;intros j J;split;[apply sdpa_safe_finite;[lia|intros;apply Inputs;assumption]|reflexivity]. }
 rewrite Same;exact B.
Qed.

Theorem sdpa_strict_direct_prefix : forall causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 let live:=sdpa_live_keys causal keys row in
 (forall j i,(j<live)%nat -> (i<d)%nat ->
   value_premise_wordb (-2) (q i)=true /\ value_premise_wordb (-2) (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let score:=sdpa_scaled_score scale (fun j=>policy_fma_chain q (k j) d) in
 let fused:=attention_output (sdpa_key_width live) score v (sdpa_tiles live) in
 let staged:=policy_fma_chain (sdpa_safe_probability live score) v live in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=62/10000.
Proof.
 intros causal keys row d scale q k v K D Scale live QK V score fused staged.
 assert (L:(0<live<=16384)%nat) by (unfold live,sdpa_live_keys;destruct causal;lia).
 assert (H:forall j,(j<live)%nat -> policy_finite (score j) /\ -16<=fp32_word_real (score j)<= -16+33 /\
    policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1).
 { intros j J;destruct (sdpa_strict_score d q (k j) scale D ltac:(intros;apply QK;assumption) Scale) as [F B].
   destruct (sdpa_value_premise 0 _ (V _ J)) as [Fin Bound].
   change (Rabs (fp32_word_real (v j))<=713623846352979940529142984724747568191373312 * /713623846352979940529142984724747568191373312) in Bound.
   destruct scale;cbn [sdpa_scaled_score] in F,B;unfold score;cbn [sdpa_scaled_score];repeat split;try apply F;try apply Fin;lra. }
 destruct (sdpa_tile_geometry live L) as [T [W Count]].
 pose proof (sdpa_fused_vs_direct (sdpa_key_width live) (sdpa_tiles live) score v (-16)
   ltac:(intros;apply W;assumption) T ltac:(rewrite Count;lia)
   ltac:(unfold attention_inputs;rewrite Count;exact H)) as B.
 cbn zeta in B;rewrite Count in B.
 assert (Same:staged=sdpa_direct_reference live score v).
 { apply sdpa_fma_ext;intros j J;split;[apply sdpa_safe_finite;[lia|intros;apply H;assumption]|reflexivity]. }
 rewrite Same;exact B.
Qed.
