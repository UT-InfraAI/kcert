(** A wider caller contract for Q/K, with a compensating scale on the dot.
    Inputs below one with |scale| <= 1/8 stay within the 33-wide logit
    interval even for heads of dimension 128. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingUnits PolicyOperations PolicySums PolicyChains PolicySoftmax.
From Kcert.Numerics.attention Require Import SignedAccumulator StrictScore Tile64.
Open Scope R_scope.

Lemma sdpa_unit_input : forall w,value_premise_wordb 0 w=true ->
 policy_finite w /\ Rabs (fp32_word_real w)<=1.
Proof.
 intros w H;destruct (sdpa_value_premise 0 w H) as [F B];split;[exact F|].
 change (Rabs (fp32_word_real w)<=713623846352979940529142984724747568191373312 * /713623846352979940529142984724747568191373312) in B;lra.
Qed.

Lemma sdpa_wide_chain : forall d a b,(d<=128)%nat ->
 (forall i,(i<d)%nat -> policy_finite (a i) /\ policy_finite (b i)) ->
 policy_product_abs a b d<=129 ->
 policy_finite (policy_fma_chain a b d) /\
 Rabs (fp32_word_real (policy_fma_chain a b d)-policy_product_sum a b d)<=13/10000 /\
 Rabs (fp32_word_real (policy_fma_chain a b d))<=policy_product_abs a b d+13/10000.
Proof.
 intros d a b D F P;apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (pos_INR d) as D0;set (g:=(1+fp32_u)^d).
 assert (G:1<=g<=1+1/100000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u d ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)).
   assert (INR d*fp32_u/(1-INR d*fp32_u)<=1/100000).
   { apply Rmult_le_reg_r with (1-INR d*fp32_u);[rewrite fp32_u_value;lra|].
     unfold Rdiv at 1;rewrite Rmult_assoc,Rinv_l by (rewrite fp32_u_value;lra);rewrite fp32_u_value;lra. } lra. }
 assert (A:Rabs (policy_product_sum a b d)<=policy_product_abs a b d)
    by (apply policy_sum_abs_le;intros;right;reflexivity).
 assert (M:0<=policy_product_abs a b d) by (pose proof (Rabs_pos (policy_product_sum a b d));lra).
 assert (B:g*policy_product_abs a b d<=(1+1/100000)*129) by (apply Rmult_le_compat;lra).
 assert (T:(INR d+1)*g<=129*(1+1/100000)) by (apply Rmult_le_compat;lra).
 assert (E:(g-1)*policy_product_abs a b d<=1/100000*129) by (apply Rmult_le_compat;lra).
 assert (INR d*g<=(INR d+1)*g) by (apply Rmult_le_compat_r;lra).
 destruct (policy_fma_chain_error a b d F ltac:(fold g;unfold policy_overflow;rewrite policy_tiny_value;lra)) as [Fin Err].
 fold g in Err;rewrite policy_tiny_value in Err.
 pose proof (SignedAccumulator.attention_abs_from_error (fp32_word_real (policy_fma_chain a b d)) (policy_product_sum a b d)).
 split;[exact Fin|split;lra].
Qed.

Theorem sdpa_wide_strict_logit : forall d a b w,(d<=128)%nat ->
 (forall i,(i<d)%nat -> value_premise_wordb 0 (a i)=true /\ value_premise_wordb 0 (b i)=true) ->
 policy_finite w -> Rabs (fp32_word_real w)<=1/8 ->
 let score:=policy_multiply (policy_fma_chain a b d) w in
 policy_finite score /\ -33/2<=fp32_word_real score<=33/2.
Proof.
 intros d a b w D Words WF WB score.
 assert (P:policy_product_abs a b d<=INR d*1).
 { apply policy_sum_bounded;intros i I;destruct (Words i I) as [A B].
   destruct (sdpa_unit_input _ A) as [_ X], (sdpa_unit_input _ B) as [_ Y].
   rewrite Rabs_mult;eapply Rle_trans with (1*1);[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);exact D).
 destruct (sdpa_wide_chain d a b D ltac:(intros i I;destruct (Words i I) as [A B];split;apply sdpa_unit_input;assumption) ltac:(lra)) as [F [_ Size]].
 assert (M:Rabs (fp32_word_real (policy_fma_chain a b d)*fp32_word_real w)<=(128+13/10000)*(1/8)).
 { rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;lra. }
 destruct (policy_multiply_error _ _ F WF ltac:(unfold policy_overflow;lra)) as [Fin [_ E]].
 rewrite fp32_u_value,policy_tiny_value in E;pose proof M as X;apply Rabs_le_inv in E,X;unfold score;split;[exact Fin|lra].
Qed.

Lemma sdpa_unit_scale_bits : forall w upper real_upper,
 (0<=w<2^32)%Z -> (0<=upper<2139095040)%Z -> (w mod 2147483648<=upper)%Z ->
 fp32_word_real upper=real_upper ->
 policy_finite w /\ Rabs (fp32_word_real w)<=real_upper.
Proof.
 intros w upper real_upper Valid Limit Magnitude Eq.
 assert (V:floating_raw_valid Binary32 w) by exact Valid.
 pose proof (fp32_finite_magnitude_reference w V ltac:(lia)) as F.
 pose proof (fp32_signed_magnitude_reference w V F) as [M [_ [_ Abs]]].
 split;[split;assumption|rewrite <-Abs,<-Eq;apply fp32_positive_real_nondecreasing;lia].
Qed.

Lemma sdpa_eighth_word : fp32_word_real 1040187392 = 1/8.
Proof. change (8388608 * /67108864=1/8);lra. Qed.

Lemma sdpa_half_input : forall w,value_premise_wordb (-1) w=true ->
 policy_finite w /\ Rabs (fp32_word_real w)<=1/2.
Proof.
 intros w H;destruct (sdpa_value_premise (-1) w H) as [F B];split;[exact F|].
 change (Rabs (fp32_word_real w)<=356811923176489970264571492362373784095686656 * /713623846352979940529142984724747568191373312) in B;lra.
Qed.

Lemma sdpa_half_strict_logit : forall d a b,(d<=64)%nat ->
 (forall i,(i<d)%nat -> value_premise_wordb (-1) (a i)=true /\ value_premise_wordb (-1) (b i)=true) ->
 let score:=policy_fma_chain a b d in
 policy_finite score /\ Rabs (fp32_word_real score)<=161/10.
Proof.
 intros d a b D Words score.
 assert (P:policy_product_abs a b d<=INR d*(1/4)).
 { apply policy_sum_bounded;intros i I;destruct (Words i I) as [A B].
   destruct (sdpa_half_input _ A) as [_ X], (sdpa_half_input _ B) as [_ Y].
   rewrite Rabs_mult;eapply Rle_trans with ((1/2)*(1/2));[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
 assert (N:INR d<=64) by (apply le_INR in D;replace (INR 64) with 64 in D by (rewrite INR_IZR_INZ;reflexivity);exact D).
 destruct (sdpa_wide_chain d a b ltac:(lia) ltac:(intros i I;destruct (Words i I) as [A B];split;apply sdpa_half_input;assumption) ltac:(lra)) as [F [_ Size]].
 fold score in F,Size;split;[exact F|lra].
Qed.

From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Policy.
From Kcert.Numerics.attention Require Import Tf32Score.
Open Scope R_scope.

Lemma sdpa_power_weaken : forall p p' w,(p<=p')%Z ->
 value_premise_wordb p w=true -> value_premise_wordb p' w=true.
Proof.
 intros p p' w P;unfold value_premise_wordb.
 destruct (floating_finite_units Binary32 w) as [u|];[|discriminate].
 rewrite !Z.ltb_lt;intros Small;eapply Z.lt_le_trans;[exact Small|apply Z.pow_le_mono_r;lia].
Qed.

Lemma sdpa_wide_rna_input : forall B w,1/4<=B<=1 -> value_premise_wordb 0 w=true ->
 Rabs (fp32_word_real w)<=B ->
 policy_finite (tf32_rna_word w) /\ Rabs (fp32_word_real (tf32_rna_word w))<=(2001/2000)*B /\
 Rabs (fp32_word_real w-fp32_word_real (tf32_rna_word w))<=B/2000.
Proof.
 intros B w Range Word Bound;destruct (sdpa_unit_input _ Word) as [F _].
 pose proof (value_premise_small 0 w ltac:(lia) Word) as S.
 pose proof (sg_rna_real _ (proj1 F) S) as E;unfold sg_residual,sg_delta,sg_tau in E.
 change (bpow radix2 (-137)) with (/174224571863520493293247799005065324265472) in E.
 destruct (sw_rna_units _ (proj1 F) S) as [p [j [_ [U _]]]].
 destruct (finite_units_reference _ _ _ U) as [RF _].
 assert (A:Rabs (fp32_word_real (tf32_rna_word w))<=Rabs (fp32_word_real w)+Rabs (fp32_word_real w-fp32_word_real (tf32_rna_word w))).
 { rewrite Rabs_minus_sym;replace (fp32_word_real (tf32_rna_word w)) with
    (fp32_word_real w+(fp32_word_real (tf32_rna_word w)-fp32_word_real w)) at 1 by ring;apply Rabs_triang. }
 split;[split;[apply (finite_units_valid _ _ _ U)|exact RF]|split;lra].
Qed.

Lemma sdpa_product_abs_bound : forall d q k B,0<=B ->
 (forall i,(i<d)%nat -> Rabs (fp32_word_real (q i))<=B /\ Rabs (fp32_word_real (k i))<=B) ->
 policy_product_abs q k d<=INR d*(B*B).
Proof.
 intros d q k B B0 W;apply policy_sum_bounded;intros i I;destruct (W i I) as [Q K].
 rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

(** The two input domains use B=1/2 or B=1. A caller's declared scale bounds
    the mass D*B^2 after scaling. The dot prefix itself is bounded separately. *)
Theorem sdpa_wide_tf_dot : forall d q k B,
 (d<=128)%nat -> 1/4<=B<=1 ->
 (forall i,(i<d)%nat -> value_premise_wordb 0 (q i)=true /\ value_premise_wordb 0 (k i)=true /\
    Rabs (fp32_word_real (q i))<=B /\ Rabs (fp32_word_real (k i))<=B) ->
 let mass:=INR d*(B*B) in let strict:=policy_fma_chain q k d in let rounded:=sdpa_tf_score d q k in
 policy_finite strict /\ policy_finite rounded /\
 Rabs (fp32_word_real strict)<=mass+13/10000 /\
 Rabs (fp32_word_real rounded)<=(2001/2000)^2*mass+13/10000 /\
 Rabs (fp32_word_real rounded-fp32_word_real strict)<=((1/2000)*(1+2001/2000))*mass+26/10000.
Proof.
 intros d q k B D Bounds Words mass strict rounded.
 pose proof (pos_INR d) as D0.
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);exact D).
 assert (V:0<=B*B<=1) by nra.
 assert (M:0<=mass<=128).
 { split;[unfold mass;apply Rmult_le_pos;lra|unfold mass;eapply Rle_trans with (128*1);[apply Rmult_le_compat;lra|lra]]. }
 set (qr:=fun i=>tf32_rna_word (q i));set (kr:=fun i=>tf32_rna_word (k i)).
 assert (AR:forall i,(i<d)%nat -> policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=2001/2000*B /\
   Rabs (fp32_word_real (q i)-fp32_word_real (qr i))<=B/2000).
 { intros i I;destruct (Words i I) as [Q [_ [Bound _]]];apply sdpa_wide_rna_input;assumption. }
 assert (BR:forall i,(i<d)%nat -> policy_finite (kr i) /\ Rabs (fp32_word_real (kr i))<=2001/2000*B /\
   Rabs (fp32_word_real (k i)-fp32_word_real (kr i))<=B/2000).
 { intros i I;destruct (Words i I) as [_ [K [_ Bound]]];apply sdpa_wide_rna_input;assumption. }
 assert (PS:policy_product_abs q k d<=mass) by (apply sdpa_product_abs_bound;[lra|intros;apply Words;assumption]).
 assert (PT:policy_product_abs qr kr d<=(2001/2000)^2*mass).
 { unfold mass;replace ((2001/2000)^2*(INR d*(B*B))) with (INR d*((2001/2000*B)*(2001/2000*B))) by ring.
   apply sdpa_product_abs_bound;[lra|intros;split;[apply AR|apply BR];assumption]. }
 destruct (sdpa_wide_chain d q k D ltac:(intros i I;destruct (Words i I) as [Q [K _]];split;apply sdpa_unit_input;assumption) ltac:(lra)) as [Fs [Es Bs]].
 destruct (sdpa_wide_chain d qr kr D ltac:(intros i I;split;[apply AR|apply BR];assumption) ltac:(cbn [pow] in PT;lra)) as [Ft [Et Bt]].
 fold strict in Fs,Es,Bs;change (policy_finite rounded) in Ft;change (Rabs (fp32_word_real rounded)<=policy_product_abs qr kr d+13/10000) in Bt.
 set (X:=policy_product_sum q k d);set (Y:=policy_product_sum qr kr d).
 fold X in Es;change (Rabs (fp32_word_real rounded-Y)<=13/10000) in Et.
 assert (E:Rabs (Y-X)<=((1/2000)*(1+2001/2000))*mass).
 { unfold X,Y,policy_product_sum;rewrite <-policy_softmax_sum_minus.
   eapply Rle_trans;[apply policy_sum_abs_le;intros;right;reflexivity|].
   unfold mass;replace ((1/2000*(1+2001/2000))*(INR d*(B*B))) with
      (INR d*((B/2000)*(2001/2000*B)+B*(B/2000))) by field.
   apply policy_sum_bounded;intros i I;destruct (AR i I) as [_ [_ EQ]],(BR i I) as [_ [BT EK]],(Words i I) as [_ [_ [BQ _]]].
   set (a:=fp32_word_real (q i)) in *;set (b:=fp32_word_real (k i)) in *.
   set (c:=fp32_word_real (qr i)) in *;set (f:=fp32_word_real (kr i)) in *.
   replace (c*f-a*b) with (-(a-c)*f+a*(-(b-f))) by ring.
   eapply Rle_trans;[apply Rabs_triang|];rewrite !Rabs_mult,!Rabs_Ropp.
   apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;assumption. }
 split;[exact Fs|split;[exact Ft|split;[lra|split;[lra|]]]].
 apply Rabs_le_inv in Es,Et,E;apply Rabs_le;lra.
Qed.

Definition sdpa_postscale (s:option Z) x := match s with Some w=>policy_multiply x w |None=>x end.
Definition sdpa_scale_real (s:option Z) := match s with Some w=>fp32_word_real w |None=>1 end.
Lemma sdpa_small_postscale : forall s x,
 (forall w,s=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 policy_finite x -> Rabs (fp32_word_real x)<=130 ->
 policy_finite (sdpa_postscale s x) /\
 Rabs (fp32_word_real (sdpa_postscale s x)-fp32_word_real x*sdpa_scale_real s)<=1/100000.
Proof.
 intros [w|] x Scale F X;cbn [sdpa_postscale sdpa_scale_real].
 - destruct (Scale w eq_refl) as [FW W].
   assert (A:Rabs (fp32_word_real x*fp32_word_real w)<=130).
   { rewrite Rabs_mult;eapply Rle_trans with (130*1);[apply Rmult_le_compat;try apply Rabs_pos;assumption|lra]. }
   destruct (policy_multiply_error _ _ F FW ltac:(unfold policy_overflow;lra)) as [Fin [_ E]].
   split;[exact Fin|rewrite fp32_u_value,policy_tiny_value in E;lra].
 - split;[exact F|replace (fp32_word_real x-fp32_word_real x*1) with 0 by ring;rewrite Rabs_R0;lra].
Qed.

Theorem sdpa_wide_scaled_scores : forall d q k B s,
 (d<=128)%nat -> 1/4<=B<=1 ->
 (forall i,(i<d)%nat -> value_premise_wordb 0 (q i)=true /\ value_premise_wordb 0 (k i)=true /\
    Rabs (fp32_word_real (q i))<=B /\ Rabs (fp32_word_real (k i))<=B) ->
 (forall w,s=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 Rabs (sdpa_scale_real s)*(INR d*(B*B))<=16 ->
 let strict:=sdpa_postscale s (policy_fma_chain q k d) in let rounded:=sdpa_postscale s (sdpa_tf_score d q k) in
 policy_finite strict /\ policy_finite rounded /\ Rabs (fp32_word_real strict)<=33/2 /\
 Rabs (fp32_word_real rounded)<=33/2 /\ Rabs (fp32_word_real rounded-fp32_word_real strict)<=2/100.
Proof.
 intros d q k B s D Bounds Words Scale Mass strict rounded.
 destruct (sdpa_wide_tf_dot d q k B D Bounds Words) as [Fs [Fr [Bs [Br E]]]].
 set (x:=policy_fma_chain q k d) in *;set (y:=sdpa_tf_score d q k) in *.
 set (m:=INR d*(B*B)) in *;set (h:=Rabs (sdpa_scale_real s)) in *.
 assert (H:0<=h<=1).
 { unfold h,sdpa_scale_real;destruct s as [w|];[split;[apply Rabs_pos|apply Scale;reflexivity]|rewrite Rabs_R1;lra]. }
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);exact D).
 assert (M:m<=128).
 { unfold m;eapply Rle_trans with (128*1);[apply Rmult_le_compat;try apply pos_INR;try nra|lra]. }
 destruct (sdpa_small_postscale s x Scale Fs ltac:(lra)) as [XS XE].
 destruct (sdpa_small_postscale s y Scale Fr ltac:(cbn [pow] in Br;lra)) as [YS YE].
 fold strict in XS,XE;fold rounded in YS,YE.
 assert (BX:Rabs (fp32_word_real x*sdpa_scale_real s)<=16+13/10000).
 { rewrite Rabs_mult;fold h;pose proof (Rmult_le_compat_r h _ _ (proj1 H) Bs);nra. }
 assert (BY:Rabs (fp32_word_real y*sdpa_scale_real s)<=(2001/2000)^2*16+13/10000).
 { rewrite Rabs_mult;fold h;pose proof (Rmult_le_compat_r h _ _ (proj1 H) Br);cbn [pow] in *;nra. }
 assert (Delta:Rabs ((fp32_word_real y-fp32_word_real x)*sdpa_scale_real s)
    <=(1/2000*(1+2001/2000))*16+26/10000).
 { rewrite Rabs_mult;fold h;pose proof (Rmult_le_compat_r h _ _ (proj1 H) E);nra. }
 apply Rabs_le_inv in BX,BY,Delta,XE,YE;rewrite Rmult_minus_distr_r in Delta;cbn [pow] in BY.
 split;[exact XS|split;[exact YS|split;[apply Rabs_le;lra|split;apply Rabs_le;lra]]].
Qed.

From Kcert.Analyses.attention Require Import SdpaSourceTemplate.
From Kcert.Numerics.attention Require Import RowOutput DirectSoftmax.

(** The same selector is extracted in the source binder and used here. *)
Definition sdpa_qk_limit wide d s :=
 let p:=sdpa_input_power wide (Z.of_nat d) s in if Z.eqb p 0 then 1 else if Z.eqb p (-1) then 1/2 else 1/4.

Lemma sdpa_bound_input_domain : forall wide d s,
 (d<=128)%nat -> sdpa_sscale_ok s=true ->
 let p:=sdpa_input_power wide (Z.of_nat d) s in let B:=sdpa_qk_limit wide d s in
 (forall w,s=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) /\
 1/4<=B<=1 /\ Rabs (sdpa_scale_real s)*(INR d*(B*B))<=16 /\
 (forall w,value_premise_wordb p w=true -> value_premise_wordb 0 w=true /\ Rabs (fp32_word_real w)<=B).
Proof.
 intros wide d s D Good p B.
 assert (Scale:forall w,s=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1).
 { intros w E;subst s;unfold sdpa_sscale_ok in Good;rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt,Z.leb_le in Good.
   apply (sdpa_unit_scale_bits w 1065353216 1);[exact (proj1 Good)|lia|exact (proj2 Good)|exact (proj2 policy_one_finite)]. }
 assert (H:0<=Rabs (sdpa_scale_real s)<=1).
 { split;[apply Rabs_pos|destruct s;cbn [sdpa_scale_real];[apply Scale;reflexivity|rewrite Rabs_R1;lra]]. }
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);assumption).
 assert (N0:=pos_INR d);split;[exact Scale|].
 unfold B,p,sdpa_qk_limit,sdpa_input_power.
 assert (Quarter: (1/4<=1/4<=1) /\ Rabs (sdpa_scale_real s)*(INR d*(1/4*(1/4)))<=16 /\
   (forall w,value_premise_wordb (-2) w=true -> value_premise_wordb 0 w=true /\ Rabs (fp32_word_real w)<=1/4)).
 { split;[lra|split;[nra|intros w W;split;[eapply sdpa_power_weaken;[|exact W];lia|]]].
   destruct (sdpa_value_premise (-2) w W) as [_ W'];
   change (Rabs (fp32_word_real w)<=178405961588244985132285746181186892047843328 * /713623846352979940529142984724747568191373312) in W';lra. }
 destruct wide;[|exact Quarter].
 destruct (sdpa_eighth_scale s) eqn:Small.
 - cbn [Z.eqb];destruct s as [w|];[|discriminate].
   unfold sdpa_eighth_scale in Small;apply Z.leb_le in Small;unfold sdpa_sscale_ok in Good.
   rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt,Z.leb_le in Good.
   destruct (sdpa_unit_scale_bits w 1040187392 (1/8) ltac:(lia) ltac:(lia) Small sdpa_eighth_word) as [_ E].
   cbn [sdpa_scale_real];split;[lra|split;[nra|intros;split;[assumption|apply sdpa_unit_input;assumption]]].
 - destruct (Z.of_nat d <=? 64)%Z eqn:SmallDim;[|exact Quarter];cbn [Z.eqb].
   cbn [Pos.eqb];apply Z.leb_le in SmallDim;assert (DN:(d<=64)%nat) by lia;apply le_INR in DN;
   replace (INR 64) with 64 in DN by (rewrite INR_IZR_INZ;reflexivity).
   split;[lra|split;[nra|intros w W;split;[eapply sdpa_power_weaken;[|exact W];lia|apply sdpa_half_input;assumption]]].
Qed.

Theorem sdpa_wide_prefix_row : forall wide (tf32:bool) causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat -> sdpa_sscale_ok scale=true ->
 let live:=sdpa_live_keys causal keys row in let power:=sdpa_input_power wide (Z.of_nat d) scale in
 (forall j i,(j<live)%nat -> (i<d)%nat -> value_premise_wordb power (q i)=true /\ value_premise_wordb power (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let strict j:=sdpa_postscale scale (policy_fma_chain q (k j) d) in
 let rounded j:=if tf32 then sdpa_postscale scale (sdpa_tf_score d q (k j)) else strict j in
 let fused:=attention_output (sdpa_key_width live) rounded v (sdpa_tiles live) in
 let staged:=policy_fma_chain (sdpa_safe_probability live strict) v live in
 policy_finite fused /\ policy_finite staged /\
 Rabs (fp32_word_real fused-fp32_word_real staged)<=(if tf32 then 27/1000 else 62/10000).
Proof.
 intros wide tf32 causal keys row d s q k v Shape D Good live power Words V strict rounded fused staged.
 destruct (sdpa_bound_input_domain wide d s D Good) as [Scale [Bounds [Mass Inputs]]].
 set (B:=sdpa_qk_limit wide d s) in *;fold power in Inputs.
 assert (Scores:forall j,(j<live)%nat ->
    policy_finite (strict j) /\ policy_finite (sdpa_postscale s (sdpa_tf_score d q (k j))) /\
    Rabs (fp32_word_real (strict j))<=33/2 /\ Rabs (fp32_word_real (sdpa_postscale s (sdpa_tf_score d q (k j))))<=33/2 /\
    Rabs (fp32_word_real (sdpa_postscale s (sdpa_tf_score d q (k j)))-fp32_word_real (strict j))<=2/100).
 { intros j J;apply (sdpa_wide_scaled_scores d q (k j) B);try assumption.
   intros i I;destruct (Words j i J I) as [Q K];destruct (Inputs _ Q),(Inputs _ K);auto. }
 unfold fused,staged;apply (sdpa_perturbed_materialized_row _ _ _ _ (-33/2) (if tf32 then 2/100 else 1/100000));
   [destruct tf32;lra|destruct tf32;lra|unfold live,sdpa_live_keys;destruct causal;lia|intros;apply sdpa_unit_input,V;assumption| | ].
 - intros j J;destruct (Scores j J) as [F [_ [Bnd _]]];apply Rabs_le_inv in Bnd;split;[assumption|lra].
 - intros j J;destruct (Scores j J) as [F [T [BX [BY E]]]];unfold rounded;destruct tf32.
   + apply Rabs_le_inv in BY;split;[exact T|split;lra].
   + apply Rabs_le_inv in BX;split;[exact F|split;[lra|rewrite Rminus_diag,Rabs_R0;lra]].
Qed.

Corollary sdpa_wide_tf_vs_strict_online : forall wide causal keys row d scale q k v,
 (row<keys<=16384)%nat -> (d<=128)%nat -> sdpa_sscale_ok scale=true ->
 let live:=sdpa_live_keys causal keys row in let power:=sdpa_input_power wide (Z.of_nat d) scale in
 (forall j i,(j<live)%nat -> (i<d)%nat -> value_premise_wordb power (q i)=true /\ value_premise_wordb power (k j i)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 let output dot:=attention_output (sdpa_key_width live) (fun j=>sdpa_postscale scale (dot j)) v (sdpa_tiles live) in
 Rabs (fp32_word_real (output (fun j=>sdpa_tf_score d q (k j)))-
       fp32_word_real (output (fun j=>policy_fma_chain q (k j) d)))<=332/10000.
Proof.
 intros wide causal keys row d s q k v K D Good live power Words V output.
 destruct (sdpa_wide_prefix_row wide true causal keys row d s q k v K D Good Words V) as [_ [_ R]].
 destruct (sdpa_wide_prefix_row wide false causal keys row d s q k v K D Good Words V) as [_ [_ S]].
 fold live in R,S;cbn zeta in R,S;apply Rabs_le_inv in R,S;unfold output;apply Rabs_le;lra.
Qed.
