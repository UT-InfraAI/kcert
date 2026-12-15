(** Tensor-core and ordered source scores with independent bounds on the
    total absolute product mass and on the scaled logit. In particular,
    an individual caller word may have magnitude greater than one. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingExpInput FloatingApproxRounding PolicyOperations PolicySums PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain SplitTf32Words SplitTf32Policy.
From Kcert.Numerics.attention Require Import SignedAccumulator WideScore MmaScore GptSplitPv.
Import ListNotations.
Open Scope R_scope.

Lemma sdpa_typed_units_mass : forall q k d qr kr,sdpa_mma_typed q k d qr kr ->
 let qrow:=fun i=>q (qr*d+i)%nat in let krow:=fun i=>k (kr*d+i)%nat in
 policy_product_abs qrow krow d<=129 ->
 (mma_tf32_abs_sum (map (sdpa_mma_units_product q k d qr kr) (seq 0 d))<=129*2^298)%Z.
Proof.
 intros q k d qr kr T qrow krow Mass;rewrite mma_tf32_abs_sum_map;apply le_IZR.
 rewrite mult_IZR,(IZR_pow2 298) by lia.
 assert (Eq:IZR (zsum d (fun i=>Z.abs (sdpa_mma_units_product q k d qr kr i)))*bpow radix2 (-298)=policy_product_abs qrow krow d).
 { rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale;apply policy_sum_ext;intros i I.
   destruct (T i I) as [Q K];destruct (fp32_units_real _ _ (tc_operand_units _ Q)) as [_ Vq],
   (fp32_units_real _ _ (tc_operand_units _ K)) as [_ Vk].
   unfold qrow,krow,sdpa_mma_units_product;rewrite abs_IZR,mult_IZR,Vq,Vk.
   replace (bpow radix2 (-298)) with (bpow radix2 (-149)*bpow radix2 (-149)) by (rewrite <-bpow_plus;reflexivity).
   rewrite !Rabs_mult,(Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0;ring. }
 apply Rmult_le_reg_r with (bpow radix2 (-298));[apply bpow_gt_0|].
 rewrite Rmult_assoc,<-bpow_plus,Eq;change (bpow radix2 (298+-298)) with 1;lra.
Qed.

Lemma sdpa_mass_product_round : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x)<=4 -> Rabs (fp32_word_real y)<=4 ->
 let a:=fp32_word_real x in let b:=fp32_word_real y in
 let hx:=fp32_word_real (gt_split_hi x) in let hy:=fp32_word_real (gt_split_hi y) in
 Rabs (hx*hy-a*b)<=1/1000*Rabs (a*b)+1/10^12.
Proof.
 intros x y X Y AX BY a b hx hy;pose proof (sg_rna_real x (proj1 X) (gpt_split_small x X AX)) as H;
 pose proof (sg_rna_real y (proj1 Y) (gpt_split_small y Y BY)) as K.
 unfold sg_residual,sg_delta,sg_tau in H,K;change (bpow radix2 (-137)) with (/174224571863520493293247799005065324265472) in H,K.
 change (Rabs (a-hx)<=/2048*Rabs a+/174224571863520493293247799005065324265472) in H;
 change (Rabs (b-hy)<=/2048*Rabs b+/174224571863520493293247799005065324265472) in K.
 pose proof (attention_abs_from_error hy b) as HV;rewrite (Rabs_minus_sym hy b) in HV.
 pose proof (Rabs_pos a) as A;pose proof (Rabs_pos b) as B;fold a in AX;fold b in BY.
 replace (hx*hy-a*b) with ((hx-a)*hy+a*(hy-b)) by ring.
 eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult,(Rabs_minus_sym hx a),(Rabs_minus_sym hy b).
 set (tiny:=/174224571863520493293247799005065324265472) in *.
 assert (P:Rabs (a-hx)*Rabs hy<=(1/2048*Rabs a+tiny)*(Rabs b+1/2048*Rabs b+tiny)) by
   (apply Rmult_le_compat;try apply Rabs_pos;lra).
 assert (E:Rabs a*Rabs (b-hy)<=Rabs a*(1/2048*Rabs b+tiny)) by (apply Rmult_le_compat_l;[assumption|lra]).
 assert (0<=Rabs a*Rabs b) by nra;unfold tiny in *;nra.
Qed.
Lemma sdpa_mass_rounded_products : forall q k d,(d<=128)%nat ->
 (forall i,(i<d)%nat -> policy_finite (q i) /\ Rabs (fp32_word_real (q i))<=4 /\
  policy_finite (k i) /\ Rabs (fp32_word_real (k i))<=4) ->
 let sum:=policy_product_sum q k d in let mass:=policy_product_abs q k d in
 let hq:=sdpa_mma_round q in let hk:=sdpa_mma_round k in
 Rabs (policy_product_sum hq hk d-sum)<=1/1000*mass+1/10^9 /\
 policy_product_abs hq hk d<= (1+1/1000)*mass+1/10^9.
Proof.
 intros q k d D W sum mass hq hk.
 pose (raw:=fun i=>fp32_word_real (q i)*fp32_word_real (k i)).
 pose (rnd:=fun i=>fp32_word_real (hq i)*fp32_word_real (hk i)).
 assert (Local:forall i,(i<d)%nat -> Rabs (rnd i-raw i)<=1/1000*Rabs (raw i)+1/10^12).
 { intros i I;destruct (W i I) as [Q [AQ [K AK]]];exact (sdpa_mass_product_round _ _ Q K AQ AK). }
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);assumption).
 change (Rabs (policy_sum d rnd-policy_sum d raw)<=1/1000*mass+1/10^9 /\
   policy_sum d (fun i=>Rabs (rnd i))<=(1+1/1000)*mass+1/10^9);split.
 - rewrite sg_policy_sum_minus;eapply Rle_trans with (policy_sum d (fun i=>1/1000*Rabs (raw i)+1/10^12)).
   + apply policy_sum_abs_le;exact Local.
   + rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;change (1/1000*mass+INR d*(1/10^12)<=1/1000*mass+1/10^9);lra.
 - eapply Rle_trans with (policy_sum d (fun i=>(1+1/1000)*Rabs (raw i)+1/10^12)).
   + apply policy_sum_le;intros i I;pose proof (attention_abs_from_error (rnd i) (raw i));specialize (Local i I);lra.
   + rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;change ((1+1/1000)*mass+INR d*(1/10^12)<=(1+1/1000)*mass+1/10^9);lra.
Qed.

Lemma sdpa_scaled_perturbation : forall a b sa sb scale bound,
 Rabs (sa-a*scale)<=1/100000 -> Rabs (sb-b*scale)<=1/100000 ->
 Rabs ((a-b)*scale)<=bound -> Rabs (sa-sb)<=bound+2/100000.
Proof. intros a b sa sb scale bound A B D;apply Rabs_le_inv in A,B,D;apply Rabs_le;nra. Qed.

(** Either ordered source can be compared to the native trace. The first
    uses strict FP32 Q/K; the captured TF32 source rounds both operands
    once and accumulates their product with scalar FP32 FMA. *)
Theorem sdpa_mass_scaled_scores : forall native q k d qb kb r c final scale mass,
 (r<16)%nat -> (c<8)%nat -> (d<=128)%nat -> (d mod 8=0)%nat ->
 let qr:=fun i=>q ((qb+r)*d+i)%nat in let kr:=fun i=>k ((kb+c)*d+i)%nat in
 (forall i,(i<d)%nat -> policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=4 /\ normal_premise_wordb (qr i)=true /\
  policy_finite (kr i) /\ Rabs (fp32_word_real (kr i))<=4 /\ normal_premise_wordb (kr i)=true) ->
 policy_product_abs qr kr d<=mass -> mass<=128 ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 Rabs (sdpa_scale_real scale)*mass<=16 ->
 h100_mma_tf32_numerical_conformance native -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d qb kb r c final ->
 let strict:=sdpa_postscale scale (policy_fma_chain qr kr d) in
 let single:=sdpa_postscale scale (policy_fma_chain (sdpa_mma_round qr) (sdpa_mma_round kr) d) in
 let score:=sdpa_postscale scale final in
 policy_finite strict /\ policy_finite single /\ policy_finite score /\
 Rabs (fp32_word_real strict)<=33/2 /\ Rabs (fp32_word_real single)<=33/2 /\ Rabs (fp32_word_real score)<=33/2 /\
 Rabs (fp32_word_real score-fp32_word_real strict)<=2/100 /\
 Rabs (fp32_word_real score-fp32_word_real single)<=41/10000*Rabs (sdpa_scale_real scale)+2/100000.
Proof.
 intros native q k d qb kb r c final s m R C D Div qr kr W M Cap Scale Sc Hw Run strict single score.
 pose (hq:=sdpa_mma_round qr);pose (hk:=sdpa_mma_round kr).
 assert (Typed:sdpa_mma_typed (sdpa_mma_round q) (sdpa_mma_round k) d (qb+r)%nat (kb+c)%nat).
 { intros i I;destruct (W i I) as [Q [X [N [K [Y T]]]]]. change (mma_tf32_operandb (gt_split_hi (qr i))=true /\ mma_tf32_operandb (gt_split_hi (kr i))=true).
   split;apply tc_small_operand_raw;try apply Q;try apply K;try assumption;apply gpt_split_small;assumption. }
 assert (Raw:forall i,(i<d)%nat -> policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=4 /\ policy_finite (kr i) /\ Rabs (fp32_word_real (kr i))<=4)
 by (intros i I;destruct (W i I) as [Q [X [N [K [Y T]]]]];auto).
 destruct (sdpa_mass_rounded_products qr kr d D Raw) as [Operand Rh];fold hq hk in Operand,Rh.
 assert (CapH:policy_product_abs hq hk d<=129) by lra.
 destruct (sdpa_mma_mass_dot_error native (sdpa_mma_round q) (sdpa_mma_round k) d qb kb r c final R C D Div Typed
  (sdpa_typed_units_mass _ _ _ _ _ Typed CapH) Hw Run) as [Fin EE].
 change (Rabs (fp32_word_real final-policy_product_sum hq hk d)<=11/4000) in EE.
 assert (Fh:forall i,(i<d)%nat -> policy_finite (hq i) /\ policy_finite (hk i)).
 { intros i I;destruct (Raw i I) as [Q [X [K Y]]];split;apply gpt_split_rna_finite;try apply Q;try apply K;apply gpt_split_small;assumption. }
 destruct (sdpa_mma_strict_error d qr kr D ltac:(intros i I;destruct (Raw i I) as [Q [_ [K _]]];auto) ltac:(lra)) as [FS ES].
 destruct (sdpa_mma_strict_error d hq hk D Fh CapH) as [FH EH].
 assert (Abs:forall a b,Rabs (policy_product_sum a b d)<=policy_product_abs a b d) by (intros;apply policy_sum_abs_le;intros;right;reflexivity).
 pose proof (Abs qr kr) as A;pose proof (Abs hq hk) as AH.
 pose (x:=policy_fma_chain qr kr d);pose (h:=policy_fma_chain hq hk d);fold x in strict,FS,ES;fold h in single,FH,EH.
 pose proof (attention_abs_from_error (fp32_word_real x) (policy_product_sum qr kr d)) as XP.
 pose proof (attention_abs_from_error (fp32_word_real h) (policy_product_sum hq hk d)) as HP.
 pose proof (attention_abs_from_error (fp32_word_real final) (policy_product_sum hq hk d)) as FP.
 destruct (sdpa_small_postscale s x Scale FS ltac:(lra)) as [Fx Bx],(sdpa_small_postscale s h Scale FH ltac:(lra)) as [Fh' Bh],
  (sdpa_small_postscale s final Scale Fin ltac:(lra)) as [Fn Bn].
 fold score in Fn,Bn;change (sdpa_postscale s x) with strict in Fx,Bx;change (sdpa_postscale s h) with single in Fh',Bh.
 pose (rho:=Rabs (sdpa_scale_real s));fold rho in Sc.
 assert (SR:0<=rho<=1).
 { unfold rho;destruct s as [w|];[split;[apply Rabs_pos|apply (Scale w eq_refl)]|change (0<=Rabs 1<=1);rewrite Rabs_R1;lra]. }
 assert (Diff:Rabs (fp32_word_real final-fp32_word_real x)<=11/4000+1/1000*m+1/10^9+1/100000*m+1/100000).
 { apply Rabs_le_inv in EE,Operand,ES;apply Rabs_le;lra. }
 assert (DiffH:Rabs (fp32_word_real final-fp32_word_real h)<=41/10000).
 { apply Rabs_le_inv in EE,EH;apply Rabs_le;lra. }
 assert (X:Rabs (fp32_word_real x*sdpa_scale_real s)<=161/10).
 { rewrite Rabs_mult;fold rho;assert (Upper:Rabs (fp32_word_real x)<=m+1/100000*m+1/100000) by lra.
   pose proof (Rmult_le_compat_r rho _ _ (proj1 SR) Upper);nra. }
 assert (Half:forall w,Rabs (fp32_word_real w)<= (1+1/1000)*m+1/10^9+1/100 -> Rabs (fp32_word_real w*sdpa_scale_real s)<=161/10).
 { intros w Wd;rewrite Rabs_mult;fold rho;pose proof (Rmult_le_compat_r rho _ _ (proj1 SR) Wd);nra. }
 pose proof (Half h ltac:(lra)) as H;pose proof (Half final ltac:(lra)) as Y.
 assert (Delta:Rabs ((fp32_word_real final-fp32_word_real x)*sdpa_scale_real s)<=199/10000).
 { rewrite Rabs_mult;fold rho;pose proof (Rmult_le_compat_r rho _ _ (proj1 SR) Diff);nra. }
 assert (DeltaH:Rabs ((fp32_word_real final-fp32_word_real h)*sdpa_scale_real s)<=41/10000*rho).
 { rewrite Rabs_mult;apply Rmult_le_compat_r;[apply Rabs_pos|exact DiffH]. }
 pose proof (sdpa_scaled_perturbation _ _ _ _ _ _ Bn Bx Delta) as Fine.
 pose proof (sdpa_scaled_perturbation _ _ _ _ _ _ Bn Bh DeltaH) as FineH.
 split;[exact Fx|split;[exact Fh'|split;[exact Fn|]]];split.
 - eapply Rle_trans;[apply attention_abs_from_error with (x:=fp32_word_real x*sdpa_scale_real s)|];clear -X Bx;lra.
 - split.
   + eapply Rle_trans;[apply attention_abs_from_error with (x:=fp32_word_real h*sdpa_scale_real s)|];clear -H Bh;lra.
   + split.
     * eapply Rle_trans;[apply attention_abs_from_error with (x:=fp32_word_real final*sdpa_scale_real s)|];clear -Y Bn;lra.
     * split;[eapply Rle_trans;[exact Fine|lra]|exact FineH].
Qed.

From Kcert.Analyses.attention Require Import SdpaNormGuard.
From Kcert.Numerics.attention Require Import NormGuard WarpSoftmax512 Tile64 TiledRow RowOutput.
Open Scope R_scope.

(** Captured original GPT TF32 rows: checked row norms, source's once-rounded
    QK operands, true ternary mask, directed source softmax tree and the exact
    split-TF32 PV source chain are accounted for by the same row bound. *)
Theorem gpt_norm_mma_split_row : forall native p keys row d q k v dot scale radius qc kc,
 (p=1 \/ p=4)%nat -> (1<=keys<=512)%nat -> (d<=128)%nat -> (d mod 8=0)%nat ->
 1<=radius<=4 -> policy_finite scale -> Rabs (fp32_word_real scale)<=1/8 ->
 (qc*kc<=128*128)%Z ->
 let qr:=fun i=>q (row*d+i)%nat in let kr:=fun j i=>k (j*d+i)%nat in
 sdpa_norm_rowb d (fun i=>Some (qr i)) qc=true ->
 (forall j,(j<keys)%nat -> sdpa_norm_rowb d (fun i=>Some (kr j i)) kc=true) ->
 (forall j i,(j<keys)%nat -> (i<d)%nat ->
   policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=4 /\ normal_premise_wordb (qr i)=true /\
   policy_finite (kr j i) /\ Rabs (fp32_word_real (kr j i))<=4 /\ normal_premise_wordb (kr j i)=true) ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 h100_mma_tf32_numerical_conformance native ->
 (forall j,(j<keys)%nat -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d
    (16*(row/16)) (8*(j/8)) (row mod 16) (j mod 8) (dot j)) ->
 let source j:=policy_multiply (policy_fma_chain (sdpa_mma_round qr) (sdpa_mma_round (kr j)) d) scale in
 let score j:=policy_multiply (dot j) scale in
 let out:=attention_output (sdpa_key_width keys) score v (sdpa_tiles keys) in
 let prior:=gpt_split_chain (gpt512_probability p keys source) v 512 in
 policy_finite out /\ policy_finite prior /\ Rabs (fp32_word_real out-fp32_word_real prior)<=6/1000*radius.
Proof.
 intros native p keys row d q k v dot s radius qc kc P N D Div R F S Caps qr kr Q K Words V Hw Run source score out prior.
 assert (Scores:forall j,(j<keys)%nat -> policy_finite (source j) /\ policy_finite (score j) /\
  Rabs (fp32_word_real (source j))<=33/2 /\ Rabs (fp32_word_real (score j))<=33/2 /\
  Rabs (fp32_word_real (score j)-fp32_word_real (source j))<=6/10000).
 { intros j J;pose proof (sdpa_norm_row_cauchy d qr (kr j) qc kc 128 ltac:(intros i I;destruct (Words j i J I) as [A [_ [_ [B _]]]];auto)
   Q (K j J) ltac:(split;[lia|exact Caps])) as Mass.
   assert (Rq:(16*(row/16)+row mod 16=row)%nat) by (symmetry;apply Nat.div_mod;lia).
   assert (Rk:(8*(j/8)+j mod 8=j)%nat) by (symmetry;apply Nat.div_mod;lia).
   pose proof (sdpa_mass_scaled_scores native q k d (16*(row/16))%nat (8*(j/8))%nat (row mod 16)%nat (j mod 8)%nat (dot j) (Some s) 128
     ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) D Div) as A.
   rewrite Rq,Rk in A;fold qr in A;change (fun i=>k (j*d+i)%nat) with (kr j) in A.
   specialize (A (fun i I=>Words j i J I) Mass ltac:(lra) ltac:(intros w E;inversion E;subst;split;[exact F|lra])
    ltac:(change (Rabs (fp32_word_real s)*128<=16);lra) Hw (Run j J)).
   destruct A as [_ [Fs [Fo [_ [Bs [Bo [_ Delta]]]]]]].
   change (Rabs (fp32_word_real (score j)-fp32_word_real (source j))<=41/10000*Rabs (fp32_word_real s)+2/100000) in Delta.
   split;[exact Fs|split;[exact Fo|split;[exact Bs|split;[exact Bo|lra]]]]. }
 apply (gpt512_split_vs_perturbed_fused radius p keys source score v (-33/2) (6/10000) (6/1000*radius));try assumption.
 - lra.
 - apply gpt512_split_budget;assumption.
 - intros j J;destruct (Scores j J) as [F1 [_ [A _]]];apply Rabs_le_inv in A;split;[assumption|lra].
 - intros j J;destruct (Scores j J) as [_ [F1 [_ [A B]]]];apply Rabs_le_inv in A;split;[assumption|split;[lra|assumption]].
Qed.

From Kcert.Numerics.attention Require Import Tf32Score DirectSoftmax.
Open Scope R_scope.
Definition sdpa_source_rows (packet:option nat) keys := match packet with Some _=>512%nat |None=>keys end.
Definition sdpa_source_pv packet keys source v := match packet with
 | Some p=>policy_fma_chain (gpt512_probability p keys source) v 512
 | None=>policy_fma_chain (sdpa_safe_probability keys source) v keys end.

(** Unrounded strict reference BMM, followed by the captured 512-key tree
    for GPT or the ordinary materialized probabilities for the dense cut. *)
Theorem sdpa_norm_mma_reference_row : forall native packet keys row d q k v dot scale radius (qc kc mass:Z),
 (0<keys<=16384)%nat -> (match packet with Some p=>(p=1 \/ p=4) /\ keys<=512 |None=>True end)%nat ->
 (d<=128)%nat -> (d mod 8=0)%nat -> 1<=radius<=4 ->
 (0<=mass<=128 /\ qc*kc<=mass*mass)%Z ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 Rabs (sdpa_scale_real scale)*IZR mass<=16 ->
 let qr:=fun i=>q (row*d+i)%nat in let kr:=fun j i=>k (j*d+i)%nat in
 sdpa_norm_rowb d (fun i=>Some (qr i)) qc=true ->
 (forall j,(j<keys)%nat -> sdpa_norm_rowb d (fun i=>Some (kr j i)) kc=true) ->
 (forall j i,(j<keys)%nat -> (i<d)%nat ->
   policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=4 /\ normal_premise_wordb (qr i)=true /\
   policy_finite (kr j i) /\ Rabs (fp32_word_real (kr j i))<=4 /\ normal_premise_wordb (kr j i)=true) ->
 (forall j,(j<sdpa_source_rows packet keys)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 h100_mma_tf32_numerical_conformance native ->
 (forall j,(j<keys)%nat -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d
    (16*(row/16)) (8*(j/8)) (row mod 16) (j mod 8) (dot j)) ->
 let source j:=sdpa_postscale scale (policy_fma_chain qr (kr j) d) in
 let score j:=sdpa_postscale scale (dot j) in
 let out:=attention_output (sdpa_key_width keys) score v (sdpa_tiles keys) in
 let prior:=sdpa_source_pv packet keys source v in
 policy_finite out /\ policy_finite prior /\ Rabs (fp32_word_real out-fp32_word_real prior)<=27/1000*radius.
Proof.
 intros native packet keys row d q k v dot s radius qc kc mass N P D Div R [Cap Product] Scale Sc qr kr Q K Words V Hw Run source score out prior.
 assert (Scores:forall j,(j<keys)%nat -> policy_finite (source j) /\ policy_finite (score j) /\
  Rabs (fp32_word_real (source j))<=33/2 /\ Rabs (fp32_word_real (score j))<=33/2 /\
  Rabs (fp32_word_real (score j)-fp32_word_real (source j))<=2/100).
 { intros j J;pose proof (sdpa_norm_row_cauchy d qr (kr j) qc kc mass ltac:(intros i I;destruct (Words j i J I) as [A [_ [_ [B _]]]];auto)
   Q (K j J) ltac:(split;[lia|assumption])) as Mass.
   assert (Rq:(16*(row/16)+row mod 16=row)%nat) by (symmetry;apply Nat.div_mod;lia).
   assert (Rk:(8*(j/8)+j mod 8=j)%nat) by (symmetry;apply Nat.div_mod;lia).
   pose proof (sdpa_mass_scaled_scores native q k d (16*(row/16))%nat (8*(j/8))%nat (row mod 16)%nat (j mod 8)%nat (dot j) s (IZR mass)
     ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) D Div) as A.
   rewrite Rq,Rk in A;fold qr in A;change (fun i=>k (j*d+i)%nat) with (kr j) in A.
   specialize (A (fun i I=>Words j i J I) Mass ltac:(change (IZR mass<=IZR 128);apply IZR_le;lia) Scale Sc Hw (Run j J)).
   destruct A as [Fs [_ [Fo [Bs [_ [Bo [E _]]]]]]];split;[exact Fs|split;[exact Fo|split;[exact Bs|auto]]]. }
 assert (F:forall j,(j<keys)%nat -> policy_finite (source j) /\ -33/2<=fp32_word_real (source j)<= -33/2+33).
 { intros j J;destruct (Scores j J) as [F1 [_ [A _]]];apply Rabs_le_inv in A;split;[assumption|lra]. }
 assert (E:forall j,(j<keys)%nat -> policy_finite (score j) /\ (-33/2<=fp32_word_real (score j)<= -33/2+33) /\
   Rabs (fp32_word_real (score j)-fp32_word_real (source j))<=2/100).
 { intros j J;destruct (Scores j J) as [_ [F1 [_ [A B]]]];apply Rabs_le_inv in A;split;[assumption|split;[lra|assumption]]. }
 assert (Budget:attention_relative*radius+attention_absolute+(2*radius)*((2/100)/(2-2/100))+(24/10000)*radius<=27/1000*radius)
   by (unfold attention_relative,attention_absolute;cbn [pow];lra).
 destruct packet as [p|];unfold prior,sdpa_source_pv,out;cbn [sdpa_source_rows] in V.
 - apply (gpt512_vs_perturbed_fused_bounded radius p keys source score v (-33/2) (2/100) (27/1000*radius));try assumption;try tauto;try lia;lra.
 - apply (sdpa_perturbed_materialized_row_bounded radius keys source score v (-33/2) (2/100) (27/1000*radius));try assumption;lra.
Qed.

(** The identical norm-guarded reference-row guarantee under the A100 TF32 MMA
    device premise [a100_mma_tf32_numerical_conformance] (sm_80). *)
Theorem a100_sdpa_norm_mma_reference_row : forall native packet keys row d q k v dot scale radius (qc kc mass:Z),
 (0<keys<=16384)%nat -> (match packet with Some p=>(p=1 \/ p=4) /\ keys<=512 |None=>True end)%nat ->
 (d<=128)%nat -> (d mod 8=0)%nat -> 1<=radius<=4 ->
 (0<=mass<=128 /\ qc*kc<=mass*mass)%Z ->
 (forall w,scale=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 Rabs (sdpa_scale_real scale)*IZR mass<=16 ->
 let qr:=fun i=>q (row*d+i)%nat in let kr:=fun j i=>k (j*d+i)%nat in
 sdpa_norm_rowb d (fun i=>Some (qr i)) qc=true ->
 (forall j,(j<keys)%nat -> sdpa_norm_rowb d (fun i=>Some (kr j i)) kc=true) ->
 (forall j i,(j<keys)%nat -> (i<d)%nat ->
   policy_finite (qr i) /\ Rabs (fp32_word_real (qr i))<=4 /\ normal_premise_wordb (qr i)=true /\
   policy_finite (kr j i) /\ Rabs (fp32_word_real (kr j i))<=4 /\ normal_premise_wordb (kr j i)=true) ->
 (forall j,(j<sdpa_source_rows packet keys)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 a100_mma_tf32_numerical_conformance native ->
 (forall j,(j<keys)%nat -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d
    (16*(row/16)) (8*(j/8)) (row mod 16) (j mod 8) (dot j)) ->
 let source j:=sdpa_postscale scale (policy_fma_chain qr (kr j) d) in
 let score j:=sdpa_postscale scale (dot j) in
 let out:=attention_output (sdpa_key_width keys) score v (sdpa_tiles keys) in
 let prior:=sdpa_source_pv packet keys source v in
 policy_finite out /\ policy_finite prior /\ Rabs (fp32_word_real out-fp32_word_real prior)<=27/1000*radius.
Proof.
 intros native packet keys row d q k v dot scale radius qc kc mass H1 H2 H3 H4 H5 H6 H7 H8 qr kr H9 H10 H11 H12 Ha100 H13.
 eapply sdpa_norm_mma_reference_row; try eassumption.
 apply a100_implies_h100_mma_tf32_conformance; exact Ha100.
Qed.
