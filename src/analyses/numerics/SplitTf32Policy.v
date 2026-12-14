(** * The declared numerical bound of the split-TF32 GEMM against the exact product (#433).

    What the split guarantees. For an FP32 word [x] below [2^56], with
    [hi = rna(x)], [r = x - hi] (the strict subtraction is exact) and
    [lo = rna(r)]:
    - the rounding of [hi] is at most [|x|/2048 + 2^-137]: [|r| <= R(|x|)],
      [R(X) = X/2048 + 2^-137] ([sg_rna_real]);
    - the rounding of [lo] is at most [|r|/2048 + 2^-137] ([sg_split_real]);
    - so the three kept products miss [x*y] by the dropped [lo*lo] term and
      the two roundings, at most [sg_split_error |x| |y|], about
      [3*2^-22 |x||y|] ([sg_product_split]).

    The bound ([sg_guarded_policy]). For every output of a guarded tile (all
    of its words finite and below [2^56]), under the device premise, the
    published word [o] satisfies

      |o - sum_k x_k y_k| <= tc_a100_budget(10*3*ceil(kact/8), T) * 2^-298 + sum_k sg_split_error |x_k| |y_k|

    against the exact real product of the caller's FP32 words, where [T] is
    the sum of the magnitudes of the [3*kact] kept products in units of
    [2^-298]. The source chain itself satisfies the same bound with the
    sequential budget [tf32_source_budget(3*kact, T)] ([sg_source_policy]).
    An unguarded tile publishes the source word. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyChains.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Numerics.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics.
Import ListNotations.
Open Scope R_scope.

Definition sg_delta : R := /2048.
Definition sg_tau : R := bpow radix2 (-137).
Definition sg_residual (X:R) : R := sg_delta*X+sg_tau.
Definition sg_split_error (X Y:R) : R :=
  (X+sg_residual X)*(sg_delta*sg_residual Y+sg_tau)+(sg_delta*sg_residual X+sg_tau)*Y+
  (sg_residual X+sg_delta*sg_residual X+sg_tau)*sg_residual Y.

Lemma sg_constants_positive : 0<sg_delta /\ 0<sg_tau.
Proof. split;[unfold sg_delta;lra|apply bpow_gt_0]. Qed.
Lemma sg_tau_units : sg_tau=4096*bpow radix2 (-149).
Proof.
  unfold sg_tau;replace (-137)%Z with (12+(-149))%Z by reflexivity;rewrite bpow_plus.
  replace (bpow radix2 12) with 4096 by (cbn;lra);reflexivity.
Qed.

(** ** The split words in real numbers *)
Theorem sg_rna_real : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  Rabs (fp32_word_real raw-fp32_word_real (tf32_rna_word raw))<=sg_residual (Rabs (fp32_word_real raw)).
Proof.
  intros raw Valid Small.
  destruct (sw_rna_units raw Valid Small) as [p [j [Ux [Uh _]]]].
  pose proof (sw_rna_error raw Valid Small) as E.
  destruct (fp32_units_real _ _ Ux) as [_ Rx];destruct (fp32_units_real _ _ Uh) as [_ Rh].
  rewrite Rx,Rh.
  set (u:=sw_units raw) in *;set (uh:=sw_units (tf32_rna_word raw)) in *.
  replace (IZR u*bpow radix2 (-149)-IZR uh*bpow radix2 (-149))%R with (IZR (u-uh)*bpow radix2 (-149))%R
    by (rewrite minus_IZR;ring).
  rewrite !Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  rewrite <-!abs_IZR.
  apply IZR_le in E;rewrite mult_IZR,plus_IZR in E.
  unfold sg_residual,sg_delta;rewrite sg_tau_units.
  pose proof (bpow_gt_0 radix2 (-149)) as B.
  pose proof (IZR_le _ _ (Z.abs_nonneg (u-uh))) as N1.
  assert (Q:IZR (Z.abs (u-uh))<=(IZR (Z.abs u)/2048+4096)) by lra.
  replace (/2048*(IZR (Z.abs u)*bpow radix2 (-149))+4096*bpow radix2 (-149))%R with
    ((IZR (Z.abs u)/2048+4096)*bpow radix2 (-149))%R by (field;lra).
  apply Rmult_le_compat_r;lra.
Qed.

Theorem sg_split_real : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  let x:=fp32_word_real raw in let h:=fp32_word_real (gt_split_hi raw) in let l:=fp32_word_real (gt_split_lo raw) in
  Rabs (x-h)<=sg_residual (Rabs x) /\ Rabs (x-h-l)<=sg_delta*Rabs (x-h)+sg_tau.
Proof.
  intros raw Valid Small x h l.
  split;[exact (sg_rna_real raw Valid Small)|].
  destruct (sw_difference_exact raw Valid Small) as [Vd [Ud Sd]].
  destruct (sw_rna_units raw Valid Small) as [p [j [Ux [Uh _]]]].
  destruct (fp32_units_real _ _ Ux) as [_ Rx];destruct (fp32_units_real _ _ Uh) as [_ Rh].
  destruct (fp32_units_real _ _ Ud) as [_ Rd].
  assert (D:fp32_word_real (sw_difference raw)=(x-h)%R).
  { unfold x,h,gt_split_hi;rewrite Rd,Rx,Rh,minus_IZR;ring. }
  pose proof (sg_rna_real _ Vd Sd) as Lo;rewrite D in Lo.
  unfold l;change (gt_split_lo raw) with (tf32_rna_word (sw_difference raw)).
  unfold sg_residual in Lo;exact Lo.
Qed.

(** The kept products [lo x*hi y + hi x*lo y + hi x*hi y] miss [x*y] by at most [sg_split_error]. *)
Theorem sg_product_split : forall x y hx lx hy ly:R,
  Rabs (x-hx)<=sg_residual (Rabs x) -> Rabs (x-hx-lx)<=sg_delta*Rabs (x-hx)+sg_tau ->
  Rabs (y-hy)<=sg_residual (Rabs y) -> Rabs (y-hy-ly)<=sg_delta*Rabs (y-hy)+sg_tau ->
  Rabs (x*y-(lx*hy+hx*ly+hx*hy))<=sg_split_error (Rabs x) (Rabs y).
Proof.
  intros x y hx lx hy ly Rx Ex Ry Ey.
  destruct sg_constants_positive as [D0 T0].
  set (X:=Rabs x) in *;set (Y:=Rabs y) in *.
  assert (Identity:(x*y-(lx*hy+hx*ly+hx*hy)=hx*((y-hy)-ly)+((x-hx)-lx)*y+lx*(y-hy))%R) by ring.
  rewrite Identity.
  assert (Hx:Rabs hx<=X+sg_residual X).
  { replace hx with (x-(x-hx))%R by ring;eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;fold X;lra]. }
  assert (Hey:Rabs ((y-hy)-ly)<=sg_delta*sg_residual Y+sg_tau).
  { eapply Rle_trans;[exact Ey|];apply Rplus_le_compat_r,Rmult_le_compat_l;[lra|exact Ry]. }
  assert (Hex:Rabs ((x-hx)-lx)<=sg_delta*sg_residual X+sg_tau).
  { eapply Rle_trans;[exact Ex|];apply Rplus_le_compat_r,Rmult_le_compat_l;[lra|exact Rx]. }
  assert (Hlx:Rabs lx<=sg_residual X+sg_delta*sg_residual X+sg_tau).
  { replace lx with ((x-hx)-((x-hx)-lx))%R by ring.
    eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra]. }
  eapply Rle_trans;[apply Rabs_triang|].
  eapply Rle_trans;[apply Rplus_le_compat_r,Rabs_triang|].
  rewrite !Rabs_mult;unfold sg_split_error.
  apply Rplus_le_compat;[apply Rplus_le_compat|];
    (apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos| |]);try assumption;unfold Y;lra.
Qed.

(** ** Sums *)
Lemma sg_izr_zsum : forall n f,IZR (zsum n f)=policy_sum n (fun i=>IZR (f i)).
Proof. induction n as [|n IH];intros f;[reflexivity|rewrite zsum_succ,plus_IZR,IH;reflexivity]. Qed.
Lemma sg_policy_sum_triple : forall n g,
  policy_sum (3*n) g=policy_sum n (fun k=>g (3*k)%nat+g (3*k+1)%nat+g (3*k+2)%nat).
Proof.
  induction n as [|n IH];intros g;[reflexivity|].
  replace (3*S n)%nat with (S (S (S (3*n)))) by lia;cbn [policy_sum];rewrite IH.
  replace (S (3*n)) with (3*n+1)%nat by lia;replace (S (3*n+1)) with (3*n+2)%nat by lia;ring.
Qed.
Lemma sg_policy_sum_minus : forall n f g,policy_sum n f-policy_sum n g=policy_sum n (fun i=>f i-g i).
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite <-IH;ring]. Qed.

(** The premises of an output [(r, c)]: the split body, valid caller words,
    every word of the output below [2^56] with its difference, and the K limit. *)
Definition sg_policy_premises s (A B:nat->Z) kact r c : Prop :=
  gt_arith s=GtSplitTf32 /\ tc_words_valid A /\ tc_words_valid B /\
  (forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true) /\
  (kact<=sg_kact_limit)%nat.

Definition sg_x s (A:nat->Z) r k := fp32_word_real (A (gt_a_index s r k)).
Definition sg_y s (B:nat->Z) r c k := fp32_word_real (B (gt_b_index s r k c)).
(** The exact real product of the caller's words, and the declared split error. *)
Definition sg_exact s A B kact r c := policy_sum kact (fun k=>sg_x s A r k*sg_y s B r c k).
Definition sg_split_total s A B kact r c :=
  policy_sum kact (fun k=>sg_split_error (Rabs (sg_x s A r k)) (Rabs (sg_y s B r c k))).

Lemma sg_term_real : forall s A B kact r c,sg_policy_premises s A B kact r c -> forall t,(t<3*kact)%nat ->
  (IZR (sg_term s A B r c t)*bpow radix2 (-298)=
   fp32_word_real (sg_src_a s A r t)*fp32_word_real (sg_src_b s B r c t))%R.
Proof.
  intros s A B kact r c [Split [AValid [BValid [Small Limit]]]].
  intros t T;destruct (sg_src_operands s A B kact r c Split AValid BValid Small Limit t T) as [Oa [_ [Ob _]]].
  destruct (fp32_units_real _ _ (tc_finite_units _ Oa)) as [_ Ra].
  destruct (fp32_units_real _ _ (tc_finite_units _ Ob)) as [_ Rb].
  rewrite Ra,Rb;unfold sg_term;rewrite mult_IZR.
  replace (bpow radix2 (-298)) with (bpow radix2 (-149)*bpow radix2 (-149))%R by (rewrite <-bpow_plus;reflexivity);ring.
Qed.
(** The exact ideal of the split terms is the sum of the kept products. *)
Lemma sg_ideal_real : forall s A B kact r c,sg_policy_premises s A B kact r c -> (IZR (sg_ideal s A B kact r c)*bpow radix2 (-298)=
  policy_sum kact (fun k=>
    fp32_word_real (gt_split_lo (A (gt_a_index s r k)))*fp32_word_real (gt_split_hi (B (gt_b_index s r k c)))+
    fp32_word_real (gt_split_hi (A (gt_a_index s r k)))*fp32_word_real (gt_split_lo (B (gt_b_index s r k c)))+
    fp32_word_real (gt_split_hi (A (gt_a_index s r k)))*fp32_word_real (gt_split_hi (B (gt_b_index s r k c)))))%R.
Proof.
  intros s A B kact r c Premises.
  unfold sg_ideal;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
  rewrite (policy_sum_ext _ _ (fun t=>fp32_word_real (sg_src_a s A r t)*fp32_word_real (sg_src_b s B r c t))%R)
    by (intros t T;rewrite Rmult_comm;exact (sg_term_real s A B kact r c Premises t T)).
  rewrite sg_policy_sum_triple;apply policy_sum_ext;intros k K.
  unfold sg_src_a,sg_src_b.
  destruct (sg_three_mod k 0 ltac:(lia)) as [M0 D0];destruct (sg_three_mod k 1 ltac:(lia)) as [M1 D1];
    destruct (sg_three_mod k 2 ltac:(lia)) as [M2 D2].
  rewrite Nat.add_0_r in M0,D0;rewrite M0,D0,M1,D1,M2,D2;cbn [sg_part_a sg_part_b Nat.eqb];ring.
Qed.
(** The kept products miss the exact product by at most the declared split error. *)
Lemma sg_split_sum : forall s A B kact r c,sg_policy_premises s A B kact r c ->
  Rabs (IZR (sg_ideal s A B kact r c)*bpow radix2 (-298)-sg_exact s A B kact r c)<=sg_split_total s A B kact r c.
Proof.
  intros s A B kact r c Premises;rewrite (sg_ideal_real s A B kact r c Premises).
  destruct Premises as [Split [AValid [BValid [Small Limit]]]].
  unfold sg_exact,sg_split_total;rewrite sg_policy_sum_minus.
  apply policy_sum_abs_le;intros k K;destruct (Small k K) as [Sa Sb].
  apply Bool.andb_true_iff in Sa as [Sa _];apply Bool.andb_true_iff in Sb as [Sb _].
  destruct (sg_split_real _ (AValid _) Sa) as [Ra Ea];destruct (sg_split_real _ (BValid _) Sb) as [Rb Eb].
  cbv beta;rewrite <-Rabs_Ropp;unfold sg_x,sg_y.
  match goal with |- Rabs (- (?S-?P))<=_=>replace (- (S-P))%R with (P-S)%R by ring end.
  exact (sg_product_split _ _ _ _ _ _ Ra Ea Rb Eb).
Qed.

(** Any word within [budget] units (of [2^-298]) of the ideal is within the declared bound of the exact product. *)
Theorem sg_word_policy : forall s A B kact r c,sg_policy_premises s A B kact r c -> forall word units (budget:Z),
  floating_finite_units Binary32 word=Some units ->
  (Z.abs (mma_tf32_seed_scale*units-sg_ideal s A B kact r c)<=budget)%Z ->
  Rabs (fp32_word_real word-sg_exact s A B kact r c)<=IZR budget*bpow radix2 (-298)+sg_split_total s A B kact r c.
Proof.
  intros s A B kact r c Premises word units budget Units Bound.
  destruct (fp32_units_real _ _ Units) as [_ Rw].
  assert (Scaled:Rabs (fp32_word_real word-IZR (sg_ideal s A B kact r c)*bpow radix2 (-298))<=IZR budget*bpow radix2 (-298)).
  { rewrite Rw.
    replace (IZR units*bpow radix2 (-149))%R with (IZR (mma_tf32_seed_scale*units)*bpow radix2 (-298))%R.
    2:{ rewrite mult_IZR;unfold mma_tf32_seed_scale;rewrite (IZR_pow2 149) by lia.
        replace (bpow radix2 (-149)) with (bpow radix2 149*bpow radix2 (-298))%R by (rewrite <-bpow_plus;reflexivity);ring. }
    rewrite <-Rmult_minus_distr_r,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-298))) by apply bpow_ge_0.
    apply Rmult_le_compat_r;[apply bpow_ge_0|rewrite <-minus_IZR,<-abs_IZR;apply IZR_le,Bound]. }
  pose proof (sg_split_sum s A B kact r c Premises) as S.
  replace (fp32_word_real word-sg_exact s A B kact r c)%R with
    ((fp32_word_real word-IZR (sg_ideal s A B kact r c)*bpow radix2 (-298))+
     (IZR (sg_ideal s A B kact r c)*bpow radix2 (-298)-sg_exact s A B kact r c))%R by ring.
  eapply Rle_trans;[apply Rabs_triang|lra].
Qed.

(** The source chain satisfies the bound with the sequential budget. *)
Theorem sg_source_policy : forall s A B kact r c,sg_policy_premises s A B kact r c ->
  exists units,floating_finite_units Binary32 (gt_chain s A B kact r c)=Some units /\
  Rabs (fp32_word_real (gt_chain s A B kact r c)-sg_exact s A B kact r c)<=
    IZR (tf32_source_budget (3*kact) (sg_norm s A B kact r c))*bpow radix2 (-298)+sg_split_total s A B kact r c.
Proof.
  intros s A B kact r c Premises.
  pose proof Premises as [Split [AValid [BValid [Small Limit]]]].
  destruct (sg_source_error s A B kact r c Split AValid BValid Small Limit) as [us [Us Bound]].
  exists us;split;[exact Us|exact (sg_word_policy s A B kact r c Premises _ _ _ Us Bound)].
Qed.

(** For every output of a guarded tile, under the device premise. *)
Theorem sg_guarded_policy : forall s t A B kact tile rho gam native value,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  exists units,floating_finite_units Binary32 value=Some units /\
  Rabs (fp32_word_real value-sg_exact s A B kact r c)<=
    IZR (tc_a100_budget (sg_instructions kact*10) (sg_norm s A B kact r c))*bpow radix2 (-298)+sg_split_total s A B kact r c.
Proof.
  intros s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit Conforming Chain r c.
  destruct (sg_guarded_output_error s t A B kact tile rho gam ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit
    native value Conforming Chain) as [un [Un Bound]].
  exists un;split;[exact Un|].
  exact (sg_word_policy s A B kact r c (conj (sg_split_arith_of s ShapeValid) (conj AValid (conj BValid
    (conj (sg_source_small s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit) Limit))))
    value un _ Un Bound).
Qed.
