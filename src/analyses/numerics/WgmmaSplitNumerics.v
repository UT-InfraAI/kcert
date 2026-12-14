(** * The output relation of the split-TF32 [wgmma] machine with accumulator promotion (#596, part of #560).
    For a guarded tile of a caller of the split GEMM source, each promoted
    group of 48 instructions is the TF32 [wgmma] machine on a window of the
    expanded instance (analyses/wgmma/WgmmaSplitOutput.v), within the chained
    envelope of 48 instructions; the FP32 fold of the group results by
    [fma(1.0, partial, acc)] is a sequential FMA chain within its budget
    ([tf32_chain_error_within]); and the split source chain is within its
    sequential budget of the same exact dot ([sg_source_error]). So every
    published word of a run is the source word, or both are finite and within
    [wsg_output_budget] FP32 units. A tile that fails the guard publishes the
    source word itself. The device premise
    [wgmma_tf32_numerical_conformance params] is an explicit hypothesis.

    Since #798 the relation is stated first for any expanded words of
    spec/machine/WgmmaExpandedTf32Contraction.v, relative to the expanded
    source chain ([wx_tile_values_related_at], [wx_run_related], with the
    budget [wx_output_budget]); the split relation is its instance at the
    split words, where the expanded source chain is the source's [gt_chain]
    and the budget is [wsg_output_budget] ([wsg_from_expanded]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics SplitTf32Numerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
Import ListNotations.
Open Scope nat_scope.

(** One promoted output: its word is finite and within the native budget of the exact dot. *)
Definition wsp_native_budget params groups (norm:Z) :=
  (tf32_source_budget groups (norm+Z.of_nat groups*wsp_group_budget params norm)+Z.of_nat groups*wsp_group_budget params norm)%Z.
Theorem wsp_promoted_error : forall params,wsp_profile_admissible params ->
  forall native s plan a b tile m n image_a image_b (partial:nat->Z),
  wg_depth s=wg_steps s*8 -> wg_steps s<=sg_chain_limit ->
  tc_words_valid a -> tc_words_valid b -> wg_guardb s a b tile=true ->
  m<64 -> n<wg_tile_n s -> wg_tile_row s tile+m<wg_rows s -> wg_tile_col s tile+n<wg_cols s ->
  wg_staged s plan a b tile image_a image_b ->
  wgmma_tf32_numerical_conformance params native ->
  let G:=(wg_steps s+wsp_group-1)/wsp_group in
  (forall g,g<G -> wg_native_chain native plan tile image_a image_b m n
    (seq (wsp_group*g) (Nat.min wsp_group (wg_steps s-wsp_group*g))) 0%Z (partial g)) ->
  exists un,floating_finite_units Binary32 (wsp_promoted partial G)=Some un /\
  (Z.abs (mma_tf32_seed_scale*un-wg_ideal s a b (wg_tile_row s tile+m) (wg_tile_col s tile+n))<=
    wsp_native_budget params G (wg_norm s a b (wg_tile_row s tile+m) (wg_tile_col s tile+n)))%Z.
Proof.
  intros params [Inner [Within Fold]] native s plan a b tile m n image_a image_b partial Depth Chain Av Bv Guard M N R C Staged
    Conforming G Groups.
  set (row:=wg_tile_row s tile+m);set (col:=wg_tile_col s tile+n).
  set (norm:=wg_norm s a b row col);set (gb:=wsp_group_budget params norm).
  set (cnt:=fun g=>Nat.min wsp_group (wg_steps s-wsp_group*g)).
  destruct wsp_limits as [Lc [Ln Lk]].
  assert (Cover:wg_steps s<=wsp_group*G).
  { unfold G,wsp_group;pose proof (Nat.div_mod (wg_steps s+48-1) 48 ltac:(lia));
      pose proof (Nat.mod_upper_bound (wg_steps s+48-1) 48 ltac:(lia));lia. }
  assert (Ceil:wsp_group*G<=wg_steps s+wsp_group-1).
  { unfold G,wsp_group;pose proof (Nat.div_mod (wg_steps s+48-1) 48 ltac:(lia));lia. }
  assert (Gmax:G<=wsp_fold_steps).
  { unfold G,wsp_fold_steps,wsp_group;rewrite Lc in Chain.
    assert ((wg_steps s+48-1)/48<81) by (apply Nat.Div0.div_lt_upper_bound;lia);lia. }
  pose proof (mma_tf32_denominator_positive params) as Hden;pose proof (mma_tf32_flush_noise_nonnegative params) as Hnoise.
  (* the norm *)
  assert (NormPos:(0<=norm)%Z) by (unfold norm,wg_norm;apply zsum_nonnegative;intros;lia).
  assert (NormLe:(norm<=sg_norm_limit)%Z).
  { unfold norm,wg_norm;rewrite Ln.
    assert (Each:(zsum (wg_depth s) (fun k=>Z.abs (wg_term_units s a b row col k))<=zsum (wg_depth s) (fun _=>2^410))%Z).
    { apply zsum_le;intros k K;unfold wg_term_units;rewrite Z.abs_mul.
      destruct (wg_ok_operand _ (Av _) (wgg_guard_left s a b tile m Guard M R k K)) as [_ [_ Ba]].
      destruct (wg_ok_operand _ (Bv _) (wgg_guard_right s a b tile n Guard N C k K)) as [_ [_ Bb]].
      fold row in Ba;fold col in Bb.
      change (2^410)%Z with (2^205*2^205)%Z;apply Z.mul_le_mono_nonneg;lia. }
    rewrite wsp_zsum_const in Each.
    assert (Z.of_nat (wg_depth s)<=Z.of_nat (3*(1280*8)))%Z by (rewrite Depth,Lc in *;lia).
    assert (Z.of_nat (wg_depth s)*2^410<=Z.of_nat (3*(1280*8))*2^410)%Z by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  (* every group *)
  assert (Group:forall g,g<G -> exists u,floating_finite_units Binary32 (partial g)=Some u /\
    (Z.abs (mma_tf32_seed_scale*u-zsum (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k)))<=gb)%Z /\
    (zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k)))<=norm)%Z).
  { intros g Gg.
    assert (Fit:wsp_group*g+cnt g<=wg_steps s) by (unfold cnt;unfold wsp_group in *;lia).
    pose proof (wsp_window_chain native plan tile image_a image_b m n (wsp_group*g) (seq 0 (cnt g)) 0%Z (partial g)
      ltac:(rewrite <-wsp_seq_shift;exact (Groups g Gg))) as WChain.
    rewrite <-(wsp_window_steps s (cnt g)) in WChain.
    destruct (wg_guarded_output_error_within (wsp_window s (cnt g)) (wsp_window_plan plan (wsp_group*g))
      (wsp_window_word s a (wsp_group*g) (cnt g)) (wsp_window_word s b (wsp_group*g) (cnt g)) tile m n
      (wsp_window_image image_a (wsp_group*g)) (wsp_window_image image_b (wsp_group*g))
      ltac:(rewrite wsp_window_steps;cbn [wsp_window wg_depth];lia)
      ltac:(intros i;apply Av) ltac:(intros i;apply Bv)
      (wsp_window_guard s a b tile (wsp_group*g) (cnt g) ltac:(rewrite Depth;lia) Guard)
      M N R C (wsp_window_staged s plan a b tile image_a image_b (wsp_group*g) (cnt g) Depth Fit Staged)
      params sg_chain_limit sg_norm_limit Inner Within
      ltac:(rewrite wsp_window_steps,Lc;unfold cnt,wsp_group;lia)
      ltac:(cbn [wsp_window wg_depth];rewrite Ln;unfold cnt,wsp_group;
            assert (Z.of_nat (8*Nat.min 48 (wg_steps s-48*g))<=Z.of_nat (3*(1280*8)))%Z by lia;
            apply Z.mul_le_mono_nonneg_r;lia)
      native (partial g) Conforming WChain) as [u [U Bound]].
    exists u;split;[exact U|].
    assert (Ideal:wg_ideal (wsp_window s (cnt g)) (wsp_window_word s a (wsp_group*g) (cnt g))
      (wsp_window_word s b (wsp_group*g) (cnt g)) row col=zsum (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k))).
    { unfold wg_ideal;cbn [wsp_window wg_depth];apply zsum_ext;intros k K;apply wsp_window_terms,K. }
    assert (Norm:wg_norm (wsp_window s (cnt g)) (wsp_window_word s a (wsp_group*g) (cnt g))
      (wsp_window_word s b (wsp_group*g) (cnt g)) row col=zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k)))).
    { unfold wg_norm;cbn [wsp_window wg_depth];apply zsum_ext;intros k K;rewrite wsp_window_terms by exact K;reflexivity. }
    (* the group's norm is part of the output's *)
    assert (Part:(zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k)))<=norm)%Z).
    { unfold norm,wg_norm;replace (wg_depth s) with (8*wg_steps s) by lia.
      rewrite <-(wsp_partition G (fun k=>Z.abs (wg_term_units s a b row col k)) (wg_steps s) Cover).
      fold cnt.
      apply (wsp_zsum_single_le G (fun g0=>zsum (8*cnt g0) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g0)+k)))) g);
        [intros;apply zsum_nonnegative;intros;lia|exact Gg]. }
    split;[|exact Part].
    change (wg_tile_row (wsp_window s (cnt g)) tile+m) with row in Bound.
    change (wg_tile_col (wsp_window s (cnt g)) tile+n) with col in Bound.
    rewrite Ideal,Norm in Bound;rewrite wsp_window_steps in Bound.
    apply (Z.le_trans _ _ _ Bound);unfold gb,wsp_group_budget,tc_budget.
    apply (Z.le_trans _ (accumulation_error_budget (wsp_group*mma_tf32_rounding_allowances params) (mma_tf32_denominator params)
      (mma_tf32_flush_noise params) (zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k)))))).
    - apply accumulation_steps_monotone;[apply Nat.mul_le_mono_r;unfold cnt;lia|exact Hden|exact Hnoise|].
      apply zsum_nonnegative;intros;lia.
    - apply accumulation_error_budget_monotone;[exact Hden|exact Part]. }
  (* the fold *)
  set (u:=fun g=>tc_units (partial g)).
  assert (Units:forall g,g<G -> floating_finite_units Binary32 (partial g)=Some (u g)).
  { intros g Gg;destruct (Group g Gg) as [v [V _]];unfold u,tc_units;rewrite V;reflexivity. }
  assert (Each:forall g,g<G -> (Z.abs (mma_tf32_seed_scale*u g)<=
    zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k)))+gb)%Z).
  { intros g Gg;destruct (Group g Gg) as [v [V [B _]]];rewrite (Units g Gg) in V;injection V as <-.
    pose proof (zsum_abs (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k))) as Ab;cbn beta in Ab;lia. }
  assert (GbPos:(0<=gb)%Z) by (unfold gb,wsp_group_budget,tc_budget;apply accumulation_error_nonnegative;assumption).
  assert (NormSum:zsum G (fun g=>zsum (8*cnt g) (fun k=>Z.abs (wg_term_units s a b row col (8*(wsp_group*g)+k))))=norm).
  { unfold norm,wg_norm;replace (wg_depth s) with (8*wg_steps s) by lia;exact (wsp_partition G _ (wg_steps s) Cover). }
  assert (IdealSum:zsum G (fun g=>zsum (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k)))=
    wg_ideal s a b row col).
  { unfold wg_ideal;replace (wg_depth s) with (8*wg_steps s) by lia;exact (wsp_partition G _ (wg_steps s) Cover). }
  assert (AbsSum:(tf32_prefix_abs (fun g=>2^149*u g)%Z G<=norm+Z.of_nat G*gb)%Z).
  { rewrite tc_prefix_abs_zsum,<-NormSum,<-wsp_zsum_const,<-zsum_plus;apply zsum_le;intros g Gg.
    change (2^149)%Z with mma_tf32_seed_scale;apply Each,Gg. }
  assert (FoldLimit:(norm+Z.of_nat G*gb<=wsp_fold_limit params)%Z).
  { unfold wsp_fold_limit.
    assert (Gb:(gb<=wsp_group_budget params sg_norm_limit)%Z)
      by (unfold gb,wsp_group_budget,tc_budget;apply accumulation_error_budget_monotone;[exact Hden|exact NormLe]).
    assert (Z.of_nat G*gb<=Z.of_nat wsp_fold_steps*wsp_group_budget params sg_norm_limit)%Z.
    { apply Z.mul_le_mono_nonneg;lia. }
    lia. }
  destruct (tf32_chain_error_within wsp_fold_steps (wsp_fold_limit params)
    ltac:(unfold wsp_fold_limit,wsp_fold_steps;assert (0<=sg_norm_limit)%Z by (rewrite Ln;lia);
          assert (0<=wsp_group_budget params sg_norm_limit)%Z by
            (unfold wsp_group_budget,tc_budget;apply accumulation_error_nonnegative;[exact Hden|exact Hnoise|unfold sg_norm_limit;lia]);
          lia) Fold
    (fun _=>wsp_one) partial (fun _=>2^149)%Z u G
    ltac:(intros g Gg;split;[exact wsp_one_units|apply Units,Gg]) Gmax
    ltac:(apply (Z.le_trans _ _ _ AbsSum FoldLimit))) as [final [Final FoldBound]].
  exists final;split;[rewrite wsp_promoted_chain_word;exact Final|].
  rewrite tc_prefix_sum_zsum in FoldBound.
  assert (FoldBudget:(tf32_source_budget G (tf32_prefix_abs (fun g=>2^149*u g)%Z G)<=
    tf32_source_budget G (norm+Z.of_nat G*gb))%Z)
    by (unfold tf32_source_budget;apply accumulation_norm_monotone;[lia|exact AbsSum]).
  assert (Natives:(Z.abs (zsum G (fun g=>2^149*u g)%Z-wg_ideal s a b row col)<=Z.of_nat G*gb)%Z).
  { rewrite <-IdealSum,<-wsp_zsum_const.
    replace (zsum G (fun g=>2^149*u g)%Z-zsum G (fun g=>zsum (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k))))%Z
      with (zsum G (fun g=>2^149*u g-zsum (8*cnt g) (fun k=>wg_term_units s a b row col (8*(wsp_group*g)+k)))%Z).
    2:{ apply wsp_zsum_minus. }
    apply (Z.le_trans _ _ _ (zsum_abs _ _));apply zsum_le;intros g Gg.
    destruct (Group g Gg) as [v [V [B _]]];rewrite (Units g Gg) in V;injection V as <-;exact B. }
  unfold wsp_native_budget;fold row col;fold norm;fold gb.
  change mma_tf32_seed_scale with (2^149)%Z.
  lia.
Qed.

(** ** Any expanded words (#798)
    The output relation of a guarded tile holds for any expanded words of
    spec/machine/WgmmaExpandedTf32Contraction.v whose padding terms
    ([k < pad]) are [+0]: the native word is within [wsp_native_budget] of
    the exact dot of the expanded instance ([wsp_promoted_error]), and the
    expanded source chain of the [3*(D - pad)] rounded products after the
    padding is within its sequential budget of the same dot
    ([wx_source_error]). The split kernel is the instance at [wsp_xa],
    [wsp_xb] (below); a pre-split kernel is the instance at the words it
    loads. *)
Theorem wx_source_error : forall s (xa xb:nat->nat->nat->Z) row col pad,
  wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  (forall p k,p<3 -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  (forall p k,p<3 -> k<wg_depth s -> wg_operand_okb (xa p row k)=true /\ wg_operand_okb (xb p col k)=true) ->
  exists us,floating_finite_units Binary32 (wx_source_value s xa xb row col)=Some us /\
  (Z.abs (mma_tf32_seed_scale*us-wg_ideal (wsp_shape s) (wx_a s xa) (wx_b s xb) row col)<=
    tf32_source_budget (3*(wg_depth s-pad)) (wx_norm s xa xb row col))%Z.
Proof.
  intros s xa xb row col pad M8 Limit Pad Va Vb Zero Ok.
  set (a:=fun t=>tf32_rna_word (xa (t mod 3) row (pad+t/3)));set (b:=fun t=>tf32_rna_word (xb (t mod 3) col (pad+t/3))).
  set (n:=3*(wg_depth s-pad)).
  destruct wsp_limits as [Lc [Ln Lk]].
  assert (Op:forall t,t<n -> mma_tf32_operandb (a t)=true /\ (Z.abs (tc_units (a t))<=2^205)%Z /\
    mma_tf32_operandb (b t)=true /\ (Z.abs (tc_units (b t))<=2^205)%Z).
  { intros t T;assert (P:t mod 3<3) by (apply Nat.mod_upper_bound;lia).
    assert (K:pad+t/3<wg_depth s) by (assert (t/3<wg_depth s-pad) by (apply Nat.Div0.div_lt_upper_bound;unfold n in T;lia);lia).
    destruct (Ok _ _ P K) as [Oa Ob].
    destruct (wg_ok_operand _ (Va _ _ _) Oa) as [_ [Pa Ba]];destruct (wg_ok_operand _ (Vb _ _ _) Ob) as [_ [Pb Bb]].
    unfold a,b;repeat split;assumption. }
  assert (Units:forall t,t<n ->
    floating_finite_units Binary32 (a t)=Some (tc_units (a t)) /\ floating_finite_units Binary32 (b t)=Some (tc_units (b t))).
  { intros t T;destruct (Op t T) as [Oa [_ [Ob _]]];split;apply tc_operand_units;assumption. }
  assert (Norm:(tf32_prefix_abs (fun t=>tc_units (a t)*tc_units (b t))%Z n<=sg_norm_limit)%Z).
  { rewrite tc_prefix_abs_zsum.
    assert (Each:(zsum n (fun t=>Z.abs (tc_units (a t)*tc_units (b t)))<=zsum n (fun _=>2^410))%Z).
    { apply zsum_le;intros t T;destruct (Op t T) as [_ [Ba [_ Bb]]].
      rewrite Z.abs_mul;change (2^410)%Z with (2^205*2^205)%Z;apply Z.mul_le_mono_nonneg;lia. }
    rewrite wsp_zsum_const in Each;rewrite Ln.
    assert (n<=3*(1280*8)) by (unfold n;unfold wsp_depth_limit in Limit;lia).
    assert (Z.of_nat n*2^410<=Z.of_nat (3*(1280*8))*2^410)%Z by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  destruct (tf32_chain_error_within sg_fma_limit sg_norm_limit ltac:(vm_compute;discriminate) sg_source_headroom
    a b (fun t=>tc_units (a t)) (fun t=>tc_units (b t)) n Units
    ltac:(unfold sg_fma_limit;rewrite Lk;unfold n;unfold wsp_depth_limit in Limit;lia) Norm) as [us [Us Bound]].
  exists us;split.
  - rewrite (wx_source_chain s xa xb row col pad Pad Zero);exact Us.
  - rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in Bound.
    rewrite (wx_ideal_regroup s xa xb row col pad M8 Pad Zero),(wx_norm_regroup s xa xb row col pad M8 Pad Zero).
    unfold mma_tf32_seed_scale;exact Bound.
Qed.

(** The output budget of a guarded output whose norm is [norm]: the source
    chain's sequential budget over the [3*(D - pad)] products after the
    padding, plus the promoted native budget. *)
Definition wx_output_budget params s pad (norm:Z) :=
  budget_ceil (tf32_source_budget (3*(wg_depth s-pad)) norm+wsp_native_budget params (wsp_groups s) norm) mma_tf32_seed_scale.
(** Every value a warpgroup may publish for a tile of the expanded machine is
    related to the expanded source chain. *)
Theorem wx_tile_values_related_at : forall params,wsp_profile_admissible params ->
  forall native s plan (xa xb:nat->nat->nat->Z) pad tile image_a image_b value t i,
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  wgmma_tf32_numerical_conformance params native ->
  wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile image_a image_b ->
  wx_tile_values native s plan xa xb tile image_a image_b value ->
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
  (forall p k,p<3 -> k<pad ->
    xa p (wg_tile_row s tile+wg_d_row t i) k=0%Z /\ xb p (wg_tile_col s tile+wg_d_col t i) k=0%Z) ->
  tc_output_related
    (wx_output_budget params s pad (wx_norm s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)))
    (wx_source_value s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)) (value t i).
Proof.
  intros params Admissible native s plan xa xb pad tile image_a image_b value t i TileValid M8 Limit Pad Va Vb
    Conforming Staged Values T I R C Zero.
  pose proof (Values t i T I R C) as V.
  destruct (wg_d_fragment_in_tile _ TileValid t i T I) as [Rm Cn].
  destruct (wx_guardb s xa xb tile) eqn:G.
  2:{ left;exact V. }
  right.
  set (row:=wg_tile_row s tile+wg_d_row t i) in *;set (col:=wg_tile_col s tile+wg_d_col t i) in *.
  (* the native word *)
  destruct (wsp_depth s M8) as [D3 S3].
  destruct wsp_limits as [Lc [Ln Lk]].
  assert (Steps:wg_steps (wsp_shape s)<=sg_chain_limit).
  { rewrite S3,Lc;unfold wsp_depth_limit in Limit.
    assert (wg_depth s/8<=1280) by (apply Nat.Div0.div_le_upper_bound;lia);lia. }
  assert (Row:(wg_tile_row (wsp_shape s) tile+wg_d_row t i<wg_rows (wsp_shape s))) by exact R.
  assert (Col:(wg_tile_col (wsp_shape s) tile+wg_d_col t i<wg_cols (wsp_shape s))) by exact C.
  destruct V as [partial [Chains Promoted]].
  destruct (wsp_promoted_error params Admissible native (wsp_shape s) plan (wx_a s xa) (wx_b s xb)
    tile (wg_d_row t i) (wg_d_col t i) image_a image_b partial D3 Steps (wx_a_valid s xa Va) (wx_b_valid s xb Vb)
    G Rm Cn Row Col Staged Conforming Chains) as [un [Un NativeBound]].
  fold (wsp_groups s) in Un,NativeBound;rewrite <-Promoted in Un.
  change (wg_tile_row (wsp_shape s) tile+wg_d_row t i) with row in NativeBound.
  change (wg_tile_col (wsp_shape s) tile+wg_d_col t i) with col in NativeBound.
  (* the source word *)
  destruct (wx_source_error s xa xb row col pad M8 Limit Pad Va Vb Zero
    (fun p k P K=>wx_guard_words s xa xb tile (wg_d_row t i) (wg_d_col t i) M8 G Rm Cn R C p k P K)) as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold wx_output_budget.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

(** Every word a run publishes is an active output, related to its expanded source chain. *)
Definition wx_outputs_related params s (xa xb:nat->nat->nat->Z) pad (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<wg_rows s /\ col<wg_cols s /\ index=wg_output_index s row col /\
    tc_output_related (wx_output_budget params s pad (wx_norm s xa xb row col)) (wx_source_value s xa xb row col) word.
Theorem wx_run_related : forall params,wsp_profile_admissible params ->
  forall native s plan grid (xa xb:nat->nat->nat->Z) pad actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  (forall p row col k,p<3 -> row<wg_rows s -> col<wg_cols s -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wx_outputs_related params s xa xb pad start ->
  wx_run native s plan grid xa xb actions start final ->
  wx_outputs_related params s xa xb pad final.
Proof.
  intros params Admissible native s plan grid xa xb pad actions start final Conforming TileValid M8 Limit Pad Va Vb Zero
    Prior Run.
  induction Run as [state0|action actions state0 middle final Step Rest IH];[exact Prior|apply IH].
  destruct Step as [bid state0 image_a image_b value Bid tile Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wx_tile_values_related_at params Admissible native s plan xa xb pad tile image_a image_b value t i
    TileValid M8 Limit Pad Va Vb Conforming Staged Values T I R C (fun p k P K=>Zero p _ _ k P R C K)).
Qed.

(** ** The composed output relation *)
(** A caller's [3*D/8] instructions in [ceil(3*D/8/48)] promoted groups; the output budget is the
    source chain's sequential budget plus the promoted native budget ([wsp_native_budget]: each
    group within the chained envelope of 48 instructions over the output's norm, and the FP32 fold
    of the group results within the sequential budget over that norm plus those envelopes). *)
Definition wsp_caller_groups (kact:nat) := (wsp_instructions kact+wsp_group-1)/wsp_group.
Definition wsg_output_budget params gs A B kact row col :=
  budget_ceil (tf32_source_budget (3*kact) (sg_norm gs A B kact row col)+
    wsp_native_budget params (wsp_caller_groups kact) (sg_norm gs A B kact row col)) mma_tf32_seed_scale.
(** The split relation is the relation of the expanded words at [wsp_xa],
    [wsp_xb]: the padding of the caller instance is [wgg_pad kact], its
    expanded source chain is the source's [gt_chain] and its budget is
    [wsg_output_budget]. *)
Lemma wsg_depth_limit : forall kact s,wg_depth s=wgg_pad kact+kact -> kact<=wsp_depth_limit -> wg_depth s<=wsp_depth_limit.
Proof.
  intros kact s D K;rewrite D,wgg_pad_sum;unfold wgg_depth,wsp_depth_limit in *.
  pose proof (Nat.div_mod (kact+31) 32 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+31) 32 ltac:(lia)).
  assert ((kact+31)/32<=320) by lia;lia.
Qed.
Lemma wsg_pad_le : forall kact s,wg_depth s=wgg_pad kact+kact -> wgg_pad kact<=wg_depth s.
Proof. intros;lia. Qed.
Lemma wsg_from_expanded : forall params gs (A B:nat->Z) rows kact,
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> forall row col word,
  tc_output_related
    (wx_output_budget params (wgg_shape gs rows kact) (wgg_pad kact)
      (wx_norm (wgg_shape gs rows kact) (wsp_xa (wgg_shape gs rows kact) (wgg_a gs A kact))
        (wsp_xb (wgg_shape gs rows kact) (wgg_b gs B kact)) row col))
    (wx_source_value (wgg_shape gs rows kact) (wsp_xa (wgg_shape gs rows kact) (wgg_a gs A kact))
      (wsp_xb (wgg_shape gs rows kact) (wgg_b gs B kact)) row col) word ->
  tc_output_related (wsg_output_budget params gs A B kact row col) (gt_chain gs A B kact row col) word.
Proof.
  intros params gs A B rows kact Split Unbatched row col word Rel.
  change (wx_source_value (wgg_shape gs rows kact) (wsp_xa (wgg_shape gs rows kact) (wgg_a gs A kact))
    (wsp_xb (wgg_shape gs rows kact) (wgg_b gs B kact)) row col) with
    (wsp_source_value (wgg_shape gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col) in Rel.
  change (wx_norm (wgg_shape gs rows kact) (wsp_xa (wgg_shape gs rows kact) (wgg_a gs A kact))
    (wsp_xb (wgg_shape gs rows kact) (wgg_b gs B kact)) row col) with
    (wg_norm (wsp_shape (wgg_shape gs rows kact)) (wsp_a (wgg_shape gs rows kact) (wgg_a gs A kact))
      (wsp_b (wgg_shape gs rows kact) (wgg_b gs B kact)) row col) in Rel.
  rewrite (wsg_source_value_chain gs A B rows kact Split Unbatched),(wsg_norm_identity gs A B rows kact Unbatched) in Rel.
  unfold wx_output_budget in Rel;unfold wsg_output_budget.
  replace (wg_depth (wgg_shape gs rows kact)-wgg_pad kact) with kact in Rel by (rewrite (wsg_depth_split gs rows kact);lia).
  assert (Groups:wsp_groups (wgg_shape gs rows kact)=wsp_caller_groups kact).
  { destruct (wsp_depth _ (wgg_depth_mod8 gs rows kact)) as [_ S3].
    unfold wsp_groups,wsp_caller_groups,wsp_instructions;rewrite S3;reflexivity. }
  rewrite Groups in Rel;exact Rel.
Qed.
(** Every value a warpgroup may publish for a tile of a caller is related to the source word. *)
Theorem wsg_tile_values_related_at : forall params,wsp_profile_admissible params ->
  forall native gs (A B:nat->Z) rows kact plan tile image_a image_b value t i,
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B ->
  wgmma_tf32_numerical_conformance params native ->
  let s:=wgg_shape gs rows kact in
  wg_staged (wsp_shape s) plan (wsp_a s (wgg_a gs A kact)) (wsp_b s (wgg_b gs B kact)) tile image_a image_b ->
  wsp_tile_values native s plan (wgg_a gs A kact) (wgg_b gs B kact) tile image_a image_b value ->
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
  tc_output_related (wsg_output_budget params gs A B kact (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i))
    (gt_chain gs A B kact (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)) (value t i).
Proof.
  intros params Admissible native gs A B rows kact plan tile image_a image_b value t i Split Unbatched Limit Av Bv
    Conforming s Staged Values T I R C.
  exact (wsg_from_expanded params gs A B rows kact Split Unbatched _ _ _
    (wx_tile_values_related_at params Admissible native s plan (wsp_xa s (wgg_a gs A kact)) (wsp_xb s (wgg_b gs B kact)) (wgg_pad kact) tile image_a image_b value t i
      eq_refl (wgg_depth_mod8 gs rows kact) (wsg_depth_limit kact s (wsg_depth_split gs rows kact) Limit)
      (wsg_pad_le kact s (wsg_depth_split gs rows kact))
      (wsp_xa_valid s _ (wgg_a_valid gs A kact Av)) (wsp_xb_valid s _ (wgg_b_valid gs B kact Bv))
      Conforming Staged Values T I R C (fun p k P K=>wsg_pad_words gs A B rows kact Unbatched p k _ _ K))).
Qed.

(** ** Runs *)
Definition wsg_outputs_related params gs (A B:nat->Z) rows kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,(row<rows)%nat /\ (col<gt_columns gs)%nat /\ index=(row*gt_columns gs+col)%nat /\
    tc_output_related (wsg_output_budget params gs A B kact row col) (gt_chain gs A B kact row col) word.
Lemma wsg_run_related : forall params,wsp_profile_admissible params ->
  forall native gs grid (A B:nat->Z) rows kact base actions start final,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B ->
  wsg_outputs_related params gs A B rows kact start ->
  wsp_run native (wgg_shape gs rows kact) (wsp_plan base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions start final ->
  wsg_outputs_related params gs A B rows kact final.
Proof.
  intros params Admissible native gs grid A B rows kact base actions start final Conforming Split Unbatched Limit Av Bv Prior Run.
  induction Run as [state0|action actions state0 middle final Step Rest IH];[exact Prior|apply IH].
  destruct Step as [bid state0 image_a image_b value Bid tile Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;exists (wg_tile_row (wgg_shape gs rows kact) tile+wg_d_row t i),
    (wg_tile_col (wgg_shape gs rows kact) tile+wg_d_col t i).
  split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wsg_tile_values_related_at params Admissible native gs A B rows kact (wsp_plan base) tile image_a image_b value t i
    Split Unbatched Limit Av Bv Conforming Staged Values T I R C).
Qed.
Theorem wsg_caller_machine_at : forall params,wsp_profile_admissible params ->
  forall native gs grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> 0<gt_columns gs -> kact<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B -> 0<rows ->
  wsp_shape_validb (wgg_shape gs rows kact)=true /\
  (forall base tile,wgg_base_validb base=true ->
    wg_plan_validb (wsp_shape (wgg_shape gs rows kact)) (wsp_plan base) tile=true) /\
  (forall base actions state,
    wsp_run native (wgg_shape gs rows kact) (wsp_plan base) grid (wgg_a gs A kact) (wgg_b gs B kact) actions wg_initial state ->
    wsg_outputs_related params gs A B rows kact state).
Proof.
  intros params Admissible native gs grid A B rows kact Conforming Split Unbatched Columns Limit Av Bv Rows.
  split;[apply wsg_shape_valid;assumption|split;[intros base tile Base;apply wsp_plan_valid,Base|]].
  intros base actions state Run.
  exact (wsg_run_related params Admissible native gs grid A B rows kact base actions wg_initial state Conforming Split Unbatched
    Limit Av Bv (fun index word In=>False_ind _ In) Run).
Qed.
