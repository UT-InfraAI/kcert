(** The distinct numerical policy of the direct TFloat32 wide pointwise
    kernel. The source FMA recurrence consumes RNE-projected views. Its
    actual WGMMA word may differ within the existing contraction budget.
    The exact scalar consumer acts on that word, once per live index. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics TmaTfloat32Rne WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction Tf32MmaContraction.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaGemmPlan WgmmaWidePlan WgmmaTmaRneOperands WgmmaTf32Output.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics WgmmaGemmNumerics.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail.
Import ListNotations.
Open Scope nat_scope.

Definition wrn_words (words:nat->Z) index := tf32_rne_word (words index).

Definition wrn_source (source:gt_shape) (a b:nat->Z) (depth row col:nat) :=
  fold_left (fun acc k=>gt_fma_word (wrn_words a (gt_a_index source row k))
    (wrn_words b (gt_b_index source row k col)) acc) (seq 0 depth) 0%Z.

Lemma wrn_source_chain : forall gs a b depth row col,
  gt_arith gs=GtTf32 ->
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  gt_chain gs (wrn_words a) (wrn_words b) depth row col=wrn_source gs a b depth row col.
Proof.
  intros gs a b depth row col Kind A B.
  unfold gt_chain,wrn_source;generalize (0%Z) as seed;induction (seq 0 depth) as [|k ks IH];intros seed;[reflexivity|].
  cbn [fold_left];rewrite IH;f_equal.
  unfold gt_step;rewrite Kind;unfold gt_tf32_step,wrn_words.
  rewrite !tma_rne_word_fixed_for_wgmma by (apply wrn_raw_domain;auto);reflexivity.
Qed.

Lemma wrn_operands_valid : forall a b gs depth,
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  tc_words_valid (wgg_a gs (wrn_words a) depth) /\ tc_words_valid (wgg_b gs (wrn_words b) depth).
Proof.
  intros a b gs depth A B;split;intros index;unfold wgg_a,wgg_b;
    destruct (index mod wgg_depth depth <? wgg_pad depth);try solve [change (0<=0<4294967296)%Z;lia];
    unfold wrn_words; first
      [exact (proj1 (tma_rne_word_facts _ (wrn_raw_domain _ (A _))))
      |exact (proj1 (tma_rne_word_facts _ (wrn_raw_domain _ (B _))))].
Qed.

Lemma wrn_guard_true_for : forall kind a b gs rows depth tile,
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  wg_guardb (ww_shape kind gs rows depth) (wgg_a gs (wrn_words a) depth)
    (wgg_b gs (wrn_words b) depth) tile=true.
Proof.
  intros kind a b gs rows depth tile A B;unfold wg_guardb;apply andb_true_iff;split;
    apply forallb_forall;intros i _;
    destruct (_ <? _);try reflexivity;apply forallb_forall;intros k _;
    unfold wgg_a,wgg_b;destruct (_ <? _);try reflexivity;
    apply wrn_rounded_guard;auto.
Qed.

Lemma wrn_guard_true : forall a b gs rows depth tile,
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  wg_guardb (ww_shape WwSingle gs rows depth) (wgg_a gs (wrn_words a) depth)
    (wgg_b gs (wrn_words b) depth) tile=true.
Proof. apply wrn_guard_true_for. Qed.

(** Both hardware widths consume the same ordered recurrence of projected
    operand words. Admission and the existing native conformance constrain
    each GEMM sample before any scalar or reduction publication. *)
Theorem wrn_tile_contraction : forall narrow params,wg_profile_admissible params ->
  forall native gs depth a b plan tile image_a image_b value thread reg,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0 ->
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  let shape:=ww_shape (ww_single_kind narrow) gs (gt_rows_cap gs) depth in
  let na:=wgg_a gs (wrn_words a) depth in let nb:=wgg_b gs (wrn_words b) depth in
  let row:=wg_tile_row shape tile+wg_d_row thread reg in
  let col:=wg_tile_col shape tile+wg_d_col thread reg in
  wg_shape_validb shape=true -> thread<128 -> reg<wg_d_registers (wg_tile_n shape) ->
  row<gt_rows_cap gs -> col<gt_columns gs ->
  wg_staged shape plan na nb tile image_a image_b ->
  wg_tile_values native shape plan na nb tile image_a image_b value ->
  tc_output_related (wgg_output_budget params shape na nb row col)
    (wrn_source gs a b depth row col) (value thread reg).
Proof.
  intros narrow params Allowed native gs depth a b plan tile image_a image_b value thread reg
    Conforming Kind Unbatched A B shape na nb row col Valid Thread Reg Row Col Stage Tile.
  destruct (wrn_operands_valid a b gs depth A B) as [Na Nb].
  assert (RowCapacity:row<wg_rows shape) by (unfold shape;cbn [ww_shape wg_rows];lia).
  assert (ColumnCapacity:col<wg_cols shape) by (unfold shape;exact Col).
  pose proof (wgg_tile_values_related_at params Allowed native shape plan na nb tile image_a image_b value
    thread reg Valid Na Nb Conforming Stage Tile Thread Reg RowCapacity ColumnCapacity) as Related.
  fold row col in Related.
  change (tc_output_related (wgg_output_budget params shape na nb row col)
    (wg_source_value (ww_shape (ww_single_kind narrow) gs (gt_rows_cap gs) depth)
      (wgg_a gs (wrn_words a) depth) (wgg_b gs (wrn_words b) depth) row col) (value thread reg)) in Related.
  rewrite ww_source_value_chain in Related by assumption.
  rewrite wrn_source_chain in Related by assumption.
  exact Related.
Qed.

(** Deep direct tiles use the same endpoint budget. The ordinary WGMMA
    machine's depth check is independent of this caller-domain theorem. *)
Theorem wrn_deep_tile_contraction : forall narrow native gs a b plan tile image_a image_b value thread reg depth,
  depth=wrn_deep_depth ->
  h100_wgmma_tf32_documented_conformance native ->
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0 ->
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  let params:=wgmma_tf32_documented_parameters in
  let shape:=ww_shape (ww_single_kind narrow) gs (gt_rows_cap gs) depth in
  let na:=wgg_a gs (wrn_words a) depth in let nb:=wgg_b gs (wrn_words b) depth in
  let row:=wg_tile_row shape tile+wg_d_row thread reg in
  let col:=wg_tile_col shape tile+wg_d_col thread reg in
  thread<128 -> reg<wg_d_registers (wg_tile_n shape) ->
  row<gt_rows_cap gs -> col<gt_columns gs ->
  wg_staged shape plan na nb tile image_a image_b ->
  wg_tile_values native shape plan na nb tile image_a image_b value ->
  tc_output_related (wgg_output_budget params shape na nb row col)
    (wrn_source gs a b depth row col) (value thread reg).
Proof.
  intros narrow native gs a b plan tile image_a image_b value thread reg depth Deep Conforming Kind Unbatched A B
    params shape na nb row col Thread Reg Row Col Stage Tile.
  destruct (wrn_operands_valid a b gs depth A B) as [Na Nb].
  destruct wrn_deep_native_headroom as [Inner Headroom].
  assert (Rows:row<wg_rows shape) by exact Row.
  assert (Cols:col<wg_cols shape) by exact Col.
  assert (Padded:wgg_depth wrn_deep_depth=wrn_deep_depth) by reflexivity.
  assert (Depth:wg_depth shape=depth).
  { change (wgg_depth depth=depth);now rewrite Deep. }
  pose proof (eq_trans Depth Deep) as ConcreteDepth.
  assert (Steps:wg_steps shape=4096).
  { exact (eq_trans (f_equal (fun d=>d/8) ConcreteDepth) (Nat.div_mul 4096 8 (Nat.neq_succ_0 7))). }
  assert (Whole:wg_depth shape=wg_steps shape*8).
  { exact (eq_trans ConcreteDepth (eq_sym (f_equal (fun s=>s*8) Steps))). }
  assert (Limit:(Z.of_nat (wg_depth shape)*2^410<=2^425)%Z).
  { rewrite Depth,Deep;vm_compute;discriminate. }
  assert (Guard:wg_guardb shape na nb tile=true) by (apply wrn_guard_true_for;assumption).
  assert (Width:wg_tile_n_validb (wg_tile_n shape)=true) by (destruct narrow;reflexivity).
  destruct (wg_d_fragment_in_tile (wg_tile_n shape) Width thread reg Thread Reg) as [TileRow TileCol].
  pose proof (Tile thread reg Thread Reg Rows Cols) as Native.
  rewrite Guard in Native.
  destruct (wg_guarded_output_error_within shape plan na nb tile (wg_d_row thread reg) (wg_d_col thread reg)
    image_a image_b Whole Na Nb Guard TileRow TileCol Rows Cols Stage params 4096 (2^425)
    Inner Headroom (Nat.eq_le_incl _ _ Steps) Limit native (value thread reg) Conforming Native)
    as [un [Un NativeError]].
  fold row col in NativeError.
  set (raw_a:=fun i=>wgg_a gs a depth (wg_index shape row i)).
  set (raw_b:=fun i=>wgg_b gs b depth (wg_index shape col i)).
  assert (Domain:forall i,i<depth -> wrn_rawb (raw_a i)=true /\ wrn_rawb (raw_b i)=true).
  { intros i _;unfold raw_a,raw_b,wgg_a,wgg_b;split;destruct (_ <? _);auto. }
  assert (ProjectedA:forall i,
    tf32_rne_word (raw_a i)=tf32_rna_word (na (wg_index shape row i))).
  { intros i;unfold raw_a,na,wgg_a;destruct (_ <? _);[reflexivity|].
    unfold wrn_words;symmetry;apply tma_rne_word_fixed_for_wgmma,wrn_raw_domain,A. }
  assert (ProjectedB:forall i,
    tf32_rne_word (raw_b i)=tf32_rna_word (nb (wg_index shape col i))).
  { intros i;unfold raw_b,nb,wgg_b;destruct (_ <? _);[reflexivity|].
    unfold wrn_words;symmetry;apply tma_rne_word_fixed_for_wgmma,wrn_raw_domain,B. }
  assert (SourceDepth:depth<=wrn_deep_depth) by now rewrite Deep.
  destruct (wrn_deep_source_chain raw_a raw_b depth SourceDepth Domain) as [us [Us SourceError]].
  cbv zeta in Us,SourceError.
  rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in SourceError.
  assert (Sum:tf32_prefix_sum (wg_term_units shape na nb row col) depth=wg_ideal shape na nb row col)
    by (rewrite tc_prefix_sum_zsum;unfold wg_ideal;now rewrite Depth).
  assert (Norm:tf32_prefix_abs (wg_term_units shape na nb row col) depth=wg_norm shape na nb row col)
    by (rewrite tc_prefix_abs_zsum;unfold wg_norm;now rewrite Depth).
  assert (Source:tf32_chain_word (fun i=>tf32_rne_word (raw_a i)) (fun i=>tf32_rne_word (raw_b i)) depth=
                 wg_source_value shape na nb row col).
  { unfold tf32_chain_word,wg_source_value;rewrite Depth.
    generalize 0%Z as initial;induction (seq 0 depth) as [|term rest IH];intros initial;[reflexivity|].
    cbn [fold_left];unfold wg_source_step.
    rewrite ProjectedA,ProjectedB;apply IH. }
  rewrite Source in Us.
  unfold shape,na,nb in Us.
  rewrite (ww_source_value_chain narrow),wrn_source_chain in Us by assumption.
  assert (Term:forall i,
    (tc_units (tf32_rne_word (raw_a i))*tc_units (tf32_rne_word (raw_b i)))%Z=
    wg_term_units shape na nb row col i).
  { intros i;unfold wg_term_units;now rewrite ProjectedA,ProjectedB. }
  rewrite (zsum_ext _ _ _ (fun i _=>Term i)) in SourceError.
  rewrite (zsum_ext _ _ _ (fun i _=>f_equal Z.abs (Term i))) in SourceError.
  rewrite <- (tc_prefix_sum_zsum (wg_term_units shape na nb row col) depth),
    <- (tc_prefix_abs_zsum (wg_term_units shape na nb row col) depth),Sum,Norm in SourceError.
  unfold tc_output_related,wgg_output_budget;right.
  exists us,un;split;[exact Us|split;[exact Un|]].
  rewrite Depth.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceError NativeError).
Qed.

(** The physical M capacity pads the last active cluster. Those additional
    rows read initialized original words, and the publisher only writes
    rows strictly below [live]. No operand outside the physical map is
    needed by the model. *)
Theorem wrn_live_tile_publication : forall hw params,wg_profile_admissible params ->
  forall native gs live depth a b plan tile image_a image_b value tail load thread reg,
  wgmma_tf32_numerical_conformance params native ->
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0 ->
  live<=gt_rows_cap gs -> gf_columns tail=gt_columns gs ->
  (forall i,wrn_rawb (a i)=true) -> (forall i,wrn_rawb (b i)=true) ->
  let shape:=ww_shape WwSingle gs (gt_rows_cap gs) depth in
  let na:=wgg_a gs (wrn_words a) depth in let nb:=wgg_b gs (wrn_words b) depth in
  let row:=wg_tile_row shape tile+wg_d_row thread reg in
  let col:=wg_tile_col shape tile+wg_d_col thread reg in
  wg_shape_validb shape=true -> thread<128 -> reg<wg_d_registers (wg_tile_n shape) ->
  row<live -> col<gt_columns gs ->
  wg_staged shape plan na nb tile image_a image_b ->
  wg_tile_values native shape plan na nb tile image_a image_b value ->
  let published:=gf_tile_word hw tail load row col (value thread reg) in
  tc_output_related (wgg_output_budget params shape na nb row col)
    (wrn_source gs a b depth row col) (value thread reg) /\
  published=gf_flat_word hw tail load (row*gt_columns gs+col) (value thread reg).
Proof.
  intros hw params Allowed native gs live depth a b plan tile image_a image_b value tail load thread reg
    Conforming Kind Unbatched Live Width A B shape na nb row col Valid Thread Reg Row Col Stage Tile published.
  split.
  - exact (wrn_tile_contraction false params Allowed native gs depth a b plan tile image_a image_b value
      thread reg Conforming Kind Unbatched A B Valid Thread Reg
      (Nat.lt_le_trans _ _ _ Row Live) Col Stage Tile).
  - unfold published;rewrite <-Width,gf_flat_is_tile_word;lia.
Qed.
