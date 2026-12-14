(** * The output relation of the TF32 [wgmma] GEMM machine (#581, part of #560).
    For a guarded tile, the chained [wgmma] result and the declared source
    chain meet at the same exact dot of the TF32-rounded operands, so their
    FP32 words are within [wgg_output_budget] units of [2^-149]: the source
    chain's own sequential budget plus the chained envelope of a profile
    admissible for the machine ([wg_profile_admissible],
    analyses/wgmma/WgmmaTf32Output.v; K up to 16384, #583). A tile that fails the guard publishes
    the source word itself. The device premise
    [wgmma_tf32_numerical_conformance params] is an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output.
Import ListNotations.
Open Scope nat_scope.

(** ** The composed output relation *)
Definition wgg_output_budget params s a b row col :=
  budget_ceil (tf32_source_budget (wg_depth s) (wg_norm s a b row col)+
    tc_budget params (wg_steps s*mma_tf32_rounding_allowances params) (wg_norm s a b row col)) mma_tf32_seed_scale.

Lemma wgg_guard_left : forall s a b tile m,wg_guardb s a b tile=true -> (m<64)%nat ->
  (wg_tile_row s tile+m<wg_rows s)%nat ->
  forall k,(k<wg_depth s)%nat -> wg_operand_okb (a (wg_index s (wg_tile_row s tile+m) k))=true.
Proof.
  intros s a b tile m Guard Row RowActive k K;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [Left _].
  rewrite forallb_forall in Left;specialize (Left m ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in RowActive;rewrite RowActive,forallb_forall in Left;apply Left,in_seq;lia.
Qed.
Lemma wgg_guard_right : forall s a b tile n,wg_guardb s a b tile=true -> (n<wg_tile_n s)%nat ->
  (wg_tile_col s tile+n<wg_cols s)%nat ->
  forall k,(k<wg_depth s)%nat -> wg_operand_okb (b (wg_index s (wg_tile_col s tile+n) k))=true.
Proof.
  intros s a b tile n Guard Col ColActive k K;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Right].
  rewrite forallb_forall in Right;specialize (Right n ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in ColActive;rewrite ColActive,forallb_forall in Right;apply Right,in_seq;lia.
Qed.

(** The FP32 source chain has headroom at the machine's limits: at most
    16384 terms over a norm of at most [wg_norm_limit] (#583). *)
Definition wgg_source_step_limit : nat := wg_depth_limit.
Lemma wgg_source_overflow_concrete :
  (wg_norm_limit+tf32_source_budget wgg_source_step_limit wg_norm_limit<=2^425)%Z.
Proof. vm_compute;discriminate. Qed.

(** The source chain of a guarded output is finite and within its sequential budget. *)
Lemma wgg_guarded_source_error : forall s a b tile m n,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b -> wg_guardb s a b tile=true ->
  (m<64)%nat -> (n<wg_tile_n s)%nat -> (wg_tile_row s tile+m<wg_rows s)%nat -> (wg_tile_col s tile+n<wg_cols s)%nat ->
  let row:=(wg_tile_row s tile+m)%nat in let col:=(wg_tile_col s tile+n)%nat in
  exists us,floating_finite_units Binary32 (wg_source_value s a b row col)=Some us /\
  (Z.abs (mma_tf32_seed_scale*us-wg_ideal s a b row col)<=tf32_source_budget (wg_depth s) (wg_norm s a b row col))%Z.
Proof.
  intros s a b tile m n ShapeValid LeftValid RightValid Guard Row Col RowActive ColActive;cbv zeta.
  pose proof (wgg_guard_left s a b tile m Guard Row RowActive) as GuardLeft.
  pose proof (wgg_guard_right s a b tile n Guard Col ColActive) as GuardRight.
  set (row:=(wg_tile_row s tile+m)%nat) in *;set (col:=(wg_tile_col s tile+n)%nat) in *.
  pose proof (wg_shape_validb_facts s ShapeValid) as Shape.
  set (x:=fun t=>tf32_rna_word (a (wg_index s row t)));set (y:=fun t=>tf32_rna_word (b (wg_index s col t))).
  assert (Units:forall t,(t<wg_depth s)%nat ->
    floating_finite_units Binary32 (x t)=Some (tc_units (x t)) /\ floating_finite_units Binary32 (y t)=Some (tc_units (y t))).
  { intros t T;split;apply tc_operand_units.
    - exact (proj1 (proj2 (wg_ok_operand _ (LeftValid _) (GuardLeft t T)))).
    - exact (proj1 (proj2 (wg_ok_operand _ (RightValid _) (GuardRight t T)))). }
  assert (Bound:(wg_norm s a b row col<=wg_norm_limit)%Z).
  { unfold wg_norm;pose proof (wgs_depth _ Shape);pose proof (wgs_steps _ Shape).
    assert (Each:(zsum (wg_depth s) (fun k=>Z.abs (wg_term_units s a b row col k))<=zsum (wg_depth s) (fun _=>2^410))%Z).
    { apply zsum_le;intros k K;unfold wg_term_units;rewrite Z.abs_mul.
      destruct (wg_ok_operand _ (LeftValid _) (GuardLeft k K)) as [_ [_ Ba]].
      destruct (wg_ok_operand _ (RightValid _) (GuardRight k K)) as [_ [_ Bb]].
      change (2^410)%Z with (2^205*2^205)%Z;apply Z.mul_le_mono_nonneg;lia. }
    assert (Const:forall count,zsum count (fun _=>2^410)%Z=(Z.of_nat count*2^410)%Z).
    { induction count;[reflexivity|rewrite zsum_succ,IHcount;lia]. }
    rewrite Const in Each;unfold wg_norm_limit.
    assert (Z.of_nat (wg_depth s)*2^410<=16384*2^410)%Z by (apply Z.mul_le_mono_nonneg_r;lia).
    change (2^424)%Z with (16384*2^410)%Z;lia. }
  assert (Norm:(tf32_prefix_abs (fun t=>tc_units (x t)*tc_units (y t))%Z (wg_depth s)<=wg_norm_limit)%Z).
  { rewrite tc_prefix_abs_zsum;unfold wg_norm,wg_term_units in Bound;unfold x,y;exact Bound. }
  pose proof (wgs_depth _ Shape);pose proof (wgs_steps _ Shape).
  destruct (tf32_chain_error_within wgg_source_step_limit wg_norm_limit ltac:(unfold wg_norm_limit;lia)
    wgg_source_overflow_concrete x y (fun t=>tc_units (x t)) (fun t=>tc_units (y t)) (wg_depth s) Units
    ltac:(unfold wgg_source_step_limit,wg_depth_limit;lia) Norm) as [us [Us Err]].
  exists us;split.
  - unfold tf32_chain_word in Us;unfold wg_source_value;exact Us.
  - rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in Err;unfold wg_ideal,wg_norm,wg_term_units;unfold mma_tf32_seed_scale;exact Err.
Qed.

(** Every value a warpgroup may publish is related to the source word. *)
Theorem wgg_tile_values_related_at : forall params,wg_profile_admissible params ->
  forall native s plan a b tile image_a image_b value t i,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_staged s plan a b tile image_a image_b ->
  wg_tile_values native s plan a b tile image_a image_b value ->
  (t<128)%nat -> (i<wg_d_registers (wg_tile_n s))%nat ->
  (wg_tile_row s tile+wg_d_row t i<wg_rows s)%nat -> (wg_tile_col s tile+wg_d_col t i<wg_cols s)%nat ->
  tc_output_related (wgg_output_budget params s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i))
    (wg_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)) (value t i).
Proof.
  intros params Admissible native s plan a b tile image_a image_b value t i ShapeValid Av Bv Conforming Staged Values T I R C.
  pose proof (wg_tile_values_related_at params Admissible native s plan a b tile image_a image_b value t i
    ShapeValid Av Bv Conforming Staged Values T I R C) as Related.
  destruct (wg_guardb s a b tile) eqn:G;[right|left;exact Related].
  destruct (wg_d_fragment_in_tile _ (wg_shape_tile_valid s ShapeValid) t i T I) as [Rm Cn].
  destruct Related as [un [Un NativeBound]].
  pose proof (wgg_guarded_source_error s a b tile (wg_d_row t i) (wg_d_col t i) ShapeValid Av Bv G Rm Cn R C) as SourceError.
  cbv zeta in SourceError;destruct SourceError as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold wgg_output_budget;exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

Definition wgg_published_related params s a b index word := exists row col,
  (row<wg_rows s)%nat /\ (col<wg_cols s)%nat /\ index=wg_output_index s row col /\
  tc_output_related (wgg_output_budget params s a b row col) (wg_source_value s a b row col) word.
Theorem wgg_run_outputs_related_at : forall params,wg_profile_admissible params ->
  forall native s plan grid a b actions state final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  (forall index word,In (index,word) (wg_log state) -> wgg_published_related params s a b index word) ->
  wg_run native s plan grid a b actions state final ->
  forall index word,In (index,word) (wg_log final) -> wgg_published_related params s a b index word.
Proof.
  intros params Admissible native s plan grid a b actions state final ShapeValid Av Bv Conforming Prior Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Prior|apply IH].
  destruct Step as [bid state image_a image_b value Bid tile Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wgg_tile_values_related_at params Admissible native s plan a b tile image_a image_b value t i
    ShapeValid Av Bv Conforming Staged Values T I R C).
Qed.
Theorem wgg_initial_run_outputs_related_at : forall params,wg_profile_admissible params ->
  forall native s plan grid a b actions final,
  wg_shape_validb s=true -> tc_words_valid a -> tc_words_valid b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_run native s plan grid a b actions wg_initial final ->
  forall index word,In (index,word) (wg_log final) -> wgg_published_related params s a b index word.
Proof.
  intros params Admissible native s plan grid a b actions final ShapeValid Av Bv Conforming Run.
  exact (wgg_run_outputs_related_at params Admissible native s plan grid a b actions wg_initial final
    ShapeValid Av Bv Conforming (fun index word In=>False_ind _ In) Run).
Qed.

