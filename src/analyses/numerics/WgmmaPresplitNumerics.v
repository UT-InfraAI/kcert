(** * The output relation of the pre-split TF32 [wgmma] GEMM machine (#798, part B3; part of #594 and #598).
    The machine of spec/machine/WgmmaPresplitContraction.v takes its native
    chains only under a guard that implies the guard of the expanded machine
    ([wpm_guard_expanded]); otherwise every value is the expanded source
    chain, which is related to itself. So every word a run publishes is
    related to its expanded source chain by the tile relation for any
    expanded words of analyses/numerics/WgmmaSplitNumerics.v
    ([wx_tile_values_related_at]): [wpm_tile_values_related_at],
    [wpm_run_related]. At the pre-split words of a caller's workspaces
    ([wps_xa], [wps_xb] of spec/machine/PresplitTf32Gemm.v, after [pad]
    leading [+0] terms) the source chain is the declared pre-split chain
    [gps_chain] (analyses/wgmma/WgmmaPresplitWords.v,
    [wps_source_value_chain]), which gives [wps_run_related]. The device
    premise [wgmma_tf32_numerical_conformance params] is an explicit
    hypothesis, and the only one. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm
  WgmmaPresplitContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaSplitOutput WgmmaPresplitWords.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics.
Import ListNotations.
Open Scope nat_scope.

(** The fast-path guard implies the guard of the expanded machine. *)
Lemma wpm_guard_expanded : forall fast s xa xb tile,wpm_guardb fast s xa xb tile=true -> wx_guardb s xa xb tile=true.
Proof.
  intros fast s xa xb tile G;unfold wpm_guardb in G;repeat rewrite Bool.andb_true_iff in G.
  destruct G as [[_ G] _];exact G.
Qed.
(** Under the fast-path guard the register values are those of the expanded machine. *)
Lemma wpm_values_expanded : forall native fast s plan xa xb tile image_a image_b value,
  wpm_guardb fast s xa xb tile=true ->
  wpm_tile_values native fast s plan xa xb tile image_a image_b value ->
  wx_tile_values native s plan xa xb tile image_a image_b value.
Proof.
  intros native fast s plan xa xb tile image_a image_b value G Values t i T I R C.
  pose proof (Values t i T I R C) as V;rewrite G in V;rewrite (wpm_guard_expanded fast s xa xb tile G);exact V.
Qed.

(** Every value a warpgroup may publish for a tile of the pre-split machine is
    related to the expanded source chain. *)
Theorem wpm_tile_values_related_at : forall params,wsp_profile_admissible params ->
  forall native fast s plan (xa xb:nat->nat->nat->Z) pad tile image_a image_b value t i,
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  wgmma_tf32_numerical_conformance params native ->
  wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile image_a image_b ->
  wpm_tile_values native fast s plan xa xb tile image_a image_b value ->
  t<128 -> i<wg_d_registers (wg_tile_n s) ->
  wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
  (forall p k,p<3 -> k<pad ->
    xa p (wg_tile_row s tile+wg_d_row t i) k=0%Z /\ xb p (wg_tile_col s tile+wg_d_col t i) k=0%Z) ->
  tc_output_related
    (wx_output_budget params s pad (wx_norm s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)))
    (wx_source_value s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i)) (value t i).
Proof.
  intros params Admissible native fast s plan xa xb pad tile image_a image_b value t i TileValid M8 Limit Pad Va Vb
    Conforming Staged Values T I R C Zero.
  destruct (wpm_guardb fast s xa xb tile) eqn:G.
  - exact (wx_tile_values_related_at params Admissible native s plan xa xb pad tile image_a image_b value t i
      TileValid M8 Limit Pad Va Vb Conforming Staged (wpm_values_expanded native fast s plan xa xb tile image_a image_b value G Values)
      T I R C Zero).
  - pose proof (Values t i T I R C) as V;rewrite G in V;left;exact V.
Qed.

(** Every word a run of the pre-split machine publishes is an active output,
    related to its expanded source chain. *)
Theorem wpm_run_related : forall params,wsp_profile_admissible params ->
  forall native fast s plan grid (xa xb:nat->nat->nat->Z) pad actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  (forall p row col k,p<3 -> row<wg_rows s -> col<wg_cols s -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wx_outputs_related params s xa xb pad start ->
  wpm_run native fast s plan grid xa xb actions start final ->
  wx_outputs_related params s xa xb pad final.
Proof.
  intros params Admissible native fast s plan grid xa xb pad actions start final Conforming TileValid M8 Limit Pad Va Vb Zero
    Prior Run.
  induction Run as [state0|action actions state0 middle final Step Rest IH];[exact Prior|apply IH].
  destruct Step as [unit state0 image_a image_b value Unit tile Block Tile Staged Values].
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  exact (wpm_tile_values_related_at params Admissible native fast s plan xa xb pad tile image_a image_b value t i
    TileValid M8 Limit Pad Va Vb Conforming Staged Values T I R C (fun p k P K=>Zero p _ _ k P R C K)).
Qed.

(** ** The pre-split words of a caller's workspaces
    Every word a run publishes is an active output related to the declared
    pre-split chain [gps_chain] of the workspace words, with the budget of
    the expanded instance ([wx_output_budget]) at the pre-split words. *)
Definition wps_outputs_related params s (gs:gps_shape) (A B:nat->Z) pad kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<wg_rows s /\ col<wg_cols s /\ index=wg_output_index s row col /\
    tc_output_related (wx_output_budget params s pad (wx_norm s (wps_xa gs A pad) (wps_xb gs B pad) row col))
      (gps_chain gs A B kact row col) word.
Lemma wps_outputs_expanded : forall params s gs A B pad kact state,wg_depth s=pad+kact ->
  wps_outputs_related params s gs A B pad kact state <-> wx_outputs_related params s (wps_xa gs A pad) (wps_xb gs B pad) pad state.
Proof.
  intros params s gs A B pad kact state Depth;unfold wps_outputs_related,wx_outputs_related.
  split;intros Rel index word In;destruct (Rel index word In) as [row [col [R [C [E X]]]]];
    exists row,col;repeat split;try assumption;
    rewrite (wps_source_value_chain gs s A B pad kact row col Depth) in *;exact X.
Qed.
Theorem wps_run_related : forall params,wsp_profile_admissible params ->
  forall native fast s plan grid (gs:gps_shape) (A B:nat->Z) pad kact actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> wg_depth s=pad+kact ->
  tc_words_valid A -> tc_words_valid B ->
  wps_outputs_related params s gs A B pad kact start ->
  wpm_run native fast s plan grid (wps_xa gs A pad) (wps_xb gs B pad) actions start final ->
  wps_outputs_related params s gs A B pad kact final.
Proof.
  intros params Admissible native fast s plan grid gs A B pad kact actions start final Conforming TileValid M8 Limit Depth
    Av Bv Prior Run.
  apply (wps_outputs_expanded params s gs A B pad kact final Depth).
  apply (wpm_run_related params Admissible native fast s plan grid (wps_xa gs A pad) (wps_xb gs B pad) pad actions start final
    Conforming TileValid M8 Limit ltac:(lia) (wps_xa_valid gs A pad Av) (wps_xb_valid gs B pad Bv)
    (fun p row col k _ _ _ K=>wps_pad_words gs A B pad p row col k K)).
  - apply (wps_outputs_expanded params s gs A B pad kact start Depth);exact Prior.
  - exact Run.
Qed.

(** ** Batched runs (L1 #3)
    A batched run ([wpm_brun], spec/machine/WgmmaPresplitContraction.v)
    stages each tile at the B words of the batch of its rows. When every
    tile's rows share their B words ([xb] is constant on the 64 rows of a
    tile), every word it publishes is related to the expanded source chain at
    the B words of its row ([wpm_brun_related]). At the pre-split words of a
    batched workspace, [xb row] is the expanded B of batch [row / RB]
    ([gps_b_at]) and the source chain is the batched chain [gps_bchain]
    ([wps_brun_related]); a tile lies in one batch when [RB] is a multiple of
    64 ([gps_b_batch_tile]). A run of the unbatched machine is a batched run at
    a constant family ([wpm_brun_constant]). *)
Theorem wpm_brun_constant : forall native fast s plan grid xa xb actions start final,
  wpm_run native fast s plan grid xa xb actions start final <->
  wpm_brun native fast s plan grid xa (fun _=>xb) actions start final.
Proof.
  intros native fast s plan grid xa xb actions start final;split;intros Run.
  - induction Run as [state|action actions state middle final Step Rest IH];[constructor|].
    exact (WpmBRunStep native fast s plan grid xa (fun _=>xb) action xb actions state middle final eq_refl Step IH).
  - induction Run as [state|action xbt actions state middle final E Step Rest IH];[constructor|].
    cbv beta in E;subst xbt.
    exact (WpmRunStep native fast s plan grid xa xb action actions state middle final Step IH).
Qed.

Definition wpb_outputs_related params s xa (xb:nat->nat->nat->nat->Z) pad (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<wg_rows s /\ col<wg_cols s /\ index=wg_output_index s row col /\
    tc_output_related (wx_output_budget params s pad (wx_norm s xa (xb row) row col)) (wx_source_value s xa (xb row) row col) word.

Theorem wpm_brun_related : forall params,wsp_profile_admissible params ->
  forall native fast s plan grid (xa:nat->nat->nat->Z) (xb:nat->nat->nat->nat->Z) pad actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> pad<=wg_depth s ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) -> (forall row p c k,floating_raw_valid Binary32 (xb row p c k)) ->
  (forall row p r col k,p<3 -> r<wg_rows s -> col<wg_cols s -> k<pad -> xa p r k=0%Z /\ xb row p col k=0%Z) ->
  (forall tile m,tile<wg_tiles s -> m<64 -> xb (wg_tile_row s tile+m)=xb (wg_tile_row s tile)) ->
  wpb_outputs_related params s xa xb pad start ->
  wpm_brun native fast s plan grid xa xb actions start final ->
  wpb_outputs_related params s xa xb pad final.
Proof.
  intros params Admissible native fast s plan grid xa xb pad actions start final Conforming TileValid M8 Limit Pad Va Vb Zero
    Tiles Prior Run.
  induction Run as [state0|action xbt actions state0 middle final Ex Step Rest IH];[exact Prior|apply IH].
  revert Ex;destruct Step as [unit state0 image_a image_b value Unit tile Block Tile Staged Values];intros Ex.
  change (ww_unit_tile s grid unit (wg_progress state0 unit)) with tile in Ex.
  intros index word In;cbn [wg_log] in In;apply in_app_or in In as [New|Old];[|exact (Prior index word Old)].
  apply in_rev in New;destruct (wg_tile_outputs_in _ _ _ _ _ New) as [t [i [T [I [R [C [E W]]]]]]].
  subst index word;do 2 eexists;split;[exact R|split;[exact C|split;[reflexivity|]]].
  rewrite (Tiles tile (wg_d_row t i) Tile (wg_d_row_bound t i T)),<-Ex.
  exact (wpm_tile_values_related_at params Admissible native fast s plan xa xbt pad tile image_a image_b
    value t i TileValid M8 Limit Pad Va ltac:(rewrite Ex;apply Vb) Conforming Staged Values T I R C
    (fun p k P K=>ltac:(rewrite Ex;exact (Zero (wg_tile_row s tile) p _ _ k P R C K)))).
Qed.

(** A tile of 64 rows lies in one batch when the batch rows are a multiple of 64. *)
Lemma gps_b_batch_tile : forall gs s tile m,gps_batch_rows gs mod 64=0 -> m<64 ->
  gps_b_batch gs (wg_tile_row s tile+m)=gps_b_batch gs (wg_tile_row s tile).
Proof.
  intros gs s tile m R M;unfold gps_b_batch,wg_tile_row.
  pose proof (Nat.div_mod (gps_batch_rows gs) 64 ltac:(lia)) as E;rewrite R,Nat.add_0_r in E;rewrite E.
  rewrite <-!Nat.Div0.div_div.
  replace ((64*(tile/wg_col_tiles s)+m)/64) with (tile/wg_col_tiles s)
    by (apply (Nat.div_unique _ _ _ m);lia).
  replace (64*(tile/wg_col_tiles s)/64) with (tile/wg_col_tiles s)
    by (apply (Nat.div_unique _ _ _ 0);lia).
  reflexivity.
Qed.

(** Every word a batched run publishes is an active output related to the
    batched pre-split chain [gps_bchain] of its row, with the budget of the
    expanded instance at the B words of the row's batch. *)
Definition wps_boutputs_related params s (gs:gps_shape) (A B:nat->Z) pad kact (state:wg_state) :=
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<wg_rows s /\ col<wg_cols s /\ index=wg_output_index s row col /\
    tc_output_related (wx_output_budget params s pad (wx_norm s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B row) pad) row col))
      (gps_bchain gs A B kact row col) word.
Lemma wps_boutputs_expanded : forall params s gs A B pad kact state,wg_depth s=pad+kact ->
  wps_boutputs_related params s gs A B pad kact state <->
  wpb_outputs_related params s (wps_xa gs A pad) (fun row=>wps_xb gs (gps_b_at gs B row) pad) pad state.
Proof.
  intros params s gs A B pad kact state Depth;unfold wps_boutputs_related,wpb_outputs_related,gps_bchain.
  split;intros Rel index word In;destruct (Rel index word In) as [row [col [R [C [E X]]]]];
    exists row,col;repeat split;try assumption;
    rewrite (wps_source_value_chain gs s A (gps_b_at gs B row) pad kact row col Depth) in *;exact X.
Qed.
Theorem wps_brun_related : forall params,wsp_profile_admissible params ->
  forall native fast s plan grid (gs:gps_shape) (A B:nat->Z) pad kact actions start final,
  wgmma_tf32_numerical_conformance params native ->
  wg_tile_n_validb (wg_tile_n s)=true -> wg_depth s mod 8=0 -> wg_depth s<=wsp_depth_limit -> wg_depth s=pad+kact ->
  tc_words_valid A -> tc_words_valid B -> gps_batch_rows gs mod 64=0 ->
  wps_boutputs_related params s gs A B pad kact start ->
  wpm_brun native fast s plan grid (wps_xa gs A pad) (fun row=>wps_xb gs (gps_b_at gs B row) pad) actions start final ->
  wps_boutputs_related params s gs A B pad kact final.
Proof.
  intros params Admissible native fast s plan grid gs A B pad kact actions start final Conforming TileValid M8 Limit Depth
    Av Bv Batch Prior Run.
  apply (wps_boutputs_expanded params s gs A B pad kact final Depth).
  apply (wpm_brun_related params Admissible native fast s plan grid (wps_xa gs A pad) (fun row=>wps_xb gs (gps_b_at gs B row) pad)
    pad actions start final Conforming TileValid M8 Limit ltac:(lia) (wps_xa_valid gs A pad Av)
    (fun row=>wps_xb_valid gs (gps_b_at gs B row) pad (fun i=>Bv _))
    (fun row p r col k _ _ _ K=>wps_pad_words gs A (gps_b_at gs B row) pad p r col k K)).
  - intros tile m _ M;cbv beta;unfold gps_b_at;rewrite (gps_b_batch_tile gs s tile m Batch M);reflexivity.
  - apply (wps_boutputs_expanded params s gs A B pad kact start Depth);exact Prior.
  - exact Run.
Qed.
Lemma wps_mod128_mod64 : forall n,n mod 128=0 -> n mod 64=0.
Proof.
  intros n R;pose proof (Nat.div_mod n 128 ltac:(lia)) as E;rewrite R,Nat.add_0_r in E;rewrite E.
  replace (128*(n/128)) with ((2*(n/128))*64) by lia;apply Nat.Div0.mod_mul.
Qed.
(** An unbatched shape ([RB = 0]) reads its B workspace itself: the batched
    chain is the chain, and the batched relation is the relation. *)
Lemma gps_bchain_unbatched : forall gs A B kact r c,gps_batch_rows gs=0 ->
  gps_bchain gs A B kact r c=gps_chain gs A B kact r c.
Proof. intros gs A B kact r c R;unfold gps_bchain,gps_b_at,gps_b_batch;rewrite R;reflexivity. Qed.
Lemma wps_boutputs_unbatched : forall params s gs A B pad kact state,gps_batch_rows gs=0 ->
  wps_boutputs_related params s gs A B pad kact state -> wps_outputs_related params s gs A B pad kact state.
Proof.
  intros params s gs A B pad kact state R Rel index word In;destruct (Rel index word In) as [row [col [Ro [C [E X]]]]].
  exists row,col;split;[exact Ro|split;[exact C|split;[exact E|]]].
  unfold gps_bchain,gps_b_at,gps_b_batch in X;rewrite R in X;exact X.
Qed.
Lemma wpm_brun_unbatched : forall native fast s plan grid xa gs B pad actions start final,gps_batch_rows gs=0 ->
  wpm_run native fast s plan grid xa (wps_xb gs B pad) actions start final ->
  wpm_brun native fast s plan grid xa (fun row=>wps_xb gs (gps_b_at gs B row) pad) actions start final.
Proof.
  intros native fast s plan grid xa gs B pad actions start final R Run;unfold gps_b_at,gps_b_batch;rewrite R.
  exact (proj1 (wpm_brun_constant native fast s plan grid xa (wps_xb gs B pad) actions start final) Run).
Qed.
