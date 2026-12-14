(** Runs of the split-TF32 GEMM machine (#433). Every reachable state
    publishes each output at most once, with a value its block may publish; a
    finished state publishes every active output; under the device premise
    and the progress premise every maximal run is finished and a finished run
    exists. The geometry is the ordered tiled GEMM's (OrderedTileGeometry.v):
    output [(r, c)] belongs to tile [(r/BM)*TN_ + c/BN] at local row
    [r - row_base] and local column [c - col_base]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables rows kact grid:nat.
Hypothesis ShapeValid:sg_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis RowsCap:rows<=gt_rows_cap s.
Hypothesis GridPositive:0<grid.
Let G:=sg_geometry_of s t TileValid.
Let N:=gt_columns s.
Let BM:=gt_bm t.
Let BN:=gt_bn t.
Let TN:=gt_tiles_n s t.

Lemma sg_n_positive : 0<N.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. unfold N;pose proof (gg_bn0 _ _ G);pose proof (gg_columns _ _ G);lia. Qed.
(** The scheduled tile rows fit the grid, and every active row's tile row is scheduled (per-batch tile rows
    included). *)
Lemma sg_sched_rows_bound : sg_sched_rows s t rows<=gt_tiles_m s t.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  unfold sg_sched_rows,gt_tiles_m;destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts s t G Shift) as (Rb0&_&Cap&_&_&_).
    apply Nat.mul_le_mono_r.
    set (rb:=gt_batch_rows (gt_operands s)) in *;set (cap:=gt_rows_cap s) in *.
    assert (E:(cap+rb-1)/rb=cap/rb) by (symmetry;apply (Nat.div_unique _ _ _ (rb-1));lia).
    rewrite <-E;apply Nat.Div0.div_le_mono;lia.
  - unfold sg_tile_rows;apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma sg_row_tile_sched : forall r,r<rows -> gt_row_tile s t r<sg_sched_rows s t rows.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros r R;pose proof (gg_bm0 _ _ G) as Bm0;unfold gt_row_tile,sg_sched_rows.
  destruct (gt_batch_shift (gt_operands s)) eqn:Shift.
  - destruct (gt_shift_facts s t G Shift) as (Rb0&_&_&_&_&Local).
    set (rb:=gt_batch_rows (gt_operands s)) in *.
    apply gt_mixed;[|apply Local,Nat.mod_upper_bound;lia].
    apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod_eq (rows+rb-1) rb);pose proof (Nat.mod_upper_bound (rows+rb-1) rb ltac:(lia));lia.
  - unfold sg_tile_rows;apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod_eq (rows+gt_bm t-1) (gt_bm t));pose proof (Nat.mod_upper_bound (rows+gt_bm t-1) (gt_bm t) ltac:(lia));lia.
Qed.
Lemma sg_tiles_grid : sg_tiles s t rows<=gt_grid s t.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  unfold sg_tiles,gt_grid;apply Nat.mul_le_mono_r,sg_sched_rows_bound.
Qed.

(** Coordinates of an output index [idx = r*N + c]. *)
Definition sg_out_row idx := idx/N.
Definition sg_out_col idx := idx mod N.
Definition sg_out_tile idx := gt_output_tile s t (sg_out_row idx) (sg_out_col idx).
Definition sg_out_rho idx := sg_out_row idx-gt_row_base s t (sg_out_tile idx).
Definition sg_out_gam idx := sg_out_col idx-gt_col_base s t (sg_out_tile idx).
Definition sg_out_block idx := sg_out_tile idx mod grid.
Definition sg_out_count idx := sg_out_tile idx/grid.

(** The outputs of a tile, and their coordinates. *)
Lemma sg_tile_outputs_member : forall tile V idx v,
  In (idx,v) (sg_tile_outputs s t rows tile V) ->
  exists rho gam,rho<BM /\ gam<BN /\ sg_owned s t rows tile rho gam=true /\
  idx=(gt_row_base s t tile+rho)*N+(gt_col_base s t tile+gam) /\ v=V rho gam.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros tile V idx v Member;unfold sg_tile_outputs in Member.
  apply in_flat_map in Member as [rho [Rm Member]];apply in_seq in Rm.
  apply in_flat_map in Member as [gam [Gm Member]];apply in_seq in Gm.
  destruct (sg_owned s t rows tile rho gam) eqn:Owned;[|contradiction].
  destruct Member as [Same|[]];injection Same as <- <-.
  exists rho,gam;repeat split;try lia;assumption.
Qed.
Lemma sg_owned_facts : forall tile rho gam,sg_owned s t rows tile rho gam=true ->
  gt_row0 s t tile<=gt_row_base s t tile+rho /\ gt_row_base s t tile+rho<rows /\ gt_col0 s t tile<=gt_col_base s t tile+gam.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros tile rho gam Owned;unfold sg_owned in Owned;repeat rewrite Bool.andb_true_iff in Owned.
  destruct Owned as [[R0 R1] C0];apply Nat.leb_le in R0,C0;apply Nat.ltb_lt in R1;tauto.
Qed.
Lemma sg_tile_outputs_coordinates : forall tile V idx v,
  tile<sg_tiles s t rows -> In (idx,v) (sg_tile_outputs s t rows tile V) ->
  idx<rows*N /\ sg_out_tile idx=tile /\ v=V (sg_out_rho idx) (sg_out_gam idx).
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros tile V idx v Tile Member.
  destruct (sg_tile_outputs_member tile V idx v Member) as [rho [gam [Rho [Gam [Owned [Idx Val]]]]]].
  destruct (sg_owned_facts tile rho gam Owned) as [R0 [R1 C0]].
  destruct (gt_col_window s t G tile) as [_ Cw].
  set (r:=gt_row_base s t tile+rho) in *;set (c:=gt_col_base s t tile+gam) in *.
  assert (Cl:c<N) by (unfold N;lia).
  assert (Row:sg_out_row idx=r) by (unfold sg_out_row;rewrite Idx;apply (tc_div_eq _ _ _ c);lia).
  assert (Col:sg_out_col idx=c) by (unfold sg_out_col;rewrite Idx;apply (tc_mod_eq _ _ r);lia).
  destruct (gt_owned_tile s t G tile r c R0 ltac:(unfold r;lia) C0 ltac:(unfold c;lia)) as [Tr Tc].
  assert (Grid:tile<gt_grid s t) by (pose proof sg_tiles_grid;lia).
  assert (OT:sg_out_tile idx=tile).
  { unfold sg_out_tile;rewrite Row,Col.
    apply (gt_tile_parts_unique s t _ tile);[apply gt_output_tile_grid;[exact G|lia|exact Cl]|exact Grid| |].
    - rewrite (proj1 (gt_output_tile_parts s t G r c Cl));exact Tr.
    - rewrite (proj2 (gt_output_tile_parts s t G r c Cl));exact Tc. }
  split;[rewrite Idx;fold r c;nia|split;[exact OT|]].
  rewrite Val;unfold sg_out_rho,sg_out_gam;rewrite OT,Row,Col;unfold r,c;f_equal;lia.
Qed.
Lemma sg_tile_outputs_nodup : forall tile V,NoDup (map fst (sg_tile_outputs s t rows tile V)).
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros tile V;pose proof sg_n_positive as N0.
  destruct (gt_col_window s t G tile) as [_ Cw].
  assert (Key:forall rho rho' gam gam',gam<BN -> gam'<BN ->
    (gt_row_base s t tile+rho)*N+(gt_col_base s t tile+gam)=(gt_row_base s t tile+rho')*N+(gt_col_base s t tile+gam') ->
    rho=rho' /\ gam=gam').
  { intros rho rho' gam gam' Gm Gm' Same.
    assert (C1:gt_col_base s t tile+gam<N) by (unfold N,BN in *;lia).
    assert (C2:gt_col_base s t tile+gam'<N) by (unfold N,BN in *;lia).
    destruct (gt_rep N _ _ _ _ C1 C2 Same);lia. }
  unfold sg_tile_outputs.
  set (inner:=fun rho=>flat_map (fun gam=>
    if sg_owned s t rows tile rho gam then [((gt_row_base s t tile+rho)*gt_columns s+(gt_col_base s t tile+gam),V rho gam)]
    else []) (seq 0 (gt_bn t))).
  assert (InnerMember:forall rho idx,In idx (map fst (inner rho)) -> exists gam,gam<BN /\
    idx=(gt_row_base s t tile+rho)*N+(gt_col_base s t tile+gam)).
  { intros rho idx Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    unfold inner in Member;apply in_flat_map in Member as [gam [Gm Member]];apply in_seq in Gm.
    destruct (sg_owned _ _ _ _ _ _);[|contradiction].
    destruct Member as [Same|[]];injection Same as <- _;exists gam;split;[exact (proj2 Gm)|reflexivity]. }
  assert (InnerNodup:forall rho,NoDup (map fst (inner rho))).
  { intros rho;unfold inner.
    assert (Gen:forall gs,NoDup gs -> (forall gam,In gam gs -> gam<BN) -> NoDup (map fst (flat_map (fun gam=>
      if sg_owned s t rows tile rho gam then [((gt_row_base s t tile+rho)*gt_columns s+(gt_col_base s t tile+gam),V rho gam)]
      else []) gs))).
    { induction gs as [|gam gs IH];intros Nd Bnd;[constructor|].
      inversion Nd as [|? ? NotIn Nd'];subst;cbn [flat_map];rewrite map_app.
      destruct (sg_owned s t rows tile rho gam) eqn:O;cbn [map app];[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
      constructor;[|apply IH;[exact Nd'|intros;apply Bnd;right;assumption]].
      intros Member;apply in_map_iff in Member as [[idx v] [E Member]];cbn in E;subst idx.
      apply in_flat_map in Member as [gam' [G' Member]].
      destruct (sg_owned s t rows tile rho gam') eqn:O';[|contradiction].
      destruct Member as [Same|[]];injection Same as Same _.
      destruct (Key rho rho gam' gam (Bnd gam' (or_intror G')) (Bnd gam (or_introl eq_refl)) Same) as [_ E].
      subst gam';contradiction. }
    apply Gen;[apply seq_NoDup|intros gam Gm;apply in_seq in Gm;exact (proj2 Gm)]. }
  assert (Gen:forall rs,NoDup rs -> NoDup (map fst (flat_map inner rs))).
  { induction rs as [|rho rs IH];intros Nd;[constructor|].
    inversion Nd as [|? ? NotIn Nd'];subst.
    cbn [flat_map];rewrite map_app;apply NoDup_app.
    - apply InnerNodup.
    - apply IH,Nd'.
    - intros idx Here There.
      destruct (InnerMember rho idx Here) as [gam [Gm E1]].
      apply tg_in_fst_flat_map in There as [rho' [R' There]].
      destruct (InnerMember rho' idx There) as [gam' [Gm' E2]].
      rewrite E1 in E2.
      destruct (Key rho rho' gam gam' Gm Gm' E2) as [E _].
      subst rho';contradiction. }
  apply Gen,seq_NoDup.
Qed.

(** Every active output belongs to a scheduled tile and is published by it. *)
Lemma sg_tile_outputs_complete : forall idx V,idx<rows*N ->
  sg_out_tile idx<sg_tiles s t rows /\ sg_out_rho idx<BM /\ sg_out_gam idx<BN /\
  In (idx,V (sg_out_rho idx) (sg_out_gam idx)) (sg_tile_outputs s t rows (sg_out_tile idx) V).
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros idx V Bound;pose proof sg_n_positive as N0.
  pose proof (gg_bm0 _ _ G) as Bm0;pose proof (gg_bn0 _ _ G) as Bn0.
  set (r:=sg_out_row idx);set (c:=sg_out_col idx).
  assert (Idx:idx=r*N+c) by (unfold r,c,sg_out_row,sg_out_col;pose proof (Nat.div_mod idx N ltac:(lia));lia).
  assert (Cl:c<N) by (unfold c,sg_out_col;apply Nat.mod_upper_bound;lia).
  assert (Rl:r<rows) by (unfold r,sg_out_row;apply Nat.Div0.div_lt_upper_bound;lia).
  set (tile:=sg_out_tile idx).
  destruct (gt_output_tile_parts s t G r c Cl) as [Tr Tc].
  change (gt_output_tile s t r c) with tile in Tr,Tc.
  destruct (gt_row_window s t G tile) as [Rw Rcap];destruct (gt_col_window s t G tile) as [Cw Ccap].
  destruct (gt_output_tile_window s t G r c ltac:(lia) Cl) as (R0&Rb&C0&Cb&R1&C1).
  change (gt_output_tile s t r c) with tile in R0,Rb,C0,Cb,R1,C1.
  (* the local coordinates are inside the staged window *)
  assert (Rho:r-gt_row_base s t tile<BM) by (unfold BM;lia).
  assert (Gam:c-gt_col_base s t tile<BN) by (unfold BN;lia).
  assert (TileBound:tile<sg_tiles s t rows).
  { unfold tile,sg_out_tile,gt_output_tile,sg_tiles;fold r c.
    exact (gt_mixed _ _ _ _ (sg_row_tile_sched r Rl) (gt_col_tile_bound s t G c Cl)). }
  split;[exact TileBound|split;[exact Rho|split;[exact Gam|]]].
  unfold sg_tile_outputs.
  apply in_flat_map;exists (sg_out_rho idx);split;[apply in_seq;unfold sg_out_rho;fold r tile;lia|].
  apply in_flat_map;exists (sg_out_gam idx);split;[apply in_seq;unfold sg_out_gam;fold c tile;lia|].
  unfold sg_out_rho,sg_out_gam;fold r c tile.
  replace (gt_row_base s t tile+(r-gt_row_base s t tile)) with r by lia.
  replace (gt_col_base s t tile+(c-gt_col_base s t tile)) with c by lia.
  assert (Owned:sg_owned s t rows tile (r-gt_row_base s t tile) (c-gt_col_base s t tile)=true).
  { unfold sg_owned.
    replace (gt_row_base s t tile+(r-gt_row_base s t tile)) with r by lia.
    replace (gt_col_base s t tile+(c-gt_col_base s t tile)) with c by lia.
    apply Bool.andb_true_iff;split;[apply Bool.andb_true_iff;split|];[apply Nat.leb_le|apply Nat.ltb_lt|apply Nat.leb_le];lia. }
  rewrite Owned;left;f_equal;rewrite Idx;reflexivity.
Qed.

(** ** Reachable states *)
Record sg_run_inv (state:sg_state) : Prop := {
  sgi_outside:forall bid,~bid<grid -> sg_progress state bid=0;
  sgi_bound:forall bid,bid<grid -> sg_progress state bid<=sg_block_count s t rows grid bid;
  sgi_nodup:NoDup (map fst (sg_log state));
  sgi_sound:forall idx v,In (idx,v) (sg_log state) -> idx<rows*N /\
    sg_out_count idx<sg_progress state (sg_out_block idx) /\
    exists V,sg_tile_values native s t A B rows kact (sg_out_tile idx) V /\ v=V (sg_out_rho idx) (sg_out_gam idx);
  sgi_complete:forall idx,idx<rows*N -> sg_out_count idx<sg_progress state (sg_out_block idx) ->
    exists v,In (idx,v) (sg_log state)}.
Lemma sg_initial_inv : sg_run_inv sg_initial.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma sg_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros bid c Bd;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma sg_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<sg_tiles s t rows -> c<sg_block_count s t rows grid bid.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros bid c Bd T;unfold sg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (sg_tiles s t rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma sg_out_block_bound : forall idx,sg_out_block idx<grid.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma sg_out_tile_decomposition : forall idx,tc_block_tile grid (sg_out_block idx) (sg_out_count idx)=sg_out_tile idx.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros;unfold tc_block_tile,sg_out_block,sg_out_count;pose proof (Nat.div_mod (sg_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem sg_step_inv : forall action state next,sg_run_inv state ->
  sg_step native s t A B rows kact grid action state next -> sg_run_inv next.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros action state next Inv Step;destruct Step as [bid state V Bd tile Tile Values].
  set (c:=sg_progress state bid) in *.
  destruct (sg_block_tile_block bid c Bd) as [TB TC];fold tile in TB,TC.
  assert (CB:c<sg_block_count s t rows grid bid) by (apply sg_block_count_bound;assumption).
  assert (Prog:forall bid',sg_set_progress (sg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else sg_progress state bid') by reflexivity.
  constructor;cbn [sg_progress sg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|Ne];[rewrite E in Out;contradiction|apply (sgi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|Ne];[rewrite E;lia|apply (sgi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,sg_tile_outputs_nodup.
    + apply (sgi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (sg_tile_outputs_coordinates tile V idx v Tile Fresh) as [_ [OT _]].
      destruct (sgi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold sg_out_block,sg_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (sg_tile_outputs_coordinates tile V idx v Tile Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold sg_out_block,sg_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (sgi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (sg_out_block idx) bid) as [E|Ne];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (sg_out_block idx) bid) as [E|Ne].
    + destruct (Nat.eq_dec (sg_out_count idx) c) as [Same|Other].
      * destruct (sg_tile_outputs_complete idx V Bound) as [_ [_ [_ Member]]].
        assert (OT:sg_out_tile idx=tile) by (rewrite <-sg_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;exists (V (sg_out_rho idx) (sg_out_gam idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (sgi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (sgi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem sg_run_inv_preserved : forall actions state final,sg_run_inv state ->
  sg_run native s t A B rows kact grid actions state final -> sg_run_inv final.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply sg_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem sg_finished_permutation : forall state,sg_run_inv state -> sg_finished s t rows grid state ->
  Permutation (map fst (sg_log state)) (seq 0 (rows*N)).
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros state Inv Done;apply NoDup_Permutation;[apply (sgi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (sgi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (sg_tile_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    rewrite <-sg_out_tile_decomposition in Tile.
    pose proof (sg_block_count_bound _ _ (sg_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (sg_out_block idx) (sg_out_block_bound idx)) in CB.
    destruct (sgi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of a TF32 m16n8k8 profile the split chains accept (#561). *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:sg_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis ASplit:sg_words_split_ok A.
Hypothesis BSplit:sg_words_split_ok B.
Hypothesis Limit:kact<=sg_kact_limit.

Theorem sg_values_exist : forall tile,exists V,sg_tile_values native s t A B rows kact tile V.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid ASplit BSplit Limit.
  intros tile;unfold sg_tile_values.
  destruct (sg_guardb s t A B kact tile) eqn:Guard.
  - destruct (tc_finite_choice (fun rho gam v=>
      sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
        (seq 0 (sg_instructions kact)) 0%Z v) (gt_bm t) (gt_bn t)) as [V HV].
    + intros rho gam Rho Gam.
      exact (sg_guarded_output_exists_at s t A B kact tile rho gam ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit
        params Admissible native Conforming Responds).
    + exists V;intros rho gam Rho Gam _;apply HV;assumption.
  - exists (fun rho gam=>gt_chain s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam)).
    intros;reflexivity.
Qed.

Lemma sg_count_tile : forall bid c,bid<grid -> c<sg_block_count s t rows grid bid -> tc_block_tile grid bid c<sg_tiles s t rows.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid ASplit BSplit Limit.
  intros bid c Bd C;unfold sg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (sg_tiles s t rows)) as [T|T];[|lia].
  assert (c*grid<=sg_tiles s t rows-bid+grid-1-grid).
  { assert (c+1<=(sg_tiles s t rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(sg_tiles s t rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (sg_tiles s t rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (sg_tiles s t rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem sg_maximal_finished : forall state,sg_run_inv state ->
  (forall action next,~sg_step native s t A B rows kact grid action state next) -> sg_finished s t rows grid state.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid ASplit BSplit Limit.
  intros state Inv Stuck bid Bd.
  destruct (Nat.eq_dec (sg_progress state bid) (sg_block_count s t rows grid bid)) as [E|Ne];[exact E|exfalso].
  pose proof (sgi_bound _ Inv bid Bd) as Bound.
  assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
  destruct (sg_values_exist (tc_block_tile grid bid (sg_progress state bid))) as [V Values].
  apply (Stuck bid _ (SgStep native s t A B rows kact grid bid state V Bd (sg_count_tile bid _ Bd Less) Values)).
Qed.

Definition sg_work state := tg_nsum grid (fun bid=>sg_block_count s t rows grid bid-sg_progress state bid).
Lemma sg_step_work : forall action state next,sg_run_inv state ->
  sg_step native s t A B rows kact grid action state next -> sg_work next<sg_work state.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid ASplit BSplit Limit.
  intros action state next Inv Step;destruct Step as [bid state V Bd tile Tile Values];unfold sg_work;cbn [sg_progress].
  pose proof (sg_block_count_bound bid _ Bd Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact Bd|].
  - intros bid' B';unfold sg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold sg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem sg_finished_run_exists : forall state,sg_run_inv state ->
  exists actions final,sg_run native s t A B rows kact grid actions state final /\ sg_finished s t rows grid final.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid ASplit BSplit Limit.
  intros state Inv.
  remember (sg_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>sg_progress state bid=sg_block_count s t rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [Bd [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid Bd;exact (All bid 0 Bd ltac:(lia))].
  - pose proof (sgi_bound _ Inv bid Bd) as Bound.
    assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
    destruct (sg_values_exist (tc_block_tile grid bid (sg_progress state bid))) as [V Values].
    pose proof (SgStep native s t A B rows kact grid bid state V Bd (sg_count_tile bid _ Bd Less) Values) as Step.
    set (next:={|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
      sg_log:=rev (sg_tile_outputs s t rows (tc_block_tile grid bid (sg_progress state bid)) V)++sg_log state|}) in Step.
    destruct (IH (sg_work next) ltac:(rewrite Work;exact (sg_step_work _ _ _ Inv Step)) next
      (sg_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.
