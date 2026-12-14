(** Runs of the single-pass TF32 GEMM machine (spec/machine/Tf32MmaGemm.v). The
    tile publication facts are those of the split-TF32 machine (SplitTf32Runs.v),
    whose tiles and ownership this machine shares; block [bid] runs the slots [bid, bid+grid, ...] and slot
    [slot] is tile [tm_order_tile slot], a bijection of the scheduled tiles (Tf32MmaGemmOrder.v): every reachable state
    publishes each output at most once, with a value its block may publish; a
    finished state publishes every active output; under the device premise and
    the progress premise every maximal run is finished and a finished run exists. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmOrder.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable native:mma_tf32_dot->Z->Prop.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables rows kact grid:nat.
Hypothesis ShapeValid:tm_shape_validb s=true.
Hypothesis TileValid:sg_tile_validb s t=true.
Hypothesis RowsCap:rows<=gt_rows_cap s.
Hypothesis GridPositive:0<grid.
Let N:=gt_columns s.
Let BM:=gt_bm t.
Let BN:=gt_bn t.
Let tile_outputs_nodup:=sg_tile_outputs_nodup native s t A B rows kact grid TileValid RowsCap GridPositive.
Let tile_outputs_coordinates:=sg_tile_outputs_coordinates native s t A B rows kact grid TileValid RowsCap GridPositive.
Let tile_outputs_complete:=sg_tile_outputs_complete native s t A B rows kact grid TileValid RowsCap GridPositive.
Let tiles_n_positive:=gt_tiles_n_positive s t (sg_geometry_of s t TileValid).
(** The slot of an output's tile, the block that runs it and its position in the block's sequence. *)
Definition tm_out_slot idx := tm_order_slot s t rows ((sg_out_tile s t) idx).
Definition tm_out_block idx := tm_out_slot idx mod grid.
Definition tm_out_count idx := tm_out_slot idx/grid.

(** ** Reachable states *)
Record tm_run_inv (state:sg_state) : Prop := {
  tmi_outside:forall bid,~bid<grid -> sg_progress state bid=0;
  tmi_bound:forall bid,bid<grid -> sg_progress state bid<=sg_block_count s t rows grid bid;
  tmi_nodup:NoDup (map fst (sg_log state));
  tmi_sound:forall idx v,In (idx,v) (sg_log state) -> idx<rows*N /\
    tm_out_count idx<sg_progress state (tm_out_block idx) /\
    exists V,tm_tile_values native s t A B rows kact ((sg_out_tile s t) idx) V /\ v=V ((sg_out_rho s t) idx) ((sg_out_gam s t) idx);
  tmi_complete:forall idx,idx<rows*N -> tm_out_count idx<sg_progress state (tm_out_block idx) ->
    exists v,In (idx,v) (sg_log state)}.
Lemma tm_initial_inv : tm_run_inv sg_initial.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tm_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros bid c Bd;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tm_block_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<sg_tiles s t rows -> c<sg_block_count s t rows grid bid.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros bid c Bd T;unfold sg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (sg_tiles s t rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tm_out_block_bound : forall idx,tm_out_block idx<grid.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tm_out_tile_decomposition : forall idx,tc_block_tile grid ((sg_out_block s t grid) idx) ((sg_out_count s t grid) idx)=(sg_out_tile s t) idx.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros;unfold tc_block_tile,sg_out_block,sg_out_count;pose proof (Nat.div_mod ((sg_out_tile s t) idx) grid ltac:(lia));lia. Qed.
Lemma tm_out_slot_decomposition : forall idx,tc_block_tile grid (tm_out_block idx) (tm_out_count idx)=tm_out_slot idx.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros;unfold tc_block_tile,tm_out_block,tm_out_count;pose proof (Nat.div_mod (tm_out_slot idx) grid ltac:(lia));lia. Qed.
(** The tile of a scheduled slot names it back; the slot of an active output's tile is scheduled and runs it. *)
Lemma tm_slot_of_tile : forall idx slot,slot<sg_tiles s t rows -> (sg_out_tile s t) idx=tm_order_tile s t rows slot ->
  tm_out_slot idx=slot.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros idx slot Slot E;unfold tm_out_slot;rewrite E;exact (proj2 (tm_order_tile_slot s t rows slot tiles_n_positive Slot)).
Qed.
Lemma tm_out_slot_facts : forall idx,(sg_out_tile s t) idx<sg_tiles s t rows ->
  tm_out_slot idx<sg_tiles s t rows /\ tm_order_tile s t rows (tm_out_slot idx)=(sg_out_tile s t) idx.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros idx T;unfold tm_out_slot;exact (tm_order_slot_tile s t rows _ tiles_n_positive T).
Qed.

Theorem tm_step_inv : forall action state next,tm_run_inv state ->
  tm_step native s t A B rows kact grid action state next -> tm_run_inv next.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros action state next Inv Step;destruct Step as [bid state V Bd slot tile Slot Values].
  set (c:=sg_progress state bid) in *.
  destruct (tm_block_tile_block bid c Bd) as [TB TC];fold slot in TB,TC.
  pose proof (tm_order_tile_slot s t rows slot tiles_n_positive Slot) as [Tile _].
  assert (Back:forall idx,(sg_out_tile s t) idx=tile -> tm_out_slot idx=slot) by (intros idx E;apply tm_slot_of_tile;assumption).
  assert (CB:c<sg_block_count s t rows grid bid) by (apply tm_block_count_bound;assumption).
  assert (Prog:forall bid',sg_set_progress (sg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else sg_progress state bid') by reflexivity.
  constructor;cbn [sg_progress sg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|Ne];[rewrite E in Out;contradiction|apply (tmi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|Ne];[rewrite E;lia|apply (tmi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tile_outputs_nodup.
    + apply (tmi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tile_outputs_coordinates tile V idx v Tile Fresh) as [_ [OT _]].
      destruct (tmi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tm_out_block,tm_out_count in Count;rewrite (Back idx OT),TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tile_outputs_coordinates tile V idx v Tile Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold tm_out_block,tm_out_count;rewrite (Back idx OT),TB,TC,Nat.eqb_refl;lia.
      * exists V;rewrite OT;split;[exact Values|exact Val].
    + destruct (tmi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tm_out_block idx) bid) as [E|Ne];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tm_out_block idx) bid) as [E|Ne].
    + destruct (Nat.eq_dec (tm_out_count idx) c) as [Same|Other].
      * destruct (tile_outputs_complete idx V Bound) as [OTiles [_ [_ Member]]].
        assert (OT:(sg_out_tile s t) idx=tile).
        { destruct (tm_out_slot_facts idx OTiles) as [_ E2];rewrite <-E2,<-tm_out_slot_decomposition,E,Same;reflexivity. }
        rewrite OT in Member;exists (V ((sg_out_rho s t) idx) ((sg_out_gam s t) idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tmi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tmi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tm_run_inv_preserved : forall actions state final,tm_run_inv state ->
  tm_run native s t A B rows kact grid actions state final -> tm_run_inv final.
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tm_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem tm_finished_permutation : forall state,tm_run_inv state -> sg_finished s t rows grid state ->
  Permutation (map fst (sg_log state)) (seq 0 (rows*N)).
Proof using native s t A B rows kact grid TileValid RowsCap GridPositive.
  intros state Inv Done;apply NoDup_Permutation;[apply (tmi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tmi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tile_outputs_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    destruct (tm_out_slot_facts idx Tile) as [Slot _].
    rewrite <-tm_out_slot_decomposition in Slot.
    pose proof (tm_block_count_bound _ _ (tm_out_block_bound idx) Slot) as CB.
    rewrite <-(Done (tm_out_block idx) (tm_out_block_bound idx)) in CB.
    destruct (tmi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress under the device premises *)
(** The device premises of a TF32 m16n8k8 profile the single-pass chains accept. *)
Variable params:mma_tf32_parameters.
Hypothesis Admissible:tm_profile_admissible params.
Hypothesis Conforming:mma_tf32_numerical_conformance params native.
Hypothesis Responds:mma_tf32_native_responds_at params native.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis Limit:kact<=tm_kact_limit.

Theorem tm_values_exist : forall tile,exists V,tm_tile_values native s t A B rows kact tile V.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid Limit.
  intros tile;unfold tm_tile_values.
  destruct (tm_guardb s t A B kact tile) eqn:Guard.
  - destruct (tc_finite_choice (fun rho gam v=>
      tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
        (seq 0 (tm_steps kact)) 0%Z v) (gt_bm t) (gt_bn t)) as [V HV].
    + intros rho gam Rho Gam.
      exact (tm_guarded_output_exists_at s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit
        params Admissible native Conforming Responds).
    + exists (fun rho gam=>if tm_keepb s t tile rho gam then V rho gam else 0%Z).
      intros rho gam Rho Gam _;destruct (tm_keepb s t tile rho gam);[apply HV;assumption|reflexivity].
  - exists (fun rho gam=>if tm_keepb s t tile rho gam
      then gt_chain s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam) else 0%Z).
    intros rho gam _ _ _;destruct (tm_keepb s t tile rho gam);reflexivity.
Qed.

Lemma tm_count_tile : forall bid c,bid<grid -> c<sg_block_count s t rows grid bid -> tc_block_tile grid bid c<sg_tiles s t rows.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid Limit.
  intros bid c Bd C;unfold sg_block_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (sg_tiles s t rows)) as [T|T];[|lia].
  assert (c*grid<=sg_tiles s t rows-bid+grid-1-grid).
  { assert (c+1<=(sg_tiles s t rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(sg_tiles s t rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (sg_tiles s t rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (sg_tiles s t rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tm_maximal_finished : forall state,tm_run_inv state ->
  (forall action next,~tm_step native s t A B rows kact grid action state next) -> sg_finished s t rows grid state.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid Limit.
  intros state Inv Stuck bid Bd.
  destruct (Nat.eq_dec (sg_progress state bid) (sg_block_count s t rows grid bid)) as [E|Ne];[exact E|exfalso].
  pose proof (tmi_bound _ Inv bid Bd) as Bound.
  assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
  destruct (tm_values_exist (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid)))) as [V Values].
  apply (Stuck bid _ (TmStep native s t A B rows kact grid bid state V Bd (tm_count_tile bid _ Bd Less) Values)).
Qed.

Definition tm_work state := tg_nsum grid (fun bid=>sg_block_count s t rows grid bid-sg_progress state bid).
Lemma tm_step_work : forall action state next,tm_run_inv state ->
  tm_step native s t A B rows kact grid action state next -> tm_work next<tm_work state.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid Limit.
  intros action state next Inv Step;destruct Step as [bid state V Bd slot tile Tile Values];unfold tm_work;cbn [sg_progress].
  pose proof (tm_block_count_bound bid _ Bd Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact Bd|].
  - intros bid' B';unfold sg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold sg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tm_finished_run_exists : forall state,tm_run_inv state ->
  exists actions final,tm_run native s t A B rows kact grid actions state final /\ sg_finished s t rows grid final.
Proof using native s t A B rows kact grid ShapeValid TileValid RowsCap GridPositive params Admissible Conforming Responds AValid BValid Limit.
  intros state Inv.
  remember (tm_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>sg_progress state bid=sg_block_count s t rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [Bd [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid Bd;exact (All bid 0 Bd ltac:(lia))].
  - pose proof (tmi_bound _ Inv bid Bd) as Bound.
    assert (Less:sg_progress state bid<sg_block_count s t rows grid bid) by lia.
    destruct (tm_values_exist (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid)))) as [V Values].
    pose proof (TmStep native s t A B rows kact grid bid state V Bd (tm_count_tile bid _ Bd Less) Values) as Step.
    set (next:={|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
      sg_log:=rev (sg_tile_outputs s t rows (tm_order_tile s t rows (tc_block_tile grid bid (sg_progress state bid))) V)++sg_log state|}) in Step.
    destruct (IH (tm_work next) ltac:(rewrite Work;exact (tm_step_work _ _ _ Inv Step)) next
      (tm_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Runs.
