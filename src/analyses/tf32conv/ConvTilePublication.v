(** The existing convolution ownership and progress proofs, with tile
    arithmetic abstracted as [ValueRelation]. Geometry lemmas come from
    Tf32ConvRuns; no arithmetic or device premise is used here. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction ConvTilePublication.
From Kcert.Analyses.tf32mma Require Import Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
Import ListNotations.
Open Scope nat_scope.
Section Publication.
Variable s:tg_shape.
Variable g:tg_geometry.
Variables rows grid:nat.
Variable ValueRelation:nat->(nat->nat->Z)->Prop.
Hypothesis ShapeValid:tg_shape_validb s=true.
Hypothesis GeometryValid:tg_geometry_validb s g=true.
Hypothesis GridPositive:0<grid.
Let OP:=tg_out_plane s.
Let out_tile:=tg_out_tile s g.
Let out_m:=tg_out_m s g.
Let out_slot:=tg_out_slot s g.
Let out_count:=tg_out_count s g grid.
Let out_block:=tg_out_block s g grid.
Let coordinates:=tg_tile_outputs_coordinates s g rows grid (fun _=>0%Z) (fun _=>0%Z) (fun _=>0%Z) ShapeValid GeometryValid GridPositive.
Let tile_nodup:=tg_tile_outputs_nodup s g rows grid (fun _=>0%Z) (fun _=>0%Z) (fun _=>0%Z) ShapeValid GeometryValid GridPositive.
Let tile_complete:=tg_tile_outputs_complete s g rows grid ShapeValid GeometryValid GridPositive.
Let block_coordinates:=tg_block_tile_block s g grid GridPositive.
Let count_bound:=tg_block_count_bound s g rows grid GridPositive.
Let out_block_bound:=tg_out_block_bound s g grid GridPositive.
Let tile_decomposition:=tg_out_tile_decomposition s g grid GridPositive.
Let count_tile:=tg_count_tile s g rows grid GridPositive.
Record cp_run_inv (state:tg_state) : Prop := {
  cpi_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  cpi_bound:forall bid,bid<grid -> tg_progress state bid<=tg_block_count s g rows grid bid;
  cpi_nodup:NoDup (map fst (tg_log state));
  cpi_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*OP /\
    out_count idx<tg_progress state (out_block idx) /\
    exists V,ValueRelation (out_tile idx) V /\ v=V (out_m idx) (out_slot idx);
  cpi_complete:forall idx,idx<rows*OP -> out_count idx<tg_progress state (out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma cp_initial_inv : cp_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Theorem cp_step_inv : forall action state next,cp_run_inv state ->
  cp_step s g rows grid ValueRelation action state next -> cp_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values].
  set (c:=tg_progress state bid) in *.
  destruct (block_coordinates bid c B) as [TB TC];fold t in TB,TC.
  assert (CB:c<tg_block_count s g rows grid bid) by (apply count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (cpi_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (cpi_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tile_nodup,Tile.
    + apply (cpi_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (coordinates t V idx v Tile Fresh) as [_ [OT _]].
      destruct (cpi_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold out_block,out_count,tg_out_block,tg_out_count in Count;rewrite OT,TB,TC in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (coordinates t V idx v Tile Fresh) as [Bound [OT Val]].
      split;[exact Bound|split].
      * rewrite Prog;unfold out_block,out_count,tg_out_block,tg_out_count;rewrite OT,TB,TC,Nat.eqb_refl;lia.
      * exists V;unfold out_tile;rewrite OT;split;[exact Values|exact Val].
    + destruct (cpi_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (out_count idx) c) as [Same|Other].
      * destruct (tile_complete idx V Bound) as [_ Member].
        assert (OT:tg_out_tile s g idx=t).
        { rewrite <-tile_decomposition.
          change (tc_block_tile grid (out_block idx) (out_count idx)=t).
          rewrite E,Same;reflexivity. }
        rewrite OT in Member;exists (V (out_m idx) (out_slot idx));apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (cpi_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (cpi_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem cp_run_inv_preserved : forall actions state final,cp_run_inv state ->
  cp_run s g rows grid ValueRelation actions state final -> cp_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply cp_step_inv;eassumption]. Qed.

(** A finished state publishes every active output exactly once. *)
Theorem cp_finished_permutation : forall state,cp_run_inv state -> tg_finished s g rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*OP)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (cpi_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (cpi_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tile_complete idx (fun _ _=>0%Z) Bound) as [Tile _].
    rewrite <-tile_decomposition in Tile.
    pose proof (count_bound _ _ (out_block_bound idx) Tile) as CB.
    change (out_count idx<tg_block_count s g rows grid (out_block idx)) in CB.
    rewrite <-(Done (out_block idx) (out_block_bound idx)) in CB.
    destruct (cpi_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.


Hypothesis ValuesExist:forall tile,exists V,ValueRelation tile V.

Theorem cp_maximal_finished : forall state,cp_run_inv state ->
  (forall action next,~cp_step s g rows grid ValueRelation action state next) -> tg_finished s g rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tg_block_count s g rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (cpi_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tg_block_count s g rows grid bid) by lia.
  destruct (ValuesExist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
  apply (Stuck bid _ (CpStep s g rows grid ValueRelation bid state V B (count_tile bid _ B Less) Values)).
Qed.

Definition cp_work state := tg_nsum grid (fun bid=>tg_block_count s g rows grid bid-tg_progress state bid).
Lemma cp_step_work : forall action state next,cp_run_inv state ->
  cp_step s g rows grid ValueRelation action state next -> cp_work next<cp_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state V B t Tile Values];unfold cp_work;cbn [tg_progress].
  pose proof (count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem cp_finished_run_exists : forall state,cp_run_inv state ->
  exists actions final,cp_run s g rows grid ValueRelation actions state final /\ tg_finished s g rows grid final.
Proof.
  intros state Inv.
  remember (cp_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tg_block_count s g rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (cpi_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tg_block_count s g rows grid bid) by lia.
    destruct (ValuesExist (tc_block_tile grid bid (tg_progress state bid))) as [V Values].
    pose proof (CpStep s g rows grid ValueRelation bid state V B (count_tile bid _ B Less) Values) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tg_tile_outputs s g rows (tc_block_tile grid bid (tg_progress state bid)) V)++tg_log state|}) in Step.
    destruct (IH (cp_work next) ltac:(rewrite Work;exact (cp_step_work _ _ _ Inv Step)) next
      (cp_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.
End Publication.
