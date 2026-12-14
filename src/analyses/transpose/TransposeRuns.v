(** Runs of the transpose machine (#470). Every reachable state publishes each output at most once, with its
    declared word; a finished state publishes every output; every maximal run is finished and a finished run
    exists. Tile [t] owns the output words [t*TP*C .. t*TP*C + TP*C - 1]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction TransposeTiles.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaRuns.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
Import ListNotations.
Open Scope nat_scope.

Section Runs.
Variable s:tt_shape.
Variables tp rows grid:nat.
Variable X:nat->Z.
Hypothesis ShapeValid:tt_shape_validb s=true.
Hypothesis TileRows:0<tp.
Hypothesis GridPositive:0<grid.
Let C:=tt_channels s.
Let TW:=tt_tile_words s tp.

Lemma tt_positive : 0<C /\ 0<TW.
Proof.
  unfold tt_shape_validb in ShapeValid;apply Bool.andb_true_iff in ShapeValid as [C0 _];apply Nat.ltb_lt in C0.
  split;[exact C0|unfold TW,tt_tile_words;fold C;nia].
Qed.

Definition tt_out_tile idx := idx/TW.
Definition tt_out_block idx := tt_out_tile idx mod grid.
Definition tt_out_count idx := tt_out_tile idx/grid.

Lemma tt_tile_outputs_fst : forall t a n,
  map fst (flat_map (fun k=>let idx:=t*TW+k in
    if Nat.ltb idx (rows*C) then [(idx,X (tt_input_index s idx))] else []) (seq a n))=
  filter (fun idx=>Nat.ltb idx (rows*C)) (seq (t*TW+a) n).
Proof.
  intros t a n;revert a;induction n as [|n IH];intros a;[reflexivity|].
  cbn [seq flat_map filter];rewrite map_app,IH.
  replace (S (t*TW+a)) with (t*TW+S a) by lia.
  destruct (Nat.ltb (t*TW+a) (rows*C));reflexivity.
Qed.
Lemma tt_tile_outputs_member : forall t idx v,In (idx,v) (tt_tile_outputs s tp rows X t) ->
  t*TW<=idx<t*TW+TW /\ idx<rows*C /\ v=X (tt_input_index s idx).
Proof.
  intros t idx v Member;unfold tt_tile_outputs in Member;fold TW C in Member.
  apply in_flat_map in Member as [k [K Member]];apply in_seq in K.
  destruct (Nat.ltb_spec (t*TW+k) (rows*C)) as [L|];[|contradiction].
  destruct Member as [Same|[]];injection Same as <- <-.
  split;[lia|split;[exact L|reflexivity]].
Qed.
Lemma tt_tile_outputs_coordinates : forall t idx v,In (idx,v) (tt_tile_outputs s tp rows X t) ->
  idx<rows*C /\ tt_out_tile idx=t /\ v=X (tt_input_index s idx).
Proof.
  intros t idx v Member;destruct tt_positive as [_ T0].
  destruct (tt_tile_outputs_member t idx v Member) as [Range [Bound Value]].
  split;[exact Bound|split;[|exact Value]].
  unfold tt_out_tile;apply (tc_div_eq _ _ _ (idx-t*TW));lia.
Qed.
Lemma tt_tile_outputs_nodup : forall t,NoDup (map fst (tt_tile_outputs s tp rows X t)).
Proof.
  intros t.
  assert (E:map fst (tt_tile_outputs s tp rows X t)=filter (fun idx=>Nat.ltb idx (rows*C)) (seq (t*TW+0) TW))
    by exact (tt_tile_outputs_fst t 0 TW).
  rewrite E;apply NoDup_filter,seq_NoDup.
Qed.

(** Every output belongs to a tile and is published by it. *)
Lemma tt_tile_outputs_complete : forall idx,idx<rows*C ->
  tt_out_tile idx<tt_tiles tp rows /\ In (idx,X (tt_input_index s idx)) (tt_tile_outputs s tp rows X (tt_out_tile idx)).
Proof.
  intros idx Bound;destruct tt_positive as [C0 T0].
  set (t:=tt_out_tile idx);set (k:=idx mod TW).
  assert (Idx:idx=t*TW+k) by (unfold t,k,tt_out_tile;pose proof (Nat.div_mod idx TW ltac:(lia));lia).
  assert (Kl:k<TW) by (unfold k;apply Nat.mod_upper_bound;lia).
  split.
  - unfold tt_tiles.
    assert (TL:t*tp<rows).
    { assert (t*tp*C<rows*C) by (unfold TW,tt_tile_words in Idx;fold C in Idx;nia).
      apply (Nat.mul_lt_mono_pos_r C);lia. }
    apply (Nat.lt_le_trans _ ((t*tp+tp)/tp)).
    + rewrite (Nat.div_add_l t tp tp) by lia;rewrite Nat.div_same by lia;lia.
    + apply Nat.Div0.div_le_mono;lia.
  - unfold tt_tile_outputs;fold TW C.
    apply in_flat_map;exists k;split;[apply in_seq;lia|].
    rewrite <-Idx;apply Nat.ltb_lt in Bound as B';rewrite B';left;reflexivity.
Qed.

(** ** Reachable states *)
Record tt_run_inv (state:tg_state) : Prop := {
  tti_outside:forall bid,~bid<grid -> tg_progress state bid=0;
  tti_bound:forall bid,bid<grid -> tg_progress state bid<=tt_worker_count tp rows grid bid;
  tti_nodup:NoDup (map fst (tg_log state));
  tti_sound:forall idx v,In (idx,v) (tg_log state) -> idx<rows*C /\
    tt_out_count idx<tg_progress state (tt_out_block idx) /\ v=X (tt_input_index s idx);
  tti_complete:forall idx,idx<rows*C -> tt_out_count idx<tg_progress state (tt_out_block idx) ->
    exists v,In (idx,v) (tg_log state)}.
Lemma tt_initial_inv : tt_run_inv tg_initial.
Proof. constructor;cbn;intros;try lia;try constructor;try contradiction. Qed.

Lemma tt_block_tile_block : forall bid c,bid<grid -> (tc_block_tile grid bid c) mod grid=bid /\ (tc_block_tile grid bid c)/grid=c.
Proof. intros bid c B;unfold tc_block_tile;split;[apply (tc_mod_eq _ _ c bid)|apply (tc_div_eq _ _ c bid)];lia. Qed.
Lemma tt_worker_count_bound : forall bid c,bid<grid -> tc_block_tile grid bid c<tt_tiles tp rows -> c<tt_worker_count tp rows grid bid.
Proof.
  intros bid c B T;unfold tt_worker_count,tc_block_tile in *.
  destruct (Nat.ltb_spec bid (tt_tiles tp rows));[|lia].
  apply (Nat.lt_le_trans _ ((c*grid+grid)/grid));[rewrite (Nat.div_add_l c grid grid) by lia;rewrite Nat.div_same by lia;lia|].
  apply Nat.Div0.div_le_mono;lia.
Qed.
Lemma tt_out_block_bound : forall idx,tt_out_block idx<grid.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma tt_out_tile_decomposition : forall idx,tc_block_tile grid (tt_out_block idx) (tt_out_count idx)=tt_out_tile idx.
Proof. intros;unfold tc_block_tile,tt_out_block,tt_out_count;pose proof (Nat.div_mod (tt_out_tile idx) grid ltac:(lia));lia. Qed.

Theorem tt_step_inv : forall action state next,tt_run_inv state ->
  tt_machine_step s tp rows grid X action state next -> tt_run_inv next.
Proof.
  intros action state next Inv Step;destruct Step as [bid state B t Tile].
  set (c:=tg_progress state bid) in *.
  destruct (tt_block_tile_block bid c B) as [TB TCq];fold t in TB,TCq.
  assert (CB:c<tt_worker_count tp rows grid bid) by (apply tt_worker_count_bound;assumption).
  assert (Prog:forall bid',tg_set_progress (tg_progress state) bid (S c) bid'=
    if Nat.eqb bid' bid then S c else tg_progress state bid') by reflexivity.
  constructor;cbn [tg_progress tg_log].
  - intros bid' Out;rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E in Out;contradiction|apply (tti_outside _ Inv);assumption].
  - intros bid' B';rewrite Prog;destruct (Nat.eqb_spec bid' bid) as [E|N];[rewrite E;lia|apply (tti_bound _ Inv);assumption].
  - rewrite map_app,map_rev;apply NoDup_app.
    + apply NoDup_rev,tt_tile_outputs_nodup.
    + apply (tti_nodup _ Inv).
    + intros idx Fresh Old.
      apply in_rev in Fresh;apply in_map_iff in Fresh as [[i v] [E Fresh]];cbn in E;subst i.
      apply in_map_iff in Old as [[i v'] [E Old]];cbn in E;subst i.
      destruct (tt_tile_outputs_coordinates t idx v Fresh) as [_ [OT _]].
      destruct (tti_sound _ Inv idx v' Old) as [_ [Count _]].
      unfold tt_out_block,tt_out_count in Count;rewrite OT,TB,TCq in Count;lia.
  - intros idx v Member;apply in_app_or in Member as [Fresh|Old].
    + apply in_rev in Fresh.
      destruct (tt_tile_outputs_coordinates t idx v Fresh) as [Bound [OT Val]].
      split;[exact Bound|split;[|exact Val]].
      rewrite Prog;unfold tt_out_block,tt_out_count;rewrite OT,TB,TCq,Nat.eqb_refl;lia.
    + destruct (tti_sound _ Inv idx v Old) as [Bound [Count Rel]];split;[exact Bound|split;[|exact Rel]].
      rewrite Prog;destruct (Nat.eqb_spec (tt_out_block idx) bid) as [E|N];[|exact Count].
      rewrite E in Count;fold c in Count;lia.
  - intros idx Bound Count;rewrite Prog in Count.
    destruct (Nat.eqb_spec (tt_out_block idx) bid) as [E|N].
    + destruct (Nat.eq_dec (tt_out_count idx) c) as [Same|Other].
      * destruct (tt_tile_outputs_complete idx Bound) as [_ Member].
        assert (OT:tt_out_tile idx=t) by (rewrite <-tt_out_tile_decomposition,E,Same;reflexivity).
        rewrite OT in Member;eexists;apply in_or_app;left;apply (proj1 (in_rev _ _)),Member.
      * destruct (tti_complete _ Inv idx Bound) as [v Old];[rewrite E;fold c;lia|].
        exists v;apply in_or_app;right;exact Old.
    + destruct (tti_complete _ Inv idx Bound Count) as [v Old];exists v;apply in_or_app;right;exact Old.
Qed.
Theorem tt_run_inv_preserved : forall actions state final,tt_run_inv state ->
  tt_run s tp rows grid X actions state final -> tt_run_inv final.
Proof. intros actions state final Inv Run;induction Run;[exact Inv|apply IHRun;eapply tt_step_inv;eassumption]. Qed.

(** A finished state publishes every output exactly once. *)
Theorem tt_finished_permutation : forall state,tt_run_inv state -> tt_finished tp rows grid state ->
  Permutation (map fst (tg_log state)) (seq 0 (rows*C)).
Proof.
  intros state Inv Done;apply NoDup_Permutation;[apply (tti_nodup _ Inv)|apply seq_NoDup|].
  intros idx;split.
  - intros Member;apply in_map_iff in Member as [[i v] [E Member]];cbn in E;subst i.
    destruct (tti_sound _ Inv idx v Member) as [Bound _];apply in_seq;lia.
  - intros Member;apply in_seq in Member as [_ Bound];cbn in Bound.
    destruct (tt_tile_outputs_complete idx Bound) as [Tile _].
    rewrite <-tt_out_tile_decomposition in Tile.
    pose proof (tt_worker_count_bound _ _ (tt_out_block_bound idx) Tile) as CB.
    rewrite <-(Done (tt_out_block idx) (tt_out_block_bound idx)) in CB.
    destruct (tti_complete _ Inv idx Bound CB) as [v Member];apply in_map_iff;exists (idx,v);split;[reflexivity|exact Member].
Qed.

(** ** Progress *)
Lemma tt_count_tile : forall bid c,bid<grid -> c<tt_worker_count tp rows grid bid -> tc_block_tile grid bid c<tt_tiles tp rows.
Proof.
  intros bid c B Cb;unfold tt_worker_count,tc_block_tile in Cb |- *.
  destruct (Nat.ltb_spec bid (tt_tiles tp rows)) as [T|T];[|lia].
  assert (c*grid<=tt_tiles tp rows-bid+grid-1-grid).
  { assert (c+1<=(tt_tiles tp rows-bid+grid-1)/grid) by lia.
    assert ((c+1)*grid<=(tt_tiles tp rows-bid+grid-1)/grid*grid) by (apply Nat.mul_le_mono_r;lia).
    pose proof (Nat.div_mod (tt_tiles tp rows-bid+grid-1) grid ltac:(lia)).
    pose proof (Nat.mod_upper_bound (tt_tiles tp rows-bid+grid-1) grid ltac:(lia));nia. }
  lia.
Qed.
Theorem tt_maximal_finished : forall state,tt_run_inv state ->
  (forall action next,~tt_machine_step s tp rows grid X action state next) -> tt_finished tp rows grid state.
Proof.
  intros state Inv Stuck bid B.
  destruct (Nat.eq_dec (tg_progress state bid) (tt_worker_count tp rows grid bid)) as [E|N];[exact E|exfalso].
  pose proof (tti_bound _ Inv bid B) as Bound.
  assert (Less:tg_progress state bid<tt_worker_count tp rows grid bid) by lia.
  apply (Stuck bid _ (TtStep s tp rows grid X bid state B (tt_count_tile bid _ B Less))).
Qed.

Definition tt_work state := tg_nsum grid (fun bid=>tt_worker_count tp rows grid bid-tg_progress state bid).
Lemma tt_step_work : forall action state next,tt_run_inv state ->
  tt_machine_step s tp rows grid X action state next -> tt_work next<tt_work state.
Proof.
  intros action state next Inv Step;destruct Step as [bid state B t Tile];unfold tt_work;cbn [tg_progress].
  pose proof (tt_worker_count_bound bid _ B Tile) as CB.
  apply (tg_nsum_lt grid _ _ bid);[|exact B|].
  - intros bid' B';unfold tg_set_progress;destruct (Nat.eqb_spec bid' bid) as [->|N1];lia.
  - unfold tg_set_progress;rewrite Nat.eqb_refl;lia.
Qed.
Theorem tt_finished_run_exists : forall state,tt_run_inv state ->
  exists actions final,tt_run s tp rows grid X actions state final /\ tt_finished tp rows grid final.
Proof.
  intros state Inv.
  remember (tt_work state) as k eqn:Work;revert state Inv Work.
  induction k as [k IH] using (well_founded_induction lt_wf);intros state Inv Work.
  destruct (tc_all_or_open (fun bid _=>tg_progress state bid=tt_worker_count tp rows grid bid) grid 1
    (fun bid _=>Nat.eq_dec _ _)) as [All|[bid [z [B [Z Open]]]]].
  - exists [],state;split;[constructor|intros bid B;exact (All bid 0 B ltac:(lia))].
  - pose proof (tti_bound _ Inv bid B) as Bound.
    assert (Less:tg_progress state bid<tt_worker_count tp rows grid bid) by lia.
    pose proof (TtStep s tp rows grid X bid state B (tt_count_tile bid _ B Less)) as Step.
    set (next:={|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
      tg_log:=rev (tt_tile_outputs s tp rows X (tc_block_tile grid bid (tg_progress state bid)))++tg_log state|}) in Step.
    destruct (IH (tt_work next) ltac:(rewrite Work;exact (tt_step_work _ _ _ Inv Step)) next
      (tt_step_inv _ _ _ Inv Step) eq_refl) as [actions [final [Run Finished]]].
    exists (bid::actions),final;split;[econstructor;[exact Step|exact Run]|exact Finished].
Qed.

(** A finished reachable state publishes every output once with its input word. *)
Theorem tt_finished_outputs_source : forall state,tt_run_inv state -> tt_finished tp rows grid state ->
  tt_outputs_source s rows (fun idx=>X (tt_input_index s idx)) state.
Proof.
  intros state Inv Done;split;[exact (tti_nodup _ Inv)|split;[exact (tt_finished_permutation state Inv Done)|]].
  intros idx v Member;destruct (tti_sound _ Inv idx v Member) as [_ [_ Value]];exact Value.
Qed.
End Runs.
