(** * Byte-cell write characterization and conflict analysis for the ordered
    tiled GEMM candidate (KCert #1649 Phase 1).

    Characterizes every event in [ots_phase0_events], [ots_main_events], and
    [ots_final_events], proving:
    - Exact [cell_writes] on [as]/[bs] for every double-buffer slot (via
      [OtsStaging] injectivity and coverage);
    - Exact [cell_writes] on [C] for every active output [(r, c)] (via
      [OrderedTileRuns] and [OrderedTileValue]);
    - Framing (0 writes) for all other allocations and out-of-range offsets;
    - Pairwise byte-conflict freedom for local and cross-block phases. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext
  AccessEvents Ordering OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan ViewAccess WordMemory WordCells.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue OrderedTileRuns.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured OtsEpRun OtsPhaseSteps OtsSetup OtsAddress OtsPrologue OtsPhases.
Import ListNotations.
Open Scope Z_scope.

(** ** Generic cell-write and byte-conflict helpers *)

Lemma ots_cell_writes_flat_map : forall (A : Type) (f : A -> list byte_access_event) items id offset,
  cell_writes id offset (flat_map f items) = flat_map (fun item => cell_writes id offset (f item)) items.
Proof.
  intros A f items id offset; induction items as [|item items IH]; [reflexivity|].
  cbn [flat_map]; rewrite cell_writes_app, IH; reflexivity.
Qed.

Lemma ots_flat_map_none : forall (X Y : Type) (g : X -> list Y) items,
  (forall item, In item items -> g item = []) -> flat_map g items = [].
Proof.
  intros X Y g items Empty; induction items as [|item items IH]; [reflexivity|].
  cbn [flat_map]; rewrite (Empty item (or_introl eq_refl)), IH; [reflexivity|].
  intros other Inside; apply Empty; right; exact Inside.
Qed.

Lemma ots_flat_map_seq_single : forall (X : Type) (g : nat -> list X) count item,
  (item < count)%nat ->
  (forall other, (other < count)%nat -> other <> item -> g other = []) ->
  flat_map g (seq 0 count) = g item.
Proof.
  intros X g count item Below Others.
  assert (Split : seq 0 count = seq 0 item ++ item :: seq (S item) (count - S item)).
  { replace (seq 0 count) with (seq 0 (item + S (count - S item))) by (f_equal; lia).
    rewrite seq_app; reflexivity. }
  rewrite Split, flat_map_app; cbn [flat_map].
  rewrite (ots_flat_map_none _ _ g (seq 0 item)), (ots_flat_map_none _ _ g (seq (S item) (count - S item))).
  - rewrite app_nil_r; reflexivity.
  - intros other Inside; apply in_seq in Inside; apply Others; lia.
  - intros other Inside; apply in_seq in Inside; apply Others; lia.
Qed.

Lemma ots_word_writes_cell_eq : forall owner id dom base pos val bytes cell b,
  length bytes = 4%nat -> 0 <= b < 4 ->
  writes_cell (word_event owner WriteAccess id dom base (Z.of_nat pos) val bytes) id (4 * Z.of_nat cell + b) =
  Nat.eqb pos cell.
Proof.
  intros owner id dom base pos val bytes cell b Hlen Hb.
  rewrite word_writes_cell by exact Hlen; rewrite Nat.eqb_refl; cbn [andb].
  destruct (Nat.eqb_spec pos cell) as [-> | Hneq].
  - rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.ltb_lt _ _)) by lia; reflexivity.
  - destruct (Z.leb_spec (4 * Z.of_nat pos) (4 * Z.of_nat cell + b)); [|reflexivity].
    destruct (Z.ltb_spec (4 * Z.of_nat cell + b) (4 * Z.of_nat pos + 4)); [lia | reflexivity].
Qed.

Lemma ots_word_writes_cell_other : forall owner id dom base pos val bytes other offset,
  length bytes = 4%nat -> other <> id ->
  writes_cell (word_event owner WriteAccess id dom base pos val bytes) other offset = false.
Proof.
  intros owner id dom base pos val bytes other offset Hlen Hneq.
  rewrite word_writes_cell by exact Hlen.
  apply Nat.eqb_neq in Hneq; rewrite Nat.eqb_sym, Hneq; reflexivity.
Qed.

Lemma ots_word_writes_cell_read : forall owner id dom base pos val bytes other offset,
  length bytes = 4%nat ->
  writes_cell (word_event owner ReadAccess id dom base pos val bytes) other offset = false.
Proof.
  intros owner id dom base pos val bytes other offset Hlen.
  rewrite word_writes_cell by exact Hlen; reflexivity.
Qed.

Lemma ots_word_writes_cell_outside : forall owner id dom base pos val bytes offset,
  length bytes = 4%nat -> (offset < 4 * pos \/ 4 * pos + 4 <= offset) ->
  writes_cell (word_event owner WriteAccess id dom base pos val bytes) id offset = false.
Proof.
  intros owner id dom base pos val bytes offset Hlen Hout.
  rewrite word_writes_cell by exact Hlen; rewrite Nat.eqb_refl; cbn [andb].
  destruct Hout as [Hlt | Hge].
  - destruct (Z.leb_spec (4 * pos) offset); [lia | reflexivity].
  - destruct (Z.ltb_spec offset (4 * pos + 4)); [lia | apply Bool.andb_false_r].
Qed.

Lemma ots_no_conflict_reads : forall a b,
  event_mode a = ReadAccess -> event_mode b = ReadAccess -> ~ byte_conflict a b.
Proof.
  intros a b Ha Hb [_ [_ [Hw | Hw]]]; congruence.
Qed.

Lemma ots_no_conflict_domains : forall a b,
  event_domain a <> event_domain b -> ~ byte_conflict a b.
Proof.
  intros a b Hneq [Heq _]; contradiction.
Qed.

Lemma ots_no_conflict_word_pos : forall o1 o2 m1 m2 i1 i2 d1 d2 b1 p1 p2 v1 v2 bs1 bs2,
  p1 <> p2 ->
  ~ byte_conflict (word_event o1 m1 i1 d1 b1 p1 v1 bs1) (word_event o2 m2 i2 d2 b1 p2 v2 bs2).
Proof.
  intros o1 o2 m1 m2 i1 i2 d1 d2 b1 p1 p2 v1 v2 bs1 bs2 Hneq [_ [Hov _]].
  cbv [intervals_overlap event_end event_address word_event event_base event_offset event_width storage_bytes] in Hov; lia.
Qed.

Lemma ots_no_conflict_word_apart : forall o1 o2 m1 m2 i1 i2 d1 d2 b1 b2 p1 p2 s1 s2 v1 v2 bs1 bs2,
  (d1 <> d2 \/ b1 + 4 * s1 <= b2 \/ b2 + 4 * s2 <= b1) ->
  0 <= p1 < s1 -> 0 <= p2 < s2 ->
  ~ byte_conflict (word_event o1 m1 i1 d1 b1 p1 v1 bs1) (word_event o2 m2 i2 d2 b2 p2 v2 bs2).
Proof.
  intros o1 o2 m1 m2 i1 i2 d1 d2 b1 b2 p1 p2 s1 s2 v1 v2 bs1 bs2 Hapart Hp1 Hp2 [Hdom [Hov _]].
  cbv [word_event event_domain] in Hdom; cbv [intervals_overlap event_end event_address word_event event_base event_offset event_width storage_bytes] in Hov.
  destruct Hapart as [Hd | [H1 | H2]]; [contradiction | lia | lia].
Qed.

Lemma ots_published_coords : forall s t, gt_geometry s t -> forall tile tid i j,
  (tid < gt_threads t)%nat -> (i < gt_tm t)%nat -> (j < gt_tn t)%nat ->
  (gt_row_base s t tile + gt_local_row t tid i < gt_row_base s t tile + gt_bm t)%nat /\
  (gt_col_base s t tile + gt_local_col t tid j < gt_columns s)%nat /\
  (gt_col_base s t tile + gt_local_col t tid j < gt_col_base s t tile + gt_bn t)%nat.
Proof.
  intros s t G tile tid i j Htid Hi Hj.
  pose proof (gt_local_row_bound s t G tid i Htid Hi);
  pose proof (gt_local_col_bound s t G tid j Htid Hj);
  pose proof (gt_col_window s t G tile); lia.
Qed.

(** ** Event characterization for one thread *)
Section ThreadCells.
Variable plan : ots_plan.
Variable limit : nat.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let BK := gt_bk t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let ACOUNT := gt_a_count t.
Let BCOUNT := gt_b_count t.
Let NL := ots_nl t.

Variable cfg : byte_memory_config.
Variable context : thread_execution_context.
Local Notation owner := (execution_access_context context).
Variables (va vb vc vd vas vbs : memref_descriptor).
Variables (da db dc dd das dbs : memory_domain).
Variables (ba bb bc bd bas bbs : Z).
Variables (A_bytes B_bytes D_bytes : nat -> list Z).
Let A_raw i := word_raw cfg (A_bytes i).
Let B_raw i := word_raw cfg (B_bytes i).
Variables (rows kact tile tid : nat).

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_operands_ok plan kact.

Local Lemma Hbt_ok : ots_bt_ok BT t.
Proof. intros Bt; destruct (ots_layout_bt plan (proj1 Hops) Bt) as (_ & _ & _ & _ & _ & _ & Cols); exact Cols. Qed.

Local Lemma Hbp_range : (BN <= BP <= BN + 4)%nat.
Proof. exact (ots_bp_range BT t). Qed.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Htile_lt : (tile < gt_grid s t)%nat.
Hypothesis Htid_lt : (tid < gt_threads t)%nat.
Hypothesis Hrows_le : (rows <= M)%nat.
Hypothesis Hkact_le : (kact <= P)%nat.
Hypothesis HA_len : forall i, (i < ots_a_words plan)%nat -> length (A_bytes i) = 4%nat.
Hypothesis HB_len : forall i, (i < ots_b_words plan kact)%nat -> length (B_bytes i) = 4%nat.
Hypothesis HD_len : forall i, (i < ots_d_words plan)%nat -> length (D_bytes i) = 4%nat.

(** ** 1. Membership classification *)

Lemma ots_fetch_item_member : forall kt q e,
  (q < NL)%nat ->
  In e (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid kt q) ->
  (exists pos, (pos < ots_a_words plan)%nat /\ e = ots_read_a_ev cfg context va da ba A_bytes pos) \/
  (exists pos, (pos < ots_b_words plan kact)%nat /\ e = ots_read_b_ev plan cfg context vb db bb B_bytes pos).
Proof.
  intros kt q e Hq Hin; unfold ots_fetch_item_events in Hin; fold s t BT BP BK P N ACOUNT in Hin.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - destruct (Nat.ltb_spec (kt * BK + OtsStaging.ots_a_k t tid q) kact) as [Hk | Hk]; [|destruct Hin].
    destruct Hin as [<- | []]; left; eexists; split; [|reflexivity].
    destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [_ [Hrow _]].
    apply (ots_a_index_bound plan (proj1 Hops) G); [exact Hrow | apply (Nat.lt_le_trans _ _ _ Hk); exact Hkact_le].
  - destruct (Nat.ltb_spec (kt * BK + OtsStaging.ots_b_k BT t tid (q - ACOUNT)) kact) as [Hk | Hk]; [|destruct Hin].
    destruct Hin as [<- | []]; right; eexists; split; [|reflexivity].
    destruct (ots_b_bounds BT s t limit tid (q - ACOUNT) Hvalid Hprint Hbt_ok Htid_lt ltac:(unfold NL, ots_nl in Hq; lia)) as [_ [Hcol _]].
    apply (ots_b_index_bound plan (proj1 Hops)); [exact (proj2 Hops) | pose proof (gt_row_window s t G tile); pose proof (gg_bm0 s t G); fold s; lia | exact Hk | pose proof (gt_col_window s t G tile); fold s; lia].
Qed.

Lemma ots_store_item_member : forall buf kt q e,
  (q < NL)%nat ->
  In e (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt q) ->
  ((q < ACOUNT)%nat /\
   e = ots_write_as_ev cfg context vas das bas (buf * (BK * AP) + OtsStaging.ots_a_shared t tid q)
         (gt_stage_a s t A_raw kact tile kt (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q))) \/
  ((ACOUNT <= q < NL)%nat /\
   e = ots_write_bs_ev cfg context vbs dbs bbs (buf * (BK * BP) + OtsStaging.ots_b_shared BT t tid (q - ACOUNT))
         (gt_stage_b s t B_raw kact tile kt (OtsStaging.ots_b_k BT t tid (q - ACOUNT)) (OtsStaging.ots_b_col BT t tid (q - ACOUNT)))).
Proof.
  intros buf kt q e Hq Hin; unfold ots_store_item_events in Hin; fold s t BT BP BK BN AP ACOUNT in Hin.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - destruct Hin as [<- | []]; left; split; [exact Hqa|].
    unfold ots_held_word; fold s t BT BP ACOUNT; destruct (Nat.ltb_spec q ACOUNT); [reflexivity | lia].
  - destruct Hin as [<- | []]; right; split; [lia|].
    unfold ots_held_word; fold s t BT BP ACOUNT; destruct (Nat.ltb_spec q ACOUNT); [lia | reflexivity].
Qed.

Lemma ots_k_read_member : forall kt k e,
  (k < BK)%nat ->
  In e (ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid kt k) ->
  (exists rho, (rho < BM)%nat /\
    e = ots_read_as_ev cfg context vas das bas ((kt mod 2) * (BK * AP) + k * AP + rho)
          (gt_stage_a s t A_raw kact tile kt k rho)) \/
  (exists gam, (gam < BN)%nat /\
    e = ots_read_bs_ev cfg context vbs dbs bbs ((kt mod 2) * (BK * BP) + k * BP + gam)
          (gt_stage_b s t B_raw kact tile kt k gam)).
Proof.
  intros kt k e Hk Hin; unfold ots_k_read_events in Hin; fold s t BT BP BK BN AP TM TN in Hin.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  apply in_app_or in Hin as [Ha | Hb].
  - apply in_flat_map in Ha as [g [Hg Ha]]; apply in_flat_map in Ha as [l [Hl Ha]].
    apply in_seq in Hg, Hl; destruct Ha as [<- | []]; left.
    exists (gt_local_row t tid (4 * g + l)); split; [|reflexivity].
    apply (gt_local_row_bound s t G tid (4 * g + l) Htid_lt).
    pose proof (Nat.Div0.mul_div_le TM 4); lia.
  - apply in_flat_map in Hb as [g [Hg Hb]]; apply in_flat_map in Hb as [l [Hl Hb]].
    apply in_seq in Hg, Hl; destruct Hb as [<- | []]; right.
    exists (gt_local_col t tid (4 * g + l)); split; [|reflexivity].
    apply (gt_local_col_bound s t G tid (4 * g + l) Htid_lt).
    pose proof (Nat.Div0.mul_div_le TN 4); lia.
Qed.

Lemma ots_d_events_member : forall r e,
  In e (ots_epilogue_d_events plan cfg context vd dd bd D_bytes r) ->
  exists pos, (pos < ots_d_words plan)%nat /\ e = ots_read_d_ev cfg context vd dd bd D_bytes pos.
Proof.
  intros r e Hin; unfold ots_epilogue_d_events in Hin.
  destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|destruct Hin].
  destruct Hin as [<- | []]; exists ((r mod oc_out_channels cs)%nat); split; [|reflexivity].
  unfold ots_d_words; rewrite On.
  destruct (ots_ep_on_some plan ep cs On) as [_ [Conv _]].
  apply Nat.mod_upper_bound; pose proof (ots_conv_channels_pos plan cs (proj1 Hops) Conv); lia.
Qed.

Lemma ots_d_events_no_writes : forall r id offset,
  cell_writes id offset (ots_epilogue_d_events plan cfg context vd dd bd D_bytes r) = [].
Proof.
  intros r id offset; unfold ots_epilogue_d_events.
  destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|reflexivity].
  unfold cell_writes; cbn [filter]; unfold ots_read_d_ev; rewrite ots_word_writes_cell_read; [reflexivity|].
  apply HD_len; unfold ots_d_words; rewrite On.
  destruct (ots_ep_on_some plan ep cs On) as [_ [Conv _]].
  apply Nat.mod_upper_bound; pose proof (ots_conv_channels_pos plan cs (proj1 Hops) Conv); lia.
Qed.

Lemma ots_epilogue_member : forall e,
  In e (ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid) ->
  (exists pos, (pos < ots_d_words plan)%nat /\ e = ots_read_d_ev cfg context vd dd bd D_bytes pos) \/
  exists i j,
    (i < TM)%nat /\ (j < TN)%nat /\
    let r := (gt_row_base s t tile + gt_local_row t tid i)%nat in
    let c := (gt_col_base s t tile + gt_local_col t tid j)%nat in
    (gt_row0 s t tile <= r)%nat /\ (r < rows)%nat /\ (gt_col0 s t tile <= c)%nat /\ (c < N)%nat /\
    e = ots_write_c_ev cfg context vc dc bc (r * N + c)
          (ots_ep_out plan cfg D_bytes r (gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid i) (gt_local_col t tid j))).
Proof.
  intros e Hin; unfold ots_epilogue_events in Hin; fold s t BT BP TM in Hin.
  apply in_flat_map in Hin as [i [Hi Hr]]; apply in_seq in Hi.
  unfold ots_epilogue_row_events in Hr; fold s t BT BP TN in Hr.
  destruct (Nat.leb_spec (gt_row0 s t tile) (gt_row_base s t tile + gt_local_row t tid i)) as [Hr0 | Hr0]; [|destruct Hr].
  destruct (Nat.ltb_spec (gt_row_base s t tile + gt_local_row t tid i) rows) as [Hr1 | Hr1]; [|destruct Hr].
  cbn [andb] in Hr; apply in_app_or in Hr as [Hd | Hr]; [left; eapply ots_d_events_member; exact Hd | right].
  apply in_flat_map in Hr as [j [Hj Hc]]; apply in_seq in Hj.
  unfold ots_epilogue_col_events in Hc; fold s t BT BP N in Hc.
  destruct (Nat.leb_spec (gt_col0 s t tile) (gt_col_base s t tile + gt_local_col t tid j)) as [Hc0 | Hc0]; [|destruct Hc].
  destruct Hc as [<- | []].
  pose proof (gt_validb_geometry s t Hvalid) as G.
  destruct (ots_published_coords s t G tile tid i j Htid_lt ltac:(lia) ltac:(lia)) as [_ [HcN _]].
  exists i, j; repeat split; try lia; reflexivity.
Qed.

(** ** 2. Read-only phases produce 0 cell writes *)

Lemma ots_fetch_no_writes : forall kt id offset,
  cell_writes id offset (flat_map (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid kt) (seq 0 NL)) = [].
Proof.
  intros kt id offset; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros q Hq; apply in_seq in Hq.
  unfold ots_fetch_item_events; fold s t BT BP BK P N ACOUNT.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - destruct (Nat.ltb_spec (kt * BK + OtsStaging.ots_a_k t tid q) kact) as [Hk | Hk]; [|reflexivity].
    unfold cell_writes; cbn [filter]; unfold ots_read_a_ev.
    rewrite ots_word_writes_cell_read; [reflexivity|].
    apply HA_len; pose proof (gt_validb_geometry s t Hvalid) as G.
    destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [_ [Hrow _]].
    apply (ots_a_index_bound plan (proj1 Hops) G); [exact Hrow | apply (Nat.lt_le_trans _ _ _ Hk); exact Hkact_le].
  - destruct (Nat.ltb_spec (kt * BK + OtsStaging.ots_b_k BT t tid (q - ACOUNT)) kact) as [Hk | Hk]; [|reflexivity].
    unfold cell_writes; cbn [filter]; unfold ots_read_b_ev.
    rewrite ots_word_writes_cell_read; [reflexivity|].
    apply HB_len; pose proof (gt_validb_geometry s t Hvalid) as G.
    destruct (ots_b_bounds BT s t limit tid (q - ACOUNT) Hvalid Hprint Hbt_ok Htid_lt ltac:(unfold NL, ots_nl in Hq; lia)) as [_ [Hcol _]].
    apply (ots_b_index_bound plan (proj1 Hops)); [exact (proj2 Hops) | pose proof (gt_row_window s t G tile); pose proof (gg_bm0 s t G); fold s; lia | exact Hk | pose proof (gt_col_window s t G tile); fold s; lia].
Qed.

Lemma ots_k_read_no_writes : forall kt k id offset,
  cell_writes id offset (ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid kt k) = [].
Proof.
  intros kt k id offset; unfold ots_k_read_events; rewrite cell_writes_app, !ots_cell_writes_flat_map.
  rewrite (ots_flat_map_none _ _ _ (seq 0 (gt_tm t / 4))), (ots_flat_map_none _ _ _ (seq 0 (gt_tn t / 4))); [reflexivity| |].
  - intros g _; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros l _.
    unfold cell_writes; cbn [filter]; unfold ots_read_bs_ev.
    rewrite ots_word_writes_cell_read by apply store_bytes_shape; reflexivity.
  - intros g _; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros l _.
    unfold cell_writes; cbn [filter]; unfold ots_read_as_ev.
    rewrite ots_word_writes_cell_read by apply store_bytes_shape; reflexivity.
Qed.

Lemma ots_tail_no_writes : forall id offset,
  cell_writes id offset (ots_tail_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid) = [].
Proof.
  intros id offset; unfold ots_tail_events; rewrite ots_cell_writes_flat_map.
  apply ots_flat_map_none; intros k _; apply ots_k_read_no_writes.
Qed.

(** ** 3. Scratch-buffer writes ([as] and [bs]) *)

Lemma ots_store_writes_other : forall buf kt id offset,
  id <> view_allocation vas -> id <> view_allocation vbs ->
  cell_writes id offset (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt) (seq 0 NL)) = [].
Proof.
  intros buf kt id offset Hna Hnb; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros q _.
  unfold ots_store_item_events, cell_writes; fold t; destruct (Nat.ltb q (gt_a_count t)); cbn [filter].
  - unfold ots_write_as_ev; rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; exact Hna); reflexivity.
  - unfold ots_write_bs_ev; rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; exact Hnb); reflexivity.
Qed.

Lemma ots_store_writes_as_hit : forall buf kt k rho q b,
  view_allocation vas <> view_allocation vbs ->
  (k < BK)%nat -> (rho < BM)%nat -> (q < ACOUNT)%nat -> 0 <= b < 4 ->
  OtsStaging.ots_a_k t tid q = k -> OtsStaging.ots_a_row t tid q = rho ->
  cell_writes (view_allocation vas) (4 * Z.of_nat (buf * (BK * AP) + k * AP + rho) + b)
    (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt) (seq 0 NL)) =
  [ots_write_as_ev cfg context vas das bas (buf * (BK * AP) + k * AP + rho) (gt_stage_a s t A_raw kact tile kt k rho)].
Proof.
  intros buf kt k rho q b Hdiff Hk Hrho Hq Hb Hak Har.
  rewrite ots_cell_writes_flat_map.
  rewrite (ots_flat_map_seq_single _ _ NL q ltac:(unfold NL, ots_nl; lia)).
  - unfold ots_store_item_events; fold s t BT BP BK AP ACOUNT; rewrite (proj2 (Nat.ltb_lt q ACOUNT) Hq).
    unfold cell_writes; cbn [filter]; unfold ots_write_as_ev.
    assert (Hsh : (buf * (BK * AP) + OtsStaging.ots_a_shared t tid q = buf * (BK * AP) + k * AP + rho)%nat)
      by (unfold OtsStaging.ots_a_shared; fold AP; rewrite Hak, Har; lia).
    rewrite Hsh, ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
    rewrite Nat.eqb_refl; fold A_raw B_raw.
    replace (ots_held_word BT s t A_raw B_raw kact tile tid kt q) with (gt_stage_a s t A_raw kact tile kt k rho)
      by (unfold ots_held_word; fold s t BT BP ACOUNT; rewrite (proj2 (Nat.ltb_lt q ACOUNT) Hq), Hak, Har; reflexivity).
    reflexivity.
  - intros q' Hq' Hneq; unfold ots_store_item_events; fold s t BT BP BK AP ACOUNT.
    destruct (Nat.ltb_spec q' ACOUNT) as [Hqa' | Hqb'].
    + unfold cell_writes; cbn [filter]; unfold ots_write_as_ev.
      rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
      destruct (Nat.eqb_spec (buf * (BK * AP) + OtsStaging.ots_a_shared t tid q') (buf * (BK * AP) + k * AP + rho)) as [Heq | _]; [|reflexivity].
      exfalso; assert (Hsh : OtsStaging.ots_a_shared t tid q' = OtsStaging.ots_a_shared t tid q)
        by (unfold OtsStaging.ots_a_shared in Heq |- *; fold AP in Heq |- *; rewrite Hak, Har; lia).
      destruct (ots_a_shared_injective s t limit tid tid q' q Hvalid Hprint Htid_lt Htid_lt Hqa' Hq Hsh); contradiction.
    + unfold cell_writes; cbn [filter]; unfold ots_write_bs_ev.
      rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; exact Hdiff); reflexivity.
Qed.

Lemma ots_store_writes_as_miss : forall buf kt k rho owner_tid owner_q b,
  view_allocation vas <> view_allocation vbs ->
  (k < BK)%nat -> (rho < BM)%nat -> (owner_tid < gt_threads t)%nat -> (owner_q < ACOUNT)%nat ->
  tid <> owner_tid -> 0 <= b < 4 ->
  OtsStaging.ots_a_k t owner_tid owner_q = k -> OtsStaging.ots_a_row t owner_tid owner_q = rho ->
  cell_writes (view_allocation vas) (4 * Z.of_nat (buf * (BK * AP) + k * AP + rho) + b)
    (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt) (seq 0 NL)) = [].
Proof.
  intros buf kt k rho owner_tid owner_q b Hdiff Hk Hrho Hot Hoq Hneq Hb Hak Har.
  rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros q' Hq'; apply in_seq in Hq'.
  unfold ots_store_item_events; fold s t BT BP BK AP ACOUNT.
  destruct (Nat.ltb_spec q' ACOUNT) as [Hqa' | Hqb'].
  - unfold cell_writes; cbn [filter]; unfold ots_write_as_ev.
    rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
    destruct (Nat.eqb_spec (buf * (BK * AP) + OtsStaging.ots_a_shared t tid q') (buf * (BK * AP) + k * AP + rho)) as [Heq | _]; [|reflexivity].
    exfalso; assert (Hsh : OtsStaging.ots_a_shared t tid q' = OtsStaging.ots_a_shared t owner_tid owner_q)
      by (unfold OtsStaging.ots_a_shared in Heq |- *; fold AP in Heq |- *; rewrite Hak, Har; lia).
    destruct (ots_a_shared_injective s t limit tid owner_tid q' owner_q Hvalid Hprint Htid_lt Hot Hqa' Hoq Hsh); contradiction.
  - unfold cell_writes; cbn [filter]; unfold ots_write_bs_ev.
    rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; exact Hdiff); reflexivity.
Qed.

Lemma ots_store_writes_bs_hit : forall buf kt k gam j b,
  view_allocation vas <> view_allocation vbs ->
  (k < BK)%nat -> (gam < BN)%nat -> (j < BCOUNT)%nat -> 0 <= b < 4 ->
  OtsStaging.ots_b_k BT t tid j = k -> OtsStaging.ots_b_col BT t tid j = gam ->
  cell_writes (view_allocation vbs) (4 * Z.of_nat (buf * (BK * BP) + k * BP + gam) + b)
    (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt) (seq 0 NL)) =
  [ots_write_bs_ev cfg context vbs dbs bbs (buf * (BK * BP) + k * BP + gam) (gt_stage_b s t B_raw kact tile kt k gam)].
Proof.
  intros buf kt k gam j b Hdiff Hk Hgam Hj Hb Hbk Hbc.
  rewrite ots_cell_writes_flat_map.
  rewrite (ots_flat_map_seq_single _ _ NL (ACOUNT + j)%nat ltac:(unfold NL, ots_nl, ACOUNT, BCOUNT in *; lia)).
  - unfold ots_store_item_events; fold s t BT BP BK BN ACOUNT.
    destruct (Nat.ltb_spec (ACOUNT + j) ACOUNT); [lia|].
    replace (ACOUNT + j - ACOUNT)%nat with j by lia.
    unfold cell_writes; cbn [filter]; unfold ots_write_bs_ev.
    assert (Hsh : (buf * (BK * BP) + OtsStaging.ots_b_shared BT t tid j = buf * (BK * BP) + k * BP + gam)%nat)
      by (unfold OtsStaging.ots_b_shared; fold BP; rewrite Hbk, Hbc; lia).
    rewrite Hsh, ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
    rewrite Nat.eqb_refl; fold A_raw B_raw.
    replace (ots_held_word BT s t A_raw B_raw kact tile tid kt (ACOUNT + j)) with (gt_stage_b s t B_raw kact tile kt k gam)
      by (unfold ots_held_word; fold s t BT BP ACOUNT; destruct (Nat.ltb_spec (ACOUNT + j) ACOUNT); [lia|];
          replace (ACOUNT + j - ACOUNT)%nat with j by lia; rewrite Hbk, Hbc; reflexivity).
    reflexivity.
  - intros q' Hq' Hneq; unfold ots_store_item_events; fold s t BT BP BK BN ACOUNT.
    destruct (Nat.ltb_spec q' ACOUNT) as [Hqa' | Hqb'].
    + unfold cell_writes; cbn [filter]; unfold ots_write_as_ev.
      rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; auto); reflexivity.
    + unfold cell_writes; cbn [filter]; unfold ots_write_bs_ev.
      rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
      destruct (Nat.eqb_spec (buf * (BK * BP) + OtsStaging.ots_b_shared BT t tid (q' - ACOUNT)) (buf * (BK * BP) + k * BP + gam)) as [Heq | _]; [|reflexivity].
      exfalso; assert (Hsh : OtsStaging.ots_b_shared BT t tid (q' - ACOUNT) = OtsStaging.ots_b_shared BT t tid j)
        by (unfold OtsStaging.ots_b_shared in Heq |- *; fold BP in Heq |- *; rewrite Hbk, Hbc; lia).
      assert (Hj' : (q' - ACOUNT < BCOUNT)%nat) by (unfold NL, ots_nl, ACOUNT, BCOUNT in *; lia).
      destruct (ots_b_shared_injective BT s t limit tid tid (q' - ACOUNT) j Hvalid Hprint Hbt_ok Htid_lt Htid_lt Hj' Hj Hsh); lia.
Qed.

Lemma ots_store_writes_bs_miss : forall buf kt k gam owner_tid owner_j b,
  view_allocation vas <> view_allocation vbs ->
  (k < BK)%nat -> (gam < BN)%nat -> (owner_tid < gt_threads t)%nat -> (owner_j < BCOUNT)%nat ->
  tid <> owner_tid -> 0 <= b < 4 ->
  OtsStaging.ots_b_k BT t owner_tid owner_j = k -> OtsStaging.ots_b_col BT t owner_tid owner_j = gam ->
  cell_writes (view_allocation vbs) (4 * Z.of_nat (buf * (BK * BP) + k * BP + gam) + b)
    (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid buf kt) (seq 0 NL)) = [].
Proof.
  intros buf kt k gam owner_tid owner_j b Hdiff Hk Hgam Hot Hoj Hneq Hb Hbk Hbc.
  rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros q' Hq'; apply in_seq in Hq'.
  unfold ots_store_item_events; fold s t BT BP BK BN ACOUNT.
  destruct (Nat.ltb_spec q' ACOUNT) as [Hqa' | Hqb'].
  - unfold cell_writes; cbn [filter]; unfold ots_write_as_ev.
    rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; auto); reflexivity.
  - unfold cell_writes; cbn [filter]; unfold ots_write_bs_ev.
    rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
    destruct (Nat.eqb_spec (buf * (BK * BP) + OtsStaging.ots_b_shared BT t tid (q' - ACOUNT)) (buf * (BK * BP) + k * BP + gam)) as [Heq | _]; [|reflexivity].
    exfalso; assert (Hsh : OtsStaging.ots_b_shared BT t tid (q' - ACOUNT) = OtsStaging.ots_b_shared BT t owner_tid owner_j)
      by (unfold OtsStaging.ots_b_shared in Heq |- *; fold BP in Heq |- *; rewrite Hbk, Hbc; lia).
    assert (Hj' : (q' - ACOUNT < BCOUNT)%nat) by (unfold NL, ots_nl, ACOUNT, BCOUNT in *; lia).
    destruct (ots_b_shared_injective BT s t limit tid owner_tid (q' - ACOUNT) owner_j Hvalid Hprint Hbt_ok Htid_lt Hot Hj' Hoj Hsh); contradiction.
Qed.

(** ** 4. Epilogue ([C]) writes *)

Lemma ots_epilogue_writes_other : forall id offset,
  id <> view_allocation vc ->
  cell_writes id offset (ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid) = [].
Proof.
  intros id offset Hneq; unfold ots_epilogue_events; rewrite ots_cell_writes_flat_map.
  apply ots_flat_map_none; intros i _; unfold ots_epilogue_row_events.
  destruct (_ && _); [|reflexivity]; rewrite cell_writes_app, ots_d_events_no_writes, app_nil_l, ots_cell_writes_flat_map.
  apply ots_flat_map_none; intros j _; unfold ots_epilogue_col_events.
  destruct (Nat.leb _ _); [|reflexivity]; unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
  rewrite ots_word_writes_cell_other by (try apply store_bytes_shape; exact Hneq); reflexivity.
Qed.

Lemma ots_epilogue_writes_outside : forall offset,
  (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
  cell_writes (view_allocation vc) offset (ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid) = [].
Proof.
  intros offset Hout; unfold ots_epilogue_events; rewrite ots_cell_writes_flat_map.
  apply ots_flat_map_none; intros i Hi; apply in_seq in Hi; unfold ots_epilogue_row_events; fold s t BT BP TM TN in Hi |- *.
  destruct (Nat.leb_spec (gt_row0 s t tile) (gt_row_base s t tile + gt_local_row t tid i)) as [Hr0 | Hr0]; [|reflexivity].
  destruct (Nat.ltb_spec (gt_row_base s t tile + gt_local_row t tid i) rows) as [Hr1 | Hr1]; [|reflexivity].
  cbn [andb]; rewrite cell_writes_app, ots_d_events_no_writes, app_nil_l, ots_cell_writes_flat_map; apply ots_flat_map_none; intros j Hj; apply in_seq in Hj.
  unfold ots_epilogue_col_events; fold s t BT BP N.
  destruct (Nat.leb_spec (gt_col0 s t tile) (gt_col_base s t tile + gt_local_col t tid j)) as [Hc0 | Hc0]; [|reflexivity].
  unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  destruct (ots_published_coords s t G tile tid i j Htid_lt ltac:(lia) ltac:(lia)) as [_ [HcN _]].
  assert (Hpos : ((gt_row_base s t tile + gt_local_row t tid i) * N + (gt_col_base s t tile + gt_local_col t tid j) < rows * N)%nat)
    by (apply gt_mixed; lia).
  rewrite ots_word_writes_cell_outside by (try apply store_bytes_shape; lia); reflexivity.
Qed.

Lemma ots_epilogue_writes_c_hit : forall i j r c b,
  (i < TM)%nat -> (j < TN)%nat ->
  r = (gt_row_base s t tile + gt_local_row t tid i)%nat ->
  c = (gt_col_base s t tile + gt_local_col t tid j)%nat ->
  (gt_row0 s t tile <= r)%nat -> (r < rows)%nat -> (gt_col0 s t tile <= c)%nat ->
  0 <= b < 4 ->
  cell_writes (view_allocation vc) (4 * Z.of_nat (r * N + c) + b)
    (ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid) =
  [ots_write_c_ev cfg context vc dc bc (r * N + c) (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c))].
Proof.
  intros i j r c b Hi Hj Hr Hc Hr0 Hr1 Hc0 Hb.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  destruct (ots_published_coords s t G tile tid i j Htid_lt Hi Hj) as [_ [HcN _]].
  unfold ots_epilogue_events; fold s t BT BP TM; rewrite ots_cell_writes_flat_map.
  rewrite (ots_flat_map_seq_single _ _ TM i Hi).
  - unfold ots_epilogue_row_events; fold s t BT BP TN; rewrite <- Hr.
    rewrite (proj2 (Nat.leb_le _ _) Hr0), (proj2 (Nat.ltb_lt _ _) Hr1); cbn [andb].
    rewrite cell_writes_app, ots_d_events_no_writes, app_nil_l, ots_cell_writes_flat_map, (ots_flat_map_seq_single _ _ TN j Hj).
    + unfold ots_epilogue_col_events; fold s t BT BP N; rewrite <- Hr, <- Hc.
      rewrite (proj2 (Nat.leb_le _ _) Hc0).
      unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
      rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
      rewrite Nat.eqb_refl; fold A_raw B_raw.
      replace (gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid i) (gt_local_col t tid j))
        with (gt_output s A_raw B_raw kact r c)
        by (rewrite Hr, Hc; unfold gt_output; rewrite Hmask; symmetry; apply gt_tile_value_chain; [exact (gg_bk s t G) | intros k p; apply (gt_row_base_batch s t G tile); apply (gt_local_row_bound s t G tid i Htid_lt Hi)]).
      reflexivity.
    + intros j' Hj' Hneq; unfold ots_epilogue_col_events; fold s t BT BP N; rewrite <- Hr.
      destruct (Nat.leb_spec (gt_col0 s t tile) (gt_col_base s t tile + gt_local_col t tid j')) as [Hc0' | _]; [|reflexivity].
      unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
      rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
      destruct (Nat.eqb_spec (r * N + (gt_col_base s t tile + gt_local_col t tid j')) (r * N + c)) as [Heq | _]; [|reflexivity].
      exfalso; assert (Hlc : gt_local_col t tid j' = gt_local_col t tid j) by lia.
      destruct (gt_local_injective s t G tid tid i i j' j Htid_lt Htid_lt Hi Hi Hj' Hj eq_refl Hlc) as [_ [_ ?]]; contradiction.
  - intros i' Hi' Hneq; unfold ots_epilogue_row_events; fold s t BT BP TN.
    destruct (Nat.leb_spec (gt_row0 s t tile) (gt_row_base s t tile + gt_local_row t tid i')) as [Hr0' | _]; [|reflexivity].
    destruct (Nat.ltb_spec (gt_row_base s t tile + gt_local_row t tid i') rows) as [Hr1' | _]; [|reflexivity].
    cbn [andb]; rewrite cell_writes_app, ots_d_events_no_writes, app_nil_l, ots_cell_writes_flat_map; apply ots_flat_map_none; intros j' Hj'; apply in_seq in Hj'.
    unfold ots_epilogue_col_events; fold s t BT BP N.
    destruct (Nat.leb_spec (gt_col0 s t tile) (gt_col_base s t tile + gt_local_col t tid j')) as [Hc0' | _]; [|reflexivity].
    unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
    rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
    destruct (Nat.eqb_spec ((gt_row_base s t tile + gt_local_row t tid i') * N + (gt_col_base s t tile + gt_local_col t tid j')) (r * N + c)) as [Heq | _]; [|reflexivity].
    exfalso; destruct (ots_published_coords s t G tile tid i' j' Htid_lt Hi' ltac:(lia)) as [_ [HcN' _]].
    destruct (gt_index_parts s _ _ r c HcN' ltac:(rewrite Hc; exact HcN) Heq) as [Hrr Hcc].
    assert (Hlr : gt_local_row t tid i' = gt_local_row t tid i) by lia.
    assert (Hlc : gt_local_col t tid j' = gt_local_col t tid j) by lia.
    destruct (gt_local_injective s t G tid tid i' i j' j Htid_lt Htid_lt Hi' Hi ltac:(lia) Hj Hlr Hlc); lia.
Qed.

Lemma ots_epilogue_writes_c_miss : forall owner_tile owner_tid i j r c b,
  (owner_tile < gt_grid s t)%nat -> (owner_tid < gt_threads t)%nat ->
  (i < TM)%nat -> (j < TN)%nat ->
  r = (gt_row_base s t owner_tile + gt_local_row t owner_tid i)%nat ->
  c = (gt_col_base s t owner_tile + gt_local_col t owner_tid j)%nat ->
  (gt_row0 s t owner_tile <= r)%nat -> (r < rows)%nat -> (gt_col0 s t owner_tile <= c)%nat ->
  (tile <> owner_tile \/ tid <> owner_tid) ->
  0 <= b < 4 ->
  cell_writes (view_allocation vc) (4 * Z.of_nat (r * N + c) + b)
    (ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid) = [].
Proof.
  intros owner_tile owner_tid i j r c b Hot Hoid Hi Hj Hr Hc Hr0 Hr1 Hc0 Hdiff Hb.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  destruct (ots_published_coords s t G owner_tile owner_tid i j Hoid Hi Hj) as [Hrb [HcN Hcw]].
  unfold ots_epilogue_events; fold s t BT BP TM; rewrite ots_cell_writes_flat_map.
  apply ots_flat_map_none; intros i' Hi'; apply in_seq in Hi'; unfold ots_epilogue_row_events; fold s t BT BP TN.
  destruct (Nat.leb_spec (gt_row0 s t tile) (gt_row_base s t tile + gt_local_row t tid i')) as [Hr0' | _]; [|reflexivity].
  destruct (Nat.ltb_spec (gt_row_base s t tile + gt_local_row t tid i') rows) as [Hr1' | _]; [|reflexivity].
  cbn [andb]; rewrite cell_writes_app, ots_d_events_no_writes, app_nil_l, ots_cell_writes_flat_map; apply ots_flat_map_none; intros j' Hj'; apply in_seq in Hj'.
  unfold ots_epilogue_col_events; fold s t BT BP N.
  destruct (Nat.leb_spec (gt_col0 s t tile) (gt_col_base s t tile + gt_local_col t tid j')) as [Hc0' | _]; [|reflexivity].
  unfold cell_writes; cbn [filter]; unfold ots_write_c_ev.
  rewrite ots_word_writes_cell_eq by (try apply store_bytes_shape; exact Hb).
  destruct (Nat.eqb_spec ((gt_row_base s t tile + gt_local_row t tid i') * N + (gt_col_base s t tile + gt_local_col t tid j')) (r * N + c)) as [Heq | _]; [|reflexivity].
  exfalso; destruct (ots_published_coords s t G tile tid i' j' Htid_lt ltac:(lia) ltac:(lia)) as [Hrb' [HcN' Hcw']].
  destruct (gt_index_parts s _ _ r c HcN' ltac:(rewrite Hc; exact HcN) Heq) as [Hrr Hcc].
  destruct (gt_owned_tile s t G owner_tile r c Hr0 ltac:(lia) Hc0 ltac:(lia)) as [Tr1 Tc1].
  destruct (gt_owned_tile s t G tile r c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Tr2 Tc2].
  assert (Hst : tile = owner_tile) by (apply (gt_tile_parts_unique s t tile owner_tile Htile_lt Hot); congruence).
  subst owner_tile.
  assert (Hlr : gt_local_row t tid i' = gt_local_row t owner_tid i) by lia.
  assert (Hlc : gt_local_col t tid j' = gt_local_col t owner_tid j) by lia.
  destruct (gt_local_injective s t G tid owner_tid i' i j' j Htid_lt Hoid ltac:(lia) Hi ltac:(lia) Hj Hlr Hlc); lia.
Qed.

(** ** 5. Phase-level write framing corollaries *)

Lemma ots_phase0_cell_writes : forall id offset,
  cell_writes id offset (ots_phase0_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid) =
  cell_writes id offset (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid 0 0) (seq 0 NL)).
Proof.
  intros id offset; unfold ots_phase0_events; rewrite cell_writes_app, ots_fetch_no_writes, app_nil_r.
  apply flat_map_cell_writes_ext; intros q Hq; apply in_seq in Hq.
  unfold ots_pro0_item_events; rewrite cell_writes_app.
  replace (cell_writes id offset (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid 0 q)) with (@nil byte_access_event); [reflexivity|].
  symmetry; unfold ots_fetch_item_events; fold s t BT BP BK P N ACOUNT.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - destruct (Nat.ltb_spec (0 * BK + OtsStaging.ots_a_k t tid q) kact) as [Hk | Hk]; [|reflexivity].
    unfold cell_writes; cbn [filter]; unfold ots_read_a_ev; rewrite ots_word_writes_cell_read; [reflexivity|].
    apply HA_len; pose proof (gt_validb_geometry s t Hvalid) as G; destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [_ [Hrow _]]; apply (ots_a_index_bound plan (proj1 Hops) G); [exact Hrow | apply (Nat.lt_le_trans _ _ _ Hk); exact Hkact_le].
  - destruct (Nat.ltb_spec (0 * BK + OtsStaging.ots_b_k BT t tid (q - ACOUNT)) kact) as [Hk | Hk]; [|reflexivity].
    unfold cell_writes; cbn [filter]; unfold ots_read_b_ev; rewrite ots_word_writes_cell_read; [reflexivity|].
    apply HB_len; pose proof (gt_validb_geometry s t Hvalid) as G; destruct (ots_b_bounds BT s t limit tid (q - ACOUNT) Hvalid Hprint Hbt_ok Htid_lt ltac:(unfold NL, ots_nl in Hq; lia)) as [_ [Hcol _]]; apply (ots_b_index_bound plan (proj1 Hops)); [exact (proj2 Hops) | pose proof (gt_row_window s t G tile); pose proof (gg_bm0 s t G); fold s; lia | exact Hk | pose proof (gt_col_window s t G tile); fold s; lia].
Qed.

Lemma ots_main_cell_writes : forall kt id offset,
  cell_writes id offset (ots_main_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid kt) =
  cell_writes id offset (flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid ((S kt) mod 2) (S kt)) (seq 0 NL)).
Proof.
  intros kt id offset; unfold ots_main_events; cbv zeta; destruct (ots_late plan); rewrite !cell_writes_app;
    rewrite (ots_cell_writes_flat_map _ _ (seq 0 (gt_bk t))), (ots_flat_map_none _ _ _ (seq 0 (gt_bk t))) by (intros k _; apply ots_k_read_no_writes);
    rewrite ots_fetch_no_writes, ?app_nil_l, ?app_nil_r; reflexivity.
Qed.

Lemma ots_phase0_writes_other : forall id offset,
  id <> view_allocation vas -> id <> view_allocation vbs ->
  cell_writes id offset (ots_phase0_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid) = [].
Proof.
  intros id offset Hna Hnb; rewrite ots_phase0_cell_writes; apply ots_store_writes_other; assumption.
Qed.

Lemma ots_main_writes_other : forall kt id offset,
  id <> view_allocation vas -> id <> view_allocation vbs ->
  cell_writes id offset (ots_main_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid kt) = [].
Proof.
  intros kt id offset Hna Hnb; rewrite ots_main_cell_writes; apply ots_store_writes_other; assumption.
Qed.

Lemma ots_final_writes_other : forall id offset,
  id <> view_allocation vc ->
  cell_writes id offset (ots_final_events plan cfg context vc vd vas vbs dc dd das dbs bc bd bas bbs A_bytes B_bytes D_bytes rows kact tile tid) = [].
Proof.
  intros id offset Hnc; unfold ots_final_events; rewrite cell_writes_app, ots_tail_no_writes, ots_epilogue_writes_other by exact Hnc; reflexivity.
Qed.

Lemma ots_final_writes_outside : forall offset,
  (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
  cell_writes (view_allocation vc) offset (ots_final_events plan cfg context vc vd vas vbs dc dd das dbs bc bd bas bbs A_bytes B_bytes D_bytes rows kact tile tid) = [].
Proof.
  intros offset Hout; unfold ots_final_events; rewrite cell_writes_app, ots_tail_no_writes, ots_epilogue_writes_outside by exact Hout; reflexivity.
Qed.

End ThreadCells.
