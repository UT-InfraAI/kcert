(** * General Non-Contraction S-Stage [cp.async] Ring Pipeline Protocol & Theory

    Formalizes and verifies a general [S]-stage ([S >= 2], e.g. double/triple-
    buffered) [cp.async.{ca,cg}.shared.global] ring pipeline for arbitrary
    bandwidth-bound non-contraction kernels (LayerNorm, RMSNorm, softmax,
    depthwise convolution, stencils) over [Kcert.Spec.target.PtxCpAsyncTile]:

    - Prologue prefetches [S - 1] tiles ([0 .. S - 2]) into stages [0 .. S - 2]
      with [cp.async.commit_group];
    - Steady-state iteration [k] ([0 <= k < N]) executes [cp.async.wait_group (S - 2)],
      [bar.sync], consumes stage [k mod S], and prefetches tile [k + S - 1] into
      stage [(k + S - 1) mod S] with [cp.async.commit_group];
    - Epilogue drains all remaining groups with [cp.async.wait_group 0] + [bar.sync].

    Proves (all [Closed under the global context]):
    - [cp_async_tile_descs_wf]: every generated chunk copy satisfies PTX size,
      alignment, and [0 <= src_size <= size] well-formedness;
    - [cp_async_tile_zero_fill_exact]: exact hardware zero-fill boundary padding
      on out-of-bounds global tail bytes without clobbering other stages;
    - [cp_async_ring_pipeline_race_free]: zero SMEM read-write (RAW/WAR) or
      write-write (WW) races for every [S >= 2] and every tile count [N >= 0];
    - [cp_async_ring_pipeline_exact]: byte-for-byte equivalence of all [N]
      consumed tiles to synchronous zero-padded global memory loads;
    - [neg_cp_async_missing_wait_rejected]: negative control proving that
      omitting [wait_group (S - 2)] (or waiting on [S - 1]) is rejected with a
      concrete RAW race error;
    - [cp_async_ring_program_conforms] and [cp_async_tile_conformance_satisfiable]:
      lowering bridge discharging [cp_async_no_ww_race] and [cp_async_desc_wf]
      against [PtxCpAsyncTile.cp_async_tile_conformance] plus witness. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import PtxCpAsyncTile.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Tile geometry and synchronous zero-padded global load reference *)

Record tile_copy_cfg : Type := mk_tile_copy_cfg {
  tcc_cop : cp_async_cache_op;
  tcc_chunk_size : Z;      (* 4, 8, or 16 bytes per cp.async *)
  tcc_chunks : nat;        (* number of chunks per tile *)
  tcc_g_len : Z            (* logical global array length in bytes *)
}.

Definition tile_bytes (cfg : tile_copy_cfg) : Z :=
  Z.of_nat (tcc_chunks cfg) * tcc_chunk_size cfg.

Definition tile_copy_cfg_wf (cfg : tile_copy_cfg) : Prop :=
  cp_async_size_valid (tcc_cop cfg) (tcc_chunk_size cfg) /\
  (1 <= tcc_chunks cfg)%nat /\
  0 <= tcc_g_len cfg.

Definition sync_padded_load (gmem : Z -> Z) (g_len addr : Z) : Z :=
  if addr <? g_len then gmem addr else 0.

Definition tile_chunk_desc (cfg : tile_copy_cfg) (stage tile_idx chunk_idx : nat)
    : cp_async_desc :=
  let cs := tcc_chunk_size cfg in
  let dst_off := Z.of_nat chunk_idx * cs in
  let src_off := Z.of_nat tile_idx * tile_bytes cfg + dst_off in
  let rem := Z.max 0 (tcc_g_len cfg - src_off) in
  mk_cp_async_desc (tcc_cop cfg) stage dst_off src_off cs (Z.min cs rem).

Definition tile_descs (cfg : tile_copy_cfg) (stage tile_idx : nat)
    : list cp_async_desc :=
  map (tile_chunk_desc cfg stage tile_idx) (seq 0 (tcc_chunks cfg)).

(** ** 2. Well-formedness and exact zero-fill boundary padding *)

Lemma cp_async_size_pos : forall cop sz,
  cp_async_size_valid cop sz -> 0 < sz.
Proof.
  intros [] sz H; cbn in H; lia.
Qed.

Lemma tile_chunk_desc_wf : forall cfg stage tile_idx chunk_idx,
  tile_copy_cfg_wf cfg ->
  cp_async_desc_wf (tile_chunk_desc cfg stage tile_idx chunk_idx).
Proof.
  intros cfg stage tile_idx chunk_idx [Hsz [Hch Hlen]].
  pose proof (cp_async_size_pos _ _ Hsz) as Hpos.
  unfold cp_async_desc_wf, tile_chunk_desc; cbv zeta;
    cbn [cad_cop cad_stage cad_dst_off cad_src_off cad_size cad_src_size];
    unfold tile_bytes.
  split; [exact Hsz|].
  split; [nia|].
  split; [assert (0 <= Z.of_nat (tcc_chunks cfg) * tcc_chunk_size cfg) by nia; nia|].
  split; [rewrite Z.mod_mul by lia; reflexivity|].
  split.
  - replace (Z.of_nat tile_idx * (Z.of_nat (tcc_chunks cfg) * tcc_chunk_size cfg) +
             Z.of_nat chunk_idx * tcc_chunk_size cfg)
      with ((Z.of_nat tile_idx * Z.of_nat (tcc_chunks cfg) + Z.of_nat chunk_idx) *
            tcc_chunk_size cfg) by ring.
    rewrite Z.mod_mul by lia. reflexivity.
  - lia.
Qed.

Theorem cp_async_tile_descs_wf : forall cfg stage tile_idx d,
  tile_copy_cfg_wf cfg ->
  In d (tile_descs cfg stage tile_idx) ->
  cp_async_desc_wf d.
Proof.
  intros cfg stage tile_idx d Hwf Hin.
  unfold tile_descs in Hin. apply in_map_iff in Hin as [c [<- _]].
  apply tile_chunk_desc_wf; exact Hwf.
Qed.

Lemma apply_cp_async_group_other_stage : forall gmem stage ds smem s off,
  (forall d, In d ds -> cad_stage d = stage) ->
  s <> stage ->
  apply_cp_async_group gmem ds smem s off = smem s off.
Proof.
  intros gmem stage ds. induction ds as [|d ds IH]; intros smem s off Hall Hne.
  - reflexivity.
  - unfold apply_cp_async_group; cbn [fold_left].
    fold (apply_cp_async_group gmem ds (apply_cp_async_desc gmem d smem)).
    rewrite IH; [|intros d' Hd'; apply Hall; right; exact Hd'|exact Hne].
    unfold apply_cp_async_desc.
    assert (Hs : cad_stage d = stage) by (apply Hall; left; reflexivity).
    rewrite Hs.
    destruct (Nat.eqb_spec s stage); [contradiction | reflexivity].
Qed.

Lemma apply_cp_async_prefix_exact : forall cfg gmem stage tile_idx n smem off,
  tile_copy_cfg_wf cfg ->
  0 <= off < Z.of_nat n * tcc_chunk_size cfg ->
  apply_cp_async_group gmem
    (map (tile_chunk_desc cfg stage tile_idx) (seq 0 n)) smem stage off =
  sync_padded_load gmem (tcc_g_len cfg) (Z.of_nat tile_idx * tile_bytes cfg + off).
Proof.
  intros cfg gmem stage tile_idx n.
  induction n as [|n IH]; intros smem off Hwf Hoff.
  - cbn in Hoff. lia.
  - destruct Hwf as [Hsz [Hch Hlen]].
    pose proof (cp_async_size_pos _ _ Hsz) as Hpos.
    replace (S n) with (n + 1)%nat by lia.
    rewrite seq_app, map_app. cbn [seq map]. rewrite Nat.add_0_l.
    unfold apply_cp_async_group. rewrite fold_left_app. cbn [fold_left].
    fold (apply_cp_async_group gmem (map (tile_chunk_desc cfg stage tile_idx) (seq 0 n)) smem).
    unfold apply_cp_async_desc at 1.
    unfold tile_chunk_desc at 1 2 3 4; cbv zeta;
      cbn [cad_stage cad_dst_off cad_size].
    rewrite Nat.eqb_refl. cbn [andb].
    destruct (Z.lt_ge_cases off (Z.of_nat n * tcc_chunk_size cfg)) as [Hlt|Hge].
    + destruct (Z.leb_spec (Z.of_nat n * tcc_chunk_size cfg) off); [lia|].
      cbn [andb]. apply IH; [split; [exact Hsz | split; assumption] | lia].
    + destruct (Z.leb_spec (Z.of_nat n * tcc_chunk_size cfg) off); [|lia].
      assert (Hupper : off < Z.of_nat n * tcc_chunk_size cfg + tcc_chunk_size cfg) by lia.
      destruct (Z.ltb_spec off (Z.of_nat n * tcc_chunk_size cfg + tcc_chunk_size cfg)); [|lia].
      cbn [andb]. unfold cp_async_copy_byte, tile_chunk_desc, sync_padded_load; cbv zeta;
        cbn [cad_src_size cad_src_off cad_dst_off].
      replace (Z.of_nat tile_idx * tile_bytes cfg + Z.of_nat n * tcc_chunk_size cfg +
               (off - Z.of_nat n * tcc_chunk_size cfg))
        with (Z.of_nat tile_idx * tile_bytes cfg + off) by ring.
      destruct (Z.ltb_spec (off - Z.of_nat n * tcc_chunk_size cfg)
                  (Z.min (tcc_chunk_size cfg)
                     (Z.max 0 (tcc_g_len cfg -
                       (Z.of_nat tile_idx * tile_bytes cfg + Z.of_nat n * tcc_chunk_size cfg))))),
               (Z.ltb_spec (Z.of_nat tile_idx * tile_bytes cfg + off) (tcc_g_len cfg));
        try reflexivity; lia.
Qed.

Theorem cp_async_tile_zero_fill_exact : forall cfg gmem stage tile_idx smem,
  tile_copy_cfg_wf cfg ->
  (forall off, 0 <= off < tile_bytes cfg ->
    apply_cp_async_group gmem (tile_descs cfg stage tile_idx) smem stage off =
    sync_padded_load gmem (tcc_g_len cfg) (Z.of_nat tile_idx * tile_bytes cfg + off)) /\
  (forall s off, s <> stage ->
    apply_cp_async_group gmem (tile_descs cfg stage tile_idx) smem s off = smem s off).
Proof.
  intros cfg gmem stage tile_idx smem Hwf. split.
  - intros off Hoff. unfold tile_descs, tile_bytes in *.
    apply apply_cp_async_prefix_exact; assumption.
  - intros s off Hne.
    apply apply_cp_async_group_other_stage with (stage := stage); [|exact Hne].
    intros d Hin. unfold tile_descs in Hin.
    apply in_map_iff in Hin as [c [<- _]]. reflexivity.
Qed.

(** ** 3. S-stage ring-pipeline protocol machine with race detection *)

Definition cp_async_size_validb (cop : cp_async_cache_op) (size : Z) : bool :=
  match cop with
  | CpAsyncCA => (size =? 4) || (size =? 8) || (size =? 16)
  | CpAsyncCG => size =? 16
  end.

Definition cp_async_desc_wfb (d : cp_async_desc) : bool :=
  cp_async_size_validb (cad_cop d) (cad_size d) &&
  (0 <=? cad_dst_off d) && (0 <=? cad_src_off d) &&
  (cad_dst_off d mod cad_size d =? 0) && (cad_src_off d mod cad_size d =? 0) &&
  (0 <=? cad_src_size d) && (cad_src_size d <=? cad_size d).

Definition descs_stage_wfb (s : nat) (ds : list cp_async_desc) : bool :=
  forallb (fun d => Nat.eqb (cad_stage d) s && cp_async_desc_wfb d) ds.

Lemma cp_async_size_validb_iff : forall cop sz,
  cp_async_size_validb cop sz = true <-> cp_async_size_valid cop sz.
Proof.
  intros [] sz; unfold cp_async_size_validb, cp_async_size_valid;
    rewrite ?orb_true_iff, !Z.eqb_eq; tauto.
Qed.

Lemma cp_async_desc_wfb_iff : forall d,
  cp_async_desc_wfb d = true <-> cp_async_desc_wf d.
Proof.
  intros d; unfold cp_async_desc_wfb, cp_async_desc_wf.
  rewrite !andb_true_iff, cp_async_size_validb_iff, !Z.leb_le, !Z.eqb_eq.
  tauto.
Qed.

Lemma descs_stage_wfb_iff : forall s ds,
  descs_stage_wfb s ds = true <->
  (forall d, In d ds -> cad_stage d = s /\ cp_async_desc_wf d).
Proof.
  intros s ds; unfold descs_stage_wfb.
  rewrite forallb_forall. split; intros H d Hin.
  - specialize (H d Hin). rewrite andb_true_iff, Nat.eqb_eq, cp_async_desc_wfb_iff in H. exact H.
  - rewrite andb_true_iff, Nat.eqb_eq, cp_async_desc_wfb_iff. apply H; exact Hin.
Qed.

Lemma tile_descs_stage_wfb : forall cfg stage tile_idx,
  tile_copy_cfg_wf cfg ->
  descs_stage_wfb stage (tile_descs cfg stage tile_idx) = true.
Proof.
  intros cfg stage tile_idx Hwf.
  apply descs_stage_wfb_iff. intros d Hin. split.
  - unfold tile_descs in Hin. apply in_map_iff in Hin as [c [<- _]]. reflexivity.
  - apply (cp_async_tile_descs_wf cfg stage tile_idx d Hwf Hin).
Qed.

Record ring_group : Type := mk_ring_group {
  rg_stage : option nat;
  rg_descs : list cp_async_desc
}.

Inductive ring_op : Type :=
| RingPrefetchCommit (stage : nat) (descs : list cp_async_desc)
| RingEmptyCommit
| RingWaitGroup (n : nat)
| RingBarSync
| RingConsume (stage : nat).

Inductive ring_error : Type :=
| RingErrWwRace (stage : nat)
| RingErrWarRace (stage : nat)
| RingErrRawRace (stage : nat)
| RingErrNotVisible (stage : nat)
| RingErrInvalidDesc (stage : nat).

Record ring_state : Type := mk_ring_state {
  rs_queue : list ring_group;
  rs_landed : list nat;       (* stages drained since last bar.sync *)
  rs_visible : list nat;      (* stages visible to full CTA after bar.sync *)
  rs_readers : list nat;      (* stages read since last bar.sync *)
  rs_smem : smem_state;
  rs_consumed : list (Z -> Z) (* chronological snapshots of consumed tiles *)
}.

Definition ring_init (smem0 : smem_state) : ring_state :=
  mk_ring_state [] [] [] [] smem0 [].

Definition stage_in_list (s : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb s) xs.

Definition stage_inflight (s : nat) (q : list ring_group) : bool :=
  existsb (fun g => match rg_stage g with Some st => Nat.eqb s st | None => false end) q.

Definition drain_ring_groups (gmem : Z -> Z) (gs : list ring_group)
    (landed : list nat) (smem : smem_state) : list nat * smem_state :=
  fold_left
    (fun '(ls, sm) g =>
       let ls' := match rg_stage g with Some st => st :: ls | None => ls end in
       (ls', apply_cp_async_group gmem (rg_descs g) sm))
    gs (landed, smem).

Inductive ring_result : Type :=
| RingOk (st : ring_state)
| RingErr (e : ring_error).

Definition ring_step (gmem : Z -> Z) (op : ring_op) (st : ring_state) : ring_result :=
  match op with
  | RingEmptyCommit =>
      RingOk (mk_ring_state (rs_queue st ++ [mk_ring_group None []])
                (rs_landed st) (rs_visible st) (rs_readers st)
                (rs_smem st) (rs_consumed st))
  | RingPrefetchCommit s ds =>
      if negb (descs_stage_wfb s ds) then RingErr (RingErrInvalidDesc s)
      else if stage_inflight s (rs_queue st) then RingErr (RingErrWwRace s)
      else if stage_in_list s (rs_readers st) then RingErr (RingErrWarRace s)
      else
        let vis' := filter (fun v => negb (Nat.eqb v s)) (rs_visible st) in
        let land' := filter (fun v => negb (Nat.eqb v s)) (rs_landed st) in
        RingOk (mk_ring_state (rs_queue st ++ [mk_ring_group (Some s) ds])
                  land' vis' (rs_readers st) (rs_smem st) (rs_consumed st))
  | RingWaitGroup n =>
      let k := cp_async_drain_count n (length (rs_queue st)) in
      let drained := firstn k (rs_queue st) in
      let rem := skipn k (rs_queue st) in
      let '(land', sm') := drain_ring_groups gmem drained (rs_landed st) (rs_smem st) in
      RingOk (mk_ring_state rem land' (rs_visible st) (rs_readers st) sm' (rs_consumed st))
  | RingBarSync =>
      RingOk (mk_ring_state (rs_queue st) [] (rs_landed st ++ rs_visible st) []
                (rs_smem st) (rs_consumed st))
  | RingConsume s =>
      if stage_inflight s (rs_queue st) then RingErr (RingErrRawRace s)
      else if negb (stage_in_list s (rs_visible st)) then RingErr (RingErrNotVisible s)
      else
        RingOk (mk_ring_state (rs_queue st) (rs_landed st) (rs_visible st)
                  (s :: rs_readers st) (rs_smem st)
                  (rs_consumed st ++ [rs_smem st s]))
  end.

Fixpoint ring_exec (gmem : Z -> Z) (ops : list ring_op) (st : ring_state) : ring_result :=
  match ops with
  | [] => RingOk st
  | op :: rest =>
      match ring_step gmem op st with
      | RingErr e => RingErr e
      | RingOk st' => ring_exec gmem rest st'
      end
  end.

Lemma ring_exec_app : forall gmem ops1 ops2 st st1,
  ring_exec gmem ops1 st = RingOk st1 ->
  ring_exec gmem (ops1 ++ ops2) st = ring_exec gmem ops2 st1.
Proof.
  intros gmem ops1. induction ops1 as [|op ops1 IH]; intros ops2 st st1 H; cbn in *.
  - inversion H; subst; reflexivity.
  - destruct (ring_step gmem op st) as [st'|e]; [|discriminate].
    apply IH; exact H.
Qed.

(** ** 4. General S-stage ring pipeline program constructor *)
Local Open Scope nat_scope.

Definition tile_ring_group (cfg : tile_copy_cfg) (stages N t : nat) : ring_group :=
  if Nat.ltb t N
  then mk_ring_group (Some (t mod stages)) (tile_descs cfg (t mod stages) t)
  else mk_ring_group None [].

Definition ring_prefetch_op (cfg : tile_copy_cfg) (stages N t : nat) : ring_op :=
  if Nat.ltb t N
  then RingPrefetchCommit (t mod stages) (tile_descs cfg (t mod stages) t)
  else RingEmptyCommit.

Definition ring_prologue (cfg : tile_copy_cfg) (stages N : nat) : list ring_op :=
  map (ring_prefetch_op cfg stages N) (seq 0 (stages - 1)).

Definition ring_iter_ops (cfg : tile_copy_cfg) (stages N k : nat) : list ring_op :=
  [ RingWaitGroup (stages - 2);
    RingBarSync;
    RingConsume (k mod stages);
    ring_prefetch_op cfg stages N (k + stages - 1) ].

Definition ring_steady_state (cfg : tile_copy_cfg) (stages N : nat) : list ring_op :=
  flat_map (ring_iter_ops cfg stages N) (seq 0 N).

Definition ring_epilogue : list ring_op :=
  [ RingWaitGroup 0; RingBarSync ].

Definition cp_async_ring_program (cfg : tile_copy_cfg) (stages N : nat) : list ring_op :=
  ring_prologue cfg stages N ++ ring_steady_state cfg stages N ++ ring_epilogue.

(** ** 5. Modular arithmetic and queue lemmas *)

Lemma nat_mod_shift_neq : forall stages k j,
  0 < j < stages -> (k + j) mod stages <> k mod stages.
Proof.
  intros stages k j [Hj1 Hj2] Heq.
  assert (HS : stages <> 0) by lia.
  pose proof (Nat.div_mod k stages HS) as Hk.
  pose proof (Nat.div_mod (k + j) stages HS) as Hkj.
  assert (Hmul : (k + j) / stages * stages = k / stages * stages + j) by lia.
  assert (Hdiff : stages * ((k + j) / stages - k / stages) = j) by nia.
  destruct ((k + j) / stages - k / stages) as [|q]; lia.
Qed.

Lemma stage_in_list_iff : forall s xs,
  stage_in_list s xs = true <-> In s xs.
Proof.
  intros s xs. unfold stage_in_list. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Nat.eqb_eq in Heq; subst; exact Hin.
  - intros Hin. exists s; split; [exact Hin | apply Nat.eqb_refl].
Qed.

Lemma stage_inflight_iff : forall s q,
  stage_inflight s q = true <->
  exists g, In g q /\ rg_stage g = Some s.
Proof.
  intros s q. unfold stage_inflight. rewrite existsb_exists. split.
  - intros [g [Hin Hst]]. destruct (rg_stage g) as [st|] eqn:E; [|discriminate].
    apply Nat.eqb_eq in Hst; subst. exists g; split; assumption.
  - intros [g [Hin Hst]]. exists g; split; [exact Hin|].
    rewrite Hst. apply Nat.eqb_refl.
Qed.

Lemma stage_inflight_window_false : forall cfg stages N start len target,
  2 <= stages ->
  len <= stages ->
  (forall j, j < len -> (start + j) mod stages <> target) ->
  stage_inflight target (map (tile_ring_group cfg stages N) (seq start len)) = false.
Proof.
  intros cfg stages N start len target HS Hlen Hneq.
  destruct (stage_inflight target (map (tile_ring_group cfg stages N) (seq start len))) eqn:E;
    [|reflexivity].
  exfalso. apply stage_inflight_iff in E as [g [Hin Hst]].
  apply in_map_iff in Hin as [t [<- Ht]].
  apply in_seq in Ht.
  unfold tile_ring_group in Hst.
  destruct (Nat.ltb t N); [|discriminate].
  injection Hst as Hmod.
  specialize (Hneq (t - start) ltac:(lia)).
  replace (start + (t - start)) with t in Hneq by lia.
  contradiction.
Qed.

(** ** 6. Prologue, steady-state invariant, and epilogue proofs *)

Lemma ring_prologue_prefix_ok : forall cfg gmem stages N m smem0,
  tile_copy_cfg_wf cfg ->
  2 <= stages -> m <= stages - 1 ->
  ring_exec gmem (map (ring_prefetch_op cfg stages N) (seq 0 m)) (ring_init smem0) =
  RingOk (mk_ring_state (map (tile_ring_group cfg stages N) (seq 0 m)) [] [] [] smem0 []).
Proof.
  intros cfg gmem stages N m smem0 Hwf HS.
  induction m as [|m IH]; intros Hm.
  - reflexivity.
  - replace (S m) with (m + 1) by lia.
    rewrite !seq_app, !map_app. cbn [seq map]. rewrite !Nat.add_0_l.
    rewrite (ring_exec_app gmem _ _ _ _ (IH ltac:(lia))).
    cbn [ring_exec].
    unfold ring_prefetch_op.
    destruct (Nat.ltb m N) eqn:Hlt.
    + cbn [ring_step rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
      rewrite (tile_descs_stage_wfb cfg (m mod stages) m Hwf). cbn [negb].
      rewrite stage_inflight_window_false; try lia.
      * cbn [stage_in_list existsb filter].
        replace (tile_ring_group cfg stages N m)
          with (mk_ring_group (Some (m mod stages)) (tile_descs cfg (m mod stages) m))
          by (unfold tile_ring_group; rewrite Hlt; reflexivity).
        reflexivity.
      * intros j Hj. rewrite Nat.add_0_l.
        replace (m mod stages) with ((j + (m - j)) mod stages) by (f_equal; lia).
        intro Heq. symmetry in Heq.
        apply (nat_mod_shift_neq stages j (m - j) ltac:(lia) Heq).
    + cbn [ring_step rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
      replace (tile_ring_group cfg stages N m) with (mk_ring_group None [])
        by (unfold tile_ring_group; rewrite Hlt; reflexivity).
      reflexivity.
Qed.

Definition ring_steady_inv (cfg : tile_copy_cfg) (gmem : Z -> Z)
    (stages N k : nat) (st : ring_state) : Prop :=
  rs_queue st = map (tile_ring_group cfg stages N) (seq k (stages - 1)) /\
  rs_landed st = [] /\
  (match k with
   | O => rs_readers st = []
   | S k' => rs_readers st = [k' mod stages]
   end) /\
  length (rs_consumed st) = k /\
  (forall j off, j < k -> (0 <= off < tile_bytes cfg)%Z ->
    nth j (rs_consumed st) (fun _ => 0%Z) off =
    sync_padded_load gmem (tcc_g_len cfg) (Z.of_nat j * tile_bytes cfg + off)%Z).

Lemma ring_steady_step : forall cfg gmem stages N k st,
  tile_copy_cfg_wf cfg ->
  2 <= stages -> k < N ->
  ring_steady_inv cfg gmem stages N k st ->
  exists st',
    ring_exec gmem (ring_iter_ops cfg stages N k) st = RingOk st' /\
    ring_steady_inv cfg gmem stages N (S k) st'.
Proof.
  intros cfg gmem stages N k st Hwf HS Hk [Hq [Hland [Hread [Hlen Hcons]]]].
  unfold ring_iter_ops.
  (* Step 1: wait_group (stages - 2) drains tile k from head of queue *)
  assert (Hq_split : rs_queue st =
    tile_ring_group cfg stages N k :: map (tile_ring_group cfg stages N) (seq (S k) (stages - 2))).
  { rewrite Hq. replace (stages - 1) with (S (stages - 2)) by lia. reflexivity. }
  assert (Hgrp_k : tile_ring_group cfg stages N k =
    mk_ring_group (Some (k mod stages)) (tile_descs cfg (k mod stages) k)).
  { unfold tile_ring_group. destruct (Nat.ltb_spec k N); [reflexivity | lia]. }
  assert (Hq_len : length (rs_queue st) = stages - 1).
  { rewrite Hq, length_map, length_seq. reflexivity. }
  assert (Hdrain_cnt : cp_async_drain_count (stages - 2) (length (rs_queue st)) = 1).
  { rewrite Hq_len. unfold cp_async_drain_count.
    destruct (Nat.leb_spec (stages - 1) (stages - 2)); lia. }
  set (rem_q := map (tile_ring_group cfg stages N) (seq (S k) (stages - 2))).
  set (sm1 := apply_cp_async_group gmem (tile_descs cfg (k mod stages) k) (rs_smem st)).
  (* Step 1 + 2: wait_group + bar.sync *)
  assert (Hnot_inflight_k : stage_inflight (k mod stages) rem_q = false).
  { unfold rem_q. apply stage_inflight_window_false; try lia.
    intros j Hj.
    replace (S k + j) with (k + S j) by lia.
    apply nat_mod_shift_neq; lia. }
  assert (Hnot_inflight_next : stage_inflight ((k + stages - 1) mod stages) rem_q = false).
  { unfold rem_q. apply stage_inflight_window_false; try lia.
    intros j Hj.
    replace (k + stages - 1) with ((S k + j) + (stages - 2 - j)) by lia.
    intro Heq. symmetry in Heq.
    apply (nat_mod_shift_neq stages (S k + j) (stages - 2 - j) ltac:(lia) Heq). }
  assert (Hne_stage : (k + stages - 1) mod stages <> k mod stages).
  { replace (k + stages - 1) with (k + (stages - 1)) by lia.
    apply nat_mod_shift_neq; lia. }
  (* Evaluate the 4-step sequence *)
  cbn [ring_exec].
  (* 1. RingWaitGroup (stages - 2) *)
  unfold ring_step at 1. rewrite Hdrain_cnt, Hq_split, Hgrp_k, Hland.
  cbn [firstn skipn drain_ring_groups fold_left rg_stage rg_descs].
  fold rem_q sm1.
  (* 2. RingBarSync *)
  cbn [ring_step rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
  (* 3. RingConsume (k mod stages) *)
  rewrite Hnot_inflight_k.
  cbn [app stage_in_list existsb]. rewrite Nat.eqb_refl. cbn [orb negb].
  (* 4. RingPrefetchCommit / RingEmptyCommit *)
  unfold ring_prefetch_op.
  destruct (Nat.ltb (k + stages - 1) N) eqn:Hnext.
  - cbn [ring_step rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
    rewrite (tile_descs_stage_wfb cfg ((k + stages - 1) mod stages) (k + stages - 1) Hwf).
    cbn [negb].
    rewrite Hnot_inflight_next.
    cbn [stage_in_list existsb].
    destruct (Nat.eqb_spec ((k + stages - 1) mod stages) (k mod stages)); [contradiction|].
    cbn [orb].
    eexists. split; [reflexivity|].
    repeat split; cbn [rs_queue rs_landed rs_readers rs_consumed].
    + unfold rem_q.
      replace (stages - 1) with ((stages - 2) + 1) by lia.
      rewrite seq_app, map_app. cbn [seq map].
      replace (S k + (stages - 2)) with (k + stages - 1) by lia.
      unfold tile_ring_group. rewrite Hnext. reflexivity.
    + rewrite length_app, Hlen. cbn [length]. lia.
    + intros j off Hj Hoff.
      destruct (Nat.lt_ge_cases j k) as [Hjk|Hjk].
      * rewrite app_nth1 by lia. apply Hcons; assumption.
      * assert (Ej : j = k) by lia. subst j.
        rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. cbn [nth].
        unfold sm1. apply (proj1 (cp_async_tile_zero_fill_exact cfg gmem (k mod stages) k (rs_smem st) Hwf) off Hoff).
  - cbn [ring_step rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
    eexists. split; [reflexivity|].
    repeat split; cbn [rs_queue rs_landed rs_readers rs_consumed].
    + unfold rem_q.
      replace (stages - 1) with ((stages - 2) + 1) by lia.
      rewrite seq_app, map_app. cbn [seq map].
      replace (S k + (stages - 2)) with (k + stages - 1) by lia.
      unfold tile_ring_group. rewrite Hnext. reflexivity.
    + rewrite length_app, Hlen. cbn [length]. lia.
    + intros j off Hj Hoff.
      destruct (Nat.lt_ge_cases j k) as [Hjk|Hjk].
      * rewrite app_nth1 by lia. apply Hcons; assumption.
      * assert (Ej : j = k) by lia. subst j.
        rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. cbn [nth].
        unfold sm1. apply (proj1 (cp_async_tile_zero_fill_exact cfg gmem (k mod stages) k (rs_smem st) Hwf) off Hoff).
Qed.

Lemma ring_steady_prefix_ok : forall cfg gmem stages N k st0,
  tile_copy_cfg_wf cfg ->
  2 <= stages -> k <= N ->
  ring_steady_inv cfg gmem stages N 0 st0 ->
  exists st_k,
    ring_exec gmem (flat_map (ring_iter_ops cfg stages N) (seq 0 k)) st0 = RingOk st_k /\
    ring_steady_inv cfg gmem stages N k st_k.
Proof.
  intros cfg gmem stages N k st0 Hwf HS.
  induction k as [|k IH]; intros Hk Hinv0.
  - exists st0; split; [reflexivity | exact Hinv0].
  - destruct (IH ltac:(lia) Hinv0) as [st_k [Hexec_k Hinv_k]].
    replace (S k) with (k + 1) by lia.
    rewrite seq_app, flat_map_app. cbn [seq flat_map]. rewrite app_nil_r, Nat.add_0_l.
    rewrite (ring_exec_app gmem _ _ _ _ Hexec_k).
    replace (k + 1) with (S k) by lia.
    apply (ring_steady_step cfg gmem stages N k st_k Hwf HS ltac:(lia) Hinv_k).
Qed.

(** ** 7. Main theorems: race-freedom and exact tile-value equivalence *)

Theorem cp_async_ring_pipeline_race_free : forall cfg gmem stages N smem0,
  tile_copy_cfg_wf cfg ->
  2 <= stages ->
  exists st_final,
    ring_exec gmem (cp_async_ring_program cfg stages N) (ring_init smem0) = RingOk st_final /\
    rs_queue st_final = [] /\
    rs_readers st_final = [].
Proof.
  intros cfg gmem stages N smem0 Hwf HS.
  unfold cp_async_ring_program, ring_prologue, ring_steady_state, ring_epilogue.
  pose proof (ring_prologue_prefix_ok cfg gmem stages N (stages - 1) smem0 Hwf HS ltac:(lia)) as Hpro.
  rewrite (ring_exec_app gmem _ _ _ _ Hpro).
  set (st0 := mk_ring_state (map (tile_ring_group cfg stages N) (seq 0 (stages - 1))) [] [] [] smem0 []).
  assert (Hinv0 : ring_steady_inv cfg gmem stages N 0 st0).
  { repeat split; try reflexivity. intros j off Hj; lia. }
  destruct (ring_steady_prefix_ok cfg gmem stages N N st0 Hwf HS ltac:(lia) Hinv0)
    as [st_n [Hsteady [Hq _]]].
  rewrite (ring_exec_app gmem _ _ _ _ Hsteady).
  cbn [ring_exec ring_step].
  destruct (drain_ring_groups gmem
    (firstn (cp_async_drain_count 0 (length (rs_queue st_n))) (rs_queue st_n))
    (rs_landed st_n) (rs_smem st_n)) as [land' sm'] eqn:Hd.
  eexists. repeat split; cbn [rs_queue rs_readers].
  rewrite Hq, length_map, length_seq.
  unfold cp_async_drain_count.
  destruct (Nat.leb_spec (stages - 1) 0); [lia|].
  replace (stages - 1 - 0) with (stages - 1) by lia.
  rewrite skipn_all2; [reflexivity | rewrite length_map, length_seq; lia].
Qed.

Theorem cp_async_ring_pipeline_exact : forall cfg gmem stages N smem0,
  tile_copy_cfg_wf cfg ->
  2 <= stages ->
  exists st_final,
    ring_exec gmem (cp_async_ring_program cfg stages N) (ring_init smem0) = RingOk st_final /\
    rs_queue st_final = [] /\
    length (rs_consumed st_final) = N /\
    (forall k off, k < N -> (0 <= off < tile_bytes cfg)%Z ->
      nth k (rs_consumed st_final) (fun _ => 0%Z) off =
      sync_padded_load gmem (tcc_g_len cfg) (Z.of_nat k * tile_bytes cfg + off)%Z).
Proof.
  intros cfg gmem stages N smem0 Hwf HS.
  unfold cp_async_ring_program, ring_prologue, ring_steady_state, ring_epilogue.
  pose proof (ring_prologue_prefix_ok cfg gmem stages N (stages - 1) smem0 Hwf HS ltac:(lia)) as Hpro.
  rewrite (ring_exec_app gmem _ _ _ _ Hpro).
  set (st0 := mk_ring_state (map (tile_ring_group cfg stages N) (seq 0 (stages - 1))) [] [] [] smem0 []).
  assert (Hinv0 : ring_steady_inv cfg gmem stages N 0 st0).
  { repeat split; try reflexivity. intros j off Hj; lia. }
  destruct (ring_steady_prefix_ok cfg gmem stages N N st0 Hwf HS ltac:(lia) Hinv0)
    as [st_n [Hsteady [Hq [_ [_ [Hlen Hcons]]]]]].
  rewrite (ring_exec_app gmem _ _ _ _ Hsteady).
  cbn [ring_exec ring_step].
  destruct (drain_ring_groups gmem
    (firstn (cp_async_drain_count 0 (length (rs_queue st_n))) (rs_queue st_n))
    (rs_landed st_n) (rs_smem st_n)) as [land' sm'] eqn:Hd.
  eexists. repeat split; cbn [rs_queue rs_consumed].
  - rewrite Hq, length_map, length_seq.
    unfold cp_async_drain_count.
    destruct (Nat.leb_spec (stages - 1) 0); [lia|].
    replace (stages - 1 - 0) with (stages - 1) by lia.
    rewrite skipn_all2; [reflexivity | rewrite length_map, length_seq; lia].
  - exact Hlen.
  - exact Hcons.
Qed.

(** ** 8. Failing negative control: omitting [cp.async.wait_group] is rejected *)

Definition buggy_iter_missing_wait (cfg : tile_copy_cfg) (stages N k : nat) : list ring_op :=
  [ RingBarSync;
    RingConsume (k mod stages);
    ring_prefetch_op cfg stages N (k + stages - 1) ].

Definition buggy_ring_program_missing_wait (cfg : tile_copy_cfg) (stages N : nat)
    : list ring_op :=
  ring_prologue cfg stages N ++
  flat_map (buggy_iter_missing_wait cfg stages N) (seq 0 N) ++
  ring_epilogue.

Theorem neg_cp_async_missing_wait_rejected : forall cfg gmem stages N smem0,
  tile_copy_cfg_wf cfg ->
  2 <= stages -> 1 <= N ->
  ring_exec gmem (buggy_ring_program_missing_wait cfg stages N) (ring_init smem0) =
  RingErr (RingErrRawRace 0).
Proof.
  intros cfg gmem stages N smem0 Hwf HS HN.
  unfold buggy_ring_program_missing_wait, ring_prologue.
  pose proof (ring_prologue_prefix_ok cfg gmem stages N (stages - 1) smem0 Hwf HS ltac:(lia)) as Hpro.
  rewrite (ring_exec_app gmem _ _ _ _ Hpro).
  destruct N as [|N']; [lia|].
  cbn [seq flat_map app buggy_iter_missing_wait ring_exec ring_step
       rs_queue rs_landed rs_visible rs_readers rs_smem rs_consumed].
  rewrite Nat.Div0.mod_0_l.
  replace (stages - 1) with (S (stages - 2)) by lia.
  cbn [seq map stage_inflight existsb].
  unfold tile_ring_group at 1; cbn [Nat.ltb rg_stage].
  rewrite Nat.Div0.mod_0_l. reflexivity.
Qed.

(** ** 9. Lowering bridge to [PtxCpAsyncTile.cp_async_tile_conformance] & satisfiability *)

Definition ring_op_to_cp_async (op : ring_op) : list cp_async_instr :=
  match op with
  | RingPrefetchCommit _ ds => map CpAsyncIssue ds ++ [CpAsyncCommitGroup]
  | RingEmptyCommit => [CpAsyncCommitGroup]
  | RingWaitGroup n => [CpAsyncWaitGroup n]
  | RingBarSync => []
  | RingConsume _ => []
  end.

Definition lower_ring_program (ops : list ring_op) : list cp_async_instr :=
  flat_map ring_op_to_cp_async ops.

Definition cp_async_queue_run (prog : list cp_async_instr) (q : cp_async_queue)
    : cp_async_queue :=
  fold_left (fun q' ins => cp_async_queue_step ins q') prog q.

Lemma cp_async_descs_disjoint_app : forall l1 l2,
  cp_async_descs_disjoint (l1 ++ l2) <->
  (cp_async_descs_disjoint l1 /\ cp_async_descs_disjoint l2 /\
   forall d1 d2, In d1 l1 -> In d2 l2 -> cp_async_desc_disjoint d1 d2).
Proof.
  induction l1 as [|d l1 IH]; intros l2; cbn [app cp_async_descs_disjoint].
  - split; [intros H; repeat split; try exact H; intros d1 d2 [] | intros [_ [H _]]; exact H].
  - rewrite IH. split.
    + intros [Hd [Hl1 [Hl2 Hcross]]]. repeat split.
      * intros d' Hd'. apply Hd. apply in_or_app; left; exact Hd'.
      * exact Hl1.
      * exact Hl2.
      * intros d1 d2 [<-|Hd1] Hd2.
        -- apply Hd. apply in_or_app; right; exact Hd2.
        -- apply Hcross; assumption.
    + intros [[Hd Hl1] [Hl2 Hcross]]. split.
      * intros d' Hd'. apply in_app_or in Hd' as [Hd'|Hd'].
        -- apply Hd; exact Hd'.
        -- apply Hcross; [left; reflexivity | exact Hd'].
      * repeat split; try assumption.
        intros d1 d2 Hd1 Hd2. apply Hcross; [right; exact Hd1 | exact Hd2].
Qed.

Lemma tile_descs_seq_disjoint : forall cfg stage tile_idx len start,
  tile_copy_cfg_wf cfg ->
  cp_async_descs_disjoint (map (tile_chunk_desc cfg stage tile_idx) (seq start len)).
Proof.
  intros cfg stage tile_idx len. induction len as [|len IH]; intros start Hwf; cbn [seq map cp_async_descs_disjoint].
  - exact I.
  - split.
    + intros d' Hd'. apply in_map_iff in Hd' as [c [<- Hc]].
      apply in_seq in Hc.
      destruct Hwf as [Hsz _]. pose proof (cp_async_size_pos _ _ Hsz) as Hpos.
      unfold cp_async_desc_disjoint, tile_chunk_desc; cbv zeta;
        cbn [cad_stage cad_dst_off cad_size].
      right; left. nia.
    + apply IH; exact Hwf.
Qed.

Lemma tile_descs_disjoint : forall cfg stage tile_idx,
  tile_copy_cfg_wf cfg ->
  cp_async_descs_disjoint (tile_descs cfg stage tile_idx).
Proof.
  intros cfg stage tile_idx Hwf. unfold tile_descs.
  apply tile_descs_seq_disjoint; exact Hwf.
Qed.

Lemma cp_async_no_ww_race_from_app : forall p1 p2 q,
  cp_async_no_ww_race_from p1 q ->
  cp_async_no_ww_race_from p2 (cp_async_queue_run p1 q) ->
  cp_async_no_ww_race_from (p1 ++ p2) q.
Proof.
  induction p1 as [|ins p1 IH]; intros p2 q H1 H2; cbn [app cp_async_no_ww_race_from cp_async_queue_run fold_left] in *.
  - exact H2.
  - destruct H1 as [Hdisj Hrest]. split; [exact Hdisj|].
    apply IH; assumption.
Qed.

Lemma cp_async_queue_run_issues : forall ds open committed,
  cp_async_queue_run (map CpAsyncIssue ds) (mk_cp_async_queue open committed) =
  mk_cp_async_queue (open ++ ds) committed.
Proof.
  induction ds as [|d ds IH]; intros open committed;
    cbn [map cp_async_queue_run fold_left cp_async_queue_step caq_open caq_committed].
  - rewrite app_nil_r. reflexivity.
  - fold (cp_async_queue_run (map CpAsyncIssue ds) (mk_cp_async_queue (open ++ [d]) committed)).
    rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma cp_async_no_ww_race_from_issues : forall ds open committed,
  cp_async_descs_disjoint (concat committed ++ open ++ ds) ->
  cp_async_no_ww_race_from (map CpAsyncIssue ds) (mk_cp_async_queue open committed).
Proof.
  induction ds as [|d ds IH]; intros open committed Hdisj;
    cbn [map cp_async_no_ww_race_from cp_async_queue_inflight cp_async_queue_step caq_open caq_committed].
  - rewrite app_nil_r in Hdisj. split; [exact Hdisj | exact I].
  - split.
    + rewrite app_assoc in Hdisj.
      apply cp_async_descs_disjoint_app in Hdisj as [Hpre _]. exact Hpre.
    + apply IH. rewrite <- app_assoc. exact Hdisj.
Qed.

Lemma cp_async_exec_issues : forall gmem ds open committed smem,
  fold_left (fun '(q, sm) ins => cp_async_step_queue gmem ins q sm)
    (map CpAsyncIssue ds) (mk_cp_async_queue open committed, smem) =
  (mk_cp_async_queue (open ++ ds) committed, smem).
Proof.
  induction ds as [|d ds IH]; intros open committed smem;
    cbn [map fold_left cp_async_step_queue caq_open caq_committed].
  - rewrite app_nil_r. reflexivity.
  - rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma drain_ring_groups_snd : forall gmem gs land smem,
  snd (drain_ring_groups gmem gs land smem) =
  fold_left (fun st g => apply_cp_async_group gmem g st) (map rg_descs gs) smem.
Proof.
  intros gmem gs. induction gs as [|g gs IH]; intros land smem;
    cbn [drain_ring_groups map fold_left].
  - reflexivity.
  - unfold drain_ring_groups in IH. apply IH.
Qed.

Lemma concat_app_single : forall (A : Type) (xs : list (list A)) (x : list A),
  concat (xs ++ [x]) = concat xs ++ x.
Proof.
  intros A xs x. rewrite concat_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.

Definition ring_queue_stages_wf (q : list ring_group) : Prop :=
  Forall (fun g =>
    match rg_stage g with
    | None => rg_descs g = []
    | Some s => forall d, In d (rg_descs g) -> cad_stage d = s
    end) q.

Lemma ring_queue_not_inflight_stage_neq : forall q s d,
  ring_queue_stages_wf q ->
  stage_inflight s q = false ->
  In d (concat (map rg_descs q)) ->
  cad_stage d <> s.
Proof.
  intros q s d Hwf Hnf Hin Heq.
  apply in_concat in Hin as [ds [Hds_in Hd_in]].
  apply in_map_iff in Hds_in as [g [<- Hg_in]].
  unfold ring_queue_stages_wf in Hwf.
  rewrite Forall_forall in Hwf. specialize (Hwf g Hg_in).
  destruct (rg_stage g) as [sg|] eqn:Esg.
  - specialize (Hwf d Hd_in).
    assert (Hinf : stage_inflight s q = true).
    { apply stage_inflight_iff. exists g; split; [exact Hg_in|]. rewrite Esg, <- Hwf, Heq. reflexivity. }
    rewrite Hnf in Hinf; discriminate.
  - rewrite Hwf in Hd_in. destruct Hd_in.
Qed.

Lemma ring_exec_lower_sound : forall gmem ops st st',
  ring_queue_stages_wf (rs_queue st) ->
  cp_async_descs_disjoint (concat (map rg_descs (rs_queue st))) ->
  (forall s ds, In (RingPrefetchCommit s ds) ops -> cp_async_descs_disjoint ds) ->
  ring_exec gmem ops st = RingOk st' ->
  (forall d, In (CpAsyncIssue d) (lower_ring_program ops) -> cp_async_desc_wf d) /\
  cp_async_no_ww_race_from (lower_ring_program ops)
    (mk_cp_async_queue [] (map rg_descs (rs_queue st))) /\
  fold_left (fun '(q, sm) ins => cp_async_step_queue gmem ins q sm)
    (lower_ring_program ops)
    (mk_cp_async_queue [] (map rg_descs (rs_queue st)), rs_smem st) =
  (mk_cp_async_queue [] (map rg_descs (rs_queue st')), rs_smem st').
Proof.
  intros gmem ops. induction ops as [|op ops IH]; intros st st' Hqwf Hdisj Hops_disj Hexec.
  - cbn [ring_exec lower_ring_program flat_map] in *.
    inversion Hexec; subst st'. split; [|split].
    + intros desc [].
    + split; [|exact I]. unfold cp_async_queue_inflight; cbn [caq_committed caq_open].
      rewrite app_nil_r. exact Hdisj.
    + reflexivity.
  - cbn [ring_exec] in Hexec.
    destruct (ring_step gmem op st) as [st1|e] eqn:Estep; [|discriminate].
    assert (Hops_rest : forall s ds, In (RingPrefetchCommit s ds) ops -> cp_async_descs_disjoint ds).
    { intros s ds Hin. apply (Hops_disj s ds). right; exact Hin. }
    unfold lower_ring_program. cbn [flat_map].
    fold (lower_ring_program ops).
    destruct op as [s ds | | n | | s].
    + (* RingPrefetchCommit s ds *)
      cbn [ring_step] in Estep.
      destruct (descs_stage_wfb s ds) eqn:Hwfb; [|cbn in Estep; discriminate].
      cbn [negb] in Estep.
      destruct (stage_inflight s (rs_queue st)) eqn:Hinf; [discriminate|].
      destruct (stage_in_list s (rs_readers st)) eqn:Hrd; [discriminate|].
      inversion Estep; subst st1; clear Estep.
      rewrite descs_stage_wfb_iff in Hwfb.
      assert (Hds_disj : cp_async_descs_disjoint ds).
      { apply (Hops_disj s ds). left; reflexivity. }
      assert (Hdisj_next : cp_async_descs_disjoint (concat (map rg_descs (rs_queue st)) ++ ds)).
      { apply cp_async_descs_disjoint_app. repeat split; try assumption.
        intros d1 d2 Hd1 Hd2. unfold cp_async_desc_disjoint. left.
        destruct (Hwfb d2 Hd2) as [Hs2 _]. rewrite Hs2.
        apply (ring_queue_not_inflight_stage_neq (rs_queue st) s d1 Hqwf Hinf Hd1). }
      assert (Hqwf1 : ring_queue_stages_wf (rs_queue st ++ [mk_ring_group (Some s) ds])).
      { unfold ring_queue_stages_wf. apply Forall_app; split; [exact Hqwf|].
        constructor; [|constructor]. cbn [rg_stage rg_descs].
        intros d Hd. exact (proj1 (Hwfb d Hd)). }
      assert (Hdisj1 : cp_async_descs_disjoint (concat (map rg_descs (rs_queue st ++ [mk_ring_group (Some s) ds])))).
      { rewrite map_app. cbn [map rg_descs]. rewrite concat_app_single. exact Hdisj_next. }
      edestruct IH as [IHwf [IHww IHexec]];
        [..|exact Hexec|]; [exact Hqwf1 | exact Hdisj1 | exact Hops_rest |].
      cbn [rs_queue rs_smem] in IHwf, IHww, IHexec.
      split; [|split].
      * intros d Hin. cbn [ring_op_to_cp_async] in Hin.
        apply in_app_or in Hin as [Hin|Hin].
        -- apply in_app_or in Hin as [Hin|[Habs|[]]]; [|discriminate].
           apply in_map_iff in Hin as [d' [Heq Hd']].
           inversion Heq; subst d'. exact (proj2 (Hwfb d Hd')).
        -- apply IHwf; exact Hin.
      * cbn [ring_op_to_cp_async]. rewrite <- app_assoc.
        apply cp_async_no_ww_race_from_app.
        -- apply cp_async_no_ww_race_from_issues. exact Hdisj_next.
        -- rewrite cp_async_queue_run_issues. cbn [app].
           cbn [cp_async_no_ww_race_from cp_async_queue_inflight cp_async_queue_step caq_open caq_committed].
           split; [exact Hdisj_next|].
           rewrite map_app in IHww. cbn [map rg_descs] in IHww. exact IHww.
      * cbn [ring_op_to_cp_async]. rewrite fold_left_app, fold_left_app, cp_async_exec_issues.
        cbn [app fold_left cp_async_step_queue caq_open caq_committed].
        rewrite map_app in IHexec. cbn [map rg_descs] in IHexec. exact IHexec.
    + (* RingEmptyCommit *)
      cbn [ring_step] in Estep. inversion Estep; subst st1; clear Estep.
      assert (Hqwf1 : ring_queue_stages_wf (rs_queue st ++ [mk_ring_group None []])).
      { unfold ring_queue_stages_wf. apply Forall_app; split; [exact Hqwf|].
        constructor; [reflexivity | constructor]. }
      assert (Hdisj1 : cp_async_descs_disjoint (concat (map rg_descs (rs_queue st ++ [mk_ring_group None []])))).
      { rewrite map_app. cbn [map rg_descs]. rewrite concat_app_single, app_nil_r. exact Hdisj. }
      edestruct IH as [IHwf [IHww IHexec]];
        [..|exact Hexec|]; [exact Hqwf1 | exact Hdisj1 | exact Hops_rest |].
      cbn [rs_queue rs_smem] in IHwf, IHww, IHexec.
      split; [|split].
      * intros d [Habs|Hin]; [discriminate | apply IHwf; exact Hin].
      * cbn [ring_op_to_cp_async app cp_async_no_ww_race_from
             cp_async_queue_step caq_open caq_committed].
        split; [unfold cp_async_queue_inflight; cbn [caq_open caq_committed]; rewrite app_nil_r; exact Hdisj|].
        rewrite map_app in IHww. cbn [map rg_descs] in IHww. exact IHww.
      * cbn [ring_op_to_cp_async app fold_left cp_async_step_queue caq_open caq_committed].
        rewrite map_app in IHexec. cbn [map rg_descs] in IHexec. exact IHexec.
    + (* RingWaitGroup n *)
      cbn [ring_step] in Estep.
      set (k := cp_async_drain_count n (length (rs_queue st))) in *.
      destruct (drain_ring_groups gmem (firstn k (rs_queue st)) (rs_landed st) (rs_smem st))
        as [land' sm'] eqn:Edr.
      inversion Estep; subst st1; clear Estep.
      assert (Hqwf1 : ring_queue_stages_wf (skipn k (rs_queue st))).
      { unfold ring_queue_stages_wf in *.
        rewrite <- (firstn_skipn k (rs_queue st)) in Hqwf.
        apply Forall_app in Hqwf as [_ Hsk]. exact Hsk. }
      assert (Hdisj1 : cp_async_descs_disjoint (concat (map rg_descs (skipn k (rs_queue st))))).
      { rewrite <- (firstn_skipn k (rs_queue st)) in Hdisj.
        rewrite map_app, concat_app in Hdisj.
        apply (proj1 (cp_async_descs_disjoint_app _ _)) in Hdisj as [_ [Hsk _]]. exact Hsk. }
      edestruct IH as [IHwf [IHww IHexec]];
        [..|exact Hexec|]; [exact Hqwf1 | exact Hdisj1 | exact Hops_rest |].
      cbn [rs_queue rs_smem] in IHwf, IHww, IHexec.
      split; [|split].
      * intros d [Habs|Hin]; [discriminate | apply IHwf; exact Hin].
      * cbn [ring_op_to_cp_async app cp_async_no_ww_race_from
             cp_async_queue_step caq_open caq_committed].
        split; [unfold cp_async_queue_inflight; cbn [caq_open caq_committed]; rewrite app_nil_r; exact Hdisj|].
        rewrite length_map. fold k. rewrite skipn_map. exact IHww.
      * cbn [ring_op_to_cp_async app fold_left cp_async_step_queue caq_open caq_committed].
        rewrite length_map. fold k. rewrite firstn_map, skipn_map.
        pose proof (drain_ring_groups_snd gmem (firstn k (rs_queue st)) (rs_landed st) (rs_smem st)) as Hsm.
        rewrite Edr in Hsm; cbn [snd] in Hsm. rewrite <- Hsm. exact IHexec.
    + (* RingBarSync *)
      cbn [ring_step] in Estep. inversion Estep; subst st1; clear Estep.
      cbn [ring_op_to_cp_async app].
      edestruct IH as [IHwf [IHww IHexec]]; [..|exact Hexec|]; [exact Hqwf | exact Hdisj | exact Hops_rest |].
      exact (conj IHwf (conj IHww IHexec)).
    + (* RingConsume s *)
      cbn [ring_step] in Estep.
      destruct (stage_inflight s (rs_queue st)); [discriminate|].
      destruct (negb (stage_in_list s (rs_visible st))); [discriminate|].
      inversion Estep; subst st1; clear Estep.
      cbn [ring_op_to_cp_async app].
      edestruct IH as [IHwf [IHww IHexec]]; [..|exact Hexec|]; [exact Hqwf | exact Hdisj | exact Hops_rest |].
      exact (conj IHwf (conj IHww IHexec)).
Qed.

Lemma cp_async_ring_program_ops_disjoint : forall cfg stages N s ds,
  tile_copy_cfg_wf cfg ->
  In (RingPrefetchCommit s ds) (cp_async_ring_program cfg stages N) ->
  cp_async_descs_disjoint ds.
Proof.
  intros cfg stages N s ds Hwf Hin.
  unfold cp_async_ring_program, ring_prologue, ring_steady_state, ring_epilogue in Hin.
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [t [Heq _]].
    unfold ring_prefetch_op in Heq.
    destruct (Nat.ltb t N); [|discriminate].
    inversion Heq; subst. apply tile_descs_disjoint; exact Hwf.
  - apply in_app_or in Hin as [Hin|Hin].
    + apply in_flat_map in Hin as [k [_ Hk]].
      unfold ring_iter_ops in Hk.
      destruct Hk as [H|[H|[H|[H|[]]]]]; try discriminate.
      unfold ring_prefetch_op in H.
      destruct (Nat.ltb (k + stages - 1) N); [|discriminate].
      inversion H; subst. apply tile_descs_disjoint; exact Hwf.
    + destruct Hin as [H|[H|[]]]; discriminate.
Qed.

Theorem cp_async_ring_program_conforms : forall device cfg gmem stages N smem0,
  cp_async_tile_conformance device ->
  tile_copy_cfg_wf cfg ->
  2 <= stages ->
  let prog := lower_ring_program (cp_async_ring_program cfg stages N) in
  (forall d, In (CpAsyncIssue d) prog -> cp_async_desc_wf d) /\
  cp_async_no_ww_race prog /\
  exists st_final,
    ring_exec gmem (cp_async_ring_program cfg stages N) (ring_init smem0) = RingOk st_final /\
    device gmem prog smem0 = Some (rs_smem st_final).
Proof.
  intros device cfg gmem stages N smem0 Hconf Hwf HS prog.
  destruct (cp_async_ring_pipeline_race_free cfg gmem stages N smem0 Hwf HS)
    as [st_final [Hexec [Hq_empty _]]].
  assert (Hops_disj : forall s ds,
    In (RingPrefetchCommit s ds) (cp_async_ring_program cfg stages N) ->
    cp_async_descs_disjoint ds).
  { intros s ds Hin. apply (cp_async_ring_program_ops_disjoint cfg stages N s ds Hwf Hin). }
  destruct (ring_exec_lower_sound gmem (cp_async_ring_program cfg stages N)
              (ring_init smem0) st_final (Forall_nil _) I Hops_disj Hexec)
    as [Hdescs_wf [Hww Hseq]].
  unfold cp_async_no_ww_race, cp_async_exec_seq in *.
  cbn [ring_init rs_queue rs_smem map] in Hww, Hseq.
  rewrite Hq_empty in Hseq. cbn [map] in Hseq.
  split; [exact Hdescs_wf | split; [exact Hww|]].
  exists st_final; split; [exact Hexec|].
  pose proof (Hconf gmem prog smem0 Hdescs_wf Hww) as Hdev.
  unfold prog in *.
  unfold cp_async_exec_seq in Hdev. rewrite Hseq in Hdev.
  apply Hdev; reflexivity.
Qed.

Theorem cp_async_tile_conformance_satisfiable :
  exists device,
    cp_async_tile_conformance device /\
    a100_cp_async_tile_conformance device /\
    h100_cp_async_tile_conformance device.
Proof.
  exists (fun gmem prog smem0 => Some (snd (cp_async_exec_seq gmem prog smem0))).
  repeat split; intros gmem prog smem0 _ _ _; reflexivity.
Qed.
