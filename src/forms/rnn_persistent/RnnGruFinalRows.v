(** GRU device loads and their serial recurrence coordinates. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnPrologue2
  RnnPrologue3 RnnPrologue4 RnnSeg1 RnnSeg2 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread RnnFootPairs RnnPhasePlan
  RnnLinkBody RnnLinkCell RnnValue RnnValueIndex RnnFinalCells RnnFinalWords1.
From Kcert.Forms.rnn_persistent Require Import RnnGruLink RnnGruSeg4 RnnGruPhaseThread RnnGruPhasePlan RnnGruFinalWords.
Import ListNotations.
Open Scope Z_scope.

Lemma bound_of : forall i a b, 0 <= z i < z a * z b -> (i < a * b)%nat.
Proof. intros i a b Hr; apply Nat2Z.inj_lt; rewrite Nat2Z.inj_mul; unfold z in Hr; lia. Qed.
Lemma z_to_nat : forall x, 0 <= x -> x = z (Z.to_nat x).
Proof. intros x Hx; unfold z; rewrite Z2Nat.id; [reflexivity|exact Hx]. Qed.

Section Values.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru : rd_lstm dims=false.
Let G3:r_gates dims=3%nat. Proof. unfold r_gates;rewrite Gru;reflexivity. Qed.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (z (r_gates dims) * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Variable threads : list barrier_thread.
Variable M : byte_memory.
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Local Notation bN th := (block_of_thread th).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Local Notation hw := (config_hardware cfg).
Local Notation thr := (rnn_thread dims dirs G settings M env desc ext dom base valloc).
Hypothesis Pool : forall i th, nth_error threads i = Some th -> thr th.
Hypothesis Cover : forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
  exists i th, nth_error threads i = Some th /\ blk_of th = b /\ tid_of th = t.
Variable sd : RnnStep.rnn_dims.
Hypothesis Lay : rnn_layout_for 3 dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Hypothesis Link : gru_linkb dims cell=true.
Hypothesis Checks : gru_body_checks dims = true.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Variable ga : nat -> nat.
Hypothesis GA : forall i th k, nth_error threads i = Some th -> In k global_ids -> view_allocation (desc th k) = ga k.
Variable M0 : byte_memory.
Hypothesis OkM : gru_memory_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_out) M0 G M.

Local Notation tf p b := (tf dims G settings threads M desc dom base p b).
Local Notation tf1' b := (tf1 dims G settings threads M desc dom base b).
Local Notation hW := (h_w hw sd cell w bias gx h0w c0w G).
Local Notation cW := (c_w hw sd cell w bias gx h0w c0w G).
Local Notation partW := (part_w hw sd cell w bias gx h0w c0w G).
Local Notation dd th := (Z.to_nat (v_d dims (blk_of th))).
Local Notation TidOf R := (rt_tid _ _ _ _ _ _ _ _ _ _ _ _ R).
Local Notation BlkOf R := (rt_blk _ _ _ _ _ _ _ _ _ _ _ _ R).
Local Notation ldT th := (ld_of cfg (desc th) M (tf1' (bN th))).

Lemma Gates : rn_gates sd = 3%nat.
Proof. exact (ly_gates _ _ Lay). Qed.
Lemma h_valid : forall d b k, word_valid (hW d b k).
Proof. intros; exact (proj1 (gru_run_valid hw dims sd cell Link Checks Gates w bias gx h0w c0w (fun i=>proj2 (proj2 (Valid i))) G d b k)). Qed.
Lemma c_valid : forall d b k, word_valid (cW d b k).
Proof. intros; exact (proj2 (gru_run_valid hw dims sd cell Link Checks Gates w bias gx h0w c0w (fun i=>proj2 (proj2 (Valid i))) G d b k)). Qed.
Lemma part_valid : forall d n b q, word_valid (partW d n b q).
Proof. intros; unfold part_w; apply fold_fma_valid; unfold word_valid; lia. Qed.

Lemma d_of : forall th, thr th -> v_d dims (blk_of th) = z (dd th) /\ (dd th < dirs)%nat /\ (dd th < 2)%nat.
Proof.
  intros th R; destruct (blk_split dims Ok dirs Dirs _ _ (TidOf R) (BlkOf R)) as [_ [Dd _]].
  split; [apply z_to_nat; lia|unfold z in Dd; lia].
Qed.
Lemma blk_N : forall th th', thr th -> thr th' -> bN th' = bN th -> blk_of th' = blk_of th.
Proof.
  intros th th' R R' E; rewrite (rt_block _ _ _ _ _ _ _ _ _ _ _ th R), (rt_block _ _ _ _ _ _ _ _ _ _ _ th' R') in E.
  pose proof (BlkOf R); pose proof (BlkOf R'); lia.
Qed.
Lemma nw_eq : (rn_dirs sd * rn_rows sd * rn_hidden sd = dirs * (r_gates dims * rd_hidden dims * rd_hidden dims))%nat.
Proof. unfold rn_rows; rewrite SdDirs, Gates, (ly_hidden _ _ Lay), G3; ring. Qed.
Lemma nb_eq : (rn_dirs sd * rn_rows sd = dirs * (r_gates dims * rd_hidden dims))%nat.
Proof. unfold rn_rows; rewrite SdDirs, Gates, (ly_hidden _ _ Lay), G3; ring. Qed.
Lemma ngx_eq : (rn_steps sd * rn_batch sd * rn_dirs sd * rn_rows sd = rd_steps dims * rd_gx_t dims)%nat.
Proof.
  unfold rn_rows; rewrite (ly_gx_t _ _ Lay), (ly_gx_b _ _ Lay), Gates, (ly_hidden _ _ Lay), (ly_steps _ _ Lay), (ly_batch _ _ Lay); ring.
Qed.
Lemma ks_eq : rn_ks sd = r_ks dims.
Proof. unfold rn_ks, r_ks; rewrite (ly_hidden _ _ Lay), (ly_slices _ _ Lay); reflexivity. Qed.

(** ** Block phase 0: the words read from [M] *)
Lemma L_w : forall i th F k, nth_error threads i = Some th -> v_dot dims (tid_of th) = true -> (k < r_ks dims)%nat ->
  bword (v_w dims (tid_of th) (blk_of th) (ld_of cfg (desc th) M F) k) =
  w (rn_w_index sd (dd th) (Z.to_nat (v_row dims (tid_of th) (blk_of th))) (Z.to_nat (v_q dims (tid_of th)) * r_ks dims + k)).
Proof.
  intros i th F k Found Dot Hk; pose proof (Pool i th Found) as R.
  destruct (d_of th R) as [Ed [Ld L2]]; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  pose proof (z_to_nat _ (row_nonneg dims Ok dirs Dirs _ Blk _ Tid Dot)) as En.
  destruct (dot_split_geometry dims Ok dirs Dirs _ _ Tid Blk Dot) as [_ [_ [_ Q]]].
  pose proof (z_to_nat (v_q dims (tid_of th)) ltac:(lia)) as Eq.
  pose proof (idx_w_general 3 dims sd Lay (tid_of th) (blk_of th) G HG (dd th) Ed L2 G3 0 0 0 _ _ k En Eq) as Ix.
  pose proof (range_w dims Ok (tid_of th) (blk_of th) dirs Tid Blk Dirs k Hk) as Rg.
  unfold v_w; rewrite Dot; unfold v_wl; cbn [ld_of]; rewrite bword_flat.
  pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R id_whh (v_wbase dims (tid_of th) (blk_of th) + z k) ltac:(cbn; tauto)
    ltac:(lia)) as Rd.
  apply readable_word in Rd; rewrite Ix in Rd, Rg |- *; rewrite (GA i th id_whh Found ltac:(cbn; tauto)) in Rd |- *.
  apply (proj1 (gru_input_word hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 Valid G M OkM _)); [|exact Rd].
  rewrite nw_eq; apply bound_of; exact Rg.
Qed.

Lemma gate_coords : forall th, thr th -> v_pa dims (tid_of th) = true ->
  v_ag dims (tid_of th) = z (Z.to_nat (v_ag dims (tid_of th))) /\ v_ab dims (tid_of th) = z (Z.to_nat (v_ab dims (tid_of th))) /\
  v_aj dims (tid_of th) (blk_of th) = z (Z.to_nat (v_aj dims (tid_of th) (blk_of th))) /\
  (Z.to_nat (v_ag dims (tid_of th)) < r_gates dims)%nat /\ (Z.to_nat (v_ab dims (tid_of th)) < rd_batch dims)%nat /\
  (Z.to_nat (v_aj dims (tid_of th) (blk_of th)) < rd_hidden dims)%nat.
Proof.
  intros th R Pa; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  destruct (pa_split_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pa) as [Ag [Au Ab]].
  destruct (j0_range dims Ok dirs Dirs _ _ Tid Blk) as [J0 J1].
  assert (Aj : 0 <= v_aj dims (tid_of th) (blk_of th) < H) by (unfold v_aj; lia).
  split; [apply z_to_nat; lia|split; [apply z_to_nat; lia|split; [apply z_to_nat; lia|]]].
  unfold z in *; lia.
Qed.

Lemma L_bias : forall i th F, nth_error threads i = Some th -> v_pa dims (tid_of th) = true ->
  w_bias dims G cfg (launch th) (desc th) M F =
  bias (rn_bias_index sd (dd th) (Z.to_nat (v_ag dims (tid_of th)) * rd_hidden dims + Z.to_nat (v_aj dims (tid_of th) (blk_of th)))).
Proof.
  intros i th F Found Pa; pose proof (Pool i th Found) as R.
  destruct (d_of th R) as [Ed [Ld L2]]; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  destruct (gate_coords th R Pa) as [Eag [Eab [Ej _]]].
  pose proof (idx_bias_general 3 dims sd Lay (tid_of th) (blk_of th) G HG (dd th) Ed L2 G3 _ 0 _ Eag Ej) as Ix.
  pose proof (range_b dims Ok (tid_of th) (blk_of th) dirs Tid Blk Dirs Pa) as Rg.
  unfold w_bias, id_abias; rewrite seg_kid_pro by lia; cbn [single_value]; unfold v_abias, v_blb; rewrite Pa; cbn [ld_of].
  rewrite bword_flat.
  pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R id_bhh (v_bidx dims (tid_of th) (blk_of th)) ltac:(cbn; tauto)
    ltac:(lia)) as Rd.
  apply readable_word in Rd; rewrite Ix in Rd, Rg |- *; rewrite (GA i th id_bhh Found ltac:(cbn; tauto)) in Rd |- *.
  apply (proj1 (proj2 (gru_input_word hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 Valid G M OkM _))); [|exact Rd].
  rewrite nb_eq; apply bound_of; exact Rg.
Qed.

Lemma L_gx : forall i th F, nth_error threads i = Some th -> v_pa dims (tid_of th) = true ->
  w_gx dims G cfg (launch th) (desc th) M F =
  gx (rn_gx_index sd (rn_time sd (dd th) G) (Z.to_nat (v_ab dims (tid_of th))) (dd th)
    (Z.to_nat (v_ag dims (tid_of th)) * rd_hidden dims + Z.to_nat (v_aj dims (tid_of th) (blk_of th)))).
Proof.
  intros i th F Found Pa; pose proof (Pool i th Found) as R.
  destruct (d_of th R) as [Ed [Ld L2]]; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  destruct (gate_coords th R Pa) as [Eag [Eab [Ej _]]].
  pose proof (idx_gx_general 3 dims sd Lay (tid_of th) (blk_of th) G HG (dd th) Ed L2 G3 _ _ _ Eag Eab Ej) as Ix.
  pose proof (range_gx_geometry dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pa) as Rg.
  unfold w_gx, s_agx, s_gld; rewrite Pa; cbn [ld_of]; rewrite bword_flat.
  pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R id_gx (v_gidx dims (tid_of th) (blk_of th) G) ltac:(cbn; tauto)
    ltac:(lia)) as Rd.
  apply readable_word in Rd; rewrite Ix in Rd, Rg |- *; rewrite (GA i th id_gx Found ltac:(cbn; tauto)) in Rd |- *.
  apply (proj2 (proj2 (gru_input_word hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 Valid G M OkM _))); [|exact Rd].
  rewrite ngx_eq; apply bound_of; exact Rg.
Qed.

Lemma cell_coords : forall th, thr th -> v_pb dims (tid_of th) = true ->
  v_bb dims (tid_of th) = z (Z.to_nat (v_bb dims (tid_of th))) /\
  v_bj dims (tid_of th) (blk_of th) = z (Z.to_nat (v_bj dims (tid_of th) (blk_of th))) /\
  (Z.to_nat (v_bb dims (tid_of th)) < rd_batch dims)%nat /\ (Z.to_nat (v_bj dims (tid_of th) (blk_of th)) < rd_hidden dims)%nat.
Proof.
  intros th R Pb; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  destruct (pb_split dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as [_ [Bu Bb]].
  destruct (j0_range dims Ok dirs Dirs _ _ Tid Blk) as [J0 J1].
  assert (Bj : 0 <= v_bj dims (tid_of th) (blk_of th) < H) by (unfold v_bj; lia).
  split; [apply z_to_nat; lia|split; [apply z_to_nat; lia|]]; unfold z in *; lia.
Qed.

Lemma L_hv : forall i th F r l, nth_error threads i = Some th -> v_ok dims (tid_of th) r = true -> (r < r_rounds dims)%nat ->
  (l < 4)%nat ->
  bword (s_hv dims (tid_of th) (blk_of th) G (ld_of cfg (desc th) M F) r l) =
  hW (dd th) (Z.to_nat (v_hb dims (tid_of th) r)) (Z.to_nat (v_hk dims (tid_of th) r) + l)%nat.
Proof.
  intros i th F r l Found Okr Hr Hl; pose proof (Pool i th Found) as R.
  destruct (d_of th R) as [Ed [Ld L2]]; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  destruct (hk_range dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl) as [Hk Hb].
  assert (Ehb : v_hb dims (tid_of th) r = z (Z.to_nat (v_hb dims (tid_of th) r))) by (apply z_to_nat; lia).
  assert (Hk0 : 0 <= v_hk dims (tid_of th) r).
  { unfold v_hk, v_hm; pose proof (c_h4 dims Ok _ _ Tid (blk_two dims _ dirs Blk Dirs)) as C4.
    pose proof (Z.mod_pos_bound (v_e dims (tid_of th) r) (z (rd_hidden dims / 4)) ltac:(lia)); lia. }
  assert (Ehk : v_hk dims (tid_of th) r = z (Z.to_nat (v_hk dims (tid_of th) r))) by (apply z_to_nat; exact Hk0).
  unfold s_hv; rewrite Okr; unfold s_lv; rewrite first_eq; unfold h_w.
  destruct (Nat.eqb G 0) eqn:G0; cbn [ld_of]; rewrite bword_flat;
  (apply (gru_previous_word hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 Valid dims Link Checks Gates G M _ _ _ _ OkM);
    [rewrite SdDirs; exact Ld|rewrite (ly_batch _ _ Lay); unfold z in Hb; lia
    |rewrite (ly_hidden _ _ Lay); rewrite Ehk in Hk; unfold z in Hk; lia|]);
  rewrite hprev_source_eq, G0; cbn [fst snd].
  - pose proof (idx_h0_general 3 dims sd Lay (tid_of th) (blk_of th) G HG (dd th) Ed L2 G3 0 0 0 r l _ _ Ehb Ehk) as Ix.
    pose proof (range_h0i dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl) as Rg.
    pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R id_h0 (v_h0i dims (tid_of th) (blk_of th) r l) ltac:(cbn; tauto)
      ltac:(lia)) as Rd.
    apply readable_word in Rd; rewrite Ix in Rd |- *; rewrite (GA i th id_h0 Found ltac:(cbn; tauto)) in Rd |- *; exact Rd.
  - assert (First : v_first G = false) by (rewrite first_eq; exact G0).
    apply Nat.eqb_neq in G0.
    pose proof (idx_hout_general 3 dims sd Lay Ok (tid_of th) (blk_of th) G HG (dd th) Ed L2 G3 0 0 0 r l _ _ ltac:(lia) Ehb Ehk) as Ix.
    pose proof (rt_out _ _ _ _ _ _ _ _ _ _ _ th R r l Hr Hl Okr First) as Rd.
    apply readable_word in Rd; rewrite Ix in Rd |- *; rewrite (GA i th id_out Found ltac:(cbn; tauto)) in Rd |- *; exact Rd.
Qed.

Ltac inv := unfold view_ids; cbn [In]; unfold_names; lia.
Lemma hk_nonneg : forall th r, thr th -> 0 <= v_hk dims (tid_of th) r.
Proof.
  intros th r R; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  unfold v_hk, v_hm; pose proof (c_h4 dims Ok _ _ Tid (blk_two dims _ dirs Blk Dirs)) as C4.
  pose proof (Z.mod_pos_bound (v_e dims (tid_of th) r) (z (rd_hidden dims / 4)) ltac:(lia)); lia.
Qed.

(** ** Block phase 1: the hs words *)
Lemma hs_val : forall i th i' th' F r l b k, nth_error threads i = Some th -> nth_error threads i' = Some th' ->
  blk_of th' = blk_of th -> v_dot dims (tid_of th) = true -> (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  v_ok dims (tid_of th') r = true -> (r < r_rounds dims)%nat -> (l < 4)%nat ->
  v_hsi dims (tid_of th') r l = s_hpos dims (tid_of th) b k ->
  bword (s_hv dims (tid_of th') (blk_of th') G (ld_of cfg (desc th') M F) r l) =
  hW (dd th) (Z.to_nat (v_b0 dims (tid_of th) + z b)) (Z.to_nat (v_q dims (tid_of th)) * r_ks dims + k)%nat.
Proof.
  intros i th i' th' F r l b k Found Found' Eb Dot Hb Hk Okr Hr Hl E.
  pose proof (Pool i th Found) as R; pose proof (Pool i' th' Found') as R'.
  pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk; pose proof (TidOf R') as Tid'.
  rewrite (L_hv i' th' F r l Found' Okr Hr Hl), Eb.
  destruct (hs_coords dims Ok dirs Dirs (blk_of th) Blk (tid_of th') (tid_of th) r l b k Tid' Tid Okr Hl Dot Hb Hk E) as [E1 E2].
  destruct (dot_split_geometry dims Ok dirs Dirs _ _ Tid Blk Dot) as [_ [_ [_ Q]]].
  pose proof (hk_nonneg th' r R') as K0.
  rewrite E1; f_equal; apply Nat2Z.inj; rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Z2Nat.id by lia; unfold z in E2; lia.
Qed.

Lemma L_hs : forall i th b k, nth_error threads i = Some th -> v_dot dims (tid_of th) = true -> (b < r_br dims)%nat ->
  (k < r_ks dims)%nat ->
  load_word cfg (mem_bytes (tf1' (bN th)) (view_allocation (desc th id_hs)) (s_hpos dims (tid_of th) b k)) =
  hW (dd th) (Z.to_nat (v_b0 dims (tid_of th) + z b)) (Z.to_nat (v_q dims (tid_of th)) * r_ks dims + k)%nat.
Proof.
  intros i th b k Found Dot Hb Hk; pose proof (Pool i th Found) as R; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  apply word_load_raw; [apply h_valid|]; unfold tf1; apply pool_word.
  - exact (present_of _ _ _ _ _ _ _ _ _ _ _ th id_hs R ltac:(inv)).
  - destruct (hs_cover dims Ok dirs Dirs _ _ Tid Blk Dot b k Hb Hk) as [t' [r [l [T' [Hr [Hl [Okr E]]]]]]].
    destruct (Cover (blk_of th) t' Blk T') as [i' [th' [Found' [B' T'']]]].
    pose proof (Pool i' th' Found') as R'; rewrite <- T'' in Okr, E.
    pose proof (writer0v dims G cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M M r l Hr Hl Okr) as W0.
    unfold hs_event in W0.
    rewrite (hs_val i th i' th' M r l b k Found Found' B' Dot Hb Hk Okr Hr Hl E), E in W0.
    rewrite (same_block_alloc dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' id_hs R' B' ltac:(inv)) in W0.
    do 4 eexists; apply (pool_events_in _ 0 threads i' th' _ Found'); cbn [Nat.add].
    rewrite (same_block_N dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' R' B'), N.eqb_refl.
    exact W0.
  - intros e index Lt Inside W; destruct (ev0_member _ _ _ _ _ _ _ _ _ _ Inside) as [i'' [th'' [Found'' [Bn In_e]]]].
    pose proof (Pool i'' th'' Found'') as R''; pose proof (blk_N th th'' R R'' Bn) as Eb.
    unfold ev0 in In_e; destruct (writes0 _ _ _ _ _ _ _ _ _ _ e In_e (writes_mode _ _ _ W)) as [r [l [Hr [Hl [Okr ->]]]]].
    unfold hs_event in W |- *.
    destruct (cover_word _ _ _ _ _ _ _ _ _ _ _ (proj1 (store_bytes_shape cfg _)) Lt W) as [_ Ep].
    cbn [event_offset event_bytes word_event]; split; [rewrite Ep; reflexivity|].
    rewrite (hs_val i th i'' th'' M r l b k Found Found'' Eb Dot Hb Hk Okr Hr Hl Ep); reflexivity.
Qed.

Lemma L_chain : forall i th b, nth_error threads i = Some th -> v_dot dims (tid_of th) = true -> (b < r_br dims)%nat ->
  s_chain dims (tid_of th) (blk_of th) (ldT th) b (r_ks dims) =
  partW (dd th) (Z.to_nat (v_row dims (tid_of th) (blk_of th))) (Z.to_nat (v_b0 dims (tid_of th) + z b)) (Z.to_nat (v_q dims (tid_of th))).
Proof.
  intros i th b Found Dot Hb; unfold s_chain, part_w; rewrite ks_eq.
  apply fold_left_ext_seq; intros acc k Lk; cbn beta.
  rewrite (L_w i th _ k Found Dot Lk); f_equal.
  unfold s_hval; cbn [ld_of]; rewrite bword_flat; exact (L_hs i th b k Found Dot Hb Lk).
Qed.

(** ** Block phase 2: the part words *)
Lemma part_val : forall i th i' th' b q, nth_error threads i = Some th -> nth_error threads i' = Some th' ->
  blk_of th' = blk_of th -> v_pa dims (tid_of th) = true -> (q < rd_slices dims)%nat -> v_dot dims (tid_of th') = true ->
  (b < r_br dims)%nat -> v_pidx dims (tid_of th') b = v_pbase dims (tid_of th) + z q ->
  s_chain dims (tid_of th') (blk_of th') (ldT th') b (r_ks dims) =
  partW (dd th) (Z.to_nat (v_ag dims (tid_of th)) * rd_hidden dims + Z.to_nat (v_aj dims (tid_of th) (blk_of th)))%nat
    (Z.to_nat (v_ab dims (tid_of th))) q.
Proof.
  intros i th i' th' b q Found Found' Eb Pa Hq Dot' Hb E.
  pose proof (Pool i th Found) as R; pose proof (Pool i' th' Found') as R'.
  pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk; pose proof (TidOf R') as Tid'.
  rewrite (L_chain i' th' b Found' Dot' Hb), Eb.
  destruct (part_coords dims Ok dirs Dirs (blk_of th) Blk (tid_of th') (tid_of th) b q Tid' Tid Dot' Hb Hq E) as [Eq [Elr Eb0]].
  rewrite (row_coords dims Ok dirs Dirs (blk_of th) Blk (tid_of th') (tid_of th) Tid Elr), Eb0, Eq.
  destruct (gate_coords th R Pa) as [Eag [_ [Ej _]]].
  f_equal; [|unfold z; apply Nat2Z.id].
  apply Nat2Z.inj; rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, !Z2Nat.id by (unfold z in *; lia); unfold z; ring.
Qed.

Lemma L_part : forall i th q, nth_error threads i = Some th -> v_pa dims (tid_of th) = true -> (q < rd_slices dims)%nat ->
  load_word cfg (mem_bytes (tf 2 (bN th)) (view_allocation (desc th id_part)) (v_pbase dims (tid_of th) + z q)) =
  partW (dd th) (Z.to_nat (v_ag dims (tid_of th)) * rd_hidden dims + Z.to_nat (v_aj dims (tid_of th) (blk_of th)))%nat
    (Z.to_nat (v_ab dims (tid_of th))) q.
Proof.
  intros i th q Found Pa Hq; pose proof (Pool i th Found) as R; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  apply word_load_raw; [apply part_valid|]; rewrite tf_S; apply pool_word.
  - rewrite tf_one; apply apply_writes_present, (present_of _ _ _ _ _ _ _ _ _ _ _ th id_part R ltac:(inv)).
  - destruct (part_cover_geometry dims Ok dirs Dirs _ _ Tid Blk _ (range_pbase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pa q Hq))
      as [t' [b' [T' [Dot' [Hb' E']]]]].
    destruct (Cover (blk_of th) t' Blk T') as [i' [th' [Found' [B' T'']]]].
    pose proof (Pool i' th' Found') as R'; rewrite <- T'' in Dot', E'.
    pose proof (writer1v dims cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M (tf1' (bN th')) Dot' b' Hb')
      as W1.
    unfold part_write in W1.
    rewrite (part_val i th i' th' b' q Found Found' B' Pa Hq Dot' Hb' E'), E' in W1.
    rewrite (same_block_alloc dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' id_part R' B' ltac:(inv)) in W1.
    do 4 eexists; apply (pool_events_in _ 0 threads i' th' _ Found'); cbn [Nat.add]; unfold block_select.
    rewrite (same_block_N dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' R' B'), N.eqb_refl.
    exact W1.
  - intros e index Lt Inside W; destruct (block_member _ _ _ _ _ _ _ _ _ _ _ _ Inside) as [i'' [th'' [Found'' [Bn In_e]]]].
    pose proof (Pool i'' th'' Found'') as R''; pose proof (blk_N th th'' R R'' Bn) as Eb.
    cbn [thread_events] in In_e.
    destruct (writes1 _ _ _ _ _ _ _ _ _ e In_e (writes_mode _ _ _ W)) as [Dot'' [b'' [Hb'' ->]]].
    unfold part_write in W |- *.
    destruct (cover_word _ _ _ _ _ _ _ _ _ _ _ (proj1 (store_bytes_shape cfg _)) Lt W) as [_ Ep].
    cbn [event_offset event_bytes word_event]; split; [rewrite Ep; reflexivity|].
    rewrite (part_val i th i'' th'' b'' q Found Found'' Eb Pa Hq Dot'' Hb'' Ep); reflexivity.
Qed.

(** ** Block phase 3: the act words *)
Local Notation actW := (act_w hw dims sd cell w bias gx h0w c0w G).
Local Notation houtW := (hout_w hw dims sd cell w bias gx h0w c0w G).
Local Notation coutW := (cout_w hw dims sd cell w bias gx h0w c0w G).

Lemma fold_add_ext : forall (f g : nat -> Z) n, (forall q, (q < n)%nat -> f q = g q) ->
  fold_left (fun acc q => gt_binary_word ComputeAdd acc (f q)) (seq 0 n) 0 =
  fold_left (fun acc q => gt_binary_word ComputeAdd acc (g q)) (seq 0 n) 0.
Proof. intros f g n Same; apply fold_left_ext_seq; intros acc q Lq; rewrite Same by exact Lq; reflexivity. Qed.

Lemma act_valid' : forall d g b j, word_valid (actW d g b j).
Proof.
  intros d g b j;unfold act_w;destruct (Nat.eqb g 2).
  - destruct (gru_link_fields _ _ Link) as (r & u & n & _ & _ & _ & _ & _ & A & O & _).
    rewrite A,O;cbn [bd_body_word bd_eval bd_bind fold_left combine bd_word];apply add_word_valid.
  - pose proof Checks as Both;unfold gru_body_checks in Both;apply andb_true_iff in Both as [Body _].
    eapply checked_output_valid;[apply body_checkb_ok;exact Body|reflexivity|].
    intros v [<-|[<-|[]]];[apply add_word_valid|apply (proj1 (proj2 (proj2 (Valid _))))].
Qed.

Lemma act_writer : forall th g t, thr th -> v_pb dims (tid_of th) = true -> (g < r_gates dims)%nat ->
  t = v_abase dims (tid_of th) + z (g * (rd_units dims * rd_batch dims)) ->
  v_ag dims t = z g /\ v_au dims t = v_bu dims (tid_of th) /\ v_ab dims t = v_bb dims (tid_of th) /\ v_pa dims t = true.
Proof.
  intros th g t R Pb Hg Et; pose proof (TidOf R) as Tid; destruct (d_of th R) as [_ [_ L2]].
  assert (Lt : tid_of th < z (rd_units dims * rd_batch dims)) by (unfold v_pb in Pb; apply Z.ltb_lt in Pb; exact Pb).
  rewrite Nat.mul_assoc in Et; subst t; exact (idx_act_count dims (tid_of th) (dd th) L2 ltac:(lia) Ok g Hg Lt).
Qed.

Lemma act_val : forall i th i' th' g, nth_error threads i = Some th -> nth_error threads i' = Some th' ->
  blk_of th' = blk_of th -> v_pb dims (tid_of th) = true -> (g < r_gates dims)%nat ->
  tid_of th' = v_abase dims (tid_of th) + z (g * (rd_units dims * rd_batch dims)) ->
  seg3_act dims cfg (tid_of th') (w_bias dims G cfg (launch th') (desc th') M (tf1' (bN th')))
    (w_gx dims G cfg (launch th') (desc th') M (tf1' (bN th')))
    (fun pos => mem_bytes (tf 2 (bN th)) (view_allocation (desc th' id_part)) pos) =
  actW (dd th) g (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
Proof.
  intros i th i' th' g Found Found' Eb Pb Hg Et.
  pose proof (Pool i th Found) as R; pose proof (Pool i' th' Found') as R'.
  pose proof (same_block_N dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' R' Eb) as Bn.
  destruct (act_writer th g _ R Pb Hg Et) as [Ag [Au [Ab Pa]]].
  assert (Eg : Z.to_nat (v_ag dims (tid_of th')) = g) by (rewrite Ag; unfold z; apply Nat2Z.id).
  assert (Ej : Z.to_nat (v_aj dims (tid_of th') (blk_of th')) = Z.to_nat (v_bj dims (tid_of th) (blk_of th)))
    by (unfold v_aj, v_bj; rewrite Au, Eb; reflexivity).
  assert (Eab : Z.to_nat (v_ab dims (tid_of th')) = Z.to_nat (v_bb dims (tid_of th))) by (rewrite Ab; reflexivity).
  assert (Ed : dd th' = dd th) by (rewrite Eb; reflexivity).
  assert (Tot : forall q, (q < rd_slices dims)%nat ->
    load_word cfg (mem_bytes (tf 2 (bN th)) (view_allocation (desc th' id_part)) (v_pbase dims (tid_of th') + z q)) =
    partW (dd th) (g * rd_hidden dims + Z.to_nat (v_bj dims (tid_of th) (blk_of th)))%nat (Z.to_nat (v_bb dims (tid_of th))) q).
  { intros q Lq; pose proof (L_part i' th' q Found' Pa Lq) as Lp; rewrite Bn, Eg, Ej, Eab, Ed in Lp; exact Lp. }
  pose proof (fold_add_ext (fun q => load_word cfg (mem_bytes (tf 2 (bN th)) (view_allocation (desc th' id_part))
    (v_pbase dims (tid_of th') + z q)))
    (fun q => partW (dd th) (g * rd_hidden dims + Z.to_nat (v_bj dims (tid_of th) (blk_of th)))%nat (Z.to_nat (v_bb dims (tid_of th))) q)
    (rd_slices dims) Tot) as Fe; cbn beta in Fe.
  unfold seg3_act, seg3_gh, seg3_tot, seg3_part, act_w; cbn beta.
  rewrite (L_bias i' th' _ Found' Pa), (L_gx i' th' _ Found' Pa), Eg, Ej, Eab, Ed.
  unfold v_cand; rewrite Ag, cand_eq, (ly_hidden _ _ Lay), (ly_slices _ _ Lay), Fe; reflexivity.
Qed.

Lemma L_act : forall i th g, nth_error threads i = Some th -> v_pb dims (tid_of th) = true -> (g < r_gates dims)%nat ->
  load_word cfg (mem_bytes (tf 3 (bN th)) (view_allocation (desc th id_act))
    (v_abase dims (tid_of th) + z (g * (rd_units dims * rd_batch dims)))) =
  actW (dd th) g (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
Proof.
  intros i th g Found Pb Hg; pose proof (Pool i th Found) as R; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  apply word_load_raw; [apply act_valid'|]; rewrite tf_S; apply pool_word.
  - rewrite tf_S, tf_one; apply apply_writes_present, apply_writes_present, (present_of _ _ _ _ _ _ _ _ _ _ _ th id_act R ltac:(inv)).
  - pose proof (range_abase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pb g Hg) as Rg.
    assert (T' : 0 <= v_abase dims (tid_of th) + z (g * (rd_units dims * rd_batch dims)) < NT).
    { pose proof (dk_gate_threads _ Ok) as GT; apply Nat2Z.inj_le in GT; rewrite !Nat2Z.inj_mul in GT; fold z in GT.
      change (z 4) with 4 in GT;rewrite G3 in Rg;change (z 3) with 3 in Rg;lia. }
    destruct (Cover (blk_of th) _ Blk T') as [i' [th' [Found' [B' T'']]]].
    pose proof (Pool i' th' Found') as R'.
    destruct (act_writer th g _ R Pb Hg T'') as [_ [_ [_ Pa']]].
    pose proof (writer2v dims G cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M (tf1' (bN th'))
      (tf 2 (bN th)) Pa') as W2.
    unfold seg3_write in W2.
    rewrite (act_val i th i' th' g Found Found' B' Pb Hg T''), T'' in W2.
    rewrite (same_block_alloc dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' id_act R' B' ltac:(inv)) in W2.
    do 4 eexists; apply (pool_events_in _ 0 threads i' th' _ Found'); cbn [Nat.add]; unfold block_select.
    rewrite (same_block_N dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' R' B'), N.eqb_refl.
    exact W2.
  - intros e index Lt Inside W; destruct (block_member _ _ _ _ _ _ _ _ _ _ _ _ Inside) as [i'' [th'' [Found'' [Bn In_e]]]].
    pose proof (Pool i'' th'' Found'') as R''; pose proof (blk_N th th'' R R'' Bn) as Eb.
    cbn [thread_events] in In_e.
    destruct (writes2 _ _ _ _ _ _ _ _ _ _ _ e In_e (writes_mode _ _ _ W)) as [Pa'' ->].
    unfold seg3_write in W |- *.
    destruct (cover_word _ _ _ _ _ _ _ _ _ _ _ (proj1 (store_bytes_shape cfg _)) Lt W) as [_ Ep].
    cbn [event_offset event_bytes word_event]; split; [rewrite Ep; reflexivity|].
    rewrite (act_val i th i'' th'' g Found Found'' Eb Pb Hg Ep); reflexivity.
Qed.

Lemma hidden_value : forall i th j peer F r l, nth_error threads i=Some th -> nth_error threads j=Some peer ->
  blk_of peer=blk_of th -> v_pb dims (tid_of th)=true -> v_ok dims (tid_of peer) r=true ->
  (r<r_rounds dims)%nat -> (l<4)%nat -> v_hsi dims (tid_of peer) r l=v_hpidx dims (tid_of th) (blk_of th) ->
  bword (s_hv dims (tid_of peer) (blk_of peer) G (ld_of cfg (desc peer) M F) r l)=
  hW (dd th) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
Proof.
  intros i th j peer F r l At Other Same Pb Okr Hr Hl Pos.
  pose proof (Pool _ _ At) as R;pose proof (Pool _ _ Other) as P.
  destruct (hidden_transfer_cover dims Ok dirs Dirs G HG _ _ (TidOf R) (BlkOf R) Pb)
    as (t & r0 & l0 & T & R0 & L0 & O0 & HB & HK & HP).
  destruct (hsi_owner dims Ok dirs Dirs (blk_of th) (BlkOf R) _ _ _ _ _ _
    (TidOf P) T Okr O0 Hl L0 ltac:(rewrite Pos,HP;reflexivity)) as [Et [Er El]].
  subst r0 l0 t. rewrite (L_hv j peer F r l Other Okr Hr Hl), Same, HB. f_equal.
  pose proof (hk_nonneg peer r P);rewrite <- HK;unfold z;lia.
Qed.

Lemma hidden_word_phase1 : forall i th, nth_error threads i = Some th -> v_pb dims (tid_of th) = true ->
  word_at (tf1' (bN th)) (view_allocation (desc th id_hs)) (v_hpidx dims (tid_of th) (blk_of th))
    (flat_store_bytes cfg (hW (dd th) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))))).
Proof.
  intros i th Found Pb; pose proof (Pool i th Found) as R; pose proof (TidOf R) as Tid; pose proof (BlkOf R) as Blk.
  unfold tf1; apply pool_word.
  - exact (present_of _ _ _ _ _ _ _ _ _ _ _ th id_hs R ltac:(inv)).
  - destruct (hidden_transfer_cover dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as (t' & r & l & T' & Hr & Hl & Okr & _ & _ & E).
    destruct (Cover (blk_of th) t' Blk T') as [i' [th' [Found' [B' T'']]]].
    pose proof (Pool i' th' Found') as R'; rewrite <- T'' in Okr, E.
    pose proof (writer0v dims G cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M M r l Hr Hl Okr) as W0.
    unfold hs_event in W0.
    rewrite (hidden_value i th i' th' M r l Found Found' B' Pb Okr Hr Hl E), E in W0.
    rewrite (same_block_alloc dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' id_hs R' B' ltac:(inv)) in W0.
    do 4 eexists; apply (pool_events_in _ 0 threads i' th' _ Found'); cbn [Nat.add].
    rewrite (same_block_N dims dirs G settings threads M env desc ext dom base valloc Pool i th Found th' R' B'), N.eqb_refl.
    exact W0.
  - intros e index Lt Inside W; destruct (ev0_member _ _ _ _ _ _ _ _ _ _ Inside) as [i'' [th'' [Found'' [Bn In_e]]]].
    pose proof (Pool i'' th'' Found'') as R''; pose proof (blk_N th th'' R R'' Bn) as Eb.
    unfold ev0 in In_e; destruct (writes0 _ _ _ _ _ _ _ _ _ _ e In_e (writes_mode _ _ _ W)) as [r [l [Hr [Hl [Okr ->]]]]].
    unfold hs_event in W |- *.
    destruct (cover_word _ _ _ _ _ _ _ _ _ _ _ (proj1 (store_bytes_shape cfg _)) Lt W) as [_ Ep].
    cbn [event_offset event_bytes word_event]; split; [rewrite Ep; reflexivity|].
    rewrite (hidden_value i th i'' th'' M r l Found Found'' Eb Pb Okr Hr Hl Ep); reflexivity.
Qed.

Lemma cell_candidate_input : forall i th F, nth_error threads i=Some th -> v_pb dims (tid_of th)=true ->
  w_bgx dims G cfg (launch th) (desc th) M F =
  rn_gx sd gx G (dd th) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))) 2.
Proof.
  intros i th F At Pb;pose proof (Pool _ _ At) as R;destruct (d_of th R) as [Ed [D1 D2]].
  destruct (cell_coords th R Pb) as [Eb [Ej _]].
  pose proof (idx_cell_gx 3 dims sd Lay _ _ G HG _ Ed D2 G3 0 0 0 _ _ Eb Ej) as Ix.
  pose proof (range_bgx dims Ok dirs Dirs GXB GXT G HG _ _ (TidOf R) (BlkOf R) Pb) as Bound.
  unfold w_bgx,s_bgx,s_bgld;rewrite Pb;cbn [ld_of];rewrite bword_flat.
  pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R id_gx (s_bgidx dims (tid_of th) (blk_of th) G)
    ltac:(cbn;tauto) ltac:(lia)) as Word.
  apply readable_word in Word;rewrite Ix in Word,Bound|-*;rewrite (GA _ _ id_gx At ltac:(cbn;tauto)) in Word|-*.
  unfold rn_gx;rewrite (ly_hidden _ _ Lay).
  apply (proj2 (proj2 (gru_input_word hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 Valid G M OkM _)));
    [rewrite ngx_eq;apply bound_of;exact Bound|exact Word].
Qed.
Hypothesis OUTB : z (rd_out_b dims)=D*H.
Hypothesis OUTT : z (rd_out_t dims)=B*z (rd_out_b dims).
Hypothesis ExtOUT : T*z (rd_out_t dims)<=ext id_out.
Hypothesis ExtHN : D*B*H<=ext id_hn.
Hypothesis ExtHS : B*z (r_slab dims)<=ext id_hs.
Hypothesis ExtPART : ext id_part=z (r_gates dims)*U*B*SL.
Hypothesis ExtACT : ext id_act=z (r_gates dims)*U*B.
Hypothesis ScratchDistinct : forall b, 0<=b<D*HU -> forall k,
  (k=id_part \/ k=id_act) -> valloc b k<>valloc b id_hs.

Theorem cell_device_step : forall i th, nth_error threads i=Some th -> v_pb dims (tid_of th)=true ->
  let d:=dd th in let b:=Z.to_nat (v_bb dims (tid_of th)) in let j:=Z.to_nat (v_bj dims (tid_of th) (blk_of th)) in
  seg4_h dims cfg (tid_of th) (w_bgx dims G cfg (launch th) (desc th) M (tf1' (bN th)))
    (fun pos=>mem_bytes (tf 3 (bN th)) (view_allocation (desc th id_act)) pos)
    (mem_bytes (tf 3 (bN th)) (view_allocation (desc th id_hs)) (v_hpidx dims (tid_of th) (blk_of th))) =
  fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j.
Proof.
  intros i th At Pb d b j. rewrite (run_succ hw sd cell w bias gx h0w c0w G).
  eapply (proj1 (cell_step_word dims sd cell cfg (tid_of th) G d b j w bias gx hW cW _ _ _ Link Gates _ _ _)).
  Unshelve.
  - intros g Hg;unfold seg4_act;rewrite (L_act i th g At Pb ltac:(rewrite G3;exact Hg)).
    unfold rn_act,act_w,rn_gh,rn_gx,rn_partial,part_w;rewrite (gru_gate_word_link hw dims cell g
      (gt_binary_word ComputeAdd _ _) (gx _) Link Checks Hg ltac:(apply add_word_valid)
      ltac:(apply (proj1 (proj2 (proj2 (Valid _))))));reflexivity.
  - exact (cell_candidate_input i th _ At Pb).
  - apply word_load_raw;[apply h_valid|].
    pose proof (frozen_hidden_middle dims Ok Gru dirs Dirs GXB GXT OUTB OUTT G HG settings threads M
      env desc ext dom base valloc ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT Pool ScratchDistinct i th At) as Preserve.
    apply (Preserve 2%nat ltac:(auto)),(Preserve 1%nat ltac:(auto)).
    rewrite tf_one;exact (hidden_word_phase1 i th At Pb).
Qed.
Local Notation next := (fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w))).
Local Notation row th := (Z.to_nat (v_bb dims (tid_of th))).
Local Notation col th := (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
Definition output_event (th:barrier_thread) (k:nat) (pos:nat) :=
  seg4_write cfg (PhysicalContext limits (launch th)) (desc th k) (dom (blk_of th) k) (base (blk_of th) k)
    (Z.of_nat pos) (next (dd th) (row th) (col th)).
Local Notation outE th := (output_event th id_out (rn_out_index sd (rn_time sd (dd th) G) (row th) (dd th) (col th))).
Local Notation hnE th := (output_event th id_hn (rn_state_index sd (dd th) (row th) (col th))).
Local Notation ev3 th := (thread_events dims G settings threads M desc dom base th 3 (tf 3 (bN th))).

Lemma cell_positions : forall i th,nth_error threads i=Some th -> v_pb dims (tid_of th)=true ->
 v_trow dims (blk_of th) G+v_ocol dims (tid_of th) (blk_of th)=z (rn_out_index sd (rn_time sd (dd th) G) (row th) (dd th) (col th)) /\
 v_cidx dims (tid_of th) (blk_of th)=z (rn_state_index sd (dd th) (row th) (col th)).
Proof.
 intros i th At Pb;pose proof (Pool _ _ At) as R;destruct (d_of th R) as [Ed [_ L2]].
 destruct (cell_coords th R Pb) as [Eb [Ej _]].
 split;[exact (idx_out dims sd Lay _ _ G HG _ Ed L2 _ _ Eb Ej)|exact (idx_cn dims sd Lay _ _ G HG _ Ed L2 _ _ Eb Ej)].
Qed.

Theorem phase3_output_writes : forall i th e,nth_error threads i=Some th -> In e (ev3 th) ->
 event_mode e=WriteAccess -> v_pb dims (tid_of th)=true /\
  (e=outE th \/ (v_last dims G=true /\ e=hnE th)).
Proof.
 intros i th e At InE Mode;cbn [thread_events] in InE.
 destruct (writes3 _ _ _ _ _ _ _ _ _ _ _ e InE Mode) as [Pb Cases].
 pose proof (cell_device_step i th At Pb) as V;cbv zeta in V.
 destruct (cell_positions i th At Pb) as [Out Hn].
 rewrite V,Out,Hn in Cases;split;[exact Pb|exact Cases].
Qed.
Theorem phase3_output_writers : forall i th,nth_error threads i=Some th -> v_pb dims (tid_of th)=true ->
 In (outE th) (ev3 th) /\ (v_last dims G=true -> In (hnE th) (ev3 th)).
Proof.
 intros i th At Pb;pose proof (cell_device_step i th At Pb) as V;cbv zeta in V.
 destruct (cell_positions i th At Pb) as [Out Hn].
 pose proof (writer3v dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th))
   M (tf1' (bN th)) (tf 3 (bN th)) Pb) as W.
 rewrite V,Out in W;split;[exact W|intros Last].
 pose proof (writer3h dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th))
   M (tf1' (bN th)) (tf 3 (bN th)) Pb Last) as HnW.
 rewrite V,Hn in HnW;exact HnW.
Qed.
End Values.
