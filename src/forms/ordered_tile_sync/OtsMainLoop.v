(** * Main-loop phase runs for the synchronous double-buffered ordered FP32
    tiled GEMM candidate (KCert #1649 Phase 1). *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding
  LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured OtsPhaseSteps OtsSetup OtsAddress.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Forms.ordered_tile_sync Require Import OtsPrologue.
(** ** Peeled-loop bookkeeping *)
Definition ots_iter_fetch (plan : ots_plan) (full kt : nat) : list structured_instruction :=
  if ots_steady_split full kt then ots_s_main_fetch_next_plain plan else ots_s_main_fetch_next plan.

Lemma ots_iter_body_eq : forall plan full kt,
  ots_iter_body plan full kt =
  ots_s_block
    (ots_s_loop_first plan ++ ots_s_main_store_held plan ++ (ots_iter_fetch plan full kt ++ ots_s_loop_last plan) ++
     [ots_s_barrier (ots_loop_site full kt)])
    (ots_main_yield plan).
Proof. intros; unfold ots_iter_body, ots_iter_fetch, ots_loop_site; destruct (ots_steady_split full kt); reflexivity. Qed.

Section ThreadRuns.
Variable plan : ots_plan.
Variable limit : nat.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let WM := gt_wm t.
Let WN := gt_wn t.
Let LM := gt_lm t.
Let LN := gt_ln t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let AKW := gt_akw t.
Let APR := gt_a_rows_per_pass t.
Let BW := gt_b_width t.
Let BQ := gt_b_rows_per_pass t.
Let ACOUNT := gt_a_count t.
Let BCOUNT := gt_b_count t.
Let NL := ots_nl t.
Let NA := ots_na t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let Q := gt_b_pitch (gt_operands s).

Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Local Notation owner := (execution_access_context context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.

Variables (tile tid rows kact : nat).
Hypothesis Htid_id : gpu_identity_value launch GpuThreadId AxisX = Z.of_nat tid.
Hypothesis Htile_id : gpu_identity_value launch GpuBlockId AxisX = Z.of_nat tile.

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_operands_ok plan kact.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hnl_bd : (NL <= 1024)%nat.
Hypothesis Htile_lt : (tile < gt_grid s t)%nat.
Hypothesis Htid_lt : (tid < gt_threads t)%nat.
Hypothesis Hrows_le : (rows <= M)%nat.
Hypothesis Hkact_le : (kact <= P)%nat.
Hypothesis HM_bd : Z.of_nat M < 2^30.
Hypothesis HN_bd : Z.of_nat N < 2^30.
Hypothesis HP_bd : Z.of_nat P < 2^30.
Hypothesis Hgrid_bd : Z.of_nat (gt_grid s t) < 2^31.

Variables (va vb vc vd vas vbs : memref_descriptor).
Variables (da db dc dd das dbs : memory_domain).
Variables (ba bb bc bd bas bbs : Z).
Variables (ea eb ec : Z).
Hypothesis Hea : Z.of_nat (ots_a_words plan) <= ea.
Hypothesis Heb : Z.of_nat (ots_b_size plan kact) <= eb.
Hypothesis Hec : Z.of_nat (rows * N) <= ec.
Hypothesis Has_neq_a : view_allocation vas <> view_allocation va.
Hypothesis Has_neq_b : view_allocation vas <> view_allocation vb.
Hypothesis Hbs_neq_a : view_allocation vbs <> view_allocation va.
Hypothesis Hbs_neq_b : view_allocation vbs <> view_allocation vb.

Variables (A_bytes B_bytes D_bytes : nat -> list Z).
Let A_raw i := word_raw cfg (A_bytes i).
Let B_raw i := word_raw cfg (B_bytes i).

Let FULL := (kact / BK)%nat.
Let REM := (kact mod BK)%nat.

Local Lemma G_geom : gt_geometry s t.
Proof. exact (gt_validb_geometry s t Hvalid). Qed.

Local Lemma OSG : ots_staging_geometry s t.
Proof. exact (ots_staging_geometry_of_valid s t limit Hvalid Hprint). Qed.

Local Lemma TF :
  (0 < LM /\ LM <= 32 /\ 0 < LN /\ LN <= 32 /\ 0 < WM /\ 0 < WN /\
   0 < TM /\ TM mod 4 = 0 /\ TM <= 32 /\
   0 < TN /\ TN mod 4 = 0 /\ TN <= 32 /\
   0 < BM /\ 0 < BN /\ 0 < BK /\ BK <= 64 /\
   BM <= M /\ BN <= N /\
   32 <= gt_threads t /\ gt_threads t <= 1024 /\
   NA <= 128 /\ 0 < gt_grid s t)%nat.
Proof. exact (ots_valid_tile_facts s t limit Hvalid Hprint (ots_layout_shift plan (proj1 Hops))). Qed.

Local Lemma Hkact_bd : Z.of_nat kact < 2^30.
Proof. lia. Qed.

Local Lemma Hbm_bd : Z.of_nat BM < 2^30.
Proof. pose proof TF; lia. Qed.

Local Lemma Hbn_bd : Z.of_nat BN < 2^30.
Proof. pose proof TF; lia. Qed.

Local Lemma Hap_bd : Z.of_nat AP < 2^30 + 4.
Proof. pose proof Hbm_bd; unfold AP, gt_a_pitch, gt_apad; fold BM; lia. Qed.

Local Lemma Htiles_n_pos : (0 < gt_tiles_n s t)%nat.
Proof. pose proof TF; unfold gt_tiles_n; apply Nat.div_str_pos; lia. Qed.

Local Lemma Hwarps_n_pos : (0 < gt_warps_n t)%nat.
Proof. pose proof (gg_bn _ _ G_geom); pose proof (gg_bn0 _ _ G_geom); destruct (gt_warps_n t); lia. Qed.

Local Lemma Hrow_base_eq : gt_row_base s t tile = Nat.min (gt_row0 s t tile) (M - BM).
Proof. unfold gt_row_base; rewrite (ots_layout_shift plan (proj1 Hops) : gt_batch_shift (gt_operands s) = false); reflexivity. Qed.

Local Lemma Hrow0_eq : gt_row0 s t tile = (gt_tile_row s t tile * BM)%nat.
Proof. unfold gt_row0; rewrite (ots_layout_shift plan (proj1 Hops) : gt_batch_shift (gt_operands s) = false); reflexivity. Qed.

Local Lemma Hrow_base_le : (gt_row_base s t tile + BM <= M)%nat.
Proof. pose proof (gt_row_window s t G_geom tile); lia. Qed.

Local Lemma Hcol_base_le : (gt_col_base s t tile + BN <= N)%nat.
Proof. pose proof (gt_col_window s t G_geom tile); lia. Qed.

Local Lemma Habase_le : (ots_a_base plan tile + BM <= M)%nat.
Proof. pose proof Hrow_base_le; pose proof (ots_a_base_le plan tile : (ots_a_base plan tile <= gt_row_base s t tile)%nat); lia. Qed.

Local Lemma Ha_index_eq : forall rho k, (rho < BM)%nat ->
  gt_a_index s (gt_row_base s t tile + rho) k = ((ots_a_base plan tile + rho) * P + k)%nat.
Proof. exact (ots_a_index plan (proj1 Hops) G_geom tile). Qed.

Local Lemma Ha_index_lt : forall rho k, (rho < BM)%nat -> (k < kact)%nat ->
  ((ots_a_base plan tile + rho) * P + k < ots_a_words plan)%nat.
Proof.
  intros rho k Rho K; rewrite <- Ha_index_eq by exact Rho.
  apply (ots_a_index_bound plan (proj1 Hops) G_geom); [exact Rho | apply (Nat.lt_le_trans _ _ _ K); exact Hkact_le].
Qed.

Local Lemma Hfull_bk_le : (FULL * BK <= kact)%nat.
Proof. pose proof TF; unfold FULL; pose proof (Nat.div_mod_eq kact BK); lia. Qed.

Local Lemma Hfull_le : (FULL <= kact)%nat.
Proof. pose proof TF; unfold FULL; apply Nat.Div0.div_le_upper_bound; destruct BK; lia. Qed.

Local Lemma Hfull_bk_rem : (FULL * BK + REM = kact)%nat.
Proof. pose proof TF; unfold FULL, REM; pose proof (Nat.div_mod_eq kact BK); lia. Qed.

Local Lemma Hrem_lt : (REM < BK)%nat.
Proof. pose proof TF; unfold REM; apply Nat.mod_upper_bound; lia. Qed.

Local Lemma gt_stage_a_ok : forall kt k rho, raw_ok (gt_stage_a s t A_raw kact tile kt k rho).
Proof. intros kt k rho; unfold gt_stage_a; destruct (Nat.ltb (kt * gt_bk t + k) kact); [apply word_raw_ok | exact raw_ok_zero]. Qed.

Local Lemma gt_stage_b_ok : forall kt k gam, raw_ok (gt_stage_b s t B_raw kact tile kt k gam).
Proof. intros kt k gam; unfold gt_stage_b; destruct (Nat.ltb (kt * gt_bk t + k) kact); [apply word_raw_ok | exact raw_ok_zero]. Qed.

Local Lemma ots_held_word_ok : forall kt q, raw_ok (ots_held_word BT s t A_raw B_raw kact tile tid kt q).
Proof.
  intros kt q; unfold ots_held_word.
  destruct (Nat.ltb q (gt_a_count t)); [apply gt_stage_a_ok | apply gt_stage_b_ok].
Qed.

Local Lemma ots_acc_word_ok : forall m q, raw_ok (ots_acc_word s t A_raw B_raw kact tile tid m q).
Proof.
  intros m q; unfold ots_acc_word; apply gt_windows_raw_ok; try assumption; intros; apply word_raw_ok.
Qed.

Local Lemma Hbkap_bd : Z.of_nat (BK * AP) < 2^37.
Proof. pose proof TF; pose proof Hap_bd; rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat AP <= 64 * Z.of_nat AP) by (apply Z.mul_le_mono_nonneg_r; lia); lia. Qed.

Local Lemma Hbp_range : (BN <= BP <= BN + 4)%nat.
Proof. exact (ots_bp_range BT t). Qed.

Local Lemma Hbkbn_bd : Z.of_nat (BK * BP) < 2^37.
Proof.
  pose proof TF; pose proof Hbn_bd; pose proof Hbp_range.
  rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat BP <= 64 * Z.of_nat BP) by (apply Z.mul_le_mono_nonneg_r; lia); lia.
Qed.

Local Lemma Hbt_ok : ots_bt_ok BT t.
Proof. exact (ots_layout_bt_ok plan (proj1 Hops)). Qed.

Local Lemma Hblin_bd : forall k c, Z.of_nat k < 2^31 -> (c < N)%nat ->
  Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k c) < 2^62.
Proof.
  intros k c K C; apply (ots_b_off_lin_bound plan kact tile); [exact Hops | exact G_geom | lia | exact HN_bd | lia].
Qed.

Local Lemma Hbkn_bd : Z.of_nat (BK * N) < 2^37.
Proof. pose proof TF; rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat N <= 64 * Z.of_nat N) by (apply Z.mul_le_mono_nonneg_r; lia); lia. Qed.

Local Lemma Hmp_bd : Z.of_nat (M * P) < 2^62.
Proof. rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia. Qed.

Local Lemma Hkn_bd : Z.of_nat (kact * N) < 2^62.
Proof. rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia. Qed.

Local Lemma nat_mul_add_lt : forall a b c d : nat, (a + 1 <= c -> b < d -> a * d + b < c * d)%nat.
Proof. intros a b c d H1 H2; assert (H : ((a + 1) * d <= c * d)%nat) by (apply Nat.mul_le_mono_r; exact H1); rewrite Nat.mul_add_distr_r, Nat.mul_1_l in H; lia. Qed.

Local Lemma mul_lt_2_60 : forall a b : Z, 0 <= a < 2^30 -> 0 <= b < 2^30 -> a * b < 2^60.
Proof. intros a b Ha Hb; clear -Ha Hb; nia. Qed.

Local Lemma Z_ltb_nat : forall a b : nat, (Z.of_nat a <? Z.of_nat b) = (a <? b)%nat.
Proof. intros a b; destruct (Z.ltb_spec (Z.of_nat a) (Z.of_nat b)); destruct (Nat.ltb_spec a b); lia || reflexivity. Qed.

Local Lemma Z_leb_nat : forall a b : nat, (Z.of_nat a <=? Z.of_nat b) = (a <=? b)%nat.
Proof. intros a b; destruct (Z.leb_spec (Z.of_nat a) (Z.of_nat b)); destruct (Nat.leb_spec a b); lia || reflexivity. Qed.

(** ** 2. Prologue stage ([ots_s_prologue_stage]) *)


Local Lemma segment_guarded_load : forall expected types cond res ld view idx fz (flag : bool)
    desc ext dom base pos bytes env memory,
  env cond = flag_val flag ->
  env view = Some (FloatingMemrefBinding Binary32 desc) ->
  env idx = index_val (Z.of_nat pos) ->
  env fz = f32_val 0 ->
  env res = None -> env ld = None ->
  (flag = true -> view_at Index64 cfg owner ReadAccess memory desc ext dom base /\
                  0 <= Z.of_nat pos < ext /\
                  word_at memory (view_allocation desc) (Z.of_nat pos) bytes) ->
  exists steps,
    code_run Index64 cfg context expected types
      [IfInstruction cond [res] [ots_f32_rt]
         (RegionDo (LoadInstruction ld view [idx]) (RegionEnd YieldExit [ld]))
         (RegionEnd YieldExit [fz])]
      env memory steps (extend env res (fb (if flag then word_raw cfg bytes else 0))) memory /\
    run_events steps = (if flag then [word_event owner ReadAccess (view_allocation desc) dom base (Z.of_nat pos) (flat_load_value Index64 cfg bytes) bytes] else []) /\
    (length steps <= 3)%nat.
Proof. exact (segment_guarded_read cfg limits launch checked). Qed.


(** ** Compute-phase (unguarded) shared-memory loads are in bounds
    The k-steps of [ots_s_main_compute] (run by both the steady and the guarded
    loop body) read the workgroup buffers [as] / [bs] with plain loads at
    [fa + off] / [fb + off].  For every buffer parity [kt mod 2], k-row
    [k < BK] and register element, the per-thread base, the constant offset
    and the final index are below [2^62], and the index is below the scratch
    extent [gt_a_scratch t] / [ots_b_scratch BT t]. *)
Lemma ots_compute_as_load_in_bounds : forall kt k g lane_el,
  (k < BK)%nat -> (g < TM / 4)%nat -> (lane_el < 4)%nat ->
  let e := (4 * g + lane_el)%nat in
  let base := ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)%nat in
  let off := (k * AP + g * LM * 4 + lane_el)%nat in
  let sidx := ((kt mod 2) * (BK * AP) + k * AP + gt_local_row t tid e)%nat in
  (base + off = sidx)%nat /\
  (sidx < gt_a_scratch t)%nat /\
  Z.of_nat ((kt mod 2) * (BK * AP)) < 2^62 /\
  Z.of_nat base < 2^62 /\ Z.of_nat off < 2^62 /\ Z.of_nat sidx < 2^62.
Proof.
  intros kt k g lane_el Hk Hg Hl; cbv zeta.
  pose proof TF as Htf.
  assert (He_lt : (4 * g + lane_el < TM)%nat) by (pose proof (Nat.div_mod TM 4 ltac:(lia)); lia).
  assert (Hrho_lt : (gt_local_row t tid (4 * g + lane_el) < BM)%nat) by (exact (gt_local_row_bound s t G_geom tid _ Htid_lt He_lt)).
  assert (Hrho_eq : gt_local_row t tid (4 * g + lane_el) = ((tid / 32 / gt_warps_n t) * WM + g * (LM * 4) + (tid mod 32 / LN) * 4 + lane_el)%nat).
  { unfold gt_local_row; fold WM LM LN.
    replace ((4 * g + lane_el) / 4)%nat with g by (rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
    replace ((4 * g + lane_el) mod 4)%nat with lane_el by (rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
    reflexivity. }
  assert (Hsidx_eq : ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4 +
                      (k * AP + g * LM * 4 + lane_el))%nat = ((kt mod 2) * (BK * AP) + k * AP + gt_local_row t tid (4 * g + lane_el))%nat).
  { rewrite Hrho_eq; lia. }
  assert (Hsidx_lt : ((kt mod 2) * (BK * AP) + k * AP + gt_local_row t tid (4 * g + lane_el) < gt_a_scratch t)%nat).
  { unfold gt_a_scratch; fold BK AP.
    pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
    assert (Hk_lt : (k * AP + gt_local_row t tid (4 * g + lane_el) < BK * AP)%nat) by (apply nat_mul_add_lt; unfold AP, gt_a_pitch, gt_apad in *; lia).
    destruct (kt mod 2)%nat as [|[|?]]; lia. }
  assert (Hsidx_bd : Z.of_nat ((kt mod 2) * (BK * AP) + k * AP + gt_local_row t tid (4 * g + lane_el)) < 2^62)
    by (pose proof Hbkap_bd; unfold gt_a_scratch in Hsidx_lt; fold BK AP in Hsidx_lt; lia).
  split_and; try assumption; lia.
Qed.

Lemma ots_compute_bs_load_in_bounds : forall kt k g lane_el,
  (k < BK)%nat -> (g < TN / 4)%nat -> (lane_el < 4)%nat ->
  let e := (4 * g + lane_el)%nat in
  let base := ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)%nat in
  let off := (k * BP + g * LN * 4 + lane_el)%nat in
  let sidx := ((kt mod 2) * (BK * BP) + k * BP + gt_local_col t tid e)%nat in
  (base + off = sidx)%nat /\
  (sidx < ots_b_scratch BT t)%nat /\
  Z.of_nat ((kt mod 2) * (BK * BP)) < 2^62 /\
  Z.of_nat base < 2^62 /\ Z.of_nat off < 2^62 /\ Z.of_nat sidx < 2^62.
Proof.
  intros kt k g lane_el Hk Hg Hl; cbv zeta.
  pose proof TF as Htf.
  assert (He_lt : (4 * g + lane_el < TN)%nat) by (pose proof (Nat.div_mod TN 4 ltac:(lia)); lia).
  assert (Hgam_lt : (gt_local_col t tid (4 * g + lane_el) < BN)%nat) by (exact (gt_local_col_bound s t G_geom tid _ Htid_lt He_lt)).
  assert (Hgam_eq : gt_local_col t tid (4 * g + lane_el) = ((tid / 32 mod gt_warps_n t) * WN + g * (LN * 4) + (tid mod 32 mod LN) * 4 + lane_el)%nat).
  { unfold gt_local_col; fold WN LN.
    replace ((4 * g + lane_el) / 4)%nat with g by (rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
    replace ((4 * g + lane_el) mod 4)%nat with lane_el by (rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
    reflexivity. }
  assert (Hsidx_eq : ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4 +
                      (k * BP + g * LN * 4 + lane_el))%nat = ((kt mod 2) * (BK * BP) + k * BP + gt_local_col t tid (4 * g + lane_el))%nat).
  { rewrite Hgam_eq; lia. }
  assert (Hsidx_lt : ((kt mod 2) * (BK * BP) + k * BP + gt_local_col t tid (4 * g + lane_el) < ots_b_scratch BT t)%nat).
  { rewrite ots_b_scratch_eq; fold BK BP.
    pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
    assert (Hk_lt : (k * BP + gt_local_col t tid (4 * g + lane_el) < BK * BP)%nat) by (pose proof Hbp_range; apply nat_mul_add_lt; lia).
    destruct (kt mod 2)%nat as [|[|?]]; lia. }
  assert (Hsidx_bd : Z.of_nat ((kt mod 2) * (BK * BP) + k * BP + gt_local_col t tid (4 * g + lane_el)) < 2^62)
    by (pose proof Hbkbn_bd; rewrite ots_b_scratch_eq in Hsidx_lt; fold BK BP in Hsidx_lt; lia).
  split_and; try assumption; lia.
Qed.

Lemma ots_load_a_elem_run : forall expected types fa_id base_fn kt k g lane_el env memory,
  (k < BK)%nat -> (g < TM / 4)%nat -> (lane_el < 4)%nat ->
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let rho := gt_local_row t tid e in
  let sidx := ((kt mod 2) * (BK * AP) + k * AP + rho)%nat in
  env id_as = Some (FloatingMemrefBinding Binary32 vas) ->
  env fa_id = index_val (Z.of_nat ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) ->
  b <> id_as -> (b + 1)%nat <> id_as -> (b + 2)%nat <> id_as ->
  b <> fa_id -> (b + 1)%nat <> fa_id ->
  env b = None -> env (b + 1)%nat = None -> env (b + 2)%nat = None ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_load_a_elem plan k fa_id base_fn g lane_el) env memory steps env' memory /\
    run_events steps = [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile kt k rho)] /\
    (length steps <= 3)%nat /\
    env' (b + 2)%nat = f32_val (gt_stage_a s t A_raw kact tile kt k rho) /\
    (forall id, id <> b -> id <> (b + 1)%nat -> id <> (b + 2)%nat -> env' id = env id).
Proof.
  intros expected types fa_id base_fn kt k g lane_el env memory Hk Hg Hl e b rho sidx Has Hfa
    Hb_as Hb1_as Hb2_as Hb_fa Hb1_fa Hfb Hfb1 Hfb2 Hsc Hbuf.
  pose proof TF as Htf.
  assert (He_lt : (e < TM)%nat) by (unfold e; pose proof (Nat.div_mod TM 4 ltac:(lia)); lia).
  assert (Hrho_lt : (rho < BM)%nat) by (exact (gt_local_row_bound s t G_geom tid e Htid_lt He_lt)).
  assert (Hrho_eq : rho = ((tid / 32 / gt_warps_n t) * WM + g * (LM * 4) + (tid mod 32 / LN) * 4 + lane_el)%nat).
  { unfold rho, gt_local_row; fold WM LM LN.
    replace (e / 4)%nat with g by (unfold e; rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
    replace (e mod 4)%nat with lane_el by (unfold e; rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
    reflexivity. }
  assert (Hsidx_eq : ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4 +
                      (k * AP + g * LM * 4 + lane_el))%nat = sidx).
  { unfold sidx; rewrite Hrho_eq; lia. }
  assert (Hsidx_lt : (sidx < gt_a_scratch t)%nat).
  { unfold sidx, gt_a_scratch; fold BK AP.
    pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
    assert (Hk_lt : (k * AP + rho < BK * AP)%nat) by (apply nat_mul_add_lt; unfold AP, gt_a_pitch, gt_apad in *; lia).
    destruct (kt mod 2)%nat as [|[|?]]; lia. }
  assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkap_bd; unfold sidx, gt_a_scratch in Hsidx_lt; fold BK AP in Hsidx_lt; lia).
  assert (Hval_ok : raw_ok (gt_stage_a s t A_raw kact tile kt k rho)).
  { apply gt_stage_a_ok. }
  destruct Hsc as [Has_r _]; destruct Hbuf as [Hbuf_a _].
  unfold ots_s_load_a_elem; fold t AP LM e b.
  eexists; eexists; split_and.
  - eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | exact Hfb] |].
    eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by (intro; apply Hb_fa; symmetry; exact H); exact Hfa | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | rewrite extend_other by lia; exact Hfb1] |].
    rewrite <- Nat2Z.inj_add, Hsidx_eq.
    apply code_run_single; intros rest.
    eapply segment_word_load; [exact checked | exact Has_r | | rewrite !extend_other by (intro; symmetry in H; contradiction); exact Has | apply extend_same | apply Hbuf_a; assumption | apply bind_fresh_extend; rewrite !extend_other by lia; exact Hfb2]; fold t; lia.
  - reflexivity.
  - cbn [app length]; lia.
  - rewrite extend_same, flat_load_binding_word_raw, word_raw_store by exact Hval_ok; reflexivity.
  - intros id H1 H2 H3; rewrite !extend_other by assumption; reflexivity.
Qed.

Lemma ots_load_b_elem_run : forall expected types fb_id base_fn kt k g lane_el env memory,
  (k < BK)%nat -> (g < TN / 4)%nat -> (lane_el < 4)%nat ->
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let gam := gt_local_col t tid e in
  let sidx := ((kt mod 2) * (BK * BP) + k * BP + gam)%nat in
  env id_bs = Some (FloatingMemrefBinding Binary32 vbs) ->
  env fb_id = index_val (Z.of_nat ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) ->
  b <> id_bs -> (b + 1)%nat <> id_bs -> (b + 2)%nat <> id_bs ->
  b <> fb_id -> (b + 1)%nat <> fb_id ->
  env b = None -> env (b + 1)%nat = None -> env (b + 2)%nat = None ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_load_b_elem plan k fb_id base_fn g lane_el) env memory steps env' memory /\
    run_events steps = [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile kt k gam)] /\
    (length steps <= 3)%nat /\
    env' (b + 2)%nat = f32_val (gt_stage_b s t B_raw kact tile kt k gam) /\
    (forall id, id <> b -> id <> (b + 1)%nat -> id <> (b + 2)%nat -> env' id = env id).
Proof.
  intros expected types fb_id base_fn kt k g lane_el env memory Hk Hg Hl e b gam sidx Hbs Hfb
    Hb_bs Hb1_bs Hb2_bs Hb_fb Hb1_fb Hfb0 Hfb1 Hfb2 Hsc Hbuf.
  pose proof TF as Htf.
  assert (He_lt : (e < TN)%nat) by (unfold e; pose proof (Nat.div_mod TN 4 ltac:(lia)); lia).
  assert (Hgam_lt : (gam < BN)%nat) by (exact (gt_local_col_bound s t G_geom tid e Htid_lt He_lt)).
  assert (Hgam_eq : gam = ((tid / 32 mod gt_warps_n t) * WN + g * (LN * 4) + (tid mod 32 mod LN) * 4 + lane_el)%nat).
  { unfold gam, gt_local_col; fold WN LN.
    replace (e / 4)%nat with g by (unfold e; rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
    replace (e mod 4)%nat with lane_el by (unfold e; rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
    reflexivity. }
  assert (Hsidx_eq : ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4 +
                      (k * BP + g * LN * 4 + lane_el))%nat = sidx).
  { unfold sidx; rewrite Hgam_eq; lia. }
  assert (Hsidx_lt : (sidx < ots_b_scratch BT t)%nat).
  { unfold sidx; rewrite ots_b_scratch_eq; fold BK BP.
    pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
    assert (Hk_lt : (k * BP + gam < BK * BP)%nat) by (pose proof Hbp_range; apply nat_mul_add_lt; lia).
    destruct (kt mod 2)%nat as [|[|?]]; lia. }
  assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkbn_bd; unfold sidx in Hsidx_lt; rewrite ots_b_scratch_eq in Hsidx_lt; fold BK BP in Hsidx_lt; lia).
  assert (Hval_ok : raw_ok (gt_stage_b s t B_raw kact tile kt k gam)).
  { apply gt_stage_b_ok. }
  destruct Hsc as [_ [_ [Hbs_r _]]]; destruct Hbuf as [_ Hbuf_b].
  unfold ots_s_load_b_elem; fold t BT BP LN e b.
  eexists; eexists; split_and.
  - eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | exact Hfb0] |].
    eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by (intro; apply Hb_fb; symmetry; exact H); exact Hfb | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | rewrite extend_other by lia; exact Hfb1] |].
    rewrite <- Nat2Z.inj_add, Hsidx_eq.
    apply code_run_single; intros rest.
    eapply segment_word_load; [exact checked | exact Hbs_r | | rewrite !extend_other by (intro; symmetry in H; contradiction); exact Hbs | apply extend_same | apply Hbuf_b; assumption | apply bind_fresh_extend; rewrite !extend_other by lia; exact Hfb2]; fold t BT BP; pose proof Hsidx_lt; lia.
  - reflexivity.
  - cbn [app length]; lia.
  - rewrite extend_same, flat_load_binding_word_raw, word_raw_store by exact Hval_ok; reflexivity.
  - intros id H1 H2 H3; rewrite !extend_other by assumption; reflexivity.
Qed.

(** Run all A fragment loads for a given [k] *)
Lemma ots_load_a_all_run : forall expected types fa_id base_fn kt k env memory,
  (k < BK)%nat ->
  (forall e, (e < TM)%nat -> ((160 * 1000) <= base_fn e)%nat /\ (base_fn e + 4 <= base_fn (S e))%nat) ->
  (fa_id < (160 * 1000))%nat ->
  env id_as = Some (FloatingMemrefBinding Binary32 vas) ->
  env fa_id = index_val (Z.of_nat ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) ->
  (forall id, (base_fn 0 <= id < base_fn TM)%nat -> env id = None) ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps env',
    code_run Index64 cfg context expected types
      (flat_map (fun g => flat_map (ots_s_load_a_elem plan k fa_id base_fn g) (seq 0 4)) (seq 0 (TM / 4)))
      env memory steps env' memory /\
    run_events steps =
      flat_map (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let rho := gt_local_row t tid e in
        let sidx := ((kt mod 2) * (BK * AP) + k * AP + rho)%nat in
        [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile kt k rho)]) (seq 0 4)) (seq 0 (TM / 4)) /\
    (length steps <= 3 * TM)%nat /\
    (forall e, (e < TM)%nat -> env' (base_fn e + 2)%nat = f32_val (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid e))) /\
    (forall id, (id < base_fn 0)%nat \/ (base_fn TM <= id)%nat -> env' id = env id).
Proof.
  intros expected types fa_id base_fn kt k env memory Hk Hmono Hfa_lo Has Hfa Hfr Hsc Hbuf.
  pose proof TF as Htf.
  assert (Htm4 : (4 * (TM / 4) = TM)%nat) by (pose proof (Nat.div_mod TM 4 ltac:(lia)); lia).
  assert (Hbase_le : forall i j, (i <= j)%nat -> (j <= TM)%nat -> (base_fn i <= base_fn j)%nat).
  { intros i j Hij Hj; induction Hij; [lia | destruct (Hmono m ltac:(lia)); lia]. }
  assert (Hbase_lt : forall i j, (i < j)%nat -> (j <= TM)%nat -> (base_fn i + 4 <= base_fn j)%nat).
  { intros i j Hij Hj; destruct (Hmono i ltac:(lia)); pose proof (Hbase_le (S i) j ltac:(lia) Hj); lia. }
  set (inv_g := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < base_fn 0)%nat \/ (base_fn (4 * length done)%nat <= id)%nat -> e id = env id) /\
    (forall idx, (idx < 4 * length done)%nat -> e (base_fn idx + 2)%nat = f32_val (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid idx)))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (fun g => flat_map (ots_s_load_a_elem plan k fa_id base_fn g) (seq 0 4))
    inv_g
    (fun g => flat_map (fun lane_el =>
      let e := (4 * g + lane_el)%nat in
      let rho := gt_local_row t tid e in
      let sidx := ((kt mod 2) * (BK * AP) + k * AP + rho)%nat in
      [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile kt k rho)]) (seq 0 4))
    12%nat (seq 0 (TM / 4)) env memory) as [steps [env' [m' [Hr [He [[-> [Hkeep Hvals]] Hl]]]]]].
  - intros done g after e m Hsplit [-> [Hkeep Hvals]].
    destruct (seq_split 0 (TM / 4) done g after Hsplit) as [Hg [Hg_lt _]].
    assert (Hg_eq : g = length done) by lia; subst g.
    set (inv_l := fun (ldone : list nat) (el : runtime_environment) (ml : byte_memory) =>
      ml = memory /\
      (forall id, (id < base_fn (4 * length done)%nat)%nat \/ (base_fn (4 * length done + length ldone) <= id)%nat -> el id = e id) /\
      (forall l, (l < length ldone)%nat -> el (base_fn (4 * length done + l) + 2)%nat = f32_val (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid (4 * length done + l))))).
    destruct (code_run_items_bounded_in nat Index64 cfg context expected types
      (ots_s_load_a_elem plan k fa_id base_fn (length done))
      inv_l
      (fun lane_el =>
        let e0 := (4 * length done + lane_el)%nat in
        let rho := gt_local_row t tid e0 in
        let sidx := ((kt mod 2) * (BK * AP) + k * AP + rho)%nat in
        [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile kt k rho)])
      3%nat (seq 0 4) e memory) as [st [el' [ml' [Hrl [Hel [[-> [Hkeepl Hvalsl]] Hll]]]]]].
    + intros ldone lane_el lafter el ml Hlsplit [-> [Hkeepl Hvalsl]].
      destruct (seq_split 0 4 ldone lane_el lafter Hlsplit) as [Hl_eq [Hl_lt _]].
      assert (Hl_eq' : lane_el = length ldone) by lia; subst lane_el.
      set (idx := (4 * length done + length ldone)%nat).
      assert (Hidx_lt : (idx < TM)%nat) by (unfold idx; lia).
      destruct (Hmono idx Hidx_lt) as [Hb_ge Hb_step].
      pose proof (Hbase_le 0%nat (4 * length done)%nat ltac:(lia) ltac:(lia)).
      pose proof (Hbase_le (4 * length done)%nat idx ltac:(unfold idx; lia) ltac:(lia)).
      pose proof (Hbase_le (S idx) TM ltac:(lia) ltac:(lia)).
      pose proof (Hmono 0%nat ltac:(lia)).
      destruct (ots_load_a_elem_run expected types fa_id base_fn kt k (length done) (length ldone) el memory
        Hk Hg_lt Hl_lt) as [st1 [el1 [Hr1 [He1 [Hl1 [Hv1 Hk1]]]]]]; try assumption.
      * rewrite Hkeepl by (left; unfold id_as; lia); rewrite Hkeep by (left; unfold id_as; lia); exact Has.
      * rewrite Hkeepl by (left; lia); rewrite Hkeep by (left; lia); exact Hfa.
      * fold idx; unfold id_as; lia.
      * fold idx; unfold id_as; lia.
      * fold idx; unfold id_as; lia.
      * fold idx; lia.
      * fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * exists st1, el1, memory; repeat split; try assumption; try reflexivity.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
           replace (4 * length done + S (length ldone))%nat with (S idx) in Hid by (unfold idx; lia).
           rewrite Hk1 by (fold idx; lia); apply Hkeepl; destruct Hid; [left; lia | right; fold idx; lia].
        -- intros l Hl; rewrite length_app in Hl; cbn [length] in Hl.
           destruct (Nat.eq_dec l (length ldone)) as [-> | Hne]; [exact Hv1|].
           pose proof (Hbase_lt (4 * length done + l)%nat idx ltac:(unfold idx; lia) ltac:(lia)).
           rewrite Hk1 by (fold idx; lia); apply Hvalsl; lia.
    + unfold inv_l; split_and; [reflexivity | intros id _; reflexivity | intros l Hl; cbn in Hl; lia].
    + rewrite length_seq in Hll, Hkeepl, Hvalsl.
      exists st, el', memory; repeat split; try assumption; try reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        replace (4 * (length done + 1))%nat with (4 * length done + 4)%nat in Hid by lia.
        destruct Hid as [Hid | Hid].
        -- pose proof (Hbase_le 0%nat (4 * length done)%nat ltac:(lia) ltac:(lia)).
           rewrite Hkeepl by (left; lia); apply Hkeep; left; exact Hid.
        -- rewrite Hkeepl by (right; exact Hid); apply Hkeep; right.
           pose proof (Hbase_le (4 * length done)%nat (4 * length done + 4)%nat ltac:(lia) ltac:(lia)); lia.
      * intros idx Hidx; rewrite length_app in Hidx; cbn [length] in Hidx.
        destruct (Nat.lt_ge_cases idx (4 * length done)%nat) as [Hlt | Hge].
        -- pose proof (Hbase_lt idx (4 * length done)%nat Hlt ltac:(lia)).
           rewrite Hkeepl by (left; lia); apply Hvals; exact Hlt.
        -- replace idx with (4 * length done + (idx - 4 * length done))%nat by lia.
           apply Hvalsl; lia.
  - unfold inv_g; split_and; [reflexivity | intros id _; reflexivity | intros idx Hidx; cbn in Hidx; lia].
  - rewrite length_seq, Htm4 in Hkeep, Hvals; rewrite length_seq in Hl.
    exists steps, env'; repeat split; try assumption; lia.
Qed.

(** Run all B fragment loads for a given [k] *)
Lemma ots_load_b_all_run : forall expected types fb_id base_fn kt k env memory,
  (k < BK)%nat ->
  (forall e, (e < TN)%nat -> ((160 * 1000) <= base_fn e)%nat /\ (base_fn e + 4 <= base_fn (S e))%nat) ->
  (fb_id < (160 * 1000))%nat ->
  env id_bs = Some (FloatingMemrefBinding Binary32 vbs) ->
  env fb_id = index_val (Z.of_nat ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) ->
  (forall id, (base_fn 0 <= id < base_fn TN)%nat -> env id = None) ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps env',
    code_run Index64 cfg context expected types
      (flat_map (fun g => flat_map (ots_s_load_b_elem plan k fb_id base_fn g) (seq 0 4)) (seq 0 (TN / 4)))
      env memory steps env' memory /\
    run_events steps =
      flat_map (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let gam := gt_local_col t tid e in
        let sidx := ((kt mod 2) * (BK * BP) + k * BP + gam)%nat in
        [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile kt k gam)]) (seq 0 4)) (seq 0 (TN / 4)) /\
    (length steps <= 3 * TN)%nat /\
    (forall e, (e < TN)%nat -> env' (base_fn e + 2)%nat = f32_val (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid e))) /\
    (forall id, (id < base_fn 0)%nat \/ (base_fn TN <= id)%nat -> env' id = env id).
Proof.
  intros expected types fb_id base_fn kt k env memory Hk Hmono Hfb_lo Hbs Hfb Hfr Hsc Hbuf.
  pose proof TF as Htf.
  assert (Htn4 : (4 * (TN / 4) = TN)%nat) by (pose proof (Nat.div_mod TN 4 ltac:(lia)); lia).
  assert (Hbase_le : forall i j, (i <= j)%nat -> (j <= TN)%nat -> (base_fn i <= base_fn j)%nat).
  { intros i j Hij Hj; induction Hij; [lia | destruct (Hmono m ltac:(lia)); lia]. }
  assert (Hbase_lt : forall i j, (i < j)%nat -> (j <= TN)%nat -> (base_fn i + 4 <= base_fn j)%nat).
  { intros i j Hij Hj; destruct (Hmono i ltac:(lia)); pose proof (Hbase_le (S i) j ltac:(lia) Hj); lia. }
  set (inv_g := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < base_fn 0)%nat \/ (base_fn (4 * length done)%nat <= id)%nat -> e id = env id) /\
    (forall idx, (idx < 4 * length done)%nat -> e (base_fn idx + 2)%nat = f32_val (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid idx)))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (fun g => flat_map (ots_s_load_b_elem plan k fb_id base_fn g) (seq 0 4))
    inv_g
    (fun g => flat_map (fun lane_el =>
      let e := (4 * g + lane_el)%nat in
      let gam := gt_local_col t tid e in
      let sidx := ((kt mod 2) * (BK * BP) + k * BP + gam)%nat in
      [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile kt k gam)]) (seq 0 4))
    12%nat (seq 0 (TN / 4)) env memory) as [steps [env' [m' [Hr [He [[-> [Hkeep Hvals]] Hl]]]]]].
  - intros done g after e m Hsplit [-> [Hkeep Hvals]].
    destruct (seq_split 0 (TN / 4) done g after Hsplit) as [Hg [Hg_lt _]].
    assert (Hg_eq : g = length done) by lia; subst g.
    set (inv_l := fun (ldone : list nat) (el : runtime_environment) (ml : byte_memory) =>
      ml = memory /\
      (forall id, (id < base_fn (4 * length done)%nat)%nat \/ (base_fn (4 * length done + length ldone) <= id)%nat -> el id = e id) /\
      (forall l, (l < length ldone)%nat -> el (base_fn (4 * length done + l) + 2)%nat = f32_val (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid (4 * length done + l))))).
    destruct (code_run_items_bounded_in nat Index64 cfg context expected types
      (ots_s_load_b_elem plan k fb_id base_fn (length done))
      inv_l
      (fun lane_el =>
        let e0 := (4 * length done + lane_el)%nat in
        let gam := gt_local_col t tid e0 in
        let sidx := ((kt mod 2) * (BK * BP) + k * BP + gam)%nat in
        [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile kt k gam)])
      3%nat (seq 0 4) e memory) as [st [el' [ml' [Hrl [Hel [[-> [Hkeepl Hvalsl]] Hll]]]]]].
    + intros ldone lane_el lafter el ml Hlsplit [-> [Hkeepl Hvalsl]].
      destruct (seq_split 0 4 ldone lane_el lafter Hlsplit) as [Hl_eq [Hl_lt _]].
      assert (Hl_eq' : lane_el = length ldone) by lia; subst lane_el.
      set (idx := (4 * length done + length ldone)%nat).
      assert (Hidx_lt : (idx < TN)%nat) by (unfold idx; lia).
      destruct (Hmono idx Hidx_lt) as [Hb_ge Hb_step].
      pose proof (Hbase_le 0%nat (4 * length done)%nat ltac:(lia) ltac:(lia)).
      pose proof (Hbase_le (4 * length done)%nat idx ltac:(unfold idx; lia) ltac:(lia)).
      pose proof (Hbase_le (S idx) TN ltac:(lia) ltac:(lia)).
      pose proof (Hmono 0%nat ltac:(lia)).
      destruct (ots_load_b_elem_run expected types fb_id base_fn kt k (length done) (length ldone) el memory
        Hk Hg_lt Hl_lt) as [st1 [el1 [Hr1 [He1 [Hl1 [Hv1 Hk1]]]]]]; try assumption.
      * rewrite Hkeepl by (left; unfold id_bs; lia); rewrite Hkeep by (left; unfold id_bs; lia); exact Hbs.
      * rewrite Hkeepl by (left; lia); rewrite Hkeep by (left; lia); exact Hfb.
      * fold idx; unfold id_bs; lia.
      * fold idx; unfold id_bs; lia.
      * fold idx; unfold id_bs; lia.
      * fold idx; lia.
      * fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * rewrite Hkeepl by (right; fold idx; lia); rewrite Hkeep by (right; fold idx; lia); apply Hfr; fold idx; lia.
      * exists st1, el1, memory; repeat split; try assumption; try reflexivity.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
           replace (4 * length done + S (length ldone))%nat with (S idx) in Hid by (unfold idx; lia).
           rewrite Hk1 by (fold idx; lia); apply Hkeepl; destruct Hid; [left; lia | right; fold idx; lia].
        -- intros l Hl; rewrite length_app in Hl; cbn [length] in Hl.
           destruct (Nat.eq_dec l (length ldone)) as [-> | Hne]; [exact Hv1|].
           pose proof (Hbase_lt (4 * length done + l)%nat idx ltac:(unfold idx; lia) ltac:(lia)).
           rewrite Hk1 by (fold idx; lia); apply Hvalsl; lia.
    + unfold inv_l; split_and; [reflexivity | intros id _; reflexivity | intros l Hl; cbn in Hl; lia].
    + rewrite length_seq in Hll, Hkeepl, Hvalsl.
      exists st, el', memory; repeat split; try assumption; try reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
        replace (4 * (length done + 1))%nat with (4 * length done + 4)%nat in Hid by lia.
        destruct Hid as [Hid | Hid].
        -- pose proof (Hbase_le 0%nat (4 * length done)%nat ltac:(lia) ltac:(lia)).
           rewrite Hkeepl by (left; lia); apply Hkeep; left; exact Hid.
        -- rewrite Hkeepl by (right; exact Hid); apply Hkeep; right.
           pose proof (Hbase_le (4 * length done)%nat (4 * length done + 4)%nat ltac:(lia) ltac:(lia)); lia.
      * intros idx Hidx; rewrite length_app in Hidx; cbn [length] in Hidx.
        destruct (Nat.lt_ge_cases idx (4 * length done)%nat) as [Hlt | Hge].
        -- pose proof (Hbase_lt idx (4 * length done)%nat Hlt ltac:(lia)).
           rewrite Hkeepl by (left; lia); apply Hvals; exact Hlt.
        -- replace idx with (4 * length done + (idx - 4 * length done))%nat by lia.
           apply Hvalsl; lia.
  - unfold inv_g; split_and; [reflexivity | intros id _; reflexivity | intros idx Hidx; cbn in Hidx; lia].
  - rewrite length_seq, Htn4 in Hkeep, Hvals; rewrite length_seq in Hl.
    exists steps, env'; repeat split; try assumption; lia.
Qed.

(** Run all [NA] arithmetic steps for a given [k] *)
Lemma ots_arith_all_run : forall expected types (id_mul_fn id_acc_fn ael_fn bel_fn acc_in_fn : nat -> nat)
    (acc_in_val : nat -> Z) kt k env memory,
  (k < BK)%nat ->
  (forall q, (q < NA)%nat -> env (ael_fn (q / TN)%nat) = f32_val (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid (q / TN)%nat))) ->
  (forall q, (q < NA)%nat -> env (bel_fn (q mod TN)%nat) = f32_val (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid (q mod TN)%nat))) ->
  (forall q, (q < NA)%nat -> env (acc_in_fn q) = f32_val (acc_in_val q) /\ raw_ok (acc_in_val q)) ->
  (forall q, (q < NA)%nat -> id_acc_fn q = (id_mul_fn q + 1)%nat /\ (id_mul_fn q + 2 <= id_mul_fn (S q))%nat) ->
  (forall q, (q < NA)%nat -> (ael_fn (q / TN)%nat < id_mul_fn 0%nat)%nat /\ (bel_fn (q mod TN)%nat < id_mul_fn 0%nat)%nat /\ (acc_in_fn q < id_mul_fn 0%nat)%nat) ->
  (forall id, (id_mul_fn 0%nat <= id < id_mul_fn NA)%nat -> env id = None) ->
  exists steps env',
    code_run Index64 cfg context expected types
      (flat_map (fun q => ots_s_arith_step (gt_arith s) (id_mul_fn q) (id_acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q)) (seq 0 NA))
      env memory steps env' memory /\
    run_events steps = [] /\
    (length steps <= 2 * NA)%nat /\
    (forall q, (q < NA)%nat ->
      env' (id_acc_fn q) = f32_val (gt_step s (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid (q / TN)%nat))
                                              (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid (q mod TN)%nat))
                                              (acc_in_val q))) /\
    (forall id, (id < id_mul_fn 0%nat)%nat \/ (id_mul_fn NA <= id)%nat -> env' id = env id).
Proof.
  intros expected types id_mul_fn id_acc_fn ael_fn bel_fn acc_in_fn acc_in_val kt k env memory
    Hk Hael Hbel Hacc Hmono Hbelow Hfr.
  assert (Hle : forall i j, (i <= j)%nat -> (j <= NA)%nat -> (id_mul_fn i <= id_mul_fn j)%nat).
  { intros i j Hij Hj; induction Hij; [lia | destruct (Hmono m ltac:(lia)); lia]. }
  assert (Hlt : forall i j, (i < j)%nat -> (j <= NA)%nat -> (id_mul_fn i + 2 <= id_mul_fn j)%nat).
  { intros i j Hij Hj; destruct (Hmono i ltac:(lia)); pose proof (Hle (S i) j ltac:(lia) Hj); lia. }
  set (inv := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < id_mul_fn 0%nat)%nat \/ (id_mul_fn (length done) <= id)%nat -> e id = env id) /\
    (forall q, (q < length done)%nat ->
      e (id_acc_fn q) = f32_val (gt_step s (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid (q / TN)%nat))
                                           (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid (q mod TN)%nat))
                                           (acc_in_val q)))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (fun q => ots_s_arith_step (gt_arith s) (id_mul_fn q) (id_acc_fn q) (ael_fn (q / TN)%nat) (bel_fn (q mod TN)%nat) (acc_in_fn q))
    inv (fun _ => []) 2%nat (seq 0 NA) env memory) as [steps [env' [m' [Hr [He [[-> [Hkeep Hvals]] Hl]]]]]].
  - intros done q after e m Hsplit [-> [Hkeep Hvals]].
    destruct (seq_split 0 NA done q after Hsplit) as [Hq [Hq_lt _]].
    assert (Hq_eq : q = length done) by lia; subst q.
    destruct (Hmono (length done) Hq_lt) as [Hacc_eq Hstep].
    destruct (Hbelow (length done) Hq_lt) as [Ha_lo [Hb_lo Hc_lo]].
    destruct (Hacc (length done) Hq_lt) as [Hc_val Hc_ok].
    pose proof (Hle 0%nat (length done) ltac:(lia) ltac:(lia)).
    pose proof (Hle (S (length done)) NA ltac:(lia) ltac:(lia)).
    destruct (code_run_ots_arith_step cfg limits launch checked expected types s
      (id_mul_fn (length done)) (id_acc_fn (length done)) (ael_fn (length done / TN)%nat) (bel_fn (length done mod TN)%nat) (acc_in_fn (length done))
      (gt_stage_a s t A_raw kact tile kt k (gt_local_row t tid (length done / TN)%nat))
      (gt_stage_b s t B_raw kact tile kt k (gt_local_col t tid (length done mod TN)%nat))
      (acc_in_val (length done)) e memory Harith) as [st [e' [Hr1 [He1 [Hl1 [Hv1 Hk1]]]]]].
    + rewrite Hkeep by (left; exact Ha_lo); apply Hael; exact Hq_lt.
    + rewrite Hkeep by (left; exact Hb_lo); apply Hbel; exact Hq_lt.
    + rewrite Hkeep by (left; exact Hc_lo); exact Hc_val.
    + apply gt_stage_a_ok.
    + apply gt_stage_b_ok.
    + exact Hc_ok.
    + rewrite Hkeep by (right; lia); apply Hfr; lia.
    + rewrite Hkeep by (right; lia); apply Hfr; lia.
    + lia.
    + lia.
    + exists st, e', memory; unfold inv; split_and; try assumption; try reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
        rewrite Hk1 by lia; apply Hkeep; destruct Hid; [left; exact H1 | right; lia].
      * intros q Hq; rewrite length_app in Hq; cbn [length] in Hq.
        destruct (Nat.eq_dec q (length done)) as [-> | Hne]; [exact Hv1|].
        destruct (Hmono q ltac:(lia)); pose proof (Hlt q (length done) ltac:(lia) ltac:(lia)).
        rewrite Hk1 by lia; apply Hvals; lia.
  - unfold inv; split_and; [reflexivity | intros id _; reflexivity | intros q Hq; cbn in Hq; lia].
  - rewrite length_seq in Hkeep, Hvals, Hl.
    assert (Hnil : flat_map (fun _ : nat => @nil byte_access_event) (seq 0 NA) = []).
    { generalize (seq 0 NA); intro l; clear; induction l; [reflexivity | exact IHl]. }
    rewrite Hnil in He.
    exists steps, env'; split_and; assumption.
Qed.

Lemma ots_setup_keep : forall env env',
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  (forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs -> env' id = env id) ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env' id else None).
Proof.
  intros env env' Hset Same; eapply ots_setup_env_ext; [exact Hset | intros id].
  destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [|rewrite E; reflexivity].
  rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Same by tauto; reflexivity.
Qed.

(** The loop body: [ots_main_control], the k-steps, the store and the fetch. *)
Lemma ots_main_control_run : forall expected types kt env memory,
  (kt < FULL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_main_t = index_val (Z.of_nat kt) ->
  (forall id, (101 <= id < (10 * 1000))%nat -> env id = None) ->
  exists e1,
    code_run Index64 cfg context expected types ots_s_main_control env memory (repeat None 9) e1 memory /\
    e1 id_m_nao = index_val (Z.of_nat ((S kt mod 2) * (BK * AP))) /\
    e1 id_m_nbo = index_val (Z.of_nat ((S kt mod 2) * (BK * BP))) /\
    e1 id_m_next = index_val (Z.of_nat (S (S kt))) /\
    e1 id_m_next_ok = flag_val (Nat.leb (S (S kt)) FULL) /\
    e1 id_m_fa = index_val (Z.of_nat ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) /\
    e1 id_m_fb = index_val (Z.of_nat ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) /\
    (forall id, (id < 101)%nat \/ (110 <= id)%nat -> e1 id = env id).
Proof.
  intros expected types kt env memory Hkt Hset Ht Hfr_c; unfold ots_s_main_control.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle; pose proof Hap_bd as Hap; pose proof Hbn_bd as Hbn.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  pose proof (ots_parity_flip kt) as [_ Hpar_flip].
  pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)) as Hmod2.
  pose proof Hbkap_bd; pose proof Hbkbn_bd; pose proof Hbm_bd; pose proof Hbn_bd.
    assert (Hmod_ap : Z.of_nat (kt mod 2) * Z.of_nat (BK * AP) < 2^64) by (destruct (kt mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_bn : Z.of_nat (kt mod 2) * Z.of_nat (BK * BP) < 2^64) by (destruct (kt mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_ap_le : Z.of_nat (kt mod 2 * (BK * AP)) <= Z.of_nat (BK * AP)) by (destruct (kt mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_bn_le : Z.of_nat (kt mod 2 * (BK * BP)) <= Z.of_nat (BK * BP)) by (destruct (kt mod 2)%nat as [|[|?]]; lia).
    assert (Hsub_ap : Z.of_nat (BK * AP) - Z.of_nat (kt mod 2 * (BK * AP)) = Z.of_nat ((S kt mod 2) * (BK * AP))).
    { destruct (kt mod 2)%nat as [|[|?]] eqn:E; [replace (S kt mod 2)%nat with 1%nat by lia | replace (S kt mod 2)%nat with 0%nat by lia | lia]; lia. }
    assert (Hsub_bn : Z.of_nat (BK * BP) - Z.of_nat (kt mod 2 * (BK * BP)) = Z.of_nat ((S kt mod 2) * (BK * BP))).
    { destruct (kt mod 2)%nat as [|[|?]] eqn:E; [replace (S kt mod 2)%nat with 1%nat by lia | replace (S kt mod 2)%nat with 0%nat by lia | lia]; lia. }
    assert (Hfa0_bd : Z.of_nat ((tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4) < 2^30).
    { pose proof (gt_local_row_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlr0; unfold gt_local_row in Hlr0; fold WM LM LN in Hlr0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlr0 by lia; lia. }
    assert (Hfb0_bd : Z.of_nat ((tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4) < 2^30).
    { pose proof (gt_local_col_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlc0; unfold gt_local_col in Hlc0; fold WN LN in Hlc0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlc0 by lia; lia. }
    eexists; split_and.
    - change (repeat (@None byte_access_event) 9) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | exact Ht | rewrite <- (Hget id_two ltac:(id_lia)); exact (oset_two _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | apply Hfr_c; id_lia] |].
      change 2 with (Z.of_nat 2); rewrite Z_of_nat_mod by lia.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | apply extend_same | rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkap ltac:(id_lia)); exact (oset_c_bkap _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK AP; lia | fold t BK AP; lia | rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK AP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkbn ltac:(id_lia)); exact (oset_c_bkbn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK BN BT BP; lia | fold t BK BN BT BP; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK BN BT BP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_sub; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkap ltac:(id_lia)); exact (oset_c_bkap _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold t BK AP; lia | fold t BK AP; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK AP; rewrite Hsub_ap.
      eapply code_run_cons; [intros rest; eapply segment_sub; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkbn ltac:(id_lia)); exact (oset_c_bkbn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | repeat rewrite extend_other by id_lia; apply extend_same | fold t BK BN BT BP; lia | fold t BK BN BT BP; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK BN BT BP; rewrite Hsub_bn.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; exact Ht | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_two ltac:(id_lia)); exact (oset_two _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      replace (Z.of_nat kt + 2) with (Z.of_nat (S (S kt))) by lia.
      eapply code_run_cons; [intros rest; eapply segment_ule; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_full ltac:(id_lia)); exact (oset_full _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK FULL; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK FULL; rewrite Z_leb_nat.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fa0 ltac:(id_lia)); exact (oset_fa0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | repeat rewrite extend_other by id_lia; apply extend_same | fold t WM LN; lia | lia | fold t WM LN; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t WM LN.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fb0 ltac:(id_lia)); exact (oset_fb0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | repeat rewrite extend_other by id_lia; apply extend_same | fold t WN LN; lia | lia | fold t WN LN; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia].
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - rewrite extend_other by id_lia; rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; fold t WM LN; lia.
    - fold t WN LN; rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; fold t WN LN; lia.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity.
Qed.

Lemma ots_k_steps_run : forall expected types kt env memory,
  (kt < FULL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_m_fa = index_val (Z.of_nat ((kt mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) ->
  env id_m_fb = index_val (Z.of_nat ((kt mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) ->
  (forall q, (q < NA)%nat -> env (id_main_carry_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid kt q)) ->
  (forall id, ((160 * 1000) <= id < (200 * 1000))%nat -> env id = None) ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps env',
    code_run Index64 cfg context expected types (flat_map (ots_s_main_k_step plan) (seq 0 BK)) env memory steps env' memory /\
    run_events steps = flat_map (ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid kt) (seq 0 BK) /\
    (length steps <= BK * ots_k_step_fuel t)%nat /\
    (forall q, (q < NA)%nat -> env' (id_m_acc_step (BK - 1) q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid (S kt) q)) /\
    (forall id, (id < (160 * 1000))%nat \/ ((200 * 1000) <= id)%nat -> env' id = env id).
Proof.
  intros expected types kt env memory Hkt Hset Hfa Hfb Hacc Hfr_k Hsc Hbuf.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle; pose proof Hap_bd as Hap; pose proof Hbn_bd as Hbn.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  set (step_val := fun (m q : nat) =>
    fold_left (fun acc' k' =>
      gt_step s (gt_stage_a s t A_raw kact tile kt k' (gt_local_row t tid (q / TN)))
                (gt_stage_b s t B_raw kact tile kt k' (gt_local_col t tid (q mod TN))) acc')
      (seq 0 m) (ots_acc_word s t A_raw B_raw kact tile tid kt q)).
  assert (Hstep_val_ok : forall m q, raw_ok (step_val m q)).
  { intros m q; unfold step_val; induction m as [|m IH]; [apply ots_acc_word_ok|].
    rewrite seq_S, fold_left_app; cbn [fold_left]; apply gt_step_raw_ok; try assumption.
    - apply gt_stage_a_ok.
    - apply gt_stage_b_ok. }
  set (inv_k := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < (160 * 1000))%nat \/ ((200 * 1000) <= id)%nat -> e id = env id) /\
    (forall k' id, (length done <= k' < BK)%nat ->
      ((id_m_a_base k' 0 <= id < id_m_a_base k' TM)%nat \/
       (id_m_b_base k' 0 <= id < id_m_b_base k' TN)%nat \/
       (id_m_mul k' 0 <= id < id_m_mul k' NA)%nat) -> e id = None) /\
    (forall q, (q < NA)%nat ->
      e (match length done with O => id_main_carry_acc q | S k' => id_m_acc_step k' q end) = f32_val (step_val (length done) q))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (ots_s_main_k_step plan) inv_k
    (ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid kt)
    (ots_k_step_fuel t) (seq 0 BK) env memory) as [sk [ek [mk [Hr_k [He_k [[-> [Hkeep_k [_ Hvals_k]]] Hl_k]]]]]].
  - intros done k after e m Hsplit [-> [Hkeep [Hfr Hvals]]].
    destruct (seq_split 0 BK done k after Hsplit) as [Hk_eq [Hk_lt _]].
    assert (Hk' : k = length done) by lia; subst k.
    set (k := length done) in *.
    (* A loads *)
    destruct (ots_load_a_all_run expected types id_m_fa (id_m_a_base k) kt k e memory Hk_lt)
      as [sa [ea1 [Hra [Hea1 [Hla [Hva Hka]]]]]]; try assumption.
    + intros idx Hidx; unfold id_m_a_base; lia.
    + unfold id_m_fa; lia.
    + rewrite Hkeep by (left; unfold id_as; lia);
      rewrite <- (Hget id_as ltac:(right; left; reflexivity)); exact (oset_as _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + rewrite Hkeep by (left; unfold id_m_fa; lia); exact Hfa.
    + intros id Hid; apply (Hfr k id ltac:(lia)); left; exact Hid.
    (* B loads *)
    + destruct (ots_load_b_all_run expected types id_m_fb (id_m_b_base k) kt k ea1 memory Hk_lt)
        as [sb [eb1 [Hrb [Heb1 [Hlb [Hvb Hkb]]]]]]; try assumption.
      * intros idx Hidx; unfold id_m_b_base; lia.
      * unfold id_m_fb; lia.
      * rewrite Hka by (left; unfold id_m_a_base, id_bs; lia); rewrite Hkeep by (left; unfold id_bs; lia);
        rewrite <- (Hget id_bs ltac:(right; right; reflexivity)); exact (oset_bs _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * rewrite Hka by (left; unfold id_m_a_base, id_m_fb; lia); rewrite Hkeep by (left; unfold id_m_fb; lia); exact Hfb.
      * intros id Hid; rewrite Hka by (right; unfold id_m_a_base, id_m_b_base in *; lia); apply (Hfr k id ltac:(lia)); right; left; exact Hid.
      (* Arith *)
      * set (acc_in_fn := fun q => match k with O => id_main_carry_acc q | S k' => id_m_acc_step k' q end).
        destruct (ots_arith_all_run expected types (id_m_mul k) (id_m_acc_step k) (id_m_ael k) (id_m_bel k) acc_in_fn (step_val k) kt k eb1 memory Hk_lt)
          as [sc [ec1 [Hrc [Hec1 [Hlc [Hvc Hkc]]]]]].
        -- intros q Hq; assert (Hqt : (q / TN < TM)%nat) by (apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in *; lia).
           rewrite Hkb by (left; unfold id_m_ael, id_m_b_base; lia); apply Hva; exact Hqt.
        -- intros q Hq; assert (Hqm : (q mod TN < TN)%nat) by (apply Nat.mod_upper_bound; lia).
           apply Hvb; exact Hqm.
        -- intros q Hq; split; [| apply Hstep_val_ok].
           rewrite Hkb by (unfold acc_in_fn; destruct k; [left; id_lia | right; id_lia]).
           rewrite Hka by (unfold acc_in_fn; destruct k; [left; id_lia | right; id_lia]).
           apply Hvals; exact Hq.
        -- intros q Hq; id_lia.
        -- intros q Hq; assert (q / TN < TM)%nat by (apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in *; lia);
           assert (q mod TN < TN)%nat by (apply Nat.mod_upper_bound; lia); unfold acc_in_fn; destruct k; id_lia.
        -- intros id Hid; rewrite Hkb by (right; unfold id_m_b_base, id_m_mul in *; lia); rewrite Hka by (right; unfold id_m_a_base, id_m_mul in *; lia).
           apply (Hfr k id ltac:(lia)); right; right; exact Hid.
        -- exists (sa ++ sb ++ sc), ec1, memory; unfold inv_k; split_and; try reflexivity.
           ++ unfold ots_s_main_k_step; fold s t BK TM TN NA.
              eapply code_run_app; [exact Hra | eapply code_run_app; [exact Hrb | exact Hrc]].
           ++ rewrite !run_events_app, Hea1, Heb1, Hec1, app_nil_r; reflexivity.
           ++ intros id Hid; rewrite Hkc, Hkb, Hka by (unfold id_m_a_base, id_m_b_base, id_m_mul in *; lia); apply Hkeep; exact Hid.
           ++ intros k' id Hk'' Hid; rewrite length_app in Hk''; cbn [length] in Hk''.
              rewrite Hkc, Hkb, Hka by (unfold id_m_a_base, id_m_b_base, id_m_mul in *; lia).
              apply (Hfr k' id ltac:(lia) Hid).
           ++ intros q Hq; rewrite length_app; cbn [length]; rewrite Nat.add_1_r; fold k.
              rewrite Hvc by exact Hq; unfold step_val; rewrite seq_S, fold_left_app; cbn [fold_left]; reflexivity.
           ++ rewrite !length_app; unfold ots_k_step_fuel; fold TM TN NA; lia.
  - unfold inv_k; repeat split; try reflexivity.
    + intros k' id Hk' Hid;
      apply Hfr_k; unfold id_m_a_base, id_m_b_base, id_m_mul in *; lia.
    + intros q Hq; cbn [length]; apply Hacc; exact Hq.
  - rewrite length_seq in Hvals_k, Hl_k.
    exists sk, ek; split; [exact Hr_k | split; [exact He_k | split; [lia | split; [|exact Hkeep_k]]]].
    intros q Hq; specialize (Hvals_k q Hq).
      destruct BK as [|BK'] eqn:Ebk; [lia|].
      replace (S BK' - 1)%nat with BK' by lia; rewrite Hvals_k.
      f_equal; unfold ots_acc_word; rewrite seq_S, fold_left_app; cbn [fold_left].
      unfold gt_window, step_val; fold TN; f_equal; f_equal.
      unfold gt_k_count; fold BK; rewrite Ebk.
      assert (Hfull_lt : (kt * S BK' + S BK' <= kact)%nat) by (rewrite <- Ebk; assert ((kt + 1) * BK <= FULL * BK)%nat by (apply Nat.mul_le_mono_r; lia); lia).
      lia.
Qed.

(** A store into the buffer of k-tile [S kt] leaves the buffer of [kt] as it was. *)
Lemma ots_buf_store_a : forall kt position raw memory,
  view_allocation vas <> view_allocation vbs ->
  ((S kt mod 2) * (BK * AP) <= position < (S kt mod 2) * (BK * AP) + BK * AP)%nat ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt (store_word memory (view_allocation vas) (Z.of_nat position) (flat_store_bytes cfg raw)).
Proof.
  intros kt position raw memory Hne Hpos [Ha Hb]; pose proof TF as Htf; pose proof (ots_parity_flip kt) as Hflip; pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
  split; intros k x Hk Hx; (apply word_at_store_other; [apply store_bytes_shape | | first [apply Ha | apply Hb]; assumption]).
  - right.
    assert (Hlt : (k * AP + x < BK * AP)%nat) by (assert (Hrho : (x < BM)%nat) by exact Hx; apply nat_mul_add_lt; [rewrite Nat.add_1_r; exact Hk | unfold AP, gt_a_pitch, gt_apad; fold BM; lia]).
    fold s t BK AP; assert (Hmod : (kt mod 2 = 0 /\ S kt mod 2 = 1 \/ kt mod 2 = 1 /\ S kt mod 2 = 0)%nat) by lia.
    destruct Hmod as [[E1 E2] | [E1 E2]]; rewrite E1; rewrite E2 in Hpos; lia.
  - left; intros E; apply Hne; symmetry; exact E.
Qed.

Lemma ots_buf_store_b : forall kt position raw memory,
  view_allocation vas <> view_allocation vbs ->
  ((S kt mod 2) * (BK * BP) <= position < (S kt mod 2) * (BK * BP) + BK * BP)%nat ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt (store_word memory (view_allocation vbs) (Z.of_nat position) (flat_store_bytes cfg raw)).
Proof.
  intros kt position raw memory Hne Hpos [Ha Hb]; pose proof TF as Htf; pose proof (ots_parity_flip kt) as Hflip; pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)).
  split; intros k x Hk Hx; (apply word_at_store_other; [apply store_bytes_shape | | first [apply Ha | apply Hb]; assumption]).
  - left; exact Hne.
  - right.
    assert (Hlt : (k * BP + x < BK * BP)%nat) by (assert (Hgam : (x < BN)%nat) by exact Hx; pose proof Hbp_range; apply nat_mul_add_lt; [rewrite Nat.add_1_r; exact Hk | lia]).
    fold s t BK BT BP; assert (Hmod : (kt mod 2 = 0 /\ S kt mod 2 = 1 \/ kt mod 2 = 1 /\ S kt mod 2 = 0)%nat) by lia.
    destruct Hmod as [[E1 E2] | [E1 E2]]; rewrite E1; rewrite E2 in Hpos; lia.
Qed.

Lemma ots_main_store_held_run : forall expected types kt env memory,
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_m_nao = index_val (Z.of_nat ((S kt mod 2) * (BK * AP))) ->
  env id_m_nbo = index_val (Z.of_nat ((S kt mod 2) * (BK * BP))) ->
  (forall q, (q < NL)%nat -> env (id_main_carry_held q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q)) ->
  (forall id, ((110 * 1000) <= id < (115 * 1000))%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  exists steps env' memory',
    code_run Index64 cfg context expected types (ots_s_main_store_held plan) env memory steps env' memory' /\
    run_events steps = flat_map (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid (S kt mod 2) (S kt)) (seq 0 NL) /\
    (length steps <= 4 * NL)%nat /\
    memory_headers_equal memory memory' /\
    ots_a_ready plan cfg owner va da ba ea A_bytes memory' /\
    ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory' /\
    ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory' /\
    (view_allocation vas <> view_allocation vbs -> ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory -> ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory') /\
    (forall id, (id < (110 * 1000))%nat \/ ((115 * 1000) <= id)%nat -> env' id = env id).
Proof.
  intros expected types kt env memory Hset Hnao Hnbo Hheld Hfr Ha Hb Hsc.
  pose proof TF as Htf; pose proof OSG as Hosg; pose proof Hap_bd as Hap; pose proof Hbn_bd as Hbn.
  pose proof (Nat.mod_upper_bound (S kt) 2 ltac:(lia)) as Hmod2.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  set (inv := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    (forall id, (id < (110 * 1000))%nat \/ (id_m_store_base (length done) <= id)%nat -> e id = env id) /\
    memory_headers_equal memory m /\
    ots_a_ready plan cfg owner va da ba ea A_bytes m /\
    ots_b_ready plan cfg owner vb db bb eb B_bytes kact m /\
    ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs m /\
    (view_allocation vas <> view_allocation vbs -> ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory -> ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt m)).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (ots_s_main_store_item plan) inv
    (ots_store_item_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid (S kt mod 2) (S kt))
    4%nat (seq 0 NL) env memory) as [steps [env' [m' [Hr [He [[Hkeep [Hhd [Ha' [Hb' [Hsc' Hbuf']]]]] Hl]]]]]].
  - intros done q after e m Hsplit [Hkeep [Hhd [Ha' [Hb' [[Has_r [Has_w [Hbs_r Hbs_w]]] Hbuf']]]]].
    destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
    rewrite Nat.add_0_l in Hq_eq; subst q.
    set (q := length done) in *; set (b := id_m_store_base q) in *.
    unfold ots_s_main_store_item, ots_store_item_events; fold s t BK AP BN AKW APR BW BQ ACOUNT NL b.
    destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
    + destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [_ [_ Hash_lt]].
      assert (Hsidx_eq : ((tid mod AKW) * AP + tid / AKW +
                          (OtsNormalized.ots_a_row t q * APR + ots_a_group t q * AKW * AP) +
                          (S kt mod 2) * (BK * AP))%nat =
                         ((S kt mod 2) * (BK * AP) + OtsStaging.ots_a_shared t tid q)%nat).
      { unfold OtsStaging.ots_a_shared, OtsStaging.ots_a_k, OtsStaging.ots_a_row, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR AP BK; ring. }
      set (sidx := ((S kt mod 2) * (BK * AP) + OtsStaging.ots_a_shared t tid q)%nat).
      set (raw := ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q).
      assert (Hsidx_lt : (sidx < gt_a_scratch t)%nat) by (unfold sidx, gt_a_scratch; fold BK AP; destruct (S kt mod 2)%nat as [|[|?]]; lia).
      assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkap_bd; unfold sidx, gt_a_scratch in Hsidx_lt; fold BK AP in Hsidx_lt; lia).
      eexists; eexists; exists (store_word m (view_allocation vas) (Z.of_nat sidx) (flat_store_bytes cfg raw)).
      unfold inv; split_and.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite <- (Hget id_as0 ltac:(id_lia)); exact (oset_as0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t AKW AP; lia | rewrite extend_other by lia; rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        fold t AKW AP; rewrite <- Nat2Z.inj_add.
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hnao | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        rewrite <- Nat2Z.inj_add, Hsidx_eq.
        apply code_run_single; intros rest.
        eapply segment_word_store; [exact checked | exact Has_w | fold t; lia | apply ots_held_word_ok | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite <- (Hget id_as ltac:(right; left; reflexivity)); exact (oset_as _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); apply Hheld; exact Hq_lt].
      * reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
        rewrite !extend_other by (unfold b, id_m_store_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_store_base in *; lia].
      * intros id; rewrite Hhd; apply store_word_headers.
      * destruct Ha' as [Hva Hwa]; split; [eapply view_at_headers; [exact Hva | apply store_word_headers] | intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hwa; exact Hi]].
      * destruct Hb' as [Hvb Hwb]; split; [eapply view_at_headers; [exact Hvb | apply store_word_headers] | intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hwb; exact Hi]].
      * split; [|split; [|split]]; eapply view_at_headers; try apply store_word_headers; eassumption.
      * intros Hne Hold; apply ots_buf_store_a; [exact Hne | unfold sidx; lia | exact (Hbuf' Hne Hold)].
      * cbn [app length]; lia.
    + set (j := (q - ACOUNT)%nat).
      assert (Hj_lt : (j < BCOUNT)%nat) by (unfold j, NL, ots_nl in *; lia).
      destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [_ [_ Hbsh_lt]].
      fold BK BN BP in Hbsh_lt.
      assert (Hsidx_eq : (ots_bk0 BT t tid * BP + ots_bc0 BT t tid +
                          (ots_b_koff BT t j * BP + ots_b_coff BT t j) +
                          (S kt mod 2) * (BK * BP))%nat =
                         ((S kt mod 2) * (BK * BP) + OtsStaging.ots_b_shared BT t tid j)%nat).
      { unfold BP; rewrite ots_b_shared_split; lia. }
      set (sidx := ((S kt mod 2) * (BK * BP) + OtsStaging.ots_b_shared BT t tid j)%nat).
      set (raw := ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q).
      assert (Hsidx_lt : (sidx < ots_b_scratch BT t)%nat) by (unfold sidx; rewrite ots_b_scratch_eq; fold BK BP; destruct (S kt mod 2)%nat as [|[|?]]; lia).
      assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkbn_bd; unfold sidx in Hsidx_lt; rewrite ots_b_scratch_eq in Hsidx_lt; fold BK BP in Hsidx_lt; lia).
      eexists; eexists; exists (store_word m (view_allocation vbs) (Z.of_nat sidx) (flat_store_bytes cfg raw)).
      unfold inv; split_and.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | fold t BT BP; pose proof (ots_b_shared_split BT t tid j) as Hsp0; fold BP in Hsp0; unfold sidx in Hsidx_bd; lia | rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite <- (Hget id_bs0 ltac:(id_lia)); exact (oset_bs0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t BT BP; rewrite <- Nat2Z.inj_add; pose proof (ots_b_shared_split BT t tid j) as Hsp; fold BP in Hsp; unfold sidx in Hsidx_bd; lia | rewrite extend_other by lia; rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        fold t BT BP; rewrite <- Nat2Z.inj_add.
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hnbo | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); apply Hfr; unfold b, id_m_store_base; lia] |].
        rewrite <- Nat2Z.inj_add, Hsidx_eq.
        apply code_run_single; intros rest.
        eapply segment_word_store; [exact checked | exact Hbs_w | fold t BT BP; pose proof Hsidx_lt; unfold sidx in *; lia | apply ots_held_word_ok | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite <- (Hget id_bs ltac:(right; right; reflexivity)); exact (oset_bs _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); apply Hheld; exact Hq_lt].
      * reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
        rewrite !extend_other by (unfold b, id_m_store_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_store_base in *; lia].
      * intros id; rewrite Hhd; apply store_word_headers.
      * destruct Ha' as [Hva Hwa]; split; [eapply view_at_headers; [exact Hva | apply store_word_headers] | intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hwa; exact Hi]].
      * destruct Hb' as [Hvb Hwb]; split; [eapply view_at_headers; [exact Hvb | apply store_word_headers] | intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hwb; exact Hi]].
      * split; [|split; [|split]]; eapply view_at_headers; try apply store_word_headers; eassumption.
      * intros Hne Hold; apply ots_buf_store_b; [exact Hne | unfold sidx; lia | exact (Hbuf' Hne Hold)].
      * cbn [app length]; lia.
  - unfold inv, memory_headers_equal; split; [intros; reflexivity | split; [intros; reflexivity | split; [exact Ha | split; [exact Hb | split; [exact Hsc | intros _ Hold; exact Hold]]]]].
  - rewrite length_seq in Hkeep, Hl.
    exists steps, env', m'; split; [exact Hr | split; [exact He | split; [lia | split; [exact Hhd | split; [exact Ha' | split; [exact Hb' | split; [exact Hsc' | split; [exact Hbuf' |]]]]]]]].
    intros id Hid; apply Hkeep; unfold id_m_store_base; lia.
Qed.

Lemma ots_next_ok_and_lt : forall kt k,
  (Nat.leb (S (S kt)) FULL && Nat.ltb (S (S kt) * BK + k) kact = Nat.ltb (S (S kt) * BK + k) kact)%bool.
Proof.
  intros kt k; pose proof TF as Htf.
  destruct (Nat.ltb_spec (S (S kt) * BK + k) kact) as [Hlt | Hge]; [| rewrite andb_false_r; reflexivity].
  rewrite andb_true_r; apply Nat.leb_le; unfold FULL.
  apply Nat.div_le_lower_bound; lia.
Qed.

Lemma ots_main_fetch_next_run : forall expected types kt env memory,
  (kt < FULL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_m_next = index_val (Z.of_nat (S (S kt))) ->
  env id_m_next_ok = flag_val (Nat.leb (S (S kt)) FULL) ->
  (forall id, (110 <= id < 116)%nat -> env id = None) ->
  (forall id, ((120 * 1000) <= id < (153 * 1000))%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_main_fetch_next plan) env memory steps env' memory /\
    run_events steps = flat_map (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid (S (S kt))) (seq 0 NL) /\
    (length steps <= 6 + 30 * NL)%nat /\
    (forall q, (q < NL)%nat -> env' (id_m_fetch_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (S kt)) q)) /\
    (forall id, (id < 110)%nat \/ (116 <= id < (120 * 1000))%nat \/ ((153 * 1000) <= id)%nat -> env' id = env id).
Proof.
  intros expected types kt env memory Hkt Hset Hnext Hnext_ok Hfr_c Hfr_f Ha Hb.
  pose proof TF as Htf; pose proof OSG as Hosg; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle; pose proof Hrow_base_le as Hrb_le; pose proof Habase_le as Hab_le; pose proof (ots_views_small plan) as Hviews; pose proof Hcol_base_le as Hcb_le.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hss_bd : Z.of_nat (S (S kt) * BK) < 2^31).
  { assert (kt * BK <= FULL * BK)%nat by (apply Nat.mul_le_mono_r; lia); replace (S (S kt) * BK)%nat with (kt * BK + BK + BK)%nat by lia; lia. }
  pose proof (ots_kstep_le BT t N ltac:(lia)) as Hks_le; fold BK in Hks_le.
  assert (Hss_bkn_bd : Z.of_nat (S (S kt) * ots_kstep BT t N) < 2^62).
  { assert (Hle : (S (S kt) * ots_kstep BT t N <= (S (S kt) * BK) * N)%nat) by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; exact Hks_le).
    assert (Z.of_nat ((S (S kt) * BK) * N) < 2^62) by (rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia). lia. }
  assert (Hks_bd : Z.of_nat (ots_kstep BT t N) < 2^37) by (pose proof Hbkn_bd; lia).
  destruct (ots_b0_bounds BT s t limit tid Hvalid Hprint Hbt_ok Htid_lt) as [Hbk0_lt Hbc0_lt]; fold BK BN in Hbk0_lt, Hbc0_lt.
  assert (Haidx0_bd : Z.of_nat ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW) < 2^62).
  { pose proof (osg_akw_pos _ _ Hosg) as Hakw; fold AKW in Hakw.
    assert (H1 : (tid / AKW <= tid)%nat) by (apply Nat.Div0.div_le_upper_bound; destruct AKW; lia).
    assert (H2 : (tid mod AKW <= tid)%nat) by (apply Nat.Div0.mod_le).
    clear -H1 H2 Hab_le Htid_lt Htf HM_bd HP_bd; nia. }
  assert (Hbidx0_bd : Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid)) < 2^62).
  { apply Hblin_bd; [lia|]. pose proof Hcol_base_le; lia. }
  assert (Hhdr : exists e1,
    code_run Index64 cfg context expected types
      [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
        ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
        ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
        ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
        ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
        ots_s_binop id_m_next_bk Add id_m_next_k id_bk ]
      env memory (repeat None 6) e1 memory /\
    e1 id_m_next_aidx = index_val (Z.of_nat ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW + S (S kt) * BK)) /\
    e1 id_m_next_bidx = index_val (Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid) + S (S kt) * ots_kstep BT t N)) /\
    e1 id_m_next_ak = index_val (Z.of_nat (S (S kt) * BK + tid mod AKW)) /\
    e1 id_m_next_bk = index_val (Z.of_nat (S (S kt) * BK + ots_bk0 BT t tid)) /\
    (forall id, (id < 110)%nat \/ (116 <= id)%nat -> e1 id = env id)).
  { pose proof Hbkn_bd.
    eexists; split_and.
    - change (repeat (@None byte_access_event) 6) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | exact Hnext | rewrite <- (Hget id_c_bk ltac:(id_lia)); exact (oset_c_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK; lia | fold t BK; rewrite <- Nat2Z.inj_mul; lia | apply Hfr_c; id_lia] |].
      fold t BK; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | rewrite extend_other by id_lia; exact Hnext | rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkn ltac:(id_lia)); exact (oset_c_bkn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s t BT N; lia | fold s t BT N; rewrite <- Nat2Z.inj_mul; lia | rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t BT N; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_aidx ltac:(id_lia)); exact (oset_aidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold s t AKW P; lia | lia | fold s t AKW P; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t AKW P; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_bidx ltac:(id_lia)); exact (oset_bidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold s t BT N Q; lia | lia | fold s t BT N Q; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t BT N Q; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_ak ltac:(id_lia)); exact (oset_ak _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t AKW; lia | fold t AKW; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t AKW; rewrite <- Nat2Z.inj_add.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_bk ltac:(id_lia)); exact (oset_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BT; lia | fold t BT; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia].
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - rewrite extend_other by id_lia; apply extend_same.
    - fold t BT; rewrite extend_same, Nat2Z.inj_add; reflexivity.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity. }
  destruct Hhdr as [e1 [Hrun_h [Haidx1 [Hbidx1 [Hak1 [Hbk1 Hkeep_h]]]]]].
  set (inv := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < (120 * 1000))%nat \/ (id_m_fetch_base (length done) <= id)%nat -> e id = e1 id) /\
    (forall q, (q < length done)%nat -> e (id_m_fetch_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (S kt)) q))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (ots_s_main_fetch_item plan) inv
    (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid (S (S kt)))
    30%nat (seq 0 NL) e1 memory) as [sf [ef [mf [Hr_f [He_f [[-> [Hkeep_f Hvals_f]] Hl_f]]]]]].
  - intros done q after e m Hsplit [-> [Hkeep Hvals]].
    destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
    rewrite Nat.add_0_l in Hq_eq; subst q.
    set (q := length done) in *; set (b := id_m_fetch_base q) in *.
    unfold ots_s_main_fetch_item, ots_fetch_item_events, ots_held_word; fold s t BT BP BK AKW APR BW BQ M N P ACOUNT NL b; rewrite ?tc_fast_z_spec.
    destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
    + destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [Hak_lt [Har_lt _]].
      rewrite Ha_index_eq by exact Har_lt.
      assert (Hgoff_bd : Z.of_nat (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW) < 2^62).
      { assert (H1 : (OtsNormalized.ots_a_row t q * APR <= BM)%nat) by (unfold OtsNormalized.ots_a_row, OtsStaging.ots_a_row in *; lia).
        assert (H2 : (ots_a_group t q * AKW <= BK)%nat) by (unfold ots_a_group, OtsStaging.ots_a_k in *; lia).
        pose proof Hbm_bd; rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (OtsNormalized.ots_a_row t q * APR)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
      assert (Hgidx_eq : ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW + S (S kt) * BK +
                          (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW))%nat =
                         ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))%nat).
      { unfold OtsStaging.ots_a_row, OtsStaging.ots_a_k, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR BK; ring. }
      assert (Hk_eq : (S (S kt) * BK + tid mod AKW + ots_a_group t q * AKW)%nat = (S (S kt) * BK + OtsStaging.ots_a_k t tid q)%nat).
      { unfold OtsStaging.ots_a_k, ots_a_group; fold AKW BK; lia. }
      assert (Hgidx_bd : Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q)) < 2^62).
      { rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (ots_a_base plan tile + OtsStaging.ots_a_row t tid q)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
      set (raw := gt_stage_a s t A_raw kact tile (S (S kt)) (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q)).
      assert (Hval_ok : raw_ok raw) by (apply gt_stage_a_ok).
      destruct Ha as [Hva_view Hva_words].
      set (e6 := extend (extend (extend (extend (extend (extend e b (ScalarBinding (Bits Index (Z.of_nat (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW)))))
        (b + 1)%nat (ScalarBinding (Bits Index (Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))))))
        (b + 2)%nat (ScalarBinding (Bits Index (Z.of_nat (ots_a_group t q * AKW)))))
        (b + 3)%nat (ScalarBinding (Bits Index (Z.of_nat (S (S kt) * BK + OtsStaging.ots_a_k t tid q)))))
        (b + 4)%nat (ScalarBinding (Bits (Integer W1) (flag_value (S (S kt) * BK + OtsStaging.ots_a_k t tid q <? kact)%nat))))
        (b + 5)%nat (ScalarBinding (Bits (Integer W1) (flag_value (S (S kt) * BK + OtsStaging.ots_a_k t tid q <? kact)%nat)))).
      destruct (segment_guarded_load expected types (b + 5)%nat (b + 6)%nat (b + 7)%nat (ots_view_a plan) (b + 1)%nat id_fz
        (S (S kt) * BK + OtsStaging.ots_a_k t tid q <? kact)%nat va ea da ba
        ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))
        (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q)))
        e6 memory) as [sif [Hrif [Heif Hlif]]].
      * unfold e6; apply extend_same.
      * unfold e6; repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget (ots_view_a plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_a _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * unfold e6; repeat rewrite extend_other by lia; apply extend_same.
      * unfold e6; repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * unfold e6; repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia.
      * unfold e6; repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia.
      * intros Hlt; apply Nat.ltb_lt in Hlt; assert (Hgidx_lt : ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q) < ots_a_words plan)%nat) by (apply Ha_index_lt; first [exact Har_lt | lia]).
        split; [exact Hva_view | split; [lia | apply Hva_words; exact Hgidx_lt]].
      * assert (Hraw_eq : (if (S (S kt) * BK + OtsStaging.ots_a_k t tid q <? kact)%nat then word_raw cfg (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))) else 0) = raw).
        { unfold raw, gt_stage_a; rewrite Ha_index_eq by exact Har_lt; reflexivity. }
        rewrite Hraw_eq in Hrif.
        eexists; exists (extend e6 (b + 6)%nat (fb raw)), memory; unfold inv; split_and; [ | | reflexivity | | | ].
        -- eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Haidx1 | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hgidx_eq; lia | rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           rewrite <- Nat2Z.inj_add, Hgidx_eq.
           eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hak1 | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hk_eq; lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           rewrite <- Nat2Z.inj_add, Hk_eq.
           eapply code_run_cons; [intros rest; eapply segment_ult; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           rewrite Z_ltb_nat.
           eapply code_run_cons; [intros rest; eapply segment_andi; [exact checked | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); exact Hnext_ok | apply extend_same | repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
           rewrite ots_next_ok_and_lt; fold e6; exact Hrif.
        -- rewrite !run_events_app, Heif; cbn [run_events]; destruct (Nat.ltb_spec (S (S kt) * BK + OtsStaging.ots_a_k t tid q) kact); reflexivity.
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
           unfold e6; rewrite !extend_other by (unfold b, id_m_fetch_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_fetch_base in *; lia].
        -- intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'; fold q in Hq'.
           destruct (Nat.eq_dec q' q) as [-> | Hne].
           ++ unfold id_m_fetch_val, b, id_m_fetch_base, ots_held_word; fold ACOUNT; rewrite (proj2 (Nat.ltb_lt _ _) Hqa); apply extend_same.
           ++ unfold e6; rewrite !extend_other by (unfold id_m_fetch_val, b, id_m_fetch_base; lia); apply Hvals; lia.
        -- rewrite !length_app; cbn [length]; lia.
    + set (j := (q - ACOUNT)%nat).
      assert (Hj_lt : (j < BCOUNT)%nat) by (unfold j, NL, ots_nl in *; lia).
      destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [Hbk_lt [Hbc_lt _]].
      fold BK BN in Hbk_lt, Hbc_lt.
      assert (Hk_eq : (S (S kt) * BK + ots_bk0 BT t tid + ots_b_koff BT t j)%nat = (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j)%nat).
      { unfold OtsStaging.ots_b_k; lia. }
      assert (Hk_bd : Z.of_nat (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j) < 2^31).
      { assert (kt * BK <= FULL * BK)%nat by (apply Nat.mul_le_mono_r; lia).
        replace (S (S kt) * BK)%nat with (kt * BK + BK + BK)%nat by lia; lia. }
      set (raw := gt_stage_b s t B_raw kact tile (S (S kt)) (OtsStaging.ots_b_k BT t tid j) (OtsStaging.ots_b_col BT t tid j)).
      assert (Hval_ok : raw_ok raw) by (apply gt_stage_b_ok).
      assert (Hcol_eq : (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j = gt_col_base s t tile + OtsStaging.ots_b_col BT t tid j)%nat)
        by (unfold OtsStaging.ots_b_col; lia).
      set (k := (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j)%nat) in *.
      set (linear := (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid) + S (S kt) * ots_kstep BT t N)%nat).
      assert (Hlin_eq : (linear + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j) =
        ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j))%nat).
      { unfold linear; rewrite <- !Nat.add_assoc; f_equal.
        rewrite (Nat.add_comm (ots_b_lin _ _ _ _ _) (S (S kt) * ots_kstep BT t N + _)), <- Nat.add_assoc, ots_b_lin_add, ots_b_lin_kstep; fold BK.
        replace (S (S kt) * BK + (ots_bk0 BT t tid + ots_b_koff BT t j))%nat with k by (unfold k; lia).
        f_equal; lia. }
      assert (Hfresh : forall id, (b <= id < b + 32)%nat -> e id = None).
      { intros id Hid; rewrite Hkeep by (right; fold q b; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base in Hid; lia).
        apply Hfr_f; pose proof Hnl_bd; unfold b, id_m_fetch_base in Hid; lia. }
      destruct (ots_b_guarded_word cfg limits launch checked plan tile kact Hops G_geom Hkact_le HM_bd HN_bd vb db bb eb B_bytes Heb
        expected types b id_m_next_bidx (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) (ots_b_coff BT t j) (gt_col_base s t tile + ots_bc0 BT t tid)
        linear k (OtsStaging.ots_b_col BT t tid j)
        [ots_s_const_idx (b + 2)%nat (Z.of_nat (ots_b_koff BT t j)); ots_s_binop (b + 3)%nat Add id_m_next_bk (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
         ots_s_andi (b + 5)%nat id_m_next_ok (b + 4)%nat]
        [None; None; None; None] (ots_next_values (ots_b_koff BT t j) k (Nat.ltb k kact) (Nat.leb (S (S kt)) FULL && Nat.ltb k kact)) e memory) with (fl := 5%nat)
        as [sb [e5 [R5 [E5 [L5 [V5 [F5 S5]]]]]]].
      all: try (cbn [ots_next_values ots_guard_values Nat.add]; reflexivity).
      * unfold b, id_m_fetch_base; lia.
      * unfold b, id_m_fetch_base, id_m_next_bidx; lia.
      * exact Hfresh.
      * rewrite Hkeep by (left; id_lia); exact Hbidx1.
      * rewrite Hlin_eq, Hcol_eq; apply Hblin_bd; [first [exact Hk_bd | unfold k in *; lia] |].
        pose proof (gt_col_window s t G_geom tile) as [_ Cw']; fold BN N in Cw'; lia.
      * exact Hlin_eq.
      * rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_bcol ltac:(id_lia)); exact (oset_bcol _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * exact Hcol_eq.
      * exact Hbc_lt.
      * eapply ots_conv_env_ext; [exact (oset_conv _ _ _ _ _ _ _ _ _ _ _ _ Hset) | intros id Hid; cbv beta].
        rewrite Hget by (left; exact Hid); rewrite Hkeep by (left; lia); apply Hkeep_h; left; lia.
      * first [exact Hk_bd | lia | unfold k in *; lia].
      * rewrite Hkeep by (left; lia); rewrite Hkeep_h by (left; lia); rewrite <- (Hget (ots_view_b plan) ltac:(left; lia)); exact (oset_b _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * exact Hb.
      * intros e2 Same; replace k with (S (S kt) * BK + ots_bk0 BT t tid + ots_b_koff BT t j)%nat by exact Hk_eq.
        apply (ots_next_run cfg limits launch checked expected types b id_m_next_bk (S (S kt) * BK + ots_bk0 BT t tid) (ots_b_koff BT t j) kact (Nat.leb (S (S kt)) FULL) e e2 memory);
          [ unfold b, id_m_fetch_base; lia | unfold b, id_m_fetch_base, id_m_next_bk; lia | exact Hfresh
          | rewrite Hkeep by (left; id_lia); exact Hbk1
          | rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset)
          | rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); exact Hnext_ok
          | rewrite Hk_eq; unfold k in *; lia | lia | exact Same ].
      * lia.
      * cbn [ots_next_values]; unfold k; rewrite ots_next_ok_and_lt; reflexivity.
      * rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * change (f32_val (if (k <? kact)%nat then word_raw cfg (B_bytes (ots_b_word_index plan tile k (OtsStaging.ots_b_col BT t tid j))) else 0)) with (f32_val raw) in V5.
        exists sb, e5, memory; unfold inv; split_and; [exact R5 | exact E5 | reflexivity | | | ].
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
           rewrite S5 by (unfold b, id_m_fetch_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_fetch_base in *; lia].
        -- intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'; fold q in Hq'.
           destruct (Nat.eq_dec q' q) as [-> | Hne].
           ++ unfold id_m_fetch_val, ots_held_word; fold ACOUNT b; rewrite (proj2 (Nat.ltb_ge _ _) Hqb); exact V5.
           ++ rewrite S5 by (unfold id_m_fetch_val, b, id_m_fetch_base; lia); apply Hvals; lia.
        -- unfold ots_address_fuel in L5; cbn [length] in L5; lia.
  - unfold inv; split_and; [reflexivity | intros id _; reflexivity | intros q Hq; cbn in Hq; lia].
  - rewrite length_seq in Hkeep_f, Hvals_f, Hl_f.
    exists (repeat None 6 ++ sf), ef; repeat split.
    + unfold ots_s_main_fetch_next; eapply code_run_app; [exact Hrun_h | exact Hr_f].
    + rewrite run_events_app; cbn [repeat run_events]; exact He_f.
    + rewrite length_app, repeat_length; lia.
    + exact Hvals_f.
    + intros id Hid; rewrite Hkeep_f by (unfold id_m_fetch_base; lia); apply Hkeep_h; lia.
Qed.

(** ** Steady-state (unguarded) global loads are in bounds
    The steady loop ([ots_s_main_fetch_next_plain]) prefetches k-tile
    [S (S kt)] with plain loads: the [k < kact] guard of the guarded loop
    ([ots_s_main_fetch_item]) is omitted.  For every steady iteration
    ([S (S kt) < FULL]) and every per-thread word, the omitted guard holds, the
    global word index is below the view extent needed by [ots_a_ready] /
    [ots_b_ready] ([ots_a_words] for A, [ots_b_words] for B), and every index value the
    kernel computes on the way (the per-thread base [id_aidx] / [id_bidx], the
    k-tile offsets [id_m_next_k] / [id_m_next_kn], the header sums
    [id_m_next_aidx] / [id_m_next_bidx] / [id_m_next_ak] / [id_m_next_bk], the
    per-word constant [goff] and the final load index) is below [2^62], so no
    [Index64] operation wraps.  Only [M, N, P < 2^30] and the plan/tile
    hypotheses of this section are used. *)
Lemma ots_steady_a_load_in_bounds : forall kt q,
  (S (S kt) < FULL)%nat -> (q < ACOUNT)%nat ->
  let base := ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW)%nat in
  let koff := (S (S kt) * BK)%nat in
  let goff := (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW)%nat in
  let k := (S (S kt) * BK + OtsStaging.ots_a_k t tid q)%nat in
  let gidx := ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + k)%nat in
  (k < kact)%nat /\
  (gidx < ots_a_words plan)%nat /\
  (base + koff + goff = gidx)%nat /\
  Z.of_nat base < 2^62 /\
  Z.of_nat koff < 2^62 /\
  Z.of_nat (S (S kt) * ots_kstep BT t N) < 2^62 /\
  Z.of_nat (base + koff) < 2^62 /\
  Z.of_nat (koff + tid mod AKW) < 2^62 /\
  Z.of_nat goff < 2^62 /\
  Z.of_nat gidx < 2^62.
Proof.
  intros kt q Hkt0 Hqa; cbv zeta.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hrow_base_le as Hrb_le; pose proof Habase_le as Hab_le.
  assert (Hss_le : (S (S (S kt)) * BK <= FULL * BK)%nat) by (apply Nat.mul_le_mono_r; lia).
  destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [Hak_lt [Har_lt _]].
  fold t BK BM in Hak_lt, Har_lt.
  assert (Hgidx_eq : ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW + S (S kt) * BK +
                      (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW))%nat =
                     ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))%nat).
  { unfold OtsStaging.ots_a_row, OtsStaging.ots_a_k, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR BK; ring. }
  assert (Hk_eq : (S (S kt) * BK + tid mod AKW + ots_a_group t q * AKW)%nat = (S (S kt) * BK + OtsStaging.ots_a_k t tid q)%nat).
  { unfold OtsStaging.ots_a_k, ots_a_group; fold AKW BK; lia. }
  assert (Hguard : (S (S kt) * BK + OtsStaging.ots_a_k t tid q < kact)%nat) by lia.
  assert (Hgidx_lt : ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q) < ots_a_words plan)%nat)
    by (apply Ha_index_lt; first [exact Har_lt | lia]).
  assert (Hgidx_bd : Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q)) < 2^62)
    by (rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (ots_a_base plan tile + OtsStaging.ots_a_row t tid q)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia).
  assert (Hss_bd : Z.of_nat (S (S kt) * BK) < 2^31) by lia.
  pose proof (ots_kstep_le BT t N ltac:(lia)) as Hks_le; fold BK in Hks_le.
  assert (Hss_bkn_bd : Z.of_nat (S (S kt) * ots_kstep BT t N) < 2^62).
  { assert (Hle : (S (S kt) * ots_kstep BT t N <= (S (S kt) * BK) * N)%nat) by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; exact Hks_le).
    assert (Z.of_nat ((S (S kt) * BK) * N) < 2^62) by (rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia). lia. }
  assert (Hks_bd : Z.of_nat (ots_kstep BT t N) < 2^37) by (pose proof Hbkn_bd; lia).
  destruct (ots_b0_bounds BT s t limit tid Hvalid Hprint Hbt_ok Htid_lt) as [Hbk0_lt Hbc0_lt]; fold BK BN in Hbk0_lt, Hbc0_lt.
  split_and; try assumption; lia.
Qed.

Lemma ots_steady_b_load_in_bounds : forall kt j,
  (S (S kt) < FULL)%nat -> (j < BCOUNT)%nat ->
  (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j < kact)%nat.
Proof.
  intros kt j Hkt0 Hj_lt.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk.
  assert (Hss_le : (S (S (S kt)) * BK <= FULL * BK)%nat) by (apply Nat.mul_le_mono_r; lia).
  destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [Hbk_lt _].
  fold BK in Hbk_lt; lia.
Qed.


Lemma ots_main_fetch_next_plain_run : forall expected types kt env memory,
  (S (S kt) < FULL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_m_next = index_val (Z.of_nat (S (S kt))) ->
  env id_m_next_ok = flag_val (Nat.leb (S (S kt)) FULL) ->
  (forall id, (110 <= id < 116)%nat -> env id = None) ->
  (forall id, ((120 * 1000) <= id < (153 * 1000))%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_main_fetch_next_plain plan) env memory steps env' memory /\
    run_events steps = flat_map (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid (S (S kt))) (seq 0 NL) /\
    (length steps <= 6 + 30 * NL)%nat /\
    (forall q, (q < NL)%nat -> env' (id_m_fetch_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (S kt)) q)) /\
    (forall id, (id < 110)%nat \/ (116 <= id < (120 * 1000))%nat \/ ((153 * 1000) <= id)%nat -> env' id = env id).
Proof.
  intros expected types kt env memory Hkt0 Hset Hnext Hnext_ok Hfr_c Hfr_f Ha Hb.
  assert (Hkt : (kt < FULL)%nat) by lia.
  assert (Hss_le : (S (S (S kt)) * BK <= FULL * BK)%nat) by (apply Nat.mul_le_mono_r; lia).
  pose proof TF as Htf; pose proof OSG as Hosg; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle; pose proof Hrow_base_le as Hrb_le; pose proof Habase_le as Hab_le; pose proof (ots_views_small plan) as Hviews; pose proof Hcol_base_le as Hcb_le.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hss_bd : Z.of_nat (S (S kt) * BK) < 2^31).
  { assert (kt * BK <= FULL * BK)%nat by (apply Nat.mul_le_mono_r; lia); replace (S (S kt) * BK)%nat with (kt * BK + BK + BK)%nat by lia; lia. }
  pose proof (ots_kstep_le BT t N ltac:(lia)) as Hks_le; fold BK in Hks_le.
  assert (Hss_bkn_bd : Z.of_nat (S (S kt) * ots_kstep BT t N) < 2^62).
  { assert (Hle : (S (S kt) * ots_kstep BT t N <= (S (S kt) * BK) * N)%nat) by (rewrite <- Nat.mul_assoc; apply Nat.mul_le_mono_l; exact Hks_le).
    assert (Z.of_nat ((S (S kt) * BK) * N) < 2^62) by (rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia). lia. }
  assert (Hks_bd : Z.of_nat (ots_kstep BT t N) < 2^37) by (pose proof Hbkn_bd; lia).
  destruct (ots_b0_bounds BT s t limit tid Hvalid Hprint Hbt_ok Htid_lt) as [Hbk0_lt Hbc0_lt]; fold BK BN in Hbk0_lt, Hbc0_lt.
  assert (Haidx0_bd : Z.of_nat ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW) < 2^62).
  { pose proof (osg_akw_pos _ _ Hosg) as Hakw; fold AKW in Hakw.
    assert (H1 : (tid / AKW <= tid)%nat) by (apply Nat.Div0.div_le_upper_bound; destruct AKW; lia).
    assert (H2 : (tid mod AKW <= tid)%nat) by (apply Nat.Div0.mod_le).
    clear -H1 H2 Hab_le Htid_lt Htf HM_bd HP_bd; nia. }
  assert (Hbidx0_bd : Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid)) < 2^62).
  { apply Hblin_bd; [lia|]. pose proof Hcol_base_le; lia. }
  assert (Hhdr : exists e1,
    code_run Index64 cfg context expected types
      [ ots_s_binop id_m_next_k Mul id_m_next id_c_bk;
        ots_s_binop id_m_next_kn Mul id_m_next id_c_bkn;
        ots_s_binop id_m_next_aidx Add id_aidx id_m_next_k;
        ots_s_binop id_m_next_bidx Add id_bidx id_m_next_kn;
        ots_s_binop id_m_next_ak Add id_m_next_k id_ak;
        ots_s_binop id_m_next_bk Add id_m_next_k id_bk ]
      env memory (repeat None 6) e1 memory /\
    e1 id_m_next_aidx = index_val (Z.of_nat ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW + S (S kt) * BK)) /\
    e1 id_m_next_bidx = index_val (Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid) + S (S kt) * ots_kstep BT t N)) /\
    e1 id_m_next_ak = index_val (Z.of_nat (S (S kt) * BK + tid mod AKW)) /\
    e1 id_m_next_bk = index_val (Z.of_nat (S (S kt) * BK + ots_bk0 BT t tid)) /\
    (forall id, (id < 110)%nat \/ (116 <= id)%nat -> e1 id = env id)).
  { pose proof Hbkn_bd.
    eexists; split_and.
    - change (repeat (@None byte_access_event) 6) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | exact Hnext | rewrite <- (Hget id_c_bk ltac:(id_lia)); exact (oset_c_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK; lia | fold t BK; rewrite <- Nat2Z.inj_mul; lia | apply Hfr_c; id_lia] |].
      fold t BK; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | rewrite extend_other by id_lia; exact Hnext | rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkn ltac:(id_lia)); exact (oset_c_bkn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s t BT N; lia | fold s t BT N; rewrite <- Nat2Z.inj_mul; lia | rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t BT N; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_aidx ltac:(id_lia)); exact (oset_aidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold s t AKW P; lia | lia | fold s t AKW P; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t AKW P; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_bidx ltac:(id_lia)); exact (oset_bidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold s t BT N Q; lia | lia | fold s t BT N Q; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold s t BT N Q; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_ak ltac:(id_lia)); exact (oset_ak _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t AKW; lia | fold t AKW; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t AKW; rewrite <- Nat2Z.inj_add.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_bk ltac:(id_lia)); exact (oset_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BT; lia | fold t BT; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia].
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - rewrite extend_other by id_lia; apply extend_same.
    - fold t BT; rewrite extend_same, Nat2Z.inj_add; reflexivity.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity. }
  destruct Hhdr as [e1 [Hrun_h [Haidx1 [Hbidx1 [Hak1 [Hbk1 Hkeep_h]]]]]].
  set (inv := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = memory /\
    (forall id, (id < (120 * 1000))%nat \/ (id_m_fetch_base (length done) <= id)%nat -> e id = e1 id) /\
    (forall q, (q < length done)%nat -> e (id_m_fetch_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (S kt)) q))).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (ots_s_main_fetch_plain_item plan) inv
    (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid (S (S kt)))
    30%nat (seq 0 NL) e1 memory) as [sf [ef [mf [Hr_f [He_f [[-> [Hkeep_f Hvals_f]] Hl_f]]]]]].
  - intros done q after e m Hsplit [-> [Hkeep Hvals]].
    destruct (seq_split 0 NL done q after Hsplit) as [Hq_eq [Hq_lt _]].
    rewrite Nat.add_0_l in Hq_eq; subst q.
    set (q := length done) in *; set (b := id_m_fetch_base q) in *.
    unfold ots_s_main_fetch_plain_item, ots_fetch_item_events, ots_held_word; fold s t BT BP BK AKW APR BW BQ M N P ACOUNT NL b; rewrite ?tc_fast_z_spec.
    destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
    + destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [_ [Har_lt _]].
      rewrite Ha_index_eq by exact Har_lt.
      destruct (ots_steady_a_load_in_bounds kt q Hkt0 Hqa)
        as [Hguard [Hgidx_lt [Hgidx_eq [_ [_ [_ [_ [_ [Hgoff_bd Hgidx_bd]]]]]]]]].
      set (raw := gt_stage_a s t A_raw kact tile (S (S kt)) (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q)).
      assert (Hval_ok : raw_ok raw) by (apply gt_stage_a_ok).
      destruct Ha as [Hva_view Hva_words].
      assert (Hraw_eq : word_raw cfg (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))) = raw).
      { transitivity (if (S (S kt) * BK + OtsStaging.ots_a_k t tid q <? kact)%nat then word_raw cfg (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q))) else 0);
          [rewrite (proj2 (Nat.ltb_lt _ _) Hguard); reflexivity |].
        unfold raw, gt_stage_a; rewrite Ha_index_eq by exact Har_lt; reflexivity. }
      set (e2 := extend (extend e b (ScalarBinding (Bits Index (Z.of_nat (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW)))))
        (b + 1)%nat (ScalarBinding (Bits Index (Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (S (S kt) * BK + OtsStaging.ots_a_k t tid q)))))).
      eexists; exists (extend e2 (b + 6)%nat (fb raw)), memory; unfold inv; split_and; [ | | reflexivity | | | ].
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Haidx1 | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hgidx_eq; lia | rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia] |].
        rewrite <- Nat2Z.inj_add, Hgidx_eq; fold e2.
        apply code_run_single; intros rest.
        eapply segment_word_load; [exact checked | exact Hva_view |
          | unfold e2; repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget (ots_view_a plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_a _ _ _ _ _ _ _ _ _ _ _ _ Hset)
          | unfold e2; apply extend_same
          | apply Hva_words; exact Hgidx_lt
          | rewrite flat_load_binding_word_raw, Hraw_eq; apply bind_fresh_extend;
            unfold e2; repeat rewrite extend_other by lia; rewrite Hkeep by (right; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base; lia); apply Hfr_f; unfold b, id_m_fetch_base; lia ]; lia.
      * cbn [run_events app]; rewrite (proj2 (Nat.ltb_lt _ _) Hguard); reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
        unfold e2; rewrite !extend_other by (unfold b, id_m_fetch_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_fetch_base in *; lia].
      * intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'; fold q in Hq'.
        destruct (Nat.eq_dec q' q) as [-> | Hne].
        -- unfold id_m_fetch_val, b, id_m_fetch_base, ots_held_word; fold ACOUNT; rewrite (proj2 (Nat.ltb_lt _ _) Hqa); apply extend_same.
        -- unfold e2; rewrite !extend_other by (unfold id_m_fetch_val, b, id_m_fetch_base; lia); apply Hvals; lia.
      * rewrite ?length_app; cbn [length]; lia.
    + set (j := (q - ACOUNT)%nat).
      assert (Hj_lt : (j < BCOUNT)%nat) by (unfold j, NL, ots_nl in *; lia).
      pose proof (ots_steady_b_load_in_bounds kt j Hkt0 Hj_lt) as Hguard.
      destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [Hbk_lt [Hbc_lt _]].
      fold BK BN in Hbk_lt, Hbc_lt.
      assert (Hk_eq : (S (S kt) * BK + ots_bk0 BT t tid + ots_b_koff BT t j)%nat = (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j)%nat).
      { unfold OtsStaging.ots_b_k; lia. }
      assert (Hk_bd : Z.of_nat (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j) < 2^31).
      { assert (kt * BK <= FULL * BK)%nat by (apply Nat.mul_le_mono_r; lia).
        replace (S (S kt) * BK)%nat with (kt * BK + BK + BK)%nat by lia; lia. }
      set (raw := gt_stage_b s t B_raw kact tile (S (S kt)) (OtsStaging.ots_b_k BT t tid j) (OtsStaging.ots_b_col BT t tid j)).
      assert (Hval_ok : raw_ok raw) by (apply gt_stage_b_ok).
      assert (Hcol_eq : (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j = gt_col_base s t tile + OtsStaging.ots_b_col BT t tid j)%nat)
        by (unfold OtsStaging.ots_b_col; lia).
      set (k := (S (S kt) * BK + OtsStaging.ots_b_k BT t tid j)%nat) in *.
      set (linear := (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid) + S (S kt) * ots_kstep BT t N)%nat).
      assert (Hlin_eq : (linear + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j) =
        ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j))%nat).
      { unfold linear; rewrite <- !Nat.add_assoc; f_equal.
        rewrite (Nat.add_comm (ots_b_lin _ _ _ _ _) (S (S kt) * ots_kstep BT t N + _)), <- Nat.add_assoc, ots_b_lin_add, ots_b_lin_kstep; fold BK.
        replace (S (S kt) * BK + (ots_bk0 BT t tid + ots_b_koff BT t j))%nat with k by (unfold k; lia).
        f_equal; lia. }
      assert (Hfresh : forall id, (b <= id < b + 32)%nat -> e id = None).
      { intros id Hid; rewrite Hkeep by (right; fold q b; lia); rewrite Hkeep_h by (right; unfold b, id_m_fetch_base in Hid; lia).
        apply Hfr_f; pose proof Hnl_bd; unfold b, id_m_fetch_base in Hid; lia. }
      destruct (ots_b_plain_word cfg limits launch checked plan tile kact Hops G_geom Hkact_le HM_bd HN_bd vb db bb eb B_bytes Heb
        expected types b id_m_next_bidx (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) (ots_b_coff BT t j) (gt_col_base s t tile + ots_bc0 BT t tid)
        linear k (OtsStaging.ots_b_col BT t tid j)
        (ots_s_b_term plan b (Z.of_nat (ots_b_koff BT t j)))
        (ots_term_steps plan) (ots_term_values plan (ots_b_koff BT t j) k) e memory)
        as [sb [e5 [R5 [E5 [L5 [V5 S5]]]]]].
      * unfold b, id_m_fetch_base; lia.
      * unfold b, id_m_fetch_base, id_m_next_bidx; lia.
      * exact Hfresh.
      * rewrite Hkeep by (left; id_lia); exact Hbidx1.
      * rewrite Hlin_eq, Hcol_eq; apply Hblin_bd; [first [exact Hk_bd | unfold k in *; lia] |].
        pose proof (gt_col_window s t G_geom tile) as [_ Cw']; fold BN N in Cw'; lia.
      * exact Hlin_eq.
      * rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_bcol ltac:(id_lia)); exact (oset_bcol _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * exact Hcol_eq.
      * exact Hbc_lt.
      * eapply ots_conv_env_ext; [exact (oset_conv _ _ _ _ _ _ _ _ _ _ _ _ Hset) | intros id Hid; cbv beta].
        rewrite Hget by (left; exact Hid); rewrite Hkeep by (left; lia); apply Hkeep_h; left; lia.
      * first [exact Hk_bd | lia | unfold k in *; lia].
      * intros C; unfold ots_term_values; destruct (ots_conv plan); [reflexivity | contradiction].
      * unfold ots_term_steps; destruct (ots_conv plan); reflexivity.
      * rewrite Hkeep by (left; lia); rewrite Hkeep_h by (left; lia); rewrite <- (Hget (ots_view_b plan) ltac:(left; lia)); exact (oset_b _ _ _ _ _ _ _ _ _ _ _ _ Hset).
      * exact Hb.
      * intros e2 Same; replace k with (S (S kt) * BK + ots_bk0 BT t tid + ots_b_koff BT t j)%nat by exact Hk_eq.
        apply (ots_term_run plan cfg limits launch checked expected types b (S (S kt) * BK + ots_bk0 BT t tid) (ots_b_koff BT t j) e e2 memory);
          [ unfold b, id_m_fetch_base; lia | exact Hfresh | rewrite Hkeep by (left; id_lia); exact Hbk1 | rewrite Hk_eq; unfold k in *; lia | exact Same ].
      * exact Hguard.
      * unfold ots_term_values; destruct (ots_conv plan); reflexivity.
      * assert (Hraw_eq : word_raw cfg (B_bytes (ots_b_word_index plan tile k (OtsStaging.ots_b_col BT t tid j))) = raw)
          by (unfold raw, gt_stage_b; fold BK k; rewrite (proj2 (Nat.ltb_lt _ _) Hguard); reflexivity).
        rewrite Hraw_eq in V5.
        exists sb, e5, memory; unfold inv; split_and; [exact R5 | rewrite (proj2 (Nat.ltb_lt _ _) Hguard); exact E5 | reflexivity | | | ].
        -- intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold q in Hid.
           rewrite S5 by (unfold b, id_m_fetch_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_m_fetch_base in *; lia].
        -- intros q' Hq'; rewrite length_app in Hq'; cbn [length] in Hq'; fold q in Hq'.
           destruct (Nat.eq_dec q' q) as [-> | Hne].
           ++ unfold id_m_fetch_val, ots_held_word; fold ACOUNT b; rewrite (proj2 (Nat.ltb_ge _ _) Hqb); exact V5.
           ++ rewrite S5 by (unfold id_m_fetch_val, b, id_m_fetch_base; lia); apply Hvals; lia.
        -- unfold ots_address_fuel in L5; assert (length (ots_term_steps plan) <= 2)%nat by (unfold ots_term_steps; destruct (ots_conv plan); cbn [length]; lia); lia.
  - unfold inv; split_and; [reflexivity | intros id _; reflexivity | intros q Hq; cbn in Hq; lia].
  - rewrite length_seq in Hkeep_f, Hvals_f, Hl_f.
    exists (repeat None 6 ++ sf), ef; repeat split.
    + unfold ots_s_main_fetch_next_plain; eapply code_run_app; [exact Hrun_h | exact Hr_f].
    + rewrite run_events_app; cbn [repeat run_events]; exact He_f.
    + rewrite length_app, repeat_length; lia.
    + exact Hvals_f.
    + intros id Hid; rewrite Hkeep_f by (unfold id_m_fetch_base; lia); apply Hkeep_h; lia.
Qed.


(** ** 4. Main loop entry, body phase, and yield *)

Definition ots_carry_vals (kt : nat) : list runtime_binding :=
  map (fun q => fb (ots_acc_word s t A_raw B_raw kact tile tid kt q)) (seq 0 NA) ++
  map (fun q => fb (ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q)) (seq 0 NL).

Lemma ots_carry_vals_check : forall kt,
  runtime_arguments_check Index64 (ots_main_types t) (ots_carry_vals kt) = true.
Proof.
  intros kt; unfold ots_main_types, ots_carry_vals; fold NA NL.
  rewrite repeat_app, runtime_arguments_check_app by (rewrite repeat_length, length_map, length_seq; reflexivity).
  replace NA with (length (seq 0 NA)) at 1 by apply length_seq.
  replace NL with (length (seq 0 NL)) at 1 by apply length_seq.
  rewrite !runtime_arguments_check_f32_map; [reflexivity | intros; apply ots_held_word_ok | intros; apply ots_acc_word_ok].
Qed.

Lemma ots_enter_main_iter : forall penv kt,
  (kt < FULL)%nat ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  exists benv,
    enter_loop Index64 (ots_loop_parent plan penv FULL kt) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_iter_body plan FULL kt) (Z.of_nat kt) (Z.of_nat (ots_loop_upper FULL kt)) 1 (ots_carry_vals kt) FinishThread =
    Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL kt) benv (ots_main_cont plan penv FULL kt)) /\
    benv id_main_t = index_val (Z.of_nat kt) /\
    (forall q, (q < NA)%nat -> benv (id_main_carry_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid kt q)) /\
    (forall q, (q < NL)%nat -> benv (id_main_carry_held q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q)) /\
    (forall id, id <> id_main_t -> (id < (100 * 1000) \/ (103 * 1000) <= id)%nat -> benv id = penv id).
Proof.
  intros penv kt Hkt Hpro.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle.
  assert (Hup : (kt < ots_loop_upper FULL kt <= FULL)%nat)
    by (unfold ots_loop_upper, ots_steady_split; destruct (Nat.ltb_spec kt (FULL - 2)); lia).
  set (e0 := extend penv id_main_t (ScalarBinding (Bits Index (Z.of_nat kt)))).
  destruct (bind_runtime_values_seq id_main_carry_acc (fun q => fb (ots_acc_word s t A_raw B_raw kact tile tid kt q)) NA e0)
    as [e1 [Hb1 [Hhit1 Hmiss1]]].
  - intros i j _ _ H; unfold id_main_carry_acc in H; lia.
  - intros i Hi; unfold e0; rewrite extend_other by (unfold id_main_carry_acc, id_main_t; lia).
    apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_main_carry_acc; lia.
  - destruct (bind_runtime_values_seq id_main_carry_held (fun q => fb (ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q)) NL e1)
      as [e2 [Hb2 [Hhit2 Hmiss2]]].
    + intros i j _ _ H; unfold id_main_carry_held in H; lia.
    + intros i Hi; rewrite Hmiss1 by (intros j Hj; unfold id_main_carry_held, id_main_carry_acc; lia).
      unfold e0; rewrite extend_other by (unfold id_main_carry_held, id_main_t; lia).
      apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_main_carry_held; lia.
    + exists e2; repeat split.
      * unfold enter_loop; rewrite ots_carry_vals_check, (proj2 (Z.ltb_lt (Z.of_nat kt) (Z.of_nat (ots_loop_upper FULL kt))) ltac:(lia)).
        replace (signed_index_rangeb Index64 (Z.of_nat kt + 1)) with true
          by (symmetry; apply signed_index_rangeb_spec; unfold signed_index_range; change (scalar_half Index64 Index) with (2^63); lia).
        rewrite ots_loop_parent_env; cbn [bind_runtime_values].
        replace (make_bits Index64 Index (Z.of_nat kt)) with (Bits Index (Z.of_nat kt))
          by (unfold make_bits, normalize_bits; rewrite modulus_value, Z.mod_small by lia; reflexivity).
        rewrite bind_fresh_extend by (apply (opro_fresh_ctrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_main_t, id_as, id_bs; lia).
        cbn [bind_execution]; fold e0; unfold ots_carry_vals.
        rewrite (bind_runtime_values_app _ _ _ _ _ _ _ Hb1 Hb2); reflexivity.
      * rewrite Hmiss2 by (intros i Hi; unfold id_main_t, id_main_carry_held; lia).
        rewrite Hmiss1 by (intros i Hi; unfold id_main_t, id_main_carry_acc; lia).
        unfold e0; apply extend_same.
      * intros q Hq; rewrite Hmiss2 by (intros i Hi; unfold id_main_carry_acc, id_main_carry_held; lia); apply Hhit1; exact Hq.
      * intros q Hq; apply Hhit2; exact Hq.
      * intros id Hne Hid; rewrite Hmiss2 by (intros i Hi; unfold id_main_carry_held; lia).
        rewrite Hmiss1 by (intros i Hi; unfold id_main_carry_acc; lia).
        unfold e0; apply extend_other; exact Hne.
Qed.

Lemma ots_exit_main : forall penv,
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  exists e_after,
    enter_loop Index64 (ots_main_parent plan penv) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_main_body plan) (Z.of_nat FULL) (Z.of_nat FULL) 1 (ots_carry_vals FULL) FinishThread =
    Returned (ThreadRunning ReturnExit [] (ots_after_main plan) e_after FinishThread) /\
    (forall q, (q < NA)%nat -> e_after (id_main_res_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid FULL q)) /\
    (forall id, (id < (103 * 1000) \/ (106 * 1000) <= id)%nat -> e_after id = penv id).
Proof.
  intros penv Hpro; pose proof TF as Htf.
  destruct (bind_runtime_values_seq id_main_res_acc (fun q => fb (ots_acc_word s t A_raw B_raw kact tile tid FULL q)) NA penv)
    as [e1 [Hb1 [Hhit1 Hmiss1]]].
  - intros i j _ _ H; unfold id_main_res_acc in H; lia.
  - intros i Hi; apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_main_res_acc; lia.
  - destruct (bind_runtime_values_seq id_main_res_held (fun q => fb (ots_held_word BT s t A_raw B_raw kact tile tid (S FULL) q)) NL e1)
      as [e2 [Hb2 [Hhit2 Hmiss2]]].
    + intros i j _ _ H; unfold id_main_res_held in H; lia.
    + intros i Hi; rewrite Hmiss1 by (intros j Hj; unfold id_main_res_held, id_main_res_acc; lia).
      apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_main_res_held; lia.
    + exists e2; repeat split.
      * unfold enter_loop; rewrite ots_carry_vals_check, (proj2 (Z.ltb_ge (Z.of_nat FULL) (Z.of_nat FULL)) ltac:(lia)).
        unfold resume_parent; cbn [resume_environment resume_results resume_exit resume_types resume_region ots_main_parent].
        unfold ots_carry_vals; fold t NA NL; rewrite (bind_runtime_values_app _ _ _ _ _ _ _ Hb1 Hb2); reflexivity.
      * intros q Hq; rewrite Hmiss2 by (intros i Hi; unfold id_main_res_acc, id_main_res_held; lia); apply Hhit1; exact Hq.
      * intros id Hid; rewrite Hmiss2 by (intros i Hi; unfold id_main_res_held; lia).
        rewrite Hmiss1 by (intros i Hi; unfold id_main_res_acc; lia); reflexivity.
Qed.

(** Exit of the steady-state loop at [split = FULL - 2]: binds its results
    into the parent environment, which again satisfies [ots_pro_env]. *)
Lemma ots_exit_steady : forall penv,
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  ots_steady_fresh penv ->
  exists penv2,
    enter_loop Index64 (ots_steady_parent plan penv) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_steady_body plan) (Z.of_nat (FULL - 2)) (Z.of_nat (FULL - 2)) 1 (ots_carry_vals (FULL - 2)) FinishThread =
    Returned (ThreadRunning ReturnExit [] (ots_after_steady plan) penv2 FinishThread) /\
    ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv2 /\
    (forall q, (q < NA)%nat -> penv2 (id_steady_res_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid (FULL - 2) q)) /\
    (forall q, (q < NL)%nat -> penv2 (id_steady_res_held q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (FULL - 2)) q)).
Proof.
  intros penv Hpro Hfresh; pose proof TF as Htf.
  destruct (bind_runtime_values_seq id_steady_res_acc (fun q => fb (ots_acc_word s t A_raw B_raw kact tile tid (FULL - 2) q)) NA penv)
    as [e1 [Hb1 [Hhit1 Hmiss1]]].
  - intros i j _ _ H; unfold id_steady_res_acc in H; lia.
  - intros i Hi; apply Hfresh; unfold id_steady_res_acc; lia.
  - destruct (bind_runtime_values_seq id_steady_res_held (fun q => fb (ots_held_word BT s t A_raw B_raw kact tile tid (S (FULL - 2)) q)) NL e1)
      as [e2 [Hb2 [Hhit2 Hmiss2]]].
    + intros i j _ _ H; unfold id_steady_res_held in H; lia.
    + intros i Hi; rewrite Hmiss1 by (intros j Hj; unfold id_steady_res_held, id_steady_res_acc; lia).
      apply Hfresh; unfold id_steady_res_held; lia.
    + assert (Hkeep : forall id, (id < (106 * 1000) \/ (109 * 1000) <= id)%nat -> e2 id = penv id).
      { intros id Hid; rewrite Hmiss2 by (intros i Hi; unfold id_steady_res_held; lia).
        rewrite Hmiss1 by (intros i Hi; unfold id_steady_res_acc; lia); reflexivity. }
      exists e2; split; [| split; [constructor | split]].
      * unfold enter_loop; rewrite ots_carry_vals_check, (proj2 (Z.ltb_ge (Z.of_nat (FULL - 2)) (Z.of_nat (FULL - 2))) ltac:(lia)).
        unfold resume_parent; cbn [resume_environment resume_results resume_exit resume_types resume_region ots_steady_parent].
        unfold ots_carry_vals; fold t NA NL; rewrite (bind_runtime_values_app _ _ _ _ _ _ _ Hb1 Hb2); reflexivity.
      * eapply ots_setup_env_ext; [exact (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro) | intros id].
        destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
        rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hkeep by (unfold id_as, id_bs in *; lia); reflexivity.
      * intros; reflexivity.
      * intros q Hq; assert (Hq1 : (q < 1025)%nat) by (pose proof Hnl_bd; change (ots_nl (ots_tile plan)) with NL in Hq; lia); rewrite Hkeep by (unfold id_pro1_val; lia); apply (opro_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); exact Hq.
      * intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_ctrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); exact Hid.
      * intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); exact Hid.
      * intros q Hq; rewrite Hmiss2 by (intros i Hi; unfold id_steady_res_acc, id_steady_res_held; lia); apply Hhit1; exact Hq.
      * intros q Hq; apply Hhit2; exact Hq.
Qed.

Lemma ots_iter_fetch_run : forall expected types kt env memory,
  (kt < FULL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_m_next = index_val (Z.of_nat (S (S kt))) ->
  env id_m_next_ok = flag_val (Nat.leb (S (S kt)) FULL) ->
  (forall id, (110 <= id < 116)%nat -> env id = None) ->
  (forall id, ((120 * 1000) <= id < (153 * 1000))%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_iter_fetch plan FULL kt) env memory steps env' memory /\
    run_events steps = flat_map (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid (S (S kt))) (seq 0 NL) /\
    (length steps <= 6 + 30 * NL)%nat /\
    (forall q, (q < NL)%nat -> env' (id_m_fetch_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (S kt)) q)) /\
    (forall id, (id < 110)%nat \/ (116 <= id < (120 * 1000))%nat \/ ((153 * 1000) <= id)%nat -> env' id = env id).
Proof.
  intros expected types kt env memory Hkt Hset Hnext Hnok Hfc Hff Ha Hb.
  unfold ots_iter_fetch, ots_steady_split; destruct (Nat.ltb_spec kt (FULL - 2)) as [Hst | Hmn].
  - exact (ots_main_fetch_next_plain_run expected types kt env memory ltac:(lia) Hset Hnext Hnok Hfc Hff Ha Hb).
  - exact (ots_main_fetch_next_run expected types kt env memory Hkt Hset Hnext Hnok Hfc Hff Ha Hb).
Qed.

(** Body execution of iteration [kt] from entry to its barrier *)
Local Notation ots_iter_body_env := (ots_main_iter_body_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid).

Lemma ots_main_iter_run : forall penv benv kt memory,
  view_allocation vas <> view_allocation vbs ->
  (kt < FULL)%nat ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  benv id_main_t = index_val (Z.of_nat kt) ->
  (forall q, (q < NA)%nat -> benv (id_main_carry_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid kt q)) ->
  (forall q, (q < NL)%nat -> benv (id_main_carry_held q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S kt) q)) ->
  (forall id, id <> id_main_t -> (id < (100 * 1000) \/ (103 * 1000) <= id)%nat -> benv id = penv id) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile kt memory ->
  exists steps benv' final_memory,
    phase_run Index64 cfg context
      (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL kt) benv (ots_main_cont plan penv FULL kt))
      memory steps (ots_loop_stop plan penv FULL kt benv') final_memory /\
    run_events steps = ots_main_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid kt /\
    (length steps <= 9 + BK * ots_k_step_fuel t + 4 * NL + 6 + 30 * NL)%nat /\
    memory_headers_equal memory final_memory /\
    ots_iter_body_env penv benv' kt.
Proof.
  intros penv benv kt memory Hne Hkt Hpro Ht Hacc Hheld Hkeep_p Ha Hb Hsc Hbuf.
  pose proof TF as Htf; pose proof Hnl_bd as Hnl.
  assert (Hset : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then benv id else None)).
  { eapply ots_setup_env_ext; [exact (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro) | intros id].
    destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
    rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hkeep_p by (unfold id_main_t, id_as, id_bs in *; lia); reflexivity. }
  assert (Hhi : forall id, (110 * 1000 <= id)%nat -> benv id = None)
    by (intros id Hid; rewrite Hkeep_p by (unfold id_main_t; lia); apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); lia).
  assert (Hlo : forall id, (101 <= id < 10 * 1000)%nat -> benv id = None)
    by (intros id Hid; rewrite Hkeep_p by (unfold id_main_t; lia); apply (opro_fresh_ctrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); lia).
  destruct (ots_main_control_run YieldExit (ots_main_types t) kt benv memory Hkt Hset Ht Hlo) as [e0 [Hr0 [Hnao [Hnbo [Hnext [Hnok [Hfa [Hfb Hk0]]]]]]]].
  assert (Hset0 := ots_setup_keep benv e0 Hset ltac:(intros id Hid; apply Hk0; unfold id_as, id_bs in Hid; lia)).
  assert (Hbody : forall steps e' m', code_run Index64 cfg context YieldExit (ots_main_types t)
      (ots_s_loop_first plan ++ ots_s_main_store_held plan ++ ots_iter_fetch plan FULL kt ++ ots_s_loop_last plan) benv memory steps e' m' ->
    phase_run Index64 cfg context
      (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL kt) benv (ots_main_cont plan penv FULL kt))
      memory steps (ots_loop_stop plan penv FULL kt e') m').
  { intros steps e' m' Hr; rewrite ots_iter_body_eq; unfold ots_s_block, ots_loop_stop, ots_main_yield.
    rewrite !app_assoc, fold_right_app; cbn [fold_right]; rewrite <- !app_assoc; apply Hr. }
  unfold ots_s_loop_first, ots_s_loop_last, ots_s_main_compute in Hbody; unfold ots_main_events; fold t BK in Hbody.
  destruct (ots_late plan).
  - destruct (ots_main_store_held_run YieldExit (ots_main_types t) kt e0 memory Hset0 Hnao Hnbo)
      as [s2 [e2 [m2 [Hr2 [He2 [Hl2 [Hhd2 [Ha2 [Hb2 [Hsc2 [Hbuf2 Hk2]]]]]]]]]]]; try assumption.
    + intros q Hq; rewrite Hk0 by (unfold id_main_carry_held; lia); apply Hheld; exact Hq.
    + intros id Hid; rewrite Hk0 by lia; apply Hhi; lia.
    + assert (Hset2 := ots_setup_keep e0 e2 Hset0 ltac:(intros id Hid; apply Hk2; unfold id_as, id_bs in Hid; lia)).
      destruct (ots_iter_fetch_run YieldExit (ots_main_types t) kt e2 m2 Hkt Hset2)
        as [s3 [e3 [Hr3 [He3 [Hl3 [Hfetch3 Hk3]]]]]]; try assumption.
      * rewrite Hk2 by (left; unfold id_m_next; lia); exact Hnext.
      * rewrite Hk2 by (left; unfold id_m_next_ok; lia); exact Hnok.
      * intros id Hid; rewrite Hk2, Hk0 by lia; apply Hlo; lia.
      * intros id Hid; rewrite Hk2, Hk0 by lia; apply Hhi; lia.
      * assert (Hset3 := ots_setup_keep e2 e3 Hset2 ltac:(intros id Hid; apply Hk3; unfold id_as, id_bs in Hid; lia)).
        destruct (ots_k_steps_run YieldExit (ots_main_types t) kt e3 m2 Hkt Hset3)
          as [s4 [e4 [Hr4 [He4 [Hl4 [Hacc4 Hk4]]]]]]; try assumption.
        -- rewrite Hk3, Hk2 by (unfold id_m_fa; lia); exact Hfa.
        -- rewrite Hk3, Hk2 by (unfold id_m_fb; lia); exact Hfb.
        -- intros q Hq; rewrite Hk3, Hk2, Hk0 by (unfold id_main_carry_acc; lia); apply Hacc; exact Hq.
        -- intros id Hid; rewrite Hk3, Hk2, Hk0 by lia; apply Hhi; lia.
        -- exact (Hbuf2 Hne Hbuf).
        -- exists (repeat None 9 ++ s2 ++ s3 ++ s4), e4, m2; split; [|split; [|split; [|split; [|split]]]].
           ++ apply Hbody; eapply code_run_app; [exact Hr0 | eapply code_run_app; [exact Hr2 | eapply code_run_app; [exact Hr3 | exact Hr4]]].
           ++ rewrite !run_events_app, He2, He3, He4, <- app_assoc; reflexivity.
           ++ rewrite !length_app, repeat_length; lia.
           ++ exact Hhd2.
           ++ exact Hacc4.
           ++ intros q Hq; fold t NL in Hq; rewrite Hk4 by (unfold id_m_fetch_val, id_m_fetch_base; lia); apply Hfetch3; exact Hq.
  - destruct (ots_k_steps_run YieldExit (ots_main_types t) kt e0 memory Hkt Hset0 Hfa Hfb)
      as [s1 [e1 [Hr1 [He1 [Hl1 [Hacc1 Hk1]]]]]]; try assumption.
    + intros q Hq; rewrite Hk0 by (unfold id_main_carry_acc; lia); apply Hacc; exact Hq.
    + intros id Hid; rewrite Hk0 by lia; apply Hhi; lia.
    + assert (Hset1 := ots_setup_keep e0 e1 Hset0 ltac:(intros id Hid; apply Hk1; unfold id_as, id_bs in Hid; lia)).
      destruct (ots_main_store_held_run YieldExit (ots_main_types t) kt e1 memory Hset1)
        as [s2 [e2 [m2 [Hr2 [He2 [Hl2 [Hhd2 [Ha2 [Hb2 [_ [_ Hk2]]]]]]]]]]]; try assumption.
      * rewrite Hk1 by (unfold id_m_nao; lia); exact Hnao.
      * rewrite Hk1 by (unfold id_m_nbo; lia); exact Hnbo.
      * intros q Hq; rewrite Hk1, Hk0 by (unfold id_main_carry_held; lia); apply Hheld; exact Hq.
      * intros id Hid; rewrite Hk1, Hk0 by lia; apply Hhi; lia.
      * assert (Hset2 := ots_setup_keep e1 e2 Hset1 ltac:(intros id Hid; apply Hk2; unfold id_as, id_bs in Hid; lia)).
        destruct (ots_iter_fetch_run YieldExit (ots_main_types t) kt e2 m2 Hkt Hset2)
          as [s3 [e3 [Hr3 [He3 [Hl3 [Hfetch3 Hk3]]]]]]; try assumption.
        -- rewrite Hk2, Hk1 by (unfold id_m_next; lia); exact Hnext.
        -- rewrite Hk2, Hk1 by (unfold id_m_next_ok; lia); exact Hnok.
        -- intros id Hid; rewrite Hk2, Hk1, Hk0 by lia; apply Hlo; lia.
        -- intros id Hid; rewrite Hk2, Hk1, Hk0 by lia; apply Hhi; lia.
        -- exists ((repeat None 9 ++ s1) ++ s2 ++ s3), e3, m2; split; [|split; [|split; [|split; [|split]]]].
           ++ apply Hbody; rewrite app_nil_r; eapply code_run_app; [eapply code_run_app; [exact Hr0 | exact Hr1] | eapply code_run_app; [exact Hr2 | exact Hr3]].
           ++ rewrite !run_events_app, He1, He2, He3; reflexivity.
           ++ rewrite !length_app, repeat_length; lia.
           ++ exact Hhd2.
           ++ intros q Hq; rewrite Hk3, Hk2 by (unfold id_m_acc_step; lia); apply Hacc1; exact Hq.
           ++ exact Hfetch3.
Qed.

(** Entering the steady-state loop from [ots_pro_next] *)
Lemma ots_begin_steady_step : forall penv memory,
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  forall next_control,
    enter_loop Index64 (ots_steady_parent plan penv) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_steady_body plan) 0 (Z.of_nat (FULL - 2)) 1 (ots_carry_vals 0) FinishThread =
    Returned next_control ->
    phase_run Index64 cfg context (ots_pro_next plan penv) memory [None] next_control memory.
Proof.
  intros penv memory Hpro next_control Henter.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle.
  assert (Hget : forall id, (id < 100)%nat ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then penv id else None) = penv id).
  { intros id H; rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity. }
  pose proof (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro) as Hset.
  econstructor; [| reflexivity | constructor].
  unfold ots_pro_next, ots_after_pro, ots_s_block, step_thread; rewrite checked; cbn [app fold_right bind_execution ots_s_steady_loop].
  unfold lookup_scalar.
  rewrite <- (Hget id_zero ltac:(id_lia)), (oset_zero _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  rewrite <- (Hget id_nm ltac:(id_lia)), (oset_nm _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  rewrite <- (Hget id_one ltac:(id_lia)), (oset_one _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  cbn [bind_execution index_val].
  assert (Hinit : lookup_bindings penv (repeat id_fz NA ++ map id_pro1_val (seq 0 NL)) = Returned (ots_carry_vals 0)).
  { unfold ots_carry_vals; apply lookup_bindings_app.
    - rewrite lookup_bindings_repeat with (v := fb 0) by (rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset)).
      f_equal; clear; induction NA as [|n IH]; [reflexivity|].
      rewrite seq_S, map_app; cbn [map].
      replace (repeat (fb 0) (S n)) with (repeat (fb 0) n ++ [fb 0]) by (clear; induction n; cbn; [reflexivity | f_equal; exact IHn]).
      rewrite IH; reflexivity.
    - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq; apply (opro_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); fold t NL; lia. }
  fold t BK FULL NA NL; rewrite Hinit; cbn [bind_execution].
  unfold begin_loop; cbn [resume_results ots_steady_parent]; fold t NA NL.
  rewrite !length_app, !length_map, !length_seq, repeat_length, !Nat.eqb_refl; cbn [andb].
  cbn [scalar_arguments_check]; rewrite !value_wfb_index by (rewrite modulus_value; lia); cbn [andb].
  rewrite ots_carry_vals_check; cbn [andb].
  assert (Hs0 : signed_bits Index64 Index 0 = 0) by reflexivity.
  assert (Hs1 : signed_bits Index64 Index 1 = 1) by reflexivity.
  assert (Hsf : signed_bits Index64 Index (Z.of_nat (FULL - 2)) = Z.of_nat (FULL - 2)).
  { unfold signed_bits, normalize_bits; change (scalar_modulus Index64 Index) with (2^64); change (scalar_half Index64 Index) with (2^63); rewrite Z.mod_small by lia; destruct (Z.geb_spec (Z.of_nat (FULL - 2)) (2^63)); lia. }
  rewrite Hs0, Hs1, Hsf; cbn [scalar_type_eqb value_type andb Z.ltb].
  transitivity (bind_execution (Returned next_control) (fun active : thread_control => Returned (active, memory))); [| reflexivity].
  f_equal; exact Henter.
Qed.

(** Entering the guarded loop at [FULL - 2] after the steady-state loop exits *)
Lemma ots_begin_main_step : forall penv2 memory,
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv2 ->
  (forall q, (q < NA)%nat -> penv2 (id_steady_res_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid (FULL - 2) q)) ->
  (forall q, (q < NL)%nat -> penv2 (id_steady_res_held q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid (S (FULL - 2)) q)) ->
  forall next_control,
    enter_loop Index64 (ots_main_parent plan penv2) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_main_body plan) (Z.of_nat (FULL - 2)) (Z.of_nat FULL) 1 (ots_carry_vals (FULL - 2)) FinishThread =
    Returned next_control ->
    phase_run Index64 cfg context (ThreadRunning ReturnExit [] (ots_after_steady plan) penv2 FinishThread) memory [None] next_control memory.
Proof.
  intros penv memory Hpro Hsta Hsth next_control Henter.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle.
  assert (Hget : forall id, (id < 100)%nat ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then penv id else None) = penv id).
  { intros id H; rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity. }
  pose proof (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro) as Hset.
  econstructor; [| reflexivity | constructor].
  unfold ots_after_steady, ots_s_block, step_thread; rewrite checked; cbn [app fold_right bind_execution ots_s_main_loop].
  unfold lookup_scalar.
  rewrite <- (Hget id_nm ltac:(id_lia)), (oset_nm _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  rewrite <- (Hget id_full ltac:(id_lia)), (oset_full _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  rewrite <- (Hget id_one ltac:(id_lia)), (oset_one _ _ _ _ _ _ _ _ _ _ _ _ Hset).
  cbn [bind_execution index_val].
  assert (Hinit : lookup_bindings penv (map id_steady_res_acc (seq 0 NA) ++ map id_steady_res_held (seq 0 NL)) = Returned (ots_carry_vals (FULL - 2))).
  { unfold ots_carry_vals; apply lookup_bindings_app.
    - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq; apply Hsta; lia.
    - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq; apply Hsth; lia. }
  fold t BK FULL NA NL; rewrite Hinit; cbn [bind_execution].
  unfold begin_loop; cbn [resume_results ots_main_parent]; fold t NA NL.
  rewrite !length_app, !length_map, !length_seq, repeat_length, !Nat.eqb_refl; cbn [andb].
  cbn [scalar_arguments_check]; rewrite !value_wfb_index by (rewrite modulus_value; lia); cbn [andb].
  rewrite ots_carry_vals_check; cbn [andb].
  assert (Hs1 : signed_bits Index64 Index 1 = 1) by reflexivity.
  assert (Hsl : signed_bits Index64 Index (Z.of_nat (FULL - 2)) = Z.of_nat (FULL - 2)).
  { unfold signed_bits, normalize_bits; change (scalar_modulus Index64 Index) with (2^64); change (scalar_half Index64 Index) with (2^63); rewrite Z.mod_small by lia; destruct (Z.geb_spec (Z.of_nat (FULL - 2)) (2^63)); lia. }
  assert (Hsf : signed_bits Index64 Index (Z.of_nat FULL) = Z.of_nat FULL).
  { unfold signed_bits, normalize_bits; change (scalar_modulus Index64 Index) with (2^64); change (scalar_half Index64 Index) with (2^63); rewrite Z.mod_small by lia; destruct (Z.geb_spec (Z.of_nat FULL) (2^63)); lia. }
  rewrite Hsl, Hs1, Hsf; cbn [scalar_type_eqb value_type andb Z.ltb].
  transitivity (bind_execution (Returned next_control) (fun active : thread_control => Returned (active, memory))); [| reflexivity].
  f_equal; exact Henter.
Qed.

(** Yielding from iteration [kt] at [ots_loop_next] *)
Lemma ots_yield_main_step : forall penv benv kt memory next_control,
  ots_iter_body_env penv benv kt ->
  enter_loop Index64 (ots_loop_parent plan penv FULL kt) id_main_t
    (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
    (ots_main_types t) (ots_iter_body plan FULL kt) (Z.of_nat (S kt)) (Z.of_nat (ots_loop_upper FULL kt)) 1 (ots_carry_vals (S kt)) FinishThread =
  Returned next_control ->
  phase_run Index64 cfg context (ots_loop_next plan penv FULL kt benv) memory [None] next_control memory.
Proof.
  intros penv benv kt memory next_control [Hacc Hfetch] Henter.
  econstructor; [| reflexivity | constructor].
  unfold ots_loop_next, ots_main_yield, step_thread; rewrite checked; cbn [bind_execution exit_eqb].
  assert (Hlook : lookup_bindings benv (map (id_m_acc_step (BK - 1)) (seq 0 NA) ++ map id_m_fetch_val (seq 0 NL)) =
    Returned (ots_carry_vals (S kt))).
  { unfold ots_carry_vals; apply lookup_bindings_app.
    - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq; apply Hacc; fold t NA; lia.
    - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq; apply Hfetch; fold t NL; lia. }
  fold t BK NA NL; rewrite Hlook; cbn [bind_execution].
  rewrite ots_carry_vals_check.
  cbn [resume_continuation ots_main_cont loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
  replace (Z.of_nat kt + 1) with (Z.of_nat (S kt)) by lia.
  transitivity (bind_execution (Returned next_control) (fun active : thread_control => Returned (active, memory))); [| reflexivity].
  f_equal; exact Henter.
Qed.

Theorem ots_phase_main_first : forall penv memory,
  view_allocation vas <> view_allocation vbs ->
  (0 < FULL)%nat ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  ots_steady_fresh penv ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile 0%nat memory ->
  exists steps penv' benv' final_memory,
    phase_run Index64 cfg context (ots_pro_next plan penv) memory steps
      (ots_loop_stop plan penv' FULL 0%nat benv') final_memory /\
    run_events steps = ots_main_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid 0%nat /\
    (length steps <= ots_main_fuel t)%nat /\
    memory_headers_equal memory final_memory /\
    ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv' /\
    ((0 < FULL - 2)%nat -> ots_steady_fresh penv') /\
    ots_iter_body_env penv' benv' 0%nat.
Proof.
  intros penv memory Hne Hpos Hpro Hfresh Ha Hb Hsc Hbuf.
  destruct (Nat.ltb_spec 0 (FULL - 2)) as [Hst | Hmn].
  - destruct (ots_enter_main_iter penv 0%nat Hpos Hpro) as [benv [Henter [Ht [Hacc [Hheld Hkeep]]]]].
    assert (Henter' : enter_loop Index64 (ots_steady_parent plan penv) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_steady_body plan) 0 (Z.of_nat (FULL - 2)) 1 (ots_carry_vals 0) FinishThread =
      Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL 0) benv (ots_main_cont plan penv FULL 0))).
    { rewrite <- Henter; unfold ots_loop_parent, ots_iter_body, ots_loop_upper; rewrite (ots_steady_split_true FULL 0 Hst); reflexivity. }
    pose proof (ots_begin_steady_step penv memory Hpro _ Henter') as Hstep.
    destruct (ots_main_iter_run penv benv 0%nat memory Hne Hpos Hpro Ht Hacc Hheld Hkeep Ha Hb Hsc Hbuf)
      as [steps [benv' [final_memory [Hrun [Hev [Hlen [Hhd Hbody]]]]]]].
    exists ([None] ++ steps), penv, benv', final_memory; split_and.
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep | exact Hrun].
    + cbn [app run_events]; exact Hev.
    + rewrite length_app; cbn [length]; unfold ots_main_fuel; fold BK NL; lia.
    + exact Hhd.
    + exact Hpro.
    + intros _; exact Hfresh.
    + exact Hbody.
  - assert (Hz : (FULL - 2 = 0)%nat) by lia.
    destruct (ots_exit_steady penv Hpro Hfresh) as [penv2 [Hexit [Hpro2 [Hsta Hsth]]]].
    assert (Hexit' : enter_loop Index64 (ots_steady_parent plan penv) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_steady_body plan) 0 (Z.of_nat (FULL - 2)) 1 (ots_carry_vals 0) FinishThread =
      Returned (ThreadRunning ReturnExit [] (ots_after_steady plan) penv2 FinishThread)).
    { rewrite Hz in Hexit |- *; exact Hexit. }
    pose proof (ots_begin_steady_step penv memory Hpro _ Hexit') as Hstep1.
    destruct (ots_enter_main_iter penv2 0%nat Hpos Hpro2) as [benv [Henter [Ht [Hacc [Hheld Hkeep]]]]].
    assert (Henter' : enter_loop Index64 (ots_main_parent plan penv2) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_main_body plan) (Z.of_nat (FULL - 2)) (Z.of_nat FULL) 1 (ots_carry_vals (FULL - 2)) FinishThread =
      Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL 0) benv (ots_main_cont plan penv2 FULL 0))).
    { rewrite Hz, <- Henter; unfold ots_loop_parent, ots_iter_body, ots_loop_upper; rewrite (ots_steady_split_false FULL 0 Hmn); reflexivity. }
    pose proof (ots_begin_main_step penv2 memory Hpro2 Hsta Hsth _ Henter') as Hstep2.
    destruct (ots_main_iter_run penv2 benv 0%nat memory Hne Hpos Hpro2 Ht Hacc Hheld Hkeep Ha Hb Hsc Hbuf)
      as [steps [benv' [final_memory [Hrun [Hev [Hlen [Hhd Hbody]]]]]]].
    exists ([None] ++ [None] ++ steps), penv2, benv', final_memory; split_and.
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep1|].
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep2 | exact Hrun].
    + cbn [app run_events]; exact Hev.
    + rewrite !length_app; cbn [length]; unfold ots_main_fuel; fold BK NL; lia.
    + exact Hhd.
    + exact Hpro2.
    + intros H; lia.
    + exact Hbody.
Qed.

Theorem ots_phase_main_next : forall penv benv kt memory,
  view_allocation vas <> view_allocation vbs ->
  (S kt < FULL)%nat ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  ((kt < FULL - 2)%nat -> ots_steady_fresh penv) ->
  ots_iter_body_env penv benv kt ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile (S kt) memory ->
  exists steps penv' benv' final_memory,
    phase_run Index64 cfg context (ots_loop_next plan penv FULL kt benv) memory steps
      (ots_loop_stop plan penv' FULL (S kt) benv') final_memory /\
    run_events steps = ots_main_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid (S kt) /\
    (length steps <= ots_main_fuel t)%nat /\
    memory_headers_equal memory final_memory /\
    ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv' /\
    ((S kt < FULL - 2)%nat -> ots_steady_fresh penv') /\
    ots_iter_body_env penv' benv' (S kt).
Proof.
  intros penv benv kt memory Hne Hlt Hpro Hfresh Hbody Ha Hb Hsc Hbuf.
  destruct (Nat.lt_ge_cases (S kt) (FULL - 2)) as [Hst | Hge].
  - (* both iterations in the steady-state loop *)
    destruct (ots_enter_main_iter penv (S kt) Hlt Hpro) as [benv2 [Henter [Ht [Hacc [Hheld Hkeep]]]]].
    assert (Henter' : enter_loop Index64 (ots_loop_parent plan penv FULL kt) id_main_t
      (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
      (ots_main_types t) (ots_iter_body plan FULL kt) (Z.of_nat (S kt)) (Z.of_nat (ots_loop_upper FULL kt)) 1 (ots_carry_vals (S kt)) FinishThread =
      Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL (S kt)) benv2 (ots_main_cont plan penv FULL (S kt)))).
    { rewrite <- Henter; unfold ots_loop_parent, ots_iter_body, ots_loop_upper.
      rewrite (ots_steady_split_true FULL kt ltac:(lia)), (ots_steady_split_true FULL (S kt) Hst); reflexivity. }
    pose proof (ots_yield_main_step penv benv kt memory _ Hbody Henter') as Hstep.
    destruct (ots_main_iter_run penv benv2 (S kt) memory Hne Hlt Hpro Ht Hacc Hheld Hkeep Ha Hb Hsc Hbuf)
      as [steps [benv' [final_memory [Hrun [Hev [Hlen [Hhd Hbody']]]]]]].
    exists ([None] ++ steps), penv, benv', final_memory; split_and.
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep | exact Hrun].
    + cbn [app run_events]; exact Hev.
    + rewrite length_app; cbn [length]; unfold ots_main_fuel; fold BK NL; lia.
    + exact Hhd.
    + exact Hpro.
    + intros _; apply Hfresh; lia.
    + exact Hbody'.
  - destruct (Nat.lt_ge_cases kt (FULL - 2)) as [Hkst | Hkge].
    + (* crossing: steady-state loop exits at [FULL - 2], guarded loop starts *)
      assert (Hcross : (S kt = FULL - 2)%nat) by lia.
      destruct (ots_exit_steady penv Hpro (Hfresh Hkst)) as [penv2 [Hexit [Hpro2 [Hsta Hsth]]]].
      assert (Hexit' : enter_loop Index64 (ots_loop_parent plan penv FULL kt) id_main_t
        (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
        (ots_main_types t) (ots_iter_body plan FULL kt) (Z.of_nat (S kt)) (Z.of_nat (ots_loop_upper FULL kt)) 1 (ots_carry_vals (S kt)) FinishThread =
        Returned (ThreadRunning ReturnExit [] (ots_after_steady plan) penv2 FinishThread)).
      { unfold ots_loop_parent, ots_iter_body, ots_loop_upper; rewrite (ots_steady_split_true FULL kt Hkst), Hcross; exact Hexit. }
      pose proof (ots_yield_main_step penv benv kt memory _ Hbody Hexit') as Hstep1.
      destruct (ots_enter_main_iter penv2 (S kt) Hlt Hpro2) as [benv2 [Henter [Ht [Hacc [Hheld Hkeep]]]]].
      assert (Henter' : enter_loop Index64 (ots_main_parent plan penv2) id_main_t
        (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
        (ots_main_types t) (ots_main_body plan) (Z.of_nat (FULL - 2)) (Z.of_nat FULL) 1 (ots_carry_vals (FULL - 2)) FinishThread =
        Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL (S kt)) benv2 (ots_main_cont plan penv2 FULL (S kt)))).
      { rewrite <- Hcross, <- Henter; unfold ots_loop_parent, ots_iter_body, ots_loop_upper.
        rewrite (ots_steady_split_false FULL (S kt) Hge); reflexivity. }
      pose proof (ots_begin_main_step penv2 memory Hpro2 Hsta Hsth _ Henter') as Hstep2.
      destruct (ots_main_iter_run penv2 benv2 (S kt) memory Hne Hlt Hpro2 Ht Hacc Hheld Hkeep Ha Hb Hsc Hbuf)
        as [steps [benv' [final_memory [Hrun [Hev [Hlen [Hhd Hbody']]]]]]].
      exists ([None] ++ [None] ++ steps), penv2, benv', final_memory; split_and.
      * apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep1|].
        apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep2 | exact Hrun].
      * cbn [app run_events]; exact Hev.
      * rewrite !length_app; cbn [length]; unfold ots_main_fuel; fold BK NL; lia.
      * exact Hhd.
      * exact Hpro2.
      * intros H; lia.
      * exact Hbody'.
    + (* both iterations in the guarded loop *)
      destruct (ots_enter_main_iter penv (S kt) Hlt Hpro) as [benv2 [Henter [Ht [Hacc [Hheld Hkeep]]]]].
      assert (Henter' : enter_loop Index64 (ots_loop_parent plan penv FULL kt) id_main_t
        (map id_main_carry_acc (seq 0 NA) ++ map id_main_carry_held (seq 0 NL))
        (ots_main_types t) (ots_iter_body plan FULL kt) (Z.of_nat (S kt)) (Z.of_nat (ots_loop_upper FULL kt)) 1 (ots_carry_vals (S kt)) FinishThread =
        Returned (ThreadRunning YieldExit (ots_main_types t) (ots_iter_body plan FULL (S kt)) benv2 (ots_main_cont plan penv FULL (S kt)))).
      { rewrite <- Henter; unfold ots_loop_parent, ots_iter_body, ots_loop_upper.
        rewrite (ots_steady_split_false FULL kt Hkge), (ots_steady_split_false FULL (S kt) Hge); reflexivity. }
      pose proof (ots_yield_main_step penv benv kt memory _ Hbody Henter') as Hstep.
      destruct (ots_main_iter_run penv benv2 (S kt) memory Hne Hlt Hpro Ht Hacc Hheld Hkeep Ha Hb Hsc Hbuf)
        as [steps [benv' [final_memory [Hrun [Hev [Hlen [Hhd Hbody']]]]]]].
      exists ([None] ++ steps), penv, benv', final_memory; split_and.
      * apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep | exact Hrun].
      * cbn [app run_events]; exact Hev.
      * rewrite length_app; cbn [length]; unfold ots_main_fuel; fold BK NL; lia.
      * exact Hhd.
      * exact Hpro.
      * intros H; lia.
      * exact Hbody'.
Qed.

End ThreadRuns.
