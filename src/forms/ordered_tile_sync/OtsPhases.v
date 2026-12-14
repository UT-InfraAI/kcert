(** * Single-thread phase runs for the synchronous double-buffered ordered FP32
    tiled GEMM candidate (KCert #1649 Phase 1): tail loop, epilogue, and
    unified phase theorems re-exporting [OtsPrologue] and [OtsMainLoop]. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding
  LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsStaging OtsNormalized OtsLayout OtsStructured OtsPhaseSteps OtsEpRun OtsSetup OtsAddress.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Forms.ordered_tile_sync Require Export OtsPrologue OtsMainLoop.
Section ThreadRuns.
Variable plan : ots_plan.
Variable limit : nat.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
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
Let D_raw i := word_raw cfg (D_bytes i).
Variable ed : Z.
Hypothesis Hd_neq_c : ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc.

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
Proof. pose proof TF; pose proof Hbn_bd; pose proof Hbp_range; rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat BP <= 64 * Z.of_nat BP) by (apply Z.mul_le_mono_nonneg_r; lia); lia. Qed.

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


Local Lemma ots_arith_all_run : forall expected types (id_mul_fn id_acc_fn ael_fn bel_fn acc_in_fn : nat -> nat)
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

(** Full main-loop iteration body: [ots_s_main_compute ++ ots_s_main_store_held ++ ots_s_main_fetch_next] *)

Lemma ots_tail_step_run : forall expected types env memory k acc_vals,
  (k < REM)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  env id_tail_k = index_val (Z.of_nat k) ->
  env id_t_fa = index_val (Z.of_nat ((FULL mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) ->
  env id_t_fb = index_val (Z.of_nat ((FULL mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) ->
  (forall q, (q < NA)%nat -> env (id_tail_carry_acc q) = f32_val (acc_vals q) /\ raw_ok (acc_vals q)) ->
  (forall id, (126 <= id < 130)%nat -> env id = None) ->
  (forall id, ((202 * 1000) <= id < (205 * 1000))%nat -> env id = None) ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile FULL memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_tail_body plan) env memory steps env' memory /\
    run_events steps = ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid FULL k /\
    (length steps <= 4 + ots_k_step_fuel t)%nat /\
    (forall q, (q < NA)%nat ->
      env' (id_t_acc q) = f32_val (gt_step s (gt_stage_a s t A_raw kact tile FULL k (gt_local_row t tid (q / TN)))
                                             (gt_stage_b s t B_raw kact tile FULL k (gt_local_col t tid (q mod TN)))
                                             (acc_vals q))).
Proof.
  intros expected types env memory k acc_vals Hk Hset Htk Htfa Htfb Hacc Hfr_c Hfr_t Hsc Hbuf.
  pose proof TF as Htf; pose proof Hrem_lt as Hrm; pose proof Hap_bd as Hap; pose proof Hbn_bd as Hbn.
  assert (Hk_lt : (k < BK)%nat) by lia.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hhdr : exists e1,
    code_run Index64 cfg context expected types
      [ ots_s_binop id_t_ka Mul id_tail_k id_c_ap;
        ots_s_binop id_t_kb Mul id_tail_k (ots_id_bp plan);
        ots_s_binop id_t_fka Add id_t_fa id_t_ka;
        ots_s_binop id_t_fkb Add id_t_fb id_t_kb ]
      env memory (repeat None 4) e1 memory /\
    e1 id_t_fka = index_val (Z.of_nat ((FULL mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4 + k * AP)) /\
    e1 id_t_fkb = index_val (Z.of_nat ((FULL mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4 + k * BP)) /\
    (forall id, (id < 126)%nat \/ (130 <= id)%nat -> e1 id = env id)).
  { pose proof Hbkap_bd; pose proof Hbkbn_bd; pose proof Hbm_bd; pose proof Hbn_bd; pose proof Hbp_range.
    assert (Hkap_le : (k * AP <= BK * AP)%nat) by (apply Nat.mul_le_mono_r; lia).
    assert (Hkbn_le : (k * BP <= BK * BP)%nat) by (apply Nat.mul_le_mono_r; lia).
    assert (Hmod_ap_le : (FULL mod 2 * (BK * AP) <= BK * AP)%nat) by (pose proof (Nat.mod_upper_bound FULL 2 ltac:(lia)); destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_bn_le : (FULL mod 2 * (BK * BP) <= BK * BP)%nat) by (pose proof (Nat.mod_upper_bound FULL 2 ltac:(lia)); destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hfa0_bd : Z.of_nat ((tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4) < 2^30).
    { pose proof (gt_local_row_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlr0; unfold gt_local_row in Hlr0; fold WM LM LN in Hlr0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlr0 by lia; lia. }
    assert (Hfb0_bd : Z.of_nat ((tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4) < 2^30).
    { pose proof (gt_local_col_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlc0; unfold gt_local_col in Hlc0; fold WN LN in Hlc0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlc0 by lia; lia. }
    eexists; split_and.
    - change (repeat (@None byte_access_event) 4) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | exact Htk | rewrite <- (Hget id_c_ap ltac:(id_lia)); exact (oset_c_ap _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t AP; lia | fold t AP; rewrite <- Nat2Z.inj_mul; lia | apply Hfr_c; id_lia] |].
      fold t AP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | rewrite extend_other by id_lia; exact Htk | rewrite extend_other by (pose proof (ots_id_bp_small plan); unfold id_t_ka; lia); rewrite <- (Hget (ots_id_bp plan) ltac:(left; apply ots_id_bp_small)); exact (oset_c_bp _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BT BP; pose proof Hbp_range; lia | fold t BT BP; rewrite <- Nat2Z.inj_mul; lia | rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BT BP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; exact Htfa | rewrite extend_other by id_lia; apply extend_same | lia | lia | lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      rewrite <- Nat2Z.inj_add.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; exact Htfb | rewrite extend_other by id_lia; apply extend_same | lia | lia | lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia].
    - rewrite extend_other by id_lia; apply extend_same.
    - rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; lia.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity. }
  destruct Hhdr as [e1 [Hrun_h [Hfka [Hfkb Hkeep_h]]]].
  (* Notice: ots_s_load_a_elem 0 id_t_fka id_t_a_base adds 0*AP to id_t_fka = fa + k*AP,
     which gives the exact same index as ots_s_load_a_elem k id_t_fa! *)
  assert (Hload_a : exists sa ea1,
    code_run Index64 cfg context expected types
      (flat_map (fun g => flat_map (ots_s_load_a_elem plan 0 id_t_fka id_t_a_base g) (seq 0 4)) (seq 0 (TM / 4)))
      e1 memory sa ea1 memory /\
    run_events sa =
      flat_map (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let rho := gt_local_row t tid e in
        let sidx := ((FULL mod 2) * (BK * AP) + k * AP + rho)%nat in
        [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile FULL k rho)]) (seq 0 4)) (seq 0 (TM / 4)) /\
    (length sa <= 3 * TM)%nat /\
    (forall e, (e < TM)%nat -> ea1 (id_t_ael e) = f32_val (gt_stage_a s t A_raw kact tile FULL k (gt_local_row t tid e))) /\
    (forall id, (id < (202 * 1000))%nat \/ ((203 * 1000) <= id)%nat -> ea1 id = e1 id)).
  { assert (Htm4 : (4 * (TM / 4) = TM)%nat) by (pose proof (Nat.div_mod TM 4 ltac:(lia)); lia).
    destruct Hsc as [Has_r _]; destruct Hbuf as [Hbuf_a _].
    set (inv_g := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
      m = memory /\
      (forall id, (id < (202 * 1000))%nat \/ (id_t_a_base (4 * length done)%nat <= id)%nat -> e id = e1 id) /\
      (forall idx, (idx < 4 * length done)%nat -> e (id_t_ael idx) = f32_val (gt_stage_a s t A_raw kact tile FULL k (gt_local_row t tid idx)))).
    destruct (code_run_items_bounded_in nat Index64 cfg context expected types
      (fun g => flat_map (ots_s_load_a_elem plan 0 id_t_fka id_t_a_base g) (seq 0 4)) inv_g
      (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let rho := gt_local_row t tid e in
        let sidx := ((FULL mod 2) * (BK * AP) + k * AP + rho)%nat in
        [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile FULL k rho)]) (seq 0 4))
      12%nat (seq 0 (TM / 4)) e1 memory) as [sa [ea1 [ma1 [Hra [Hea1 [[-> [Hka Hva]] Hla]]]]]].
    - intros done g after e m Hsplit [-> [Hkeep Hvals]].
      destruct (seq_split 0 (TM / 4) done g after Hsplit) as [Hg [Hg_lt _]]; rewrite Nat.add_0_l in Hg; subst g.
      set (inv_l := fun (ldone : list nat) (el : runtime_environment) (ml : byte_memory) =>
        ml = memory /\
        (forall id, (id < id_t_a_base (4 * length done)%nat)%nat \/ (id_t_a_base (4 * length done + length ldone) <= id)%nat -> el id = e id) /\
        (forall l, (l < length ldone)%nat -> el (id_t_ael (4 * length done + l)) = f32_val (gt_stage_a s t A_raw kact tile FULL k (gt_local_row t tid (4 * length done + l))))).
      destruct (code_run_items_bounded_in nat Index64 cfg context expected types
        (ots_s_load_a_elem plan 0 id_t_fka id_t_a_base (length done)) inv_l
        (fun lane_el =>
          let e0 := (4 * length done + lane_el)%nat in
          let rho := gt_local_row t tid e0 in
          let sidx := ((FULL mod 2) * (BK * AP) + k * AP + rho)%nat in
          [ots_read_as_ev cfg context vas das bas sidx (gt_stage_a s t A_raw kact tile FULL k rho)])
        3%nat (seq 0 4) e memory) as [st [el' [ml' [Hrl [Hel [[-> [Hkeepl Hvalsl]] Hll]]]]]].
      + intros ldone lane_el lafter el ml Hlsplit [-> [Hkeepl Hvalsl]].
        destruct (seq_split 0 4 ldone lane_el lafter Hlsplit) as [Hl_eq [Hl_lt _]]; rewrite Nat.add_0_l in Hl_eq; subst lane_el.
        set (idx := (4 * length done + length ldone)%nat).
        assert (Hidx_lt : (idx < TM)%nat) by (unfold idx; lia).
        set (rho := gt_local_row t tid idx).
        assert (Hrho_lt : (rho < BM)%nat) by (exact (gt_local_row_bound s t G_geom tid idx Htid_lt Hidx_lt)).
        assert (Hrho_eq : rho = ((tid / 32 / gt_warps_n t) * WM + length done * (LM * 4) + (tid mod 32 / LN) * 4 + length ldone)%nat).
        { unfold rho, gt_local_row; fold WM LM LN.
          replace (idx / 4)%nat with (length done) by (unfold idx; rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
          replace (idx mod 4)%nat with (length ldone) by (unfold idx; rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
          reflexivity. }
        set (sidx := ((FULL mod 2) * (BK * AP) + k * AP + rho)%nat).
        assert (Hsidx_eq : ((FULL mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4 + k * AP +
                            (0 * AP + length done * LM * 4 + length ldone))%nat = sidx) by (unfold sidx; rewrite Hrho_eq; lia).
        assert (Hsidx_lt : (sidx < gt_a_scratch t)%nat).
        { unfold sidx, gt_a_scratch; fold BK AP; pose proof (Nat.mod_upper_bound FULL 2 ltac:(lia)); assert (k * AP + rho < BK * AP)%nat by (apply nat_mul_add_lt; unfold AP, gt_a_pitch, gt_apad in *; lia); destruct (FULL mod 2)%nat as [|[|?]]; lia. }
        assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkap_bd; unfold sidx, gt_a_scratch in Hsidx_lt; fold BK AP in Hsidx_lt; lia).
        assert (Hval_ok : raw_ok (gt_stage_a s t A_raw kact tile FULL k rho)) by (apply gt_stage_a_ok).
        unfold ots_s_load_a_elem; fold t AP LM idx.
        eexists; eexists; exists memory; unfold inv_l; split_and; [ | | reflexivity | | | ].
        * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeepl by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep_h by (right; unfold id_t_a_base; lia); apply Hfr_t; unfold id_t_a_base, idx; lia] |].
          eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeepl by (left; id_lia); rewrite Hkeep by (left; id_lia); exact Hfka | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | rewrite extend_other by lia; rewrite Hkeepl by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep_h by (right; unfold id_t_a_base; lia); apply Hfr_t; unfold id_t_a_base, idx; lia] |].
          rewrite <- Nat2Z.inj_add, Hsidx_eq.
          apply code_run_single; intros rest.
          eapply segment_word_load; [exact checked | exact Has_r | | rewrite !extend_other by id_lia; rewrite Hkeepl by (left; id_lia); rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (right; id_lia); rewrite <- (Hget id_as ltac:(right; left; reflexivity)); exact (oset_as _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | apply Hbuf_a; assumption | apply bind_fresh_extend; rewrite !extend_other by lia; rewrite Hkeepl by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep by (right; unfold id_t_a_base, idx; lia); rewrite Hkeep_h by (right; unfold id_t_a_base; lia); apply Hfr_t; unfold id_t_a_base, idx; lia]; fold t; lia.
        * reflexivity.
        * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
          rewrite !extend_other by (unfold id_t_a_base, idx in *; lia); apply Hkeepl; destruct Hid; [left; exact H | right; unfold id_t_a_base, idx in *; lia].
        * intros l Hl; rewrite length_app in Hl; cbn [length] in Hl.
          destruct (Nat.eq_dec l (length ldone)) as [-> | Hne].
          -- unfold id_t_ael, id_t_a_base; fold idx; rewrite extend_same, flat_load_binding_word_raw, word_raw_store by exact Hval_ok; reflexivity.
          -- rewrite !extend_other by (unfold id_t_ael, id_t_a_base, idx; lia); apply Hvalsl; lia.
        * cbn [app length]; lia.
      + unfold inv_l; split_and; [reflexivity | intros id _; reflexivity | intros l Hl; cbn in Hl; lia].
      + rewrite length_seq in Hll, Hkeepl, Hvalsl.
        exists st, el', memory; repeat split; try assumption; try reflexivity.
        * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
          rewrite Hkeepl by (unfold id_t_a_base in *; lia); apply Hkeep; unfold id_t_a_base in *; lia.
        * intros idx Hidx; rewrite length_app in Hidx; cbn [length] in Hidx.
          destruct (Nat.lt_ge_cases idx (4 * length done)%nat) as [Hlt | Hge].
          -- rewrite Hkeepl by (left; unfold id_t_ael, id_t_a_base; lia); apply Hvals; exact Hlt.
          -- replace idx with (4 * length done + (idx - 4 * length done))%nat by lia; apply Hvalsl; lia.
    - unfold inv_g; split_and; [reflexivity | intros id _; reflexivity | intros idx Hidx; cbn in Hidx; lia].
    - rewrite length_seq, Htm4 in Hka, Hva; rewrite length_seq in Hla.
      exists sa, ea1; repeat split; try assumption; [lia | intros id Hid; apply Hka; unfold id_t_a_base; lia]. }
  destruct Hload_a as [sa [ea1 [Hra [Hea1 [Hla [Hva Hka]]]]]].
  assert (Hload_b : exists sb eb1,
    code_run Index64 cfg context expected types
      (flat_map (fun g => flat_map (ots_s_load_b_elem plan 0 id_t_fkb id_t_b_base g) (seq 0 4)) (seq 0 (TN / 4)))
      ea1 memory sb eb1 memory /\
    run_events sb =
      flat_map (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let gam := gt_local_col t tid e in
        let sidx := ((FULL mod 2) * (BK * BP) + k * BP + gam)%nat in
        [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile FULL k gam)]) (seq 0 4)) (seq 0 (TN / 4)) /\
    (length sb <= 3 * TN)%nat /\
    (forall e, (e < TN)%nat -> eb1 (id_t_bel e) = f32_val (gt_stage_b s t B_raw kact tile FULL k (gt_local_col t tid e))) /\
    (forall id, (id < (203 * 1000))%nat \/ ((204 * 1000) <= id)%nat -> eb1 id = ea1 id)).
  { assert (Htn4 : (4 * (TN / 4) = TN)%nat) by (pose proof (Nat.div_mod TN 4 ltac:(lia)); lia).
    destruct Hsc as [_ [_ [Hbs_r _]]]; destruct Hbuf as [_ Hbuf_b].
    set (inv_g := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
      m = memory /\
      (forall id, (id < (203 * 1000))%nat \/ (id_t_b_base (4 * length done)%nat <= id)%nat -> e id = ea1 id) /\
      (forall idx, (idx < 4 * length done)%nat -> e (id_t_bel idx) = f32_val (gt_stage_b s t B_raw kact tile FULL k (gt_local_col t tid idx)))).
    destruct (code_run_items_bounded_in nat Index64 cfg context expected types
      (fun g => flat_map (ots_s_load_b_elem plan 0 id_t_fkb id_t_b_base g) (seq 0 4)) inv_g
      (fun g => flat_map (fun lane_el =>
        let e := (4 * g + lane_el)%nat in
        let gam := gt_local_col t tid e in
        let sidx := ((FULL mod 2) * (BK * BP) + k * BP + gam)%nat in
        [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile FULL k gam)]) (seq 0 4))
      12%nat (seq 0 (TN / 4)) ea1 memory) as [sb [eb1 [mb1 [Hrb [Heb1 [[-> [Hkb Hvb]] Hlb]]]]]].
    - intros done g after e m Hsplit [-> [Hkeep Hvals]].
      destruct (seq_split 0 (TN / 4) done g after Hsplit) as [Hg [Hg_lt _]]; rewrite Nat.add_0_l in Hg; subst g.
      set (inv_l := fun (ldone : list nat) (el : runtime_environment) (ml : byte_memory) =>
        ml = memory /\
        (forall id, (id < id_t_b_base (4 * length done)%nat)%nat \/ (id_t_b_base (4 * length done + length ldone) <= id)%nat -> el id = e id) /\
        (forall l, (l < length ldone)%nat -> el (id_t_bel (4 * length done + l)) = f32_val (gt_stage_b s t B_raw kact tile FULL k (gt_local_col t tid (4 * length done + l))))).
      destruct (code_run_items_bounded_in nat Index64 cfg context expected types
        (ots_s_load_b_elem plan 0 id_t_fkb id_t_b_base (length done)) inv_l
        (fun lane_el =>
          let e0 := (4 * length done + lane_el)%nat in
          let gam := gt_local_col t tid e0 in
          let sidx := ((FULL mod 2) * (BK * BP) + k * BP + gam)%nat in
          [ots_read_bs_ev cfg context vbs dbs bbs sidx (gt_stage_b s t B_raw kact tile FULL k gam)])
        3%nat (seq 0 4) e memory) as [st [el' [ml' [Hrl [Hel [[-> [Hkeepl Hvalsl]] Hll]]]]]].
      + intros ldone lane_el lafter el ml Hlsplit [-> [Hkeepl Hvalsl]].
        destruct (seq_split 0 4 ldone lane_el lafter Hlsplit) as [Hl_eq [Hl_lt _]]; rewrite Nat.add_0_l in Hl_eq; subst lane_el.
        set (idx := (4 * length done + length ldone)%nat).
        assert (Hidx_lt : (idx < TN)%nat) by (unfold idx; lia).
        set (gam := gt_local_col t tid idx).
        assert (Hgam_lt : (gam < BN)%nat) by (exact (gt_local_col_bound s t G_geom tid idx Htid_lt Hidx_lt)).
        assert (Hgam_eq : gam = ((tid / 32 mod gt_warps_n t) * WN + length done * (LN * 4) + (tid mod 32 mod LN) * 4 + length ldone)%nat).
        { unfold gam, gt_local_col; fold WN LN.
          replace (idx / 4)%nat with (length done) by (unfold idx; rewrite Nat.mul_comm, Nat.div_add_l, Nat.div_small by lia; lia).
          replace (idx mod 4)%nat with (length ldone) by (unfold idx; rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
          reflexivity. }
        set (sidx := ((FULL mod 2) * (BK * BP) + k * BP + gam)%nat).
        assert (Hsidx_eq : ((FULL mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4 + k * BP +
                            (0 * BP + length done * LN * 4 + length ldone))%nat = sidx) by (unfold sidx; rewrite Hgam_eq; lia).
        assert (Hsidx_lt : (sidx < ots_b_scratch BT t)%nat).
        { unfold sidx; rewrite ots_b_scratch_eq; fold BK BP; pose proof Hbp_range; pose proof (Nat.mod_upper_bound FULL 2 ltac:(lia)); assert (k * BP + gam < BK * BP)%nat by (apply nat_mul_add_lt; lia); destruct (FULL mod 2)%nat as [|[|?]]; lia. }
        assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkbn_bd; unfold sidx in Hsidx_lt; rewrite ots_b_scratch_eq in Hsidx_lt; fold BK BP in Hsidx_lt; lia).
        assert (Hval_ok : raw_ok (gt_stage_b s t B_raw kact tile FULL k gam)) by (apply gt_stage_b_ok).
        unfold ots_s_load_b_elem; fold t BT BP BN LN idx.
        eexists; eexists; exists memory; unfold inv_l; split_and; [ | | reflexivity | | | ].
        * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeepl by (right; unfold id_t_b_base, idx; lia); rewrite Hkeep by (right; unfold id_t_b_base, idx; lia); rewrite Hka by (right; unfold id_t_b_base; lia); rewrite Hkeep_h by (right; unfold id_t_b_base; lia); apply Hfr_t; unfold id_t_b_base, idx; lia] |].
          eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeepl by (left; id_lia); rewrite Hkeep by (left; id_lia); rewrite Hka by (left; id_lia); exact Hfkb | apply extend_same | lia | lia | rewrite <- Nat2Z.inj_add, Hsidx_eq; lia | rewrite extend_other by lia; rewrite Hkeepl by (right; unfold id_t_b_base, idx; lia); rewrite Hkeep by (right; unfold id_t_b_base, idx; lia); rewrite Hka by (right; unfold id_t_b_base; lia); rewrite Hkeep_h by (right; unfold id_t_b_base; lia); apply Hfr_t; unfold id_t_b_base, idx; lia] |].
          rewrite <- Nat2Z.inj_add, Hsidx_eq.
          apply code_run_single; intros rest.
          eapply segment_word_load; [exact checked | exact Hbs_r | | rewrite !extend_other by id_lia; rewrite Hkeepl by (left; id_lia); rewrite Hkeep by (left; id_lia); rewrite Hka by (left; id_lia); rewrite Hkeep_h by (right; id_lia); rewrite <- (Hget id_bs ltac:(right; right; reflexivity)); exact (oset_bs _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | apply Hbuf_b; assumption | apply bind_fresh_extend; rewrite !extend_other by lia; rewrite Hkeepl by (right; unfold id_t_b_base, idx; lia); rewrite Hkeep by (right; unfold id_t_b_base, idx; lia); rewrite Hka by (right; unfold id_t_b_base; lia); rewrite Hkeep_h by (right; unfold id_t_b_base; lia); apply Hfr_t; unfold id_t_b_base, idx; lia]; fold t BT BP; pose proof Hsidx_lt; lia.
        * reflexivity.
        * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
          rewrite !extend_other by (unfold id_t_b_base, idx in *; lia); apply Hkeepl; destruct Hid; [left; exact H | right; unfold id_t_b_base, idx in *; lia].
        * intros l Hl; rewrite length_app in Hl; cbn [length] in Hl.
          destruct (Nat.eq_dec l (length ldone)) as [-> | Hne].
          -- unfold id_t_bel, id_t_b_base; fold idx; rewrite extend_same, flat_load_binding_word_raw, word_raw_store by exact Hval_ok; reflexivity.
          -- rewrite !extend_other by (unfold id_t_bel, id_t_b_base, idx; lia); apply Hvalsl; lia.
        * cbn [app length]; lia.
      + unfold inv_l; split_and; [reflexivity | intros id _; reflexivity | intros l Hl; cbn in Hl; lia].
      + rewrite length_seq in Hll, Hkeepl, Hvalsl.
        exists st, el', memory; repeat split; try assumption; try reflexivity.
        * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid.
          rewrite Hkeepl by (unfold id_t_b_base in *; lia); apply Hkeep; unfold id_t_b_base in *; lia.
        * intros idx Hidx; rewrite length_app in Hidx; cbn [length] in Hidx.
          destruct (Nat.lt_ge_cases idx (4 * length done)%nat) as [Hlt | Hge].
          -- rewrite Hkeepl by (left; unfold id_t_bel, id_t_b_base; lia); apply Hvals; exact Hlt.
          -- replace idx with (4 * length done + (idx - 4 * length done))%nat by lia; apply Hvalsl; lia.
    - unfold inv_g; split_and; [reflexivity | intros id _; reflexivity | intros idx Hidx; cbn in Hidx; lia].
    - rewrite length_seq, Htn4 in Hkb, Hvb; rewrite length_seq in Hlb.
      exists sb, eb1; repeat split; try assumption; [lia | intros id Hid; apply Hkb; unfold id_t_b_base; lia]. }
  destruct Hload_b as [sb [eb1 [Hrb [Heb1 [Hlb [Hvb Hkb]]]]]].
  destruct (ots_arith_all_run expected types id_t_mul id_t_acc id_t_ael id_t_bel id_tail_carry_acc acc_vals FULL k eb1 memory Hk_lt)
    as [sc [ec1 [Hrc [Hec1 [Hlc [Hvc Hkc]]]]]].
  - intros q Hq; assert (Hqt : (q / TN < TM)%nat) by (apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in *; lia).
    rewrite Hkb by (left; unfold id_t_ael; lia); apply Hva; exact Hqt.
  - intros q Hq; assert (Hqm : (q mod TN < TN)%nat) by (apply Nat.mod_upper_bound; lia); apply Hvb; exact Hqm.
  - intros q Hq; rewrite Hkb by (left; unfold id_tail_carry_acc; lia); rewrite Hka by (left; unfold id_tail_carry_acc; lia); rewrite Hkeep_h by (right; unfold id_tail_carry_acc; lia); apply Hacc; exact Hq.
  - intros q Hq; unfold id_t_mul, id_t_acc; lia.
  - intros q Hq; assert (q / TN < TM)%nat by (apply Nat.Div0.div_lt_upper_bound; unfold NA, ots_na in *; lia);
    assert (q mod TN < TN)%nat by (apply Nat.mod_upper_bound; lia); id_lia.
  - intros id Hid; rewrite Hkb by (right; unfold id_t_mul in *; lia); rewrite Hka by (right; unfold id_t_mul in *; lia); rewrite Hkeep_h by (right; unfold id_t_mul in *; lia); apply Hfr_t; unfold id_t_mul in *; lia.
  - exists (repeat None 4 ++ sa ++ sb ++ sc), ec1; repeat split.
    + unfold ots_s_tail_body; fold TM TN NA.
      eapply code_run_app; [exact Hrun_h | eapply code_run_app; [exact Hra | eapply code_run_app; [exact Hrb | exact Hrc]]].
    + rewrite !run_events_app; cbn [repeat run_events]; rewrite Hea1, Heb1, Hec1, app_nil_r; reflexivity.
    + rewrite !length_app, repeat_length; unfold ots_k_step_fuel; fold TM TN NA; lia.
    + exact Hvc.
Qed.

Lemma ots_tail_value_eq : forall q,
  (q < NA)%nat ->
  fold_left (fun acc' k =>
    gt_step s (gt_stage_a s t A_raw kact tile FULL k (gt_local_row t tid (q / TN)))
              (gt_stage_b s t B_raw kact tile FULL k (gt_local_col t tid (q mod TN))) acc')
    (seq 0 REM) (ots_acc_word s t A_raw B_raw kact tile tid FULL q) =
  gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid (q / TN)) (gt_local_col t tid (q mod TN)).
Proof.
  intros q Hq; pose proof TF as Htf; pose proof Hfull_bk_rem as Hrem_eq; pose proof Hrem_lt as Hrm.
  unfold ots_acc_word, gt_tile_value.
  destruct REM as [|rem'] eqn:Erem.
  - cbn [seq fold_left]; f_equal; f_equal.
    unfold gt_k_tiles; fold BK.
    replace (kact + BK - 1)%nat with (FULL * BK + (BK - 1))%nat by lia.
    rewrite Nat.div_add_l, Nat.div_small by lia; lia.
  - assert (Hkt : gt_k_tiles t kact = S FULL).
    { unfold gt_k_tiles; fold BK.
      replace (kact + BK - 1)%nat with (S FULL * BK + rem')%nat by (cbn [Nat.mul]; lia).
      rewrite Nat.div_add_l, Nat.div_small by lia; lia. }
    rewrite Hkt; rewrite (seq_S FULL 0), fold_left_app; cbn [fold_left].
    unfold gt_window, gt_k_count; fold BK; rewrite Nat.add_0_l.
    replace (Nat.min BK (kact - FULL * BK)) with (S rem') by lia; reflexivity.
Qed.

Lemma ots_d_ready_store : forall m pos bytes,
  length bytes = 4%nat ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes m ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes (store_word m (view_allocation vc) pos bytes).
Proof.
  intros m pos bytes Hlen Hd; unfold ots_d_ready in *.
  destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|exact I].
  destruct Hd as [V [Le W]]; split; [eapply view_at_headers; [exact V | apply store_word_headers] | split; [exact Le|]].
  intros i Hi; apply word_at_store_other; [exact Hlen | left; apply Hd_neq_c; first [discriminate | rewrite On; discriminate] | apply W, Hi].
Qed.

Lemma ots_epilogue_run : forall expected types env memory,
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  (forall q, (q < NA)%nat ->
    env (id_tail_res_acc q) = f32_val (gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid (q / TN)) (gt_local_col t tid (q mod TN)))) ->
  (forall id, (130 <= id < 150)%nat -> env id = None) ->
  (forall id, ((210 * 1000) <= id)%nat -> env id = None) ->
  ots_c_ready cfg owner vc dc bc ec memory ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes memory ->
  exists steps env' final_memory,
    code_run Index64 cfg context expected types (ots_s_epilogue plan) env memory steps env' final_memory /\
    run_events steps = ots_epilogue_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid /\
    (length steps <= 20 + TM * (10 + 23 * TN))%nat /\
    memory_headers_equal memory final_memory.
Proof.
  intros expected types env memory Hset Hres Hfr_e Hfr_hi Hc Hd.
  pose proof TF as Htf; pose proof Hrow_base_le as Hrb_le; pose proof Hcol_base_le as Hcb_le.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hhdr : exists e1,
    code_run Index64 cfg context expected types
      [ ots_s_binop id_e_sr0 Add id_rowb id_wm;
        ots_s_binop id_e_srl Add id_e_sr0 id_lm4;
        ots_s_binop id_e_sc0 Add id_colb id_wn;
        ots_s_binop id_e_scl Add id_e_sc0 id_ln4 ]
      env memory (repeat None 4) e1 memory /\
    e1 id_e_srl = index_val (Z.of_nat (gt_row_base s t tile + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) /\
    e1 id_e_scl = index_val (Z.of_nat (gt_col_base s t tile + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) /\
    (forall id, (id < 130)%nat \/ (134 <= id)%nat -> e1 id = env id)).
  { pose proof (gg_bm _ _ G_geom) as Hbm_eq; pose proof (gg_bn _ _ G_geom) as Hbn_eq; unfold gt_threads in Htid_lt; fold BM BN WM WN in Hbm_eq, Hbn_eq.
    assert (Hwm_le : ((tid / 32 / gt_warps_n t) * WM <= BM)%nat).
    { pose proof (gt_local_row_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlr0; unfold gt_local_row in Hlr0; fold WM LM LN in Hlr0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlr0 by lia; lia. }
    assert (Hwn_le : ((tid / 32 mod gt_warps_n t) * WN <= BN)%nat).
    { pose proof (gt_local_col_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlc0; unfold gt_local_col in Hlc0; fold WN LN in Hlc0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlc0 by lia; lia. }
    eexists; split_and.
    - change (repeat (@None byte_access_event) 4) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite <- (Hget id_rowb ltac:(id_lia)); exact (oset_rowb _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite <- (Hget id_wm ltac:(id_lia)); exact (oset_wm _ _ _ _ _ _ _ _ _ _ _ _ Hset) | fold s t; lia | fold t WM; lia | fold s t WM; lia | apply Hfr_e; id_lia] |].
      fold s t WM; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | apply extend_same | rewrite extend_other by id_lia; rewrite <- (Hget id_lm4 ltac:(id_lia)); exact (oset_lm4 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t LN; assert (tid mod 32 / LN <= 32)%nat by (apply Nat.Div0.div_le_upper_bound; pose proof (Nat.mod_upper_bound tid 32 ltac:(lia)); destruct LN; lia); lia | fold t LN; assert (tid mod 32 / LN <= 32)%nat by (apply Nat.Div0.div_le_upper_bound; pose proof (Nat.mod_upper_bound tid 32 ltac:(lia)); destruct LN; lia); lia | rewrite extend_other by id_lia; apply Hfr_e; id_lia] |].
      fold t LN; rewrite <- Nat2Z.inj_add.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_colb ltac:(id_lia)); exact (oset_colb _ _ _ _ _ _ _ _ _ _ _ _ Hset) | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_wn ltac:(id_lia)); exact (oset_wn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | fold s t; lia | fold t WN; lia | fold s t WN; lia | repeat rewrite extend_other by id_lia; apply Hfr_e; id_lia] |].
      fold s t WN; rewrite <- Nat2Z.inj_add.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_ln4 ltac:(id_lia)); exact (oset_ln4 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t LN; pose proof (Nat.mod_upper_bound (tid mod 32) LN ltac:(lia)); lia | fold t LN; pose proof (Nat.mod_upper_bound (tid mod 32) LN ltac:(lia)); lia | repeat rewrite extend_other by id_lia; apply Hfr_e; id_lia].
    - repeat rewrite extend_other by id_lia; apply extend_same.
    - fold t LN; rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; lia.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity. }
  destruct Hhdr as [e1 [Hrun_h [Hsrl [Hscl Hkeep_h]]]].
  assert (Hlits : exists e1l,
    code_run Index64 cfg context expected types (ots_s_epilogue_lits plan) e1 memory (repeat None (ots_nlits plan)) e1l memory /\
    (forall ep cs, ots_ep_on plan = Some (ep, cs) -> forall k, (k < List.length (ote_lits ep))%nat ->
       e1l (id_e_lit k) = f32_val (nth k (ote_lits ep) 0) /\ raw_ok (nth k (ote_lits ep) 0)) /\
    (forall id, (id < 134 \/ 150 <= id)%nat -> e1l id = e1 id)).
  { unfold ots_s_epilogue_lits, ots_nlits.
    destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
    - destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll [Hraw _]]]]]]].
      destruct (ots_lits_run cfg limits launch checked (fun k => nth k (ote_lits ep) 0) (List.length (ote_lits ep)) 0 e1 memory expected types)
        as [e1l [R [T F]]].
      + lia.
      + intros k Hk; apply ote_raw_ok, Hraw; lia.
      + intros k Hk; rewrite Hkeep_h by (unfold id_e_lit; lia); apply Hfr_e; unfold id_e_lit; lia.
      + exists e1l; split; [exact R | split].
        * intros ep' cs' On' k Hk; first [rewrite On in On' | idtac]; injection On' as <- <-; split; [apply T; lia | apply ote_raw_ok, Hraw, Hk].
        * intros id Hid; apply F; unfold id_e_lit; lia.
    - exists e1; split; [apply code_run_nil | split; [intros ? ? E; discriminate E | intros; reflexivity]]. }
  destruct Hlits as [e1l [Hrun_l [Hlit_l Hkeep_l]]].
  assert (Hnlits : (ots_nlits plan <= 16)%nat).
  { unfold ots_nlits; destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|lia].
    destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll _]]]]]]; exact Hll. }
  set (inv_r := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    (forall id, ((id < 134 \/ 150 <= id < (210 * 1000)) \/ (id_e_row_base (length done) <= id))%nat -> e id = e1 id) /\
    (forall ep cs, ots_ep_on plan = Some (ep, cs) -> forall k, (k < List.length (ote_lits ep))%nat ->
       e (id_e_lit k) = f32_val (nth k (ote_lits ep) 0) /\ raw_ok (nth k (ote_lits ep) 0)) /\
    memory_headers_equal memory m /\
    ots_c_ready cfg owner vc dc bc ec m /\
    ots_d_ready plan cfg owner vd dd bd ed D_bytes m).
  destruct (code_run_items_bounded_in nat Index64 cfg context expected types
    (ots_s_epilogue_row plan) inv_r
    (ots_epilogue_row_events plan cfg context vc vd dc dd bc bd A_bytes B_bytes D_bytes rows kact tile tid)
    (10 + 23 * TN)%nat (seq 0 TM) e1l memory) as [sr [er [mr [Hr_r [He_r [[_ [_ [Hhd_r _]]] Hl_r]]]]]].
  - intros done i after e m Hsplit [Hkeep [Hlit [Hhd [Hcm Hdm]]]].
    destruct (seq_split 0 TM done i after Hsplit) as [Hi_eq [Hi_lt _]]; rewrite Nat.add_0_l in Hi_eq; subst i.
    set (i := length done) in *; set (rb := id_e_row_base i) in *.
    set (r := (gt_row_base s t tile + gt_local_row t tid i)%nat).
    assert (Hr_eq : (gt_row_base s t tile + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4 +
                     ((i / 4) * (LM * 4) + i mod 4))%nat = r).
    { unfold r, gt_local_row; fold WM LM LN; lia. }
    assert (Hr_lt : (r < M)%nat) by (pose proof (gt_local_row_bound s t G_geom tid i Htid_lt Hi_lt); unfold r; lia).
    assert (Hrow0_bd : Z.of_nat (gt_row0 s t tile) < 2^62).
    { rewrite Hrow0_eq; unfold gt_tile_row; assert (tile / gt_tiles_n s t <= tile)%nat by (apply Nat.Div0.div_le_upper_bound; pose proof Htiles_n_pos; destruct (gt_tiles_n s t); lia).
      rewrite Nat2Z.inj_mul; pose proof (mul_lt_2_62 (Z.of_nat (tile / gt_tiles_n s t)) (Z.of_nat BM) ltac:(lia) ltac:(lia)); lia. }
    assert (Hcol0_bd : Z.of_nat (gt_col0 s t tile) < 2^62).
    { unfold gt_col0, gt_tile_col; pose proof (Nat.mod_upper_bound tile (gt_tiles_n s t) ltac:(pose proof Htiles_n_pos; lia)).
      assert (gt_tiles_n s t <= N + BN)%nat by (unfold gt_tiles_n; fold N BN; apply Nat.Div0.div_le_upper_bound; destruct BN; lia).
      rewrite Nat2Z.inj_mul; pose proof (mul_lt_2_62 (Z.of_nat (tile mod gt_tiles_n s t)) (Z.of_nat BN) ltac:(lia) ltac:(lia)); lia. }
    assert (Hi_off_bd : Z.of_nat (i / 4 * (LM * 4) + i mod 4) < 2^62) by (pose proof Hbm_bd; unfold r in Hr_lt; lia).
    (* Build inner column run when row is active *)
    set (e_row :=
      extend (extend (extend (extend (extend e rb (ScalarBinding (Bits Index (Z.of_nat ((i / 4) * (LM * 4) + i mod 4)))))
        (rb + 1)%nat (ScalarBinding (Bits Index (Z.of_nat r))))
        (rb + 2)%nat (ScalarBinding (Bits (Integer W1) (flag_value (Nat.leb (gt_row0 s t tile) r)))))
        (rb + 3)%nat (ScalarBinding (Bits (Integer W1) (flag_value (Nat.ltb r rows)))))
        (rb + 4)%nat (ScalarBinding (Bits (Integer W1) (flag_value (Nat.leb (gt_row0 s t tile) r && Nat.ltb r rows))))).
    assert (Hinner : (gt_row0 s t tile <=? r)%nat && (r <? rows)%nat = true ->
      exists sc ec1 mc1,
        code_run Index64 cfg context YieldExit []
          (ots_s_binop (rb + 5)%nat Mul (rb + 1)%nat id_c_n ::
           ots_s_epilogue_row_setup plan i ++ flat_map (ots_s_epilogue_col plan i (rb + 5)%nat) (seq 0 TN))
          e_row m sc ec1 mc1 /\
        run_events sc = ots_epilogue_d_events plan cfg context vd dd bd D_bytes r ++
          flat_map (ots_epilogue_col_events plan cfg context vc dc bc A_bytes B_bytes D_bytes kact tile tid i) (seq 0 TN) /\
        (length sc <= 3 + 23 * TN)%nat /\
        memory_headers_equal m mc1 /\ ots_d_ready plan cfg owner vd dd bd ed D_bytes mc1).
    { intros Hact; apply andb_true_iff in Hact as [Hr0 Hr1]; apply Nat.leb_le in Hr0; apply Nat.ltb_lt in Hr1.
      set (e_rb := extend e_row (rb + 5)%nat (ScalarBinding (Bits Index (Z.of_nat (r * N))))).
      assert (Hmul : forall rest, segment_run Index64 cfg context YieldExit []
          (RegionDo (ots_s_binop (rb + 5)%nat Mul (rb + 1)%nat id_c_n) rest) e_row m [None] rest e_rb m).
      { intros rest; unfold e_rb; rewrite Nat2Z.inj_mul; eapply segment_mul;
          [exact checked | unfold e_row; repeat rewrite extend_other by lia; apply extend_same | unfold e_row; repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_c_n ltac:(id_lia)); exact (oset_c_n _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s N; lia | fold s N; pose proof (mul_lt_2_62 (Z.of_nat r) (Z.of_nat N) ltac:(lia) ltac:(lia)); lia | unfold e_row; repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia]. }
      assert (Hsetup : exists ssteps e_rs,
        code_run Index64 cfg context YieldExit [] (ots_s_epilogue_row_setup plan i) e_rb m ssteps e_rs m /\
        run_events ssteps = ots_epilogue_d_events plan cfg context vd dd bd D_bytes r /\
        (length ssteps <= 2)%nat /\
        (forall id, id <> (rb + 6)%nat -> id <> (rb + 7)%nat -> e_rs id = e_rb id) /\
        (forall ep cs, ots_ep_on plan = Some (ep, cs) ->
           e_rs (rb + 7)%nat = f32_val (D_raw (r mod oc_out_channels cs)) /\ raw_ok (D_raw (r mod oc_out_channels cs)))).
      { unfold ots_s_epilogue_row_setup, ots_epilogue_d_events; fold rb.
        destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
        - destruct (ots_ep_on_facts plan ep cs On) as [_ [Conv _]].
          pose proof Hdm as Hdm'; unfold ots_d_ready in Hdm'; first [rewrite On in Hdm' | idtac]; destruct Hdm' as [Vd [Hoc_le Wd]].
          pose proof (ots_conv_channels_pos plan cs (proj1 Hops) Conv) as Hoc_pos.
          pose proof (oset_oc _ _ _ _ _ _ _ _ _ _ _ _ Hset) as Hoc; unfold ots_oc_env in Hoc; rewrite Conv in Hoc.
          set (OC := oc_out_channels cs) in *.
          assert (Hoc_bd : Z.of_nat OC < 2^62) by (unfold OC; exact (ots_conv_channels_bound plan cs (proj1 Hops) Conv)).
          set (e6 := extend e_rb (rb + 6)%nat (ScalarBinding (Bits Index (Z.of_nat (r mod OC))))).
          exists [None; Some (ots_read_d_ev cfg context vd dd bd D_bytes (r mod OC))],
            (extend e6 (rb + 7)%nat (flat_load_binding Index64 cfg (D_bytes (r mod OC)))).
          split; [|split; [reflexivity | split; [cbn [length]; lia | split]]].
          + change [None; Some (ots_read_d_ev cfg context vd dd bd D_bytes (r mod OC))]
              with ([@None byte_access_event] ++ [Some (ots_read_d_ev cfg context vd dd bd D_bytes (r mod OC))]).
            unfold e6; rewrite <- Z_of_nat_mod by lia.
            eapply code_run_cons.
            * intros rest; eapply segment_remu;
                [ exact checked
                | unfold e_rb, e_row; repeat rewrite extend_other by lia; apply extend_same
                | unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia);
                    rewrite <- (Hget id_c_oc ltac:(id_lia)); exact Hoc
                | lia | lia
                | unfold e_rb, e_row; rewrite !extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia ].
            * apply code_run_single; intros rest; unfold ots_read_d_ev.
              eapply segment_word_load;
                [ exact checked | exact Vd
                | pose proof (Nat.mod_upper_bound r OC ltac:(lia)); lia
                | rewrite extend_other by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia);
                    rewrite <- (Hget id_d ltac:(id_lia)); apply (oset_d _ _ _ _ _ _ _ _ _ _ _ _ Hset); first [discriminate | rewrite On; discriminate]
                | rewrite extend_same, Z_of_nat_mod by lia; reflexivity
                | apply Wd, Nat.mod_upper_bound; lia
                | apply bind_fresh_extend; rewrite extend_other by lia; unfold e_rb, e_row; rewrite !extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia ].
          + intros id H6 H7; unfold e6; rewrite !extend_other by assumption; reflexivity.
          + intros ep' cs' On'; first [rewrite On in On' | idtac]; injection On' as <- <-; fold OC.
            split; [rewrite extend_same; reflexivity | apply word_raw_ok].
        - exists [], e_rb; split; [apply code_run_nil | split; [reflexivity | split; [cbn; lia | split; [intros; reflexivity | intros ? ? E; discriminate E]]]]. }
      destruct Hsetup as [ssteps [e_rs [Hrs_run [Hrs_ev [Hrs_len [Hrs Hrs_d]]]]]].
      set (inv_c := fun (cdone : list nat) (ec0 : runtime_environment) (mc0 : byte_memory) =>
        (forall id, (id < (220 * 1000))%nat \/ (id_e_col_base i (length cdone) <= id)%nat -> ec0 id = e_rs id) /\
        memory_headers_equal m mc0 /\
        ots_c_ready cfg owner vc dc bc ec mc0 /\ ots_d_ready plan cfg owner vd dd bd ed D_bytes mc0).
      destruct (code_run_items_bounded_in nat Index64 cfg context YieldExit []
        (ots_s_epilogue_col plan i (rb + 5)%nat) inv_c
        (ots_epilogue_col_events plan cfg context vc dc bc A_bytes B_bytes D_bytes kact tile tid i)
        23%nat (seq 0 TN) e_rs m) as [sc [ec1 [mc1 [Hrc [Hec1 [[_ [Hhdc [_ Hdc]]] Hlc]]]]]].
      - intros cdone j cafter ec0 mc0 Hcsplit [Hkeepc [Hhdc [Hcm0 Hdm0]]].
        destruct (seq_split 0 TN cdone j cafter Hcsplit) as [Hj_eq [Hj_lt _]]; rewrite Nat.add_0_l in Hj_eq; subst j.
        set (j := length cdone) in *; set (cb := id_e_col_base i j) in *.
        set (c := (gt_col_base s t tile + gt_local_col t tid j)%nat).
        assert (Hc_eq : (gt_col_base s t tile + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4 +
                         ((j / 4) * (LN * 4) + j mod 4))%nat = c).
        { unfold c, gt_local_col; fold WN LN; lia. }
        assert (Hc_lt : (c < N)%nat) by (pose proof (gt_local_col_bound s t G_geom tid j Htid_lt Hj_lt); unfold c; lia).
        assert (Hrc_lt : (r * N + c < rows * N)%nat) by (apply nat_mul_add_lt; lia).
        assert (Hrn_bd : Z.of_nat (r * N) < 2^60) by (rewrite Nat2Z.inj_mul; apply mul_lt_2_60; lia).
        assert (Hrc_bd : Z.of_nat (r * N + c) < 2^62) by (rewrite Nat2Z.inj_add; lia).
        assert (Hj_off_bd : Z.of_nat (j / 4 * (LN * 4) + j mod 4) < 2^62) by (pose proof Hbn_bd; unfold c in Hc_lt; lia).
        assert (Hq_lt : (i * TN + j < NA)%nat) by (unfold NA, ots_na; fold TM TN; apply nat_mul_add_lt; lia).
        assert (Hq_div : ((i * TN + j) / TN = i)%nat) by (rewrite Nat.div_add_l by lia; rewrite Nat.div_small by lia; lia).
        assert (Hq_mod : ((i * TN + j) mod TN = j)%nat) by (rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
        set (val := gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid i) (gt_local_col t tid j)).
        assert (Hval_ok : raw_ok val).
        { unfold val, gt_tile_value; apply gt_windows_raw_ok; try assumption; intros; apply word_raw_ok. }
        unfold ots_s_epilogue_col, ots_epilogue_col_events; fold s t LN TN N cb c r.
        destruct (Nat.leb_spec (gt_col0 s t tile) c) as [Hc0 | Hc0].
        + set (coff := Z.of_nat (j / 4 * (LN * 4) + j mod 4)).
          set (eA := extend ec0 cb (ScalarBinding (Bits Index coff))).
          set (eB := extend eA (cb + 1)%nat (ScalarBinding (Bits Index (Z.of_nat c)))).
          set (eC := extend eB (cb + 2)%nat (ScalarBinding (Bits (Integer W1) (flag_value (Z.of_nat (gt_col0 s t tile) <=? Z.of_nat c))))).
          set (eD := extend eC (cb + 3)%nat (ScalarBinding (Bits Index (Z.of_nat (r * N + c))))).
          assert (S1 : forall rest, segment_run Index64 cfg context YieldExit [] (RegionDo (ots_s_const_idx cb coff) rest) ec0 mc0 [None] rest eA mc0).
          { intros rest; apply segment_const_idx; [exact checked | unfold coff; lia | rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep by (right; unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia]. }
          assert (S2 : forall rest, segment_run Index64 cfg context YieldExit [] (RegionDo (ots_s_binop (cb + 1)%nat Add id_e_scl cb) rest) eA mc0 [None] rest eB mc0).
          { intros rest; unfold eB; rewrite <- Hc_eq, Nat2Z.inj_add; eapply segment_add;
              [ exact checked
              | unfold eA; rewrite extend_other by id_lia; rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hscl
              | apply extend_same | lia | lia | unfold coff in *; lia
              | unfold eA; rewrite extend_other by lia; rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep by (right; unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia ]. }
          assert (S3 : forall rest, segment_run Index64 cfg context YieldExit [] (RegionDo (ots_s_cmpi (cb + 2)%nat UGe (cb + 1)%nat id_col0) rest) eB mc0 [None] rest eC mc0).
          { intros rest; eapply segment_uge;
              [ exact checked | apply extend_same
              | unfold eB, eA; rewrite !extend_other by id_lia; rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_col0 ltac:(id_lia)); exact (oset_col0 _ _ _ _ _ _ _ _ _ _ _ _ Hset)
              | lia | fold s t; lia
              | unfold eB, eA; rewrite !extend_other by lia; rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep by (right; unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia ]. }
          assert (S4 : forall rest, segment_run Index64 cfg context YieldExit [] (RegionDo (ots_s_binop (cb + 3)%nat Add (rb + 5)%nat (cb + 1)%nat) rest) eC mc0 [None] rest eD mc0).
          { intros rest; unfold eD; rewrite Nat2Z.inj_add; eapply segment_add;
              [ exact checked
              | unfold eC, eB, eA; rewrite !extend_other by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeepc by (left; unfold rb, id_e_row_base; lia); rewrite Hrs by lia; unfold e_rb; apply extend_same
              | unfold eC; rewrite extend_other by lia; apply extend_same
              | lia | lia | lia
              | unfold eC, eB, eA; rewrite !extend_other by lia; rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep by (right; unfold cb, rb, id_e_col_base, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia ]. }
          assert (Hval_c : eD (ots_id_c plan) = Some (FloatingMemrefBinding Binary32 vc)).
          { unfold eD, eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base; id_lia); rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget (ots_id_c plan) ltac:(id_lia)); exact (oset_c _ _ _ _ _ _ _ _ _ _ _ _ Hset). }
          assert (Hval_acc : eD (id_tail_res_acc (i * TN + j)) = f32_val val).
          { unfold eD, eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base; id_lia); rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (right; id_lia); pose proof (Hres (i * TN + j)%nat Hq_lt) as Hrval; rewrite Hq_div, Hq_mod in Hrval; exact Hrval. }
          assert (Hpub : exists psteps eE,
            code_run Index64 cfg context YieldExit [] (ots_s_epilogue_publish plan i j (cb + 3)%nat) eD mc0 psteps eE
              (store_word mc0 (view_allocation vc) (Z.of_nat (r * N + c)) (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r val))) /\
            run_events psteps = [ots_write_c_ev cfg context vc dc bc (r * N + c) (ots_ep_out plan cfg D_bytes r val)] /\
            (length psteps <= 17)%nat /\ raw_ok (ots_ep_out plan cfg D_bytes r val)).
          { unfold ots_s_epilogue_publish, ots_ep_value, ots_ep_out; fold TN.
            destruct (ots_ep_on plan) as [[ep cs]|] eqn:On.
            - destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [Hg [[Hpos Hle] [Hlast [Hll _]]]]]].
              destruct (Hrs_d ep cs ltac:(first [reflexivity | exact On])) as [Hbias Hbias_ok].
              assert (HiTN_le : (i * TN <= 32 * 32)%nat) by (apply Nat.mul_le_mono; lia).
              destruct (ots_ep_code_run cfg limits launch checked plan i j val (D_raw (r mod oc_out_channels cs)) (ote_lits ep) (ote_graph ep) [] eD mc0 YieldExit [] Hg)
                as [eE [RE [OkE KE]]]; change (gt_tn (ots_tile plan)) with TN in *.
              + cbn [List.length]; lia.
              + lia.
              + lia.
              + exact Hll.
              + refine (conj Hval_acc (conj Hval_ok (conj _ (conj Hbias_ok (conj _ _))))).
                * change (id_e_row_base i) with rb; unfold eD, eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base; id_lia); rewrite Hkeepc by (left; unfold rb, id_e_row_base; lia); exact Hbias.
                * intros k Hk; unfold eD, eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base, id_e_lit; lia); rewrite Hkeepc by (left; unfold id_e_lit; lia); rewrite Hrs by (unfold rb, id_e_row_base, id_e_lit; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold rb, id_e_row_base, id_e_lit; lia); exact (Hlit ep cs ltac:(first [reflexivity | exact On]) k Hk).
                * intros m0 Hm0; cbn in Hm0; lia.
              + intros m0 Hm0; unfold eD, eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base, id_e_ep; lia); rewrite Hkeepc by (right; unfold cb, id_e_col_base, id_e_ep; lia); rewrite Hrs by (unfold rb, id_e_row_base, id_e_ep; lia); unfold e_rb, e_row; rewrite !extend_other by (unfold rb, id_e_row_base, id_e_ep; lia); rewrite Hkeep by (right; unfold rb, id_e_row_base, id_e_ep; lia); rewrite Hkeep_h by (right; unfold id_e_ep; lia); apply Hfr_hi; unfold id_e_ep; lia.
              + cbn [List.length app] in RE, OkE, KE.
                destruct OkE as [_ [_ [_ [_ [_ Ht]]]]].
                destruct (Ht (List.length (ote_graph ep) - 1)%nat ltac:(rewrite ote_eval_length; cbn [List.length]; lia)) as [Ev Rv].
                rewrite (ote_word_last ep val (D_raw (r mod oc_out_channels cs)) Hpos Hlast) in Ev, Rv; cbn [ote_binding ote_value_ok] in Ev, Rv.
                eexists; exists eE; split; [|split; [|split; [|exact Rv]]].
                * eapply code_run_app; [exact RE|].
                  apply code_run_single; intros rest.
                  eapply segment_word_store;
                    [ exact checked | exact Hcm0 | lia | exact Rv
                    | rewrite KE by (intros m0 Hm0; unfold id_e_ep; ots_id_facts; lia); exact Hval_c
                    | rewrite KE by (intros m0 Hm0; unfold cb, id_e_col_base, id_e_ep; lia); unfold eD; apply extend_same
                    | exact Ev ].
                * rewrite run_events_app, run_events_repeat_none; reflexivity.
                * rewrite length_app, repeat_length; cbn [length]; lia.
            - exists [Some (ots_write_c_ev cfg context vc dc bc (r * N + c) val)], eD; split; [|split; [reflexivity | split; [cbn; lia | exact Hval_ok]]].
              cbn [app]; apply code_run_single; intros rest.
              eapply segment_word_store;
                [ exact checked | exact Hcm0 | lia | exact Hval_ok | exact Hval_c
                | unfold eD; apply extend_same | exact Hval_acc ]. }
          destruct Hpub as [psteps [eE [Hpub_run [Hpub_ev [Hpub_len Hout_ok]]]]].
          assert (Hin : code_run Index64 cfg context YieldExit []
              (ots_s_binop (cb + 3)%nat Add (rb + 5)%nat (cb + 1)%nat :: ots_s_epilogue_publish plan i j (cb + 3)%nat) eC mc0
              ([None] ++ psteps) eE (store_word mc0 (view_allocation vc) (Z.of_nat (r * N + c)) (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r val))))
            by (eapply code_run_cons; [exact S4 | exact Hpub_run]).
          exists ([None] ++ [None] ++ [None] ++ (None :: ([None] ++ psteps) ++ [None])), eC,
            (store_word mc0 (view_allocation vc) (Z.of_nat (r * N + c)) (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r val))).
          unfold inv_c; split_and.
          * eapply code_run_cons; [exact S1|]. eapply code_run_cons; [exact S2|]. eapply code_run_cons; [exact S3|].
            apply code_run_single; intros rest.
            eapply segment_guard_void with (flag := true);
              [ exact checked
              | unfold eC; rewrite extend_same; unfold flag_val; rewrite (proj2 (Z.leb_le (Z.of_nat (gt_col0 s t tile)) (Z.of_nat c)) ltac:(lia)); reflexivity
              | exact (Hin (RegionEnd YieldExit [])) ].
          * rewrite !run_events_app; cbn [run_events flat_map observation_list app]; rewrite run_events_app, Hpub_ev; reflexivity.
          * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold j in Hid.
            unfold eC, eB, eA; rewrite !extend_other by (unfold cb, id_e_col_base in *; lia); apply Hkeepc; destruct Hid; [left; exact H | right; unfold id_e_col_base in *; lia].
          * intros id; rewrite Hhdc; apply store_word_headers.
          * eapply view_at_headers; [exact Hcm0 | apply store_word_headers].
          * apply ots_d_ready_store; [apply store_bytes_shape | exact Hdm0].
          * rewrite ?length_app; cbn [length app]; rewrite ?length_app; cbn [length app]; rewrite ?length_app; cbn [length]; lia.
        + eexists; eexists; exists mc0; unfold inv_c; split_and; try assumption.
          * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (right; id_lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia] |].
            eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hscl | apply extend_same | lia | lia | lia | rewrite extend_other by lia; rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (right; id_lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia] |].
            rewrite <- Nat2Z.inj_add, Hc_eq.
            eapply code_run_cons; [intros rest; eapply segment_uge; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeepc by (left; id_lia); rewrite Hrs by id_lia; unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_col0 ltac:(id_lia)); exact (oset_col0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s t; lia | repeat rewrite extend_other by lia; rewrite Hkeepc by (right; unfold cb, id_e_col_base; lia); rewrite Hrs by (unfold cb, rb, id_e_col_base, id_e_row_base; lia); unfold e_rb, e_row; rewrite !extend_other by id_lia; rewrite Hkeep by (right; id_lia); rewrite Hkeep_h by (right; unfold cb, id_e_col_base; lia); apply Hfr_hi; unfold cb, id_e_col_base; lia] |].
            fold s t; rewrite Z_leb_nat, (proj2 (Nat.leb_gt _ _) Hc0).
            apply code_run_single; intros rest.
            eapply segment_guard_void with (flag := false); [exact checked | apply extend_same | apply segment_refl].
          * reflexivity.
          * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold j in Hid.
            rewrite !extend_other by (unfold cb, id_e_col_base in *; lia); apply Hkeepc; destruct Hid; [left; exact H | right; unfold id_e_col_base in *; lia].
          * cbn [app length]; lia.
      - unfold inv_c, memory_headers_equal; split_and; try assumption; intros; reflexivity.
      - rewrite length_seq in Hlc.
        exists ([None] ++ ssteps ++ sc), ec1, mc1; repeat split; try assumption.
        + eapply code_run_cons; [exact Hmul | eapply code_run_app; [exact Hrs_run | exact Hrc]].
        + rewrite !run_events_app; cbn [run_events flat_map observation_list app]; rewrite Hrs_ev, Hec1; reflexivity.
        + rewrite !length_app; cbn [length]; lia. }
    unfold ots_s_epilogue_row, ots_epilogue_row_events; fold s t LM TN N rb r.
    destruct ((gt_row0 s t tile <=? r)%nat && (r <? rows)%nat) eqn:Eact.
    + destruct (Hinner eq_refl) as [sc [ec1 [mc1 [Hrc [Hec1 [Hlc [Hhdc Hdmc]]]]]]].
      eexists; exists e_row, mc1; unfold inv_r; split_and.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hsrl | apply extend_same | lia | lia | lia | rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite <- Nat2Z.inj_add, Hr_eq.
        eapply code_run_cons; [intros rest; eapply segment_uge; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_row0 ltac:(id_lia)); exact (oset_row0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s t; lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        fold s t; rewrite Z_leb_nat.
        eapply code_run_cons; [intros rest; eapply segment_ult; [exact checked | rewrite extend_other by lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget (ots_id_rows plan) ltac:(id_lia)); exact (oset_rows _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite Z_ltb_nat.
        eapply code_run_cons; [intros rest; eapply segment_andi; [exact checked | rewrite extend_other by lia; apply extend_same | apply extend_same | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite Eact; fold e_row.
        apply code_run_single; intros rest.
        eapply segment_guard_void with (flag := true); [exact checked | unfold e_row; apply extend_same | exact (Hrc (RegionEnd YieldExit []))].
      * change (None :: sc ++ [None]) with ([@None byte_access_event] ++ sc ++ [None]).
        rewrite !run_events_app; replace (run_events [@None byte_access_event]) with (@nil byte_access_event) by reflexivity.
        rewrite !app_nil_l, app_nil_r; exact Hec1.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold i in Hid.
        unfold e_row; rewrite !extend_other by (unfold rb, id_e_row_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_e_row_base in *; lia].
      * intros ep cs On k Hk; destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll _]]]]]].
        unfold e_row; rewrite !extend_other by (unfold rb, id_e_row_base, id_e_lit; lia); exact (Hlit ep cs On k Hk).
      * intros id; rewrite Hhd, Hhdc; reflexivity.
      * eapply view_at_headers; [exact Hcm | exact Hhdc].
      * exact Hdmc.
      * rewrite !length_app; cbn [length]; rewrite ?length_app; cbn [length]; lia.
    + eexists; exists e_row, m; unfold inv_r; split_and; try assumption.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); exact Hsrl | apply extend_same | lia | lia | lia | rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite <- Nat2Z.inj_add, Hr_eq.
        eapply code_run_cons; [intros rest; eapply segment_uge; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget id_row0 ltac:(id_lia)); exact (oset_row0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold s t; lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        fold s t; rewrite Z_leb_nat.
        eapply code_run_cons; [intros rest; eapply segment_ult; [exact checked | rewrite extend_other by lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite Hkeep by (left; id_lia); rewrite Hkeep_h by (left; id_lia); rewrite <- (Hget (ots_id_rows plan) ltac:(id_lia)); exact (oset_rows _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite Z_ltb_nat.
        eapply code_run_cons; [intros rest; eapply segment_andi; [exact checked | rewrite extend_other by lia; apply extend_same | apply extend_same | repeat rewrite extend_other by lia; rewrite Hkeep by (right; unfold rb, id_e_row_base; lia); rewrite Hkeep_h by (right; unfold rb, id_e_row_base; lia); apply Hfr_hi; unfold rb, id_e_row_base; lia] |].
        rewrite Eact; fold e_row.
        apply code_run_single; intros rest.
        eapply segment_guard_void with (flag := false); [exact checked | unfold e_row; apply extend_same | apply segment_refl].
      * reflexivity.
      * intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid; fold i in Hid.
        unfold e_row; rewrite !extend_other by (unfold rb, id_e_row_base in *; lia); apply Hkeep; destruct Hid; [left; exact H | right; unfold id_e_row_base in *; lia].
      * intros ep cs On k Hk; destruct (ots_ep_on_facts plan ep cs On) as [_ [_ [_ [_ [_ [Hll _]]]]]].
        unfold e_row; rewrite !extend_other by (unfold rb, id_e_row_base, id_e_lit; lia); exact (Hlit ep cs On k Hk).
      * cbn [app length]; lia.
  - unfold inv_r, memory_headers_equal; split_and; try assumption; try (intros; reflexivity).
    intros id Hid; apply Hkeep_l; unfold id_e_row_base in Hid; cbn [length] in Hid; lia.
  - rewrite length_seq in Hl_r.
    exists (repeat None 4 ++ repeat None (ots_nlits plan) ++ sr), er, mr; repeat split.
    + unfold ots_s_epilogue; fold TM; eapply code_run_app; [exact Hrun_h | eapply code_run_app; [exact Hrun_l | exact Hr_r]].
    + rewrite !run_events_app, !run_events_repeat_none; cbn [app]; exact He_r.
    + rewrite !length_app, !repeat_length; lia.
    + exact Hhd_r.
Qed.

Lemma ots_after_main_run : forall e_after memory,
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e_after id else None) ->
  (forall q, (q < NA)%nat -> e_after (id_main_res_acc q) = f32_val (ots_acc_word s t A_raw B_raw kact tile tid FULL q)) ->
  (forall id, (120 <= id < 150)%nat -> e_after id = None) ->
  (forall id, ((200 * 1000) <= id)%nat -> e_after id = None) ->
  ots_c_ready cfg owner vc dc bc ec memory ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile FULL memory ->
  exists steps final_memory,
    phase_run Index64 cfg context
      (ThreadRunning ReturnExit [] (ots_after_main plan) e_after FinishThread)
      memory steps ThreadFinished final_memory /\
    run_events steps = ots_final_events plan cfg context vc vd vas vbs dc dd das dbs bc bd bas bbs A_bytes B_bytes D_bytes rows kact tile tid /\
    (length steps <= 5 + 1 + BK * (5 + ots_k_step_fuel t) + 20 + TM * (10 + 23 * TN) + 1)%nat /\
    memory_headers_equal memory final_memory.
Proof.
  intros e_after memory Hset Hres Hfr_c Hfr_hi Hc Hdr Hsc Hbuf.
  pose proof TF as Htf; pose proof Hfull_bk_le as Hfbk; pose proof Hfull_le as Hfle; pose proof Hrem_lt as Hrm; pose proof Hap_bd as Hap; pose proof Hbn_bd as Hbn.
  pose proof (Nat.mod_upper_bound FULL 2 ltac:(lia)) as Hmod2.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e_after id else None) = e_after id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  (* 1. Tail setup (5 instructions) *)
  assert (Hts : exists e1,
    code_run Index64 cfg context ReturnExit [] ots_s_tail_setup e_after memory (repeat None 5) e1 memory /\
    e1 id_t_fa = index_val (Z.of_nat ((FULL mod 2) * (BK * AP) + (tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4)) /\
    e1 id_t_fb = index_val (Z.of_nat ((FULL mod 2) * (BK * BP) + (tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4)) /\
    (forall id, (id < 120)%nat \/ (125 <= id)%nat -> e1 id = e_after id)).
  { pose proof Hbkap_bd; pose proof Hbkbn_bd; pose proof Hbm_bd; pose proof Hbn_bd; pose proof Hbp_range.
    assert (Hmod_ap : Z.of_nat (FULL mod 2) * Z.of_nat (BK * AP) < 2^64) by (destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_bn : Z.of_nat (FULL mod 2) * Z.of_nat (BK * BP) < 2^64) by (destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_ap_le : (FULL mod 2 * (BK * AP) <= BK * AP)%nat) by (destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hmod_bn_le : (FULL mod 2 * (BK * BP) <= BK * BP)%nat) by (destruct (FULL mod 2)%nat as [|[|?]]; lia).
    assert (Hfa0_bd : Z.of_nat ((tid / 32 / gt_warps_n t) * WM + (tid mod 32 / LN) * 4) < 2^30).
    { pose proof (gt_local_row_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlr0; unfold gt_local_row in Hlr0; fold WM LM LN in Hlr0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlr0 by lia; lia. }
    assert (Hfb0_bd : Z.of_nat ((tid / 32 mod gt_warps_n t) * WN + (tid mod 32 mod LN) * 4) < 2^30).
    { pose proof (gt_local_col_bound s t G_geom tid 0 Htid_lt ltac:(lia)) as Hlc0; unfold gt_local_col in Hlc0; fold WN LN in Hlc0; rewrite Nat.Div0.div_0_l, Nat.Div0.mod_0_l in Hlc0 by lia; lia. }
    eexists; split_and.
    - unfold ots_s_tail_setup.
      change (repeat (@None byte_access_event) 5) with ([@None byte_access_event] ++ [None] ++ [None] ++ [None] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | rewrite <- (Hget id_full ltac:(id_lia)); exact (oset_full _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite <- (Hget id_two ltac:(id_lia)); exact (oset_two _ _ _ _ _ _ _ _ _ _ _ _ Hset) | fold t BK FULL; lia | lia | apply Hfr_c; id_lia] |].
      fold t BK FULL; change 2 with (Z.of_nat 2); rewrite Z_of_nat_mod by lia.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | apply extend_same | rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkap ltac:(id_lia)); exact (oset_c_bkap _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK AP; lia | fold t BK AP; lia | rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK AP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | rewrite extend_other by id_lia; apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_c_bkbn ltac:(id_lia)); exact (oset_c_bkbn _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | fold t BK BT BP; lia | fold t BK BT BP; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t BK BT BP; rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fa0 ltac:(id_lia)); exact (oset_fa0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold t WM LN; lia | lia | fold t WM LN; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia] |].
      fold t WM LN.
      apply code_run_single; intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fb0 ltac:(id_lia)); exact (oset_fb0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | rewrite extend_other by id_lia; apply extend_same | fold t WN LN; lia | lia | fold t WN LN; lia | repeat rewrite extend_other by id_lia; apply Hfr_c; id_lia].
    - rewrite extend_other by id_lia; rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; fold t WM LN; lia.
    - fold t WN LN; rewrite extend_same; unfold index_val; f_equal; f_equal; f_equal; fold t WN LN; lia.
    - intros id Hid; repeat rewrite extend_other by id_lia; reflexivity. }
  destruct Hts as [e1 [Hr_ts [Htfa [Htfb Hk_ts]]]].
  (* 2. Tail loop (0 .. REM - 1) *)
  set (tail_val := fun (m q : nat) =>
    fold_left (fun acc' k' =>
      gt_step s (gt_stage_a s t A_raw kact tile FULL k' (gt_local_row t tid (q / TN)))
                (gt_stage_b s t B_raw kact tile FULL k' (gt_local_col t tid (q mod TN))) acc')
      (seq 0 m) (ots_acc_word s t A_raw B_raw kact tile tid FULL q)).
  assert (Htail_ok : forall m q, raw_ok (tail_val m q)).
  { intros m q; unfold tail_val; induction m as [|m IH]; [apply ots_acc_word_ok|].
    rewrite seq_S, fold_left_app; cbn [fold_left]; apply gt_step_raw_ok; try assumption.
    - apply gt_stage_a_ok.
    - apply gt_stage_b_ok. }
  assert (Hset1 : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e1 id else None)).
  { eapply ots_setup_env_ext; [exact Hset | intros id].
    destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
    rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hk_ts by (unfold id_as, id_bs in *; lia); reflexivity. }
  destruct (bind_runtime_values_seq id_tail_res_acc (fun q => fb (tail_val REM q)) NA e1)
    as [e2 [Hb_t2 [Hhit_t2 Hmiss_t2]]].
  - intros i j _ _ H; unfold id_tail_res_acc in H; lia.
  - intros i Hi; rewrite Hk_ts by (right; unfold id_tail_res_acc; lia); apply Hfr_hi; unfold id_tail_res_acc; lia.
  - assert (Hloop : forall rest,
      exists sl,
        segment_run Index64 cfg context ReturnExit [] (RegionDo (ots_s_tail_loop plan) rest) e1 memory
          (None :: sl) rest e2 memory /\
        run_events sl = ots_tail_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid /\
        (length sl <= REM * (5 + ots_k_step_fuel t))%nat).
    { intros rest.
      set (parent := {| resume_exit := ReturnExit; resume_types := [];
                        resume_results := map id_tail_res_acc (seq 0 NA);
                        resume_region := rest; resume_environment := e1 |}).
      assert (Hiter : forall m, (m <= REM)%nat ->
        exists sl,
          loop_iterations Index64 cfg context parent id_tail_k
            (map id_tail_carry_acc (seq 0 NA)) (repeat ots_f32_rt NA)
            (ots_s_block (ots_s_tail_body plan) (RegionEnd YieldExit (map id_t_acc (seq 0 NA))))
            (Z.of_nat REM) 1 (Z.of_nat (REM - m)%nat)
            (map (fun q => fb (tail_val (REM - m)%nat q)) (seq 0 NA)) memory
            sl (map (fun q => fb (tail_val REM q)) (seq 0 NA)) memory /\
          run_events sl = flat_map (ots_k_read_events plan cfg context vas vbs das dbs bas bbs A_bytes B_bytes kact tile tid FULL) (seq (REM - m)%nat m) /\
          (length sl <= m * (5 + ots_k_step_fuel t))%nat).
      { induction m as [|m IH]; intros Hm.
        - exists []; rewrite Nat.sub_0_r; repeat split; [| cbn; lia].
          apply LoopExit; [lia|].
          replace NA with (length (seq 0 NA)) at 1 by apply length_seq; apply runtime_arguments_check_f32_map; intros; apply Htail_ok.
        - destruct (IH ltac:(lia)) as [sl_rest [Hlr [Her Hlenr]]].
          set (k := (REM - S m)%nat).
          assert (Hk_lt : (k < REM)%nat) by (unfold k; lia).
          assert (Hsk : (REM - m = S k)%nat) by (unfold k; lia).
          set (et0 := extend e1 id_tail_k (ScalarBinding (Bits Index (Z.of_nat k)))).
          destruct (bind_runtime_values_seq id_tail_carry_acc (fun q => fb (tail_val k q)) NA et0)
            as [et1 [Hbt1 [Hhitt1 Hmisst1]]].
          + intros i j _ _ H; unfold id_tail_carry_acc in H; lia.
          + intros i Hi; unfold et0; rewrite extend_other by (unfold id_tail_carry_acc, id_tail_k; lia).
            rewrite Hk_ts by (right; unfold id_tail_carry_acc; lia); apply Hfr_hi; unfold id_tail_carry_acc; lia.
          + assert (Hset_t : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
              (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then et1 id else None)).
            { eapply ots_setup_env_ext; [exact Hset1 | intros id].
              destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
              rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hmisst1 by (intros q _; unfold id_as, id_bs, id_tail_carry_acc in *; lia); unfold et0; rewrite extend_other by (unfold id_as, id_bs, id_tail_k in *; lia); reflexivity. }
            destruct (ots_tail_step_run YieldExit (repeat ots_f32_rt NA) et1 memory k (tail_val k) Hk_lt Hset_t)
              as [sb [ebody [Hrb [Hev_b [Hlb Hvb]]]]]; try assumption.
            * rewrite Hmisst1 by (intros q _; unfold id_tail_k, id_tail_carry_acc; lia); unfold et0; apply extend_same.
            * rewrite Hmisst1 by (intros q _; unfold id_t_fa, id_tail_carry_acc; lia); unfold et0; rewrite extend_other by (unfold id_t_fa, id_tail_k; lia); exact Htfa.
            * rewrite Hmisst1 by (intros q _; unfold id_t_fb, id_tail_carry_acc; lia); unfold et0; rewrite extend_other by (unfold id_t_fb, id_tail_k; lia); exact Htfb.
            * intros q Hq; split; [apply Hhitt1; exact Hq | apply Htail_ok].
            * intros id Hid; rewrite Hmisst1 by (intros q _; unfold id_tail_carry_acc; lia); unfold et0; rewrite extend_other by (unfold id_tail_k; lia); rewrite Hk_ts by (right; lia); apply Hfr_c; lia.
            * intros id Hid; rewrite Hmisst1 by (intros q Hq; unfold id_tail_carry_acc; lia); unfold et0; rewrite extend_other by (unfold id_tail_k; lia); rewrite Hk_ts by (right; lia); apply Hfr_hi; lia.
            * exists (sb ++ None :: sl_rest); repeat split.
              -- eapply LoopIteration with (local := et1) (body_env := ebody) (ids := map id_t_acc (seq 0 NA))
                   (yielded := map (fun q => fb (tail_val (S k) q)) (seq 0 NA)); try lia.
                 ++ replace NA with (length (seq 0 NA)) at 1 by apply length_seq; apply runtime_arguments_check_f32_map; intros; apply Htail_ok.
                 ++ apply signed_index_rangeb_spec; unfold signed_index_range; change (scalar_half Index64 Index) with (2^63); lia.
                 ++ cbn [bind_runtime_values resume_environment parent].
                    replace (make_bits Index64 Index (Z.of_nat k)) with (Bits Index (Z.of_nat k))
                      by (unfold make_bits, normalize_bits; rewrite modulus_value, Z.mod_small by lia; reflexivity).
                    rewrite bind_fresh_extend by (rewrite Hk_ts by (right; unfold id_tail_k; lia); apply Hfr_c; unfold id_tail_k; lia); cbn [bind_execution].
                    fold et0; exact Hbt1.
                 ++ exact (Hrb (RegionEnd YieldExit (map id_t_acc (seq 0 NA)))).
                 ++ apply lookup_bindings_map; intros q Hq; apply in_seq in Hq.
                    rewrite Hvb by lia; unfold tail_val; rewrite seq_S, fold_left_app; cbn [fold_left]; reflexivity.
                 ++ replace NA with (length (seq 0 NA)) at 1 by apply length_seq; apply runtime_arguments_check_f32_map; intros; apply Htail_ok.
                 ++ replace (Z.of_nat k + 1) with (Z.of_nat (REM - m)%nat) by lia; rewrite <- Hsk; exact Hlr.
              -- change (None :: sl_rest) with ([@None byte_access_event] ++ sl_rest).
                 rewrite !run_events_app; replace (run_events [@None byte_access_event]) with (@nil byte_access_event) by reflexivity.
                 rewrite app_nil_l, Hev_b, Her; fold k; cbn [seq flat_map]; rewrite Hsk; reflexivity.
              -- rewrite length_app; cbn [app length]; lia. }
      destruct (Hiter REM ltac:(lia)) as [sl [Hli [Hel Hll]]].
      rewrite Nat.sub_diag in Hli, Hel.
      exists sl; repeat split; try assumption.
      eapply segment_for with (lo := 0) (hi := Z.of_nat REM) (delta := 1)
        (values := map (fun q => fb (tail_val 0%nat q)) (seq 0 NA))
        (final := map (fun q => fb (tail_val REM q)) (seq 0 NA)); try exact checked.
      - unfold lookup_scalar; rewrite Hk_ts by (left; id_lia); rewrite <- (Hget id_zero ltac:(id_lia)), (oset_zero _ _ _ _ _ _ _ _ _ _ _ _ Hset); reflexivity.
      - unfold lookup_scalar; rewrite Hk_ts by (left; id_lia); rewrite <- (Hget id_rem ltac:(id_lia)), (oset_rem _ _ _ _ _ _ _ _ _ _ _ _ Hset); fold t BK REM; reflexivity.
      - unfold lookup_scalar; rewrite Hk_ts by (left; id_lia); rewrite <- (Hget id_one ltac:(id_lia)), (oset_one _ _ _ _ _ _ _ _ _ _ _ _ Hset); reflexivity.
      - apply lookup_bindings_map; intros q Hq; apply in_seq in Hq.
        rewrite Hk_ts by (right; unfold id_main_res_acc; lia); apply Hres; lia.
      - rewrite !length_map, length_seq, repeat_length, Nat.eqb_refl; reflexivity.
      - cbn [scalar_arguments_check]; rewrite !value_wfb_index by (rewrite modulus_value; lia); reflexivity.
      - fold t NA; replace NA with (length (seq 0 NA)) at 1 by apply length_seq; apply runtime_arguments_check_f32_map; intros; apply Htail_ok.
      - change (signed_bits Index64 Index 1) with 1; lia.
      - assert (Hs0 : signed_bits Index64 Index 0 = 0) by reflexivity.
        assert (Hs1 : signed_bits Index64 Index 1 = 1) by reflexivity.
        assert (Hsr : signed_bits Index64 Index (Z.of_nat REM) = Z.of_nat REM).
        { unfold signed_bits, normalize_bits; change (scalar_modulus Index64 Index) with (2^64); change (scalar_half Index64 Index) with (2^63); rewrite Z.mod_small by lia; destruct (Z.geb_spec (Z.of_nat REM) (2^63)); lia. }
        rewrite Hs0, Hs1, Hsr; exact Hli.
      - exact Hb_t2. }
    destruct (Hloop (ots_s_block (ots_s_epilogue plan) (RegionEnd ReturnExit []))) as [sl [Hr_l [He_l Hl_l]]].
    (* 3. Epilogue *)
    assert (Hset2 : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
      (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e2 id else None)).
    { eapply ots_setup_env_ext; [exact Hset1 | intros id].
      destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
      rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hmiss_t2 by (intros q _; unfold id_as, id_bs, id_tail_res_acc in *; lia); reflexivity. }
    destruct (ots_epilogue_run ReturnExit [] e2 memory Hset2) as [se [ee [m_fin [Hr_e [He_e [Hl_e Hhd_e]]]]]]; try assumption.
    + intros q Hq; rewrite Hhit_t2 by exact Hq; unfold tail_val; rewrite ots_tail_value_eq by exact Hq; reflexivity.
    + intros id Hid; rewrite Hmiss_t2 by (intros q _; unfold id_tail_res_acc; lia); rewrite Hk_ts by (right; lia); apply Hfr_c; lia.
    + intros id Hid; rewrite Hmiss_t2 by (intros q Hq; unfold id_tail_res_acc; lia); rewrite Hk_ts by (right; lia); apply Hfr_hi; lia.
    + exists (repeat None 5 ++ (None :: sl) ++ se ++ [None]), m_fin; repeat split.
      * unfold ots_after_main, ots_s_block; rewrite !fold_right_app; cbn [fold_right].
        apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [apply Hr_ts|].
        apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [apply Hr_l|].
        apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [apply Hr_e|].
        apply finish_step; exact checked.
      * change (None :: sl) with ([@None byte_access_event] ++ sl).
        rewrite !run_events_app; replace (run_events (repeat (@None byte_access_event) 5)) with (@nil byte_access_event) by reflexivity.
        replace (run_events [@None byte_access_event]) with (@nil byte_access_event) by reflexivity.
        rewrite !app_nil_l, app_nil_r, He_l, He_e; reflexivity.
      * rewrite !length_app, repeat_length; cbn [length]; assert ((REM * (5 + ots_k_step_fuel t) <= BK * (5 + ots_k_step_fuel t))%nat) by (apply Nat.mul_le_mono_r; lia); lia.
      * exact Hhd_e.
Qed.

Theorem ots_phase_final_empty : forall penv memory,
  FULL = 0%nat ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  ots_steady_fresh penv ->
  ots_c_ready cfg owner vc dc bc ec memory ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile 0%nat memory ->
  exists steps final_memory,
    phase_run Index64 cfg context (ots_pro_next plan penv) memory steps ThreadFinished final_memory /\
    run_events steps = ots_final_events plan cfg context vc vd vas vbs dc dd das dbs bc bd bas bbs A_bytes B_bytes D_bytes rows kact tile tid /\
    (length steps <= ots_final_fuel t)%nat /\
    memory_headers_equal memory final_memory.
Proof.
  intros penv memory Hzero Hpro Hsf Hc Hdr Hsc Hbuf.
  assert (Hz : (FULL - 2 = 0)%nat) by lia.
  destruct (ots_exit_steady plan limit cfg tile tid rows kact Hvalid Hprint Hops Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv Hpro Hsf) as [penv2 [Hexit2 [Hpro2 [Hsacc Hsheld]]]].
  fold s t BK NA NL FULL in Hexit2, Hsacc, Hsheld.
  pose proof (ots_begin_steady_step plan limit cfg limits launch checked tile tid rows kact Hvalid Hprint Hops Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le HP_bd va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv memory Hpro _ ltac:(fold t BK FULL; rewrite Hz in Hexit2 |- *; exact Hexit2)) as Hstep1.
  destruct (ots_exit_main plan limit cfg tile tid rows kact Hvalid Hprint Hops Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv2 Hpro2) as [e_after [Hexit [Hacc Hkeep]]].
  fold s t BK NA FULL in Hexit, Hacc.
  pose proof (ots_begin_main_step plan limit cfg limits launch checked tile tid rows kact Hvalid Hprint Hops Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le HP_bd va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv2 memory Hpro2 Hsacc Hsheld _ ltac:(fold t BK FULL; rewrite Hz; rewrite Hzero in Hexit |- *; exact Hexit)) as Hstep2.
  assert (Hset : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e_after id else None)).
  { eapply ots_setup_env_ext; [exact (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro2) | intros id].
    destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
    rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hkeep by (unfold id_as, id_bs in *; lia); reflexivity. }
  destruct (ots_after_main_run e_after memory Hset Hacc) as [steps [final_memory [Hrun [Hev [Hlen Hhd]]]]]; try assumption.
  - intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_ctrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro2); unfold id_as, id_bs; lia.
  - intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro2); lia.
  - rewrite Hzero; exact Hbuf.
  - exists ([None] ++ [None] ++ steps), final_memory; split_and.
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep1 |].
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep2 | exact Hrun].
    + cbn [app run_events]; exact Hev.
    + rewrite !length_app; cbn [length]; unfold ots_final_fuel; fold BK TM TN; lia.
    + exact Hhd.
Qed.

Theorem ots_phase_final_after : forall penv benv kt memory,
  S kt = FULL ->
  ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv ->
  ots_main_iter_body_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv benv kt ->
  ots_c_ready cfg owner vc dc bc ec memory ->
  ots_d_ready plan cfg owner vd dd bd ed D_bytes memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  ots_buf_ready plan cfg vas vbs A_raw B_raw kact tile FULL memory ->
  exists steps final_memory,
    phase_run Index64 cfg context (ots_loop_next plan penv FULL kt benv) memory steps ThreadFinished final_memory /\
    run_events steps = ots_final_events plan cfg context vc vd vas vbs dc dd das dbs bc bd bas bbs A_bytes B_bytes D_bytes rows kact tile tid /\
    (length steps <= ots_final_fuel t)%nat /\
    memory_headers_equal memory final_memory.
Proof.
  intros penv benv kt memory Hlast Hpro Hbody Hc Hdr Hsc Hbuf.
  destruct (ots_exit_main plan limit cfg tile tid rows kact Hvalid Hprint Hops Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv Hpro)
    as [e_after [Hexit [Hacc Hkeep]]].
  fold s t BK NA FULL in Hexit, Hacc.
  pose proof (ots_yield_main_step plan cfg limits launch checked tile tid rows kact Harith Hnl_bd Htile_lt Htid_lt Hrows_le Hkact_le va vb vc vd vas vbs ec Hec Has_neq_a Has_neq_b Hbs_neq_a Hbs_neq_b A_bytes B_bytes penv benv kt memory _ Hbody ltac:(etransitivity; [| exact Hexit]; unfold ots_loop_parent, ots_iter_body, ots_loop_upper; rewrite ots_steady_split_false by (fold t BK FULL; lia); fold t BK FULL; rewrite Hlast; reflexivity)) as Hstep.
  assert (Hset : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e_after id else None)).
  { eapply ots_setup_env_ext; [exact (opro_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro) | intros id].
    destruct ((id <? 100)%nat || (id =? id_as)%nat || (id =? id_bs)%nat) eqn:E; [| rewrite E; reflexivity].
    rewrite E; rewrite !orb_true_iff, Nat.ltb_lt, !Nat.eqb_eq in E; rewrite Hkeep by (unfold id_as, id_bs in *; lia); reflexivity. }
  destruct (ots_after_main_run e_after memory Hset Hacc) as [steps [final_memory [Hrun [Hev [Hlen Hhd]]]]]; try assumption.
  - intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_ctrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); unfold id_as, id_bs; lia.
  - intros id Hid; rewrite Hkeep by lia; apply (opro_fresh_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpro); lia.
  - exists ([None] ++ steps), final_memory; split_and.
    + apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Hstep | exact Hrun].
    + cbn [app run_events]; exact Hev.
    + rewrite length_app; cbn [length]; unfold ots_final_fuel; fold BK TM TN; lia.
    + exact Hhd.
Qed.

End ThreadRuns.
