(** * Setup phase execution ([ots_s_setup]) for the synchronous double-buffered
    ordered FP32 tiled GEMM candidate (KCert #1649 Phase 1). *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding
  LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured OtsPhaseSteps.
Import ListNotations.
Open Scope Z_scope.

(** The staging fact of a transposed [B] (#1750 S2). *)
Lemma ots_layout_bt_ok : forall plan, ots_layout_ok plan -> ots_bt_ok (ots_btr plan) (ots_tile plan).
Proof. intros plan Layout Bt; destruct (ots_layout_bt plan Layout Bt) as (_ & _ & _ & _ & _ & _ & Cols); exact Cols. Qed.

(** ** Seed environment of one thread *)
Record ots_seed_env (plan : ots_plan) (va vb vc vd vas vbs : memref_descriptor) (rows kact : nat) (env : runtime_environment) : Prop := {
  ose_a : env (ots_view_a plan) = Some (FloatingMemrefBinding Binary32 va);
  ose_b : env (ots_view_b plan) = Some (FloatingMemrefBinding Binary32 vb);
  ose_c : env (ots_id_c plan) = Some (FloatingMemrefBinding Binary32 vc);
  ose_d : ots_ep_on plan <> None -> env id_d = Some (FloatingMemrefBinding Binary32 vd);
  ose_rows : env (ots_id_rows plan) = index_val (Z.of_nat rows);
  ose_count : match ots_conv plan with
    | None => env (ots_count_param plan) = index_val (Z.of_nat kact)
    | Some cs => kact = oc_terms cs end;
  ose_as : env id_as = Some (FloatingMemrefBinding Binary32 vas);
  ose_bs : env id_bs = Some (FloatingMemrefBinding Binary32 vbs);
  ose_fresh : forall id, (10 <= id)%nat -> id <> id_as -> id <> id_bs -> env id = None
}.

Lemma extend_other_b : forall env id v other,
  Nat.eqb other id = false -> extend env id v other = env other.
Proof. intros env id v other H; unfold extend; rewrite H; reflexivity. Qed.

Lemma ose_fresh_b : forall plan va vb vc vd vas vbs rows kact env id,
  ots_seed_env plan va vb vc vd vas vbs rows kact env ->
  (Nat.leb 10 id && negb (Nat.eqb id id_as) && negb (Nat.eqb id id_bs))%bool = true ->
  env id = None.
Proof.
  intros plan va vb vc vd vas vbs rows kact env id H Hb.
  repeat rewrite Bool.andb_true_iff in Hb; destruct Hb as [[H1 H2] H3].
  apply Nat.leb_le in H1; apply Bool.negb_true_iff, Nat.eqb_neq in H2, H3.
  exact (ose_fresh _ _ _ _ _ _ _ _ _ _ H id H1 H2 H3).
Qed.

(** The batch base of a convolution tile and the constants of its address code. *)
Definition ots_conv_env (plan : ots_plan) (r : nat) (env : runtime_environment) : Prop :=
  match ots_conv plan with
  | None => True
  | Some cs =>
    env id_cxb = index_val (Z.of_nat (r / oc_out_channels cs * (oc_in_channels cs * oc_plane cs))) /\
    env id_c_ow = index_val (Z.of_nat (oc_out_w cs)) /\
    env id_c_dw = index_val (Z.of_nat (oc_width cs - oc_out_w cs)) /\
    env id_c_owh = index_val (Z.of_nat (oc_out_w cs * oc_out_h cs)) /\
    env id_c_dh = index_val (Z.of_nat (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs)) /\
    env id_c_kw = index_val (Z.of_nat (oc_kernel_w cs)) /\
    env id_c_kdw = index_val (Z.of_nat (oc_width cs - oc_kernel_w cs)) /\
    env id_c_kwh = index_val (Z.of_nat (oc_kernel_w cs * oc_kernel_h cs)) /\
    env id_c_kdh = index_val (Z.of_nat (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs)) /\
    env id_c_taps = index_val (Z.of_nat (oc_taps cs)) /\
    env id_c_kdd = index_val (Z.of_nat (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs)))
  end.

Lemma ots_conv_env_ext : forall plan r e1 e2, ots_conv_env plan r e1 -> (forall id, (id < 100)%nat -> e2 id = e1 id) ->
  ots_conv_env plan r e2.
Proof.
  intros plan r e1 e2 H Same; unfold ots_conv_env in *; destruct (ots_conv plan); [|exact I].
  rewrite !Same by (apply Nat.ltb_lt; reflexivity); exact H.
Qed.

(** The output-channel count of a convolution, used to index the epilogue view. *)
Definition ots_oc_env (plan : ots_plan) (env : runtime_environment) : Prop :=
  match ots_conv plan with
  | None => True
  | Some cs => env id_c_oc = index_val (Z.of_nat (oc_out_channels cs))
  end.

Lemma ots_oc_env_ext : forall plan e1 e2, ots_oc_env plan e1 -> (forall id, (id < 100)%nat -> e2 id = e1 id) ->
  ots_oc_env plan e2.
Proof.
  intros plan e1 e2 H Same; unfold ots_oc_env in *; destruct (ots_conv plan); [|exact I].
  rewrite Same by (apply Nat.ltb_lt; reflexivity); exact H.
Qed.

(** ** Setup environment (after [ots_s_setup]) *)
Record ots_setup_env (plan : ots_plan) (va vb vc vd vas vbs : memref_descriptor)
    (rows kact tile tid : nat) (env : runtime_environment) : Prop := {
  oset_a : env (ots_view_a plan) = Some (FloatingMemrefBinding Binary32 va);
  oset_b : env (ots_view_b plan) = Some (FloatingMemrefBinding Binary32 vb);
  oset_c : env (ots_id_c plan) = Some (FloatingMemrefBinding Binary32 vc);
  oset_d : ots_ep_on plan <> None -> env id_d = Some (FloatingMemrefBinding Binary32 vd);
  oset_oc : ots_oc_env plan env;
  oset_rows : env (ots_id_rows plan) = index_val (Z.of_nat rows);
  oset_count : env id_count = index_val (Z.of_nat kact);
  oset_as : env id_as = Some (FloatingMemrefBinding Binary32 vas);
  oset_bs : env id_bs = Some (FloatingMemrefBinding Binary32 vbs);
  oset_zero : env id_zero = index_val 0;
  oset_one : env id_one = index_val 1;
  oset_two : env id_two = index_val 2;
  oset_fz : env id_fz = f32_val 0;
  oset_c_bk : env id_c_bk = index_val (Z.of_nat (gt_bk (ots_tile plan)));
  oset_c_n : env id_c_n = index_val (Z.of_nat (gt_columns (ots_shape plan)));
  oset_c_ap : env id_c_ap = index_val (Z.of_nat (gt_a_pitch (ots_tile plan)));
  oset_c_bn : env id_c_bn = index_val (Z.of_nat (gt_bn (ots_tile plan)));
  oset_c_bkap : env id_c_bkap = index_val (Z.of_nat (gt_bk (ots_tile plan) * gt_a_pitch (ots_tile plan)));
  oset_c_bkbn : env id_c_bkbn = index_val (Z.of_nat (gt_bk (ots_tile plan) * ots_bp (ots_btr plan) (ots_tile plan)));
  oset_c_bkn : env id_c_bkn = index_val (Z.of_nat (ots_kstep (ots_btr plan) (ots_tile plan) (gt_columns (ots_shape plan))));
  oset_c_bp : env (ots_id_bp plan) = index_val (Z.of_nat (ots_bp (ots_btr plan) (ots_tile plan)));
  oset_row0 : env id_row0 = index_val (Z.of_nat (gt_row0 (ots_shape plan) (ots_tile plan) tile));
  oset_col0 : env id_col0 = index_val (Z.of_nat (gt_col0 (ots_shape plan) (ots_tile plan) tile));
  oset_rowb : env id_rowb = index_val (Z.of_nat (gt_row_base (ots_shape plan) (ots_tile plan) tile));
  oset_colb : env id_colb = index_val (Z.of_nat (gt_col_base (ots_shape plan) (ots_tile plan) tile));
  oset_wm : env id_wm = index_val (Z.of_nat ((tid / 32 / gt_warps_n (ots_tile plan)) * gt_wm (ots_tile plan)));
  oset_wn : env id_wn = index_val (Z.of_nat ((tid / 32 mod gt_warps_n (ots_tile plan)) * gt_wn (ots_tile plan)));
  oset_lm4 : env id_lm4 = index_val (Z.of_nat ((tid mod 32 / gt_ln (ots_tile plan)) * 4));
  oset_ln4 : env id_ln4 = index_val (Z.of_nat ((tid mod 32 mod gt_ln (ots_tile plan)) * 4));
  oset_ak : env id_ak = index_val (Z.of_nat (tid mod gt_akw (ots_tile plan)));
  oset_bk : env id_bk = index_val (Z.of_nat (ots_bk0 (ots_btr plan) (ots_tile plan) tid));
  oset_aidx : env id_aidx = index_val (Z.of_nat ((ots_a_base plan tile + tid / gt_akw (ots_tile plan)) * gt_pitch (ots_shape plan) + tid mod gt_akw (ots_tile plan)));
  oset_bcol : env id_bcol = index_val (Z.of_nat (gt_col_base (ots_shape plan) (ots_tile plan) tile + ots_bc0 (ots_btr plan) (ots_tile plan) tid));
  oset_conv : ots_conv_env plan (gt_row_base (ots_shape plan) (ots_tile plan) tile) env;
  oset_bidx : env id_bidx = index_val (Z.of_nat (ots_b_off plan (gt_row_base (ots_shape plan) (ots_tile plan) tile) +
    ots_b_lin (ots_btr plan) (gt_columns (ots_shape plan)) (gt_b_pitch (gt_operands (ots_shape plan)))
      (ots_bk0 (ots_btr plan) (ots_tile plan) tid) (gt_col_base (ots_shape plan) (ots_tile plan) tile + ots_bc0 (ots_btr plan) (ots_tile plan) tid)));
  oset_as0 : env id_as0 = index_val (Z.of_nat ((tid mod gt_akw (ots_tile plan)) * gt_a_pitch (ots_tile plan) + tid / gt_akw (ots_tile plan)));
  oset_bs0 : env id_bs0 = index_val (Z.of_nat (ots_bk0 (ots_btr plan) (ots_tile plan) tid * ots_bp (ots_btr plan) (ots_tile plan) + ots_bc0 (ots_btr plan) (ots_tile plan) tid));
  oset_fa0 : env id_fa0 = index_val (Z.of_nat ((tid / 32 / gt_warps_n (ots_tile plan)) * gt_wm (ots_tile plan) + (tid mod 32 / gt_ln (ots_tile plan)) * 4));
  oset_fb0 : env id_fb0 = index_val (Z.of_nat ((tid / 32 mod gt_warps_n (ots_tile plan)) * gt_wn (ots_tile plan) + (tid mod 32 mod gt_ln (ots_tile plan)) * 4));
  oset_full : env id_full = index_val (Z.of_nat (kact / gt_bk (ots_tile plan)));
  oset_rem : env id_rem = index_val (Z.of_nat (kact mod gt_bk (ots_tile plan)));
  oset_nm : env id_nm = index_val (Z.of_nat (kact / gt_bk (ots_tile plan) - 2));
  oset_fresh : forall id, (100 <= id)%nat -> id <> id_as -> id <> id_bs -> env id = None
}.

Lemma ots_setup_env_ext : forall plan va vb vc vd vas vbs rows kact tile tid e1 e2,
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid e1 ->
  (forall id, e2 id = e1 id) ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid e2.
Proof.
  intros plan va vb vc vd vas vbs rows kact tile tid e1 e2 H Heq; destruct H; constructor;
    try (intros; rewrite Heq; eauto; fail).
  - eapply ots_oc_env_ext; [eassumption | intros; apply Heq].
  - eapply ots_conv_env_ext; [eassumption | intros; apply Heq].
Qed.

Definition ots_setup_fuel : nat := 85%nat.

(** ** Arithmetic helper lemmas (fast, no broad [nia]) *)
Lemma Z_of_nat_div : forall a b : nat, (0 < b)%nat -> Z.of_nat a / Z.of_nat b = Z.of_nat (a / b).
Proof. intros a b Hb; rewrite <- Nat2Z.inj_div; reflexivity. Qed.

Lemma Z_of_nat_mod : forall a b : nat, (0 < b)%nat -> Z.of_nat a mod Z.of_nat b = Z.of_nat (a mod b).
Proof. intros a b Hb; rewrite <- Nat2Z.inj_mod; reflexivity. Qed.

Lemma Z_of_nat_min : forall a b : nat, Z.min (Z.of_nat a) (Z.of_nat b) = Z.of_nat (Nat.min a b).
Proof. intros a b; lia. Qed.

Lemma mul_lt_2_64 : forall a b : Z, 0 <= a < 2^32 -> 0 <= b < 2^32 -> a * b < 2^64.
Proof. intros a b Ha Hb; clear -Ha Hb; nia. Qed.

Lemma mul_lt_2_62 : forall a b : Z, 0 <= a < 2^31 -> 0 <= b < 2^31 -> a * b < 2^62.
Proof. intros a b Ha Hb; clear -Ha Hb; nia. Qed.

Lemma mul_add_lt_2_64 : forall a b c : Z, 0 <= a < 2^31 -> 0 <= b < 2^31 -> c < 2^62 -> a * b + c < 2^64.
Proof. intros a b c Ha Hb Hc; clear -Ha Hb Hc; nia. Qed.

Lemma nat_mul_le_factor_r : forall a b c : nat, (0 < a -> b = a * c -> c <= b)%nat.
Proof. intros a b c Ha Hb; destruct a; [lia | cbn in Hb; lia]. Qed.

Lemma nat_div_le : forall a b : nat, (a / b <= a)%nat.
Proof. intros a [|b]; [cbn; lia | apply Nat.Div0.div_le_upper_bound; cbn [Nat.mul]; lia]. Qed.

Lemma ge_100_neq : forall id c : nat, (100 <= id)%nat -> Nat.ltb c 100 = true -> id <> c.
Proof. intros id c H1 H2 E; subst; apply Nat.ltb_lt in H2; lia. Qed.

Lemma ots_setup_run : forall plan limit cfg limits launch
    (checked : check_execution_context Index64 (PhysicalContext limits launch) = Returned tt)
    (width : launch_index_width limits = Index64)
    tile tid rows kact va vb vc vd vas vbs expected types env memory,
  let s := ots_shape plan in
  let t := ots_tile plan in
  gpu_identity_value launch GpuThreadId AxisX = Z.of_nat tid ->
  gpu_identity_value launch GpuBlockId AxisX = Z.of_nat tile ->
  gt_validb s t = true ->
  gt_print_tileb limit t = true ->
  ots_layout_ok plan ->
  (tile < gt_grid s t)%nat ->
  (tid < gt_threads t)%nat ->
  (rows <= gt_rows_cap s)%nat ->
  (kact <= gt_pitch s)%nat ->
  Z.of_nat (gt_rows_cap s) < 2^30 ->
  Z.of_nat (gt_columns s) < 2^30 ->
  Z.of_nat (gt_pitch s) < 2^30 ->
  Z.of_nat (gt_grid s t) < 2^31 ->
  ots_seed_env plan va vb vc vd vas vbs rows kact env ->
  exists steps senv,
    code_run Index64 cfg (PhysicalContext limits launch) expected types (ots_s_setup plan) env memory steps senv memory /\
    run_events steps = [] /\
    (length steps <= ots_setup_fuel)%nat /\
    ots_setup_env plan va vb vc vd vas vbs rows kact tile tid senv.
Proof.
  intros plan limit cfg limits launch checked width tile tid rows kact va vb vc vd vas vbs
    expected types env memory s t Htid_id Htile_id Hvalid Hprint Hops Htile_lt Htid_lt
    Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd Hseed.
  set (BM := gt_bm t); set (BN := gt_bn t); set (BK := gt_bk t);
  set (WM := gt_wm t); set (WN := gt_wn t); set (LM := gt_lm t); set (LN := gt_ln t);
  set (TM := gt_tm t); set (TN := gt_tn t); set (M := gt_rows_cap s); set (N := gt_columns s);
  set (P := gt_pitch s); set (AP := gt_a_pitch t); set (AKW := gt_akw t); set (APR := gt_a_rows_per_pass t);
  set (BW := gt_b_width t); set (BQ := gt_b_rows_per_pass t).
  pose proof (gt_validb_geometry s t Hvalid) as G_geom.
  pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as Hosg.
  pose proof (ots_valid_tile_facts s t limit Hvalid Hprint (ots_layout_shift plan Hops)) as Htf.
  fold BM BN BK WM WN LM LN TM TN M N P in Htf, HM_bd, HN_bd, HP_bd, Hrows_le, Hkact_le.
  assert (Hbm30 : Z.of_nat BM < 2^30) by lia.
  assert (Hbn30 : Z.of_nat BN < 2^30) by lia.
  assert (Hap30 : Z.of_nat AP < 2^30 + 4) by (unfold AP, gt_a_pitch, gt_apad; fold BM; lia).
  assert (Htn_pos : (0 < gt_tiles_n s t)%nat) by (unfold gt_tiles_n; fold N BN; apply Nat.div_str_pos; lia).
  assert (Hwn_pos : (0 < gt_warps_n t)%nat).
  { pose proof (gg_bn _ _ G_geom) as H1; pose proof (gg_bn0 _ _ G_geom) as H2; destruct (gt_warps_n t); [cbn [Nat.mul] in H1; lia | lia]. }
  assert (Hrow_base_eq : gt_row_base s t tile = Nat.min (gt_row0 s t tile) (M - BM)) by (unfold gt_row_base; rewrite (ots_layout_shift plan Hops : gt_batch_shift (gt_operands s) = false); reflexivity).
  assert (Hrow0_eq : gt_row0 s t tile = (gt_tile_row s t tile * BM)%nat) by (unfold gt_row0; rewrite (ots_layout_shift plan Hops : gt_batch_shift (gt_operands s) = false); reflexivity).
  assert (Hrb_le : (gt_row_base s t tile + BM <= M)%nat) by (pose proof (gt_row_window s t G_geom tile) as Hrw; fold BM M in Hrw; lia).
  assert (Hcb_le : (gt_col_base s t tile + BN <= N)%nat) by (pose proof (gt_col_window s t G_geom tile) as Hcw; fold BN N in Hcw; lia).
  assert (Htiles_n_bd : Z.of_nat (gt_tiles_n s t) < 2^31).
  { unfold gt_tiles_n; fold N BN; assert ((N + BN - 1) / BN <= N + BN)%nat by (apply Nat.Div0.div_le_upper_bound; destruct BN; cbn; lia). lia. }
  assert (Htrow_bd : Z.of_nat (gt_tile_row s t tile) < 2^31).
  { unfold gt_tile_row; assert (tile / gt_tiles_n s t <= tile)%nat by (apply Nat.Div0.div_le_upper_bound; destruct (gt_tiles_n s t); cbn; lia). lia. }
  assert (Htcol_bd : Z.of_nat (gt_tile_col s t tile) < 2^31).
  { unfold gt_tile_col; pose proof (Nat.mod_upper_bound tile (gt_tiles_n s t) ltac:(lia)); lia. }
  assert (Hwm_bd : Z.of_nat WM < 2^30).
  { pose proof (gg_bm _ _ G_geom) as Heq; pose proof (gg_bm0 _ _ G_geom) as Hpos; fold BM WM in Heq, Hpos.
    assert (Hwm_pos : (0 < gt_warps_m t)%nat) by (destruct (gt_warps_m t) as [|k]; [cbn [Nat.mul] in Heq; lia | lia]).
    pose proof (nat_mul_le_factor_r _ _ _ Hwm_pos Heq); lia. }
  assert (Hwn_bd : Z.of_nat WN < 2^30).
  { pose proof (gg_bn _ _ G_geom) as Heq; fold BN WN in Heq.
    pose proof (nat_mul_le_factor_r _ _ _ Hwn_pos Heq); lia. }
  assert (Hwarps_n_bd : Z.of_nat (gt_warps_n t) <= 32).
  { pose proof (gg_bm _ _ G_geom) as Heq; pose proof (gg_bm0 _ _ G_geom) as Hpos; fold BM WM in Heq, Hpos.
    assert (Hwm_pos : (0 < gt_warps_m t)%nat) by (destruct (gt_warps_m t) as [|k]; [cbn [Nat.mul] in Heq; lia | lia]).
    unfold gt_threads in Htf.
    pose proof (nat_mul_le_factor_r _ _ _ Hwm_pos eq_refl : (gt_warps_n t <= gt_warps_m t * gt_warps_n t)%nat); lia. }
  assert (Hakw_pos : (0 < AKW)%nat) by exact (osg_akw_pos _ _ Hosg).
  assert (Hbw_pos : (0 < BW)%nat) by exact (osg_bw_pos _ _ Hosg).
  assert (Hakw_bd : (AKW <= 64)%nat) by (pose proof (nat_mul_le_factor_r _ _ _ (osg_agroups_pos _ _ Hosg) (osg_akw_div_bk _ _ Hosg)) as Hle; fold BK AKW in Hle; lia).
  assert (Hbw_bd : (BW <= 1024)%nat) by (pose proof (nat_mul_le_factor_r _ _ _ (osg_bq_pos _ _ Hosg) (osg_bw_div_nt _ _ Hosg)) as Hle; fold BW in Hle; lia).
  assert (Hrow0_bd : Z.of_nat (gt_row0 s t tile) < 2^62) by (rewrite Hrow0_eq, Nat2Z.inj_mul; apply mul_lt_2_62; lia).
  assert (Hcol0_bd : Z.of_nat (gt_col0 s t tile) < 2^62) by (unfold gt_col0; fold BN; rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia).
  assert (Htid_akw_div : (tid / AKW < BM)%nat).
  { pose proof (osg_akw_div_nt _ _ Hosg) as H1; pose proof (osg_apr_div_bm _ _ Hosg) as H2; pose proof (osg_arow_passes_pos _ _ Hosg) as H3.
    fold BM AKW APR in H1, H2, H3.
    assert (tid / AKW < APR)%nat by (apply Nat.Div0.div_lt_upper_bound; lia).
    pose proof (nat_mul_le_factor_r _ _ _ H3 H2); lia. }
  assert (Htid_bw_div : (tid / BW < BK)%nat).
  { pose proof (osg_bw_div_nt _ _ Hosg) as H1; pose proof (osg_bq_div_bk _ _ Hosg) as H2; pose proof (osg_bpasses_pos _ _ Hosg) as H3.
    fold BK BW BQ in H1, H2, H3.
    assert (tid / BW < BQ)%nat by (apply Nat.Div0.div_lt_upper_bound; lia).
    pose proof (nat_mul_le_factor_r _ _ _ H3 H2); lia. }
  assert (Htid_bw_mod : (tid mod BW < BN)%nat).
  { pose proof (osg_bw_div_bn _ _ Hosg) as H1; pose proof (osg_bu_pos _ _ Hosg) as H2; fold BN BW in H1, H2.
    pose proof (Nat.mod_upper_bound tid BW ltac:(lia)); pose proof (nat_mul_le_factor_r _ _ _ H2 H1); lia. }
  assert (Htid_akw_mod : (tid mod AKW < BK)%nat).
  { pose proof (osg_akw_div_bk _ _ Hosg) as H1; pose proof (osg_agroups_pos _ _ Hosg) as H2; fold BK AKW in H1, H2.
    pose proof (Nat.mod_upper_bound tid AKW ltac:(lia)); pose proof (nat_mul_le_factor_r _ _ _ H2 H1); lia. }
  assert (Htid_32_div : (tid / 32 < 32)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Htid_32_mod : (tid mod 32 < 32)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hwq_lt : (tid / 32 / gt_warps_n t < 32)%nat) by (apply Nat.Div0.div_lt_upper_bound; destruct (gt_warps_n t) as [|k]; [lia | cbn [Nat.mul]; lia]).
  assert (Hwr_lt : (tid / 32 mod gt_warps_n t < 32)%nat) by (pose proof (Nat.mod_upper_bound (tid / 32) (gt_warps_n t) ltac:(lia)); lia).
  assert (Hlm_lt : (tid mod 32 / LN < 32)%nat) by (apply Nat.Div0.div_lt_upper_bound; destruct LN as [|k]; [lia | cbn [Nat.mul]; lia]).
  assert (Hln_lt : (tid mod 32 mod LN < 32)%nat) by (pose proof (Nat.mod_upper_bound (tid mod 32) LN ltac:(lia)); lia).
  Ltac step_c checked width Htid_id Htile_id Hseed :=
    eapply code_run_cons;
    [ intros rest; first
        [ eapply segment_const_idx; [exact checked | first [lia | split; [lia | rewrite Nat2Z.inj_mul; apply mul_lt_2_64; lia]] | repeat rewrite extend_other_b by reflexivity; eapply ose_fresh_b; [exact Hseed | reflexivity]]
        | eapply segment_const_f32; [exact checked | exact raw_ok_zero | repeat rewrite extend_other_b by reflexivity; eapply ose_fresh_b; [exact Hseed | reflexivity]]
        | eapply segment_query_val; [exact checked | exact width | first [exact Htid_id | exact Htile_id] | repeat rewrite extend_other_b by reflexivity; eapply ose_fresh_b; [exact Hseed | reflexivity]] ] |].
  Ltac lookup_ext :=
    match goal with
    | Hseed : ots_seed_env _ _ _ _ _ _ _ _ _ _ |- _ =>
      repeat (first [apply extend_same | rewrite extend_other_b by reflexivity])
    end.
  Ltac fresh_ext Hseed :=
    repeat rewrite extend_other_b by reflexivity;
    eapply ose_fresh_b; [exact Hseed | reflexivity].
  unfold ots_s_setup, ots_s_count_setup, ots_s_row_setup, ots_s_bidx_setup, ots_s_b_split_rem, ots_s_b_split_div,
    ots_s_bt_consts, ots_s_b_column_setup, ots_b_inner_id, ots_id_bp; fold s t BM BN BK WM WN LM LN TM TN M N P AP AKW APR BW BQ.
  assert (Habase : (ots_a_base plan tile <= gt_row_base s t tile)%nat) by (apply (ots_a_base_le plan)).
  destruct (ots_views_small plan) as [Hviews_a Hviews_b].
  pose proof (ose_count _ _ _ _ _ _ _ _ _ _ Hseed) as Hcnt.
  pose proof Hops as Layout; unfold ots_layout_ok in Layout; fold s in Layout.
  (* The batch base of a batched GEMM and its constants. *)
  assert (Hbatch_facts : forall rb, ots_conv plan = None -> gt_batch_rows (gt_operands s) = S rb ->
      Z.of_nat (S rb) < 2^31 /\ Z.of_nat (gt_batch_stride (gt_operands s)) < 2^60 /\
      Z.of_nat (gt_row_base s t tile / S rb) * Z.of_nat (gt_batch_stride (gt_operands s)) < 2^60 /\
      (gt_row_base s t tile / S rb <= gt_row_base s t tile)%nat).
  { intros rb C R; destruct (ots_gemm_batch_constants plan Hops G_geom rb C R) as [C1 C2]; fold s in C1, C2.
    assert (Rlt : (gt_row_base s t tile < gt_rows_cap s)%nat)
      by (pose proof (gg_bm0 _ _ G_geom) as Hb0; fold BM in Hb0; fold M; lia).
    pose proof (ots_b_off_bound plan Hops (gt_row_base s t tile) Rlt) as C3.
    unfold ots_b_off in C3; rewrite C in C3; fold s in C3; rewrite R in C3; rewrite Nat2Z.inj_mul in C3.
    pose proof (nat_div_le (gt_row_base s t tile) (S rb)); lia. }
  assert (Htid_bw_le : (tid / BW <= tid)%nat) by apply nat_div_le.
  assert (Htid_akw_le : (tid / AKW <= tid)%nat) by apply nat_div_le.
  (* A row-major [B] (three layouts), then a transposed one (#1750 S2). *)
  destruct (Bool.bool_dec (ots_btr plan) false) as [Bt|Bt%Bool.not_false_is_true]; rewrite Bt;
  [ change (ots_bp false t) with BN; change (ots_kstep false t N) with (BK * N)%nat;
    destruct (ots_conv plan) as [cs|] eqn:Conv;
    [| destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb;
       [| destruct (Hbatch_facts rb eq_refl eq_refl) as [Hrb_c [Hsb_c [Hoff_c Hq_le]]] ] ]
  | destruct (ots_layout_bt plan Hops Bt) as (Conv & _ & Rb & HPQ & Hq30 & HNQ & _); fold s in Rb, HPQ, Hq30, HNQ;
    rewrite Conv in Hcnt, Layout |- *; rewrite Rb; change (ots_bp true t) with (BN + 4)%nat; change (ots_kstep true t N) with BK ];
    cbn [app]; rewrite ?tc_fast_z_spec; eexists _, _; (split; [| split; [| split]]).
  1: destruct (ots_conv_sizes cs s Layout) as [K1 [K2 [K3 [K4 [K5 [K6 [K7 [K8 [K9 [K10 K11]]]]]]]]]].
  1: pose proof (oco_rows _ _ Layout) as K12; pose proof (ocs_oc _ (oco_facts _ _ Layout)) as K13.
  1: assert (K14 : Z.of_nat (oc_terms cs) < 2^30) by (rewrite <- Hcnt; lia).
  1,5,9,13: step_c checked width Htid_id Htile_id Hseed.
  (* The count: the constant of a convolution, or a copy of the parameter. *)
  1: step_c checked width Htid_id Htile_id Hseed; rewrite <- Hcnt.
  2,3,4: eapply code_run_cons; [intros rest; eapply segment_add;
      [ exact checked
      | rewrite extend_other by (pose proof (ots_count_param_small plan); unfold id_zero; lia); exact Hcnt
      | apply extend_same | lia | lia | lia
      | rewrite extend_other by (unfold id_count, id_zero; lia); apply (ose_fresh _ _ _ _ _ _ _ _ _ _ Hseed);
        unfold id_count, id_as, id_bs; lia ] |]; rewrite Z.add_0_r.
  1-3: do 25 (step_c checked width Htid_id Htile_id Hseed).
  4: do 27 (step_c checked width Htid_id Htile_id Hseed).
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by exact Htn_pos; change (tile / gt_tiles_n s t)%nat with (gt_tile_row s t tile).
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by exact Htn_pos; change (tile mod gt_tiles_n s t)%nat with (gt_tile_col s t tile).
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul, <- Hrow0_eq.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul; change (gt_tile_col s t tile * BN)%nat with (gt_col0 s t tile).
  1-4: eapply code_run_app; [eapply code_run_minui; [exact checked | lookup_ext | lookup_ext | lia | lia | discriminate | discriminate | discriminate | fresh_ext Hseed | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_min, <- Hrow_base_eq.
  1-4: eapply code_run_app; [eapply code_run_minui; [exact checked | lookup_ext | lookup_ext | lia | lia | discriminate | discriminate | discriminate | fresh_ext Hseed | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_min; change (Nat.min (gt_col0 s t tile) (N - BN)) with (gt_col_base s t tile).
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: change 32 with (Z.of_nat 32); rewrite Z_of_nat_div by lia.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: change 32 with (Z.of_nat 32); rewrite Z_of_nat_mod by lia.
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by exact Hwn_pos.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by exact Hwn_pos.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by lia.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by lia.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by exact Hakw_pos.
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by exact Hakw_pos.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by first [exact Hbw_pos | exact Hakw_pos].
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by first [exact Hbw_pos | exact Hakw_pos].
  1: do 12 (step_c checked width Htid_id Htile_id Hseed).
  1: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1: rewrite Z_of_nat_mod by exact K13.
  1: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1: rewrite Z_of_nat_div by exact K13.
  1: assert (Hbatch : (gt_row_base s t tile / oc_out_channels cs <= gt_row_base s t tile)%nat) by apply nat_div_le.
  1: assert (Hwrow : (gt_row_base s t tile mod oc_out_channels cs <= gt_row_base s t tile)%nat) by apply Nat.Div0.mod_le.
  1: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1: rewrite <- Nat2Z.inj_mul.
  3: do 2 (step_c checked width Htid_id Htile_id Hseed).
  3: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  3: rewrite Z_of_nat_div by lia.
  3: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  3: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1: replace (gt_row_base s t tile mod oc_out_channels cs)%nat with (ots_a_base plan tile) by (unfold ots_a_base; rewrite Conv; reflexivity).
  2,3,4: replace (gt_row_base s t tile + tid / AKW)%nat with (ots_a_base plan tile + tid / AKW)%nat by (unfold ots_a_base; rewrite Conv; reflexivity).
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1-3: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-3: rewrite <- Nat2Z.inj_mul.
  1-3: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  1-3: rewrite <- Nat2Z.inj_add.
  (* Transposed: the column [bcol] first, then [bkn_off = bcol * Q]. *)
  4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  4: rewrite <- Nat2Z.inj_add.
  4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  (* A batched GEMM adds the batch base of [B]. *)
  3: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia
      | rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul; pose proof (mul_lt_2_62 (Z.of_nat (tid / BW)) (Z.of_nat N) ltac:(lia) ltac:(lia)); lia
      | fresh_ext Hseed] |].
  3: rewrite <- Nat2Z.inj_add.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | apply mul_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  1-4: change 4 with (Z.of_nat 4); rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite !Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1-4: eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | lookup_ext | lookup_ext | lia | lia | lia | fresh_ext Hseed] |].
  1-4: change 4 with (Z.of_nat 4); rewrite <- Nat2Z.inj_mul.
  1-4: eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | lookup_ext | lookup_ext | lia | lia | rewrite !Nat2Z.inj_mul; apply mul_add_lt_2_64; lia | fresh_ext Hseed] |].
  1-4: rewrite <- Nat2Z.inj_add.
  1-4: eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_div by lia.
  1-4: eapply code_run_cons; [intros rest; eapply segment_remu; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: rewrite Z_of_nat_mod by lia.
  1-4: assert (Hfull_le : (kact / BK <= kact)%nat) by apply nat_div_le.
  1-4: eapply code_run_cons; [intros rest; eapply segment_uge; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: eapply code_run_cons; [intros rest; eapply segment_sub_wrap; [exact checked | lookup_ext | lookup_ext | lia | lia | fresh_ext Hseed] |].
  1-4: eapply code_run_cons; [intros rest; eapply segment_select_idx; [exact checked | lookup_ext | lookup_ext | lookup_ext | apply Z.mod_pos_bound; lia | lia | fresh_ext Hseed] |].
  1-4: rewrite ots_split_value by lia.
  1-4: apply code_run_nil.
  1,4,7,10: reflexivity.
  1,3,5,7: unfold ots_setup_fuel; cbn [app length]; lia.
  all: constructor.
  all: try unfold ots_id_bp.
  all: try (match goal with B : ots_btr _ = _ |- _ => rewrite B; cbv beta iota end).
  all: try (lazymatch goal with |- _ id_bidx = _ => idtac end; unfold ots_b_off; rewrite Conv; fold s; try rewrite Rb;
       repeat (first [apply extend_same | rewrite extend_other_b by reflexivity]); fail).
  all: try (repeat (first [apply extend_same | rewrite extend_other_b by reflexivity]);
       first [apply (ose_c _ _ _ _ _ _ _ _ _ _ Hseed)
             | apply (ose_rows _ _ _ _ _ _ _ _ _ _ Hseed)
             | apply (ose_as _ _ _ _ _ _ _ _ _ _ Hseed)
             | apply (ose_bs _ _ _ _ _ _ _ _ _ _ Hseed)
             | reflexivity]; fail).
  all: try (repeat rewrite extend_other by (apply Nat.lt_neq; eapply Nat.lt_le_trans; [eassumption | apply Nat.leb_le; reflexivity]);
       first [apply (ose_a _ _ _ _ _ _ _ _ _ _ Hseed) | apply (ose_b _ _ _ _ _ _ _ _ _ _ Hseed)]; fail).
  all: try (repeat rewrite extend_other by (apply Nat.lt_neq; eapply Nat.lt_le_trans; [first [apply ots_id_c_lt10 | apply ots_id_rows_lt10] | apply Nat.leb_le; reflexivity]);
       first [apply (ose_c _ _ _ _ _ _ _ _ _ _ Hseed) | apply (ose_rows _ _ _ _ _ _ _ _ _ _ Hseed)]; fail).
  all: try (unfold ots_conv_env; rewrite Conv; first [exact I | repeat split; repeat (first [apply extend_same | rewrite extend_other_b by reflexivity])]; fail).
  all: try (unfold ots_oc_env; rewrite Conv; first [exact I | repeat (first [apply extend_same | rewrite extend_other_b by reflexivity])]; fail).
  all: try (intros On; repeat (rewrite extend_other_b by reflexivity); apply (ose_d _ _ _ _ _ _ _ _ _ _ Hseed On); fail).
  all: intros id Hid Has Hbs; repeat (rewrite extend_other by (eapply ge_100_neq; [exact Hid | reflexivity]));
    apply (ose_fresh _ _ _ _ _ _ _ _ _ _ Hseed); lia.
Qed.
