(** * Launch pool, phase-by-phase invariant, and [phase_plan_valid] for the
    ordered tiled GEMM candidate (KCert #1649 Phase 1).

    Instantiates [PlanBuild.built_plan] with [S (kact / BK)] barriers per
    workgroup ([site_prologue] at phase 0, [site_steady] at phases
    [1 .. full - 2] (unguarded steady-state loop), [site_loop] at the remaining
    phases up to [full] (guarded loop)),
    proves the phase-by-phase thread and frozen-memory invariants by induction,
    discharges all 8 obligations of [phase_plan_valid], and characterizes the
    finished memory words of [C] and all untouched cells. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding
  LaunchContext ThreadStep Interleaving Barrier FixedViews PhaseAdmission
  AccessEvents Trace Ordering OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild SegmentRun SegmentFold
  ScalarSteps ViewAccess WordMemory WordCells PhaseViews.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue OrderedTileRuns.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured
  OtsEpRun OtsPhaseSteps OtsSetup OtsAddress OtsPrologue OtsPhases OtsViews OtsCells.
Import ListNotations.
Open Scope Z_scope.

Definition ots_phases (kact : nat) (t : gt_tile) : N -> nat :=
  fun _ => S (kact / gt_bk t).

Definition ots_site (kact : nat) (t : gt_tile) (_ : N) (ph : nat) : N :=
  match ph with O => site_prologue | S kt => ots_loop_site (kact / gt_bk t) kt end.

Definition ots_loops (_ : N) (ph : nat) : list Z :=
  match ph with O => [] | S kt => [Z.of_nat kt] end.

Definition ots_plan_of (plan : ots_plan) (settings : interleaving_settings)
    (threads : list barrier_thread) (memory : byte_memory) (kact : nat) : phase_plan :=
  built_plan settings threads memory (ots_phase_fuel (ots_tile plan))
    (ots_phases kact (ots_tile plan)) (ots_site kact (ots_tile plan)) ots_loops.

Definition ots_sequence (plan : ots_plan) (settings : interleaving_settings)
    (threads : list barrier_thread) (memory : byte_memory) (kact : nat) : list byte_access_event :=
  let pl := ots_plan_of plan settings threads memory kact in
  flat_map (fun phase => pool_events (fun index thread =>
    if Nat.leb phase (plan_phases pl (block_of_thread thread))
    then run_events (plan_steps pl index phase) else []) 0 threads)
    (seq 0 (plan_bound threads pl)).

Lemma ots_in_either : forall (A : Type) (late : bool) (x : A) first second,
  In x (if late then second ++ first else first ++ second) -> In x (first ++ second).
Proof. intros A [] x first second H; [apply in_or_app; apply in_app_or in H; tauto | exact H]. Qed.

Section Pool.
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
Let NA := ots_na t.

Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.

Variable threads : list barrier_thread.
Variable memory : byte_memory.
Variables (rows kact : nat).
Let FULL := (kact / BK)%nat.

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_operands_ok plan kact.

Local Lemma Hbt_ok : ots_bt_ok BT t.
Proof. intros Bt; destruct (ots_layout_bt plan (proj1 Hops) Bt) as (_ & _ & _ & _ & _ & _ & Cols); exact Cols. Qed.

Local Lemma Hbp_range : (BN <= BP <= BN + 4)%nat.
Proof. exact (ots_bp_range BT t). Qed.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hnl_bd : (NL <= 1024)%nat.
Hypothesis Hrows_le : (rows <= M)%nat.
Hypothesis Hkact_le : (kact <= P)%nat.
Hypothesis HM_bd : Z.of_nat M < 2^30.
Hypothesis HN_bd : Z.of_nat N < 2^30.
Hypothesis HP_bd : Z.of_nat P < 2^30.
Hypothesis Hgrid_bd : Z.of_nat (gt_grid s t) < 2^31.

Variables (va vb vc vd : memref_descriptor).
Variables (da db dc dd : memory_domain).
Variables (ba bb bc bd ea eb ec ed : Z).
Hypothesis Hea : Z.of_nat (ots_a_words plan) <= ea.
Hypothesis Heb : Z.of_nat (ots_b_size plan kact) <= eb.
Hypothesis Hec : Z.of_nat (rows * N) <= ec.
Variables (A_bytes B_bytes D_bytes : nat -> list Z).
Let A_raw i := word_raw cfg (A_bytes i).
Let B_raw i := word_raw cfg (B_bytes i).
Hypothesis HA_len : forall i, (i < ots_a_words plan)%nat -> length (A_bytes i) = 4%nat.
Hypothesis HB_len : forall i, (i < ots_b_words plan kact)%nat -> length (B_bytes i) = 4%nat.
Hypothesis HD_len : forall i, (i < ots_d_words plan)%nat -> length (D_bytes i) = 4%nat.

Variables (vas vbs : nat -> memref_descriptor).
Variables (das dbs : nat -> memory_domain).
Variables (bas bbs : nat -> Z).
Variables (tid_of tile_of : barrier_thread -> nat).

Local Notation launch thread := (thread_context (collective_thread thread)).
Local Notation context thread := (plan_context settings thread).
Local Notation owner thread := (execution_access_context (context thread)).

Record ots_pool_thread (thread : barrier_thread) : Prop := {
  opt_checked : check_execution_context Index64 (context thread) = Returned tt;
  opt_tid : gpu_identity_value (launch thread) GpuThreadId AxisX = Z.of_nat (tid_of thread);
  opt_tile : gpu_identity_value (launch thread) GpuBlockId AxisX = Z.of_nat (tile_of thread);
  opt_tid_lt : (tid_of thread < gt_threads t)%nat;
  opt_tile_lt : (tile_of thread < gt_grid s t)%nat;
  opt_block_id : block_of_thread thread = Z.to_N (Z.of_nat (tile_of thread));
  opt_seed : exists env,
    thread_state (collective_thread thread) = ThreadRunning ReturnExit [] (ots_structured_body plan) env FinishThread /\
    ots_seed_env plan va vb vc vd (vas (tile_of thread)) (vbs (tile_of thread)) rows kact env /\
    environment_views descriptor_injective env;
  opt_a : ots_a_ready plan cfg (owner thread) va da ba ea A_bytes memory;
  opt_b : ots_b_ready plan cfg (owner thread) vb db bb eb B_bytes kact memory;
  opt_c : ots_c_ready cfg (owner thread) vc dc bc ec memory;
  opt_d : ots_d_ready plan cfg (owner thread) vd dd bd ed D_bytes memory;
  opt_scratch : ots_scratch_ready plan cfg (owner thread) (vas (tile_of thread)) (vbs (tile_of thread))
                  (das (tile_of thread)) (dbs (tile_of thread)) (bas (tile_of thread)) (bbs (tile_of thread)) memory
}.

Hypothesis pool_threads : forall index thread, nth_error threads index = Some thread -> ots_pool_thread thread.
Hypothesis pool_cover : forall tile tid, (tile < gt_grid s t)%nat -> (tid < gt_threads t)%nat ->
  exists index thread, nth_error threads index = Some thread /\ tile_of thread = tile /\ tid_of thread = tid.
Hypothesis pool_unique : forall first second left right,
  nth_error threads first = Some left -> nth_error threads second = Some right ->
  tile_of left = tile_of right -> tid_of left = tid_of right -> first = second.

(** Separation and domain facts *)
Hypothesis Has_neq_a : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vas tile) <> view_allocation va.
Hypothesis Has_neq_b : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vas tile) <> view_allocation vb.
Hypothesis Has_neq_c : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vas tile) <> view_allocation vc.
Hypothesis Hbs_neq_a : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vbs tile) <> view_allocation va.
Hypothesis Hbs_neq_b : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vbs tile) <> view_allocation vb.
Hypothesis Hbs_neq_c : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vbs tile) <> view_allocation vc.
Hypothesis Has_neq_bs : forall tile, (tile < gt_grid s t)%nat -> view_allocation (vas tile) <> view_allocation (vbs tile).
Hypothesis Hva_neq_vc : view_allocation va <> view_allocation vc.
Hypothesis Hvb_neq_vc : view_allocation vb <> view_allocation vc.
Hypothesis Hd_neq_c : ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc.
Hypothesis Has_neq_d : forall tile, (tile < gt_grid s t)%nat -> ots_ep_on plan <> None -> view_allocation (vas tile) <> view_allocation vd.
Hypothesis Hbs_neq_d : forall tile, (tile < gt_grid s t)%nat -> ots_ep_on plan <> None -> view_allocation (vbs tile) <> view_allocation vd.

Hypothesis Hda_global : da = GlobalDomain.
Hypothesis Hdb_global : db = GlobalDomain.
Hypothesis Hdc_global : dc = GlobalDomain.
Hypothesis Hdd_global : dd = GlobalDomain.
Hypothesis Hdas_wg : forall tile, (tile < gt_grid s t)%nat -> das tile = WorkgroupDomain (Z.to_N (Z.of_nat tile)).
Hypothesis Hdbs_wg : forall tile, (tile < gt_grid s t)%nat -> dbs tile = WorkgroupDomain (Z.to_N (Z.of_nat tile)).
Hypothesis Hscratch_apart : forall tile, (tile < gt_grid s t)%nat ->
  bas tile + 4 * Z.of_nat (gt_a_scratch t) <= bbs tile \/
  bbs tile + 4 * Z.of_nat (ots_b_scratch BT t) <= bas tile.
Hypothesis Ha_c_apart : ba + 4 * Z.of_nat (ots_a_words plan) <= bc \/ bc + 4 * Z.of_nat (rows * N) <= ba.
Hypothesis Hb_c_apart : bb + 4 * Z.of_nat (ots_b_size plan kact) <= bc \/ bc + 4 * Z.of_nat (rows * N) <= bb.
Hypothesis Hd_c_apart : ots_ep_on plan <> None ->
  bd + 4 * Z.of_nat (ots_d_words plan) <= bc \/ bc + 4 * Z.of_nat (rows * N) <= bd.
Hypothesis Hscratch_present : forall tile, (tile < gt_grid s t)%nat ->
  memory (view_allocation (vas tile)) <> None /\ memory (view_allocation (vbs tile)) <> None.
Hypothesis Hc_present : memory (view_allocation vc) <> None.

(** ** 1. Per-thread event lists and phase invariants *)

Definition ots_thread_events (thread : barrier_thread) (ph : nat) : list byte_access_event :=
  let tl := tile_of thread in
  let td := tid_of thread in
  match ph with
  | O => ots_phase0_events plan cfg (context thread) va vb (vas tl) (vbs tl)
           da db (das tl) (dbs tl) ba bb (bas tl) (bbs tl) A_bytes B_bytes kact tl td
  | S kt =>
      if Nat.ltb kt FULL then
        ots_main_events plan cfg (context thread) va vb (vas tl) (vbs tl)
          da db (das tl) (dbs tl) ba bb (bas tl) (bbs tl) A_bytes B_bytes kact tl td kt
      else
        ots_final_events plan cfg (context thread) vc vd (vas tl) (vbs tl)
          dc dd (das tl) (dbs tl) bc bd (bas tl) (bbs tl) A_bytes B_bytes D_bytes rows kact tl td
  end.

Definition ots_thread_spec (thread : barrier_thread) (ph : nat) (control : thread_control) : Prop :=
  let tl := tile_of thread in
  let td := tid_of thread in
  (ph = 0%nat /\ control = thread_state (collective_thread thread)) \/
  (ph = 1%nat /\ exists penv,
     ots_pro_env plan va vb vc vd (vas tl) (vbs tl) A_raw B_raw rows kact tl td penv /\
     ots_steady_fresh penv /\
     control = ots_pro_next plan penv) \/
  (exists kt, ph = S (S kt) /\ (kt < FULL)%nat /\ exists penv benv,
     ots_pro_env plan va vb vc vd (vas tl) (vbs tl) A_raw B_raw rows kact tl td penv /\
     ((kt < FULL - 2)%nat -> ots_steady_fresh penv) /\
     ots_main_iter_body_env plan va vb vc vd (vas tl) (vbs tl) A_raw B_raw rows kact tl td penv benv kt /\
     control = ots_loop_next plan penv FULL kt benv).

Record ots_frozen_spec (tile ph : nat) (frozen : byte_memory) : Prop := {
  ofs_headers : memory_headers_equal memory frozen;
  ofs_a : forall i, (i < ots_a_words plan)%nat -> word_at frozen (view_allocation va) (Z.of_nat i) (A_bytes i);
  ofs_b : forall i, (i < ots_b_words plan kact)%nat -> word_at frozen (view_allocation vb) (Z.of_nat (ots_b_phys plan i)) (B_bytes i);
  ofs_d : forall i, (i < ots_d_words plan)%nat -> word_at frozen (view_allocation vd) (Z.of_nat i) (D_bytes i);
  ofs_buf : forall kt, ph = S kt -> (kt <= FULL)%nat ->
    ots_buf_ready plan cfg (vas tile) (vbs tile) A_raw B_raw kact tile kt frozen
}.

Lemma ots_frozen_a : forall thread ph frozen,
  ots_pool_thread thread -> ots_frozen_spec (tile_of thread) ph frozen ->
  ots_a_ready plan cfg (owner thread) va da ba ea A_bytes frozen.
Proof.
  intros thread ph frozen Pool Frozen; destruct (opt_a _ Pool) as [V _].
  split; [exact (view_at_headers _ _ _ _ _ _ _ _ _ _ V (ofs_headers _ _ _ Frozen)) | exact (ofs_a _ _ _ Frozen)].
Qed.

Lemma ots_frozen_b : forall thread ph frozen,
  ots_pool_thread thread -> ots_frozen_spec (tile_of thread) ph frozen ->
  ots_b_ready plan cfg (owner thread) vb db bb eb B_bytes kact frozen.
Proof.
  intros thread ph frozen Pool Frozen; destruct (opt_b _ Pool) as [V _].
  split; [exact (view_at_headers _ _ _ _ _ _ _ _ _ _ V (ofs_headers _ _ _ Frozen)) | exact (ofs_b _ _ _ Frozen)].
Qed.

Lemma ots_frozen_c : forall thread ph frozen,
  ots_pool_thread thread -> ots_frozen_spec (tile_of thread) ph frozen ->
  ots_c_ready cfg (owner thread) vc dc bc ec frozen.
Proof.
  intros thread ph frozen Pool Frozen.
  exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (opt_c _ Pool) (ofs_headers _ _ _ Frozen)).
Qed.

Lemma ots_frozen_d : forall thread ph frozen,
  ots_pool_thread thread -> ots_frozen_spec (tile_of thread) ph frozen ->
  ots_d_ready plan cfg (owner thread) vd dd bd ed D_bytes frozen.
Proof.
  intros thread ph frozen Pool Frozen; pose proof (opt_d _ Pool) as Hd; unfold ots_d_ready in Hd |- *.
  destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|exact I].
  destruct Hd as [V [Le _]]; split; [exact (view_at_headers _ _ _ _ _ _ _ _ _ _ V (ofs_headers _ _ _ Frozen)) | split; [exact Le|]].
  intros i Hi; apply (ofs_d _ _ _ Frozen); unfold ots_d_words; rewrite On; exact Hi.
Qed.

Lemma ots_frozen_scratch : forall thread ph frozen,
  ots_pool_thread thread -> ots_frozen_spec (tile_of thread) ph frozen ->
  ots_scratch_ready plan cfg (owner thread) (vas (tile_of thread)) (vbs (tile_of thread))
    (das (tile_of thread)) (dbs (tile_of thread)) (bas (tile_of thread)) (bbs (tile_of thread)) frozen.
Proof.
  intros thread ph frozen Pool Frozen; destruct (opt_scratch _ Pool) as [Ra [Wa [Rb Wb]]].
  pose proof (ofs_headers _ _ _ Frozen) as Hhd.
  repeat split; eapply view_at_headers; eassumption.
Qed.

Definition ots_barrier_stop (ph : nat) (stop next : thread_control) : Prop :=
  exists expected types operation following env continuation,
    stop = ThreadRunning expected types (RegionDo (BarrierInstruction operation []) following) env continuation /\
    barrier_declaration_check operation = true /\
    next = ThreadRunning expected types following env continuation /\
    barrier_site operation = ots_site kact t 0%N ph /\
    active_loop_indices continuation = ots_loops 0%N ph.

Theorem ots_thread_phase : forall index thread ph control frozen,
  nth_error threads index = Some thread -> (ph <= S FULL)%nat ->
  ots_thread_spec thread ph control -> ots_frozen_spec (tile_of thread) ph frozen ->
  exists steps stop final_memory,
    phase_run Index64 cfg (context thread) control frozen steps stop final_memory /\
    at_stop stop = true /\ (length steps <= ots_phase_fuel t)%nat /\
    run_events steps = ots_thread_events thread ph /\
    ((ph < S FULL)%nat -> exists next, ots_barrier_stop ph stop next /\ ots_thread_spec thread (S ph) next) /\
    (ph = S FULL -> stop = ThreadFinished).
Proof.
  intros index thread ph control frozen Found Hph Hspec Hfr.
  pose proof (pool_threads index thread Found) as Pool.
  set (tl := tile_of thread) in *; set (td := tid_of thread) in *.
  pose proof (opt_tile_lt _ Pool) as Htl; pose proof (opt_tid_lt _ Pool) as Htd.
  pose proof (ots_frozen_a thread ph frozen Pool Hfr) as Ha.
  pose proof (ots_frozen_b thread ph frozen Pool Hfr) as Hb.
  pose proof (ots_frozen_c thread ph frozen Pool Hfr) as Hc.
  pose proof (ots_frozen_scratch thread ph frozen Pool Hfr) as Hsc.
  destruct Hspec as [[-> ->] | [[-> [penv [Hpro [Hfresh ->]]]] | [kt [-> [Hkt [penv [benv [Hpro [Hfresh [Hbody ->]]]]]]]]]].
  - destruct (opt_seed _ Pool) as [env0 [Hst [Hseed _]]]; rewrite Hst.
    destruct (ots_phase0_run plan limit cfg limits (launch thread) (opt_checked _ Pool) width tl td rows kact
      (opt_tid _ Pool) (opt_tile _ Pool) Hvalid Hprint Hops Hnl_bd Htl Htd Hrows_le Hkact_le
      HM_bd HN_bd HP_bd Hgrid_bd va vb vc vd (vas tl) (vbs tl) da db (das tl) (dbs tl)
      ba bb (bas tl) (bbs tl) ea eb ec Hea Heb Hec (Has_neq_a tl Htl) (Has_neq_b tl Htl)
      (Hbs_neq_a tl Htl) (Hbs_neq_b tl Htl) A_bytes B_bytes env0 frozen Hseed Ha Hb Hsc)
      as [steps [fmem [penv [Hrun [Hev [Hlen [_ [Hpro Hfresh]]]]]]]].
    exists steps, (ots_pro_stop plan penv), fmem; repeat split; try assumption; try reflexivity.
    + unfold ots_phase_fuel; fold t in Hlen; lia.
    + intros _; exists (ots_pro_next plan penv); split.
      * do 6 eexists; repeat split; reflexivity.
      * right; left; split; [reflexivity | exists penv; split; [exact Hpro | split; [exact Hfresh | reflexivity]]].
    + intros H; lia.
  - destruct (Nat.eq_dec FULL 0%nat) as [Hzero | Hpos].
    + destruct (ots_phase_final_empty plan limit cfg limits (launch thread) (opt_checked _ Pool) tl td rows kact
        Hvalid Hprint Hops Harith Hnl_bd Htl Htd Hrows_le Hkact_le
        HM_bd HN_bd HP_bd Hgrid_bd va vb vc vd (vas tl) (vbs tl) dc dd (das tl) (dbs tl)
        bc bd (bas tl) (bbs tl) ec Hec (Has_neq_a tl Htl) (Has_neq_b tl Htl)
        (Hbs_neq_a tl Htl) (Hbs_neq_b tl Htl) A_bytes B_bytes D_bytes ed Hd_neq_c penv frozen Hzero Hpro Hfresh Hc (ots_frozen_d thread _ frozen Pool Hfr) Hsc
        (ofs_buf _ _ _ Hfr 0%nat eq_refl ltac:(lia)))
        as [steps [fmem [Hrun [Hev [Hlen _]]]]].
      exists steps, ThreadFinished, fmem; repeat split; try assumption; try reflexivity.
      * unfold ots_phase_fuel; fold t in Hlen; lia.
      * unfold ots_thread_events; fold FULL; rewrite Hzero; exact Hev.
      * intros H; lia.
    + destruct (ots_phase_main_first plan limit cfg limits (launch thread) (opt_checked _ Pool) tl td rows kact
        Hvalid Hprint Hops Harith Hnl_bd Htl Htd Hrows_le Hkact_le
        HM_bd HN_bd HP_bd va vb vc vd (vas tl) (vbs tl) da db (das tl) (dbs tl)
        ba bb (bas tl) (bbs tl) ea eb ec Hea Heb Hec (Has_neq_a tl Htl) (Has_neq_b tl Htl)
        (Hbs_neq_a tl Htl) (Hbs_neq_b tl Htl) A_bytes B_bytes D_bytes penv frozen (Has_neq_bs tl Htl) ltac:(fold t BK FULL; lia) Hpro Hfresh Ha Hb Hsc
        (ofs_buf _ _ _ Hfr 0%nat eq_refl ltac:(lia)))
        as [steps [penv' [benv' [fmem [Hrun [Hev [Hlen [_ [Hpro' [Hfresh' Hbody']]]]]]]]]].
      exists steps, (ots_loop_stop plan penv' FULL 0 benv'), fmem; repeat split; try assumption; try reflexivity.
      * unfold ots_phase_fuel; fold t in Hlen; lia.
      * unfold ots_thread_events; fold FULL; destruct (Nat.ltb_spec 0 FULL); [exact Hev | lia].
      * intros _; exists (ots_loop_next plan penv' FULL 0 benv'); split.
        -- do 6 eexists; repeat split; try reflexivity; apply ots_main_cont_loops.
        -- right; right; exists 0%nat; split; [reflexivity | split; [lia | exists penv', benv'; split; [exact Hpro' | split; [exact Hfresh' | split; [exact Hbody' | reflexivity]]]]].
      * intros H; lia.
  - destruct (Nat.eq_dec (S kt) FULL) as [Hlast | Hmore].
    + destruct (ots_phase_final_after plan limit cfg limits (launch thread) (opt_checked _ Pool) tl td rows kact
        Hvalid Hprint Hops Harith Hnl_bd Htl Htd Hrows_le Hkact_le
        HM_bd HN_bd HP_bd Hgrid_bd va vb vc vd (vas tl) (vbs tl) dc dd (das tl) (dbs tl)
        bc bd (bas tl) (bbs tl) ec Hec (Has_neq_a tl Htl) (Has_neq_b tl Htl)
        (Hbs_neq_a tl Htl) (Hbs_neq_b tl Htl) A_bytes B_bytes D_bytes ed Hd_neq_c penv benv kt frozen Hlast Hpro Hbody Hc (ots_frozen_d thread _ frozen Pool Hfr) Hsc
        (ltac:(fold t BK FULL; rewrite <- Hlast; exact (ofs_buf _ _ _ Hfr (S kt) eq_refl ltac:(lia)))))
        as [steps [fmem [Hrun [Hev [Hlen _]]]]].
      exists steps, ThreadFinished, fmem; repeat split; try assumption; try reflexivity.
      * unfold ots_phase_fuel; fold t in Hlen; lia.
      * unfold ots_thread_events; fold FULL; destruct (Nat.ltb_spec (S kt) FULL); [lia | exact Hev].
      * intros H; lia.
    + destruct (ots_phase_main_next plan limit cfg limits (launch thread) (opt_checked _ Pool) tl td rows kact
        Hvalid Hprint Hops Harith Hnl_bd Htl Htd Hrows_le Hkact_le
        HM_bd HN_bd HP_bd va vb vc vd (vas tl) (vbs tl) da db (das tl) (dbs tl)
        ba bb (bas tl) (bbs tl) ea eb ec Hea Heb Hec (Has_neq_a tl Htl) (Has_neq_b tl Htl)
        (Hbs_neq_a tl Htl) (Hbs_neq_b tl Htl) A_bytes B_bytes D_bytes penv benv kt frozen (Has_neq_bs tl Htl) ltac:(fold t BK FULL; lia) Hpro Hfresh Hbody Ha Hb Hsc
        (ofs_buf _ _ _ Hfr (S kt) eq_refl ltac:(lia)))
        as [steps [penv' [benv' [fmem [Hrun [Hev [Hlen [_ [Hpro' [Hfresh' Hbody']]]]]]]]]].
      exists steps, (ots_loop_stop plan penv' FULL (S kt) benv'), fmem; repeat split; try assumption; try reflexivity.
      * unfold ots_phase_fuel; fold t in Hlen; lia.
      * unfold ots_thread_events; fold FULL; destruct (Nat.ltb_spec (S kt) FULL); [exact Hev | lia].
      * intros _; exists (ots_loop_next plan penv' FULL (S kt) benv'); split.
        -- do 6 eexists; repeat split; try reflexivity; apply ots_main_cont_loops.
        -- right; right; exists (S kt); split; [reflexivity | split; [lia | exists penv', benv'; split; [exact Hpro' | split; [exact Hfresh' | split; [exact Hbody' | reflexivity]]]]].
      * intros H; lia.
Qed.

(** ** 2. Built-plan phase induction *)

Local Notation fuel := (ots_phase_fuel t).
Local Notation pl := (ots_plan_of plan settings threads memory kact).

Lemma ots_block_eq_iff : forall thread tile,
  ots_pool_thread thread ->
  (block_of_thread thread =? Z.to_N (Z.of_nat tile))%N = Nat.eqb (tile_of thread) tile.
Proof.
  intros thread tile Pool; rewrite (opt_block_id _ Pool).
  destruct (N.eqb_spec (Z.to_N (Z.of_nat (tile_of thread))) (Z.to_N (Z.of_nat tile)));
    destruct (Nat.eqb_spec (tile_of thread) tile); try reflexivity; lia.
Qed.

Lemma ots_built_induction : forall ph, (ph <= S FULL)%nat ->
  (forall index thread, nth_error threads index = Some thread ->
     ots_thread_spec thread ph (built_start settings threads memory fuel index ph)) /\
  (forall tile, (tile < gt_grid s t)%nat ->
     ots_frozen_spec tile ph (built_frozen settings threads memory fuel (Z.to_N (Z.of_nat tile)) ph)).
Proof.
  induction ph as [|ph IH]; intros Hph.
  - split.
    + intros index thread Found; left; split; [reflexivity|].
      unfold built_start; cbn [built fst]; unfold initial_at, thread_at; rewrite Found; reflexivity.
    + intros tile Htile; constructor.
      * intros id; reflexivity.
      * intros i Hi; destruct (pool_cover tile 0%nat Htile ltac:(pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as G; pose proof (osg_threads_lo _ _ G); lia))
          as [idx [th [Found _]]].
        exact (proj2 (opt_a _ (pool_threads idx th Found)) i Hi).
      * intros i Hi; destruct (pool_cover tile 0%nat Htile ltac:(pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as G; pose proof (osg_threads_lo _ _ G); lia))
          as [idx [th [Found _]]].
        exact (proj2 (opt_b _ (pool_threads idx th Found)) i Hi).
      * intros i Hi; destruct (pool_cover tile 0%nat Htile ltac:(pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as G; pose proof (osg_threads_lo _ _ G); lia))
          as [idx [th [Found _]]].
        pose proof (opt_d _ (pool_threads idx th Found)) as Hd; unfold ots_d_ready in Hd; unfold ots_d_words in Hi.
        destruct (ots_ep_on plan) as [[ep cs]|]; [exact (proj2 (proj2 Hd) i Hi) | lia].
      * intros kt Heq; discriminate.
  - destruct (IH ltac:(lia)) as [Hts Hfs].
    assert (Hrun_all : forall index thread, nth_error threads index = Some thread ->
      exists steps stop fmem next,
        run_result settings threads fuel (fst (built settings threads memory fuel ph))
          (snd (built settings threads memory fuel ph)) index = Some (steps, stop, fmem) /\
        run_events steps = ots_thread_events thread ph /\
        ots_barrier_stop ph stop next /\
        ots_thread_spec thread (S ph) next).
    { intros index thread Found; pose proof (pool_threads index thread Found) as Pool.
      destruct (ots_thread_phase index thread ph _ _ Found ltac:(lia) (Hts index thread Found)
        (Hfs (tile_of thread) (opt_tile_lt _ Pool))) as [steps [stop [fmem [Hrun [Hstop [Hlen [Hev [Hbar _]]]]]]]].
      destruct (Hbar ltac:(lia)) as [next [Hbs Hns]].
      exists steps, stop, fmem, next; repeat split; try assumption.
      unfold run_result; rewrite (context_at_found settings threads index thread Found),
        (block_at_found threads index thread Found), (opt_block_id _ Pool), width.
      exact (run_to_stop_complete _ _ _ _ _ _ _ _ _ Hrun Hstop Hlen). }
    split.
    + intros index thread Found; rewrite built_start_succ.
      destruct (Hrun_all index thread Found) as [steps [stop [fmem [next [Hres [_ [Hbs Hns]]]]]]].
      unfold built_stop; rewrite Hres; cbn [result_stop].
      destruct Hbs as [exp [tys [op [foll [env [cont [-> [_ [-> _]]]]]]]]]; exact Hns.
    + intros tile Htile; pose proof (Hfs tile Htile) as Hfr_prev.
      assert (Hbf : built_frozen settings threads memory fuel (Z.to_N (Z.of_nat tile)) (S ph) =
        apply_writes (built_frozen settings threads memory fuel (Z.to_N (Z.of_nat tile)) ph)
          (pool_events (fun idx th => if Nat.eqb (tile_of th) tile then ots_thread_events th ph else []) 0 threads)).
      { unfold built_frozen; cbn [built]; destruct (built settings threads memory fuel ph) as [st fr] eqn:Eb; cbn [snd].
        f_equal; unfold built_events; apply pool_events_ext; intros idx th Found; cbn [Nat.add].
        rewrite (ots_block_eq_iff th tile (pool_threads idx th Found)).
        destruct (Nat.eqb (tile_of th) tile); [|reflexivity].
        destruct (Hrun_all idx th Found) as [steps [stop [fmem [next [Hres [Hev _]]]]]].
        cbn [fst snd] in Hres; rewrite Hres; exact Hev. }
      rewrite Hbf.
      set (evs := pool_events (fun idx th => if Nat.eqb (tile_of th) tile then ots_thread_events th ph else []) 0 threads).
      assert (Hno_other : forall id offset, id <> view_allocation (vas tile) -> id <> view_allocation (vbs tile) ->
        cell_writes id offset evs = []).
      { intros id offset Hna Hnb; unfold evs; rewrite pool_events_cell_writes; apply pool_events_nil.
        intros idx th Found; cbn [Nat.add]; destruct (Nat.eqb_spec (tile_of th) tile) as [Ht | _]; [|reflexivity].
        pose proof (pool_threads idx th Found) as Pool; rewrite <- Ht in Hna, Hnb.
        destruct ph as [|kt]; unfold ots_thread_events; fold FULL.
        - eapply ots_phase0_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)].
        - destruct (Nat.ltb_spec kt FULL); [|lia].
          eapply ots_main_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)]. }
      constructor.
      * intros id; rewrite (ofs_headers _ _ _ Hfr_prev id); apply apply_writes_headers.
      * intros i Hi; apply word_untouched; [intros b _; apply Hno_other; apply not_eq_sym; auto | exact (ofs_a _ _ _ Hfr_prev i Hi)].
      * intros i Hi; apply word_untouched; [intros b _; apply Hno_other; apply not_eq_sym; auto | exact (ofs_b _ _ _ Hfr_prev i Hi)].
      * intros i Hi; pose proof (ots_d_words_on plan i Hi) as Hon; apply word_untouched;
          [intros b _; apply Hno_other; apply not_eq_sym; [apply Has_neq_d | apply Hbs_neq_d]; assumption | exact (ofs_d _ _ _ Hfr_prev i Hi)].
      * intros kt Heq Hkt; injection Heq as ->; split.
        -- intros k rho Hk Hrho.
           destruct (ots_a_shared_cover s t limit k rho Hvalid Hprint Hk Hrho) as [otid [oq [Hotid [Hoq [Hak [Har _]]]]]].
           destruct (pool_cover tile otid Htile Hotid) as [oidx [oth [Ofound [Otile Otid]]]].
           pose proof (pool_threads oidx oth Ofound) as Opool.
           assert (Hpres : built_frozen settings threads memory fuel (Z.to_N (Z.of_nat tile)) kt (view_allocation (vas tile)) <> None).
           { intros Hnone; apply (proj1 (Hscratch_present tile Htile)).
             pose proof (ofs_headers _ _ _ Hfr_prev (view_allocation (vas tile))) as H1; rewrite Hnone in H1.
             destruct (memory (view_allocation (vas tile))); [discriminate | reflexivity]. }
           eapply word_written; [exact Hpres | apply (proj1 (store_bytes_shape _ _)) | apply (proj2 (store_bytes_shape _ _)) |].
           intros b Hb; unfold evs; rewrite pool_events_cell_writes.
           rewrite (pool_events_single _ 0 threads oidx oth Ofound).
           ++ cbn [Nat.add]; rewrite Otile, Nat.eqb_refl.
              destruct kt as [|kt']; unfold ots_thread_events; fold FULL.
              ** erewrite ots_phase0_cell_writes; try eassumption; [| exact (opt_tile_lt _ Opool) | exact (opt_tid_lt _ Opool)].
                 rewrite Otile, Otid; eapply ots_store_writes_as_hit; try eassumption; [exact (Has_neq_bs tile Htile) | lia].
              ** destruct (Nat.ltb_spec kt' FULL); [|lia].
                 erewrite ots_main_cell_writes; try eassumption; [| exact (opt_tile_lt _ Opool) | exact (opt_tid_lt _ Opool)].
                 rewrite Otile, Otid; eapply ots_store_writes_as_hit; try eassumption; [exact (Has_neq_bs tile Htile) | lia].
           ++ intros idx' th' Found' Hneq; cbn [Nat.add]; destruct (Nat.eqb_spec (tile_of th') tile) as [Ht' | _]; [|reflexivity].
              pose proof (pool_threads idx' th' Found') as Pool'.
              assert (Htid_neq : tid_of th' <> otid).
              { intros E; apply Hneq; exact (pool_unique idx' oidx th' oth Found' Ofound ltac:(lia) ltac:(lia)). }
              destruct kt as [|kt']; unfold ots_thread_events; fold FULL.
              ** erewrite ots_phase0_cell_writes; try eassumption; [| exact (opt_tile_lt _ Pool') | exact (opt_tid_lt _ Pool')].
                 rewrite Ht'; eapply ots_store_writes_as_miss; try eassumption; [exact (opt_tid_lt _ Pool') | exact (Has_neq_bs tile Htile) | lia].
              ** destruct (Nat.ltb_spec kt' FULL); [|lia].
                 erewrite ots_main_cell_writes; try eassumption; [| exact (opt_tile_lt _ Pool') | exact (opt_tid_lt _ Pool')].
                 rewrite Ht'; eapply ots_store_writes_as_miss; try eassumption; [exact (opt_tid_lt _ Pool') | exact (Has_neq_bs tile Htile) | lia].
        -- intros k gam Hk Hgam.
           destruct (ots_b_shared_cover BT s t limit k gam Hvalid Hprint Hbt_ok Hk Hgam) as [otid [oj [Hotid [Hoj [Hbk [Hbc _]]]]]].
           destruct (pool_cover tile otid Htile Hotid) as [oidx [oth [Ofound [Otile Otid]]]].
           pose proof (pool_threads oidx oth Ofound) as Opool.
           assert (Hpres : built_frozen settings threads memory fuel (Z.to_N (Z.of_nat tile)) kt (view_allocation (vbs tile)) <> None).
           { intros Hnone; apply (proj2 (Hscratch_present tile Htile)).
             pose proof (ofs_headers _ _ _ Hfr_prev (view_allocation (vbs tile))) as H1; rewrite Hnone in H1.
             destruct (memory (view_allocation (vbs tile))); [discriminate | reflexivity]. }
           eapply word_written; [exact Hpres | apply (proj1 (store_bytes_shape _ _)) | apply (proj2 (store_bytes_shape _ _)) |].
           intros b Hb; unfold evs; rewrite pool_events_cell_writes.
           rewrite (pool_events_single _ 0 threads oidx oth Ofound).
           ++ cbn [Nat.add]; rewrite Otile, Nat.eqb_refl.
              destruct kt as [|kt']; unfold ots_thread_events; fold FULL.
              ** erewrite ots_phase0_cell_writes; try eassumption; [| exact (opt_tile_lt _ Opool) | exact (opt_tid_lt _ Opool)].
                 rewrite Otile, Otid; eapply ots_store_writes_bs_hit; try eassumption; [exact (Has_neq_bs tile Htile) | lia].
              ** destruct (Nat.ltb_spec kt' FULL); [|lia].
                 erewrite ots_main_cell_writes; try eassumption; [| exact (opt_tile_lt _ Opool) | exact (opt_tid_lt _ Opool)].
                 rewrite Otile, Otid; eapply ots_store_writes_bs_hit; try eassumption; [exact (Has_neq_bs tile Htile) | lia].
           ++ intros idx' th' Found' Hneq; cbn [Nat.add]; destruct (Nat.eqb_spec (tile_of th') tile) as [Ht' | _]; [|reflexivity].
              pose proof (pool_threads idx' th' Found') as Pool'.
              assert (Htid_neq : tid_of th' <> otid).
              { intros E; apply Hneq; exact (pool_unique idx' oidx th' oth Found' Ofound ltac:(lia) ltac:(lia)). }
              destruct kt as [|kt']; unfold ots_thread_events; fold FULL.
              ** erewrite ots_phase0_cell_writes; try eassumption; [| exact (opt_tile_lt _ Pool') | exact (opt_tid_lt _ Pool')].
                 rewrite Ht'; eapply ots_store_writes_bs_miss; try eassumption; [exact (opt_tid_lt _ Pool') | exact (Has_neq_bs tile Htile) | lia].
              ** destruct (Nat.ltb_spec kt' FULL); [|lia].
                 erewrite ots_main_cell_writes; try eassumption; [| exact (opt_tile_lt _ Pool') | exact (opt_tid_lt _ Pool')].
                 rewrite Ht'; eapply ots_store_writes_bs_miss; try eassumption; [exact (opt_tid_lt _ Pool') | exact (Has_neq_bs tile Htile) | lia].
Qed.

Lemma ots_built_complete : forall index thread ph,
  nth_error threads index = Some thread -> (ph <= S FULL)%nat ->
  exists steps stop fmem,
    run_result settings threads fuel (fst (built settings threads memory fuel ph))
      (snd (built settings threads memory fuel ph)) index = Some (steps, stop, fmem) /\
    run_events steps = ots_thread_events thread ph /\
    ((ph < S FULL)%nat -> exists next, ots_barrier_stop ph stop next) /\
    (ph = S FULL -> stop = ThreadFinished).
Proof.
  intros index thread ph Found Hph; pose proof (pool_threads index thread Found) as Pool.
  destruct (ots_built_induction ph Hph) as [Hts Hfs].
  destruct (ots_thread_phase index thread ph _ _ Found Hph (Hts index thread Found)
    (Hfs (tile_of thread) (opt_tile_lt _ Pool))) as [steps [stop [fmem [Hrun [Hstop [Hlen [Hev [Hbar Hfin]]]]]]]].
  exists steps, stop, fmem; repeat split; try assumption.
  - unfold run_result; rewrite (context_at_found settings threads index thread Found),
      (block_at_found threads index thread Found), (opt_block_id _ Pool), width.
    exact (run_to_stop_complete _ _ _ _ _ _ _ _ _ Hrun Hstop Hlen).
  - intros Hlt; destruct (Hbar Hlt) as [next [Hbs _]]; exists next; exact Hbs.
Qed.

Lemma ots_plan_steps_events : forall index thread ph,
  nth_error threads index = Some thread -> (ph <= S FULL)%nat ->
  run_events (plan_steps pl index ph) = ots_thread_events thread ph.
Proof.
  intros index thread ph Found Hph.
  destruct (ots_built_complete index thread ph Found Hph) as [steps [stop [fmem [Hres [Hev _]]]]].
  unfold pl, ots_plan_of, built_plan; cbn [plan_steps]; unfold built_steps; fold t; rewrite Hres; exact Hev.
Qed.

(** ** 3. Local and cross-block conflict freedom *)

Lemma ots_thread_event_classify : forall thread ph e,
  ots_pool_thread thread -> (ph <= S FULL)%nat ->
  In e (ots_thread_events thread ph) ->
  (exists pos, (pos < ots_a_words plan)%nat /\ e = ots_read_a_ev cfg (context thread) va da ba A_bytes pos) \/
  (exists pos, (pos < ots_b_words plan kact)%nat /\ e = ots_read_b_ev plan cfg (context thread) vb db bb B_bytes pos) \/
  (exists kt k rho, ph = S kt /\ (kt <= FULL)%nat /\ (k < BK)%nat /\ (rho < BM)%nat /\
    e = ots_read_as_ev cfg (context thread) (vas (tile_of thread)) (das (tile_of thread)) (bas (tile_of thread))
          ((kt mod 2) * (BK * AP) + k * AP + rho) (gt_stage_a s t A_raw kact (tile_of thread) kt k rho)) \/
  (exists kt k gam, ph = S kt /\ (kt <= FULL)%nat /\ (k < BK)%nat /\ (gam < BN)%nat /\
    e = ots_read_bs_ev cfg (context thread) (vbs (tile_of thread)) (dbs (tile_of thread)) (bbs (tile_of thread))
          ((kt mod 2) * (BK * BP) + k * BP + gam) (gt_stage_b s t B_raw kact (tile_of thread) kt k gam)) \/
  (exists buf kt q, (ph = 0%nat /\ buf = 0%nat /\ kt = 0%nat \/ (exists kt', ph = S kt' /\ (kt' < FULL)%nat /\ buf = ((S kt') mod 2)%nat /\ kt = S kt')) /\
    (q < ACOUNT)%nat /\
    e = ots_write_as_ev cfg (context thread) (vas (tile_of thread)) (das (tile_of thread)) (bas (tile_of thread))
          (buf * (BK * AP) + OtsStaging.ots_a_shared t (tid_of thread) q)
          (gt_stage_a s t A_raw kact (tile_of thread) kt (OtsStaging.ots_a_k t (tid_of thread) q) (OtsStaging.ots_a_row t (tid_of thread) q))) \/
  (exists buf kt j, (ph = 0%nat /\ buf = 0%nat /\ kt = 0%nat \/ (exists kt', ph = S kt' /\ (kt' < FULL)%nat /\ buf = ((S kt') mod 2)%nat /\ kt = S kt')) /\
    (j < BCOUNT)%nat /\
    e = ots_write_bs_ev cfg (context thread) (vbs (tile_of thread)) (dbs (tile_of thread)) (bbs (tile_of thread))
          (buf * (BK * BP) + OtsStaging.ots_b_shared BT t (tid_of thread) j)
          (gt_stage_b s t B_raw kact (tile_of thread) kt (OtsStaging.ots_b_k BT t (tid_of thread) j) (OtsStaging.ots_b_col BT t (tid_of thread) j))) \/
  (exists i j, ph = S FULL /\ (i < TM)%nat /\ (j < TN)%nat /\
    let r := (gt_row_base s t (tile_of thread) + gt_local_row t (tid_of thread) i)%nat in
    let c := (gt_col_base s t (tile_of thread) + gt_local_col t (tid_of thread) j)%nat in
    (gt_row0 s t (tile_of thread) <= r)%nat /\ (r < rows)%nat /\ (gt_col0 s t (tile_of thread) <= c)%nat /\ (c < N)%nat /\
    e = ots_write_c_ev cfg (context thread) vc dc bc (r * N + c)
          (ots_ep_out plan cfg D_bytes r (gt_tile_value s t A_raw B_raw kact (tile_of thread) (gt_local_row t (tid_of thread) i) (gt_local_col t (tid_of thread) j)))) \/
  (exists pos, ph = S FULL /\ (pos < ots_d_words plan)%nat /\ e = ots_read_d_ev cfg (context thread) vd dd bd D_bytes pos).
Proof.
  intros thread ph e Pool Hph Hin.
  pose proof (opt_tile_lt _ Pool) as Htl; pose proof (opt_tid_lt _ Pool) as Htd.
  destruct ph as [|kt]; unfold ots_thread_events in Hin; fold FULL in Hin.
  - unfold ots_phase0_events in Hin; apply in_app_or in Hin as [H1 | H2].
    + apply in_flat_map in H1 as [q [Hq H1]]; apply in_seq in Hq; unfold ots_pro0_item_events in H1; apply in_app_or in H1 as [Hf | Hs].
      * eapply ots_fetch_item_member in Hf; try eassumption; [destruct Hf as [Ha | Hb]; [left | right; left]; assumption | fold t NL in Hq |- *; lia].
      * eapply ots_store_item_member in Hs; try eassumption; [| fold t NL in Hq |- *; lia].
        destruct Hs as [[Hqa He] | [Hqb He]].
        -- right; right; right; right; left; exists 0%nat, 0%nat, q; split; [left; auto | split; [exact Hqa | exact He]].
        -- right; right; right; right; right; left; exists 0%nat, 0%nat, (q - ACOUNT)%nat; split; [left; auto | split; [fold t ACOUNT NL in Hqb; unfold NL, ots_nl, ACOUNT, BCOUNT in *; lia | exact He]].
    + apply in_flat_map in H2 as [q [Hq H2]]; apply in_seq in Hq.
      eapply ots_fetch_item_member in H2; try eassumption; [destruct H2 as [Ha | Hb]; [left | right; left]; assumption | fold t NL in Hq |- *; lia].
  - destruct (Nat.ltb_spec kt FULL) as [Hkt | Hkt].
    + unfold ots_main_events in Hin; cbv zeta in Hin; apply ots_in_either in Hin; apply in_app_or in Hin as [H1 | H23].
      * apply in_flat_map in H1 as [k [Hk H1]]; apply in_seq in Hk.
        eapply ots_k_read_member in H1; try eassumption; [| fold t BK in Hk |- *; lia].
        destruct H1 as [[rho [Hr He]] | [gam [Hg He]]].
        -- right; right; left; exists kt, k, rho; repeat split; try assumption; try (fold t BK in Hk |- *; lia).
        -- right; right; right; left; exists kt, k, gam; repeat split; try assumption; try (fold t BK in Hk |- *; lia).
      * apply in_app_or in H23 as [H2 | H3].
        -- apply in_flat_map in H2 as [q [Hq H2]]; apply in_seq in Hq.
           eapply ots_store_item_member in H2; try eassumption; [| fold t NL in Hq |- *; lia].
           destruct H2 as [[Hqa He] | [Hqb He]].
           ++ right; right; right; right; left; exists ((S kt) mod 2)%nat, (S kt), q; split; [right; exists kt; repeat split; lia | split; [exact Hqa | exact He]].
           ++ right; right; right; right; right; left; exists ((S kt) mod 2)%nat, (S kt), (q - ACOUNT)%nat; split; [right; exists kt; repeat split; lia | split; [fold t ACOUNT NL in Hqb; unfold NL, ots_nl, ACOUNT, BCOUNT in *; lia | exact He]].
        -- apply in_flat_map in H3 as [q [Hq H3]]; apply in_seq in Hq.
           eapply ots_fetch_item_member in H3; try eassumption; [destruct H3 as [Ha | Hb]; [left | right; left]; assumption | fold t NL in Hq |- *; lia].
    + assert (Heq : kt = FULL) by lia; subst kt; unfold ots_final_events in Hin; apply in_app_or in Hin as [Ht | He].
      * unfold ots_tail_events in Ht; apply in_flat_map in Ht as [k [Hk Ht]]; apply in_seq in Hk.
        pose proof (Nat.mod_upper_bound kact BK ltac:(pose proof (gg_bk s t (gt_validb_geometry s t Hvalid)); lia)).
        eapply ots_k_read_member in Ht; try eassumption; [| fold t BK in Hk |- *; lia].
        destruct Ht as [[rho [Hr He']] | [gam [Hg He']]].
        -- right; right; left; exists FULL, k, rho; repeat split; try assumption; try (fold t BK in Hk |- *; lia).
        -- right; right; right; left; exists FULL, k, gam; repeat split; try assumption; try (fold t BK in Hk |- *; lia).
      * eapply ots_epilogue_member in He; try eassumption.
        destruct He as [[pos [Hpos He]] | [i [j [Hi [Hj Hrest]]]]].
        -- right; right; right; right; right; right; right; exists pos; repeat split; assumption.
        -- cbv zeta in Hrest; destruct Hrest as [H1 [H2 [H3 [H4 H5]]]].
           right; right; right; right; right; right; left; exists i, j; cbv zeta; repeat split; try reflexivity; assumption.
Qed.

Lemma ots_local_no_conflict : forall first second left right ph a b,
  first <> second ->
  nth_error threads first = Some left -> nth_error threads second = Some right ->
  block_of_thread left = block_of_thread right -> (ph <= S FULL)%nat ->
  In a (ots_thread_events left ph) -> In b (ots_thread_events right ph) -> ~ byte_conflict a b.
Proof.
  intros first second left right ph a b Hneq Hf Hs Hblk Hph Ha Hb.
  pose proof (pool_threads first left Hf) as Pl; pose proof (pool_threads second right Hs) as Pr.
  assert (Htl : tile_of left = tile_of right).
  { rewrite (opt_block_id _ Pl), (opt_block_id _ Pr) in Hblk; lia. }
  assert (Htd_neq : tid_of left <> tid_of right).
  { intros E; apply Hneq; exact (pool_unique first second left right Hf Hs Htl E). }
  set (tl := tile_of left) in *.
  pose proof (opt_tile_lt _ Pl) as Htl_lt; pose proof (opt_tid_lt _ Pl) as Htd1; pose proof (opt_tid_lt _ Pr) as Htd2.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (Hdas_wg tl Htl_lt) as Hdas; pose proof (Hdbs_wg tl Htl_lt) as Hdbs.
  assert (Hbk_pos : (0 < BK)%nat) by (exact (gg_bk s t G)).
  assert (Hap_pos : (0 < AP)%nat) by (pose proof (gg_bm0 s t G); unfold AP, gt_a_pitch, gt_apad; lia).
  assert (Hbn_pos : (0 < BN)%nat) by (exact (gg_bn0 s t G)).
  assert (Has_sz : gt_a_scratch t = (2 * (BK * AP))%nat) by (unfold gt_a_scratch, BK, AP; lia).
  assert (Hbs_sz : ots_b_scratch BT t = (2 * (BK * BP))%nat) by (rewrite ots_b_scratch_eq; reflexivity).
  pose proof Hbp_range as Hbpr.
  pose proof (ots_thread_event_classify left ph a Pl Hph Ha) as Ca.
  pose proof (ots_thread_event_classify right ph b Pr Hph Hb) as Cb.
  rewrite <- Htl in Cb; fold tl in Ca, Cb.
  destruct Ca as [[p1 [Hp1 ->]] | [[p1 [Hp1 ->]] | [[kt1 [k1 [r1 [Hph1 [_ [Hk1 [Hr1 ->]]]]]]] | [[kt1 [k1 [g1 [Hph1 [_ [Hk1 [Hg1 ->]]]]]]] | [[buf1 [kt1 [q1 [Hcase1 [Hq1 ->]]]]] | [[buf1 [kt1 [j1 [Hcase1 [Hj1 ->]]]]] | [[i1 [j1 [Hph1 [Hi1 [Hj1 [Hr01 [Hr11 [Hc01 [HcN1 ->]]]]]]]]] | [d1 [Hphd1 [Hd1 ->]]]]]]]]]];
  destruct Cb as [[p2 [Hp2 ->]] | [[p2 [Hp2 ->]] | [[kt2 [k2 [r2 [Hph2 [_ [Hk2 [Hr2 ->]]]]]]] | [[kt2 [k2 [g2 [Hph2 [_ [Hk2 [Hg2 ->]]]]]]] | [[buf2 [kt2 [q2 [Hcase2 [Hq2 ->]]]]] | [[buf2 [kt2 [j2 [Hcase2 [Hj2 ->]]]]] | [[i2 [j2 [Hph2 [Hi2 [Hj2 [Hr02 [Hr12 [Hc02 [HcN2 ->]]]]]]]]] | [d2 [Hphd2 [Hd2 ->]]]]]]]]]];
  try (apply ots_no_conflict_reads; reflexivity);
  try (apply ots_no_conflict_domains; unfold ots_read_a_ev, ots_read_b_ev, ots_read_d_ev, ots_read_as_ev, ots_read_bs_ev, ots_write_as_ev, ots_write_bs_ev, ots_write_c_ev, word_event; cbn [event_domain]; rewrite ?Hda_global, ?Hdb_global, ?Hdc_global, ?Hdd_global, ?Hdas, ?Hdbs; discriminate).
  (* Remaining cases: same domain with at least one write *)
  - (* read A vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_a_words plan)) (Z.of_nat (rows * N))).
    + right; exact Ha_c_apart.
    + lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
  - (* read B vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_b_size plan kact)) (Z.of_nat (rows * N))).
    + right; exact Hb_c_apart.
    + pose proof (ots_b_phys_bound plan (proj1 Hops) kact _ Hp1); lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
  - (* read as vs write as *)
    apply ots_no_conflict_word_pos.
    destruct Hcase2 as [[H0 _] | [kt' [Hsk [Hlt [Hbuf _]]]]]; [lia|].
    assert (Hkt : kt' = kt1) by lia; subst kt' buf2.
    destruct (ots_a_bounds s t limit (tid_of right) q2 Hvalid Hprint Htd2 Hq2) as [_ [_ Hsh]].
    assert (Hrho : (k1 * AP + r1 < BK * AP)%nat) by (apply gt_mixed; unfold AP, gt_a_pitch, gt_apad; lia).
    destruct (ots_parity_flip kt1) as [Hpf _].
    destruct (ots_slot_disjoint (BK * AP) (kt1 mod 2) (S kt1 mod 2) (k1 * AP + r1) (OtsStaging.ots_a_shared t (tid_of right) q2) ltac:(apply Nat.mul_pos_pos; assumption) (Nat.mod_upper_bound kt1 2 ltac:(lia)) (Nat.mod_upper_bound (S kt1) 2 ltac:(lia)) Hpf Hrho Hsh); lia.
  - (* read as vs write bs *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (gt_a_scratch t)) (Z.of_nat (ots_b_scratch BT t))).
    + right; exact (Hscratch_apart tl Htl_lt).
    + assert (H1 : (k1 * AP + r1 < BK * AP)%nat) by (apply gt_mixed; unfold AP, gt_a_pitch, gt_apad; lia).
      pose proof (Nat.mod_upper_bound kt1 2 ltac:(lia)); rewrite Has_sz; clear -H1 H; nia.
    + destruct (ots_b_bounds BT s t limit (tid_of right) j2 Hvalid Hprint Hbt_ok Htd2 Hj2) as [_ [_ Hsh]].
      assert (Hb2 : (buf2 < 2)%nat) by (destruct Hcase2 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Hbs_sz; clear -Hsh Hb2; nia.
  - (* read bs vs write as *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_b_scratch BT t)) (Z.of_nat (gt_a_scratch t))).
    + right; destruct (Hscratch_apart tl Htl_lt); [right | left]; assumption.
    + assert (H1 : (k1 * BP + g1 < BK * BP)%nat) by (apply gt_mixed; lia).
      pose proof (Nat.mod_upper_bound kt1 2 ltac:(lia)); rewrite Hbs_sz; clear -H1 H; nia.
    + destruct (ots_a_bounds s t limit (tid_of right) q2 Hvalid Hprint Htd2 Hq2) as [_ [_ Hsh]].
      assert (Hb2 : (buf2 < 2)%nat) by (destruct Hcase2 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Has_sz; clear -Hsh Hb2; nia.
  - (* read bs vs write bs *)
    apply ots_no_conflict_word_pos.
    destruct Hcase2 as [[H0 _] | [kt' [Hsk [Hlt [Hbuf _]]]]]; [lia|].
    assert (Hkt : kt' = kt1) by lia; subst kt' buf2.
    destruct (ots_b_bounds BT s t limit (tid_of right) j2 Hvalid Hprint Hbt_ok Htd2 Hj2) as [_ [_ Hsh]].
    assert (Hgam : (k1 * BP + g1 < BK * BP)%nat) by (apply gt_mixed; lia).
    destruct (ots_parity_flip kt1) as [Hpf _].
    destruct (ots_slot_disjoint (BK * BP) (kt1 mod 2) (S kt1 mod 2) (k1 * BP + g1) (OtsStaging.ots_b_shared BT t (tid_of right) j2) ltac:(apply Nat.mul_pos_pos; lia) (Nat.mod_upper_bound kt1 2 ltac:(lia)) (Nat.mod_upper_bound (S kt1) 2 ltac:(lia)) Hpf Hgam Hsh); lia.
  - (* write as vs read as *)
    apply ots_no_conflict_word_pos.
    destruct Hcase1 as [[H0 _] | [kt' [Hsk [Hlt [Hbuf _]]]]]; [lia|].
    assert (Hkt : kt' = kt2) by lia; subst kt' buf1.
    destruct (ots_a_bounds s t limit (tid_of left) q1 Hvalid Hprint Htd1 Hq1) as [_ [_ Hsh]].
    assert (Hrho : (k2 * AP + r2 < BK * AP)%nat) by (apply gt_mixed; unfold AP, gt_a_pitch, gt_apad; lia).
    destruct (ots_parity_flip kt2) as [Hpf _].
    destruct (ots_slot_disjoint (BK * AP) (S kt2 mod 2) (kt2 mod 2) (OtsStaging.ots_a_shared t (tid_of left) q1) (k2 * AP + r2) ltac:(apply Nat.mul_pos_pos; assumption) (Nat.mod_upper_bound (S kt2) 2 ltac:(lia)) (Nat.mod_upper_bound kt2 2 ltac:(lia)) ltac:(lia) Hsh Hrho); lia.
  - (* write as vs read bs *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (gt_a_scratch t)) (Z.of_nat (ots_b_scratch BT t))).
    + right; exact (Hscratch_apart tl Htl_lt).
    + destruct (ots_a_bounds s t limit (tid_of left) q1 Hvalid Hprint Htd1 Hq1) as [_ [_ Hsh]].
      assert (Hb1 : (buf1 < 2)%nat) by (destruct Hcase1 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Has_sz; clear -Hsh Hb1; nia.
    + assert (H2 : (k2 * BP + g2 < BK * BP)%nat) by (apply gt_mixed; lia).
      pose proof (Nat.mod_upper_bound kt2 2 ltac:(lia)); rewrite Hbs_sz; clear -H2 H; nia.
  - (* write as vs write as *)
    apply ots_no_conflict_word_pos.
    assert (Hbuf : buf1 = buf2).
    { destruct Hcase1 as [[H0 [-> _]] | [kt1' [Hsk1 [_ [-> _]]]]]; destruct Hcase2 as [[H0' [-> _]] | [kt2' [Hsk2 [_ [-> _]]]]]; try reflexivity; try lia.
      replace kt2' with kt1' by lia; reflexivity. }
    subst buf2; intros E.
    assert (Hsh : OtsStaging.ots_a_shared t (tid_of left) q1 = OtsStaging.ots_a_shared t (tid_of right) q2) by lia.
    destruct (ots_a_shared_injective s t limit (tid_of left) (tid_of right) q1 q2 Hvalid Hprint Htd1 Htd2 Hq1 Hq2 Hsh); contradiction.
  - (* write as vs write bs *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (gt_a_scratch t)) (Z.of_nat (ots_b_scratch BT t))).
    + right; exact (Hscratch_apart tl Htl_lt).
    + destruct (ots_a_bounds s t limit (tid_of left) q1 Hvalid Hprint Htd1 Hq1) as [_ [_ Hsh]].
      assert (Hb1 : (buf1 < 2)%nat) by (destruct Hcase1 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Has_sz; clear -Hsh Hb1; nia.
    + destruct (ots_b_bounds BT s t limit (tid_of right) j2 Hvalid Hprint Hbt_ok Htd2 Hj2) as [_ [_ Hsh]].
      assert (Hb2 : (buf2 < 2)%nat) by (destruct Hcase2 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Hbs_sz; clear -Hsh Hb2; nia.
  - (* write bs vs read as *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_b_scratch BT t)) (Z.of_nat (gt_a_scratch t))).
    + right; destruct (Hscratch_apart tl Htl_lt); [right | left]; assumption.
    + destruct (ots_b_bounds BT s t limit (tid_of left) j1 Hvalid Hprint Hbt_ok Htd1 Hj1) as [_ [_ Hsh]].
      assert (Hb1 : (buf1 < 2)%nat) by (destruct Hcase1 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Hbs_sz; clear -Hsh Hb1; nia.
    + assert (H2 : (k2 * AP + r2 < BK * AP)%nat) by (apply gt_mixed; unfold AP, gt_a_pitch, gt_apad; lia).
      pose proof (Nat.mod_upper_bound kt2 2 ltac:(lia)); rewrite Has_sz; clear -H2 H; nia.
  - (* write bs vs read bs *)
    apply ots_no_conflict_word_pos.
    destruct Hcase1 as [[H0 _] | [kt' [Hsk [Hlt [Hbuf _]]]]]; [lia|].
    assert (Hkt : kt' = kt2) by lia; subst kt' buf1.
    destruct (ots_b_bounds BT s t limit (tid_of left) j1 Hvalid Hprint Hbt_ok Htd1 Hj1) as [_ [_ Hsh]].
    assert (Hgam : (k2 * BP + g2 < BK * BP)%nat) by (apply gt_mixed; lia).
    destruct (ots_parity_flip kt2) as [Hpf _].
    destruct (ots_slot_disjoint (BK * BP) (S kt2 mod 2) (kt2 mod 2) (OtsStaging.ots_b_shared BT t (tid_of left) j1) (k2 * BP + g2) ltac:(apply Nat.mul_pos_pos; lia) (Nat.mod_upper_bound (S kt2) 2 ltac:(lia)) (Nat.mod_upper_bound kt2 2 ltac:(lia)) ltac:(lia) Hsh Hgam); lia.
  - (* write bs vs write as *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_b_scratch BT t)) (Z.of_nat (gt_a_scratch t))).
    + right; destruct (Hscratch_apart tl Htl_lt); [right | left]; assumption.
    + destruct (ots_b_bounds BT s t limit (tid_of left) j1 Hvalid Hprint Hbt_ok Htd1 Hj1) as [_ [_ Hsh]].
      assert (Hb1 : (buf1 < 2)%nat) by (destruct Hcase1 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Hbs_sz; clear -Hsh Hb1; nia.
    + destruct (ots_a_bounds s t limit (tid_of right) q2 Hvalid Hprint Htd2 Hq2) as [_ [_ Hsh]].
      assert (Hb2 : (buf2 < 2)%nat) by (destruct Hcase2 as [[_ [-> _]] | [kt' [_ [_ [-> _]]]]]; [lia | apply Nat.mod_upper_bound; lia]).
      rewrite Has_sz; clear -Hsh Hb2; nia.
  - (* write bs vs write bs *)
    apply ots_no_conflict_word_pos.
    assert (Hbuf : buf1 = buf2).
    { destruct Hcase1 as [[H0 [-> _]] | [kt1' [Hsk1 [_ [-> _]]]]]; destruct Hcase2 as [[H0' [-> _]] | [kt2' [Hsk2 [_ [-> _]]]]]; try reflexivity; try lia.
      replace kt2' with kt1' by lia; reflexivity. }
    subst buf2; intros E.
    assert (Hsh : OtsStaging.ots_b_shared BT t (tid_of left) j1 = OtsStaging.ots_b_shared BT t (tid_of right) j2) by lia.
    destruct (ots_b_shared_injective BT s t limit (tid_of left) (tid_of right) j1 j2 Hvalid Hprint Hbt_ok Htd1 Htd2 Hj1 Hj2 Hsh); contradiction.
  - (* write C vs read A *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_a_words plan))).
    + right; destruct Ha_c_apart; [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + lia.
  - (* write C vs read B *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_b_size plan kact))).
    + right; destruct Hb_c_apart; [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + pose proof (ots_b_phys_bound plan (proj1 Hops) kact _ Hp2); lia.
  - (* write C vs write C *)
    apply ots_no_conflict_word_pos; intros E.
    assert (Heq : ((gt_row_base s t tl + gt_local_row t (tid_of left) i1) * N + (gt_col_base s t tl + gt_local_col t (tid_of left) j1) =
                   (gt_row_base s t tl + gt_local_row t (tid_of right) i2) * N + (gt_col_base s t tl + gt_local_col t (tid_of right) j2))%nat) by lia.
    destruct (gt_index_parts s _ _ _ _ HcN1 HcN2 Heq) as [Hrr Hcc].
    destruct (gt_local_injective s t G (tid_of left) (tid_of right) i1 i2 j1 j2 Htd1 Htd2 Hi1 Hi2 Hj1 Hj2 ltac:(lia) ltac:(lia)); contradiction.
  - (* write C vs read D *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_d_words plan))).
    + right; destruct (Hd_c_apart (ots_d_words_on plan _ Hd2)); [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + lia.
  - (* read D vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_d_words plan)) (Z.of_nat (rows * N))).
    + right; exact (Hd_c_apart (ots_d_words_on plan _ Hd1)).
    + lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
Qed.

Lemma ots_cross_no_conflict : forall first second left right ph1 ph2 a b,
  nth_error threads first = Some left -> nth_error threads second = Some right ->
  block_of_thread left <> block_of_thread right -> (ph1 <= S FULL)%nat -> (ph2 <= S FULL)%nat ->
  In a (ots_thread_events left ph1) -> In b (ots_thread_events right ph2) -> ~ byte_conflict a b.
Proof.
  intros first second left right ph1 ph2 a b Hf Hs Hblk Hph1 Hph2 Ha Hb.
  pose proof (pool_threads first left Hf) as Pl; pose proof (pool_threads second right Hs) as Pr.
  assert (Htl_neq : tile_of left <> tile_of right).
  { intros E; apply Hblk; rewrite (opt_block_id _ Pl), (opt_block_id _ Pr), E; reflexivity. }
  pose proof (opt_tile_lt _ Pl) as Htl1; pose proof (opt_tile_lt _ Pr) as Htl2.
  pose proof (opt_tid_lt _ Pl) as Htd1; pose proof (opt_tid_lt _ Pr) as Htd2.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (Hdas_wg (tile_of left) Htl1) as Hdas1; pose proof (Hdbs_wg (tile_of left) Htl1) as Hdbs1.
  pose proof (Hdas_wg (tile_of right) Htl2) as Hdas2; pose proof (Hdbs_wg (tile_of right) Htl2) as Hdbs2.
  assert (Hwg_neq : WorkgroupDomain (Z.to_N (Z.of_nat (tile_of left))) <> WorkgroupDomain (Z.to_N (Z.of_nat (tile_of right)))).
  { intros E; injection E as E; lia. }
  pose proof (ots_thread_event_classify left ph1 a Pl Hph1 Ha) as Ca.
  pose proof (ots_thread_event_classify right ph2 b Pr Hph2 Hb) as Cb.
  destruct Ca as [[p1 [Hp1 ->]] | [[p1 [Hp1 ->]] | [[kt1 [k1 [r1 [_ [_ [_ [_ ->]]]]]]] | [[kt1 [k1 [g1 [_ [_ [_ [_ ->]]]]]]] | [[buf1 [kt1 [q1 [_ [_ ->]]]]] | [[buf1 [kt1 [j1 [_ [_ ->]]]]] | [[i1 [j1 [_ [Hi1 [Hj1 [Hr01 [Hr11 [Hc01 [HcN1 ->]]]]]]]]] | [d1 [_ [Hd1 ->]]]]]]]]]];
  destruct Cb as [[p2 [Hp2 ->]] | [[p2 [Hp2 ->]] | [[kt2 [k2 [r2 [_ [_ [_ [_ ->]]]]]]] | [[kt2 [k2 [g2 [_ [_ [_ [_ ->]]]]]]] | [[buf2 [kt2 [q2 [_ [_ ->]]]]] | [[buf2 [kt2 [j2 [_ [_ ->]]]]] | [[i2 [j2 [_ [Hi2 [Hj2 [Hr02 [Hr12 [Hc02 [HcN2 ->]]]]]]]]] | [d2 [_ [Hd2 ->]]]]]]]]]];
  try (apply ots_no_conflict_reads; reflexivity);
  try (apply ots_no_conflict_domains; unfold ots_read_a_ev, ots_read_b_ev, ots_read_d_ev, ots_read_as_ev, ots_read_bs_ev, ots_write_as_ev, ots_write_bs_ev, ots_write_c_ev, word_event; cbn [event_domain]; rewrite ?Hda_global, ?Hdb_global, ?Hdc_global, ?Hdd_global, ?Hdas1, ?Hdbs1, ?Hdas2, ?Hdbs2; try discriminate; exact Hwg_neq).
  - (* read A vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_a_words plan)) (Z.of_nat (rows * N))).
    + right; exact Ha_c_apart.
    + lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
  - (* read B vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_b_size plan kact)) (Z.of_nat (rows * N))).
    + right; exact Hb_c_apart.
    + pose proof (ots_b_phys_bound plan (proj1 Hops) kact _ Hp1); lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
  - (* write C vs read A *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_a_words plan))).
    + right; destruct Ha_c_apart; [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + lia.
  - (* write C vs read B *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_b_size plan kact))).
    + right; destruct Hb_c_apart; [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + pose proof (ots_b_phys_bound plan (proj1 Hops) kact _ Hp2); lia.
  - (* write C vs write C *)
    apply ots_no_conflict_word_pos; intros E.
    assert (Heq : ((gt_row_base s t (tile_of left) + gt_local_row t (tid_of left) i1) * N + (gt_col_base s t (tile_of left) + gt_local_col t (tid_of left) j1) =
                   (gt_row_base s t (tile_of right) + gt_local_row t (tid_of right) i2) * N + (gt_col_base s t (tile_of right) + gt_local_col t (tid_of right) j2))%nat) by lia.
    destruct (gt_index_parts s _ _ _ _ HcN1 HcN2 Heq) as [Hrr Hcc].
    destruct (ots_published_coords s t G (tile_of left) (tid_of left) i1 j1 Htd1 Hi1 Hj1) as [Hrb1 [_ Hcw1]].
    destruct (ots_published_coords s t G (tile_of right) (tid_of right) i2 j2 Htd2 Hi2 Hj2) as [Hrb2 [_ Hcw2]].
    destruct (gt_owned_tile s t G (tile_of left) _ _ Hr01 Hrb1 Hc01 Hcw1) as [Tr1 Tc1].
    destruct (gt_owned_tile s t G (tile_of right) _ _ Hr02 Hrb2 Hc02 Hcw2) as [Tr2 Tc2].
    rewrite Hrr in Tr1; rewrite Hcc in Tc1.
    apply Htl_neq; exact (gt_tile_parts_unique s t (tile_of left) (tile_of right) Htl1 Htl2 ltac:(congruence) ltac:(congruence)).
  - (* write C vs read D *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rows * N)) (Z.of_nat (ots_d_words plan))).
    + right; destruct (Hd_c_apart (ots_d_words_on plan _ Hd2)); [right | left]; assumption.
    + pose proof (gt_mixed _ _ _ _ Hr11 HcN1); lia.
    + lia.
  - (* read D vs write C *)
    apply (ots_no_conflict_word_apart _ _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (ots_d_words plan)) (Z.of_nat (rows * N))).
    + right; exact (Hd_c_apart (ots_d_words_on plan _ Hd1)).
    + lia.
    + pose proof (gt_mixed _ _ _ _ Hr12 HcN2); lia.
Qed.

(** ** 4. Fixed-view layout invariant and [phase_plan_valid] *)

Lemma ots_start_views : forall index thread ph,
  nth_error threads index = Some thread -> (ph <= S FULL)%nat ->
  phase_control_views descriptor_injective (plan_start pl index ph).
Proof.
  intros index thread ph Found; induction ph as [|ph IH]; intros Hph.
  - pose proof (pool_threads index thread Found) as Pool.
    unfold pl, ots_plan_of, built_plan; cbn [plan_start]; unfold built_start; cbn [built fst]; unfold initial_at, thread_at; rewrite Found.
    destruct (opt_seed _ Pool) as [env0 [-> [_ Hviews]]].
    split; [apply ots_body_views | split; [exact Hviews | exact I]].
  - pose proof (IH ltac:(lia)) as Hprev.
    destruct (ots_built_complete index thread ph Found ltac:(lia)) as [steps [stop [fmem [Hres [_ [Hbar _]]]]]].
    destruct (Hbar ltac:(lia)) as [next [exp [tys [op [foll [env [cont [Hstop [_ [Hnext _]]]]]]]]]].
    assert (Hrun : phase_run Index64 cfg (context thread) (plan_start pl index ph)
                     (built_frozen settings threads memory fuel (block_of_thread thread) ph) steps stop fmem).
    { pose proof (run_to_stop_sound _ _ _ _ _ _ _ _ _ Hres) as [Hr _].
      rewrite (context_at_found settings threads index thread Found),
        (block_at_found threads index thread Found), width in Hr; exact Hr. }
    pose proof (ots_phase_run_views descriptor_injective Index64 cfg (context thread) _ _ _ _ _ Hrun Hprev) as Hstop_v.
    rewrite Hstop in Hstop_v; destruct Hstop_v as [Hreg [Henv Hcont]].
    cbn [phase_fixed_views_region andb] in Hreg.
    unfold pl, ots_plan_of, built_plan; cbn [plan_start]; rewrite built_start_succ.
    unfold built_stop; fold t; rewrite Hres; cbn [result_stop]; rewrite Hstop; cbn [resume_after].
    split; [exact Hreg | split; [exact Henv | exact Hcont]].
Qed.

Theorem ots_pool_plan_valid :
  (forall thread, In thread threads ->
     check_bound_launch_context limits (settings_shape settings) (launch thread) = Returned tt) ->
  (forall index thread, nth_error threads index = Some thread ->
     collective_wait thread = None /\ collective_generation thread = 0%N) ->
  phase_plan_valid settings threads memory pl.
Proof.
  intros Hbound Hinit; constructor.
  - exact Hbound.
  - intros index thread Found; destruct (Hinit index thread Found) as [Hw Hg].
    split; [|split; assumption].
    unfold pl, ots_plan_of, built_plan; cbn [plan_start]; unfold built_start; cbn [built fst];
      unfold initial_at, thread_at; rewrite Found; reflexivity.
  - intros index thread ph Found Hph.
    apply built_run; try assumption.
    intros idx th ph' F' P'; destruct (ots_built_complete idx th ph' F' P') as [st [sp [fm [Hr _]]]].
    exists st, sp, fm; exact Hr.
  - intros index thread ph Found Hph.
    unfold pl, ots_plan_of, built_plan, ots_phases in Hph; cbn [plan_phases] in Hph; fold t BK FULL in Hph.
    destruct (ots_built_complete index thread ph Found ltac:(lia)) as [steps [stop [fmem [Hres [_ [Hbar _]]]]]].
    destruct (Hbar Hph) as [next [exp [tys [op [foll [env [cont [Hstop [Hchk [Hnext [Hsite Hloops]]]]]]]]]]].
    exists exp, tys, op, foll, env, cont; repeat split; try assumption.
    + unfold pl, ots_plan_of, built_plan; cbn [plan_stop]; unfold built_stop; fold t; rewrite Hres; exact Hstop.
    + unfold pl, ots_plan_of, built_plan; cbn [plan_start]; rewrite built_start_succ.
      unfold built_stop; fold t; rewrite Hres; cbn [result_stop]; rewrite Hstop; reflexivity.
  - intros index thread Found.
    destruct (ots_built_complete index thread (S FULL) Found ltac:(lia)) as [steps [stop [fmem [Hres [_ [_ Hfin]]]]]].
    unfold pl, ots_plan_of, built_plan, ots_phases; cbn [plan_stop plan_phases]; unfold built_stop; fold t BK FULL; rewrite Hres; exact (Hfin eq_refl).
  - intros first second left right ph a b Hneq Hf Hs Hblk Hph Ha Hb.
    unfold pl, ots_plan_of, built_plan, ots_phases in Hph; cbn [plan_phases] in Hph; fold t BK FULL in Hph.
    fold pl; rewrite (ots_plan_steps_events first left ph Hf Hph) in Ha.
    fold pl; rewrite (ots_plan_steps_events second right ph Hs Hph) in Hb.
    exact (ots_local_no_conflict first second left right ph a b Hneq Hf Hs Hblk Hph Ha Hb).
  - intros first second left right ph1 ph2 a b Hf Hs Hblk Hph1 Hph2 Ha Hb.
    unfold pl, ots_plan_of, built_plan, ots_phases in Hph1, Hph2; cbn [plan_phases] in Hph1, Hph2; fold t BK FULL in Hph1, Hph2.
    fold pl; rewrite (ots_plan_steps_events first left ph1 Hf Hph1) in Ha.
    fold pl; rewrite (ots_plan_steps_events second right ph2 Hs Hph2) in Hb.
    exact (ots_cross_no_conflict first second left right ph1 ph2 a b Hf Hs Hblk Hph1 Hph2 Ha Hb).
  - intros index thread ph steps rest ctrl cm Found Hph _ Hrun.
    unfold pl, ots_plan_of, built_plan, ots_phases in Hph; cbn [plan_phases] in Hph; fold t BK FULL in Hph.
    rewrite width in Hrun.
    pose proof (ots_phase_run_views descriptor_injective Index64 cfg (context thread) _ _ _ _ _ Hrun
      (ots_start_views index thread ph Found Hph)) as Hv.
    destruct ctrl as [exp tys reg env cont |]; [|exact I].
    destruct Hv as [_ [Henv _]]; intros id d Hid; exact (Henv id (MemrefBinding d) Hid).
Qed.

(** ** 5. Finished memory outputs and framing *)

Local Notation seq_all := (ots_sequence plan settings threads memory kact).

Lemma ots_plan_bound_gt : (S FULL < plan_bound threads pl)%nat.
Proof.
  pose proof (ots_staging_geometry_of_valid s t limit Hvalid Hprint) as G.
  pose proof (gg_rows s t (osg_geom _ _ G)); pose proof (gg_columns s t (osg_geom _ _ G));
  pose proof (gg_bm0 s t (osg_geom _ _ G)); pose proof (gg_bn0 s t (osg_geom _ _ G)).
  assert (Hgrid : (0 < gt_grid s t)%nat) by (unfold gt_grid, gt_tiles_m, gt_tiles_n; rewrite (ots_layout_shift plan (proj1 Hops) : gt_batch_shift (gt_operands s) = false); apply Nat.mul_pos_pos; apply Nat.div_str_pos; lia).
  pose proof (osg_threads_lo _ _ G) as Htpb.
  destruct (pool_cover 0%nat 0%nat Hgrid ltac:(lia)) as [idx [th [Found _]]].
  exact (plan_bound_above threads pl idx th Found).
Qed.

Theorem ots_final_output_word : forall r c,
  (r < rows)%nat -> (c < N)%nat ->
  word_at (apply_writes memory seq_all) (view_allocation vc) (Z.of_nat (r * N + c))
    (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c))).
Proof.
  intros r c Hr Hc.
  pose proof (gt_validb_geometry s t Hvalid) as G.
  pose proof (gt_all_cover s t A_raw B_raw rows kact G Hrows_le r c Hr Hc) as Hmem.
  unfold gt_all in Hmem; apply in_flat_map in Hmem as [[otile otid] [Hpair Hout]].
  apply (gt_pairs_member s t rows Hrows_le) in Hpair as [Hotile Hotid].
  unfold gt_outputs in Hout; cbn [fst snd] in Hout.
  apply gt_thread_outputs_member in Hout as [oi [oj [Hoi [Hoj Hrest]]]].
  cbv zeta in Hrest; destruct Hrest as [Hr0 [Hr1 [Hc0 [Hidx _]]]].
  destruct (ots_published_coords s t G otile otid oi oj Hotid Hoi Hoj) as [_ [HcN _]].
  destruct (gt_index_parts s _ _ _ _ Hc HcN Hidx) as [Hreq Hceq].
  destruct (pool_cover otile otid Hotile Hotid) as [oidx [oth [Ofound [Otile Otid]]]].
  pose proof (pool_threads oidx oth Ofound) as Opool.
  eapply word_written; [exact Hc_present | apply (proj1 (store_bytes_shape _ _)) | apply (proj2 (store_bytes_shape _ _)) |].
  intros b Hb; unfold seq_all, ots_sequence; rewrite ots_cell_writes_flat_map.
  rewrite (ots_flat_map_seq_single _ _ (plan_bound threads pl) (S FULL) ots_plan_bound_gt).
  - rewrite pool_events_cell_writes, (pool_events_single _ 0 threads oidx oth Ofound).
    + cbn [Nat.add]; replace (plan_phases (ots_plan_of plan settings threads memory kact) (block_of_thread oth)) with (S FULL) by reflexivity.
      rewrite Nat.leb_refl; fold pl; rewrite (ots_plan_steps_events oidx oth (S FULL) Ofound ltac:(lia)).
      unfold ots_thread_events; fold FULL; rewrite Nat.ltb_irrefl; unfold ots_final_events.
      rewrite cell_writes_app, ots_tail_no_writes, app_nil_l, Otile, Otid.
      eapply ots_epilogue_writes_c_hit with (i := oi) (j := oj); try eassumption; fold s t TM TN in Hoi, Hoj, Hr0, Hc0 |- *; lia.
    + intros idx' th' Found' Hneq; cbn [Nat.add]; replace (plan_phases (ots_plan_of plan settings threads memory kact) (block_of_thread th')) with (S FULL) by reflexivity.
      rewrite Nat.leb_refl; fold pl; rewrite (ots_plan_steps_events idx' th' (S FULL) Found' ltac:(lia)).
      pose proof (pool_threads idx' th' Found') as Pool'.
      unfold ots_thread_events; fold FULL; rewrite Nat.ltb_irrefl; unfold ots_final_events.
      rewrite cell_writes_app, ots_tail_no_writes, app_nil_l.
      assert (Hdiff : tile_of th' <> otile \/ tid_of th' <> otid).
      { destruct (Nat.eq_dec (tile_of th') otile) as [Et | Nt]; [right | left; exact Nt].
        intros Ed; apply Hneq; exact (pool_unique idx' oidx th' oth Found' Ofound ltac:(lia) ltac:(lia)). }
      eapply ots_epilogue_writes_c_miss with (owner_tile := otile) (owner_tid := otid) (i := oi) (j := oj); try eassumption; try exact (opt_tile_lt _ Pool'); try exact (opt_tid_lt _ Pool'); fold s t TM TN in Hoi, Hoj, Hr0, Hc0 |- *; lia.
  - intros ph Hph Hneq; rewrite pool_events_cell_writes; apply pool_events_nil.
    intros idx th Found; cbn [Nat.add]; replace (plan_phases (ots_plan_of plan settings threads memory kact) (block_of_thread th)) with (S FULL) by reflexivity.
    destruct (Nat.leb_spec ph (S FULL)) as [Hle | Hgt]; [|reflexivity].
    fold pl; rewrite (ots_plan_steps_events idx th ph Found Hle).
    pose proof (pool_threads idx th Found) as Pool.
    destruct ph as [|kt]; unfold ots_thread_events; fold FULL.
    + eapply ots_phase0_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool) | apply not_eq_sym, Has_neq_c, (opt_tile_lt _ Pool) | apply not_eq_sym, Hbs_neq_c, (opt_tile_lt _ Pool)].
    + destruct (Nat.ltb_spec kt FULL); [|lia].
      eapply ots_main_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool) | apply not_eq_sym, Has_neq_c, (opt_tile_lt _ Pool) | apply not_eq_sym, Hbs_neq_c, (opt_tile_lt _ Pool)].
  - exact Hrows_le.
Qed.

Theorem ots_final_untouched : forall id offset,
  id <> view_allocation vc ->
  (forall tile, (tile < gt_grid s t)%nat -> id <> view_allocation (vas tile) /\ id <> view_allocation (vbs tile)) ->
  phase_cell (apply_writes memory seq_all) id offset = phase_cell memory id offset.
Proof.
  intros id offset Hnc Hnsc; apply apply_writes_untouched.
  unfold seq_all, ots_sequence; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros ph _.
  rewrite pool_events_cell_writes; apply pool_events_nil; intros idx th Found; cbn [Nat.add].
  replace (plan_phases (ots_plan_of plan settings threads memory kact) (block_of_thread th)) with (S FULL) by reflexivity.
  destruct (Nat.leb_spec ph (S FULL)) as [Hle | Hgt]; [|reflexivity].
  fold pl; rewrite (ots_plan_steps_events idx th ph Found Hle).
  pose proof (pool_threads idx th Found) as Pool.
  destruct (Hnsc (tile_of th) (opt_tile_lt _ Pool)) as [Hna Hnb].
  destruct ph as [|kt]; unfold ots_thread_events; fold FULL.
  - eapply ots_phase0_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)].
  - destruct (Nat.ltb_spec kt FULL).
    + eapply ots_main_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)].
    + eapply ots_final_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)].
Qed.

Theorem ots_final_outside : forall offset,
  (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
  phase_cell (apply_writes memory seq_all) (view_allocation vc) offset = phase_cell memory (view_allocation vc) offset.
Proof.
  intros offset Hout; apply apply_writes_untouched.
  unfold seq_all, ots_sequence; rewrite ots_cell_writes_flat_map; apply ots_flat_map_none; intros ph _.
  rewrite pool_events_cell_writes; apply pool_events_nil; intros idx th Found; cbn [Nat.add].
  replace (plan_phases (ots_plan_of plan settings threads memory kact) (block_of_thread th)) with (S FULL) by reflexivity.
  destruct (Nat.leb_spec ph (S FULL)) as [Hle | Hgt]; [|reflexivity].
  fold pl; rewrite (ots_plan_steps_events idx th ph Found Hle).
  pose proof (pool_threads idx th Found) as Pool.
  destruct ph as [|kt]; unfold ots_thread_events; fold FULL.
  - eapply ots_phase0_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool) | apply not_eq_sym, Has_neq_c, (opt_tile_lt _ Pool) | apply not_eq_sym, Hbs_neq_c, (opt_tile_lt _ Pool)].
  - destruct (Nat.ltb_spec kt FULL).
    + eapply ots_main_writes_other; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool) | apply not_eq_sym, Has_neq_c, (opt_tile_lt _ Pool) | apply not_eq_sym, Hbs_neq_c, (opt_tile_lt _ Pool)].
    + eapply ots_final_writes_outside; try eassumption; [exact (opt_tile_lt _ Pool) | exact (opt_tid_lt _ Pool)].
Qed.

End Pool.

