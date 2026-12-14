(** * Plan.v's per-thread facts for the [loop.map_group_pipeline] kernel, phase 0 (#1639 step 3b, item (2)).
    - [gp_kstart_views] discharges Plan.gp_start_views for [gp_kstart] (phase 0 from the initial body and
      environment; phases 1/2 carry the views in [gp_kstart] itself).
    - [gp_kphase0]: phase 0 of a pool thread (prefix + staging copy, up to the copy barrier) from P2
      ([PrefixRun.gp_phase0_run]), stated in Plan.v's terms: the run, its events ([gp_event_ok] for
      [gp_kowns]/[gp_kreadonly]), the barrier stop and the phase-1 start, and the exact final memory
      ([copy_memory]) for [gp_ready_step].
    Per-thread facts the stage supplies from Thread.v / Pool.v (section hypotheses [th_*]). *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Interleaving Barrier
  PhaseAdmission FixedViews.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews WordMemory WordCells ViewAccess.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec PrefixRun
  Plan PlanKernel PlanReady DenseTop.
Import ListNotations.
Open Scope Z_scope.

(** ** Barrier sites and loop indices of the plan. *)
Definition gp_ksite (plan:group_pipeline_plan) (ph:nat) : N :=
  match ph with O => gk_site_copy (gpp_next plan) | _ => gk_site_phase (gpp_next plan) end.
Definition gp_kloops (ph:nat) : list Z := [].

Lemma gp_after_region_split : forall plan,
  gp_after_region plan = RegionDo (sk_barrier (gk_site_copy (gpp_next plan))) (gp_phaseA_region plan).
Proof. reflexivity. Qed.
Lemma gp_barrier2_region_split : forall plan,
  gp_barrier2_region plan = RegionDo (sk_barrier (gk_site_phase (gpp_next plan))) (gp_phaseB_region plan).
Proof. reflexivity. Qed.

(** A stop at [RegionDo (sk_barrier site) following] in [ReturnExit [] .. FinishThread] form. *)
Lemma gp_kbarrier_stop : forall plan ph env following,
  gp_barrier_stop (gp_ksite plan) gp_kloops ph
    (ThreadRunning ReturnExit [] (RegionDo (sk_barrier (gp_ksite plan ph)) following) env FinishThread)
    (ThreadRunning ReturnExit [] following env FinishThread).
Proof.
  intros plan ph env following.
  exists ReturnExit, [], {|barrier_site:=gp_ksite plan ph;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|},
    following, env, FinishThread.
  repeat split; reflexivity.
Qed.

(** The views of the stop's successor. *)
Lemma gp_barrier_next_views : forall P expected types op following env continuation,
  phase_control_views P (ThreadRunning expected types (RegionDo (BarrierInstruction op []) following) env continuation) ->
  phase_control_views P (ThreadRunning expected types following env continuation).
Proof.
  intros P expected types op following env continuation [Region [Env Cont]].
  cbn [phase_fixed_views_region phase_fixed_views_instruction] in Region.
  split; [exact Region|split; [exact Env|exact Cont]].
Qed.

(** ** Cells and words. *)
Lemma gp_read_bytes_ext : forall n c1 c2 off, (forall o, c1 o = c2 o) -> read_bytes c1 off n = read_bytes c2 off n.
Proof.
  induction n as [|n IH]; intros c1 c2 off E; [reflexivity|].
  cbn [read_bytes]; rewrite E; destruct (c2 off); [|reflexivity].
  rewrite (IH c1 c2 (off + 1) E); reflexivity.
Qed.

Lemma gp_word_at_cells : forall m fz A i bytes, memory_headers_equal m fz ->
  (forall off, phase_cell fz A off = phase_cell m A off) -> word_at m A i bytes -> word_at fz A i bytes.
Proof.
  intros m fz A i bytes H C [a [Found Read]].
  specialize (H A); rewrite Found in H.
  destruct (fz A) as [a'|] eqn:Found'; [|discriminate].
  exists a'; split; [exact Found'|].
  rewrite <- Read; apply gp_read_bytes_ext; intros o.
  specialize (C o); unfold phase_cell in C; rewrite Found, Found' in C; exact C.
Qed.

Definition gp_word_of (m:byte_memory) (A:nat) (i:Z) : list Z :=
  match m A with
  | Some a => match read_bytes (allocation_cells a) (4 * i) 4 with Returned bs => bs | _ => [] end
  | None => [] end.

Lemma gp_word_of_at : forall m A i bytes, word_at m A i bytes -> word_at m A i (gp_word_of m A i).
Proof.
  intros m A i bytes [a [Found Read]]; exists a; split; [exact Found|].
  unfold gp_word_of; rewrite Found, Read; reflexivity.
Qed.

(** ** The staging copy's events. *)
Lemma gp_copy_events_in : forall cfg ctx hi T b dz dW zdom wdom zbase wbase zw k p e,
  In e (copy_events cfg ctx hi T b dz dW zdom wdom zbase wbase zw k p) ->
  exists j:nat, (event_mode e = ReadAccess /\ event_allocation e = view_allocation dz) \/
    (event_mode e = WriteAccess /\ event_allocation e = view_allocation dW /\ event_width e = Store32 /\
     event_offset e = 4 * (p + Z.of_nat j * T)).
Proof.
  intros cfg ctx hi T b dz dW zdom wdom zbase wbase zw k.
  induction k as [|k IH]; intros p e Inside; cbn [copy_events] in Inside; [contradiction|].
  destruct (p <? hi); [|contradiction].
  destruct Inside as [<-|[<-|Inside]].
  - exists 0%nat; left; split; reflexivity.
  - exists 0%nat; right; replace (p + Z.of_nat 0 * T) with p by lia; repeat split; reflexivity.
  - destruct (IH (p + T) e Inside) as [j [R|[M [A [W O]]]]]; [exists 0%nat; left; exact R|].
    exists (S j); right; split; [exact M|split; [exact A|split; [exact W|rewrite O, Nat2Z.inj_succ; f_equal; ring]]].
Qed.

(** ** The staging copy's events and words, exactly. *)
Lemma gp_copy_events_member : forall cfg ctx hi T b dz dW zdom wdom zbase wbase zw k p e,
  In e (copy_events cfg ctx hi T b dz dW zdom wdom zbase wbase zw k p) ->
  exists j:nat, p + Z.of_nat j * T < hi /\
    (e = copy_read cfg ctx b dz zdom zbase zw (p + Z.of_nat j * T) \/ e = copy_write cfg ctx b dW wdom wbase zw (p + Z.of_nat j * T)).
Proof.
  intros cfg ctx hi T b dz dW zdom wdom zbase wbase zw k.
  induction k as [|k IH]; intros p e Inside; cbn [copy_events] in Inside; [contradiction|].
  destruct (Z.ltb_spec p hi) as [Lt|]; [|contradiction].
  destruct Inside as [<-|[<-|Inside]].
  - exists 0%nat; replace (p + Z.of_nat 0 * T) with p by lia; split; [exact Lt|left; reflexivity].
  - exists 0%nat; replace (p + Z.of_nat 0 * T) with p by lia; split; [exact Lt|right; reflexivity].
  - destruct (IH (p + T) e Inside) as [j [Below E]]; exists (S j).
    replace (p + Z.of_nat (S j) * T) with (p + T + Z.of_nat j * T) by lia; split; [exact Below|exact E].
Qed.

Lemma gp_copy_events_has : forall cfg ctx hi T b dz dW zdom wdom zbase wbase zw, 0 < T -> forall j k p,
  p + Z.of_nat j * T < hi -> (j < k)%nat -> 0 <= p ->
  In (copy_write cfg ctx b dW wdom wbase zw (p + Z.of_nat j * T)) (copy_events cfg ctx hi T b dz dW zdom wdom zbase wbase zw k p).
Proof.
  intros cfg ctx hi T b dz dW zdom wdom zbase wbase zw RT.
  induction j as [|j IH]; intros k p Below Lt Rp; (destruct k as [|k]; [lia|]); cbn [copy_events].
  - replace (p + Z.of_nat 0 * T) with p in * by lia.
    destruct (Z.ltb_spec p hi); [|lia]; right; left; reflexivity.
  - destruct (Z.ltb_spec p hi); [|lia]; right; right.
    replace (p + Z.of_nat (S j) * T) with (p + T + Z.of_nat j * T) in * by lia.
    apply IH; lia.
Qed.

Lemma gp_copy_read_writes : forall cfg ctx b dz zdom zbase zw q id off,
  writes_cell (copy_read cfg ctx b dz zdom zbase zw q) id off = false.
Proof. intros; reflexivity. Qed.

Lemma gp_copy_write_writes : forall cfg ctx b dW wdom wbase zw q id off,
  writes_cell (copy_write cfg ctx b dW wdom wbase zw q) id off =
  Nat.eqb (view_allocation dW) id && (4 * q <=? off) && (off <? 4 * q + 4).
Proof.
  intros; unfold copy_write; rewrite word_writes_cell by apply store_bytes_shape; reflexivity.
Qed.

(** Copying a valid word through its raw value gives back its bytes. *)
Lemma gp_copy_roundtrip : forall cfg bytes, length bytes = 4%nat -> Forall byte_valid bytes ->
  flat_store_bytes cfg (copy_raw cfg bytes) = bytes.
Proof.
  intros cfg bytes L V; unfold copy_raw, normalize_bits, flat_store_bytes.
  change (scalar_modulus Index64 (storage_type Store32)) with (2^32).
  pose proof (decode_integer_range (config_byte_order cfg) bytes V) as R; rewrite L in R.
  change (byte_capacity 4) with (2^32) in R.
  rewrite Z.mod_small by exact R; apply encode_decode_integer; [exact L|exact V].
Qed.

Lemma gp_word_at_same : forall m A i b1 b2, word_at m A i b1 -> word_at m A i b2 -> b1 = b2.
Proof. intros m A i b1 b2 [a [F R]] [a' [F' R']]; rewrite F in F'; injection F' as <-; congruence. Qed.

(** ** The section: Plan.v's variables, the kernel's footprints, and the pool threads' facts. *)
Section Phase0.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory) (fuel:nat).
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows Rm:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z) (grid:Z) (zalloc:nat) (zoff:Z).
Variables serial_mid serial_end:Z -> byte_memory.
Local Notation iw := (launch_index_width (settings_limits settings)).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Local Notation env0 thread := (coalesced_entry_environment thread).
Local Notation launch thread := (thread_context (collective_thread thread)).
Local Notation own thread := (execution_access_context (plan_context settings thread)).
Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).
Local Notation readonly := (gp_kreadonly plan galloc wgalloc grid).
Local Notation start := (gp_kstart plan T params rows).
Local Notation ready := (gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end).
Local Notation event_ok := (gp_event_ok readonly owns).

Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head : gpp_entriesB plan = ez :: erest.
Hypothesis width : iw = Index64.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis grid_range : Rm * D < 2^62.
Hypothesis rows_range : 0 <= rows < 2^64.
Hypothesis total : gp_totalsb Index64 params plan = true.
Hypothesis entries_range : Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
  ge_cr e * Rm + ge_cd e * D + ge_sz e <= 2^63) (gpp_entriesB plan).
Hypothesis distinct : NoDup (gp_prefix_ids plan Index64).
Hypothesis copy_distinct : gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Hypothesis sz_small : ge_sz ez + T < 2^62.
Hypothesis wgoff_ez : wgoff (ge_wview ez) = 0.
Hypothesis z_readonly : readonly zalloc.
Hypothesis expected_views : phase_fixed_views_region (gp_expected plan T Index64) = true.   (* PassCheck gpf_fixed *)

(** Per pool thread (b := thread_block, l := thread_lane, env0 := its entry environment). *)
Hypothesis th_state : forall index thread, nth_error threads index = Some thread ->
  thread_state (collective_thread thread) = initial_thread_control (gp_expected plan T Index64) (env0 thread).
Hypothesis th_views : forall index thread, nth_error threads index = Some thread ->
  environment_views gp_dense_view (env0 thread).                 (* DenseTop.gp_dense_env_views + Dense.gp_entry_dense *)
Hypothesis th_context : forall index thread, nth_error threads index = Some thread ->
  check_execution_context Index64 (plan_context settings thread) = Returned tt /\
  gpu_identity_value (launch thread) GpuThreadId AxisX = thread_lane thread /\
  gpu_identity_value (launch thread) GpuBlockId AxisX = thread_block thread.
Hypothesis th_range : forall index thread, nth_error threads index = Some thread ->
  0 <= thread_lane thread < T /\ 0 <= thread_block thread < Rm * D.
Hypothesis th_grid : forall index thread, nth_error threads index = Some thread -> thread_block thread < grid.
Hypothesis th_env : forall index thread, nth_error threads index = Some thread ->
  gp_holds Index64 (env0 thread) (map gp_param_static params) /\
  env0 thread (gkf_upper F) = Some (ScalarBinding (Bits Index rows)) /\
  (forall id, In id (gp_prefix_ids plan Index64) -> env0 thread id = None) /\
  (forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 thread x = None /\ ~ In x (gp_prefix_ids plan Index64)).
Hypothesis th_z : forall index thread, nth_error threads index = Some thread ->
  exists dz Ez zdom zbase, env0 thread (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz) /\
    view_allocation dz = zalloc /\ view_at Index64 cfg (own thread) ReadAccess memory dz Ez zdom zbase /\
    gp_base_of plan (thread_block thread) ez + ge_sz ez <= Ez /\ Ez + T < 2^62 /\
    (forall i, gp_base_of plan (thread_block thread) ez <= i < gp_base_of plan (thread_block thread) ez + ge_sz ez ->
       exists bytes, word_at memory zalloc i bytes).
Hypothesis th_w : forall index thread, nth_error threads index = Some thread ->
  exists dW wdom wbase, env0 thread (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW = wgalloc (thread_block thread) (ge_wview ez) /\
    view_at Index64 cfg (own thread) WriteAccess memory dW (ge_sz ez) wdom wbase.

Lemma gp_ez_is : gp_ez plan = ez.
Proof. unfold gp_ez; rewrite ez_head; reflexivity. Qed.

Lemma ez_in_wviews : In (ge_wview ez) (gp_wviews plan).
Proof. unfold gp_wviews; rewrite gp_ez_is; left; reflexivity. Qed.

(** The start controls' dense views. *)
Theorem gp_kstart_dense : forall index thread ph control, nth_error threads index = Some thread ->
  start thread ph control -> phase_control_views gp_dense_view control.
Proof.
  intros index thread ph control Found [[_ ->]|[[_ [envP [_ [_ V]]]]|[_ [envP [_ [_ [_ [_ V]]]]]]]]; [|exact V|exact V].
  rewrite (th_state index thread Found); split; [exact expected_views|split; [exact (th_views index thread Found)|exact I]].
Qed.

(** Plan.gp_start_views *)
Theorem gp_kstart_views : forall index thread ph control, nth_error threads index = Some thread ->
  start thread ph control -> phase_control_views descriptor_injective control.
Proof.
  intros index thread ph control Found Start.
  exact (gp_control_views_mono _ _ _ gp_dense_view_injective (gp_kstart_dense index thread ph control Found Start)).
Qed.

(** ** Phase 0, exactly: the run of P2 in Plan.v's terms. *)
Theorem gp_kphase0 : forall index thread fz, nth_error threads index = Some thread ->
  ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  let b := thread_block thread in let l := thread_lane thread in
  exists dz dW zdom wdom zbase wbase steps envP,
    env0 thread (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz) /\ view_allocation dz = zalloc /\
    env0 thread (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW = wgalloc b (ge_wview ez) /\
    phase_run iw cfg (plan_context settings thread) (thread_state (collective_thread thread)) fz steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg (gp_zhi_of plan b rows) T (gp_base_of plan b ez) dW (gp_word_of fz zalloc)
         (Z.to_nat (ge_sz ez)) fz l) /\
    run_events steps = copy_events cfg (plan_context settings thread) (gp_zhi_of plan b rows) T (gp_base_of plan b ez)
      dz dW zdom wdom zbase wbase (gp_word_of fz zalloc) (Z.to_nat (ge_sz ez)) l /\
    gp_prefix_env plan T params b l rows (env0 thread) envP /\
    (length steps <= gp_phase0_len plan T)%nat /\
    phase_control_views gp_dense_view (ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread).
Proof.
  intros index thread fz Found Ready Headers; cbv zeta.
  destruct (th_context index thread Found) as [Checked [Lane Block]].
  destruct (th_range index thread Found) as [Rl Rb].
  destruct (th_env index thread Found) as [Holds [Rows [Fresh CopyFresh]]].
  destruct (th_z index thread Found) as [dz [Ez [zdom [zbase [Zb [Za [Zv [Zext [Zsmall Zwords]]]]]]]]].
  destruct (th_w index thread Found) as [dW [wdom [wbase [Wb [Wa Wv]]]]].
  destruct Ready as [_ [Kept _]].
  assert (Same : forall A off, phase_cell fz A off = phase_cell memory A off)
    by (intros A off; apply Kept; intros l' p c Lt; lia).
  assert (Apart : view_allocation dz <> view_allocation dW).
  { pose proof (th_grid index thread Found); rewrite Za, Wa; destruct z_readonly as [_ W]; apply W; [lia|exact ez_in_wviews]. }
  assert (Width : launch_index_width (settings_limits settings) = Index64) by exact width.
  assert (Hz : gp_zhi_of plan (thread_block thread) rows <= ge_sz ez).
  { destruct (proj1 (Forall_forall _ _) entries_range ez ltac:(rewrite ez_head; left; reflexivity)) as [_ [_ [Sz _]]].
    unfold gp_zhi_of; rewrite gp_ez_is; destruct (gp_active_of plan (thread_block thread) rows); lia. }
  assert (Words : forall i, gp_base_of plan (thread_block thread) ez <= i < gp_base_of plan (thread_block thread) ez + gp_zhi_of plan (thread_block thread) rows ->
    word_at fz (view_allocation dz) i (gp_word_of fz zalloc i)).
  { intros i Ri; rewrite Za; destruct (Zwords i ltac:(lia)) as [bytes W].
    apply (gp_word_of_at _ _ _ bytes); apply (gp_word_at_cells memory); [exact Headers|intros off; apply Same|exact W]. }
  destruct (gp_phase0_run_len plan T cfg (settings_limits settings) (launch thread) Checked Width params (thread_block thread) (thread_lane thread) rows Rm
    Lane Block Rl T_range D_pos Rb grid_range rows_range total entries_range (env0 thread) Holds Rows Fresh distinct
    ez erest ez_head dz dW Ez zdom wdom zbase wbase (gp_word_of fz zalloc) Zb Wb CopyFresh copy_distinct Zext
    (conj Zsmall sz_small) Apart fz (view_at_headers _ _ _ _ _ _ _ _ _ _ Zv Headers)
    (view_at_headers _ _ _ _ _ _ _ _ _ _ Wv Headers) Words) as [steps [envP [Run [Events [Env Len]]]]].
  rewrite width, (th_state index thread Found).
  exists dz, dW, zdom, wdom, zbase, wbase, steps, envP.
  split; [exact Zb|split; [exact Za|split; [exact Wb|split; [exact Wa|split; [exact Run|split; [exact Events|split; [exact Env|split; [exact Len|]]]]]]]].
  pose proof (phase_run_views gp_dense_view _ _ _ _ _ _ _ _ Run) as Views.
  specialize (Views (conj expected_views (conj (th_views index thread Found) I))).
  rewrite gp_after_region_split in Views; exact (gp_barrier_next_views _ _ _ _ _ _ _ Views).
Qed.

(** The events of phase 0 are within the footprints. *)
Lemma gp_kphase0_events : forall index thread dz dW zdom wdom zbase wbase zw e, nth_error threads index = Some thread ->
  view_allocation dz = zalloc -> view_allocation dW = wgalloc (thread_block thread) (ge_wview ez) ->
  In e (copy_events cfg (plan_context settings thread) (gp_zhi_of plan (thread_block thread) rows) T
          (gp_base_of plan (thread_block thread) ez) dz dW zdom wdom zbase wbase zw (Z.to_nat (ge_sz ez)) (thread_lane thread)) ->
  event_ok thread 0 e.
Proof.
  intros index thread dz dW zdom wdom zbase wbase zw e Found Za Wa Inside.
  destruct (th_range index thread Found) as [Rl Rb]; pose proof (th_grid index thread Found).
  destruct (gp_copy_events_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inside) as [j [[M A]|[M [A [W O]]]]].
  - left; split; [exact M|rewrite A, Za; exact z_readonly].
  - right; exists (thread_lane thread + Z.of_nat j * T); split; [exact W|split; [exact O|left; split; [exact M|]]].
    split; [lia|split; [lia|left; split; [reflexivity|split; [rewrite A, Wa, gp_ez_is; reflexivity|]]]].
    exists (thread_lane thread + Z.of_nat j * T); split; [lia|split; [|rewrite gp_ez_is, wgoff_ez; ring]].
    rewrite Z.mod_add by lia; apply Z.mod_small; lia.
Qed.

(** The plan's fuel covers phase 0. *)
Hypothesis fuel0 : (gp_phase0_len plan T <= fuel)%nat.

(** Plan.gp_thread_phase at phase 0. *)
Theorem gp_kthread_phase0 : forall index thread control fz, nth_error threads index = Some thread ->
  start thread 0 control -> ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  exists steps stop final, phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
    at_stop stop = true /\ (length steps <= fuel)%nat /\ (forall e, In e (run_events steps) -> event_ok thread 0 e) /\
    ((0 < 2)%nat -> exists next, gp_barrier_stop (gp_ksite plan) gp_kloops 0 stop next /\ start thread 1 next) /\
    (0%nat = 2%nat -> stop = ThreadFinished).
Proof.
  intros index thread control fz Found Start Ready Headers.
  destruct Start as [[_ ->]|[[E _]|[E _]]]; [|discriminate|discriminate].
  destruct (gp_kphase0 index thread fz Found Ready Headers)
    as [dz [dW [zdom [wdom [zbase [wbase [steps [envP [_ [Za [_ [Wa [Run [Events [Env [Len Views]]]]]]]]]]]]]]]].
  exists steps, (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread); eexists.
  split; [exact Run|split; [reflexivity|split; [lia|]]].
  split; [intros e Inside; rewrite Events in Inside; exact (gp_kphase0_events index thread _ _ _ _ _ _ _ e Found Za Wa Inside)|].
  split; [|intros E; discriminate].
  intros _; exists (ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread); split.
  - rewrite gp_after_region_split; exact (gp_kbarrier_stop plan 0 envP (gp_phaseA_region plan)).
  - right; left; split; [reflexivity|exists envP; split; [exact Env|split; [reflexivity|exact Views]]].
Qed.
(** ** The frozen memory after phase 0 (Plan.gp_ready_step at ph = 0). *)
Hypothesis th_block : forall index thread, nth_error threads index = Some thread ->
  block_of_thread thread = Z.to_N (thread_block thread).
Hypothesis th_cover : forall index thread l, nth_error threads index = Some thread -> 0 <= l < T ->
  exists index' thread', nth_error threads index' = Some thread' /\ thread_block thread' = thread_block thread /\
    thread_lane thread' = l.
Hypothesis zoff_zero : zoff = 0.

Lemma gp_block_of : forall index thread, nth_error threads index = Some thread ->
  Z.of_N (block_of_thread thread) = thread_block thread.
Proof.
  intros index thread Found; rewrite (th_block index thread Found); destruct (th_range index thread Found) as [_ R].
  apply Z2N.id; lia.
Qed.

(** Every stopped phase-0 run of a pool thread is P2's run. *)
Lemma gp_kphase0_stopped : forall index thread fz steps stop final, nth_error threads index = Some thread ->
  ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  phase_run iw cfg (plan_context settings thread) (thread_state (collective_thread thread)) fz steps stop final ->
  at_stop stop = true ->
  exists dz dW zdom wdom zbase wbase, view_allocation dW = wgalloc (thread_block thread) (ge_wview ez) /\
    final = copy_memory cfg (gp_zhi_of plan (thread_block thread) rows) T (gp_base_of plan (thread_block thread) ez) dW
      (gp_word_of fz zalloc) (Z.to_nat (ge_sz ez)) fz (thread_lane thread) /\
    run_events steps = copy_events cfg (plan_context settings thread) (gp_zhi_of plan (thread_block thread) rows) T
      (gp_base_of plan (thread_block thread) ez) dz dW zdom wdom zbase wbase (gp_word_of fz zalloc) (Z.to_nat (ge_sz ez))
      (thread_lane thread).
Proof.
  intros index thread fz steps stop final Found Ready Headers Run Stop.
  destruct (gp_kphase0 index thread fz Found Ready Headers)
    as [dz [dW [zdom [wdom [zbase [wbase [steps0 [envP [_ [_ [_ [Wa [Run0 [Events0 _]]]]]]]]]]]]]].
  destruct (stopped_same settings _ _ _ _ _ _ _ _ _ Run Stop Run0 eq_refl) as [-> [_ ->]].
  exists dz, dW, zdom, wdom, zbase, wbase; split; [exact Wa|split; [reflexivity|exact Events0]].
Qed.

Lemma gp_kphase0_writes : forall index thread fz steps stop final id off, nth_error threads index = Some thread ->
  ready (block_of_thread thread) 0 fz -> memory_headers_equal memory fz ->
  phase_run iw cfg (plan_context settings thread) (thread_state (collective_thread thread)) fz steps stop final ->
  at_stop stop = true -> cell_writes id off (run_events steps) <> [] ->
  id = wgalloc (thread_block thread) (ge_wview ez) /\ exists j:nat,
    thread_lane thread + Z.of_nat j * T < gp_zhi_of plan (thread_block thread) rows /\
    4 * (thread_lane thread + Z.of_nat j * T) <= off < 4 * (thread_lane thread + Z.of_nat j * T) + 4.
Proof.
  intros index thread fz steps stop final id off Found Ready Headers Run Stop Writes.
  destruct (gp_kphase0_stopped index thread fz steps stop final Found Ready Headers Run Stop)
    as [dz [dW [zdom [wdom [zbase [wbase [Wa [_ Events]]]]]]]].
  destruct (cell_writes id off (run_events steps)) as [|e rest] eqn:C; [contradiction|].
  assert (Ie : In e (cell_writes id off (run_events steps))) by (rewrite C; left; reflexivity).
  unfold cell_writes in Ie; apply filter_In in Ie as [Ie We]; rewrite Events in Ie.
  destruct (gp_copy_events_member _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie) as [j [Below [->| ->]]].
  - rewrite gp_copy_read_writes in We; discriminate.
  - rewrite gp_copy_write_writes in We; apply andb_true_iff in We as [We Hi]; apply andb_true_iff in We as [Wid Lo].
    apply Nat.eqb_eq in Wid; apply Z.leb_le in Lo; apply Z.ltb_lt in Hi.
    split; [rewrite <- Wid; exact Wa|exists j; split; [exact Below|lia]].
Qed.

Theorem gp_kready_step0 : forall block fz fz' (starts:nat -> thread_control),
  (exists index thread, nth_error threads index = Some thread /\ block_of_thread thread = block) ->
  ready block 0 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block -> start thread 0 (starts index)) ->
  (forall index thread steps stop final id offset, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) <> [] -> phase_cell fz' id offset = phase_cell final id offset) ->
  (forall id offset, (forall index thread steps stop final, nth_error threads index = Some thread -> block_of_thread thread = block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop = true ->
    cell_writes id offset (run_events steps) = []) -> phase_cell fz' id offset = phase_cell fz id offset) ->
  ready block 1 fz'.
Proof.
  intros block fz fz' starts [i0 [t0 [F0 B0]]] Ready Headers Headers' Starts Written Unwritten.
  pose proof (gp_block_of i0 t0 F0) as Bt0; rewrite B0 in Bt0.
  assert (StartIs : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    starts index = thread_state (collective_thread thread)).
  { intros index thread Found B; destruct (Starts index thread Found B) as [[_ E]|[[E _]|[E _]]]; [exact E|discriminate|discriminate]. }
  assert (BlockIs : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    thread_block thread = Z.of_N block) by (intros index thread Found B; rewrite <- B; symmetry; exact (gp_block_of index thread Found)).
  assert (ReadyT : forall index thread, nth_error threads index = Some thread -> block_of_thread thread = block ->
    ready (block_of_thread thread) 0 fz) by (intros index thread _ B; rewrite B; exact Ready).
  pose proof Ready as [_ [Kept _]].
  assert (Same : forall A off, phase_cell fz A off = phase_cell memory A off)
    by (intros A off; apply Kept; intros l' p c Lt; lia).
  (* cells no lane of the block owns in phase 0 are not written *)
  assert (NoWrite : forall A off, (forall index thread steps stop final, nth_error threads index = Some thread ->
      block_of_thread thread = block -> phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final ->
      at_stop stop = true -> cell_writes A off (run_events steps) <> [] -> False) -> phase_cell fz' A off = phase_cell memory A off).
  { intros A off Never; rewrite <- Same; apply Unwritten; intros index thread steps stop final Found B Run Stop.
    destruct (cell_writes A off (run_events steps)) eqn:C; [reflexivity|exfalso].
    apply (Never index thread steps stop final Found B Run Stop); rewrite C; discriminate. }
  split; [exact (memory_headers_equal_trans' _ _ _ Headers Headers')|].
  split; [|split; [|split; [|split; [intros Le; lia|split; [intros Le; lia|intros Le; lia]]]]].
  - intros A off NotOwned; apply NoWrite; intros index thread steps stop final Found B Run Stop W.
    rewrite (StartIs index thread Found B) in Run.
    destruct (gp_kphase0_writes index thread fz steps stop final A off Found (ReadyT index thread Found B) Headers Run Stop W)
      as [EA [j [Below Off]]].
    destruct (th_range index thread Found) as [Rl Rb]; pose proof (th_grid index thread Found).
    apply (NotOwned (thread_lane thread) 0%nat (thread_lane thread + Z.of_nat j * T) ltac:(lia) Off).
    rewrite <- (BlockIs index thread Found B).
    split; [lia|split; [lia|left; split; [reflexivity|split; [rewrite EA, gp_ez_is; reflexivity|]]]].
    exists (thread_lane thread + Z.of_nat j * T); split; [lia|split; [|rewrite gp_ez_is, wgoff_ez; ring]].
    rewrite Z.mod_add by lia; apply Z.mod_small; lia.
  - intros Inactive A off; apply NoWrite; intros index thread steps stop final Found B Run Stop W.
    rewrite (StartIs index thread Found B) in Run.
    destruct (gp_kphase0_writes index thread fz steps stop final A off Found (ReadyT index thread Found B) Headers Run Stop W)
      as [_ [j [Below _]]].
    destruct (th_range index thread Found) as [Rl Rb].
    unfold gp_zhi_of in Below; rewrite (BlockIs index thread Found B), Inactive in Below; lia.
  - intros _ Active q i Rq Ri.
    rewrite gp_ez_is in Rq |- *; rewrite wgoff_ez, zoff_zero, !Z.add_0_l.
    destruct (th_range i0 t0 F0) as [_ Rb0].
    destruct (th_cover i0 t0 (q mod T) F0 ltac:(apply Z.mod_pos_bound; lia)) as [index [thread [Found [Bt Lt]]]].
    assert (B : block_of_thread thread = block) by (rewrite (th_block index thread Found), Bt, <- (th_block i0 t0 F0); exact B0).
    pose proof (BlockIs index thread Found B) as Bb.
    destruct (th_range index thread Found) as [Rl _].
    destruct (gp_kphase0 index thread fz Found (ReadyT index thread Found B) Headers)
      as [dz [dW [zdom [wdom [zbase [wbase [steps [envP [_ [Za [Wb [Wa [Run [Events _]]]]]]]]]]]]]].
    rewrite <- (StartIs index thread Found B) in Run.
    pose proof (th_range index thread Found) as [_ Rbt].
    assert (Hz : gp_zhi_of plan (thread_block thread) rows = ge_sz ez)
      by (unfold gp_zhi_of; rewrite Bb, Active, gp_ez_is; reflexivity).
    assert (Qd : q = thread_lane thread + Z.of_nat (Z.to_nat (q / T)) * T).
    { rewrite Lt, Z2Nat.id by (apply Z.div_pos; lia); pose proof (Z.div_mod q T ltac:(lia)); lia. }
    assert (Jk : (Z.to_nat (q / T) < Z.to_nat (ge_sz ez))%nat).
    { assert (q / T <= q) by (apply Z.div_le_upper_bound; [lia|]; clear - Rq T_range; nia).
      assert (0 <= q / T) by (apply Z.div_pos; lia). clear - Rq H H0; lia. }
    assert (Lq : thread_lane thread <= q) by (rewrite Lt; apply Z.mod_le; lia).
    assert (Hk : ge_sz ez - thread_lane thread <= Z.of_nat (Z.to_nat (ge_sz ez)) * T).
    { rewrite Z2Nat.id by lia; clear - Rl Rq T_range; nia. }
    assert (Wr : cell_writes (view_allocation dW) (4 * q + i) (run_events steps) <> []).
    { rewrite Events; intros C.
      pose proof (gp_copy_events_has cfg (plan_context settings thread) (gp_zhi_of plan (thread_block thread) rows) T
        (gp_base_of plan (thread_block thread) ez) dz dW zdom wdom zbase wbase (gp_word_of fz zalloc) ltac:(lia)
        (Z.to_nat (q / T)) (Z.to_nat (ge_sz ez)) (thread_lane thread) ltac:(rewrite <- Qd; lia) Jk ltac:(lia)) as Has.
      rewrite <- Qd in Has.
      assert (In (copy_write cfg (plan_context settings thread) (gp_base_of plan (thread_block thread) ez) dW wdom wbase
        (gp_word_of fz zalloc) q) (cell_writes (view_allocation dW) (4 * q + i) (copy_events cfg (plan_context settings thread)
        (gp_zhi_of plan (thread_block thread) rows) T (gp_base_of plan (thread_block thread) ez) dz dW zdom wdom zbase wbase
        (gp_word_of fz zalloc) (Z.to_nat (ge_sz ez)) (thread_lane thread)))) as I.
      { apply filter_In; split; [exact Has|rewrite gp_copy_write_writes, Nat.eqb_refl; cbn [andb]].
        apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      rewrite C in I; contradiction. }
    rewrite Wa, Bb in Wr.
    rewrite (Written index thread steps _ _ _ _ Found B Run eq_refl Wr).
    (* the copied word *)
    destruct (th_z index thread Found) as [dz' [Ez [zd [zb [_ [_ [_ [_ [_ Zwords]]]]]]]]].
    destruct (Zwords (gp_base_of plan (thread_block thread) ez + q) ltac:(lia)) as [bytes Wm].
    pose proof (gp_word_at_cells memory fz zalloc _ bytes Headers (Same zalloc) Wm) as Wf.
    pose proof (gp_word_at_same _ _ _ _ _ (gp_word_of_at _ _ _ _ Wf) Wf) as Zw.
    destruct (word_at_cells _ _ _ _ Wm) as [_ [Lb [Vb Cm]]].
    assert (Present : fz (view_allocation dW) <> None).
    { destruct (th_w index thread Found) as [dW' [wd [wb [Wb' [_ Wv]]]]].
      rewrite Wb' in Wb; injection Wb as <-.
      destruct (view_at_headers _ _ _ _ _ _ _ _ _ _ Wv Headers) as [a [R _]].
      rewrite (ready_found _ _ _ _ _ _ _ _ R); discriminate. }
    assert (Apart : view_allocation dz <> view_allocation dW).
    { pose proof (th_grid index thread Found); rewrite Za, Wa; destruct z_readonly as [_ W]; apply W; [lia|exact ez_in_wviews]. }
    pose proof (copy_memory_word cfg (gk_e N) (gk_g N) (gk_v N) (ge_base ez) (gpp_z plan) (ge_wview ez)
      (gp_zhi_of plan (thread_block thread) rows) T (gp_base_of plan (thread_block thread) ez) dz dW (gp_word_of fz zalloc)
      copy_distinct ltac:(lia) Apart (Z.to_nat (ge_sz ez)) fz (thread_lane thread) q ltac:(lia) ltac:(rewrite Hz; exact Hk)
      Present ltac:(rewrite Hz; clear - Rq Lq; lia) ltac:(rewrite Qd; replace (thread_lane thread + Z.of_nat (Z.to_nat (q / T)) * T - thread_lane thread)
        with (0 + Z.of_nat (Z.to_nat (q / T)) * T) by ring; rewrite Z.mod_add by lia; reflexivity)) as Wq.
    rewrite Zw, gp_copy_roundtrip in Wq by assumption.
    destruct (word_at_cells _ _ _ _ Wq) as [_ [_ [_ Cq]]].
    rewrite <- Bb, <- Wa.
    pose proof (Cq (Z.to_nat i) ltac:(lia)) as Cqi; pose proof (Cm (Z.to_nat i) ltac:(lia)) as Cmi.
    rewrite Z2Nat.id in Cqi, Cmi by lia.
    replace (4 * (gp_base_of plan (thread_block thread) ez + q) + i) with (4 * (gp_base_of plan (thread_block thread) ez + q) + i) by reflexivity.
    rewrite Cqi, Cmi; reflexivity.
Qed.

End Phase0.
