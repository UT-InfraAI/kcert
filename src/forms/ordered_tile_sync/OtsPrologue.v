(** * Single-thread phase runs for the synchronous double-buffered ordered FP32
    tiled GEMM candidate (KCert #1649 Phase 1).

    For any valid tile geometry and launch thread [(tile, tid)], proves exact
    barrier-to-barrier [phase_run] executions of [ots_structured_body plan]:
    - Phase [0]: setup + prologue window 0 store into buffer 0 + prologue
      window 1 fetch into registers -> stops at [site_prologue] ([loops = []]).
    - Phases [1 .. full] ([kt = 0 .. full - 1]): from frozen buffer [kt mod 2]
      holding window [kt], computes [BK] steps ([gt_window]), stores held
      window [kt + 1] into buffer [(kt + 1) mod 2], fetches window [kt + 2]
      into held registers -> stops at [site_loop] ([loops = [Z.of_nat kt]]).
    - Final phase [full + 1]: exits main loop, runs tail loop ([0 .. rem])
      reading buffer [full mod 2] (yielding [gt_tile_value = gt_chain]),
      stores owned [(r, c)] with [row0 <= r < rows] and [col0 <= c] to
      [C[r * N + c]] (0 writes when [row0 >= rows]), reaches [ThreadFinished]. *)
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
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsStaging OtsNormalized OtsLayout OtsStructured OtsPhaseSteps OtsSetup OtsAddress.
Import ListNotations.
Open Scope Z_scope.

#[local] Hint Unfold
  id_a id_b id_c id_rows id_c_ep id_rows_ep id_count id_as id_bs
  id_zero id_one id_two id_fz id_c32 id_c4 id_c_tiles_n id_c_bm id_c_bn id_c_bk id_c_q id_c_bp
  id_c_m_sub_bm id_c_n_sub_bn id_c_warps_n id_c_wm id_c_wn id_c_ln id_c_akw id_c_bw
  id_c_p id_c_n id_c_ap id_c_bkap id_c_bkbn id_c_bkn
  id_tid id_tile id_trow id_tcol id_row0 id_col0 id_rowb_cmp id_rowb id_colb_cmp id_colb
  id_warp id_lane id_wq id_wr id_wm id_wn id_lm id_ln id_ak id_ar id_bn id_bk
  id_arow id_arowp id_aidx id_bkn_off id_bcol id_bidx id_asak id_as0 id_bsbk id_bs0
  id_lm4 id_fa0 id_ln4 id_fb0 id_full id_rem
  id_main_t id_m_par id_m_ao id_m_bo id_m_nao id_m_nbo id_m_next id_m_next_ok
  id_m_fa id_m_fb id_m_next_k id_m_next_kn id_m_next_aidx id_m_next_bidx id_m_next_ak id_m_next_bk
  id_t_par id_t_ao id_t_bo id_t_fa id_t_fb id_tail_k id_t_ka id_t_kb id_t_fka id_t_fkb
  id_e_sr0 id_e_srl id_e_sc0 id_e_scl
  id_pro0_base id_pro1_base id_pro1_val
  id_main_carry_acc id_main_carry_held id_main_res_acc id_main_res_held
  id_m_store_base id_m_fetch_base id_m_fetch_val
  id_m_a_base id_m_ael id_m_b_base id_m_bel id_m_mul id_m_acc_step
  id_tail_carry_acc id_tail_res_acc id_t_a_base id_t_ael id_t_b_base id_t_bel id_t_mul id_t_acc
  id_e_row_base id_e_col_base : ots_ids.

Ltac id_cbv :=
  cbv [id_a id_b id_c id_rows id_c_ep id_rows_ep id_count id_as id_bs
    id_zero id_one id_two id_fz id_c_bk id_c_n id_c_ap id_c_bn id_c_q id_c_bp
    id_c_bkap id_c_bkbn id_c_bkn id_row0 id_col0 id_rowb id_colb
    id_wm id_wn id_lm4 id_ln4 id_ak id_bk id_aidx id_bcol id_bidx id_as0 id_bs0
    id_fa0 id_fb0 id_full id_rem id_nm_cmp id_nm_sub id_nm
    id_main_t id_m_par id_m_ao id_m_bo id_m_nao id_m_nbo id_m_next id_m_next_ok
    id_m_fa id_m_fb id_m_next_k id_m_next_kn id_m_next_aidx id_m_next_bidx id_m_next_ak id_m_next_bk
    id_t_par id_t_ao id_t_bo id_t_fa id_t_fb id_tail_k id_t_ka id_t_kb id_t_fka id_t_fkb
    id_e_sr0 id_e_srl id_e_sc0 id_e_scl
    id_pro0_base id_pro1_base id_pro1_val
    id_main_carry_acc id_main_carry_held id_main_res_acc id_main_res_held id_steady_res_acc id_steady_res_held
    id_m_store_base id_m_fetch_base id_m_fetch_val
    id_m_a_base id_m_ael id_m_b_base id_m_bel id_m_mul id_m_acc_step
    id_tail_carry_acc id_tail_res_acc id_t_a_base id_t_ael id_t_b_base id_t_bel id_t_mul id_t_acc
    id_e_row_base id_e_col_base id_d id_c_oc id_e_lit id_e_ep].

Ltac id_lia :=
  repeat match goal with
  | x := id_pro0_base _ |- _ => progress unfold x
  | x := id_pro1_base _ |- _ => progress unfold x
  | x := id_m_store_base _ |- _ => progress unfold x
  | x := id_m_fetch_base _ |- _ => progress unfold x
  | x := id_e_row_base _ |- _ => progress unfold x
  | x := id_e_col_base _ _ |- _ => progress unfold x
  end;
  id_cbv;
  first [
    repeat match goal with H : _ |- _ => clear H end; ots_id_facts; lia
  | ots_id_facts; lia
  ].

Ltac split_and := repeat match goal with |- _ /\ _ => split end.

Lemma code_run_items_bounded_in : forall (A : Type) iw cfg context expected types
    (code : A -> list structured_instruction)
    (invariant : list A -> runtime_environment -> byte_memory -> Prop)
    (events : A -> list byte_access_event) bound items env memory,
  (forall done item after e m, items = done ++ item :: after -> invariant done e m ->
    exists steps local final_memory,
      code_run iw cfg context expected types (code item) e m steps local final_memory /\
      run_events steps = events item /\ invariant (done ++ [item]) local final_memory /\ (length steps <= bound)%nat) ->
  invariant [] env memory ->
  exists steps local final_memory,
    code_run iw cfg context expected types (flat_map code items) env memory steps local final_memory /\
    run_events steps = flat_map events items /\ invariant items local final_memory /\ (length steps <= bound * length items)%nat.
Proof. intros A iw cfg context expected types code inv ev bound items env memory HS HI; exact (code_run_items_bounded A iw cfg context expected types code inv ev bound items HS env memory HI). Qed.

(** ** Prologue environment (after [ots_s_setup ++ ots_s_prologue_stage]) *)
Definition ots_held_word (bt : bool) (s : gt_shape) (t : gt_tile) (A B : nat -> Z) (kact tile tid kt q : nat) : Z :=
  if Nat.ltb q (gt_a_count t) then
    gt_stage_a s t A kact tile kt (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q)
  else
    let j := (q - gt_a_count t)%nat in
    gt_stage_b s t B kact tile kt (OtsStaging.ots_b_k bt t tid j) (OtsStaging.ots_b_col bt t tid j).

Definition ots_acc_word (s : gt_shape) (t : gt_tile) (A B : nat -> Z) (kact tile tid m q : nat) : Z :=
  fold_left (gt_window s t A B kact tile (gt_local_row t tid (q / gt_tn t)) (gt_local_col t tid (q mod gt_tn t)))
    (seq 0 m) 0.

Record ots_pro_env (plan : ots_plan) (va vb vc vd vas vbs : memref_descriptor)
    (A B : nat -> Z) (rows kact tile tid : nat) (env : runtime_environment) : Prop := {
  opro_setup : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None);
  opro_base : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs -> env id = env id;
  opro_val : forall q, (q < ots_nl (ots_tile plan))%nat ->
    env (id_pro1_val q) = f32_val (ots_held_word (ots_btr plan) (ots_shape plan) (ots_tile plan) A B kact tile tid 1 q);
  opro_fresh_ctrl : forall id, (100 <= id < (10 * 1000))%nat -> env id = None;
  opro_fresh_hi : forall id, ((100 * 1000) <= id < 106 * 1000 \/ 109 * 1000 <= id)%nat -> env id = None
}.

(** Before the steady-state loop exits, its result identifiers are still free. *)
Definition ots_steady_fresh (env : runtime_environment) : Prop :=
  forall id, ((106 * 1000) <= id < 109 * 1000)%nat -> env id = None.

Definition ots_main_iter_body_env (plan : ots_plan) (va vb vc vd vas vbs : memref_descriptor)
    (A B : nat -> Z) (rows kact tile tid : nat) (penv benv : runtime_environment) (kt : nat) : Prop :=
  (forall q, (q < ots_na (ots_tile plan))%nat ->
     benv (id_m_acc_step (gt_bk (ots_tile plan) - 1) q) =
     f32_val (ots_acc_word (ots_shape plan) (ots_tile plan) A B kact tile tid (S kt) q)) /\
  (forall q, (q < ots_nl (ots_tile plan))%nat ->
     benv (id_m_fetch_val q) =
     f32_val (ots_held_word (ots_btr plan) (ots_shape plan) (ots_tile plan) A B kact tile tid (S (S kt)) q)).

(** ** Canonical stops and continuations
    The main loop is peeled: iterations [kt < full - 2] run in the unguarded
    steady-state loop (barrier [site_steady]), the remaining (at most two)
    iterations run in the guarded loop (barrier [site_loop]). *)
Definition ots_steady_split (full kt : nat) : bool := Nat.ltb kt (full - 2).

Definition ots_after_pro (plan : ots_plan) : structured_region :=
  ots_s_block
    ([ots_s_steady_loop plan; ots_s_main_loop plan] ++ ots_s_tail_setup ++ [ots_s_tail_loop plan] ++ ots_s_epilogue plan)
    (RegionEnd ReturnExit []).

Definition ots_after_steady (plan : ots_plan) : structured_region :=
  ots_s_block
    ([ots_s_main_loop plan] ++ ots_s_tail_setup ++ [ots_s_tail_loop plan] ++ ots_s_epilogue plan)
    (RegionEnd ReturnExit []).

Definition ots_after_main (plan : ots_plan) : structured_region :=
  ots_s_block
    (ots_s_tail_setup ++ [ots_s_tail_loop plan] ++ ots_s_epilogue plan)
    (RegionEnd ReturnExit []).

Definition ots_main_body (plan : ots_plan) : structured_region :=
  ots_s_block
    (ots_s_loop_first plan ++ ots_s_main_store_held plan ++ (ots_s_main_fetch_next plan ++ ots_s_loop_last plan) ++ [ots_s_barrier site_loop])
    (RegionEnd YieldExit (map (id_m_acc_step (gt_bk (ots_tile plan) - 1)) (seq 0 (ots_na (ots_tile plan))) ++
                          map id_m_fetch_val (seq 0 (ots_nl (ots_tile plan))))).

Definition ots_steady_body (plan : ots_plan) : structured_region :=
  ots_s_block
    (ots_s_loop_first plan ++ ots_s_main_store_held plan ++ (ots_s_main_fetch_next_plain plan ++ ots_s_loop_last plan) ++ [ots_s_barrier site_steady])
    (RegionEnd YieldExit (map (id_m_acc_step (gt_bk (ots_tile plan) - 1)) (seq 0 (ots_na (ots_tile plan))) ++
                          map id_m_fetch_val (seq 0 (ots_nl (ots_tile plan))))).

Definition ots_main_yield (plan : ots_plan) : structured_region :=
  RegionEnd YieldExit (map (id_m_acc_step (gt_bk (ots_tile plan) - 1)) (seq 0 (ots_na (ots_tile plan))) ++
                       map id_m_fetch_val (seq 0 (ots_nl (ots_tile plan)))).

Definition ots_main_types (t : gt_tile) : list runtime_type :=
  repeat ots_f32_rt (ots_na t + ots_nl t).

Definition ots_main_parent (plan : ots_plan) (penv : runtime_environment) : region_resume :=
  {| resume_exit := ReturnExit;
     resume_types := [];
     resume_results := map id_main_res_acc (seq 0 (ots_na (ots_tile plan))) ++
                       map id_main_res_held (seq 0 (ots_nl (ots_tile plan)));
     resume_region := ots_after_main plan;
     resume_environment := penv |}.

Definition ots_steady_parent (plan : ots_plan) (penv : runtime_environment) : region_resume :=
  {| resume_exit := ReturnExit;
     resume_types := [];
     resume_results := map id_steady_res_acc (seq 0 (ots_na (ots_tile plan))) ++
                       map id_steady_res_held (seq 0 (ots_nl (ots_tile plan)));
     resume_region := ots_after_steady plan;
     resume_environment := penv |}.

(** Loop-dependent pieces of iteration [kt]. *)
Definition ots_loop_parent (plan : ots_plan) (penv : runtime_environment) (full kt : nat) : region_resume :=
  if ots_steady_split full kt then ots_steady_parent plan penv else ots_main_parent plan penv.

Definition ots_iter_body (plan : ots_plan) (full kt : nat) : structured_region :=
  if ots_steady_split full kt then ots_steady_body plan else ots_main_body plan.

Definition ots_loop_upper (full kt : nat) : nat :=
  if ots_steady_split full kt then (full - 2)%nat else full.

Definition ots_loop_site (full kt : nat) : N :=
  if ots_steady_split full kt then site_steady else site_loop.

Definition ots_main_cont (plan : ots_plan) (penv : runtime_environment) (full kt : nat) : thread_continuation :=
  ResumeLoop
    {| loop_parent := ots_loop_parent plan penv full kt;
       loop_induction := id_main_t;
       loop_arguments := map id_main_carry_acc (seq 0 (ots_na (ots_tile plan))) ++
                         map id_main_carry_held (seq 0 (ots_nl (ots_tile plan)));
       loop_types := ots_main_types (ots_tile plan);
       loop_region := ots_iter_body plan full kt;
       loop_next_index := Z.of_nat kt + 1;
       loop_upper := Z.of_nat (ots_loop_upper full kt);
       loop_step := 1 |}
    FinishThread.

Definition ots_pro_stop (plan : ots_plan) (penv : runtime_environment) : thread_control :=
  ThreadRunning ReturnExit [] (RegionDo (ots_s_barrier site_prologue) (ots_after_pro plan)) penv FinishThread.

Definition ots_pro_next (plan : ots_plan) (penv : runtime_environment) : thread_control :=
  ThreadRunning ReturnExit [] (ots_after_pro plan) penv FinishThread.

Definition ots_loop_stop (plan : ots_plan) (penv : runtime_environment) (full kt : nat) (benv : runtime_environment) : thread_control :=
  ThreadRunning YieldExit (ots_main_types (ots_tile plan))
    (RegionDo (ots_s_barrier (ots_loop_site full kt)) (ots_main_yield plan))
    benv (ots_main_cont plan penv full kt).

Definition ots_loop_next (plan : ots_plan) (penv : runtime_environment) (full kt : nat) (benv : runtime_environment) : thread_control :=
  ThreadRunning YieldExit (ots_main_types (ots_tile plan))
    (ots_main_yield plan)
    benv (ots_main_cont plan penv full kt).

Lemma ots_loop_parent_env : forall plan penv full kt,
  resume_environment (ots_loop_parent plan penv full kt) = penv.
Proof. intros; unfold ots_loop_parent; destruct (ots_steady_split full kt); reflexivity. Qed.

Lemma ots_steady_split_true : forall full kt, (kt < full - 2)%nat -> ots_steady_split full kt = true.
Proof. intros full kt H; apply Nat.ltb_lt; exact H. Qed.

Lemma ots_steady_split_false : forall full kt, (full - 2 <= kt)%nat -> ots_steady_split full kt = false.
Proof. intros full kt H; apply Nat.ltb_ge; exact H. Qed.

Lemma ots_main_cont_loops : forall plan penv full kt,
  active_loop_indices (ots_main_cont plan penv full kt) = [Z.of_nat kt].
Proof.
  intros plan penv full kt; cbn [active_loop_indices ots_main_cont loop_next_index loop_step]; f_equal; lia.
Qed.

(** ** Exact event lists for one thread *)
(** The number of words of the read-only epilogue view: the output channels
    of the convolution when the epilogue is on, otherwise none. *)
Definition ots_d_words (plan : ots_plan) : nat :=
  match ots_ep_on plan with None => 0%nat | Some (_, cs) => oc_out_channels cs end.

Lemma ots_d_words_on : forall plan pos, (pos < ots_d_words plan)%nat -> ots_ep_on plan <> None.
Proof. intros plan pos H E; unfold ots_d_words in H; rewrite E in H; lia. Qed.

Section Events.
Variable plan : ots_plan.
Variable cfg : byte_memory_config.
Variable context : thread_execution_context.
Local Notation owner := (execution_access_context context).
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BK := gt_bk t.
Let BN := gt_bn t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let AP := gt_a_pitch t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let P := gt_pitch s.
Let N := gt_columns s.
Let ACOUNT := gt_a_count t.
Let NL := ots_nl t.

Variables (va vb vc vd vas vbs : memref_descriptor).
Variables (da db dc dd das dbs : memory_domain).
Variables (ba bb bc bd bas bbs : Z).
Variables (A_bytes B_bytes D_bytes : nat -> list Z).
Let A_raw i := word_raw cfg (A_bytes i).
Let B_raw i := word_raw cfg (B_bytes i).
Let D_raw i := word_raw cfg (D_bytes i).
Variables (rows kact tile tid : nat).

Definition ots_read_a_ev (pos : nat) : byte_access_event :=
  word_event owner ReadAccess (view_allocation va) da ba (Z.of_nat pos)
    (flat_load_value Index64 cfg (A_bytes pos)) (A_bytes pos).

Definition ots_read_b_ev (pos : nat) : byte_access_event :=
  word_event owner ReadAccess (view_allocation vb) db bb (Z.of_nat (ots_b_phys plan pos))
    (flat_load_value Index64 cfg (B_bytes pos)) (B_bytes pos).

Definition ots_write_as_ev (pos : nat) (raw : Z) : byte_access_event :=
  word_event owner WriteAccess (view_allocation vas) das bas (Z.of_nat pos)
    (Bits (Integer W32) raw) (flat_store_bytes cfg raw).

Definition ots_write_bs_ev (pos : nat) (raw : Z) : byte_access_event :=
  word_event owner WriteAccess (view_allocation vbs) dbs bbs (Z.of_nat pos)
    (Bits (Integer W32) raw) (flat_store_bytes cfg raw).

Definition ots_read_as_ev (pos : nat) (raw : Z) : byte_access_event :=
  word_event owner ReadAccess (view_allocation vas) das bas (Z.of_nat pos)
    (flat_load_value Index64 cfg (flat_store_bytes cfg raw)) (flat_store_bytes cfg raw).

Definition ots_read_bs_ev (pos : nat) (raw : Z) : byte_access_event :=
  word_event owner ReadAccess (view_allocation vbs) dbs bbs (Z.of_nat pos)
    (flat_load_value Index64 cfg (flat_store_bytes cfg raw)) (flat_store_bytes cfg raw).

Definition ots_read_d_ev (pos : nat) : byte_access_event :=
  word_event owner ReadAccess (view_allocation vd) dd bd (Z.of_nat pos)
    (flat_load_value Index64 cfg (D_bytes pos)) (D_bytes pos).

Definition ots_write_c_ev (pos : nat) (raw : Z) : byte_access_event :=
  word_event owner WriteAccess (view_allocation vc) dc bc (Z.of_nat pos)
    (Bits (Integer W32) raw) (flat_store_bytes cfg raw).

Definition ots_fetch_item_events (kt q : nat) : list byte_access_event :=
  if Nat.ltb q ACOUNT then
    let k := (kt * BK + OtsStaging.ots_a_k t tid q)%nat in
    let gidx := gt_a_index s (gt_row_base s t tile + OtsStaging.ots_a_row t tid q) k in
    if Nat.ltb k kact then [ots_read_a_ev gidx] else []
  else
    let j := (q - ACOUNT)%nat in
    let k := (kt * BK + OtsStaging.ots_b_k BT t tid j)%nat in
    let gidx := gt_b_index s (gt_row_base s t tile) k (gt_col_base s t tile + OtsStaging.ots_b_col BT t tid j) in
    if Nat.ltb k kact then [ots_read_b_ev gidx] else [].

Definition ots_store_item_events (buf kt q : nat) : list byte_access_event :=
  if Nat.ltb q ACOUNT then
    let sidx := (buf * (BK * AP) + OtsStaging.ots_a_shared t tid q)%nat in
    [ots_write_as_ev sidx (ots_held_word BT s t A_raw B_raw kact tile tid kt q)]
  else
    let j := (q - ACOUNT)%nat in
    let sidx := (buf * (BK * BP) + OtsStaging.ots_b_shared BT t tid j)%nat in
    [ots_write_bs_ev sidx (ots_held_word BT s t A_raw B_raw kact tile tid kt q)].

Definition ots_pro0_item_events (q : nat) : list byte_access_event :=
  ots_fetch_item_events 0 q ++ ots_store_item_events 0 0 q.

Definition ots_phase0_events : list byte_access_event :=
  flat_map ots_pro0_item_events (seq 0 NL) ++ flat_map (ots_fetch_item_events 1) (seq 0 NL).

Definition ots_k_read_events (kt k : nat) : list byte_access_event :=
  let buf := (kt mod 2)%nat in
  flat_map (fun g => flat_map (fun lane_el =>
    let e := (4 * g + lane_el)%nat in
    let rho := gt_local_row t tid e in
    let sidx := (buf * (BK * AP) + k * AP + rho)%nat in
    [ots_read_as_ev sidx (gt_stage_a s t A_raw kact tile kt k rho)]) (seq 0 4)) (seq 0 (TM / 4)) ++
  flat_map (fun g => flat_map (fun lane_el =>
    let e := (4 * g + lane_el)%nat in
    let gam := gt_local_col t tid e in
    let sidx := (buf * (BK * BP) + k * BP + gam)%nat in
    [ots_read_bs_ev sidx (gt_stage_b s t B_raw kact tile kt k gam)]) (seq 0 4)) (seq 0 (TN / 4)).

Definition ots_main_events (kt : nat) : list byte_access_event :=
  let reads := flat_map (ots_k_read_events kt) (seq 0 BK) in
  let moves := flat_map (ots_store_item_events ((S kt) mod 2) (S kt)) (seq 0 NL) ++
               flat_map (ots_fetch_item_events (S (S kt))) (seq 0 NL) in
  if ots_late plan then moves ++ reads else reads ++ moves.

Definition ots_tail_events : list byte_access_event :=
  flat_map (ots_k_read_events (kact / BK)) (seq 0 (kact mod BK)).

(** The published word of row [r] with accumulator [val]: [val] itself, or
    the epilogue word with the view word of channel [r mod oc_out_channels]. *)
Definition ots_ep_out (r : nat) (val : Z) : Z :=
  match ots_ep_on plan with
  | None => val
  | Some (ep, cs) => ote_word ep val (D_raw (r mod oc_out_channels cs))
  end.

(** The view read of an active row. *)
Definition ots_epilogue_d_events (r : nat) : list byte_access_event :=
  match ots_ep_on plan with
  | None => []
  | Some (_, cs) => [ots_read_d_ev (r mod oc_out_channels cs)]
  end.

Definition ots_epilogue_col_events (i j : nat) : list byte_access_event :=
  let r := (gt_row_base s t tile + gt_local_row t tid i)%nat in
  let c := (gt_col_base s t tile + gt_local_col t tid j)%nat in
  if Nat.leb (gt_col0 s t tile) c then
    [ots_write_c_ev (r * N + c) (ots_ep_out r (gt_tile_value s t A_raw B_raw kact tile (gt_local_row t tid i) (gt_local_col t tid j)))]
  else [].

Definition ots_epilogue_row_events (i : nat) : list byte_access_event :=
  let r := (gt_row_base s t tile + gt_local_row t tid i)%nat in
  if Nat.leb (gt_row0 s t tile) r && Nat.ltb r rows then
    ots_epilogue_d_events r ++ flat_map (ots_epilogue_col_events i) (seq 0 TN)
  else [].

Definition ots_epilogue_events : list byte_access_event :=
  flat_map ots_epilogue_row_events (seq 0 TM).

Definition ots_final_events : list byte_access_event :=
  ots_tail_events ++ ots_epilogue_events.

(** When a block is inactive ([rows <= gt_row0 s t tile]), the epilogue produces 0 memory writes. *)
Lemma ots_epilogue_inactive :
  (rows <= gt_row0 s t tile)%nat ->
  ots_epilogue_events = [].
Proof.
  intros Hinact; unfold ots_epilogue_events.
  assert (Hgen : forall xs, (forall i, In i xs -> ots_epilogue_row_events i = []) -> flat_map ots_epilogue_row_events xs = []).
  { induction xs as [|x xs IH]; intros Hall; [reflexivity|].
    cbn [flat_map]; rewrite (Hall x (or_introl eq_refl)); apply IH; intros y Hy; apply Hall; right; exact Hy. }
  apply Hgen; intros i _; unfold ots_epilogue_row_events.
  destruct (Nat.leb_spec (gt_row0 s t tile) (gt_row_base s t tile + gt_local_row t tid i)); [|reflexivity].
  destruct (Nat.ltb_spec (gt_row_base s t tile + gt_local_row t tid i) rows); [lia | reflexivity].
Qed.

End Events.

(** ** Memory readiness predicates *)
Section MemoryReady.
Variable plan : ots_plan.
Variable cfg : byte_memory_config.
Variable owner : access_context.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let AP := gt_a_pitch t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.

Definition ots_a_ready (va : memref_descriptor) (da : memory_domain) (ba ea : Z)
    (A_bytes : nat -> list Z) (mem : byte_memory) : Prop :=
  view_at Index64 cfg owner ReadAccess mem va ea da ba /\
  forall i, (i < ots_a_words plan)%nat -> word_at mem (view_allocation va) (Z.of_nat i) (A_bytes i).

Definition ots_b_ready (vb : memref_descriptor) (db : memory_domain) (bb eb : Z)
    (B_bytes : nat -> list Z) (kact : nat) (mem : byte_memory) : Prop :=
  view_at Index64 cfg owner ReadAccess mem vb eb db bb /\
  forall i, (i < ots_b_words plan kact)%nat -> word_at mem (view_allocation vb) (Z.of_nat (ots_b_phys plan i)) (B_bytes i).

(** The epilogue's read-only view: readable over its extent, which covers
    every output channel, and holding the words [D_bytes]. *)
Definition ots_d_ready (vd : memref_descriptor) (dd : memory_domain) (bd ed : Z)
    (D_bytes : nat -> list Z) (mem : byte_memory) : Prop :=
  match ots_ep_on plan with
  | None => True
  | Some (_, cs) =>
      view_at Index64 cfg owner ReadAccess mem vd ed dd bd /\ Z.of_nat (oc_out_channels cs) <= ed /\
      forall i, (i < oc_out_channels cs)%nat -> word_at mem (view_allocation vd) (Z.of_nat i) (D_bytes i)
  end.

Definition ots_c_ready (vc : memref_descriptor) (dc : memory_domain) (bc ec : Z)
    (mem : byte_memory) : Prop :=
  view_at Index64 cfg owner WriteAccess mem vc ec dc bc.

Definition ots_scratch_ready (vas vbs : memref_descriptor) (das dbs : memory_domain) (bas bbs : Z)
    (mem : byte_memory) : Prop :=
  view_at Index64 cfg owner ReadAccess mem vas (Z.of_nat (gt_a_scratch t)) das bas /\
  view_at Index64 cfg owner WriteAccess mem vas (Z.of_nat (gt_a_scratch t)) das bas /\
  view_at Index64 cfg owner ReadAccess mem vbs (Z.of_nat (ots_b_scratch BT t)) dbs bbs /\
  view_at Index64 cfg owner WriteAccess mem vbs (Z.of_nat (ots_b_scratch BT t)) dbs bbs.

Definition ots_buf_ready (vas vbs : memref_descriptor) (A_raw B_raw : nat -> Z)
    (kact tile kt : nat) (mem : byte_memory) : Prop :=
  let buf := (kt mod 2)%nat in
  (forall k rho, (k < BK)%nat -> (rho < BM)%nat ->
     word_at mem (view_allocation vas) (Z.of_nat (buf * (BK * AP) + k * AP + rho))
       (flat_store_bytes cfg (gt_stage_a s t A_raw kact tile kt k rho))) /\
  (forall k gam, (k < BK)%nat -> (gam < BN)%nat ->
     word_at mem (view_allocation vbs) (Z.of_nat (buf * (BK * BP) + k * BP + gam))
       (flat_store_bytes cfg (gt_stage_b s t B_raw kact tile kt k gam))).

End MemoryReady.

(** ** Reads of one staged word *)
Section WordReads.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Local Notation owner := (execution_access_context context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.

Lemma segment_guarded_read : forall expected types cond res ld view idx fz (flag : bool)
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
Proof.
  intros expected types cond res ld view idx fz flag desc ext dom base pos bytes env memory
    Hcond Hview Hidx Hfz Hres Hld Hready.
  destruct flag.
  - destruct (Hready eq_refl) as [Hv [Hpos Hw]].
    exists (None :: [Some (word_event owner ReadAccess (view_allocation desc) dom base (Z.of_nat pos) (flat_load_value Index64 cfg bytes) bytes)] ++ [None]).
    repeat split; [| cbn [app length]; lia].
    apply code_run_single; intros rest.
    eapply segment_choice_f32 with (flag := true) (raw := word_raw cfg bytes);
      [exact checked | exact Hcond | | | apply word_raw_ok | exact Hres].
    + eapply segment_word_load; [exact checked | exact Hv | exact Hpos | exact Hview | exact Hidx | exact Hw | apply bind_fresh_extend; exact Hld].
    + rewrite extend_same, flat_load_binding_word_raw; reflexivity.
  - exists (None :: [] ++ [None]); repeat split; [| cbn [app length]; lia].
    apply code_run_single; intros rest.
    eapply segment_choice_f32 with (flag := false) (raw := 0);
      [exact checked | exact Hcond | apply segment_refl | exact Hfz | exact raw_ok_zero | exact Hres].
Qed.

(** A staged word of [B]: the address code, the guard code [middle], and the load. *)
Variable plan : ots_plan.
Let s := ots_shape plan.
Let t := ots_tile plan.
Variables (tile kact : nat).
Hypothesis Hops : ots_operands_ok plan kact.
Hypothesis Geometry : gt_geometry s t.
Hypothesis Hkact_le : (kact <= gt_pitch s)%nat.
Hypothesis HM_bd : Z.of_nat (gt_rows_cap s) < 2^30.
Hypothesis HN_bd : Z.of_nat (gt_columns s) < 2^30.
Variables (vb : memref_descriptor) (db : memory_domain) (bb eb : Z) (B_bytes : nat -> list Z).
Hypothesis Heb : Z.of_nat (ots_b_size plan kact) <= eb.

Definition ots_b_word_index (k gam : nat) : nat := gt_b_index s (gt_row_base s t tile) k (gt_col_base s t tile + gam).

Lemma ots_b_word_ready : forall k gam memory, (k < kact)%nat -> (gam < gt_bn t)%nat ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  let pos := ots_b_addr plan (gt_row_base s t tile) k (gt_col_base s t tile + gam) in
  ots_b_phys plan (ots_b_word_index k gam) = pos /\
  0 <= Z.of_nat pos < eb /\ word_at memory (view_allocation vb) (Z.of_nat pos) (B_bytes (ots_b_word_index k gam)).
Proof.
  intros k gam memory K Gam [_ Words]; cbv zeta; destruct Hops as [Layout Count].
  pose proof (gt_row_window s t Geometry tile) as [_ Rw]; pose proof (gt_col_window s t Geometry tile) as [_ Cw].
  pose proof (gg_bm0 _ _ Geometry) as Bm0.
  assert (Same : ots_b_phys plan (ots_b_word_index k gam) = ots_b_addr plan (gt_row_base s t tile) k (gt_col_base s t tile + gam))
    by (apply (ots_b_index plan Layout); fold s; lia).
  assert (Inside : (ots_b_word_index k gam < ots_b_words plan kact)%nat)
    by (apply (ots_b_index_bound plan Layout); fold s; first [exact Count | lia]).
  pose proof (ots_b_phys_bound plan Layout kact _ Inside) as Phys.
  rewrite <- Same; split; [reflexivity | split; [lia | exact (Words _ Inside)]].
Qed.

Section OneWord.
Variables (expected : region_exit) (types : list runtime_type).
Variables (b base goff coff column linear k gam : nat).
Variables (middle : list structured_instruction) (middle_steps : list (option byte_access_event)) (values : nat -> option runtime_binding).
Variables (env : runtime_environment) (memory : byte_memory).
Hypothesis Hb : (100 <= b)%nat.
Hypothesis Hbase : base <> b.
Hypothesis Hfresh : forall id, (b <= id < b + 32)%nat -> env id = None.
Hypothesis Hlin : env base = index_val (Z.of_nat linear).
Hypothesis Hlin_bd : Z.of_nat (linear + goff) < 2^62.
Hypothesis Hlin_eq : (linear + goff = ots_b_off plan (gt_row_base s t tile) +
  ots_b_lin (ots_btr plan) (gt_columns s) (gt_b_pitch (gt_operands s)) k (column + coff))%nat.
Hypothesis Hcol : env id_bcol = index_val (Z.of_nat column).
Hypothesis Hcol_eq : (column + coff = gt_col_base s t tile + gam)%nat.
Hypothesis Hgam : (gam < gt_bn t)%nat.
Hypothesis Hconv : ots_conv_env plan (gt_row_base s t tile) env.
Hypothesis Hk : Z.of_nat k < 2^31.
Hypothesis Hterm : ots_conv plan <> None -> values 3%nat = index_val (Z.of_nat k).
Hypothesis Hev : run_events middle_steps = [].
Hypothesis Hview : env (ots_view_b plan) = Some (FloatingMemrefBinding Binary32 vb).
Hypothesis Hready : ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory.
Hypothesis Hmiddle : forall e1, (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
  exists e2, code_run Index64 cfg context expected types middle e1 memory middle_steps e2 memory /\
    (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = values o) /\
    (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id).

Lemma ots_b_word_address : exists steps e3,
  code_run Index64 cfg context expected types (ots_s_b_address plan b base (Z.of_nat goff) middle (Z.of_nat coff)) env memory steps e3 memory /\
  run_events steps = [] /\ (length steps <= length middle_steps + ots_address_fuel)%nat /\
  e3 (b + 1)%nat = index_val (Z.of_nat (ots_b_addr plan (gt_row_base s t tile) k (gt_col_base s t tile + gam))) /\
  (forall o, (2 <= o <= 8)%nat -> e3 (b + o)%nat = values o) /\
  (forall id, (id < b \/ b + 32 <= id)%nat -> e3 id = env id).
Proof.
  destruct Hops as [Layout _].
  pose proof (gt_row_window s t Geometry tile) as [_ Rw]; pose proof (gt_col_window s t Geometry tile) as [_ Cw].
  rewrite <- Hcol_eq.
  apply (ots_b_address_run plan cfg limits launch checked Layout expected types b base goff coff column linear (gt_row_base s t tile) k middle middle_steps values env memory);
    try assumption; try (fold s; lia); intros _; exact Hlin_eq.
Qed.

Lemma ots_b_guarded_word : forall fl, (fl = 4 \/ fl = 5)%nat ->
  values fl = flag_val (Nat.ltb k kact) -> values (fl + 1)%nat = None -> values (fl + 2)%nat = None -> env id_fz = f32_val 0 ->
  exists steps env',
    code_run Index64 cfg context expected types
      (ots_s_b_address plan b base (Z.of_nat goff) middle (Z.of_nat coff) ++
       [IfInstruction (b + fl)%nat [(b + (fl + 1))%nat] [ots_f32_rt]
         (RegionDo (LoadInstruction (b + (fl + 2))%nat (ots_view_b plan) [(b + 1)%nat]) (RegionEnd YieldExit [(b + (fl + 2))%nat]))
         (RegionEnd YieldExit [id_fz])]) env memory steps env' memory /\
    run_events steps = (if Nat.ltb k kact then [ots_read_b_ev plan cfg context vb db bb B_bytes (ots_b_word_index k gam)] else []) /\
    (length steps <= length middle_steps + ots_address_fuel + 3)%nat /\
    env' (b + (fl + 1))%nat = f32_val (if Nat.ltb k kact then word_raw cfg (B_bytes (ots_b_word_index k gam)) else 0) /\
    (forall o, (fl + 2 <= o <= 8)%nat -> env' (b + o)%nat = values o) /\
    (forall id, (id < b \/ b + 32 <= id)%nat -> env' id = env id).
Proof.
  intros fl Hfl Vfl V1 V2 Hfz; destruct ots_b_word_address as [st [e3 [R3 [E3 [L3 [A3 [V3 S3]]]]]]].
  destruct (segment_guarded_read expected types (b + fl)%nat (b + (fl + 1))%nat (b + (fl + 2))%nat (ots_view_b plan) (b + 1)%nat id_fz
    (Nat.ltb k kact) vb eb db bb (ots_b_addr plan (gt_row_base s t tile) k (gt_col_base s t tile + gam)) (B_bytes (ots_b_word_index k gam)) e3 memory)
    as [sif [Rif [Eif Lif]]].
  - rewrite V3 by lia; exact Vfl.
  - rewrite S3 by (pose proof (ots_views_small plan); lia); exact Hview.
  - exact A3.
  - rewrite S3 by (unfold id_fz; lia); exact Hfz.
  - rewrite V3 by lia; exact V1.
  - rewrite V3 by lia; exact V2.
  - intros Lt; apply Nat.ltb_lt in Lt; destruct (ots_b_word_ready k gam memory Lt Hgam Hready) as [_ Ready].
    split; [exact (proj1 Hready) | exact Ready].
  - eexists _, _; split; [eapply code_run_app; [exact R3 | exact Rif]|]; split; [|split; [|split; [|split]]].
    + rewrite run_events_app, E3, Eif; cbn [app]; destruct (Nat.ltb_spec k kact) as [Lt|]; [|reflexivity].
      unfold ots_read_b_ev; rewrite (proj1 (ots_b_word_ready k gam memory Lt Hgam Hready)); reflexivity.
    + rewrite length_app; lia.
    + apply extend_same.
    + intros o Ho; rewrite extend_other by lia; apply V3; lia.
    + intros id Hid; rewrite extend_other by lia; apply S3; exact Hid.
Qed.

Lemma ots_b_plain_word : (k < kact)%nat -> values 6%nat = None ->
  exists steps env',
    code_run Index64 cfg context expected types
      (ots_s_b_address plan b base (Z.of_nat goff) middle (Z.of_nat coff) ++ [LoadInstruction (b + 6)%nat (ots_view_b plan) [(b + 1)%nat]])
      env memory steps env' memory /\
    run_events steps = [ots_read_b_ev plan cfg context vb db bb B_bytes (ots_b_word_index k gam)] /\
    (length steps <= length middle_steps + ots_address_fuel + 1)%nat /\
    env' (b + 6)%nat = f32_val (word_raw cfg (B_bytes (ots_b_word_index k gam))) /\
    (forall id, (id < b \/ b + 32 <= id)%nat -> env' id = env id).
Proof.
  intros Lt V6; destruct ots_b_word_address as [st [e3 [R3 [E3 [L3 [A3 [V3 S3]]]]]]].
  destruct (ots_b_word_ready k gam memory Lt Hgam Hready) as [Same [Inside Word]].
  eexists _, _; split; [eapply code_run_app; [exact R3 | apply code_run_single; intros rest;
    eapply segment_word_load; [exact checked | exact (proj1 Hready) | exact Inside
      | rewrite S3 by (pose proof (ots_views_small plan); lia); exact Hview | exact A3 | exact Word
      | rewrite flat_load_binding_word_raw; apply bind_fresh_extend; rewrite V3 by lia; exact V6]]|].
  split; [|split; [|split]].
  - rewrite run_events_app, E3; unfold ots_read_b_ev; rewrite Same; reflexivity.
  - rewrite length_app; cbn [length]; lia.
  - apply extend_same.
  - intros id Hid; rewrite extend_other by lia; apply S3; exact Hid.
Qed.
End OneWord.
End WordReads.

(** ** Fuel bounds per phase *)
Definition ots_pro0_fuel (t : gt_tile) : nat := (31 * ots_nl t)%nat.
Definition ots_pro1_fuel (t : gt_tile) : nat := (29 * ots_nl t)%nat.
Definition ots_phase0_fuel (t : gt_tile) : nat := (ots_setup_fuel + ots_pro0_fuel t + ots_pro1_fuel t)%nat.
Definition ots_k_step_fuel (t : gt_tile) : nat := (3 * gt_tm t + 3 * gt_tn t + 2 * ots_na t)%nat.
Definition ots_main_fuel (t : gt_tile) : nat :=
  (3 + 9 + gt_bk t * ots_k_step_fuel t + 4 * ots_nl t + 6 + 30 * ots_nl t)%nat.
Definition ots_final_fuel (t : gt_tile) : nat :=
  (2 + 5 + 1 + gt_bk t * (5 + ots_k_step_fuel t) + 20 + gt_tm t * (10 + 23 * gt_tn t) + 1)%nat.
Definition ots_phase_fuel (t : gt_tile) : nat :=
  (ots_phase0_fuel t + ots_main_fuel t + ots_final_fuel t)%nat.

(** ** Main single-thread phase run proofs *)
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

Lemma G_geom : gt_geometry s t.
Proof. exact (gt_validb_geometry s t Hvalid). Qed.

Lemma OSG : ots_staging_geometry s t.
Proof. exact (ots_staging_geometry_of_valid s t limit Hvalid Hprint). Qed.

Lemma TF :
  (0 < LM /\ LM <= 32 /\ 0 < LN /\ LN <= 32 /\ 0 < WM /\ 0 < WN /\
   0 < TM /\ TM mod 4 = 0 /\ TM <= 32 /\
   0 < TN /\ TN mod 4 = 0 /\ TN <= 32 /\
   0 < BM /\ 0 < BN /\ 0 < BK /\ BK <= 64 /\
   BM <= M /\ BN <= N /\
   32 <= gt_threads t /\ gt_threads t <= 1024 /\
   NA <= 128 /\ 0 < gt_grid s t)%nat.
Proof. exact (ots_valid_tile_facts s t limit Hvalid Hprint (ots_layout_shift plan (proj1 Hops))). Qed.

Lemma Hkact_bd : Z.of_nat kact < 2^30.
Proof. lia. Qed.

Lemma Hbm_bd : Z.of_nat BM < 2^30.
Proof. pose proof TF; lia. Qed.

Lemma Hbn_bd : Z.of_nat BN < 2^30.
Proof. pose proof TF; lia. Qed.

Lemma Hap_bd : Z.of_nat AP < 2^30 + 4.
Proof. pose proof Hbm_bd; unfold AP, gt_a_pitch, gt_apad; fold BM; lia. Qed.

Lemma Htiles_n_pos : (0 < gt_tiles_n s t)%nat.
Proof. pose proof TF; unfold gt_tiles_n; apply Nat.div_str_pos; lia. Qed.

Lemma Hwarps_n_pos : (0 < gt_warps_n t)%nat.
Proof. pose proof (gg_bn _ _ G_geom); pose proof (gg_bn0 _ _ G_geom); destruct (gt_warps_n t); lia. Qed.

Lemma Hrow_base_eq : gt_row_base s t tile = Nat.min (gt_row0 s t tile) (M - BM).
Proof. unfold gt_row_base; rewrite (ots_layout_shift plan (proj1 Hops) : gt_batch_shift (gt_operands s) = false); reflexivity. Qed.

Lemma Hrow0_eq : gt_row0 s t tile = (gt_tile_row s t tile * BM)%nat.
Proof. unfold gt_row0; rewrite (ots_layout_shift plan (proj1 Hops) : gt_batch_shift (gt_operands s) = false); reflexivity. Qed.

Lemma Hrow_base_le : (gt_row_base s t tile + BM <= M)%nat.
Proof. pose proof (gt_row_window s t G_geom tile); lia. Qed.

Lemma Hcol_base_le : (gt_col_base s t tile + BN <= N)%nat.
Proof. pose proof (gt_col_window s t G_geom tile); lia. Qed.

Lemma Habase_le : (ots_a_base plan tile + BM <= M)%nat.
Proof. pose proof Hrow_base_le; pose proof (ots_a_base_le plan tile : (ots_a_base plan tile <= gt_row_base s t tile)%nat); lia. Qed.

Lemma Ha_index_eq : forall rho k, (rho < BM)%nat ->
  gt_a_index s (gt_row_base s t tile + rho) k = ((ots_a_base plan tile + rho) * P + k)%nat.
Proof. exact (ots_a_index plan (proj1 Hops) G_geom tile). Qed.

Lemma Ha_index_lt : forall rho k, (rho < BM)%nat -> (k < kact)%nat ->
  ((ots_a_base plan tile + rho) * P + k < ots_a_words plan)%nat.
Proof.
  intros rho k Rho K; rewrite <- Ha_index_eq by exact Rho.
  apply (ots_a_index_bound plan (proj1 Hops) G_geom); [exact Rho | apply (Nat.lt_le_trans _ _ _ K); exact Hkact_le].
Qed.

Lemma Hfull_bk_le : (FULL * BK <= kact)%nat.
Proof. pose proof TF; unfold FULL; pose proof (Nat.div_mod_eq kact BK); lia. Qed.

Lemma Hfull_le : (FULL <= kact)%nat.
Proof. pose proof TF; unfold FULL; apply Nat.Div0.div_le_upper_bound; destruct BK; lia. Qed.

Lemma Hfull_bk_rem : (FULL * BK + REM = kact)%nat.
Proof. pose proof TF; unfold FULL, REM; pose proof (Nat.div_mod_eq kact BK); lia. Qed.

Lemma Hrem_lt : (REM < BK)%nat.
Proof. pose proof TF; unfold REM; apply Nat.mod_upper_bound; lia. Qed.

Lemma gt_stage_a_ok : forall kt k rho, raw_ok (gt_stage_a s t A_raw kact tile kt k rho).
Proof. intros kt k rho; unfold gt_stage_a; destruct (Nat.ltb (kt * gt_bk t + k) kact); [apply word_raw_ok | exact raw_ok_zero]. Qed.

Lemma gt_stage_b_ok : forall kt k gam, raw_ok (gt_stage_b s t B_raw kact tile kt k gam).
Proof. intros kt k gam; unfold gt_stage_b; destruct (Nat.ltb (kt * gt_bk t + k) kact); [apply word_raw_ok | exact raw_ok_zero]. Qed.

Lemma ots_held_word_ok : forall kt q, raw_ok (ots_held_word BT s t A_raw B_raw kact tile tid kt q).
Proof.
  intros kt q; unfold ots_held_word.
  destruct (Nat.ltb q (gt_a_count t)); [apply gt_stage_a_ok | apply gt_stage_b_ok].
Qed.

Lemma ots_acc_word_ok : forall m q, raw_ok (ots_acc_word s t A_raw B_raw kact tile tid m q).
Proof.
  intros m q; unfold ots_acc_word; apply gt_windows_raw_ok; try assumption; intros; apply word_raw_ok.
Qed.

Lemma Hbkap_bd : Z.of_nat (BK * AP) < 2^37.
Proof. pose proof TF; pose proof Hap_bd; rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat AP <= 64 * Z.of_nat AP) by (apply Z.mul_le_mono_nonneg_r; lia); lia. Qed.

Lemma Hbkbn_bd : Z.of_nat (BK * BP) < 2^37.
Proof.
  pose proof TF; pose proof Hbn_bd; pose proof (ots_bp_range BT t) as Bp; fold BN BP in Bp.
  rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat BP <= 64 * Z.of_nat BP) by (apply Z.mul_le_mono_nonneg_r; lia); lia.
Qed.

Lemma Hbt_ok : ots_bt_ok BT t.
Proof. exact (ots_layout_bt_ok plan (proj1 Hops)). Qed.

(** The linear index of a staged [B] word stays below [2^62]. *)
Lemma Hblin_bd : forall k c, Z.of_nat k < 2^31 -> (c < N)%nat ->
  Z.of_nat (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k c) < 2^62.
Proof.
  intros k c K C; apply (ots_b_off_lin_bound plan kact tile); [exact Hops | exact G_geom | lia | exact HN_bd | lia].
Qed.

Lemma Hbkn_bd : Z.of_nat (BK * N) < 2^37.
Proof. pose proof TF; rewrite Nat2Z.inj_mul; assert (Z.of_nat BK * Z.of_nat N <= 64 * Z.of_nat N) by (apply Z.mul_le_mono_nonneg_r; lia); lia. Qed.

Lemma Hmp_bd : Z.of_nat (M * P) < 2^62.
Proof. rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia. Qed.

Lemma Hkn_bd : Z.of_nat (kact * N) < 2^62.
Proof. rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia. Qed.

Lemma nat_mul_add_lt : forall a b c d : nat, (a + 1 <= c -> b < d -> a * d + b < c * d)%nat.
Proof. intros a b c d H1 H2; assert (H : ((a + 1) * d <= c * d)%nat) by (apply Nat.mul_le_mono_r; exact H1); rewrite Nat.mul_add_distr_r, Nat.mul_1_l in H; lia. Qed.

Lemma mul_lt_2_60 : forall a b : Z, 0 <= a < 2^30 -> 0 <= b < 2^30 -> a * b < 2^60.
Proof. intros a b Ha Hb; clear -Ha Hb; nia. Qed.

Lemma Z_ltb_nat : forall a b : nat, (Z.of_nat a <? Z.of_nat b) = (a <? b)%nat.
Proof. intros a b; destruct (Z.ltb_spec (Z.of_nat a) (Z.of_nat b)); destruct (Nat.ltb_spec a b); lia || reflexivity. Qed.

Lemma Z_leb_nat : forall a b : nat, (Z.of_nat a <=? Z.of_nat b) = (a <=? b)%nat.
Proof. intros a b; destruct (Z.leb_spec (Z.of_nat a) (Z.of_nat b)); destruct (Nat.leb_spec a b); lia || reflexivity. Qed.

(** ** 2. Prologue stage ([ots_s_prologue_stage]) *)

Lemma segment_guarded_load : forall expected types cond res ld view idx fz (flag : bool)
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

Lemma ots_pro0_item_run : forall expected types q env memory,
  (q < NL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  (forall id, (id_pro0_base q <= id)%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  exists steps env' memory',
    code_run Index64 cfg context expected types (ots_s_pro0_item plan q) env memory steps env' memory' /\
    run_events steps = ots_pro0_item_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid q /\
    (length steps <= 31)%nat /\
    memory_headers_equal memory memory' /\
    ots_a_ready plan cfg owner va da ba ea A_bytes memory' /\
    ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory' /\
    ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory' /\
    (forall id, (id < id_pro0_base q)%nat \/ (id_pro0_base (S q) <= id)%nat -> env' id = env id).
Proof.
  intros expected types q env memory Hq Hset Hfr Ha Hb Hsc.
  pose proof TF as Htf; pose proof OSG as Hosg; pose proof Hrow_base_le as Hrb_le; pose proof Habase_le as Hab_le; pose proof (ots_views_small plan) as Hviews; pose proof Hcol_base_le as Hcb_le.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hpro_lo : ((10 * 1000 + 2) <= id_pro0_base q)%nat) by (unfold id_pro0_base; lia).
  unfold ots_s_pro0_item, ots_pro0_item_events, ots_fetch_item_events, ots_store_item_events, ots_held_word.
  fold s t BM BN BK AP AKW APR BW BQ M N P ACOUNT NL; rewrite ?tc_fast_z_spec.
  set (b := id_pro0_base q) in *.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - (* A item *)
    destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [Hak_lt [Har_lt Hash_lt]].
    rewrite Ha_index_eq by exact Har_lt.
    assert (Hgoff_bd : Z.of_nat (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW) < 2^62).
    { assert (H1 : (OtsNormalized.ots_a_row t q * APR <= BM)%nat) by (unfold OtsNormalized.ots_a_row, OtsStaging.ots_a_row in *; lia).
      assert (H2 : (ots_a_group t q * AKW <= BK)%nat) by (unfold ots_a_group, OtsStaging.ots_a_k in *; lia).
      pose proof Hbm_bd; rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (OtsNormalized.ots_a_row t q * APR)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
    assert (Hgidx_eq : ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW +
                        (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW))%nat =
                       ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q))%nat).
    { unfold OtsStaging.ots_a_row, OtsStaging.ots_a_k, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR BK; ring. }
    assert (Hk_eq : (tid mod AKW + ots_a_group t q * AKW)%nat = (0 * BK + OtsStaging.ots_a_k t tid q)%nat).
    { unfold OtsStaging.ots_a_k, ots_a_group; fold AKW BK; lia. }
    assert (Hsidx_eq : ((tid mod AKW) * AP + tid / AKW +
                        (OtsNormalized.ots_a_row t q * APR + ots_a_group t q * AKW * AP))%nat =
                       (0 * (BK * AP) + OtsStaging.ots_a_shared t tid q)%nat).
    { unfold OtsStaging.ots_a_shared, OtsStaging.ots_a_k, OtsStaging.ots_a_row, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR AP BK; ring. }
    assert (Hval_ok : raw_ok (gt_stage_a s t A_raw kact tile 0 (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q))).
    { apply gt_stage_a_ok. }
    assert (Hgidx_bd : Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q)) < 2^62).
    { rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (ots_a_base plan tile + OtsStaging.ots_a_row t tid q)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
    set (raw := gt_stage_a s t A_raw kact tile 0 (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q)).
    set (sidx := (0 * (BK * AP) + OtsStaging.ots_a_shared t tid q)%nat).
    assert (Hsidx_lt : (sidx < gt_a_scratch t)%nat) by (unfold sidx, gt_a_scratch; fold BK AP; lia).
    assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkap_bd; unfold sidx in *; lia).
    destruct Ha as [Hva_view Hva_words].
    destruct Hsc as [Has_r [Has_w [Hbs_r Hbs_w]]].
    set (e5 := extend (extend (extend (extend (extend env b (ScalarBinding (Bits Index (Z.of_nat (OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW)))))
      (b + 1)%nat (ScalarBinding (Bits Index (Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q))))))
      (b + 2)%nat (ScalarBinding (Bits Index (Z.of_nat (ots_a_group t q * AKW)))))
      (b + 3)%nat (ScalarBinding (Bits Index (Z.of_nat (0 * BK + OtsStaging.ots_a_k t tid q)))))
      (b + 4)%nat (ScalarBinding (Bits (Integer W1) (flag_value (0 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat)))).
    destruct (segment_guarded_load expected types (b + 4)%nat (b + 5)%nat (b + 6)%nat (ots_view_a plan) (b + 1)%nat id_fz
      (0 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat va ea da ba
      ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q))
      (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q)))
      e5 memory) as [sif [Hrif [Heif Hlif]]].
    + unfold e5; apply extend_same.
    + unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget (ots_view_a plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_a _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + unfold e5; repeat rewrite extend_other by lia; apply extend_same.
    + unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia.
    + unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia.
    + intros Hlt; apply Nat.ltb_lt in Hlt; assert (Hgidx_lt : ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q) < ots_a_words plan)%nat) by (apply Ha_index_lt; first [exact Har_lt | lia]).
      split; [exact Hva_view | split; [lia | apply Hva_words; exact Hgidx_lt]].
    + assert (Hraw_eq : (if (0 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat then word_raw cfg (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (0 * BK + OtsStaging.ots_a_k t tid q))) else 0) = raw).
      { unfold raw, gt_stage_a; rewrite Ha_index_eq by exact Har_lt; reflexivity. }
      rewrite Hraw_eq in Hrif.
      eexists; eexists; exists (store_word memory (view_allocation vas) (Z.of_nat sidx) (flat_store_bytes cfg raw)).
      split_and.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | apply Hfr; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite <- (Hget id_aidx ltac:(id_lia)); exact (oset_aidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold s t AKW APR P; rewrite <- Nat2Z.inj_add, Hgidx_eq; lia | rewrite extend_other by lia; apply Hfr; lia] |].
        fold s t AKW APR P; rewrite <- Nat2Z.inj_add, Hgidx_eq.
        eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_ak ltac:(id_lia)); exact (oset_ak _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t AKW; rewrite <- Nat2Z.inj_add, Hk_eq; lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        fold t AKW; rewrite <- Nat2Z.inj_add, Hk_eq.
        eapply code_run_cons; [intros rest; eapply segment_ult; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        rewrite Z_ltb_nat; fold e5.
        eapply code_run_cons; [exact (fun rest => Hrif rest) |].
        eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | unfold sidx in Hsidx_bd; lia | unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget id_as0 ltac:(id_lia)); exact (oset_as0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t AKW AP; rewrite <- Nat2Z.inj_add, Hsidx_eq; fold sidx; lia | unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia] |].
        fold t AKW AP; rewrite <- Nat2Z.inj_add, Hsidx_eq.
        apply code_run_single; intros rest.
        eapply segment_word_store; [exact checked | exact Has_w | fold t; lia | exact Hval_ok | unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget id_as ltac:(right; left; reflexivity)); exact (oset_as _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | repeat rewrite extend_other by lia; apply extend_same].
      * rewrite !run_events_app, Heif; cbn [run_events]; destruct (Nat.ltb_spec (0 * BK + OtsStaging.ots_a_k t tid q) kact); reflexivity.
      * rewrite !length_app; cbn [length]; rewrite ?length_app; cbn [length]; lia.
      * apply store_word_headers.
      * split; [eapply view_at_headers; [exact Hva_view | apply store_word_headers] |].
        intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hva_words; exact Hi].
      * destruct Hb as [Hvb_view Hvb_words]; split; [eapply view_at_headers; [exact Hvb_view | apply store_word_headers] |].
        intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hvb_words; exact Hi].
      * repeat split; eapply view_at_headers; try apply store_word_headers; eassumption.
      * intros id Hid; unfold e5, b, id_pro0_base in *; repeat rewrite extend_other by lia; reflexivity.
  - (* B item *)
    set (j := (q - ACOUNT)%nat).
    assert (Hj_lt : (j < BCOUNT)%nat) by (unfold j, NL, ots_nl in *; lia).
    destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [Hbk_lt [Hbc_lt Hbsh_lt]].
    fold BK BN BP in Hbk_lt, Hbc_lt, Hbsh_lt.
    pose proof (ots_bp_range BT t) as Hbp; fold BN BP in Hbp.
    assert (Hk_eq : (ots_bk0 BT t tid + ots_b_koff BT t j)%nat = (0 * BK + OtsStaging.ots_b_k BT t tid j)%nat).
    { unfold OtsStaging.ots_b_k; lia. }
    assert (Hcol_eq : (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j = gt_col_base s t tile + OtsStaging.ots_b_col BT t tid j)%nat)
      by (unfold OtsStaging.ots_b_col; lia).
    assert (Hsidx_eq : (ots_bk0 BT t tid * BP + ots_bc0 BT t tid +
                        (ots_b_koff BT t j * BP + ots_b_coff BT t j))%nat =
                       (0 * (BK * BP) + OtsStaging.ots_b_shared BT t tid j)%nat).
    { unfold BP; rewrite ots_b_shared_split; lia. }
    assert (Hval_ok : raw_ok (gt_stage_b s t B_raw kact tile 0 (OtsStaging.ots_b_k BT t tid j) (OtsStaging.ots_b_col BT t tid j))).
    { apply gt_stage_b_ok. }
    set (raw := gt_stage_b s t B_raw kact tile 0 (OtsStaging.ots_b_k BT t tid j) (OtsStaging.ots_b_col BT t tid j)).
    set (sidx := (0 * (BK * BP) + OtsStaging.ots_b_shared BT t tid j)%nat).
    assert (Hsidx_lt : (sidx < ots_b_scratch BT t)%nat) by (unfold sidx; rewrite ots_b_scratch_eq; fold BK BP; lia).
    assert (Hsidx_bd : Z.of_nat sidx < 2^62) by (pose proof Hbkbn_bd; unfold sidx in *; lia).
    set (k := (0 * BK + OtsStaging.ots_b_k BT t tid j)%nat) in *.
    set (linear := (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid))%nat).
    assert (Hlin_eq : (linear + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j) =
      ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j))%nat).
    { unfold linear; rewrite <- Nat.add_assoc, ots_b_lin_add, Hk_eq; reflexivity. }
    destruct (ots_b_guarded_word cfg limits launch checked plan tile kact Hops G_geom Hkact_le HM_bd HN_bd vb db bb eb B_bytes Heb
      expected types b id_bidx (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) (ots_b_coff BT t j) (gt_col_base s t tile + ots_bc0 BT t tid)
      linear k (OtsStaging.ots_b_col BT t tid j)
      [ots_s_const_idx (b + 2)%nat (Z.of_nat (ots_b_koff BT t j)); ots_s_binop (b + 3)%nat Add id_bk (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count]
      [None; None; None] (ots_guard_values (ots_b_koff BT t j) k (Nat.ltb k kact)) env memory) with (fl := 4%nat)
      as [sb [e5 [R5 [E5 [L5 [V5 [F5 S5]]]]]]].
    all: try (cbn [ots_guard_values Nat.add]; reflexivity).
    all: try exact Hb.
    + unfold b, id_pro0_base; lia.
    + unfold b, id_pro0_base, id_bidx; lia.
    + intros id Hid; apply Hfr; lia.
    + rewrite <- (Hget id_bidx ltac:(id_lia)); exact (oset_bidx _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + rewrite Hlin_eq, Hcol_eq; apply Hblin_bd; [unfold k; lia |].
      pose proof (gt_col_window s t G_geom tile) as [_ Cw']; fold BN N in Cw'; lia.
    + exact Hlin_eq.
    + rewrite <- (Hget id_bcol ltac:(id_lia)); exact (oset_bcol _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + exact Hcol_eq.
    + exact Hbc_lt.
    + eapply ots_conv_env_ext; [exact (oset_conv _ _ _ _ _ _ _ _ _ _ _ _ Hset) | intros id Hid; symmetry; apply Hget; left; exact Hid].
    + unfold k; lia.
    + rewrite <- (Hget (ots_view_b plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_b _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + intros e1 Same; replace k with (ots_bk0 BT t tid + ots_b_koff BT t j)%nat by (unfold k; exact Hk_eq).
      apply (ots_guard_run cfg limits launch checked expected types b id_bk (ots_bk0 BT t tid) (ots_b_koff BT t j) kact env e1 memory);
        [ unfold b, id_pro0_base; lia | id_lia | intros id Hid; apply Hfr; lia
        | rewrite <- (Hget id_bk ltac:(id_lia)); exact (oset_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset)
        | rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset)
        | rewrite Hk_eq; lia | lia | exact Same ].
    + lia.
    + rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + change (f32_val (if (k <? kact)%nat then word_raw cfg (B_bytes (ots_b_word_index plan tile k (OtsStaging.ots_b_col BT t tid j))) else 0)) with (f32_val raw) in V5.
      destruct Hsc as [Has_r [Has_w [Hbs_r Hbs_w]]].
      exists (sb ++ [None] ++ [None] ++ [Some (ots_write_bs_ev cfg context vbs dbs bbs sidx raw)]); eexists.
      exists (store_word memory (view_allocation vbs) (Z.of_nat sidx) (flat_store_bytes cfg raw)).
      split_and.
      * match goal with |- context [?x ++ ?i :: ?r] => replace (x ++ i :: r) with ((x ++ [i]) ++ r) by (rewrite <- app_assoc; reflexivity) end.
        eapply code_run_app; [exact R5|].
        eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | fold t BT BP; pose proof Hsidx_eq; unfold sidx in Hsidx_bd; lia | rewrite F5 by lia; reflexivity] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite S5 by (unfold b; id_lia); rewrite <- (Hget id_bs0 ltac:(id_lia)); exact (oset_bs0 _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t BT BP; rewrite <- Nat2Z.inj_add, Hsidx_eq; fold sidx; lia | rewrite extend_other by lia; rewrite F5 by lia; reflexivity] |].
        fold t BT BP; rewrite <- Nat2Z.inj_add, Hsidx_eq.
        apply code_run_single; intros rest.
        eapply segment_word_store; [exact checked | exact Hbs_w | fold t BT BP; pose proof Hsidx_lt; unfold sidx in *; lia | exact Hval_ok | rewrite !extend_other by id_lia; rewrite S5 by (unfold b; id_lia); rewrite <- (Hget id_bs ltac:(right; right; reflexivity)); exact (oset_bs _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | rewrite !extend_other by lia; exact V5].
      * rewrite run_events_app, E5; cbn [app run_events]; reflexivity.
      * rewrite length_app; unfold ots_address_fuel in L5; cbn [length app] in *; lia.
      * apply store_word_headers.
      * destruct Ha as [Hva_view Hva_words]; split; [eapply view_at_headers; [exact Hva_view | apply store_word_headers] |].
        intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hva_words; exact Hi].
      * destruct Hb as [Hvb_view Hvb_words]; split; [eapply view_at_headers; [exact Hvb_view | apply store_word_headers] |].
        intros i Hi; apply word_at_store_other; [apply store_bytes_shape | left; auto | apply Hvb_words; exact Hi].
      * repeat split; eapply view_at_headers; try apply store_word_headers; eassumption.
      * intros id Hid; unfold b, id_pro0_base in *; rewrite !extend_other by lia; apply S5; lia.
Qed.

Lemma ots_pro1_item_run : forall expected types q env memory,
  (q < NL)%nat ->
  ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
    (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) ->
  (forall id, (id_pro1_base q <= id)%nat -> env id = None) ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_pro1_item plan q) env memory steps env' memory /\
    run_events steps = ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid 1 q /\
    (length steps <= 29)%nat /\
    env' (id_pro1_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid 1 q) /\
    (forall id, (id < id_pro1_base q)%nat \/ (id_pro1_base (S q) <= id)%nat -> env' id = env id).
Proof.
  intros expected types q env memory Hq Hset Hfr Ha Hb.
  pose proof TF as Htf; pose proof OSG as Hosg; pose proof Hrow_base_le as Hrb_le; pose proof Habase_le as Hab_le; pose proof (ots_views_small plan) as Hviews; pose proof Hcol_base_le as Hcb_le.
  assert (Hget : forall id, (id < 100)%nat \/ id = id_as \/ id = id_bs ->
    (if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then env id else None) = env id).
  { intros id [H | [-> | ->]]; [rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  assert (Hpro_lo : ((60 * 1000) <= id_pro1_base q)%nat) by (unfold id_pro1_base; lia).
  unfold ots_s_pro1_item, ots_fetch_item_events, ots_held_word.
  fold s t BM BN BK AP AKW APR BW BQ M N P ACOUNT NL; rewrite ?tc_fast_z_spec.
  set (b := id_pro1_base q) in *.
  destruct (Nat.ltb_spec q ACOUNT) as [Hqa | Hqb].
  - destruct (ots_a_bounds s t limit tid q Hvalid Hprint Htid_lt Hqa) as [Hak_lt [Har_lt _]].
    rewrite Ha_index_eq by exact Har_lt.
    assert (Hgoff_bd : Z.of_nat (BK + OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW) < 2^62).
    { assert (H1 : (OtsNormalized.ots_a_row t q * APR <= BM)%nat) by (unfold OtsNormalized.ots_a_row, OtsStaging.ots_a_row in *; lia).
      assert (H2 : (ots_a_group t q * AKW <= BK)%nat) by (unfold ots_a_group, OtsStaging.ots_a_k in *; lia).
      pose proof Hbm_bd; rewrite !Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (OtsNormalized.ots_a_row t q * APR)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
    assert (Hgidx_eq : ((ots_a_base plan tile + tid / AKW) * P + tid mod AKW +
                        (BK + OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW))%nat =
                       ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q))%nat).
    { unfold OtsStaging.ots_a_row, OtsStaging.ots_a_k, OtsNormalized.ots_a_row, ots_a_group; fold AKW APR BK; ring. }
    assert (Hk_eq : (tid mod AKW + (BK + ots_a_group t q * AKW))%nat = (1 * BK + OtsStaging.ots_a_k t tid q)%nat).
    { unfold OtsStaging.ots_a_k, ots_a_group; fold AKW BK; lia. }
    assert (Hgidx_bd : Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q)) < 2^62).
    { rewrite Nat2Z.inj_add, Nat2Z.inj_mul; pose proof (mul_lt_2_60 (Z.of_nat (ots_a_base plan tile + OtsStaging.ots_a_row t tid q)) (Z.of_nat P) ltac:(lia) ltac:(lia)); lia. }
    set (raw := gt_stage_a s t A_raw kact tile 1 (OtsStaging.ots_a_k t tid q) (OtsStaging.ots_a_row t tid q)).
    assert (Hval_ok : raw_ok raw) by (apply gt_stage_a_ok).
    destruct Ha as [Hva_view Hva_words].
    set (e5 := extend (extend (extend (extend (extend env b (ScalarBinding (Bits Index (Z.of_nat (BK + OtsNormalized.ots_a_row t q * APR * P + ots_a_group t q * AKW)))))
      (b + 1)%nat (ScalarBinding (Bits Index (Z.of_nat ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q))))))
      (b + 2)%nat (ScalarBinding (Bits Index (Z.of_nat (BK + ots_a_group t q * AKW)))))
      (b + 3)%nat (ScalarBinding (Bits Index (Z.of_nat (1 * BK + OtsStaging.ots_a_k t tid q)))))
      (b + 4)%nat (ScalarBinding (Bits (Integer W1) (flag_value (1 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat)))).
    destruct (segment_guarded_load expected types (b + 4)%nat (b + 5)%nat (b + 6)%nat (ots_view_a plan) (b + 1)%nat id_fz
      (1 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat va ea da ba
      ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q))
      (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q)))
      e5 memory) as [sif [Hrif [Heif Hlif]]].
    + unfold e5; apply extend_same.
    + unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget (ots_view_a plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_a _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + unfold e5; repeat rewrite extend_other by lia; apply extend_same.
    + unfold e5; repeat rewrite extend_other by id_lia; rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia.
    + unfold e5; repeat rewrite extend_other by lia; apply Hfr; lia.
    + intros Hlt; apply Nat.ltb_lt in Hlt; assert (Hgidx_lt : ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q) < ots_a_words plan)%nat) by (apply Ha_index_lt; first [exact Har_lt | lia]).
      split; [exact Hva_view | split; [lia | apply Hva_words; exact Hgidx_lt]].
    + assert (Hraw_eq : (if (1 * BK + OtsStaging.ots_a_k t tid q <? kact)%nat then word_raw cfg (A_bytes ((ots_a_base plan tile + OtsStaging.ots_a_row t tid q) * P + (1 * BK + OtsStaging.ots_a_k t tid q))) else 0) = raw).
      { unfold raw, gt_stage_a; rewrite Ha_index_eq by exact Har_lt; reflexivity. }
      rewrite Hraw_eq in Hrif.
      eexists; eexists; split_and.
      * eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | apply Hfr; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by id_lia; rewrite <- (Hget id_aidx ltac:(id_lia)); exact (oset_aidx _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold s t AKW APR P; rewrite <- Nat2Z.inj_add, Hgidx_eq; lia | rewrite extend_other by lia; apply Hfr; lia] |].
        fold s t AKW APR P; rewrite <- Nat2Z.inj_add, Hgidx_eq.
        eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_ak ltac:(id_lia)); exact (oset_ak _ _ _ _ _ _ _ _ _ _ _ _ Hset) | apply extend_same | lia | lia | fold t AKW; rewrite <- Nat2Z.inj_add, Hk_eq; lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        fold t AKW; rewrite <- Nat2Z.inj_add, Hk_eq.
        eapply code_run_cons; [intros rest; eapply segment_ult; [exact checked | apply extend_same | repeat rewrite extend_other by id_lia; rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset) | lia | lia | repeat rewrite extend_other by lia; apply Hfr; lia] |].
        rewrite Z_ltb_nat; fold e5; exact Hrif.
      * rewrite !run_events_app, Heif; cbn [run_events]; destruct (Nat.ltb_spec (1 * BK + OtsStaging.ots_a_k t tid q) kact); reflexivity.
      * rewrite !length_app; cbn [length]; rewrite ?length_app; cbn [length]; lia.
      * unfold id_pro1_val, b, id_pro1_base; apply extend_same.
      * intros id Hid; unfold e5, b, id_pro1_base in *; repeat rewrite extend_other by lia; reflexivity.
  - set (j := (q - ACOUNT)%nat).
    assert (Hj_lt : (j < BCOUNT)%nat) by (unfold j, NL, ots_nl in *; lia).
    destruct (ots_b_bounds BT s t limit tid j Hvalid Hprint Hbt_ok Htid_lt Hj_lt) as [Hbk_lt [Hbc_lt _]].
    fold BK BN BP in Hbk_lt, Hbc_lt.
    assert (Hk_eq : (ots_bk0 BT t tid + (BK + ots_b_koff BT t j))%nat = (1 * BK + OtsStaging.ots_b_k BT t tid j)%nat).
    { unfold OtsStaging.ots_b_k; lia. }
    assert (Hcol_eq : (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j = gt_col_base s t tile + OtsStaging.ots_b_col BT t tid j)%nat)
      by (unfold OtsStaging.ots_b_col; lia).
    set (raw := gt_stage_b s t B_raw kact tile 1 (OtsStaging.ots_b_k BT t tid j) (OtsStaging.ots_b_col BT t tid j)).
    assert (Hval_ok : raw_ok raw) by (apply gt_stage_b_ok).
    set (k := (1 * BK + OtsStaging.ots_b_k BT t tid j)%nat) in *.
    set (linear := (ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q (ots_bk0 BT t tid) (gt_col_base s t tile + ots_bc0 BT t tid))%nat).
    assert (Hlin_eq : (linear + (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) =
      ots_b_off plan (gt_row_base s t tile) + ots_b_lin BT N Q k (gt_col_base s t tile + ots_bc0 BT t tid + ots_b_coff BT t j))%nat).
    { unfold linear; rewrite ots_b_lin_kstep1, <- Nat.add_assoc, ots_b_lin_add; fold BK.
      replace (ots_bk0 BT t tid + (BK + ots_b_koff BT t j))%nat with k by (symmetry; exact Hk_eq); reflexivity. }
    destruct (ots_b_guarded_word cfg limits launch checked plan tile kact Hops G_geom Hkact_le HM_bd HN_bd vb db bb eb B_bytes Heb
      expected types b id_bidx (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) (ots_b_coff BT t j)
      (gt_col_base s t tile + ots_bc0 BT t tid) linear k (OtsStaging.ots_b_col BT t tid j)
      [ots_s_const_idx (b + 2)%nat (Z.of_nat (BK + ots_b_koff BT t j)); ots_s_binop (b + 3)%nat Add id_bk (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count]
      [None; None; None] (ots_guard_values (BK + ots_b_koff BT t j) k (Nat.ltb k kact)) env memory) with (fl := 4%nat)
      as [sb [e5 [R5 [E5 [L5 [V5 [F5 S5]]]]]]].
    all: try (cbn [ots_guard_values Nat.add]; reflexivity).
    all: try exact Hb.
    + unfold b, id_pro1_base; lia.
    + unfold b, id_pro1_base, id_bidx; lia.
    + intros id Hid; apply Hfr; lia.
    + rewrite <- (Hget id_bidx ltac:(id_lia)); exact (oset_bidx _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + rewrite Hlin_eq, Hcol_eq; apply Hblin_bd; [unfold k; lia |].
      pose proof (gt_col_window s t G_geom tile) as [_ Cw']; fold BN N in Cw'; lia.
    + exact Hlin_eq.
    + rewrite <- (Hget id_bcol ltac:(id_lia)); exact (oset_bcol _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + exact Hcol_eq.
    + exact Hbc_lt.
    + eapply ots_conv_env_ext; [exact (oset_conv _ _ _ _ _ _ _ _ _ _ _ _ Hset) | intros id Hid; symmetry; apply Hget; left; exact Hid].
    + unfold k; lia.
    + rewrite <- (Hget (ots_view_b plan) ltac:(pose proof (ots_views_small plan); left; lia)); exact (oset_b _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + intros e1 Same; replace k with (ots_bk0 BT t tid + (BK + ots_b_koff BT t j))%nat by (unfold k; exact Hk_eq).
      apply (ots_guard_run cfg limits launch checked expected types b id_bk (ots_bk0 BT t tid) (BK + ots_b_koff BT t j) kact env e1 memory);
        [ unfold b, id_pro1_base; lia | id_lia | intros id Hid; apply Hfr; lia
        | rewrite <- (Hget id_bk ltac:(id_lia)); exact (oset_bk _ _ _ _ _ _ _ _ _ _ _ _ Hset)
        | rewrite <- (Hget id_count ltac:(id_lia)); exact (oset_count _ _ _ _ _ _ _ _ _ _ _ _ Hset)
        | rewrite Hk_eq; lia | lia | exact Same ].
    + lia.
    + rewrite <- (Hget id_fz ltac:(id_lia)); exact (oset_fz _ _ _ _ _ _ _ _ _ _ _ _ Hset).
    + exists sb, e5; split_and.
      * exact R5.
      * exact E5.
      * unfold ots_address_fuel in L5; cbn [length] in L5; lia.
      * exact V5.
      * intros id Hid; apply S5; unfold b, id_pro1_base in *; lia.
Qed.

Theorem ots_phase0_run : forall env memory,
  ots_seed_env plan va vb vc vd vas vbs rows kact env ->
  ots_a_ready plan cfg owner va da ba ea A_bytes memory ->
  ots_b_ready plan cfg owner vb db bb eb B_bytes kact memory ->
  ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs memory ->
  exists steps final_memory penv,
    phase_run Index64 cfg context
      (ThreadRunning ReturnExit [] (ots_structured_body plan) env FinishThread)
      memory steps (ots_pro_stop plan penv) final_memory /\
    run_events steps = ots_phase0_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid /\
    (length steps <= ots_phase0_fuel t)%nat /\
    memory_headers_equal memory final_memory /\
    ots_pro_env plan va vb vc vd vas vbs A_raw B_raw rows kact tile tid penv /\
    ots_steady_fresh penv.
Proof.
  intros env memory Hseed Ha Hb Hsc.
  destruct (ots_setup_run plan limit cfg limits launch checked width tile tid rows kact va vb vc vd vas vbs ReturnExit [] env memory Htid_id Htile_id Hvalid Hprint (proj1 Hops) Htile_lt Htid_lt Hrows_le Hkact_le HM_bd HN_bd HP_bd Hgrid_bd Hseed) as [s1 [senv [Hrun1 [Hev1 [Hlen1 Hset]]]]].
  (* Run pro0 *)
  set (inv0 := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    (forall id, (id < (10 * 1000 + 2))%nat -> e id = senv id) /\
    (forall id, (id_pro0_base (length done) <= id)%nat -> e id = None) /\
    memory_headers_equal memory m /\
    ots_a_ready plan cfg owner va da ba ea A_bytes m /\
    ots_b_ready plan cfg owner vb db bb eb B_bytes kact m /\
    ots_scratch_ready plan cfg owner vas vbs das dbs bas bbs m).
  assert (Hpro0 : exists s2 e2 m2,
    code_run Index64 cfg context ReturnExit [] (flat_map (ots_s_pro0_item plan) (seq 0 NL)) senv memory s2 e2 m2 /\
    run_events s2 = flat_map (ots_pro0_item_events plan cfg context va vb vas vbs da db das dbs ba bb bas bbs A_bytes B_bytes kact tile tid) (seq 0 NL) /\
    inv0 (seq 0 NL) e2 m2 /\ (length s2 <= 31 * length (seq 0 NL))%nat).
  { eapply code_run_items_bounded with (invariant := inv0) (bound := 31%nat).
    - intros done q after e m Hsplit [Hlo [Hfr [Hhd [Ha' [Hb' Hsc']]]]].
      destruct (seq_split 0 NL done q after Hsplit) as [Hq [Hlen _]].
      assert (Hq_eq : q = length done) by lia; subst q.
      assert (Hset' : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
        (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e id else None)).
      { eapply ots_setup_env_ext; [exact Hset | intros id].
        destruct (Nat.ltb_spec id 100) as [H1 | H1]; [rewrite Hlo by lia; reflexivity|].
        destruct (Nat.eqb_spec id id_as) as [-> | H2]; [rewrite Hlo by (unfold id_as; lia); reflexivity|].
        destruct (Nat.eqb_spec id id_bs) as [-> | H3]; [rewrite Hlo by (unfold id_bs; lia); reflexivity|].
        symmetry; apply (oset_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hset); lia. }
      destruct (ots_pro0_item_run ReturnExit [] (length done) e m Hlen Hset' Hfr Ha' Hb' Hsc')
        as [st [e' [m' [Hr [He [Hl [Hm [Ha'' [Hb'' [Hsc'' Hkeep]]]]]]]]]].
      exists st, e', m'; unfold inv0; split_and; try assumption.
      + intros id Hid; rewrite Hkeep by (unfold id_pro0_base; lia); apply Hlo; exact Hid.
      + intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
        rewrite Hkeep by (right; exact Hid); apply Hfr; unfold id_pro0_base in *; lia.
      + intros id; rewrite Hhd, Hm; reflexivity.
    - unfold inv0, memory_headers_equal; split_and; try assumption; try (intros; reflexivity).
      intros id Hid; apply (oset_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hset); unfold id_pro0_base, id_as, id_bs in *; lia. }
  destruct Hpro0 as [s2 [e2 [m2 [Hrun2 [Hev2 [[Hlo2 [Hfr2 [Hhd2 [Ha2 [Hb2 _]]]]] Hlen2]]]]]].
  rewrite length_seq in Hlen2.
  (* Run pro1 *)
  set (inv1 := fun (done : list nat) (e : runtime_environment) (m : byte_memory) =>
    m = m2 /\
    (forall id, (id < (60 * 1000))%nat -> e id = e2 id) /\
    (forall id, (id_pro1_base (length done) <= id)%nat -> e id = None) /\
    (forall q, (q < length done)%nat -> e (id_pro1_val q) = f32_val (ots_held_word BT s t A_raw B_raw kact tile tid 1 q))).
  assert (Hpro1 : exists s3 e3 m3,
    code_run Index64 cfg context ReturnExit [] (flat_map (ots_s_pro1_item plan) (seq 0 NL)) e2 m2 s3 e3 m3 /\
    run_events s3 = flat_map (ots_fetch_item_events plan cfg context va vb da db ba bb A_bytes B_bytes kact tile tid 1) (seq 0 NL) /\
    inv1 (seq 0 NL) e3 m3 /\ (length s3 <= 29 * length (seq 0 NL))%nat).
  { eapply code_run_items_bounded with (invariant := inv1) (bound := 29%nat).
    - intros done q after e m Hsplit [-> [Hlo [Hfr Hvals]]].
      destruct (seq_split 0 NL done q after Hsplit) as [Hq [Hlen _]].
      assert (Hq_eq : q = length done) by lia; subst q.
      assert (Hset' : ots_setup_env plan va vb vc vd vas vbs rows kact tile tid
        (fun id => if Nat.ltb id 100 || Nat.eqb id id_as || Nat.eqb id id_bs then e id else None)).
      { eapply ots_setup_env_ext; [exact Hset | intros id].
        destruct (Nat.ltb_spec id 100) as [H1 | H1]; [rewrite Hlo, Hlo2 by lia; reflexivity|].
        destruct (Nat.eqb_spec id id_as) as [-> | H2]; [rewrite Hlo, Hlo2 by (unfold id_as; lia); reflexivity|].
        destruct (Nat.eqb_spec id id_bs) as [-> | H3]; [rewrite Hlo, Hlo2 by (unfold id_bs; lia); reflexivity|].
        symmetry; apply (oset_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hset); lia. }
      destruct (ots_pro1_item_run ReturnExit [] (length done) e m2 Hlen Hset' Hfr Ha2 Hb2)
        as [st [e' [Hr [He [Hl [Hval Hkeep]]]]]].
      exists st, e', m2; unfold inv1; split_and; try assumption; try reflexivity.
      + intros id Hid; rewrite Hkeep by (unfold id_pro1_base; lia); apply Hlo; exact Hid.
      + intros id Hid; rewrite length_app in Hid; cbn [length] in Hid; rewrite Nat.add_1_r in Hid.
        rewrite Hkeep by (right; exact Hid); apply Hfr; unfold id_pro1_base in *; lia.
      + intros q Hql; rewrite length_app in Hql; cbn [length] in Hql.
        destruct (Nat.eq_dec q (length done)) as [-> | Hne]; [exact Hval|].
        rewrite Hkeep by (left; unfold id_pro1_val, id_pro1_base; lia); apply Hvals; lia.
    - unfold inv1; split_and; try reflexivity; [intros id Hid; apply Hfr2; rewrite length_seq; unfold id_pro0_base, id_pro1_base in *; lia | intros q Hq; cbn in Hq; lia]. }
  destruct Hpro1 as [s3 [e3 [m3 [Hrun3 [Hev3 [[-> [Hlo3 [Hfr3 Hvals3]]] Hlen3]]]]]].
  rewrite length_seq in Hlen3, Hvals3, Hfr3.
  exists (s1 ++ s2 ++ s3), m2, e3.
  split_and.
  - unfold ots_structured_body, ots_s_block, ots_pro_stop, ots_after_pro.
    rewrite !fold_right_app; cbn [fold_right].
    unfold ots_s_prologue_stage; rewrite fold_right_app.
    apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [apply Hrun1|].
    apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [apply Hrun2|].
    apply Hrun3.
  - rewrite !run_events_app, Hev1, Hev2, Hev3; reflexivity.
  - rewrite !length_app; unfold ots_phase0_fuel, ots_pro0_fuel, ots_pro1_fuel; fold NL; lia.
  - exact Hhd2.
  - constructor.
    + eapply ots_setup_env_ext; [exact Hset | intros id].
      destruct (Nat.ltb_spec id 100) as [H1 | H1]; [rewrite Hlo3, Hlo2 by lia; reflexivity|].
      destruct (Nat.eqb_spec id id_as) as [-> | H2]; [rewrite Hlo3, Hlo2 by (unfold id_as; lia); reflexivity|].
      destruct (Nat.eqb_spec id id_bs) as [-> | H3]; [rewrite Hlo3, Hlo2 by (unfold id_bs; lia); reflexivity|].
      symmetry; apply (oset_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hset); lia.
    + intros; reflexivity.
    + exact Hvals3.
    + intros id Hid; rewrite Hlo3, Hlo2 by lia; apply (oset_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hset); unfold id_as, id_bs; lia.
    + intros id Hid; apply Hfr3; unfold id_pro1_base; lia.
  - intros id Hid; apply Hfr3; unfold id_pro1_base; lia.
Qed.

(** ** 3. Main loop body ([ots_s_main_compute], [ots_s_main_store_held], [ots_s_main_fetch_next]) *)


End ThreadRuns.
