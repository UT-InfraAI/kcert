From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering AddressBinding FixedViews RankedLayout PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild WordMemory WordCells ViewAccess PhaseViews.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.GridInit.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnIndex RnnEnv RnnSeg1 RnnSeg3 RnnSeg4
  RnnCheck RnnPhaseLayout RnnPhaseThread RnnPhaseCells RnnFootSlots RnnFootPairs RnnPrologue RnnPrologue2 RnnPrologue3
  RnnPrologue4 RnnPhasePlan.
From Kcert.Forms.rnn_persistent Require Import RnnFinalPrelude RnnGruPhaseThread RnnGruPhasePlan.
Import ListNotations.
Open Scope Z_scope.
Section Prelude.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Bodies : rnn_bodies_ok dims = true.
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
Hypothesis GXB : z (rd_gx_b dims) = D * (4 * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Variable threads : list barrier_thread.
Variable M : byte_memory.
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtCN : D * B * H <= ext id_cn.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = 4 * U * B * SL.
Hypothesis ExtACT : ext id_act = 4 * U * B.
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) RnnGruSeg4.cell_ins [rd_cell_h dims].
Local Notation rnn_thread := (rnn_thread dims dirs G settings M env desc ext dom base valloc).
Hypothesis Pool : forall i th, nth_error threads i = Some th -> rnn_thread th.
Hypothesis Cover : forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
  exists i th, nth_error threads i = Some th /\ blk_of th = b /\ tid_of th = t.
Hypothesis Unique : forall i j th th', nth_error threads i = Some th -> nth_error threads j = Some th' ->
  blk_of th = blk_of th' -> tid_of th = tid_of th' -> i = j.
Hypothesis Contexts : forall th, In th threads ->
  check_bound_launch_context limits (settings_shape settings) (launch th) = Returned tt.

Local Notation bN th := (block_of_thread th).
Local Notation start := (start dims G settings threads M env desc dom base).
Local Notation tf := (tf dims G settings threads M desc dom base).
Local Notation tf1 := (tf1 dims G settings threads M desc dom base).

Variable fuel : nat.
Hypothesis Fuel : forall i th, nth_error threads i = Some th -> forall p, (p <= 3)%nat ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events dims G settings threads M desc dom base th p (tf p (bN th)) /\
    phase_stop dims G settings threads M env desc dom base th p stop /\ (length steps <= fuel)%nat.

Local Notation plan := (rnn_plan settings threads M fuel).
Local Notation built_thread := (built_thread dims dirs Dirs G HG settings width threads M env desc ext dom base valloc Pool fuel Fuel).

(** The plan stops at block phase 3: later phases start finished. *)
Lemma late_start : forall i th p, nth_error threads i = Some th -> (4 <= p)%nat ->
  built_start settings threads M fuel i p = ThreadFinished.
Proof.
  intros i th p Found Late; induction p as [|p IH]; [lia|].
  rewrite built_start_succ; unfold built_stop.
  destruct (Nat.eq_dec p 3) as [->|Ne].
  - destruct (built_thread i th 3 Found ltac:(lia)) as [_ [_ [steps [stop [final [Rr [_ [_ St]]]]]]]].
    rewrite Rr; cbn [result_stop]; cbn in St; rewrite St; reflexivity.
  - specialize (IH ltac:(lia)); unfold built_start in IH; unfold run_result; rewrite IH.
    destruct fuel; reflexivity.
Qed.

Section Thread.
Variables (i : nat) (th : barrier_thread).
Hypothesis Found : nth_error threads i = Some th.
Let R := Pool i th Found.
Local Notation T3 e := (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op Index64) G) e FinishThread).

(** The prologue run, for any value function agreeing with the words of [M] on the [W_hh] / [b_hh] loads. *)
Lemma prologue_of : forall ld',
  (forall pos, ld' 0%nat id_whh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_whh pos) ->
  (forall pos, ld' 0%nat id_bhh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_bhh pos) ->
  exists s1, phase_run Index64 cfg (plan_context settings th) (start th 0) M s1
    (T3 (prologue_env dims (launch th) ld' (env th))) M.
Proof.
  intros ld' AgreeW AgreeB.
  pose proof (rt_checked _ _ _ _ _ _ _ _ _ _ _ th R) as Ck.
  pose proof (rt_tid _ _ _ _ _ _ _ _ _ _ _ th R) as Tid.
  pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th R) as Blk.
  pose proof (rt_env _ _ _ _ _ _ _ _ _ _ _ th R) as Env.
  pose proof (rt_readyR _ _ _ _ _ _ _ _ _ _ _ th R) as ReadyR.
  pose proof (rt_inputs _ _ _ _ _ _ _ _ _ _ _ th R) as Inputs.
  destruct (prologue_phase_run dims Ok cfg limits (launch th) Ck width Tid (blk_two dims _ dirs Blk Dirs) ld' (env th)
    (rt_fresh _ _ _ _ _ _ _ _ _ _ _ th R) M (desc th id_whh) (desc th id_bhh)
    (ext id_whh) (ext id_bhh) (dom (blk_of th) id_whh) (dom (blk_of th) id_bhh) (base (blk_of th) id_whh)
    (base (blk_of th) id_bhh) (fun pos => mem_bytes M (view_allocation (desc th id_whh)) pos)
    (fun pos => mem_bytes M (view_allocation (desc th id_bhh)) pos)
    (Env id_whh ltac:(cbn; tauto)) (ReadyR id_whh ltac:(cbn; tauto) eq_refl)
    (fun pos Rg => readable_word _ _ _ (Inputs id_whh pos ltac:(cbn; tauto) Rg)) AgreeW
    (fun _ k Hk => let Rw := range_w dims Ok _ _ dirs Tid Blk Dirs k Hk in conj (proj1 Rw) (Z.lt_le_trans _ _ _ (proj2 Rw) ExtW))
    (Env id_bhh ltac:(cbn; tauto)) (ReadyR id_bhh ltac:(cbn; tauto) eq_refl)
    (fun pos Rg => readable_word _ _ _ (Inputs id_bhh pos ltac:(cbn; tauto) Rg)) AgreeB
    (fun Pa => let Rb := range_b dims Ok _ _ dirs Tid Blk Dirs Pa in conj (proj1 Rb) (Z.lt_le_trans _ _ _ (proj2 Rb) ExtB))
    (counted_phase_op Index64) G) as [s1 [Run1 _]].
  exists s1; exact Run1.
Qed.

Theorem plan_prelude_ld : forall ld',
  (forall pos, ld' 0%nat id_whh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_whh pos) ->
  (forall pos, ld' 0%nat id_bhh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_bhh pos) ->
  forall phase steps env' m,
  phase_run Index64 cfg (plan_context settings th) (plan_start plan i phase)
    (frozen threads M plan (bN th) phase) steps (T3 env') m ->
  env' = prologue_env dims (launch th) ld' (env th).
Proof.
  intros ld' AgreeW AgreeB phase steps env' m Run.
  assert (Nf : forall e, cnf (T3 e) = true) by (intros e; cbn [cnf knf]; rewrite tail3_nf by exact Bodies; reflexivity).
  cbn [plan_start rnn_plan built_plan] in Run.
  destruct (le_lt_dec 4 phase) as [Late|Early].
  - rewrite (late_start i th phase Found Late) in Run.
    destruct (run_measure _ _ _ _ _ _ _ _ Run eq_refl) as [_ Le]; cbn [csz] in Le; pose proof (rsz_pos (phase_tail3 (rnn_spec dims) (counted_phase_op Index64) G)); lia.
  - destruct (built_thread i th phase Found ltac:(lia)) as [S _]; rewrite S in Run.
    destruct phase as [|[|[|[|p]]]]; [|exfalso..|lia].
    2-4: destruct (run_measure _ _ _ _ _ _ _ _ Run) as [_ Le];
      [cbn [start]; unfold start1, start2, start3; cbn [cnf knf]; rewrite step_at_nf by exact Bodies; reflexivity|];
      cbn [start] in Le; unfold start1, start2, start3 in Le; cbn [csz ksz] in Le;
      match type of Le with context [rsz (step_at _ ?k)] =>
        pose proof (step_at_below dims (counted_phase_op Index64) G k) end; lia.
    cbn [frozen] in Run.
    destruct (prologue_of ld' AgreeW AgreeB) as [s1 Run1].
    pose proof (run_same_stop _ _ _ _ _ _ _ _ _ _ _ Run Run1 (Nf _) (Nf _) eq_refl) as Len.
    destruct (run_unique _ _ _ _ _ _ _ _ _ _ _ Run Run1 Len) as [_ [E _]]; injection E as E; exact E.
Qed.
End Thread.

(** [PlanPrelude] of [RnnValuePrelude] for M8's plan, with the plan's value function ([ld_of] over [M] and the
    block's frozen memory of phase 1; the prologue reads only [M]). *)
Theorem rnn_plan_prelude : forall i th phase steps rest env' m,
  nth_error threads i = Some th -> plan_steps plan i phase = steps ++ rest ->
  phase_run Index64 cfg (plan_context settings th) (plan_start plan i phase) (frozen threads M plan (bN th) phase) steps
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op Index64) G) env' FinishThread) m ->
  env' = prologue_env dims (launch th) (ld_of cfg (desc th) M (tf1 (bN th))) (env th).
Proof.
  intros i th phase steps rest env' m Found _ Run.
  exact (plan_prelude_ld i th Found _ (fun _ => eq_refl) (fun _ => eq_refl) phase steps env' m Run).
Qed.

(** The same for any value function agreeing with the plan's on the phase-0 [W_hh] / [b_hh] loads. *)
Corollary rnn_plan_prelude_ld : forall (ld' : nat -> nat -> Z -> runtime_binding) i th phase steps rest env' m,
  nth_error threads i = Some th ->
  (forall pos, ld' 0%nat id_whh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_whh pos) ->
  (forall pos, ld' 0%nat id_bhh pos = ld_of cfg (desc th) M (tf1 (bN th)) 0%nat id_bhh pos) ->
  plan_steps plan i phase = steps ++ rest ->
  phase_run Index64 cfg (plan_context settings th) (plan_start plan i phase) (frozen threads M plan (bN th) phase) steps
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op Index64) G) env' FinishThread) m ->
  env' = prologue_env dims (launch th) ld' (env th).
Proof.
  intros ld' i th phase steps rest env' m Found AgreeW AgreeB _ Run.
  exact (plan_prelude_ld i th Found ld' AgreeW AgreeB phase steps env' m Run).
Qed.

(** The form of [PlanPrelude] (index width of the settings). *)
Corollary rnn_plan_prelude_width : forall i th phase steps rest env' m,
  nth_error threads i = Some th -> plan_steps plan i phase = steps ++ rest ->
  phase_run (launch_index_width limits) cfg (plan_context settings th) (plan_start plan i phase)
    (frozen threads M plan (bN th) phase) steps
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op Index64) G) env' FinishThread) m ->
  env' = prologue_env dims (launch th) (ld_of cfg (desc th) M (tf1 (bN th))) (env th).
Proof. intros i th phase steps rest env' m Found Split Run; rewrite width in Run; exact (rnn_plan_prelude i th phase steps rest env' m Found Split Run). Qed.
End Prelude.
