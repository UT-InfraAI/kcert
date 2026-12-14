(** * The phase-0 prelude fact [PlanPrelude] for the phase plan of M8 (milestone 9)

    [RnnValuePrelude.preludes_of_plan] asks of the plan of a phase launch ([PlanPrelude]): a prefix run of a
    thread's planned run in any block phase, from the plan's start state over the block's frozen memory, that
    stops at [ThreadRunning ReturnExit [] (phase_tail3 ..) env FinishThread] stops with the prologue
    environment of the thread. [rnn_plan_prelude] proves it for M8's [rnn_plan fuel] ([RnnPhasePlan]).

    The argument is a measure on thread controls: [csz] counts the instructions of the current region and of
    the regions the continuation resumes (an [if] counts its two branches). In a loop-free control ([cnf]: no
    [for] in the regions, no loop frame) every thread step strictly decreases [csz] and keeps [cnf]
    ([step_measure]). The segment of the RNN kernel has no loop ([seg_nf]), so the controls with region
    [phase_tail3] are loop-free.
    - block phase 0 starts at the launch state; [prologue_phase_run] reaches [phase_tail3] with the prologue
      environment; any other run from the launch state to a [phase_tail3] control with continuation
      [FinishThread] has the same length (one of the two would otherwise extend the other from one such control
      to another of the same measure), so by determinism ([run_unique]) it ends in the same control;
    - block phases 1-3 start after a barrier, at a suffix of the segment: their measure is below that of
      [phase_tail3], so no run from there reaches it;
    - block phases >= 4 start at [ThreadFinished] (the plan stops at phase 3).

    The environment is [prologue_env dims (launch th) ld' (env th)] for any value function [ld'] that agrees
    with the plan's ([ld_of .. (tf1 b)], i.e. the words of [M]) on the [W_hh] / [b_hh] loads of phase 0: the
    prologue loads only those ([prologue_phase_run]'s [LdW] / [LdB]). *)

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
Import ListNotations.
Open Scope Z_scope.

(** ** Loop-free controls and their measure *)
Fixpoint rnf (r : structured_region) : bool :=
  match r with
  | RegionEnd _ _ => true
  | RegionDo i n => inf i && rnf n
  end
with inf (i : structured_instruction) : bool :=
  match i with
  | IfInstruction _ _ _ yes no => rnf yes && rnf no
  | ForInstruction _ _ _ _ _ _ _ _ _ => false
  | _ => true
  end.
Fixpoint rsz (r : structured_region) : nat :=
  match r with
  | RegionEnd _ _ => 1
  | RegionDo i n => isz i + rsz n
  end
with isz (i : structured_instruction) : nat :=
  match i with
  | IfInstruction _ _ _ yes no => S (rsz yes + rsz no)
  | _ => 1
  end.
Fixpoint knf (k : thread_continuation) : bool :=
  match k with
  | FinishThread => true
  | ResumeBranch p rest => rnf (resume_region p) && knf rest
  | ResumeLoop _ _ => false
  end.
Fixpoint ksz (k : thread_continuation) : nat :=
  match k with
  | FinishThread => 0
  | ResumeBranch p rest => rsz (resume_region p) + ksz rest
  | ResumeLoop _ rest => ksz rest
  end.
Definition cnf (c : thread_control) : bool :=
  match c with ThreadFinished => true | ThreadRunning _ _ r _ k => rnf r && knf k end.
Definition csz (c : thread_control) : nat :=
  match c with ThreadFinished => 0 | ThreadRunning _ _ r _ k => (rsz r + ksz k)%nat end.

Lemma rsz_pos : forall r, (1 <= rsz r)%nat.
Proof. intros [k ids|i n]; cbn [rsz]; [lia|]; destruct i; cbn [isz]; lia. Qed.

Theorem step_measure : forall iw cfg context c m c' m',
  step_thread iw cfg context c m = Returned (c', m') -> cnf c = true -> cnf c' = true /\ (csz c' < csz c)%nat.
Proof.
  intros iw cfg context c m c' m' Step Nf; unfold step_thread in Step.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Step; try discriminate.
  destruct c as [expected types region env k|]; [|discriminate].
  cbn [cnf] in Nf; apply andb_prop in Nf as [Rn Kn].
  destruct region as [kind ids|i next].
  - destruct (exit_eqb kind expected); [|discriminate].
    destruct (lookup_bindings env ids) as [values|r| |r|r]; cbn [bind_execution] in Step; try discriminate.
    destruct (runtime_arguments_check iw types values); [|discriminate].
    destruct (resume_continuation iw k values) as [next|r| |r|r] eqn:Res; cbn [bind_execution] in Step; try discriminate.
    injection Step as <- <-.
    destruct k as [|p rest|l rest]; cbn [resume_continuation] in Res.
    + destruct values; [injection Res as <-|discriminate]; split; [reflexivity|cbn; lia].
    + unfold resume_parent in Res.
      destruct (bind_runtime_values _ _ _) as [e|r| |r|r]; cbn [bind_execution] in Res; try discriminate.
      injection Res as <-; cbn [knf] in Kn; apply andb_prop in Kn as [R1 K1].
      cbn [cnf csz rsz ksz]; rewrite R1, K1; split; [reflexivity|lia].
    + discriminate.
  - cbn [rnf] in Rn; apply andb_prop in Rn as [In_i Nn].
    destruct i; cbn [inf] in In_i; try discriminate.
    all: try (destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local mm]|r| |r|r];
      cbn [bind_execution] in Step; try discriminate; injection Step as <- <-;
      cbn [cnf csz rsz isz]; rewrite Nn, Kn; split; [reflexivity|lia]).
    destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in Step; try discriminate.
    destruct (begin_branch _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:Br; cbn [bind_execution] in Step; try discriminate.
    injection Step as <- <-; unfold begin_branch in Br.
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    apply andb_prop in In_i as [Y N].
    destruct v as [ty z0|ty]; [|discriminate]; injection Br as <-.
    cbn [cnf csz knf ksz resume_region]; rewrite Nn, Kn.
    destruct (z0 =? 0); [rewrite N|rewrite Y]; cbn [rsz isz]; split; try reflexivity; lia.
Qed.

Theorem run_measure : forall iw cfg context c m steps c' m',
  phase_run iw cfg context c m steps c' m' -> cnf c = true -> cnf c' = true /\ (csz c' + length steps <= csz c)%nat.
Proof.
  intros iw cfg context c m steps c' m' Run; induction Run; intros Nf; [split; [exact Nf|cbn; lia]|].
  destruct (step_measure _ _ _ _ _ _ _ H Nf) as [Nf' Lt].
  destruct (IHRun Nf') as [Nf'' Le]; split; [exact Nf''|cbn [length]; lia].
Qed.
Corollary run_same_measure : forall iw cfg context c m steps c' m',
  phase_run iw cfg context c m steps c' m' -> cnf c = true -> csz c' = csz c -> steps = [].
Proof.
  intros iw cfg context c m steps c' m' Run Nf Eq; destruct (run_measure _ _ _ _ _ _ _ _ Run Nf) as [_ Le].
  destruct steps; [reflexivity|cbn [length] in Le; lia].
Qed.

(** Runs of the same length from the same state are the same run. *)
Theorem run_unique : forall iw cfg context c m a x xm b y ym,
  phase_run iw cfg context c m a x xm -> phase_run iw cfg context c m b y ym -> length a = length b ->
  a = b /\ x = y /\ xm = ym.
Proof.
  intros iw cfg context c m a x xm b y ym Run; revert b y ym; induction Run; intros b y ym Other Len.
  - destruct b; [|discriminate]; destruct (phase_run_nil_inv _ _ _ _ _ _ _ Other) as [-> ->]; auto.
  - destruct b as [|o b]; [discriminate|]; cbn [length] in Len.
    destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Other) as [n [nm [Step [Access Tail]]]].
    rewrite H in Step; injection Step as <- <-; rewrite H0 in Access; injection Access as <-.
    destruct (IHRun b y ym Tail ltac:(lia)) as [-> [-> ->]]; auto.
Qed.

(** Two runs from one state to controls of equal measure (loop-free from the first one reached) have the same
    length. *)
Theorem run_same_stop : forall iw cfg context c m a x xm b y ym,
  phase_run iw cfg context c m a x xm -> phase_run iw cfg context c m b y ym ->
  cnf x = true -> cnf y = true -> csz x = csz y -> length a = length b.
Proof.
  assert (Side : forall iw cfg context c m a x xm b y ym,
    phase_run iw cfg context c m a x xm -> phase_run iw cfg context c m b y ym ->
    cnf x = true -> csz x = csz y -> (length a < length b)%nat -> False).
  { intros iw cfg context c m a x xm b y ym Ra Rb Nx Eq Lt.
    rewrite <- (firstn_skipn (length a) b) in Rb.
    apply phase_run_app in Rb as [mid [mm [R1 R2]]].
    destruct (run_unique _ _ _ _ _ _ _ _ _ _ _ Ra R1 ltac:(rewrite length_firstn; lia)) as [_ [<- <-]].
    pose proof (run_same_measure _ _ _ _ _ _ _ _ R2 Nx (eq_sym Eq)) as E.
    apply (f_equal (@length _)) in E; rewrite length_skipn in E; cbn in E; lia. }
  intros iw cfg context c m a x xm b y ym Ra Rb Nx Ny Eq.
  destruct (Nat.lt_total (length a) (length b)) as [Lt|[E|Lt]]; [exfalso|exact E|exfalso].
  - exact (Side _ _ _ _ _ _ _ _ _ _ _ Ra Rb Nx Eq Lt).
  - exact (Side _ _ _ _ _ _ _ _ _ _ _ Rb Ra Ny (eq_sym Eq) Lt).
Qed.

(** ** The kernel's segment has no loop *)
Lemma fold_nf : forall l e, rnf (fold_right RegionDo e l) = forallb inf l && rnf e.
Proof. intros l e; induction l as [|i l IH]; [reflexivity|]; cbn; rewrite IH, Bool.andb_assoc; reflexivity. Qed.
Lemma fold_sz_skipn : forall l e k, (rsz (fold_right RegionDo e (skipn k l)) <= rsz (fold_right RegionDo e l))%nat.
Proof.
  induction l as [|i l IH]; intros e [|k]; cbn [skipn fold_right rsz]; try lia.
  specialize (IH e k); lia.
Qed.
Lemma forallb_skipn : forall (A : Type) (f : A -> bool) l k, forallb f l = true -> forallb f (skipn k l) = true.
Proof.
  intros A f l; induction l as [|a l IH]; intros [|k] Hf; cbn [skipn]; try exact Hf; try reflexivity.
  cbn [forallb] in Hf; apply andb_prop in Hf as [_ Hf]; exact (IH k Hf).
Qed.
Lemma pure_nf : forall l, forallb pure_instructionb l = true -> forallb inf l = true.
Proof. intros l; apply forallb_impl; intros [] H; try discriminate; reflexivity. Qed.
Ltac nf_step :=
  match goal with
  | |- forallb _ (_ ++ _) = true => rewrite forallb_app; apply andb_true_intro; split
  | |- forallb _ (flat_map _ _) = true => apply forallb_flat_map_t; intros ?
  | |- forallb _ (map _ _) = true => apply forallb_map_t; intros ?
  | |- forallb ?f (?i :: ?l) = true => change (f i && forallb f l = true); apply andb_true_intro; split
  | |- forallb _ [] = true => reflexivity
  | |- inf (IfInstruction _ _ _ _ _) = true => cbn [inf]; apply andb_true_intro; split
  | |- rnf (block _ _) = true => unfold block; rewrite fold_nf; apply andb_true_intro; split
  | |- rnf (fold_right RegionDo _ _) = true => rewrite fold_nf; apply andb_true_intro; split
  | |- rnf (RegionEnd _ _) = true => reflexivity
  | |- rnf (yield _) = true => reflexivity
  | |- inf _ = true => reflexivity
  end.
Theorem seg_nf : forall dims, rnn_bodies_ok dims = true -> forallb inf (persistent_segment (rnn_spec dims)) = true.
Proof.
  intros dims Bodies; unfold rnn_bodies_ok in Bodies; apply andb_prop in Bodies as [B C]; apply andb_prop in B as [A1 A2].
  cbn [rnn_spec persistent_segment].
  unfold r_segment, s_phase1, s_time, s_gx, s_carry, s_round_load, s_round_store, s_phase2, s_chain_step, s_phase3,
    s_reduce_step, s_gate_body, s_phase4, s_gate_load, guarded_load, guarded, i_opc;
    destruct (rd_lstm dims); repeat nf_step; try (apply pure_nf; assumption).
Qed.

Lemma step_at_nf : forall dims k, rnn_bodies_ok dims = true -> rnf (step_at (rnn_spec dims) k) = true.
Proof.
  intros dims k Bodies; unfold step_at; rewrite fold_nf, forallb_skipn by exact (seg_nf dims Bodies); reflexivity.
Qed.
Lemma tail3_nf : forall dims op G, rnn_bodies_ok dims = true -> rnf (phase_tail3 (rnn_spec dims) op G) = true.
Proof. intros dims op G Bodies; unfold phase_tail3; cbn [rnf]; rewrite step_at_nf by exact Bodies; reflexivity. Qed.
Lemma step_at_below : forall dims op G k,
  (rsz (step_at (rnn_spec dims) k) < rsz (phase_tail3 (rnn_spec dims) op G))%nat.
Proof.
  intros dims op G k; unfold phase_tail3, phase_instruction; cbn [rsz isz]; unfold step_at.
  pose proof (fold_sz_skipn (persistent_segment (rnn_spec dims)) step_tail k) as Le; rewrite skipn_O; lia.
Qed.

(** ** The plan's prelude *)
Section Prelude.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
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
Hypothesis BodyC : body_ok hw (rd_cell dims) cell_ins [rd_cell_h dims; rd_cell_c dims].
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
