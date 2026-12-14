(** * Phase plans discharge the per-launch obligations of a persistent grid kernel

    [phase_obligations] ([analyses/grid/GridPhaseKernel.v]) asks, for every phase launch [phase_body G] started
    from a memory satisfying [Ok G], three ordinary collective-launch facts: every reachable state is
    [frontier_nonconflicting] ([ob_race]), a [progress_certificate] exists ([ob_progress]), and every finished
    run's memory satisfies [Ok (S G)] ([ob_step]).

    The block-barrier phase-plan machinery of [analyses/phases] already proves all three from one valid
    [phase_plan] of the initial state: [plan_frontier], [operational_progress_certificate] of
    [plan_phase_certificate], and [finished_memory] (the final memory is the initial memory with every planned
    write applied in phase order). [launch_plan_facts] packages them for one launch; [plan_phase_fields] turns
    "a valid plan for every [Ok G] start whose applied writes satisfy [Ok (S G)]" into the three fields.

    A kernel therefore owes, per phase launch, only the plan: each thread's barrier-free run in each block phase
    from the block's frozen memory, the barrier structure, and the footprint facts [plan_local] / [plan_cross].
    Nothing about the grid barrier and nothing about interleavings remains. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep Interleaving Barrier Trace Progress
  CollectiveRank OperationalFork OperationalConfluence PhaseAdmission GridRelease.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel phases.PhaseRun phases.PhasePlan phases.PhaseCertificate.
Import ListNotations.
Local Open Scope nat_scope.

Lemma reachable_has_trace : forall initial current, reachable_collective initial current ->
  exists schedule events, run_trace schedule initial = Returned (current, events).
Proof.
  intros initial current Reach; induction Reach.
  - exists [], []; reflexivity.
  - destruct IHReach as [schedule [before Run]].
    exists (schedule ++ [action]), (before ++ events); rewrite run_trace_append, Run; cbn [bind_execution run_trace].
    rewrite H; cbn [bind_execution]; rewrite app_nil_r; reflexivity.
Qed.

Lemma initialize_barriers_fresh : forall settings capabilities body participants memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  collective_publications c0 = [] /\ collective_memory c0 = memory.
Proof.
  intros settings capabilities body participants memory c0 Init; unfold initialize_barriers in Init.
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body);
    [|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial| | | |]; cbn in Init; try discriminate.
  destruct (full_blocksb _ _); [|discriminate].
  injection Init as <-; split; reflexivity.
Qed.

(** ** One launch *)
Section Launch.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (body : structured_region)
  (participants : list kernel_participant) (memory : byte_memory) (c0 : barrier_state) (plan : phase_plan).
Hypothesis Init : initialize_barriers settings capabilities body participants memory = Returned c0.
Hypothesis Valid : phase_plan_valid (collective_settings c0) (collective_threads c0) (collective_memory c0) plan.

Let Capable := proj2 (proj2 (initialize_barriers_valid _ _ _ _ _ _ Init)).

Theorem launch_plan_race : forall c, reachable_collective c0 c -> frontier_nonconflicting c.
Proof. exact (plan_frontier c0 plan Valid Capable). Qed.

Definition launch_plan_progress : progress_certificate c0 :=
  operational_progress_certificate c0 (phase_operational c0 (plan_phase_certificate c0 plan Valid Capable
    (initialize_barriers_positive _ _ _ _ _ _ Init) (initialize_barriers_valid _ _ _ _ _ _ Init))).

Theorem launch_plan_finished : forall c, reachable_collective c0 c -> collective_finished c ->
  byte_memory_equiv (collective_memory c) (apply_writes memory (plan_sequence c0 plan)).
Proof.
  intros c Reach Finished; destruct (reachable_has_trace _ _ Reach) as [schedule [events Run]].
  pose proof (finished_memory c0 plan Valid Capable schedule c events Run Finished) as Equiv.
  rewrite (proj2 (initialize_barriers_fresh _ _ _ _ _ _ Init)) in Equiv; exact Equiv.
Qed.
End Launch.

(** ** The three per-phase fields of [phase_obligations] *)
Section Fields.
Variables (spec : persistent_spec) (settings : interleaving_settings) (capabilities : barrier_capabilities)
  (participants : list kernel_participant) (phase_op : nat -> scalar_operation) (trip : nat)
  (Ok : nat -> byte_memory -> Prop).

(** What a kernel supplies: for every phase launch from an [Ok G] memory, a valid plan whose planned writes,
    applied in phase order to the start memory, give [Ok (S G)] (up to byte equivalence). *)
Definition phase_plans_ok : Prop :=
  forall G M c0, G < trip -> Ok G M ->
    initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
    exists plan, phase_plan_valid (collective_settings c0) (collective_threads c0) (collective_memory c0) plan /\
      forall final, byte_memory_equiv final (apply_writes M (plan_sequence c0 plan)) -> Ok (S G) final.

Hypothesis Plans : phase_plans_ok.

Theorem plan_phase_race : forall G M c0 c, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
  reachable_collective c0 c -> frontier_nonconflicting c.
Proof.
  intros G M c0 c Lt OkM Init Reach; destruct (Plans G M c0 Lt OkM Init) as [plan [Valid _]].
  exact (launch_plan_race _ _ _ _ _ _ plan Init Valid c Reach).
Qed.

Theorem plan_phase_step : forall G M c0 c, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
  reachable_collective c0 c -> collective_finished c -> Ok (S G) (collective_memory c).
Proof.
  intros G M c0 c Lt OkM Init Reach Finished; destruct (Plans G M c0 Lt OkM Init) as [plan [Valid Next]].
  exact (Next _ (launch_plan_finished _ _ _ _ _ _ plan Init Valid c Reach Finished)).
Qed.

Theorem plan_phase_progress : forall G M c0, G < trip -> Ok G M ->
  initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
  inhabited (progress_certificate c0).
Proof.
  intros G M c0 Lt OkM Init; destruct (Plans G M c0 Lt OkM Init) as [plan [Valid _]].
  exact (inhabits (launch_plan_progress _ _ _ _ _ _ plan Init Valid)).
Qed.
End Fields.

(** ** [phase_obligations] with the per-phase fields supplied by plans *)
Theorem phase_obligations_of_plans : forall spec settings capabilities participants M0 lo hi s trip phase_op Ep Ok,
  persistent_bounds spec settings = Some (lo, hi, s) ->
  (forall G, G < trip <-> (lo + Z.of_nat G * s < hi)%Z) ->
  0 < trip ->
  (forall G, G < trip ->
    signed_index_rangeb (launch_index_width (settings_limits settings)) (lo + (Z.of_nat G + 1) * s)%Z = true) ->
  (forall G, eval_scalar (launch_index_width (settings_limits settings)) (phase_op G) [] =
    Returned (make_bits (launch_index_width (settings_limits settings)) Index (lo + Z.of_nat G * s)%Z)) ->
  (exists vl vu vs,
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_lower_operation spec) [] = Returned vl /\
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_upper_operation spec) [] = Returned vu /\
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_step_operation spec) [] = Returned vs /\
    scalar_arguments_check (launch_index_width (settings_limits settings)) [Index; Index; Index] [vl; vu; vs] = true) ->
  (0 < s)%Z ->
  participants <> [] ->
  Ok 0 M0 ->
  (exists st0, initialize_grid settings capabilities (persistent_body spec) participants M0 = Returned st0) ->
  (forall G M, G < trip ->
    exists c0, initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0) ->
  phase_plans_ok spec settings capabilities participants phase_op trip Ok ->
  (forall c0 c,
    initialize_barriers settings capabilities (phase_body spec phase_op 0) participants M0 = Returned c0 ->
    reachable_collective c0 c -> preludes_ok spec phase_op Ep 0 c) ->
  (forall G M, 0 < G -> G < trip -> Ok G M -> forall i p, nth_error participants i = Some p ->
    exists steps, phase_run (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) (participant_context p))
      (initial_thread_control (phase_body spec phase_op G) (participant_environment p)) M steps
      (ThreadRunning ReturnExit [] (phase_tail3 spec phase_op G) (Ep i) FinishThread) M) ->
  phase_obligations spec settings capabilities participants M0 lo hi s trip phase_op Ep Ok.
Proof.
  intros spec settings capabilities participants M0 lo hi s trip phase_op Ep Ok
    Bounds Trip Pos Range PhaseOp Entry StepPos Ne Start GridInit Init Plans Pre1 PreG.
  exact {| ob_bounds := Bounds; ob_trip := Trip; ob_trip_positive := Pos; ob_range := Range; ob_phase_op := PhaseOp;
    ob_entry := Entry; ob_step_positive := StepPos; ob_nonempty := Ne; ob_start := Start; ob_grid_init := GridInit;
    ob_init := Init; ob_race := plan_phase_race spec settings capabilities participants phase_op trip Ok Plans;
    ob_step := plan_phase_step spec settings capabilities participants phase_op trip Ok Plans;
    ob_progress := plan_phase_progress spec settings capabilities participants phase_op trip Ok Plans;
    ob_prelude_first := Pre1; ob_prelude_later := PreG |}.
Qed.
