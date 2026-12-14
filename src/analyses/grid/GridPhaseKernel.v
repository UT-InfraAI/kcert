(** * A persistent grid kernel computes what its phase launches compute

    [grid_device_phases] composes the grid pieces for a kernel of the persistent shape:

    - [grid_phases_race_free] and [grid_phases_canonical] ([analyses/grid/GridPhases.v]) reduce the grid run
      to its phases: phase [G] is the ordinary collective launch [phase_body G] (prologue; bounds; t = c_G;
      segment; return) from the memory the previous phases left;
    - [grid_device_canonical] ([analyses/grid/GridKernel.v]) turns that into a statement about the device under
      the premise P1 ([grid_barrier_conformance], instantiated by a100_ and h100_grid_barrier_conformance) and the runtime contract.

    What a kernel owes is collected in [phase_obligations]: an invariant [Ok G] on phase-start memories (the
    kernel's own statement of what the first [G] steps computed), and, for every phase launch started from such
    a memory, race freedom, a progress certificate, and [Ok (S G)] for every finished run. The prologue must
    rebuild the grid kernel's phase-0 environment [Ep i] in every later phase (the prologue's loads read words no
    phase writes). These are ordinary collective-launch obligations; nothing about the grid barrier remains.

    The conclusion: every final global memory the device produces is [global_memory_equiv] to a memory
    satisfying [Ok trip]. Nothing about shared or private memory survives a grid barrier in this argument: each
    phase launch starts from whatever the previous phase left there, and its obligations hold from every such
    memory that satisfies [Ok G]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeStructured.
From Kcert.Spec.target Require Import Launch Barrier GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep Interleaving Barrier
  GridRelease OperationalFork AccessEvents Progress.
From Kcert.Analyses Require Import grid.GridStructure grid.GridConfluence grid.GridKernel grid.GridPhases phases.PhaseRun.
Import ListNotations.
Local Open Scope nat_scope.

Record phase_obligations (spec : persistent_spec) (settings : interleaving_settings) (capabilities : barrier_capabilities)
    (participants : list kernel_participant) (M0 : byte_memory) (lo hi s : Z) (trip : nat)
    (phase_op : nat -> scalar_operation) (Ep : nat -> runtime_environment) (Ok : nat -> byte_memory -> Prop) : Prop := {
  ob_bounds : persistent_bounds spec settings = Some (lo, hi, s);
  ob_trip : forall G, G < trip <-> (lo + Z.of_nat G * s < hi)%Z;
  ob_trip_positive : 0 < trip;
  ob_range : forall G, G < trip ->
    signed_index_rangeb (launch_index_width (settings_limits settings)) (lo + (Z.of_nat G + 1) * s)%Z = true;
  ob_phase_op : forall G, eval_scalar (launch_index_width (settings_limits settings)) (phase_op G) [] =
    Returned (make_bits (launch_index_width (settings_limits settings)) Index (lo + Z.of_nat G * s)%Z);
  ob_entry : exists vl vu vs,
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_lower_operation spec) [] = Returned vl /\
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_upper_operation spec) [] = Returned vu /\
    eval_scalar (launch_index_width (settings_limits settings)) (persistent_step_operation spec) [] = Returned vs /\
    scalar_arguments_check (launch_index_width (settings_limits settings)) [Index; Index; Index] [vl; vu; vs] = true;
  ob_step_positive : (0 < s)%Z;
  ob_nonempty : participants <> [];
  ob_start : Ok 0 M0;
  ob_grid_init : exists st0, initialize_grid settings capabilities (persistent_body spec) participants M0 = Returned st0;
  ob_init : forall G M, G < trip ->
    exists c0, initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0;
  ob_race : forall G M c0 c, G < trip -> Ok G M ->
    initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
    reachable_collective c0 c -> frontier_nonconflicting c;
  ob_step : forall G M c0 c, G < trip -> Ok G M ->
    initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
    reachable_collective c0 c -> collective_finished c -> Ok (S G) (collective_memory c);
  ob_progress : forall G M c0, G < trip -> Ok G M ->
    initialize_barriers settings capabilities (phase_body spec phase_op G) participants M = Returned c0 ->
    inhabited (progress_certificate c0);
  ob_prelude_first : forall c0 c,
    initialize_barriers settings capabilities (phase_body spec phase_op 0) participants M0 = Returned c0 ->
    reachable_collective c0 c -> preludes_ok spec phase_op Ep 0 c;
  ob_prelude_later : forall G M, 0 < G -> G < trip -> Ok G M -> forall i p, nth_error participants i = Some p ->
    exists steps, phase_run (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) (participant_context p))
      (initial_thread_control (phase_body spec phase_op G) (participant_environment p)) M steps
      (ThreadRunning ReturnExit [] (phase_tail3 spec phase_op G) (Ep i) FinishThread) M;
}.

(** Under P1, every final global memory of the device satisfies the kernel's invariant after [trip] phases. *)
Theorem grid_device_phases : forall device, grid_barrier_conformance device ->
  forall spec (l : grid_launch) init lo hi s trip phase_op Ep Ok final,
  persistent_spec_check spec = true -> grid_launch_body l = persistent_body spec -> grid_runtime_contract l init ->
  phase_obligations spec (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_participants l) init
    lo hi s trip phase_op Ep Ok ->
  device l init final ->
  exists canonical, Ok trip canonical /\ global_memory_equiv canonical final.
Proof.
  intros device Hp spec l init lo hi s trip phase_op Ep Ok final Check Body Contract Ob Dev.
  destruct Ob as [Bounds Trip Pos Range PhaseOp (vl & vu & vs & El & Eu & Es & Args) StepPos Ne Start (st0 & Gi) Init Race
    Step Prog Pre1 PreG].
  pose proof (grid_phases_race_free spec _ _ Check lo hi s phase_op Ep Bounds trip vl vu vs Trip Range PhaseOp El Eu Es
    Args StepPos _ init st0 Ok Gi Pos Start Init Race Step Pre1 PreG) as Free.
  destruct (grid_phases_canonical spec _ _ Check lo hi s phase_op Ep Bounds trip vl vu vs Trip Range PhaseOp El Eu Es
    Args StepPos _ init st0 Ok Gi Pos Ne Start Init Race Step Prog Pre1 PreG) as (schedule & canonical & Exec & OkT).
  exists (collective_memory (grid_collective canonical)); split; [exact OkT|].
  rewrite <- Body in Gi, Exec.
  exact (grid_device_canonical device Hp spec l init st0 final Check Body Contract Gi Free Dev schedule canonical Exec).
Qed.
