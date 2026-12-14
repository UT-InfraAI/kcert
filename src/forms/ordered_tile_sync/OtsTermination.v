(** * Termination and total correctness of the ordered-tile-sync candidate
    (KCert #1649 Phase 1).
    Everything here consumes only [OtsCandidate.ots_certificate] (and, for the
    total-correctness corollary, the headline
    [ots_finished_refines_ordered_tile_gemm]); nothing depends on the body's
    instruction order. From the attributed initial state of an accepted
    invocation:
    - [ots_maximal_finished]: every maximal finite execution is finished;
    - [ots_finished_run_exists]: a finished run exists, of length at most
      [collective_variant initial];
    - [ots_runs_bounded]: every run has length at most [collective_variant initial]
      (minus the variant left at its end);
    - [ots_no_infinite_execution]: no infinite execution exists;
    - [ots_fair_finishes]: every fair stuttering execution reaches a finished state
      infinitely often;
    - [ots_total_refines_ordered_tile_gemm]: a finished run exists, and every
      maximal run finishes and satisfies the headline conclusions. *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingBits FloatingMode FloatingCompute FloatingOps StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments
  LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation StaticScratch
  StaticAttributions AttributedInvocation LaunchCoverage Trace PhaseAdmission MemoryEquivalence
  CollectiveRank Progress PhaseSchedule OperationalConfluence MemoryTotality FixedViews OrderedTileGemm NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments coalesce.CoalescedPoolCorrespondence
  coalesce.CoalescedPoolInitialization collective.SingleBarrierInitialization
  correspondence.SourceOwnedScratch correspondence.OwnedScratchConstruction
  publication.OwnedPublishedWordArray coalesce.CoalescedPoolStepFacts admission.MappedCollectiveAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan ViewAccess WordMemory WordCells PhaseCertificate.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsLayout OtsStructured
  OtsPhaseSteps OtsSetup OtsAddress OtsPrologue OtsPhases OtsViews OtsSeed OtsCells OtsPool OtsCandidate.
Import ListNotations.
Open Scope Z_scope.

Section Candidate.
Variable plan : ots_plan.
Variable limit : nat.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let NL := ots_nl t.

Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Hypothesis alignment : config_alignment cfg Store32 = 4.

Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_layout_ok plan.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hnl_bd : (NL <= 1024)%nat.
Hypothesis HM_bd : Z.of_nat M < 2^30.
Hypothesis HN_bd : Z.of_nat N < 2^30.
Hypothesis HP_bd : Z.of_nat P < 2^30.
Hypothesis Hgrid_bd : Z.of_nat (gt_grid s t) < 2^31.
Hypothesis Hshape_is : settings_shape settings = ots_launch (gt_grid s t) (gt_threads t).

Local Notation decl_as := (ots_as_declaration t).
Local Notation decl_bs := (ots_bs_declaration (ots_btr plan) t).
Variables (caller : list allocation_entry) (instances : list attribution_instance).
Variable declarations : list static_attribution.
Hypothesis Hdecls_is : declarations = ots_declarations (ots_btr plan) t.
Variable realization : owned_scratch_realization settings declarations caller.
Variable wplan : owned_workgroup_plan settings declarations.
Hypothesis Hinstances_is : instances = realized_owned_instances _ _ _ realization.
Variables (capabilities : barrier_capabilities) (values : list runtime_binding) (initial : barrier_state).
Hypothesis Hinitialized :
  initialize_attributed_invocation settings capabilities (ots_structured_body plan)
    (materialize_participants (settings_shape settings) CompleteLaunchParticipants)
    (ots_signature plan) values caller declarations instances = Returned initial.

Variables (va vb vc vd : memref_descriptor) (alloc_a alloc_b alloc_c alloc_d : byte_allocation).
Variables (rows kact : nat) (spare : Z).
Hypothesis Hvalues_shape : values = ots_values plan va vb vc vd rows kact spare.
Hypothesis Hcount : ots_count_ok plan kact.
Hypothesis Hrows_le : (rows <= M)%nat.
Hypothesis Hkact_le : (kact <= P)%nat.
Hypothesis Hea_ge : Z.of_nat (ots_a_words plan) <= ots_a_extent plan.
Hypothesis Heb_ge : Z.of_nat (ots_b_size plan kact) <= ots_b_extent plan.
Hypothesis Hec_ge : Z.of_nat (rows * N) <= ots_c_extent plan.
Hypothesis Hea_bd : 4 * ots_a_extent plan < 2^63.
Hypothesis Heb_bd : 4 * ots_b_extent plan < 2^63.
Hypothesis Hec_bd : 4 * ots_c_extent plan < 2^63.

Hypothesis Ha_facts : view_facts Index64 cfg (listed_memory caller) va (ots_a_extent plan) alloc_a.
Hypothesis Ha_readable : allocation_readable alloc_a = true.
Hypothesis Ha_init : initialized_bytes alloc_a 0 (4 * ots_a_extent plan).
Hypothesis Hb_facts : view_facts Index64 cfg (listed_memory caller) vb (ots_b_extent plan) alloc_b.
Hypothesis Hb_readable : allocation_readable alloc_b = true.
Hypothesis Hb_init : initialized_bytes alloc_b 0 (4 * ots_b_extent plan).
Hypothesis Hc_facts : view_facts Index64 cfg (listed_memory caller) vc (ots_c_extent plan) alloc_c.
Hypothesis Hc_writable : allocation_writable alloc_c = true.
Hypothesis Ha_neq_c : view_allocation va <> view_allocation vc.
Hypothesis Hb_neq_c : view_allocation vb <> view_allocation vc.
Hypothesis Hcaller_disjoint : allocations_disjoint (listed_memory caller).
Hypothesis Hed_ge : Z.of_nat (ots_d_words plan) <= ots_d_extent plan.
Hypothesis Hed_bd : 4 * ots_d_extent plan < 2^63.
Hypothesis Hd_facts : ots_ep_on plan <> None -> view_facts Index64 cfg (listed_memory caller) vd (ots_d_extent plan) alloc_d.
Hypothesis Hd_readable : ots_ep_on plan <> None -> allocation_readable alloc_d = true.
Hypothesis Hd_init : ots_ep_on plan <> None -> initialized_bytes alloc_d 0 (4 * ots_d_extent plan).
Hypothesis Hd_neq_c : ots_ep_on plan <> None -> view_allocation vd <> view_allocation vc.

Local Notation memory := (collective_memory initial).
Local Notation threads := (collective_threads initial).
Local Notation A_bytes := (fun i => word_bytes alloc_a (Z.of_nat i)).
Local Notation B_bytes := (fun i => word_bytes alloc_b (Z.of_nat (ots_b_phys plan i))).
Local Notation D_bytes := (fun i => word_bytes alloc_d (Z.of_nat i)).
Local Notation A_raw := (fun i => word_raw cfg (A_bytes i)).
Local Notation B_raw := (fun i => word_raw cfg (B_bytes i)).

Let cert : phase_source_certificate initial :=
  ots_certificate plan limit settings width alignment Hvalid Hprint Hops Harith Hnl_bd HM_bd HN_bd HP_bd Hgrid_bd Hshape_is
    caller instances declarations Hdecls_is realization wplan Hinstances_is capabilities values initial Hinitialized
    va vb vc vd alloc_a alloc_b alloc_c alloc_d rows kact spare Hvalues_shape Hcount Hrows_le Hkact_le Hea_ge Heb_ge Hec_ge Hea_bd Heb_bd Hec_bd
    Ha_facts Ha_readable Ha_init Hb_facts Hb_readable Hb_init Hc_facts Hc_writable Ha_neq_c Hb_neq_c Hcaller_disjoint
    Hed_ge Hed_bd Hd_facts Hd_readable Hd_init Hd_neq_c.
Let operational := phase_operational _ cert.

Theorem ots_maximal_finished : forall schedule final events,
  maximal_finite_execution initial schedule final events -> collective_finished final.
Proof. exact (admitted_maximal_run_finished initial operational). Qed.

Theorem ots_finished_run_exists : exists schedule final events,
  run_trace schedule initial = Returned (final, events) /\ collective_finished final /\
  (length schedule <= collective_variant initial)%nat.
Proof.
  destruct (bounded_phase_reference initial operational) as [schedule [final [events [_ [Run [Finished [Bound _]]]]]]].
  exists schedule, final, events; split; [exact Run | split; [exact Finished | exact Bound]].
Qed.

Theorem ots_runs_bounded : forall schedule next events,
  run_trace schedule initial = Returned (next, events) ->
  (length schedule + collective_variant next <= collective_variant initial)%nat.
Proof. intros schedule next events Run; exact (run_trace_structural_bound schedule initial next events (source_positive _ operational) Run). Qed.

Theorem ots_no_infinite_execution : forall states actions events, ~ infinite_execution initial states actions events.
Proof. exact (progress_no_infinite_execution initial (operational_progress_certificate initial operational)). Qed.

Theorem ots_fair_finishes : forall states choices events,
  stuttering_execution initial states choices events -> transition_fair states choices ->
  forall n, exists k, (n <= k)%nat /\ collective_finished (states k).
Proof. exact (fair_stuttering_execution_finishes initial (operational_progress_certificate initial operational)). Qed.

Theorem ots_total_refines_ordered_tile_gemm :
  (exists schedule final events, run_trace schedule initial = Returned (final, events) /\ collective_finished final) /\
  forall schedule final events, maximal_finite_execution initial schedule final events ->
  collective_finished final /\ phase_ordered_trace events /\
  (forall r c, (r < rows)%nat -> (c < N)%nat ->
     word_at (collective_memory final) (view_allocation vc) (Z.of_nat (r * N + c))
       (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c)))) /\
  (forall id offset, id <> view_allocation vc ->
     (forall instance, In instance instances -> id <> scratch_identity (instance_reservation instance)) ->
     phase_cell (collective_memory final) id offset = phase_cell memory id offset) /\
  (forall offset, (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
     phase_cell (collective_memory final) (view_allocation vc) offset = phase_cell memory (view_allocation vc) offset).
Proof.
  split.
  - destruct ots_finished_run_exists as [schedule [final [events [Run [Finished _]]]]].
    exists schedule, final, events; split; assumption.
  - intros schedule final events Maximal.
    pose proof (ots_maximal_finished schedule final events Maximal) as Finished.
    split; [exact Finished|].
    exact (ots_finished_refines_ordered_tile_gemm plan limit settings width alignment Hvalid Hprint Hops Hmask Harith Hnl_bd
      HM_bd HN_bd HP_bd Hgrid_bd Hshape_is caller instances declarations Hdecls_is realization wplan Hinstances_is
      capabilities values initial Hinitialized va vb vc vd alloc_a alloc_b alloc_c alloc_d rows kact spare Hvalues_shape Hcount Hrows_le Hkact_le
      Hea_ge Heb_ge Hec_ge Hea_bd Heb_bd Hec_bd Ha_facts Ha_readable Ha_init Hb_facts Hb_readable Hb_init Hc_facts
      Hc_writable Ha_neq_c Hb_neq_c Hcaller_disjoint Hed_ge Hed_bd Hd_facts Hd_readable Hd_init Hd_neq_c schedule final events (proj1 Maximal) Finished).
Qed.
End Candidate.
