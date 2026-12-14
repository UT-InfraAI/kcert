(** * Stage.v with the launch-pool and caller-memory hypotheses discharged (#1639 part B, step 3b, stage item (3b)).
    - [gp_pool_cover_case]: every group [b < rows*D] has a thread of block [b] (Pool.gp_pool_cover on the
      prepared invocation's coalesced pool; rows <= Rm and grid = Rm*D from the pass check);
    - [gp_observed_global_case]: a caller id is never a workgroup copy, given that every [kwgalloc b w] is a
      non-global allocation of the prepared memory ([wg_domain]; Thread.gp_copy_facts: WorkgroupDomain);
    - [gp_start_case]: the chain starts from the caller memory, which the prepared memory extends.
    [group_pipeline_owned_final] / [group_pipeline_refines_final] are Stage.v's constants under the remaining
    hypotheses: [plan_hyps], [wg_domain], [frameA], [frameB]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence AddressBinding Interleaving Barrier Trace Progress PhaseAdmission AttributedInvocation StaticScratch
  NormalizedInvocation SerialInvocation ByteEncoding Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass LaunchRefinement.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total PassCheck Candidate RunSpec Pool PlanKernel PlanReady Plan
  PlanThread0 StageChain StageProducer StageCore StageReduce StageRow StageObligations StagePlan Stage.
Import ListNotations.

Lemma lookup_allocation_entry : forall entries id a,lookup_allocation entries id=Some a ->
  exists entry,In entry entries /\ entry_allocation entry=a.
Proof.
  induction entries as [|entry entries IH];intros id a Found;[discriminate|].
  cbn [lookup_allocation] in Found;destruct (Nat.eqb id (entry_identity entry)).
  - injection Found as <-;exists entry;split;[left|];reflexivity.
  - destruct (IH id a Found) as [e [In E]];exists e;split;[right|];assumption.
Qed.

Section Final.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan).
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector (gp_launch grid threads).
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Local Notation params:=(decoded_function_parameters kernel).
Local Notation iw:=(source_contract_index target).
Local Notation D:=(gpp_D plan).
Hypothesis source_check:group_pipeline_check Index64 params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis pass_check:gp_pass_checkb schema params plan Rm threads grid=true.
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=params.
Hypothesis index:source_contract_index target=Index64.

Variable kfuel:barrier_state -> nat.
Variables (kgalloc:barrier_state -> nat -> nat) (kgoff:barrier_state -> nat -> Z).
Variables (kwgalloc:barrier_state -> Z -> nat -> nat) (kwgoff:barrier_state -> nat -> Z).
Variables (kzalloc:barrier_state -> nat) (kzoff:barrier_state -> Z) (kreadonly:barrier_state -> nat -> Prop).
Local Notation case:=(gp_chain_case target source selector schema serial threads grid plan candidate prepared).
Local Notation owns initial:=(gp_kowns plan threads (kgalloc initial) (kgoff initial) (kwgalloc initial) (kwgoff initial) grid).

Hypothesis plan_hyps:forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  exists kstart, gp_plan_hyps (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (kfuel (prepared_initial invocation))
    (kreadonly (prepared_initial invocation)) (owns (prepared_initial invocation))
    kstart
    (gp_kready plan threads zR (collective_memory (prepared_initial invocation)) (kgalloc (prepared_initial invocation))
       (kgoff (prepared_initial invocation)) (kwgalloc (prepared_initial invocation)) (kwgoff (prepared_initial invocation)) grid
       (kzalloc (prepared_initial invocation)) (kzoff (prepared_initial invocation))
       (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))))
    (gp_ksite plan) gp_kloops.
Hypothesis wg_domain:forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall b w,(0 <= b < grid)%Z -> In w (gp_wviews plan) -> exists a,
    collective_memory (prepared_initial invocation) (kwgalloc (prepared_initial invocation) b w)=Some a /\
    allocation_domain a <> GlobalDomain.
Hypothesis frameA:forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat D)%nat -> gp_observed entries id ->
    phase_cell (mid o) id off=phase_cell (s o) id off \/
    exists l c,owns (prepared_initial invocation) (Z.of_nat o) l 1 id c /\ (4 * c <= off < 4 * c + 4)%Z.
Hypothesis frameB:forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat D)%nat -> gp_observed entries id ->
    phase_cell (s (S o)) id off=phase_cell (mid o) id off \/
    exists l c,owns (prepared_initial invocation) (Z.of_nat o) l 2 id c /\ (4 * c <= off < 4 * c + 4)%Z.

Lemma prepared_memory : forall values entries invocation,
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  exists rest,collective_memory (prepared_initial invocation)=listed_memory (entries ++ rest).
Proof.
  intros values entries invocation Prepared.
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Actual]].
  unfold initialize_owned_candidate in Actual.
  destruct (initialize_owned_invocation_memory _ _ _ _ _ _ _ _ _ Actual) as [_ Memory].
  cbn [input_caller serial_input] in Memory.
  unfold invocation_entries,extended_entries in Memory.
  eexists;exact Memory.
Qed.

Theorem gp_start_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall id offset,gp_observed entries id ->
    phase_cell (s 0%nat) id offset=phase_cell (collective_memory (prepared_initial invocation)) id offset.
Proof.
  intros values entries arguments invocation zR final s mid [_ [_ [Prepared [_ [_ Chain]]]]] id offset Observed.
  destruct Chain as [_ [_ [_ [_ [_ [S0 _]]]]]].
  destruct (prepared_memory values entries invocation Prepared) as [rest Memory].
  rewrite S0,Memory;unfold phase_cell,listed_memory.
  rewrite (lookup_allocation_caller _ _ _ Observed);reflexivity.
Qed.

Theorem gp_observed_global_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall b w id,(0 <= b < grid)%Z -> In w (gp_wviews plan) -> gp_observed entries id -> id <> kwgalloc (prepared_initial invocation) b w.
Proof.
  intros values entries arguments invocation zR final s mid Case b w id Hb Iw Observed E.
  destruct (wg_domain _ _ _ _ _ _ _ _ Case b w Hb Iw) as [a [Found Domain]].
  destruct Case as [Caller [_ [Prepared _]]].
  destruct Caller as [values' [entries' [Same [_ Globals]]]];injection Same as <- <-.
  destruct (prepared_memory values entries invocation Prepared) as [rest Memory].
  rewrite <-E,Memory in Found;unfold listed_memory in Found.
  rewrite (lookup_allocation_caller _ _ _ Observed) in Found.
  destruct (lookup_allocation_entry _ _ _ Found) as [entry [Inside <-]].
  apply caller_globalsb_spec in Globals;rewrite Forall_forall in Globals;exact (Domain (Globals entry Inside)).
Qed.

Theorem gp_pool_cover_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall b,(b < Z.to_nat zR * Z.to_nat D)%nat -> exists index thread,
    nth_error (collective_threads (prepared_initial invocation)) index=Some thread /\ thread_block thread=Z.of_nat b.
Proof.
  intros values entries arguments invocation zR final s mid [Caller [Attached [Prepared [RR [Row _]]]]] b Hb.
  pose proof (gp_pass_check_sound _ _ _ _ _ _ pass_check) as Facts.
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  destruct Contract as [Args [_ [_ [_ [Scalars _]]]]];cbn [input_values serial_input] in Args,Scalars.
  destruct (gp_row_value iw schema params values arguments plan Rm threads grid Facts Args Scalars Attached) as [zR' [R1 [_ Row']]].
  rewrite Row in Row';injection Row' as <-.
  destruct (gpf_grid _ _ _ _ _ _ Facts) as [Grid _];destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  assert (Bz:(Z.of_nat b < zR * D)%Z).
  { assert (Z.of_nat b < Z.of_nat (Z.to_nat zR * Z.to_nat D))%Z by lia.
    rewrite Nat2Z.inj_mul,!Z2Nat.id in H by lia;exact H. }
  assert (Bg:(Z.of_nat b < grid)%Z) by (rewrite Grid;clear - Bz R1 D0;nia).
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  pose proof (coalesced_attributed_pool_order _ _ _ _ _ _ _ _ _ Init) as Order.
  destruct (gp_pool_cover grid threads ltac:(lia) ltac:(lia) _ Order (Z.of_nat b) 0 ltac:(lia) ltac:(lia))
    as [ix [thread [Found [TB _]]]].
  exists ix,thread;split;[exact Found|exact TB].
Qed.

Definition group_pipeline_owned_final :=
  group_pipeline_owned target source selector schema serial zpos Rm padw threads grid plan candidate prepared source_check pass_check
    candidate_parameters index kfuel kgalloc kgoff kwgalloc kwgoff kzalloc kzoff kreadonly plan_hyps.

Theorem group_pipeline_refines_final : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage (SerialSourceStage serial))
  (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads) group_pipeline_owned_final).
Proof.
  exact (group_pipeline_refines target source selector schema serial zpos Rm padw threads grid plan candidate prepared source_check
    pass_check candidate_parameters index kfuel kgalloc kgoff kwgalloc kwgoff kzalloc kzoff kreadonly plan_hyps
    gp_pool_cover_case gp_observed_global_case gp_start_case frameA frameB).
Qed.
End Final.
