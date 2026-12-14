(** * loop.map_group_pipeline: the pass rule with Extension.v's kernel-plan maps defined (#1639 part B, step 4;
    STATUS "PlanHyps agent").
    Extension.v carries [plan_hyps] and the maps [kfuel]/[kwgoff]/[kzalloc]/[kzoff]/[kreadonly] as section variables.
    Here they are per-instance definitions:
      kfuel := gp_kfuel plan threads (gp_sfuel serial)   (PlanHyps2; gp_sfuel is the serial source's execution fuel)
      kwgoff := 0, kzalloc := gp_kgalloc initial (gpp_z plan), kzoff := 0,
      kreadonly := gp_kreadonly plan (gp_kgalloc initial) (gp_kwgalloc initial) grid,
    and [plan_hyps] is PlanHyps2.gp_plan_hyps_closedX (start := PlanStartX.gp_kstart'') for every instance and case.
    The stage is StageX's (cases [gp_chain_caseX]: the source chain with phase-loop fuel <= gp_sfuel serial),
    with th_kernelA (PlanKernelAClosed) and th_kernel (PlanKernelBClosed) discharged, modulo the pieces still owned by
    the phase agents (PlanOpen.v), carried below as named section hypotheses [open_srcA] (phase A), [open_srcB] (phase B). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext Interleaving Barrier
  PhaseAdmission NormalizedInvocation SerialInvocation AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceAdmission OwnedSourcePreparation OwnedSourceStage
  NumericalExecutionPass NumericalExecutionHandle LaunchRefinement OwnedStageRepresentation.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan.
From Kcert.Forms.loop_map_group_pipeline Require Import Form PassCheck Candidate Pool PlanKernel PlanReady PlanThread0 Plan
  StageChain StagePlan StageReduce Stage StageFinal StageWorkgroup StageEnv StageFrames Pass Extension PlanStart PlanSegLen
  PlanOpen PlanHyps2 PrefixX PlanStartX StageChainLe StageX PlanKernelAClosed PlanKernelBClosed.
Import ListNotations.
Open Scope Z_scope.

Definition gp_sfuel target source selector schema (serial:checked_serial_source target source selector schema) : nat :=
  source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)).

Section Closed.
Local Notation kernel_of serial := (source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation params_of serial := (decoded_function_parameters (kernel_of serial)).
Local Notation body_of serial := (decoded_body (decoded_function_region (kernel_of serial))).
Local Notation owned_of prepared := (owned_preparation_kernel _ _ _ _ prepared).
Local Notation context target:=(PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).

Local Notation interface target source selector schema serial zpos Rm padw threads grid plan prepared :=
  (group_pipeline_check Index64 (params_of serial) (body_of serial) zpos Rm padw=Some plan /\
   gp_pass_checkb schema (params_of serial) plan Rm threads grid=true /\
   decoded_body (decoded_function_region (owned_of prepared))=gp_expected plan threads Index64 /\
   decoded_function_parameters (owned_of prepared)=params_of serial /\
   decoded_function_attributions (owned_of prepared)=gp_declarations plan /\
   source_contract_index target=Index64 /\
   config_alignment (source_contract_memory target) Store32=4).

Hypothesis open_srcA:forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  gp_open_srcA (baseline_settings target (gp_launch grid threads)) (prepared_initial invocation) plan grid threads Rm zR (params_of serial) (argument_environment arguments)
    (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))) (gp_sfuel target source selector schema serial) (source_contract_memory target) (context target).
Hypothesis open_srcB:forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  gp_open_srcB (baseline_settings target (gp_launch grid threads)) (prepared_initial invocation) plan grid threads Rm zR (params_of serial) (argument_environment arguments)
    (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))) (gp_sfuel target source selector schema serial) (source_contract_memory target) (context target).

Theorem gp_plan_hyps_case : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  exists kstart, gp_plan_hyps (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (gp_kfuel plan threads (gp_sfuel target source selector schema serial))
    (gp_kreadonly plan (gp_kgalloc (prepared_initial invocation)) (gp_kwgalloc (prepared_initial invocation)) grid)
    (gp_kowns plan threads (gp_kgalloc (prepared_initial invocation)) (gp_kgoff (prepared_initial invocation)) (gp_kwgalloc (prepared_initial invocation)) (fun _ => 0) grid)
    kstart
    (gp_kready plan threads zR (collective_memory (prepared_initial invocation)) (gp_kgalloc (prepared_initial invocation))
       (gp_kgoff (prepared_initial invocation)) (gp_kwgalloc (prepared_initial invocation)) (fun _ => 0) grid
       (gp_kgalloc (prepared_initial invocation) (gpp_z plan)) 0 (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))))
    (gp_ksite plan) gp_kloops.
Proof.
  intros target source selector schema serial zpos Rm padw threads grid plan candidate prepared Interface
    values entries arguments invocation zR final s mid Case.
  pose proof Interface as [Sc [Pc [Cb [Cp [Ca [Ix Al]]]]]].
  pose proof Case as [[Caller [Attached [Prepared [Range [Row _]]]]] _].
  pose proof (gp_pass_check_sound _ _ _ _ _ _ Pc) as Facts.
  destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  destruct (gpf_grid _ _ _ _ _ _ Facts) as [Grid G31].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Sc) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  destruct (gp_entries_cons _ _ _ _ _ _ _ Sc) as [ez [erest Entries]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  cbn [input_values input_caller serial_input] in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with (owned_of prepared) in Init.
  rewrite Cp,Cb in Init.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Init) as [[[[_ [Launch _]] _] _] [Settings _]].
  assert (G0:0<grid).
  { cbn [project_collective machine_settings] in Launch;rewrite Settings in Launch.
    destruct Launch as [[Gx _] _];exact Gx. }
  rewrite Settings.
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  unfold decoded_input_contract in Contract;cbn [input_values input_caller serial_input] in Contract;rewrite Ix in Contract.
  assert (Rows:0<=zR<2^64) by (rewrite Ix in Range;cbn in Range;lia).
  assert (Valid:runtime_arguments_valid Index64 (map snd (params_of serial)) values)
    by (destruct Contract as [Args _];first [exact Args|rewrite Ix in Args;exact Args]).
  exists (gp_kstart'' plan threads (params_of serial) zR (source_contract_memory target) (context target)
    (argument_environment arguments)).
  exact (gp_plan_hyps_closedX (baseline_settings target (gp_launch grid threads)) Ix Al grid threads G0 ltac:(lia) eq_refl
    plan (gpf_wviews _ _ _ _ _ _ Facts) (gpf_sizes _ _ _ _ _ _ Facts) _ _ _ Ca _
    (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) eq_refl _ _ _ _ _ Init
    Rm Grid eq_refl Valid (gpf_flat _ _ _ _ _ _ Facts) (gpf_ids _ _ _ _ _ _ Facts) ez erest Entries arguments Attached
    schema Contract zpos padw _ Sc Facts zR Row Rows _ _ (gp_sfuel target source selector schema serial)
    (source_contract_memory target) (context target)
    (gp_open_th_kernel_closed _ _ _ _ _ _ _ _ _ _ _ _ _ Interface _ _ _ _ _ _ _ _ Case)
    (open_srcB _ _ _ _ _ _ _ _ _ _ _ _ _ Interface _ _ _ _ _ _ _ _ Case)
    (gp_open_th_kernelA_closed _ _ _ _ _ _ _ _ _ _ _ _ _ Interface _ _ _ _ _ _ _ _ Case)
    (open_srcA _ _ _ _ _ _ _ _ _ _ _ _ _ Interface _ _ _ _ _ _ _ _ Case)).
Qed.

(** Extension.v's owned stage and refinement with the maps defined per instance. *)
Definition gp_owned_closed target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads))
  source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment :=
  let I := conj source_check (conj pass_check (conj candidate_body (conj candidate_parameters
        (conj candidate_attributions (conj index alignment))))) in
  group_pipeline_ownedX target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_parameters index (fun _ => gp_kfuel plan threads (gp_sfuel target source selector schema serial))
    gp_kgalloc gp_kgoff gp_kwgalloc (fun _ _ => 0) (fun initial => gp_kgalloc initial (gpp_z plan)) (fun _ => 0)
    (fun initial => gp_kreadonly plan (gp_kgalloc initial) (gp_kwgalloc initial) grid)
    (gp_plan_hyps_case target source selector schema serial zpos Rm padw threads grid plan candidate prepared I).

Theorem gp_refines_closed : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads))
  source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment,
  execution_stage_refines target source candidate selector schema
    (ExistingExecutionStage (SerialSourceStage serial))
    (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads)
      (gp_owned_closed target source selector schema serial zpos Rm padw threads grid plan candidate prepared
        source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment)).
Proof.
  intros target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment.
  pose (Interface:=conj source_check (conj pass_check (conj candidate_body (conj candidate_parameters
    (conj candidate_attributions (conj index alignment)))))).
  exact (group_pipeline_refinesX target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_parameters index (fun _ => gp_kfuel plan threads (gp_sfuel target source selector schema serial))
    gp_kgalloc gp_kgoff gp_kwgalloc (fun _ _ => 0) (fun initial => gp_kgalloc initial (gpp_z plan)) (fun _ => 0)
    (fun initial => gp_kreadonly plan (gp_kgalloc initial) (gp_kwgalloc initial) grid)
    (gp_plan_hyps_case _ _ _ _ _ _ _ _ _ _ _ _ _ Interface)
    (gp_pool_cover_case target source selector schema serial zpos Rm padw threads grid plan candidate prepared source_check pass_check)
    (gp_observed_global_case target source selector schema serial threads grid plan candidate prepared gp_kwgalloc
      (gp_wg_domain_case target source selector schema serial zpos Rm padw threads grid plan candidate prepared
        source_check pass_check candidate_attributions index alignment))
    (gp_start_case target source selector schema serial threads grid plan candidate prepared)
    (gp_frameA_case (fun _ _ => 0) _ _ _ _ _ _ _ _ _ _ _ _ _ Interface)
    (gp_frameB_case (fun _ _ => 0) _ _ _ _ _ _ _ _ _ _ _ _ _ Interface)).
Qed.

(** The pass rule ([ExactStepPass false group_pipeline_rule_closed]). *)
Definition group_pipeline_rule_closed := prepare_group_pipeline_exact_step gp_owned_closed gp_refines_closed.

Theorem group_pipeline_rule_closed_refines : forall target session source checked parameters step,
  group_pipeline_rule_closed target session source checked parameters=Some step ->
  execution_stage_refines _ _ _ _ _ checked (exact_execution_checked _ _ step).
Proof. exact (group_pipeline_step_refines gp_owned_closed gp_refines_closed). Qed.
End Closed.
