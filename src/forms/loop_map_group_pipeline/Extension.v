(** * loop.map_group_pipeline: the pass rule (#1639 part B, step 4).
    Instantiates Pass.v's owned stage and refinement with StageFinal.v's [group_pipeline_owned_final] /
    [group_pipeline_refines_final], with the workgroup copies at [gp_kwgalloc] (StageWorkgroup.v), which discharges
    StageFinal's [wg_domain], and the global footprint maps at [gp_kgalloc]/[gp_kgoff] (the caller's argument views,
    [gp_kgalloc_case]). [frameA]/[frameB] come from StageFrames ([gp_frameA_case]/[gp_frameB_case]). The one remaining
    StageFinal hypothesis, [plan_hyps], is carried as a Section hypothesis in StageFinal's form, for every instance of the
    candidate interface, together with the
    kernel-plan functions [kfuel]/[kwgoff]/[kzalloc]/[kzoff]/[kreadonly].
    The StrictPassCatalog row (not registered until these hypotheses are discharged):
      {|kdsl_pass_name:="loop.map_group_pipeline";kdsl_pass_version:=1;kdsl_pass_stage:=NormalizedGpuStage;
        kdsl_pass_rule:=ExactStepPass false group_pipeline_rule|} *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments Interleaving Barrier PhaseAdmission
  NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceAdmission OwnedSourcePreparation OwnedSourceStage
  NumericalExecutionPass NumericalExecutionHandle LaunchRefinement OwnedStageRepresentation.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan.
From Kcert.Forms.loop_map_group_pipeline Require Import Form PassCheck Candidate PlanKernel PlanReady PlanThread0 Plan StageChain StagePlan
  StageReduce Stage StageFinal StageWorkgroup StageEnv StageFrames Pass.
Import ListNotations.

Section Extension.
Local Notation kernel_of serial := (source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation params_of serial := (decoded_function_parameters (kernel_of serial)).
Local Notation body_of serial := (decoded_body (decoded_function_region (kernel_of serial))).
Local Notation owned_of prepared := (owned_preparation_kernel _ _ _ _ prepared).

Variable kfuel:barrier_state -> nat.
Variable kwgoff:barrier_state -> nat -> Z.
Local Notation kgalloc:=gp_kgalloc.
Local Notation kgoff:=gp_kgoff.
Variables (kzalloc:barrier_state -> nat) (kzoff:barrier_state -> Z) (kreadonly:barrier_state -> nat -> Prop).
Local Notation owns plan threads grid initial:=(gp_kowns plan threads (kgalloc initial) (kgoff initial) (gp_kwgalloc initial)
  (kwgoff initial) grid).

(** The candidate interface of one instance (Pass.v's [gp_owned] premises). *)
Local Notation interface target source selector schema serial zpos Rm padw threads grid plan prepared :=
  (group_pipeline_check Index64 (params_of serial) (body_of serial) zpos Rm padw=Some plan /\
   gp_pass_checkb schema (params_of serial) plan Rm threads grid=true /\
   decoded_body (decoded_function_region (owned_of prepared))=gp_expected plan threads Index64 /\
   decoded_function_parameters (owned_of prepared)=params_of serial /\
   decoded_function_attributions (owned_of prepared)=gp_declarations plan /\
   source_contract_index target=Index64 /\
   config_alignment (source_contract_memory target) Store32=4).

Hypothesis plan_hyps:forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_case target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  exists kstart, gp_plan_hyps (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (kfuel (prepared_initial invocation))
    (kreadonly (prepared_initial invocation)) (owns plan threads grid (prepared_initial invocation))
    kstart
    (gp_kready plan threads zR (collective_memory (prepared_initial invocation)) (kgalloc (prepared_initial invocation))
       (kgoff (prepared_initial invocation)) (gp_kwgalloc (prepared_initial invocation)) (kwgoff (prepared_initial invocation)) grid
       (kzalloc (prepared_initial invocation)) (kzoff (prepared_initial invocation))
       (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))))
    (gp_ksite plan) gp_kloops.
(** StageFinal's [frameA]/[frameB] for the concrete maps (StageFrames + [gp_env_agrees_case]). *)
Section Frames.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module).
Variable prepared:owned_source_preparation target candidate selector (gp_launch grid threads).
Hypothesis Interface:interface target source selector schema serial zpos Rm padw threads grid plan prepared.
Local Notation case:=(gp_chain_case target source selector schema serial threads grid plan candidate prepared).

Lemma gp_case_agrees : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid -> forall o,(o < Z.to_nat zR * Z.to_nat (gpp_D plan))%nat ->
  gp_env_agrees arguments plan (gp_kgalloc (prepared_initial invocation)) (gp_kgoff (prepared_initial invocation)).
Proof.
  intros values entries arguments invocation zR final s mid Case o Ho.
  destruct Interface as [Sc [Pc [_ [Cp [Ca [Ix Al]]]]]].
  pose proof Case as [Caller [Attached [_ [_ [Row Chain]]]]].
  destruct (gp_stage_frame_inputs target source selector schema serial zpos Rm padw threads grid plan Sc Pc Ix
    values entries arguments zR final s mid Caller Attached Row Chain) as [_ [_ [_ [_ [_ [Gz Th]]]]]].
  assert (Hz:(0 < zR * gpp_D plan)%Z).
  { assert (Hn:(0 < Z.to_nat zR * Z.to_nat (gpp_D plan))%nat) by (clear - Ho;lia).
    apply Nat.lt_0_mul' in Hn as [H1 H2];clear - H1 H2;nia. }
  exact (gp_env_agrees_case target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    Sc Pc Cp Ca Ix Al values entries arguments invocation zR final s mid Case ltac:(lia)).
Qed.

Theorem gp_frameA_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat (gpp_D plan))%nat -> gp_observed entries id ->
    phase_cell (mid o) id off=phase_cell (s o) id off \/
    exists l c,owns plan threads grid (prepared_initial invocation) (Z.of_nat o) l 1 id c /\ (4 * c <= off < 4 * c + 4)%Z.
Proof.
  intros values entries arguments invocation zR final s mid Case o id off Ho _.
  pose proof (gp_case_agrees _ _ _ _ _ _ _ _ Case o Ho) as Agree.
  destruct Interface as [Sc [Pc [_ [_ [_ [Ix _]]]]]].
  destruct Case as [Caller [Attached [_ [_ [Row Chain]]]]].
  exact (gp_frameA_stage target source selector schema serial zpos Rm padw threads grid plan Sc Pc Ix
    values entries arguments zR final s mid _ _ (gp_kwgalloc (prepared_initial invocation)) (kwgoff (prepared_initial invocation))
    Caller Attached Row Chain Agree o id off Ho).
Qed.

Theorem gp_frameB_case : forall values entries arguments invocation zR final s mid,
  case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat (gpp_D plan))%nat -> gp_observed entries id ->
    phase_cell (s (S o)) id off=phase_cell (mid o) id off \/
    exists l c,owns plan threads grid (prepared_initial invocation) (Z.of_nat o) l 2 id c /\ (4 * c <= off < 4 * c + 4)%Z.
Proof.
  intros values entries arguments invocation zR final s mid Case o id off Ho _.
  pose proof (gp_case_agrees _ _ _ _ _ _ _ _ Case o Ho) as Agree.
  destruct Interface as [Sc [Pc [_ [_ [_ [Ix _]]]]]].
  destruct Case as [Caller [Attached [_ [_ [Row Chain]]]]].
  exact (gp_frameB_stage target source selector schema serial zpos Rm padw threads grid plan Sc Pc Ix
    values entries arguments zR final s mid _ _ (gp_kwgalloc (prepared_initial invocation)) (kwgoff (prepared_initial invocation))
    Caller Attached Row Chain Agree o id off Ho).
Qed.
End Frames.

Definition gp_owned_ext target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads))
  source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment :=
  group_pipeline_owned_final target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_parameters index kfuel kgalloc kgoff gp_kwgalloc kwgoff kzalloc kzoff kreadonly
    (plan_hyps target source selector schema serial zpos Rm padw threads grid plan candidate prepared
      (conj source_check (conj pass_check (conj candidate_body (conj candidate_parameters
        (conj candidate_attributions (conj index alignment))))))).

Theorem gp_refines_ext : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads))
  source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment,
  execution_stage_refines target source candidate selector schema
    (ExistingExecutionStage (SerialSourceStage serial))
    (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads)
      (gp_owned_ext target source selector schema serial zpos Rm padw threads grid plan candidate prepared
        source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment)).
Proof.
  intros target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment.
  pose (Interface:=conj source_check (conj pass_check (conj candidate_body (conj candidate_parameters
    (conj candidate_attributions (conj index alignment)))))).
  exact (group_pipeline_refines_final target source selector schema serial zpos Rm padw threads grid plan candidate prepared
    source_check pass_check candidate_parameters index kfuel kgalloc kgoff gp_kwgalloc kwgoff kzalloc kzoff kreadonly
    (plan_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ Interface)
    (gp_wg_domain_case target source selector schema serial zpos Rm padw threads grid plan candidate prepared
      source_check pass_check candidate_attributions index alignment)
    (gp_frameA_case _ _ _ _ _ _ _ _ _ _ _ _ _ Interface) (gp_frameB_case _ _ _ _ _ _ _ _ _ _ _ _ _ Interface)).
Qed.

(** The pass rule ([ExactStepPass false group_pipeline_rule]). *)
Definition group_pipeline_rule := prepare_group_pipeline_exact_step gp_owned_ext gp_refines_ext.

Theorem group_pipeline_rule_refines : forall target session source checked parameters step,
  group_pipeline_rule target session source checked parameters=Some step ->
  execution_stage_refines _ _ _ _ _ checked (exact_execution_checked _ _ step).
Proof. exact (group_pipeline_step_refines gp_owned_ext gp_refines_ext). Qed.
End Extension.
