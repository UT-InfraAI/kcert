(** * The closed group-pipeline rule (#1639): ExtensionClosed's [Closed] section instantiated with the phase-A source
    and phase-B source obligations PlanSrcAClosed.gp_open_srcA_closed and PlanSrcBClosed.gp_open_srcB_closed. The kernel
    obligations ([gp_open_th_kernel_closed], [gp_open_th_kernelA_closed]) are already wired inside
    ExtensionClosed.gp_plan_hyps_case. PlanSrcBClosed's [th_dup_ready_closed] is proved here from
    PlanDupReady.gp_th_dup_ready, with its [dup_static] from PlanDupStatic.gp_dup_static_closed (the pass check's
    [gp_dupsb]). The rule takes no hypotheses. *)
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
From Kcert.Forms.loop_map_group_pipeline Require Import ExtensionClosed PlanSrcAClosed PlanSrcBClosed PlanSrcG4 PlanDupReady PlanDupStatic Extent.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Spec.ir Require Import RuntimeMemory.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import RunSpec.
Import ListNotations.
Open Scope Z_scope.

Section Final.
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
(** PlanSrcBClosed's [th_dup_ready_closed], from PlanDupReady.gp_th_dup_ready under gp_plan_hyps_case's preamble. *)
Theorem gp_th_dup_ready_closed : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  forall index thread e, nth_error (collective_threads (prepared_initial invocation)) index = Some thread ->
  In e (gpp_dupsA plan) ->
  exists dv E a, argument_environment arguments (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) /\
    gp_dense_ready Index64 (source_contract_memory target)
      (execution_access_context (plan_context (baseline_settings target (gp_launch grid threads)) thread)) ReadAccess
      (collective_memory (prepared_initial invocation)) dv E a /\
    gp_base_of plan (thread_block thread) e + ge_sz e <= E.
Proof.
  intros target source selector schema serial zpos Rm padw threads grid plan candidate prepared Interface
    values entries arguments invocation zR final s mid Case index thread e Found Ie.
  pose proof (gp_dup_static_closed target source selector schema serial zpos Rm padw threads grid plan candidate prepared Interface
    values entries arguments invocation zR final s mid Case) as DS.
  pose proof Interface as [Sc [Pc [Cb [Cp [Ca [Ix Al]]]]]].
  pose proof Case as [[Caller [Attached [Prepared [Range [Row _]]]]] _].
  pose proof (gp_pass_check_sound _ _ _ _ _ _ Pc) as Facts.
  destruct (gpf_threads _ _ _ _ _ _ Facts) as [Th _].
  destruct (gpf_grid _ _ _ _ _ _ Facts) as [Grid G31].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  cbn [input_values input_caller serial_input] in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with (owned_of prepared) in Init.
  rewrite Cp,Cb in Init.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Init) as [[[[_ [Launch _]] _] _] [Settings _]].
  assert (G0:0<grid).
  { cbn [project_collective machine_settings] in Launch;rewrite Settings in Launch.
    destruct Launch as [[Gx _] _];exact Gx. }
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  unfold decoded_input_contract in Contract;cbn [input_values input_caller serial_input] in Contract;rewrite Ix in Contract.
  assert (Valid:runtime_arguments_valid Index64 (map snd (params_of serial)) values)
    by (destruct Contract as [Args _];first [exact Args|rewrite Ix in Args;exact Args]).
  exact (gp_th_dup_ready (baseline_settings target (gp_launch grid threads)) Al grid threads G0 ltac:(lia) eq_refl
    plan _ _ _ _ _ _ _ _ Init Rm Valid (gpf_flat _ _ _ _ _ _ Facts) arguments Attached schema Contract zpos padw _ Sc Facts
    DS index thread e Found Ie).
Qed.

(** The pass rule ([ExactStepPass false group_pipeline_rule_final]). *)
Definition group_pipeline_rule_final := group_pipeline_rule_closed gp_open_srcA_closed (gp_open_srcB_closed gp_th_dup_ready_closed).

Theorem group_pipeline_rule_final_refines : forall target session source checked parameters step,
  group_pipeline_rule_final target session source checked parameters=Some step ->
  execution_stage_refines _ _ _ _ _ checked (exact_execution_checked _ _ step).
Proof. exact (group_pipeline_rule_closed_refines gp_open_srcA_closed (gp_open_srcB_closed gp_th_dup_ready_closed)). Qed.
End Final.

