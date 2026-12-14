(** * ExtensionClosed's [open_th_kernel] (#1639 step 3b, phase B): PlanKernelB.gp_open_th_kernel_case under the
    pass interface and a chain case, with gp_plan_hyps_case's preamble. *)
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
  PlanOpen PlanHyps2 PrefixX PlanStartX StageChainLe StageX PlanKernelA PlanKernelB.
Import ListNotations.

Section KernelBClosed.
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


Theorem gp_open_th_kernel_closed : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  gp_open_th_kernel (prepared_initial invocation) plan grid threads zR (params_of serial).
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
  idtac.
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  unfold decoded_input_contract in Contract;cbn [input_values input_caller serial_input] in Contract;rewrite Ix in Contract.
  assert (Rows:0<=zR<2^64) by (rewrite Ix in Range;cbn in Range;lia).
  assert (Valid:runtime_arguments_valid Index64 (map snd (params_of serial)) values)
    by (destruct Contract as [Args _];first [exact Args|rewrite Ix in Args;exact Args]).
  exact (gp_open_th_kernel_case (baseline_settings target (gp_launch grid threads)) Ix Al grid threads G0 ltac:(lia) eq_refl
    plan (gpf_wviews _ _ _ _ _ _ Facts) (gpf_sizes _ _ _ _ _ _ Facts) _ _ _ Ca _
    (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) eq_refl _ _ _ _ _ Init
    Rm Grid eq_refl Valid (gpf_ids _ _ _ _ _ _ Facts) ez erest Entries arguments Attached
    schema Contract zpos padw _ Sc Facts zR).
Qed.
End KernelBClosed.
