(** * The serial source outcome from a complete thread run.
    This is [serial_stage_outcome_matches_evaluation] with the evaluator replaced
    by an actual run of the serial thread to its finish. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence FixedViews SingleThread Interleaving Barrier Trace Progress PhaseAdmission
  AttributedInvocation NormalizedInvocation SourceInitialization StaticScratch Invocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement.
From Kcert.Analyses Require Import base.ContractInitialization admission.SourceAdmission.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch CompleteRefinement SerialRefinement.
Import ListNotations.

Lemma phase_run_execution : forall iw cfg context control memory steps final final_memory,
  phase_run iw cfg context control memory steps final final_memory -> thread_execution iw cfg context control memory final final_memory.
Proof.
  intros iw cfg context control memory steps final final_memory Run;induction Run;[constructor|].
  eapply thread_execution_step;eassumption.
Qed.

Theorem serial_stage_outcome_matches_execution : forall target source selector schema
  (checked:checked_serial_source target source selector schema)
  values entries arguments final memory,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema (serial_input values entries) ->
  caller_globalsb entries=true ->
  attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) values=Returned arguments ->
  thread_execution (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
      (argument_environment arguments)) (listed_memory entries) ThreadFinished final ->
  source_stage_outcome _ _ _ _ (SerialSourceStage checked) (serial_input values entries) memory ->
  byte_memory_equiv (caller_result (serial_input values entries) final) memory.
Proof.
  intros target source selector schema checked values entries arguments final memory Hi Hglobals Earguments Hcomplete
    [prepared [schedule [finished [events [Ep [Er [Hfinished He]]]]]]].
  destruct (serial_source_prepared_unbound _ _ _ _ checked _ _ Hi Hglobals)
    as [reference [reference_arguments [Ereference [Ereference_arguments Einitial]]]].
  change (prepare_source_invocation target source selector (serial_input values entries)=Returned prepared) in Ep.
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite Earguments in Ereference_arguments;inversion Ereference_arguments;subst reference_arguments.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
    as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hlaunch [Hfixed Hbarriers]]]]]]]]]].
  rewrite Einitial in Er.
  assert (Hviews:control_views descriptor_injective
    (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
      (argument_environment arguments))).
  { split;[exact Hfixed|];split;[|exact I].
    eapply contract_argument_environment_injective;[exact Hi|exact Hidentity|exact Earguments]. }
  destruct (single_thread_trace schedule descriptor_injective (baseline_settings target serial_launch_shape)
    (baseline_barriers (selected_contract target)) serial_launch_context
    (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
      (argument_environment arguments)) (listed_memory entries) finished events (serial_context_checked _ Hlaunch) Hviews Er)
    as [active [actual [Efinished [Hsteps Howner]]]].
  rewrite Efinished in Hfinished.
  unfold collective_finished in Hfinished;cbn [single_thread_state collective_threads] in Hfinished.
  pose proof (Forall_inv Hfinished) as Hhead.
  cbn [single_thread collective_thread thread_state] in Hhead;destruct Hhead as [Eactive _];subst active.
  assert (Eactual:actual=final) by (eapply completed_thread_execution_unique;[exact Hsteps|exact Hcomplete]).
  subst actual;rewrite Efinished in He.
  change (byte_memory_equiv (caller_result (serial_input values entries) final) memory) in He;exact He.
Qed.
