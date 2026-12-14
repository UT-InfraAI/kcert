(** * Serial interpretation bridges for launch-independent source stages.
    Complete observations use actual collective executions, without receipts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence FixedViews SingleThread Interleaving Barrier Trace Progress PhaseAdmission
  AttributedInvocation NormalizedInvocation SourceInitialization StaticScratch Invocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement.
From Kcert.Analyses Require Import base.ContractInitialization admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch CompleteRefinement SerialRefinement.
Import ListNotations.

Theorem serial_stage_outcome_matches_evaluation : forall target source selector schema
  (checked:checked_serial_source target source selector schema)
  values entries arguments fuel final memory,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema (serial_input values entries) ->
  caller_globalsb entries=true ->
  attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) values=Returned arguments ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
    (argument_environment arguments) (listed_memory entries)=Returned ([],final) ->
  source_stage_outcome _ _ _ _ (SerialSourceStage checked) (serial_input values entries) memory ->
  byte_memory_equiv (caller_result (serial_input values entries) final) memory.
Proof.
  intros target source selector schema checked values entries arguments fuel final memory Hi Hglobals Earguments Eeval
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
  assert (Hcomplete:thread_execution (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
    (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
      (argument_environment arguments)) (listed_memory entries) ThreadFinished final).
  { eapply eval_region_thread_execution;[exact Eeval|reflexivity]. }
  assert (Eactual:actual=final) by (eapply completed_thread_execution_unique;[exact Hsteps|exact Hcomplete]).
  subst actual;rewrite Efinished in He.
  change (byte_memory_equiv (caller_result (serial_input values entries) final) memory) in He;exact He.
Qed.

Theorem complete_serial_stages_refine : forall target first second selector schema
  (before:checked_serial_source target first selector schema) (after:checked_serial_source target second selector schema),
  decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))=
    decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)) ->
  serial_complete_region_refinement target
    (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))) schema
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before))))
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)))) ->
  source_stage_refines _ _ _ _ _ (SerialSourceStage before) (SerialSourceStage after).
Proof.
  intros target first second selector schema before after Eparameters Hregions input memory Hi Hout.
  destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
  assert (Hafter:decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after)) schema
    (serial_input values entries)).
  { unfold decoded_input_contract in *;rewrite <-Eparameters;exact Hcontract. }
  destruct (serial_source_prepared_unbound _ _ _ _ after _ _ Hafter Hglobals)
    as [prepared [arguments [Ep [Earguments Einitial]]]].
  assert (Ebefore:attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)))
    values=Returned arguments) by (rewrite Eparameters;exact Earguments).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ after))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hi]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after))
    _ _ _ _ Hafter Earguments (serial_execution_context_checked _ Hlaunch)) as [actual [Eactual Hextension]].
  destruct (Hregions values entries arguments _ actual Hcontract Ebefore Eactual)
    as [source_fuel [reference [Ereference Hobservations]]].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ after _ _ _ _ _ _
    Hafter Hglobals Earguments Eactual Hout) as Hcandidate.
  destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage before) (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [source_memory Hsource].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ before _ _ _ _ _ _
    Hcontract Hglobals Ebefore Ereference Hsource) as Hsource_memory.
  eapply source_stage_outcome_stable;[|exact Hsource].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Hsource_memory|].
  eapply byte_memory_equiv_trans;[exact Hobservations|exact Hcandidate].
Qed.

Theorem identical_serial_stages_refine : forall target first second selector schema
  (before:checked_serial_source target first selector schema) (after:checked_serial_source target second selector schema),
  source_stage_parameters _ _ _ _ (SerialSourceStage before)=source_stage_parameters _ _ _ _ (SerialSourceStage after) ->
  serial_execution_equal target (source_stage_body _ _ _ _ (SerialSourceStage before))
    (source_stage_body _ _ _ _ (SerialSourceStage after)) ->
  source_stage_refines _ _ _ _ _ (SerialSourceStage before) (SerialSourceStage after).
Proof.
  intros target first second selector schema before after Eparameters Hregions.
  apply complete_serial_stages_refine;[exact Eparameters|].
  intros values entries arguments fuel actual Hi Earguments Eactual.
  exists fuel,actual;split;[rewrite Hregions;exact Eactual|apply byte_memory_equiv_refl].
Qed.
