(** * Lift checked integer region equivalence to caller source refinement.
    The proof projects actual collective executions to the existing interpreter.
    Binary receipts can differ while the source contract remains unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence FixedViews SingleThread Interleaving Barrier Trace Progress PhaseAdmission
  AttributedInvocation NormalizedInvocation StaticScratch Invocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement.
From Kcert.Analyses Require Import base.ContractInitialization admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
Import ListNotations.

Theorem serial_program_outcome_matches_evaluation : forall target source selector schema
  (checked:checked_serial_source target source selector schema) digest receipt
  (Hrequest:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) digest receipt=true)
  values entries arguments fuel final memory,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema (serial_input values entries) ->
  caller_globalsb entries=true ->
  attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) values=Returned arguments ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
    (argument_environment arguments) (listed_memory entries)=Returned ([],final) ->
  program_outcome (serial_modeled_program _ _ _ _ checked digest receipt) (serial_input values entries) memory ->
  byte_memory_equiv (caller_result (serial_input values entries) final) memory.
Proof.
  intros target source selector schema checked digest receipt Hrequest values entries arguments fuel final memory Hi Hglobals Earguments Eeval
    [prepared [schedule [finished [events [Ep [Er [Hfinished He]]]]]]].
  destruct (serial_source_prepared _ _ _ _ checked _ _ _ _ Hi Hglobals Hrequest)
    as [reference [reference_arguments [Ereference [Ereference_arguments Einitial]]]].
  change (prepare_normalized_invocation target source selector (serial_input values entries) 0 digest receipt=Returned prepared) in Ep.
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

Theorem serial_contract_same_signature : forall target first second selector schema
  (first_checked:checked_serial_source target first selector schema) (second_checked:checked_serial_source target second selector schema),
  decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ first_checked))=
    decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked)) ->
  forall input,serial_source_contract _ _ _ _ first_checked input <-> serial_source_contract _ _ _ _ second_checked input.
Proof.
  intros target first second selector schema first_checked second_checked Eparameters input.
  unfold serial_source_contract,decoded_input_contract;rewrite Eparameters;reflexivity.
Qed.

Definition serial_execution_equal target first second := forall fuel context env memory,
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target) context ReturnExit [] first env memory=
    eval_region_in_context fuel (source_contract_index target) (source_contract_memory target) context ReturnExit [] second env memory.

Theorem identical_serial_sources_refine : forall target first second selector schema
  (first_checked:checked_serial_source target first selector schema) (second_checked:checked_serial_source target second selector schema)
  first_digest first_receipt
  (first_request:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ first_checked))) first_digest first_receipt=true)
  second_digest second_receipt
  (second_request:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked))) second_digest second_receipt=true),
  decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ first_checked))=
    decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked)) ->
  serial_execution_equal target
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ first_checked))))
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked)))) ->
  program_refines exact_source_observation (serial_source_contract _ _ _ _ first_checked)
    (serial_modeled_program _ _ _ _ first_checked first_digest first_receipt)
    (serial_modeled_program _ _ _ _ second_checked second_digest second_receipt).
Proof.
  intros target first second selector schema first_checked second_checked first_digest first_receipt first_request
    second_digest second_receipt second_request Eparameters Hregions input memory Hi Hout.
  destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
  assert (Hsecond:decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked)) schema
    (serial_input values entries)).
  { unfold decoded_input_contract in *;rewrite <- Eparameters;exact Hcontract. }
  destruct (serial_source_prepared _ _ _ _ first_checked _ _ _ _ Hcontract Hglobals first_request)
    as [prepared [arguments [Ep [Earguments Einitial]]]].
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ first_checked))
    as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hi]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ first_checked))
    _ _ _ _ Hcontract Earguments (serial_execution_context_checked _ Hlaunch)) as [final [Eeval Hextension]].
  assert (Esecond:attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked))) values=Returned arguments).
  { rewrite <- Eparameters;exact Earguments. }
  assert (Eeval_second:eval_region_in_context (source_execution_fuel _ _ _ _ _
      (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ first_checked)))
    (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ second_checked))))
    (argument_environment arguments) (listed_memory entries)=Returned ([],final)).
  { rewrite <- Hregions;exact Eeval. }
  pose proof (serial_program_outcome_matches_evaluation _ _ _ _ second_checked _ _ second_request _ _ _ _ _ _
    Hsecond Hglobals Esecond Eeval_second Hout) as Hcandidate.
  pose (family:=serial_program_family _ _ _ _ first_checked _ _ first_request).
  destruct (program_outcome_exists _ _ family (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [reference Hreference].
  pose proof (serial_program_outcome_matches_evaluation _ _ _ _ first_checked _ _ first_request _ _ _ _ _ _
    Hcontract Hglobals Earguments Eeval Hreference) as Hsource.
  apply exact_source_observed_result;eapply program_outcome_stable;[|exact Hreference].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Hsource|exact Hcandidate].
Qed.
