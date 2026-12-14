(** * The owned-stage plumbing of [loop.map_group_pipeline] (#1639 part B, step 3b, stage side).
    Stage.v instantiates this section. Two kernel facts are abstract here:
    - [producer]: every prepared invocation has a phase certificate (the plan agent's built plan,
      [PhaseCertificate.plan_phase_certificate]);
    - [kernel_matches]: every finished candidate execution leaves, on the caller allocations, the memory of a
      complete serial run of the source body ([GroupFinal.finished_serial_cell] with the serial group chain).
    From them [core_owned] is the admitted owned stage and [core_refines] its refinement of the serial stage,
    following [row_scan_stage.StagedStage] ([staged_owned], [staged_refines]). *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep ThreadCorrespondence
  Interleaving Barrier Trace Progress PhaseAdmission AttributedInvocation NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import LaunchRefinement.
From Kcert.Forms.row_scan_stage Require Import SerialOutcome.
Import ListNotations.

Section Core.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variable shape:launch_shape.
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector shape.
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=decoded_function_parameters kernel.

Hypothesis producer:forall input invocation,
  source_stage_callers _ _ _ _ stage input ->
  owned_source_prepare _ _ _ _ prepared input=Returned invocation -> phase_source_certificate (prepared_initial invocation).

Hypothesis kernel_matches:forall values entries invocation schedule final events,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  run_trace schedule (prepared_initial invocation)=Returned (final,events) -> collective_finished final ->
  exists arguments source_final,
    attach_arguments (decoded_function_parameters kernel) values=Returned arguments /\
    thread_execution (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
      (initial_thread_control (decoded_body (decoded_function_region kernel)) (argument_environment arguments))
      (listed_memory entries) ThreadFinished source_final /\
    byte_memory_equiv (caller_result (serial_input values entries) source_final)
      (caller_result (serial_input values entries) (collective_memory final)).

Definition core_owned : admitted_owned_source_stage target source selector schema stage candidate selector shape.
Proof.
  refine {|owned_stage_preparation:=prepared;owned_stage_parameter_preservation:=_;owned_stage_phase_producer:=producer|}.
  unfold source_stage_parameters;exact candidate_parameters.
Defined.

Theorem core_refines : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage stage) (OwnedExecutionStage source selector stage shape core_owned).
Proof.
  intros input memory Caller Outcome.
  cbn [execution_stage_outcome execution_stage_callers] in Caller,Outcome|-*.
  destruct Outcome as [invocation [schedule [final [events [Prepared [Run [Finished Result]]]]]]].
  destruct (source_stage_outcome_exists _ _ _ _ stage _ Caller) as [source_memory Source].
  pose proof Caller as Caller';destruct Caller' as [values [entries [-> [Contract Global]]]].
  destruct (kernel_matches values entries invocation schedule final events Caller Prepared Run Finished)
    as [arguments [source_final [Attached [Execution Agree]]]].
  assert (Source_equiv:byte_memory_equiv (caller_result (serial_input values entries) source_final) source_memory)
    by exact (serial_stage_outcome_matches_execution target source selector schema serial values entries arguments source_final
      source_memory Contract Global Attached Execution Source).
  eapply source_stage_outcome_stable;[|exact Source].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source_equiv|].
  eapply byte_memory_equiv_trans;[exact Agree|].
  eapply byte_memory_equiv_trans;[|exact Result].
  intros id;rewrite (owned_stage_result_retirement_frame _ _ _ _ _ _ _ _ core_owned _ _ final id Prepared).
  destruct (caller_result _ (collective_memory final) id);[apply allocation_equiv_refl|exact I].
Qed.
End Core.

(** ** [kernel_matches] from every complete big-step source run. The serial source's admission supplies the run
    ([source_execution_total]); the owned preparation supplies the attached arguments. Stage.v proves
    [kernel_matches_eval] by unrolling the source run group by group ([SameGroupUnroll.nest_unroll]). *)
Section CoreEval.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variable shape:launch_shape.
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector shape.
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=decoded_function_parameters kernel.

Hypothesis kernel_matches_eval:forall values entries arguments fuel source_final invocation schedule final events,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments (decoded_function_parameters kernel) values=Returned arguments ->
  eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
    (decoded_body (decoded_function_region kernel)) (argument_environment arguments) (listed_memory entries)=Returned ([],source_final) ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  run_trace schedule (prepared_initial invocation)=Returned (final,events) -> collective_finished final ->
  byte_memory_equiv (caller_result (serial_input values entries) source_final)
    (caller_result (serial_input values entries) (collective_memory final)).

Theorem kernel_matches_of_eval : forall values entries invocation schedule final events,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  run_trace schedule (prepared_initial invocation)=Returned (final,events) -> collective_finished final ->
  exists arguments source_final,
    attach_arguments (decoded_function_parameters kernel) values=Returned arguments /\
    thread_execution (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
      (initial_thread_control (decoded_body (decoded_function_region kernel)) (argument_environment arguments))
      (listed_memory entries) ThreadFinished source_final /\
    byte_memory_equiv (caller_result (serial_input values entries) source_final)
      (caller_result (serial_input values entries) (collective_memory final)).
Proof.
  intros values entries invocation schedule final events Caller Prepared Run Finished.
  pose proof Caller as Caller';destruct Caller' as [values' [entries' [Same [Contract Global]]]].
  injection Same as <- <-.
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global' Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Init) as [_ [_ [_ [_ [arguments [_ [Attached _]]]]]]].
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Attached.
  rewrite candidate_parameters in Attached;cbn [input_values serial_input] in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial))
    _ _ _ _ Contract Attached (serial_execution_context_checked _ Launch)) as [source_final [Eval _]].
  exists arguments,source_final;split;[exact Attached|split].
  - eapply eval_region_thread_execution;[exact Eval|reflexivity].
  - exact (kernel_matches_eval values entries arguments _ source_final invocation schedule final events Caller Attached Eval
      Prepared Run Finished).
Qed.

Definition eval_owned (producer:forall input invocation,source_stage_callers _ _ _ _ stage input ->
  owned_source_prepare _ _ _ _ prepared input=Returned invocation -> phase_source_certificate (prepared_initial invocation)) :=
  core_owned target source selector schema serial shape candidate prepared candidate_parameters producer.

Theorem eval_refines : forall producer,execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage stage) (OwnedExecutionStage source selector stage shape (eval_owned producer)).
Proof.
  intros producer;exact (core_refines target source selector schema serial shape candidate prepared candidate_parameters producer
    kernel_matches_of_eval).
Qed.
End CoreEval.
