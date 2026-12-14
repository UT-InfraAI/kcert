(** * Shared current-stage operations, independent of refinement strength.
    Exact and numerical handles can use these checked-stage operations without
    constructing an exact refinement certificate for a numerical candidate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  SerialInvocation Invocation AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.InitializationEvidence base.ContractInitialization.
From Kcert.Framework Require Import SourceFamily SourceLaunch LaunchRefinement SourcePass SourceApi SourceInputContract SourceAdmission.
From Kcert.Emit Require Import NormalizedPrinter ContractPrinter.
From Kcert.Emit Require Import TargetMacroPrinter.
Import ListNotations.
Open Scope string_scope.
Unset Implicit Arguments.

Definition source_stage_api_emit_native target source selector schema (checked:checked_source_stage target source selector schema) :=
  print_contract_module_checked_with_macros
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (map snd (source_stage_parameters _ _ _ _ checked)) schema source.
Definition source_stage_api_emit target source selector schema (checked:checked_source_stage target source selector schema) :=
  print_normalized_module_checked_with_contract_floating
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) schema source.
Definition source_stage_api_input_check target source selector schema (checked:checked_source_stage target source selector schema) values entries :=
  check_input_contract (source_contract_index target) (source_contract_memory target)
    (map snd (source_stage_parameters _ _ _ _ checked)) schema values entries && caller_globalsb entries.
Definition source_stage_api_run target source selector schema (checked:checked_source_stage target source selector schema)
  (values:list runtime_binding) (entries:list allocation_entry) := match checked with
  | SerialSourceStage serial=>match attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage serial)) values with
      | Returned arguments=>eval_region_in_context (source_execution_fuel _ _ _ _ _
          (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial)))
          (source_contract_index target) (source_contract_memory target)
          (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
          (source_stage_body _ _ _ _ (SerialSourceStage serial)) (argument_environment arguments) (listed_memory entries)
      | _=>Unsupported "source caller argument attachment" end
  | LaunchedSourceStage launched=>execute_launched_source _ _ _ _ launched values entries end.
Definition source_stage_api_run_with_fuel target source selector schema (checked:checked_source_stage target source selector schema)
  (values:list runtime_binding) (entries:list allocation_entry) fuel := match checked with
  | SerialSourceStage serial=>match attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage serial)) values with
      | Returned arguments=>eval_region_in_context fuel
          (source_contract_index target) (source_contract_memory target)
          (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
          (source_stage_body _ _ _ _ (SerialSourceStage serial)) (argument_environment arguments) (listed_memory entries)
      | _=>Unsupported "source caller argument attachment" end
  | LaunchedSourceStage launched=>execute_launched_source _ _ _ _ launched values entries end.
Definition source_stage_api_execute target source selector schema checked values entries :=
  if source_stage_api_input_check target source selector schema checked values entries
  then source_stage_api_run target source selector schema checked values entries else Unsupported "source caller contract".
Definition source_stage_api_input_check_evidence target source selector schema (checked:checked_source_stage target source selector schema) values entries evidence :=
  check_input_contract_evidence (source_contract_index target) (source_contract_memory target)
    (map snd (source_stage_parameters _ _ _ _ checked)) schema values entries evidence && caller_globalsb entries.
Definition source_stage_api_execute_evidence target source selector schema checked values entries evidence :=
  if source_stage_api_input_check_evidence target source selector schema checked values entries evidence
  then source_stage_api_run target source selector schema checked values entries else Unsupported "source caller contract".
Definition source_stage_api_execute_bounded target source selector schema checked values entries evidence fuel :=
  if source_stage_api_input_check_evidence target source selector schema checked values entries evidence
  then source_stage_api_run_with_fuel target source selector schema checked values entries fuel else Unsupported "source caller contract".
Definition source_stage_api_plan := source_stage_launch.
Definition source_stage_api_resource_check := source_stage_request.

Theorem source_stage_api_checked_input_contract : forall target source selector schema checked values entries,
  source_stage_api_input_check target source selector schema checked values entries=true ->
  decoded_input_contract target (source_stage_kernel _ _ _ _ checked) schema (serial_input values entries) /\ caller_globalsb entries=true.
Proof.
  intros target source selector schema checked values entries Checked.
  unfold source_stage_api_input_check in Checked;apply Bool.andb_true_iff in Checked as [Input Globals].
  split;[apply check_input_contract_spec;exact Input|exact Globals].
Qed.
Theorem source_stage_api_execute_total : forall target source selector schema checked values entries,
  source_stage_api_input_check target source selector schema checked values entries=true ->
  exists final,source_stage_api_execute target source selector schema checked values entries=Returned ([],final).
Proof.
  intros target source selector schema checked values entries Check.
  destruct (source_stage_api_checked_input_contract _ _ _ _ _ _ _ Check) as [Input Globals].
  unfold source_stage_api_execute,source_stage_api_run;rewrite Check.
  destruct checked as [serial|launched].
  - assert (Length:List.length (source_stage_parameters _ _ _ _ (SerialSourceStage serial))=List.length values).
    { destruct Input as [Types _];pose proof (Forall2_length Types) as Length;rewrite length_map in Length;exact Length. }
    destruct (attach_arguments_complete _ _ Length) as [arguments Attached];rewrite Attached.
    destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
      as [A [B [C [D [E [F [G [H [Launch Rest]]]]]]]]].
    destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial))
      _ _ _ _ Input Attached (serial_execution_context_checked _ Launch)) as [final [Evaluated Extension]].
    exists final;exact Evaluated.
  - apply execute_launched_source_total.
    exists values,entries;split;[reflexivity|split;[exact Input|exact Globals]].
Qed.
Theorem source_stage_api_execute_outcome : forall target source selector schema checked values entries final,
  source_stage_api_execute target source selector schema checked values entries=Returned ([],final) ->
  source_stage_outcome _ _ _ _ checked (serial_input values entries) (caller_result (serial_input values entries) final).
Proof.
  intros target source selector schema checked values entries final Execute.
  unfold source_stage_api_execute,source_stage_api_run in Execute.
  destruct (source_stage_api_input_check _ _ _ _ _ _ _) eqn:Check;[|discriminate].
  destruct (source_stage_api_checked_input_contract _ _ _ _ _ _ _ Check) as [Input Globals].
  destruct checked as [serial|launched].
  - destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Attached;try discriminate.
    destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage serial) (serial_input values entries)
      ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [memory Outcome].
    pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ serial _ _ _ _ _ _ Input Globals Attached Execute Outcome) as Equal.
    eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact Equal|exact Outcome].
  - apply execute_launched_source_outcome;exact Execute.
Qed.
Theorem source_stage_api_evidence_bridge : forall target source selector schema checked values entries evidence final,
  source_stage_api_execute_evidence target source selector schema checked values entries evidence=Returned ([],final) ->
  source_stage_api_execute target source selector schema checked values entries=Returned ([],final).
Proof.
  intros target source selector schema checked values entries evidence final Execute.
  unfold source_stage_api_execute_evidence in Execute.
  destruct (source_stage_api_input_check_evidence _ _ _ _ _ _ _ _) eqn:Check;[|discriminate].
  unfold source_stage_api_input_check_evidence in Check;apply Bool.andb_true_iff in Check as [Input Globals].
  assert (Accepted:source_stage_api_input_check target source selector schema checked values entries=true).
  { unfold source_stage_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;
      eapply checked_input_contract_evidence;exact Input|exact Globals]. }
  unfold source_stage_api_execute;rewrite Accepted;exact Execute.
Qed.
Theorem source_stage_api_evidence_outcome : forall target source selector schema checked values entries evidence final,
  source_stage_api_execute_evidence target source selector schema checked values entries evidence=Returned ([],final) ->
  source_stage_outcome _ _ _ _ checked (serial_input values entries) (caller_result (serial_input values entries) final).
Proof. intros;eapply source_stage_api_execute_outcome;eapply source_stage_api_evidence_bridge;exact H. Qed.
Theorem source_stage_api_bounded_outcome : forall target source selector schema checked values entries evidence fuel final,
  source_stage_api_execute_bounded target source selector schema checked values entries evidence fuel=Returned ([],final) ->
  source_stage_outcome _ _ _ _ checked (serial_input values entries) (caller_result (serial_input values entries) final).
Proof.
  intros target source selector schema checked values entries evidence fuel final Execute.
  unfold source_stage_api_execute_bounded,source_stage_api_run_with_fuel in Execute.
  destruct (source_stage_api_input_check_evidence _ _ _ _ _ _ _ _) eqn:Check;[|discriminate].
  assert (Accepted:source_stage_api_input_check target source selector schema checked values entries=true).
  { unfold source_stage_api_input_check_evidence in Check;apply Bool.andb_true_iff in Check as [Input Globals].
    unfold source_stage_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;
      eapply checked_input_contract_evidence;exact Input|exact Globals]. }
  destruct (source_stage_api_checked_input_contract _ _ _ _ _ _ _ Accepted) as [Input Globals].
  destruct checked as [serial|launched].
  - destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Attached;try discriminate.
    destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage serial) (serial_input values entries)
      ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [memory Outcome].
    pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ serial _ _ _ _ _ _ Input Globals Attached Execute Outcome) as Equal.
    eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact Equal|exact Outcome].
  - apply execute_launched_source_outcome;exact Execute.
Qed.

(** Compatibility is definitional. The existing exact API need not change. *)
Theorem source_stage_api_emit_exact : forall target session handle,
  source_stage_api_emit target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle)=source_api_emit target session handle.
Proof. reflexivity. Qed.
Theorem source_stage_api_execute_exact : forall target session handle values entries,
  source_stage_api_execute target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) values entries=source_api_execute target session handle values entries.
Proof. reflexivity. Qed.
Theorem source_stage_api_bounded_exact : forall target session handle values entries evidence fuel,
  source_stage_api_execute_bounded target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) values entries evidence fuel=source_api_execute_bounded target session handle values entries evidence fuel.
Proof. reflexivity. Qed.
Theorem source_stage_api_resource_exact : forall target session handle digest receipt,
  source_stage_api_resource_check target (stage_source _ _ _ _ _ handle) (session_selector _ session) (session_schema _ session)
    (stage_checked _ _ _ _ _ handle) digest receipt=source_api_resource_check target session handle digest receipt.
Proof. reflexivity. Qed.
