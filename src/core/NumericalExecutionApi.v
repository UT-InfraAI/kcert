(** * Typed numerical gateway and finite replay projections.
    A compiled constructor selects the context, policy, and immutable catalog.
    Replay reconstructs proof-bearing handles; receipts contain only finite
    data. Owned stages retain actual scratch preparation. No approximate pass is registered here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
Open Scope Z_scope.
From Kcert.Spec.ir Require Import NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import NormalizedInvocation ByteMemory ByteEncoding.
From Kcert.Spec.problem Require Import NumericalObservation PassInterface InputContract.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Framework Require Import SourceNumericalPolicy NumericalSourcePass NumericalBudgetRecipe SourceNumericalContext SourceStageApi OwnedStageRepresentation OwnedStageProgram.
From Kcert.Core Require Import OwnedStageApi.
From Kcert.Framework Require Import NumericalExecutionPass NumericalExecutionRecipe.
From Kcert.Core Require Import NumericalExecutionBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Framework Require Import NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog.
From Kcert.Emit Require Import TargetMacroPrinter.
Import ListNotations.
Unset Implicit Arguments.

(** A finite description preserves the preparation variant. It is receipt data;
    the owned case is executed with its actual owned preparation. *)
Inductive execution_launch_description :=
  | ExistingLaunchDescription (plan:source_launch_plan)
  | OwnedLaunchDescription (shape:launch_shape).
Definition describe_execution_launch target source selector schema
  (checked:checked_execution_stage target source selector schema) := match checked with
  | ExistingExecutionStage previous=>ExistingLaunchDescription (source_stage_launch _ _ _ _ previous)
  | OwnedExecutionStage _ _ _ shape owned=>OwnedLaunchDescription shape end.

Record numerical_execution_receipt_data := {
  execution_receipt_original:normalized_module;
  execution_receipt_selector:kernel_selector;
  execution_receipt_contract:input_contract_schema;
  execution_receipt_target:target_selection;
  execution_receipt_source:normalized_module;
  execution_receipt_generation:nat;
  execution_receipt_launch:execution_launch_description;
  execution_receipt_recipe:numerical_budget_recipe;
  execution_receipt_limit:numerical_budget_recipe;
  execution_receipt_context:source_numerical_context_descriptor;
  execution_receipt_policy:string;
  execution_receipt_catalog:string;
  execution_receipt_foundations:list string;
  execution_receipt_order:byte_order;
  execution_receipt_catalog_entries:list source_catalog_entry
}.
Record numerical_execution_replay_data := {
  execution_replay_schedule:list source_pass_proposal;
  execution_replay_final:numerical_execution_receipt_data
}.
Section Gateway.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Record numerical_execution_gateway := {
  execution_gateway_catalog:compiled_numerical_execution_catalog context
}.
Definition numerical_execution_api_initial := initial_numerical_execution_handle context.
Definition numerical_execution_api_descriptions gateway :=
  execution_catalog_descriptions context (execution_gateway_catalog gateway).
Definition numerical_execution_api_apply gateway handle proposal :=
  execution_catalog_apply context (execution_gateway_catalog gateway) handle proposal.
Definition numerical_execution_api_replay gateway schedule :=
  execution_catalog_replay context (execution_gateway_catalog gateway) schedule.
Definition numerical_execution_api_emit (handle:numerical_execution_handle context) :=
  print_normalized_module_checked_with_contract_floating
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (session_schema _ session) (execution_handle_source context handle).
Definition numerical_execution_api_input_check (handle:numerical_execution_handle context) values entries :=
  execution_stage_api_input_check target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
    (execution_handle_checked context handle) values entries.
Definition numerical_execution_api_execute (handle:numerical_execution_handle context) values entries :=
  execution_stage_api_execute target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
    (execution_handle_checked context handle) values entries.
Definition numerical_execution_api_plan (handle:numerical_execution_handle context) :=
  describe_execution_launch target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
    (execution_handle_checked context handle).
Definition numerical_execution_api_resource_check (handle:numerical_execution_handle context) digest receipt :=
  execution_stage_request target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
    (execution_handle_checked context handle) digest receipt.
Definition numerical_execution_api_program (handle:numerical_execution_handle context) digest receipt :=
  execution_stage_program target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
    (execution_handle_checked context handle) digest receipt.
Definition numerical_execution_api_receipt gateway (handle:numerical_execution_handle context) :=
  {|execution_receipt_original:=session_original _ session;
    execution_receipt_selector:=session_selector _ session;
    execution_receipt_contract:=session_schema _ session;
    execution_receipt_target:=selected_identity target;
    execution_receipt_source:=execution_handle_source context handle;
    execution_receipt_generation:=execution_handle_generation context handle;
    execution_receipt_launch:=numerical_execution_api_plan handle;
    execution_receipt_recipe:=execution_handle_recipe context handle;
    execution_receipt_limit:=source_context_limit context;
    execution_receipt_context:=source_context_descriptor context;
    execution_receipt_policy:=source_numerical_policy_name target (bound_numerical_policy _ _ _ _ _ policy);
    execution_receipt_catalog:=execution_catalog_identity context (execution_gateway_catalog gateway);
    execution_receipt_foundations:=execution_catalog_foundations context (execution_gateway_catalog gateway);
    execution_receipt_order:=source_context_order context;
    execution_receipt_catalog_entries:=numerical_execution_api_descriptions gateway|}.

Definition numerical_execution_api_replay_data gateway schedule :=
  match numerical_execution_api_replay gateway schedule with
  | ExtensionAccepted handle=>ExtensionAccepted {|execution_replay_schedule:=schedule;
      execution_replay_final:=numerical_execution_api_receipt gateway handle|}
  | ExtensionRejected reason=>ExtensionRejected reason end.
Theorem numerical_execution_api_replay_data_sound : forall gateway schedule data,
  numerical_execution_api_replay_data gateway schedule=ExtensionAccepted data ->
  exists handle,numerical_execution_api_replay gateway schedule=ExtensionAccepted handle /\
    execution_replay_schedule data=schedule /\
    execution_replay_final data=numerical_execution_api_receipt gateway handle.
Proof.
  intros gateway schedule data Replay;unfold numerical_execution_api_replay_data in Replay.
  destruct (numerical_execution_api_replay gateway schedule) as [handle|reason] eqn:Accepted;[|discriminate].
  inversion Replay;subst;exists handle;auto.
Qed.
Theorem numerical_execution_api_signature : forall handle,
  execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
    execution_stage_parameters _ _ _ _ (execution_handle_checked context handle).
Proof. intros;apply execution_handle_signature. Qed.
Theorem numerical_execution_api_execute_total : forall handle values entries,
  numerical_execution_api_input_check handle values entries=true ->
  exists final,numerical_execution_api_execute handle values entries=Returned ([],final).
Proof. intros;apply execution_stage_api_total;exact H. Qed.
Theorem numerical_execution_api_execute_outcome : forall handle values entries final,
  numerical_execution_api_execute handle values entries=Returned ([],final) ->
  execution_stage_outcome _ _ _ _ (execution_handle_checked context handle) (serial_input values entries)
    (BaselineSource.caller_result (serial_input values entries) final).
Proof. intros;apply execution_stage_api_outcome;exact H. Qed.
Theorem numerical_execution_api_acceptance : forall handle input actual,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
  source_context_premise context input ->
  execution_stage_outcome _ _ _ _ (execution_handle_checked context handle) input actual ->
  exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context input)
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context input slot)) reference actual.
Proof. intros handle input actual Caller Premise Outcome;apply (execution_handle_acceptance context handle input actual);assumption. Qed.
Theorem numerical_execution_api_checked_original_caller : forall handle values entries,
  numerical_execution_api_input_check handle values entries=true ->
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (serial_input values entries).
Proof.
  intros handle values entries Checked.
  apply (proj2 (execution_stage_same_signature _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))
    (execution_handle_checked context handle) (execution_handle_signature context handle) (serial_input values entries))).
  eapply execution_stage_checked_caller;exact Checked.
Qed.
Theorem numerical_execution_api_model_acceptance : forall handle values entries final,
  numerical_execution_api_input_check handle values entries=true ->
  source_context_premise context (serial_input values entries) ->
  numerical_execution_api_execute handle values entries=Returned ([],final) ->
  exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))
    (serial_input values entries) reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context (serial_input values entries))
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context (serial_input values entries) slot))
      reference (BaselineSource.caller_result (serial_input values entries) final).
Proof.
  intros handle values entries final Caller Premise Execute.
  apply (numerical_execution_api_acceptance handle (serial_input values entries)
    (BaselineSource.caller_result (serial_input values entries) final)).
  - apply numerical_execution_api_checked_original_caller with (handle:=handle);exact Caller.
  - exact Premise.
  - apply numerical_execution_api_execute_outcome;exact Execute.
Qed.
Theorem numerical_execution_api_policy_witness : forall handle input slot,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
  In slot (source_context_slots context input) ->
  exists used limit,
    evaluate_numerical_recipe (execution_handle_recipe context handle) (source_context_of context input slot)=Some used /\
    evaluate_numerical_recipe (source_context_limit context) (source_context_of context input slot)=Some limit /\
    used<=limit /\ source_context_policy_meaning relations (session_original _ session)
      (bound_numerical_policy _ _ _ _ _ policy) (source_context_descriptor context) input slot limit.
Proof.
  intros handle input slot Caller Slot.
  destruct (execution_handle_fits context handle input slot Caller Slot) as [used [limit [Used [Limit Fits]]]].
  destruct (@source_context_limit_total _ _ _ _ context input slot Caller Slot) as [actual [Actual Meaning]].
  rewrite Limit in Actual;inversion Actual;subst actual.
  exists used,limit;auto.
Qed.
Theorem numerical_execution_api_replay_acceptance : forall gateway schedule handle,
  numerical_execution_api_replay gateway schedule=ExtensionAccepted handle ->
  forall input actual,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
    source_context_premise context input ->
    execution_stage_outcome _ _ _ _ (execution_handle_checked context handle) input actual ->
  exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context input)
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context input slot)) reference actual.
Proof. intros gateway schedule handle Replay input actual Caller Premise Outcome;apply (numerical_execution_api_acceptance handle input actual);assumption. Qed.
Theorem numerical_execution_api_program_acceptance : forall handle digest receipt,
  numerical_execution_api_resource_check handle digest receipt=true ->
  forall input actual,
    execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
    source_context_premise context input ->
    extended_program_outcome (numerical_execution_api_program handle digest receipt) input actual ->
  exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context input)
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context input slot)) reference actual.
Proof.
  intros handle digest receipt Resources input actual Caller Premise Outcome.
  apply (execution_handle_acceptance context handle input actual);[exact Caller|exact Premise|].
  apply (proj1 (execution_stage_bind_outcome _ _ _ _ (execution_handle_checked context handle)
    digest receipt input actual Resources));exact Outcome.
Qed.
Theorem numerical_execution_api_receipt_launch : forall gateway handle,
  execution_receipt_launch (numerical_execution_api_receipt gateway handle)=numerical_execution_api_plan handle.
Proof. reflexivity. Qed.
Theorem numerical_execution_api_receipt_recipe : forall gateway handle,
  execution_receipt_recipe (numerical_execution_api_receipt gateway handle)=execution_handle_recipe context handle.
Proof. reflexivity. Qed.
Theorem numerical_execution_api_receipt_policy : forall gateway handle,
  execution_receipt_policy (numerical_execution_api_receipt gateway handle)=
    source_numerical_policy_name target (bound_numerical_policy _ _ _ _ _ policy).
Proof. reflexivity. Qed.
Theorem numerical_execution_api_receipt_catalog : forall gateway handle,
  execution_receipt_catalog (numerical_execution_api_receipt gateway handle)=
    execution_catalog_identity context (execution_gateway_catalog gateway).
Proof. reflexivity. Qed.
Theorem numerical_execution_api_replay_empty : forall gateway,
  numerical_execution_api_replay gateway []=ExtensionAccepted numerical_execution_api_initial.
Proof. reflexivity. Qed.
End Gateway.
