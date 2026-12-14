(** * Generic extracted source workflow with opaque public wrappers.
    Source intake and rewrites use shared evidence. Execution uses the actual
    checked interpreter, and emission serializes the reconstructed AST. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext SerialInvocation Invocation AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract PassInterface BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.InitializationEvidence base.ArithmeticObservation base.ArithmeticOutputGroups admission.AdmissionRegistry base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch LaunchRefinement SourcePass.
From Kcert.Emit Require Import NormalizedPrinter ContractPrinter ContractBoundsPrinter.
From Kcert.Emit Require Import TargetMacroPrinter.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.base Require Import SoftwareArithmeticSites SoftwareBinaryArithmeticSites HardwareArithmeticSites.
From Kcert.Analyses.ordered Require Import SelectiveFoldObservation.
Import ListNotations.
Open Scope Z_scope.
Definition source_api_admission_guarantee : string := "total-contract-domain/v1".
Definition source_api_admission_diagnostic target source selector schema values entries evidence : option admission_rejection :=
  match intake_source_input_contract_evidence target source selector schema values entries evidence with
  | None=>Some {|admission_rejection_path:=[];admission_rejection_reason:="source-or-input-contract-rejected"|}
  | Some checked=>
    let kernel:=contract_decoded_kernel _ _ _ _ checked in
    match source_execution_diagnostic (source_contract_index target) (source_contract_memory target) schema
      (decoded_function_parameters kernel) (decoded_body (decoded_function_region kernel)) with
    | Some failure=>Some failure
    | None=>if launch_kernel_check target serial_launch_shape kernel then None
      else Some {|admission_rejection_path:=[];admission_rejection_reason:="serial-target-contract-rejected"|} end
  end.
Record source_session target := {
  session_original:normalized_module;
  session_selector:kernel_selector;
  session_schema:input_contract_schema;
  session_admission:checked_serial_source target session_original session_selector session_schema;
}.
Definition source_api_arithmetic_observation target (session:source_session target) :=
  let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)) in
  let parameters:=decoded_function_parameters kernel in let body:=decoded_body (decoded_function_region kernel) in
  match derive_complete_arithmetic_observation (source_contract_index target) parameters body with
  | Some plan=>Some plan
  | None=>derive_selective_fold_observation (source_contract_index target) (session_schema _ session) parameters body end.
Definition source_api_software_arithmetic_sites target (session:source_session target) :=
  software_sites_region
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))).
Definition source_api_software_binary_arithmetic_sites target (session:source_session target) :=
  software_binary_sites_region
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))).
Definition source_api_has_arithmetic target (session:source_session target) :=
  region_has_binary_arithmetic
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))).
Definition source_api_hardware_arithmetic_sites target (session:source_session target) :=
  hardware_sites_region
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))).
Definition source_api_has_hardware_arithmetic target (session:source_session target) :=
  region_has_hardware_arithmetic
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))).
Definition source_handle target (session:source_session target) :=
  source_stage_candidate target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session).
Definition source_api_intake target (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema) (values:list runtime_binding) (entries:list allocation_entry)
  : option {session:source_session target & source_handle target session}.
Proof.
  destruct (intake_serial_source target source selector schema values entries) as [checked|];[|exact None].
  pose (session:={|session_original:=source;session_selector:=selector;session_schema:=schema;session_admission:=checked|}).
  exact (Some (existT _ session (initial_source_stage _ _ _ _ checked))).
Defined.
Definition source_api_intake_evidence target (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema) (values:list runtime_binding) (entries:list allocation_entry) (evidence:initialization_evidence entries)
  : option {session:source_session target & source_handle target session}.
Proof.
  destruct (intake_serial_source_evidence target source selector schema values entries evidence) as [checked|];[|exact None].
  pose (session:={|session_original:=source;session_selector:=selector;session_schema:=schema;session_admission:=checked|}).
  exact (Some (existT _ session (initial_source_stage _ _ _ _ checked))).
Defined.
Definition source_api_native_noalias_mask target session (handle:source_handle target session) :=
  native_noalias_mask (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session).
Definition source_api_emit_native target session (handle:source_handle target session) :=
  print_contract_module_checked_with_macros
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Definition source_api_native_index_bounds target session (handle:source_handle target session) :=
  native_index_bound_mask (source_contract_index target)
    (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session).
Definition source_api_native_bound_plan target session (handle:source_handle target session) :=
  contract_native_bound_plan (source_contract_index target)
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Definition source_api_native_origin target (session:source_session target):subgroup_native_origin:=
 {|subgroup_origin_index:=source_contract_index target;
   subgroup_origin_parameters:=checked_parameters _ _ _ _(SerialSourceStage(session_admission _ session));
   subgroup_origin_body:=checked_body _ _ _ _(SerialSourceStage(session_admission _ session));
   subgroup_origin_workgroup_bytes:=target_static_workgroup_bytes target;
   subgroup_origin_optin_workgroup_bytes:=Z.to_nat (target_optin_workgroup_bytes target)|}.
Definition source_api_emit_native_bounds target session (handle:source_handle target session) include_noalias :=
  print_contract_bounds_module_checked_with_native_origin(Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Theorem source_api_native_bound_predicates_immutable_callers : forall target session (handle:source_handle target session) sites values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage (session_admission target session))))
    (session_schema _ session) values entries ->
  source_api_native_bound_plan target session handle=Some sites ->
  forall position identity upper,In (position,identity,upper) sites ->
    nth_error (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) position=Some (identity,ScalarType Index) /\
    exists bits,nth_error values position=Some (ScalarBinding (Bits Index bits)) /\ (bits<?upper)%Z=true.
Proof.
  intros target session handle sites values entries Contract Plan position identity upper Member.
  eapply contract_native_bound_plan_predicates_true;[|exact Plan|exact Member].
  rewrite <-(stage_parameters _ _ _ _ _ handle);exact Contract.
Qed.
Definition source_api_emit target session (handle:source_handle target session) :=
  print_normalized_module_checked_with_contract_floating
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
(** The actual emitted mask is valid for every immutable original caller,
    including after a composed checked pass chain. No witness address is used. *)
Theorem source_api_native_noalias_immutable_callers : forall target session (handle:source_handle target session) values entries position,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage (session_admission target session))))
    (session_schema _ session) values entries ->
  nth_error (native_noalias_mask
    (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session)) position=Some true ->
  native_noalias_argument values position.
Proof.
  intros target session handle values entries position Contract Marked.
  eapply native_noalias_mask_sound;[|exact Marked].
  rewrite <-(stage_parameters _ _ _ _ _ handle);exact Contract.
Qed.
Definition source_api_input_check target session (handle:source_handle target session) values entries :=
  check_input_contract (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session) values entries && caller_globalsb entries.
Definition source_api_run target session (handle:source_handle target session) (values:list runtime_binding) (entries:list allocation_entry) :=
  match stage_checked _ _ _ _ _ handle with
    | SerialSourceStage checked=>match attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage checked)) values with
      | Returned arguments=>eval_region_in_context (source_execution_fuel _ _ _ _ _
          (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)))
          (source_contract_index target) (source_contract_memory target)
          (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
          (source_stage_body _ _ _ _ (SerialSourceStage checked)) (argument_environment arguments) (listed_memory entries)
      | _=>Unsupported "source caller argument attachment" end
    | LaunchedSourceStage checked=>execute_launched_source _ _ _ _ checked values entries end.
Definition source_api_run_with_fuel target session (handle:source_handle target session) (values:list runtime_binding) (entries:list allocation_entry) (fuel:nat) :=
  match stage_checked _ _ _ _ _ handle with
    | SerialSourceStage checked=>match attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage checked)) values with
      | Returned arguments=>eval_region_in_context fuel
          (source_contract_index target) (source_contract_memory target)
          (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
          (source_stage_body _ _ _ _ (SerialSourceStage checked)) (argument_environment arguments) (listed_memory entries)
      | _=>Unsupported "source caller argument attachment" end
    | LaunchedSourceStage checked=>execute_launched_source _ _ _ _ checked values entries end.
Definition source_api_execute target session (handle:source_handle target session) values entries :=
  if source_api_input_check target session handle values entries then source_api_run target session handle values entries
  else Unsupported "source caller contract".
Definition source_api_input_check_evidence target session (handle:source_handle target session) values entries evidence :=
  check_input_contract_evidence (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))) (session_schema _ session) values entries evidence && caller_globalsb entries.
Definition source_api_execute_evidence target session (handle:source_handle target session) values entries evidence :=
  if source_api_input_check_evidence target session handle values entries evidence then source_api_run target session handle values entries
  else Unsupported "source caller contract".
Definition source_api_plan target session (handle:source_handle target session) :=
  source_stage_launch _ _ _ _ (stage_checked _ _ _ _ _ handle).
Definition source_api_launch target session (handle:source_handle target session) :=
  source_plan_shape (source_api_plan target session handle).
Definition source_api_dynamic target session (handle:source_handle target session) :=
  source_plan_dynamic (source_api_plan target session handle).
Definition source_api_resource_check target session (handle:source_handle target session) digest receipt :=
  source_stage_request _ _ _ _ (stage_checked _ _ _ _ _ handle) digest receipt.
Definition source_api_observe entries (memory:byte_memory) := map (fun entry=>
  (entry_identity entry,map (fun index=>match memory (entry_identity entry) with
      | Some allocation=>allocation_cells allocation (Z.of_nat index) | None=>None end)
    (seq 0 (Z.to_nat (allocation_size (entry_allocation entry)))))) entries.

Theorem source_api_checked_input_contract : forall target session handle values entries,
  source_api_input_check target session handle values entries=true ->
  decoded_input_contract target (checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session)
    (serial_input values entries) /\ caller_globalsb entries=true.
Proof.
  intros target session handle values entries E;unfold source_api_input_check in E;apply Bool.andb_true_iff in E as [Hi Hg].
  split;[apply check_input_contract_spec;exact Hi|exact Hg].
Qed.
Theorem source_api_checked_input_nonempty : forall target (session:source_session target),
  exists values entries,source_api_input_check target session
    (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true.
Proof.
  intros target session;pose (witness:=serial_plan_witness _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))).
  exists (contract_witness_values _ _ _ _ witness),(contract_witness_entries _ _ _ _ witness).
  unfold source_api_input_check;cbn [initial_source_stage stage_checked checked_parameters checked_kernel source_stage_parameters source_stage_kernel source_stage_contract_record].
  apply Bool.andb_true_iff;split.
  - apply check_input_contract_spec;apply contract_witness_valid.
  - apply serial_source_globals.
Qed.

Theorem source_api_execute_total : forall target session handle values entries,
  source_api_input_check target session handle values entries=true ->
  exists final,source_api_execute target session handle values entries=Returned ([],final).
Proof.
  intros target session handle values entries Echeck.
  destruct (source_api_checked_input_contract _ _ _ _ _ Echeck) as [Hi Hglobals].
  unfold source_api_execute,source_api_run;rewrite Echeck.
  destruct (stage_checked _ _ _ _ _ handle) as [checked|checked] eqn:Ec.
  - assert (Hlength:List.length (source_stage_parameters _ _ _ _ (SerialSourceStage checked))=List.length values).
    { destruct Hi as [Htypes _];pose proof (Forall2_length Htypes) as E;rewrite length_map in E;exact E. }
    destruct (attach_arguments_complete _ _ Hlength) as [arguments Earguments];rewrite Earguments.
    destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
      as [Ha [Hb [Hc [Hd [He [Hf [Hg [Hh [Hlaunch Hrest]]]]]]]]].
    destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked))
      _ _ _ _ Hi Earguments (serial_execution_context_checked _ Hlaunch)) as [final [Eeval Hextension]].
    exists final;exact Eeval.
  - apply execute_launched_source_total.
    exists values,entries;split;[reflexivity|split;[exact Hi|exact Hglobals]].
Qed.
Theorem source_api_execute_outcome : forall target session handle values entries final,
  source_api_execute target session handle values entries=Returned ([],final) ->
  source_stage_outcome _ _ _ _ (stage_checked _ _ _ _ _ handle) (serial_input values entries)
    (caller_result (serial_input values entries) final).
Proof.
  intros target session handle values entries final E.
  unfold source_api_execute,source_api_run in E;destruct (source_api_input_check _ _ _ _ _) eqn:Echeck;[|discriminate].
  destruct (source_api_checked_input_contract _ _ _ _ _ Echeck) as [Hi Hglobals].
  destruct (stage_checked _ _ _ _ _ handle) as [checked|checked] eqn:Ec.
  - destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Earguments;try discriminate.
    destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage checked) (serial_input values entries)
      ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [memory Hmemory].
    pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ checked _ _ _ _ _ _ Hi Hglobals Earguments E Hmemory) as He.
    eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact He|exact Hmemory].
  - apply execute_launched_source_outcome;exact E.
Qed.

Theorem source_api_evidence_execution_bridge : forall target session handle values entries evidence final,
  source_api_execute_evidence target session handle values entries evidence=Returned ([],final) ->
  source_api_execute target session handle values entries=Returned ([],final).
Proof.
  intros target session handle values entries evidence final H;unfold source_api_execute_evidence in H.
  destruct (source_api_input_check_evidence _ _ _ _ _ _) eqn:E;[|discriminate].
  unfold source_api_input_check_evidence in E;apply Bool.andb_true_iff in E as [Hi Hg].
  assert (Hcheck:source_api_input_check target session handle values entries=true).
  { unfold source_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;
      eapply checked_input_contract_evidence;exact Hi|exact Hg]. }
  unfold source_api_execute;rewrite Hcheck;exact H.
Qed.
Theorem source_api_evidence_execute_outcome : forall target session handle values entries evidence final,
  source_api_execute_evidence target session handle values entries evidence=Returned ([],final) ->
  source_stage_outcome _ _ _ _ (stage_checked _ _ _ _ _ handle) (serial_input values entries)
    (caller_result (serial_input values entries) final).
Proof. intros;eapply source_api_execute_outcome;eapply source_api_evidence_execution_bridge;exact H. Qed.
Record observation_window := {window_identity:nat;window_start:Z;window_count:nat}.
Definition source_api_observe_windows windows (memory:byte_memory) := map (fun window=>
  (window_identity window,(window_start window,map (fun displacement=>match memory (window_identity window) with
    | Some allocation=>allocation_cells allocation (window_start window+Z.of_nat displacement) | None=>None end)
    (seq 0 (window_count window))))) windows.
Theorem observed_window_byte : forall windows memory window,
  In window windows -> In (window_identity window,(window_start window,map (fun displacement=>match memory (window_identity window) with
    | Some allocation=>allocation_cells allocation (window_start window+Z.of_nat displacement) | None=>None end)
    (seq 0 (window_count window)))) (source_api_observe_windows windows memory).
Proof. intros;unfold source_api_observe_windows;apply in_map_iff;exists window;split;[reflexivity|exact H]. Qed.

Definition source_api_execute_bounded target session (handle:source_handle target session) values entries evidence fuel :=
  if source_api_input_check_evidence target session handle values entries evidence then
    source_api_run_with_fuel target session handle values entries fuel
  else Unsupported "source caller contract".
Theorem source_api_bounded_execute_outcome : forall target session handle values entries evidence fuel final,
  source_api_execute_bounded target session handle values entries evidence fuel=Returned ([],final) ->
  source_stage_outcome _ _ _ _ (stage_checked _ _ _ _ _ handle) (serial_input values entries)
    (caller_result (serial_input values entries) final).
Proof.
  intros target session handle values entries evidence fuel final E.
  unfold source_api_execute_bounded,source_api_run_with_fuel in E.
  destruct (source_api_input_check_evidence _ _ _ _ _ _) eqn:Echeck;[|discriminate].
  assert (Hcheck:source_api_input_check target session handle values entries=true).
  { unfold source_api_input_check_evidence in Echeck;apply Bool.andb_true_iff in Echeck as [Hi Hg].
    unfold source_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;
      eapply checked_input_contract_evidence;exact Hi|exact Hg]. }
  destruct (source_api_checked_input_contract _ _ _ _ _ Hcheck) as [Hi Hglobals].
  destruct (stage_checked _ _ _ _ _ handle) as [checked|checked] eqn:Ec.
  - destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Earguments;try discriminate.
    destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage checked) (serial_input values entries)
      ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [memory Hmemory].
    pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ checked _ _ _ _ _ _ Hi Hglobals Earguments E Hmemory) as He.
    eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact He|exact Hmemory].
  - apply execute_launched_source_outcome;exact E.
Qed.
