(** * Assemble generic serial source families through the existing model.
    Data-only caller conditions establish complete modeled execution.
    Inspected binary resources are bound after source certification. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes
  StructuredIR NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier Baseline.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding FiniteMemory KernelArguments
  LaunchContext ThreadStep ThreadCorrespondence FixedViews SingleThread Interleaving Barrier Trace
  LaunchCoverage PhaseAdmission Invocation StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement PassInterface.
From Kcert.Analyses Require Import base.ContractArguments base.ContractInitialization admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission.
From Kcert.Spec.contract Require Export SourceGuarantee.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition launch_kernel_check target shape kernel :=
  Nat.eqb (List.length (decoded_function_attributions kernel)) 0 &&
  mapping_ids_distinctb (map fst (decoded_function_parameters kernel)) &&
  forallb (fun parameter=>serial_argument_type (snd parameter)) (decoded_function_parameters kernel) &&
  forallb (fun parameter=>identity_argument_type (snd parameter)) (decoded_function_parameters kernel) &&
  list_equalb Nat.eqb (decoded_argument_ids (decoded_function_region kernel)) (map fst (decoded_function_parameters kernel)) &&
  list_equalb runtime_type_eqb (decoded_argument_types (decoded_function_region kernel)) (map snd (decoded_function_parameters kernel)) &&
  check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel) [] &&
  function_launch_check kernel shape &&
  returned_unitb (check_launch (baseline_launch (selected_contract target)) shape) &&
  fixed_views_region (decoded_body (decoded_function_region kernel)) &&
  (barrier_capabilities_check (baseline_barriers (selected_contract target)) &&
    region_barriers_check (decoded_body (decoded_function_region kernel)) &&
    unique_barrier_sitesb (decoded_body (decoded_function_region kernel))).

Theorem launch_kernel_check_sound : forall target shape kernel,
  launch_kernel_check target shape kernel=true ->
  decoded_function_attributions kernel=[] /\ NoDup (map fst (decoded_function_parameters kernel)) /\
  forallb (fun parameter=>serial_argument_type (snd parameter)) (decoded_function_parameters kernel)=true /\
  forallb (fun parameter=>identity_argument_type (snd parameter)) (decoded_function_parameters kernel)=true /\
  decoded_argument_ids (decoded_function_region kernel)=map fst (decoded_function_parameters kernel) /\
  decoded_argument_types (decoded_function_region kernel)=map snd (decoded_function_parameters kernel) /\
  check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel) []=true /\
  function_launch_check kernel shape=true /\
  check_launch (baseline_launch (selected_contract target)) shape=Returned tt /\
  fixed_views_region (decoded_body (decoded_function_region kernel))=true /\
  barrier_capabilities_check (baseline_barriers (selected_contract target)) &&
    region_barriers_check (decoded_body (decoded_function_region kernel)) &&
    unique_barrier_sitesb (decoded_body (decoded_function_region kernel))=true.
Proof.
  intros target shape kernel H;unfold launch_kernel_check in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[[[[[[Hattrs Hids] Hint] Hidentity] Eids] Etypes] Htarget] Hfunction] Hlaunch] Hfixed]
    [[Hcapabilities Hbarriers] Hsites]].
  apply Nat.eqb_eq in Hattrs;apply length_zero_iff_nil in Hattrs.
  apply mapping_ids_distinctb_spec in Hids.
  apply (list_equalb_spec _ _ Nat.eqb_eq) in Eids.
  apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Etypes.
  apply returned_unitb_spec in Hlaunch.
  repeat split;try assumption;rewrite Hcapabilities,Hbarriers,Hsites;reflexivity.
Qed.

Definition serial_kernel_check target kernel := launch_kernel_check target serial_launch_shape kernel.

Theorem serial_kernel_check_sound : forall target kernel,
  serial_kernel_check target kernel=true ->
  decoded_function_attributions kernel=[] /\ NoDup (map fst (decoded_function_parameters kernel)) /\
  forallb (fun parameter=>serial_argument_type (snd parameter)) (decoded_function_parameters kernel)=true /\
  forallb (fun parameter=>identity_argument_type (snd parameter)) (decoded_function_parameters kernel)=true /\
  decoded_argument_ids (decoded_function_region kernel)=map fst (decoded_function_parameters kernel) /\
  decoded_argument_types (decoded_function_region kernel)=map snd (decoded_function_parameters kernel) /\
  check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel) []=true /\
  function_launch_check kernel serial_launch_shape=true /\
  check_launch (baseline_launch (selected_contract target)) serial_launch_shape=Returned tt /\
  fixed_views_region (decoded_body (decoded_function_region kernel))=true /\
  barrier_capabilities_check (baseline_barriers (selected_contract target)) &&
    region_barriers_check (decoded_body (decoded_function_region kernel)) &&
    unique_barrier_sitesb (decoded_body (decoded_function_region kernel))=true.
Proof.
  intros target kernel H;apply (launch_kernel_check_sound target serial_launch_shape kernel);exact H.
Qed.

Definition serial_plan_kernel target source selector schema (plan:checked_source_plan target source selector schema) :=
  contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan).
Definition serial_plan_witness target source selector schema (plan:checked_source_plan target source selector schema) :=
  contract_inhabited _ _ _ _ (plan_contract _ _ _ _ plan).
Record checked_serial_source target source selector schema := {
  serial_source_plan:checked_source_plan target source selector schema;
  serial_source_checked:serial_kernel_check target (serial_plan_kernel _ _ _ _ serial_source_plan)=true;
  serial_source_globals:caller_globalsb (contract_witness_entries _ _ _ _ (serial_plan_witness _ _ _ _ serial_source_plan))=true;
}.
Definition certify_serial_source target source selector schema (plan:checked_source_plan target source selector schema)
  : option (checked_serial_source target source selector schema).
Proof.
  destruct (serial_kernel_check target (serial_plan_kernel _ _ _ _ plan)) eqn:Ekernel;[|exact None].
  destruct (caller_globalsb (contract_witness_entries _ _ _ _ (serial_plan_witness _ _ _ _ plan))) eqn:Eglobals;[|exact None].
  exact (Some {|serial_source_plan:=plan;serial_source_checked:=Ekernel;serial_source_globals:=Eglobals|}).
Defined.
Definition intake_serial_source target source selector schema values entries :=
  match intake_source_plan target source selector schema values entries with
  | Some plan=>certify_serial_source target source selector schema plan | None=>None end.

Definition intake_serial_source_evidence target source selector schema values entries evidence :=
  match intake_source_plan_evidence target source selector schema values entries evidence with
  | Some plan=>certify_serial_source target source selector schema plan | None=>None end.

Definition serial_source_contract target source selector schema (checked:checked_serial_source target source selector schema) input : Prop :=
  exists values entries,input=serial_input values entries /\
    decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema input /\
    caller_globalsb entries=true.

Theorem serial_source_contract_nonempty : forall target source selector schema
  (checked:checked_serial_source target source selector schema),exists input,serial_source_contract _ _ _ _ checked input.
Proof.
  intros target source selector schema checked.
  pose (witness:=serial_plan_witness _ _ _ _ (serial_source_plan _ _ _ _ checked)).
  exists (serial_input (contract_witness_values _ _ _ _ witness) (contract_witness_entries _ _ _ _ witness)).
  exists (contract_witness_values _ _ _ _ witness),(contract_witness_entries _ _ _ _ witness);split;[reflexivity|].
  split;[apply contract_witness_valid|apply serial_source_globals].
Qed.

Theorem serial_source_prepared : forall target source selector schema
  (checked:checked_serial_source target source selector schema) values entries digest receipt,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema (serial_input values entries) ->
  caller_globalsb entries=true ->
  check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) digest receipt=true ->
  exists prepared arguments,
    prepare_normalized_invocation target source selector (serial_input values entries) 0 digest receipt=Returned prepared /\
    attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) values=Returned arguments /\
    prepared_initial prepared=single_thread_state (baseline_settings target serial_launch_shape)
      (baseline_barriers (selected_contract target)) serial_launch_context
      (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
        (argument_environment arguments)) (listed_memory entries).
Proof.
  intros target source selector schema checked values entries digest receipt Hi Hglobals Hrequest.
  pose (plan:=serial_source_plan _ _ _ _ checked);pose (contract:=plan_contract _ _ _ _ plan).
  pose (kernel:=serial_plan_kernel _ _ _ _ plan).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
    as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hlaunch [Hfixed Hbarriers]]]]]]]]]].
  fold plan in Hattrs,Hids,Hint,Hidentity,Eids,Etypes,Htarget,Hfunction,Hfixed,Hbarriers,Hrequest,Hi.
  fold kernel in Hattrs,Hids,Hint,Hidentity,Eids,Etypes,Htarget,Hfunction,Hfixed,Hbarriers,Hrequest,Hi.
  assert (Hlength:List.length (decoded_function_parameters kernel)=List.length values).
  { destruct Hi as [Htypes _];pose proof (Forall2_length Htypes) as E;rewrite length_map in E;exact E. }
  destruct (attach_arguments_complete _ _ Hlength) as [arguments Earguments].
  pose proof (contract_finite_memory_checked _ _ _ _ _ _ Hi) as Hmemory.
  pose proof (contract_attached_arguments_checked _ _ _ _ _ _ _ Hi Hids Hint Earguments) as Harguments.
  pose proof (contract_entry_environment_checked _ _ _ _ _ _ _ Hi Hids Earguments) as Hentry.
  pose proof (serial_attributed_invocation_initialized _ _ _ _ _ _ _ _ Hlaunch Hbarriers Hglobals Hmemory Earguments Harguments) as Einitialize.
  change (initialize_attributed_invocation (baseline_settings target serial_launch_shape)
    (baseline_barriers (selected_contract target)) (decoded_body (decoded_function_region kernel)) [serial_launch_context]
    (decoded_function_parameters kernel) values entries [] []=
    Returned (single_thread_state (baseline_settings target serial_launch_shape) (baseline_barriers (selected_contract target))
      serial_launch_context (initial_thread_control (decoded_body (decoded_function_region kernel)) (argument_environment arguments))
      (listed_memory entries))) in Einitialize.
  exists {|prepared_module:=contract_decoded_module _ _ _ _ contract;prepared_kernel:=kernel;
    prepared_initial:=single_thread_state (baseline_settings target serial_launch_shape) (baseline_barriers (selected_contract target))
      serial_launch_context (initial_thread_control (decoded_body (decoded_function_region kernel)) (argument_environment arguments))
      (listed_memory entries)|},arguments;split;[|split;[exact Earguments|reflexivity]].
  unfold prepare_normalized_invocation;cbn beta zeta.
  fold (source_contract_index target).
  rewrite (contract_module_decoded _ _ _ _ contract),(contract_kernel_selected _ _ _ _ contract).
  change (contract_decoded_kernel _ _ _ _ contract) with kernel.
  cbn [serial_input input_shape input_contexts input_values input_caller input_instances].
  rewrite Hattrs,Htarget,Hfunction,Hrequest;cbn [andb];rewrite Einitialize;cbn [bind_execution].
  unfold initial_bindings_check;cbn [single_thread_state collective_threads forallb initial_thread_binding_check
    single_thread collective_thread thread_state initial_thread_control].
  rewrite Eids,Etypes,Hentry;reflexivity.
Qed.

Definition serial_source_family target source selector schema
  (checked:checked_serial_source target source selector schema) digest receipt
  (Hrequest:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) digest receipt=true)
  : admitted_source_family target source selector 0 digest receipt (serial_source_contract _ _ _ _ checked).
Proof.
  constructor;[apply serial_source_contract_nonempty| |].
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    destruct (serial_source_prepared _ _ _ _ checked _ _ _ _ Hi Hglobals Hrequest)
      as [prepared [arguments [Ep [Earguments Einitial]]]];exists prepared;exact Ep.
  - intros input prepared [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    destruct (serial_source_prepared _ _ _ _ checked _ _ _ _ Hi Hglobals Hrequest)
      as [reference [arguments [Ereference [Earguments Einitial]]]].
    rewrite Ep in Ereference;inversion Ereference;subst reference.
    pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Ep) as Horigin.
    pose proof (proj1 (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Horigin)) as Hpool.
    destruct Hpool as [Hvalid Hgrid].
    destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
      as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hlaunch [Hfixed Hbarriers]]]]]]]]]].
    rewrite Einitial in Hvalid|-*.
    apply single_thread_phase_certificate.
    + apply serial_context_checked;exact Hlaunch.
    + exact Hvalid.
    + split;[exact Hfixed|];split;[|exact I].
      eapply contract_argument_environment_injective;[exact Hi|exact Hidentity|exact Earguments].
    + destruct (source_plan_complete_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)
        (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
        (serial_input values entries) arguments Hi Earguments (serial_execution_context_checked _ Hlaunch))
        as [final [Hdone Hmemory]].
      exists final;exact Hdone.
Defined.

Definition serial_modeled_program target source selector schema
  (checked:checked_serial_source target source selector schema) digest receipt : modeled_program :=
  {|program_target:=target;program_source:=source;program_selector:=selector;program_dynamic:=0;
    program_digest:=digest;program_receipt:=receipt;program_adapter:=identity_launch_adapter|}.
Definition serial_program_family target source selector schema
  (checked:checked_serial_source target source selector schema) digest receipt
  (Hrequest:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) digest receipt=true)
  : program_family (serial_source_contract _ _ _ _ checked) (serial_modeled_program _ _ _ _ checked digest receipt).
Proof.
  apply transport_source_family with (first:=serial_source_contract _ _ _ _ checked).
  - exact (serial_source_family _ _ _ _ checked _ _ Hrequest).
  - intros input;split.
    + intros Hi;exists input;split;[exact Hi|reflexivity].
    + intros [original [Hi Einput]];change (original=input) in Einput;subst original;exact Hi.
Defined.

Definition serial_initial_candidate target source selector schema
  (checked:checked_serial_source target source selector schema) digest receipt
  (Hrequest:check_target_request target serial_launch_shape [] 0
    (decoded_function_symbol (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) digest receipt=true) :=
  initial_candidate
    (exact_source_problem (serial_modeled_program _ _ _ _ checked digest receipt) (serial_source_contract _ _ _ _ checked))
    (exact_source_admission _ _ (serial_program_family _ _ _ _ checked digest receipt Hrequest)).
