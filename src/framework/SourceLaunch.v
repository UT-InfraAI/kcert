(** * Admitted source stages with independent launch plans and late resources.
    Source execution and composition need no binary identity or receipt.
    Every stage supplies complete initialization and phase admission proofs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory CompactParticipants MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  Interleaving Barrier Trace CollectiveRank PhaseAdmission PhaseSchedule BinaryPhaseSchedule OperationalConfluence FixedViews SingleThread
  ThreadStep ThreadCorrespondence Invocation AttributedInvocation Progress NormalizedInvocation SourceInitialization SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement.
From Kcert.Analyses Require Import base.ContractInitialization.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Spec.contract Require Export SourceGuarantee.
Import ListNotations.
Open Scope Z_scope.

Definition source_plan_participant_count plan := participant_count (source_plan_shape plan) (source_plan_participants plan).
Definition source_plan_participant_at plan := participant_at (source_plan_shape plan) (source_plan_participants plan).
Definition source_launch_adapter plan : launch_adapter :=
  {|adapt_launch:=source_launch_input plan;adapt_values:=fun _=>eq_refl;
    adapt_caller:=fun _=>eq_refl;adapt_instances:=fun _=>eq_refl|}.

Theorem serial_source_prepared_unbound : forall target source selector schema
  (checked:checked_serial_source target source selector schema) values entries,
  decoded_input_contract target (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked)) schema (serial_input values entries) ->
  caller_globalsb entries=true -> exists prepared arguments,
  prepare_source_invocation target source selector (serial_input values entries)=Returned prepared /\
  attach_arguments (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) values=Returned arguments /\
  prepared_initial prepared=single_thread_state (baseline_settings target serial_launch_shape)
    (baseline_barriers (selected_contract target)) serial_launch_context
    (initial_thread_control (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))))
      (argument_environment arguments)) (listed_memory entries).
Proof.
  intros target source selector schema checked values entries Hi Hglobals.
  pose (plan:=serial_source_plan _ _ _ _ checked);pose (contract:=plan_contract _ _ _ _ plan).
  pose (kernel:=serial_plan_kernel _ _ _ _ plan).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
    as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hlaunch [Hfixed Hbarriers]]]]]]]]]].
  fold plan in Hattrs,Hids,Hint,Hidentity,Eids,Etypes,Htarget,Hfunction,Hfixed,Hbarriers,Hi.
  fold kernel in Hattrs,Hids,Hint,Hidentity,Eids,Etypes,Htarget,Hfunction,Hfixed,Hbarriers,Hi.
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
  unfold prepare_source_invocation;fold (source_contract_index target).
  rewrite (contract_module_decoded _ _ _ _ contract),(contract_kernel_selected _ _ _ _ contract).
  change (contract_decoded_kernel _ _ _ _ contract) with kernel.
  cbn [serial_input input_shape input_contexts input_values input_caller input_instances].
  rewrite Hattrs,Htarget,Hfunction;cbn [andb];rewrite Einitialize;cbn [bind_execution].
  unfold initial_bindings_check;cbn [single_thread_state collective_threads forallb initial_thread_binding_check
    single_thread collective_thread thread_state initial_thread_control].
  rewrite Eids,Etypes,Hentry;reflexivity.
Qed.

Theorem serial_source_unbound_certificate : forall target source selector schema
  (checked:checked_serial_source target source selector schema) input prepared,
  serial_source_contract _ _ _ _ checked input -> prepare_source_invocation target source selector input=Returned prepared ->
  phase_source_certificate (prepared_initial prepared).
Proof.
  intros target source selector schema checked input prepared [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
  destruct (serial_source_prepared_unbound _ _ _ _ checked _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  destruct (prepared_source_initial_valid _ _ _ _ _ Ep) as [[Hvalid Hgrid] Hpositive].
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
    as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hlaunch [Hfixed Hbarriers]]]]]]]]]].
  rewrite Einitial in Hvalid|-*;apply single_thread_phase_certificate.
  - apply serial_context_checked;exact Hlaunch.
  - exact Hvalid.
  - split;[exact Hfixed|];split;[|exact I].
    eapply contract_argument_environment_injective;[exact Hi|exact Hidentity|exact Earguments].
  - destruct (source_plan_complete_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
      (serial_input values entries) arguments Hi Earguments (serial_execution_context_checked _ Hlaunch)) as [final [Hdone _]].
    exists final;exact Hdone.
Qed.

Record admitted_launch_source target source selector schema := {
  launch_source_contract:checked_source_input_contract target source selector schema;
  launch_source_plan:source_launch_plan;
  launch_source_nonempty:exists input,launch_caller_contract target (contract_decoded_kernel _ _ _ _ launch_source_contract) schema input;
  launch_source_initialization:forall input,
    launch_caller_contract target (contract_decoded_kernel _ _ _ _ launch_source_contract) schema input -> exists prepared,
    prepare_source_invocation target source selector (source_launch_input launch_source_plan input)=Returned prepared;
  launch_source_proofs:forall input prepared,
    launch_caller_contract target (contract_decoded_kernel _ _ _ _ launch_source_contract) schema input ->
    prepare_source_invocation target source selector (source_launch_input launch_source_plan input)=Returned prepared ->
    phase_source_certificate (prepared_initial prepared);
}.
Inductive checked_source_stage target source selector schema :=
  | SerialSourceStage (checked:checked_serial_source target source selector schema)
  | LaunchedSourceStage (checked:admitted_launch_source target source selector schema).
Arguments SerialSourceStage {target source selector schema} _.
Arguments LaunchedSourceStage {target source selector schema} _.
Definition source_stage_contract_record target source selector schema (checked:checked_source_stage target source selector schema) :=
  match checked with SerialSourceStage serial=>plan_contract _ _ _ _ (serial_source_plan _ _ _ _ serial)
  | LaunchedSourceStage launched=>launch_source_contract _ _ _ _ launched end.
Definition source_stage_kernel target source selector schema (checked:checked_source_stage target source selector schema) :=
  contract_decoded_kernel _ _ _ _ (source_stage_contract_record _ _ _ _ checked).
Definition source_stage_parameters target source selector schema (checked:checked_source_stage target source selector schema) :=
  decoded_function_parameters (source_stage_kernel _ _ _ _ checked).
Definition source_stage_body target source selector schema (checked:checked_source_stage target source selector schema) :=
  decoded_body (decoded_function_region (source_stage_kernel _ _ _ _ checked)).
Definition source_stage_launch target source selector schema (checked:checked_source_stage target source selector schema) :=
  match checked with SerialSourceStage _=>serial_source_launch_plan | LaunchedSourceStage launched=>launch_source_plan _ _ _ _ launched end.
Definition source_stage_callers target source selector schema (checked:checked_source_stage target source selector schema) :=
  launch_caller_contract target (source_stage_kernel _ _ _ _ checked) schema.
Definition source_stage_prepare target source selector schema (checked:checked_source_stage target source selector schema) input :=
  prepare_source_invocation target source selector (source_launch_input (source_stage_launch _ _ _ _ checked) input).
Definition source_launch_request target plan kernel digest receipt :=
  check_target_request target (source_plan_shape plan) (decoded_function_attributions kernel) (source_plan_dynamic plan)
    (decoded_function_symbol kernel) digest receipt.
Definition source_stage_request target source selector schema (checked:checked_source_stage target source selector schema) digest receipt :=
  source_launch_request target (source_stage_launch _ _ _ _ checked) (source_stage_kernel _ _ _ _ checked) digest receipt.
Definition source_stage_program target source selector schema (checked:checked_source_stage target source selector schema) digest receipt :=
  {|program_target:=target;program_source:=source;program_selector:=selector;
    program_dynamic:=source_plan_dynamic (source_stage_launch _ _ _ _ checked);program_digest:=digest;program_receipt:=receipt;
    program_adapter:=source_launch_adapter (source_stage_launch _ _ _ _ checked)|}.
Definition source_stage_outcome target source selector schema (checked:checked_source_stage target source selector schema) input memory : Prop :=
  exists prepared schedule final events,source_stage_prepare _ _ _ _ checked input=Returned prepared /\
    run_trace schedule (prepared_initial prepared)=Returned (final,events) /\ collective_finished final /\
    byte_memory_equiv (program_result_memory input final) memory.

Theorem source_stage_initialization : forall target source selector schema (checked:checked_source_stage target source selector schema) input,
  source_stage_callers _ _ _ _ checked input -> exists prepared,source_stage_prepare _ _ _ _ checked input=Returned prepared.
Proof.
  intros target source selector schema [serial|launched] input Hi.
  - destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
    destruct (serial_source_prepared_unbound _ _ _ _ serial _ _ Hcontract Hglobals) as [prepared [arguments [Ep _]]].
    exists prepared;exact Ep.
  - exact (launch_source_initialization _ _ _ _ launched input Hi).
Qed.
Definition source_stage_certificate target source selector schema (checked:checked_source_stage target source selector schema) input prepared
  (Hi:source_stage_callers _ _ _ _ checked input) (Ep:source_stage_prepare _ _ _ _ checked input=Returned prepared)
  : phase_source_certificate (prepared_initial prepared).
Proof.
  destruct checked as [serial|launched].
  - destruct Hi as [values [entries [Einput [Hcontract Hglobals]]]];subst input.
    apply (serial_source_unbound_certificate target source selector schema serial (serial_input values entries) prepared);[|exact Ep].
    exists values,entries;split;[reflexivity|split;assumption].
  - exact (launch_source_proofs _ _ _ _ launched input prepared Hi Ep).
Defined.
Theorem source_stage_nonempty : forall target source selector schema (checked:checked_source_stage target source selector schema),
  exists input,source_stage_callers _ _ _ _ checked input.
Proof. intros target source selector schema [serial|launched];[apply serial_source_contract_nonempty|apply launch_source_nonempty]. Qed.
Definition serial_launched_source target source selector schema (checked:checked_serial_source target source selector schema)
  : admitted_launch_source target source selector schema.
Proof.
  refine {|launch_source_contract:=plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked);
    launch_source_plan:=serial_source_launch_plan|}.
  - apply serial_source_contract_nonempty.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    destruct (serial_source_prepared_unbound _ _ _ _ checked _ _ Hi Hglobals) as [prepared [arguments [Ep _]]].
    exists prepared;exact Ep.
  - intros input prepared [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    apply (serial_source_unbound_certificate _ _ _ _ checked (serial_input values entries) prepared);[|exact Ep].
    exists values,entries;split;[reflexivity|split;assumption].
Defined.
Theorem serial_launched_source_same_outcomes : forall target source selector schema (checked:checked_serial_source target source selector schema) input memory,
  source_stage_outcome _ _ _ _ (SerialSourceStage checked) input memory <->
  source_stage_outcome _ _ _ _ (LaunchedSourceStage (serial_launched_source _ _ _ _ checked)) input memory.
Proof. intros;reflexivity. Qed.
Theorem source_stage_outcome_stable : forall target source selector schema (checked:checked_source_stage target source selector schema) input first second,
  byte_memory_equiv first second -> source_stage_outcome _ _ _ _ checked input first -> source_stage_outcome _ _ _ _ checked input second.
Proof.
  intros target source selector schema checked input first second He [prepared [schedule [final [events [Ep [Er [Hf Hm]]]]]]].
  exists prepared,schedule,final,events;split;[exact Ep|];split;[exact Er|];split;[exact Hf|eapply byte_memory_equiv_trans;eassumption].
Qed.
Theorem source_stage_outcome_exists : forall target source selector schema (checked:checked_source_stage target source selector schema) input,
  source_stage_callers _ _ _ _ checked input -> exists memory,source_stage_outcome _ _ _ _ checked input memory.
Proof.
  intros target source selector schema checked input Hi.
  destruct (source_stage_initialization _ _ _ _ checked _ Hi) as [prepared Ep].
  pose (certificate:=source_stage_certificate _ _ _ _ checked _ _ Hi Ep).
  destruct (run_phase_schedule_complete _ (phase_operational _ certificate) (collective_variant (prepared_initial prepared))
    (prepared_initial prepared) (ReachInitial _) (Nat.le_refl _)) as [schedule [final [events [Ephase Hf]]]].
  exists (program_result_memory input final),prepared,schedule,final,events.
  split;[exact Ep|];split;[exact (run_phase_schedule_erasure _ _ _ _ _ Ephase)|];split;[exact Hf|apply byte_memory_equiv_refl].
Qed.
Theorem source_stage_selected_kernel : forall target source selector schema (checked:checked_source_stage target source selector schema) input prepared,
  source_stage_prepare _ _ _ _ checked input=Returned prepared -> prepared_kernel prepared=source_stage_kernel _ _ _ _ checked.
Proof.
  intros target source selector schema checked input prepared Ep.
  destruct (prepare_source_invocation_origin _ _ _ _ _ Ep) as [Em [Ek _]].
  pose (contract:=source_stage_contract_record _ _ _ _ checked).
  fold (source_contract_index target) in Em.
  rewrite (contract_module_decoded _ _ _ _ contract) in Em;injection Em as Em.
  rewrite <-Em,(contract_kernel_selected _ _ _ _ contract) in Ek;injection Ek as Ek.
  symmetry;exact Ek.
Qed.
Theorem source_stage_bind_prepare : forall target source selector schema (checked:checked_source_stage target source selector schema) digest receipt input prepared,
  source_stage_request _ _ _ _ checked digest receipt=true ->
  (program_prepare (source_stage_program _ _ _ _ checked digest receipt) input=Returned prepared <->
    source_stage_prepare _ _ _ _ checked input=Returned prepared).
Proof.
  intros target source selector schema checked digest receipt input prepared Hr;split.
  - apply prepare_source_unbind.
  - intros Ep;apply prepare_source_bind;[exact Ep|].
    rewrite (source_stage_selected_kernel _ _ _ _ checked _ _ Ep);exact Hr.
Qed.
Theorem source_stage_bind_outcome : forall target source selector schema (checked:checked_source_stage target source selector schema) digest receipt input memory,
  source_stage_request _ _ _ _ checked digest receipt=true ->
  (program_outcome (source_stage_program _ _ _ _ checked digest receipt) input memory <-> source_stage_outcome _ _ _ _ checked input memory).
Proof.
  intros target source selector schema checked digest receipt input memory Hr;unfold program_outcome,source_stage_outcome.
  split;intros [prepared [schedule [final [events [Ep Hrest]]]]];exists prepared,schedule,final,events;split;[|exact Hrest| |exact Hrest].
  - apply (proj1 (source_stage_bind_prepare _ _ _ _ checked _ _ _ _ Hr));exact Ep.
  - apply (proj2 (source_stage_bind_prepare _ _ _ _ checked _ _ _ _ Hr));exact Ep.
Qed.

Definition execute_launched_source target source selector schema (checked:admitted_launch_source target source selector schema) values entries
  : execution_outcome (list runtime_binding*byte_memory) :=
  bind_execution (source_stage_prepare _ _ _ _ (LaunchedSourceStage checked) (serial_input values entries)) (fun prepared=>
    bind_execution (run_binary_phase_schedule (Z.to_N (collective_weight (prepared_initial prepared))) (prepared_initial prepared))
      (fun '(_, (final,events))=>if collective_finishedb final then
        Returned ([],collective_memory (retire_invocation final [])) else Unsupported "source stage completion")).
Theorem execute_launched_source_total : forall target source selector schema
  (checked:admitted_launch_source target source selector schema) values entries,
  source_stage_callers _ _ _ _ (LaunchedSourceStage checked) (serial_input values entries) ->
  exists memory,execute_launched_source _ _ _ _ checked values entries=Returned ([],memory).
Proof.
  intros target source selector schema checked values entries Hi.
  destruct (source_stage_initialization _ _ _ _ (LaunchedSourceStage checked) _ Hi) as [prepared Ep].
  pose (certificate:=source_stage_certificate _ _ _ _ (LaunchedSourceStage checked) _ _ Hi Ep).
  destruct (run_phase_schedule_complete _ (phase_operational _ certificate) (collective_variant (prepared_initial prepared))
    (prepared_initial prepared) (ReachInitial _) (Nat.le_refl _)) as [schedule [final [events [Ephase Hf]]]].
  assert (Ebinary:run_binary_phase_schedule (Z.to_N (collective_weight (prepared_initial prepared))) (prepared_initial prepared)=
    Returned (schedule,(final,events))).
  { apply (proj2 (successful_binary_phase_schedule _ _ _ _ _));rewrite Z_N_nat;exact Ephase. }
  exists (collective_memory (retire_invocation final []));unfold execute_launched_source;rewrite Ep;cbn [bind_execution];rewrite Ebinary.
  cbn [bind_execution];rewrite (proj2 (collective_finishedb_spec _) Hf);reflexivity.
Qed.
Theorem execute_launched_source_outcome : forall target source selector schema
  (checked:admitted_launch_source target source selector schema) values entries memory,
  execute_launched_source _ _ _ _ checked values entries=Returned ([],memory) ->
  source_stage_outcome _ _ _ _ (LaunchedSourceStage checked) (serial_input values entries)
    (caller_result (serial_input values entries) memory).
Proof.
  intros target source selector schema checked values entries memory E;unfold execute_launched_source in E.
  destruct (source_stage_prepare _ _ _ _ _ _) as [prepared|r| |r|r] eqn:Ep;cbn [bind_execution] in E;try discriminate.
  destruct (run_binary_phase_schedule _ _) as [[schedule [final events]]|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
  destruct (collective_finishedb final) eqn:Ef;[|discriminate];inversion E;subst memory.
  pose proof (proj1 (successful_binary_phase_schedule _ _ _ _ _) Er) as Ephase.
  exists prepared,schedule,final,events;split;[exact Ep|];split;[exact (run_phase_schedule_erasure _ _ _ _ _ Ephase)|].
  split;[apply collective_finishedb_spec;exact Ef|apply byte_memory_equiv_refl].
Qed.
Definition source_stage_bind_family target source selector schema (checked:checked_source_stage target source selector schema) digest receipt
  (Hr:source_stage_request _ _ _ _ checked digest receipt=true)
  : program_family (source_stage_callers _ _ _ _ checked) (source_stage_program _ _ _ _ checked digest receipt).
Proof.
  constructor.
  - destruct (source_stage_nonempty _ _ _ _ checked) as [input Hi].
    exists (source_launch_input (source_stage_launch _ _ _ _ checked) input),input;split;[exact Hi|reflexivity].
  - intros actual [input [Hi Eactual]];subst actual.
    destruct (source_stage_initialization _ _ _ _ checked _ Hi) as [prepared Ep];exists prepared.
    exact (proj2 (source_stage_bind_prepare _ _ _ _ checked _ _ _ _ Hr) Ep).
  - intros actual prepared [input [Hi Eactual]] Ep;subst actual.
    apply (source_stage_certificate _ _ _ _ checked input prepared Hi).
    exact (proj1 (source_stage_bind_prepare _ _ _ _ checked _ _ _ _ Hr) Ep).
Defined.
Theorem source_stage_same_signature : forall target first second selector schema
  (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema),
  source_stage_parameters _ _ _ _ before=source_stage_parameters _ _ _ _ after ->
  forall input,source_stage_callers _ _ _ _ before input <-> source_stage_callers _ _ _ _ after input.
Proof. intros;unfold source_stage_parameters in H;unfold source_stage_callers,launch_caller_contract,decoded_input_contract;rewrite H;reflexivity. Qed.
Definition source_stage_refines target first second selector schema
  (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema) : Prop :=
  forall input memory,source_stage_callers _ _ _ _ before input -> source_stage_outcome _ _ _ _ after input memory ->
    source_stage_outcome _ _ _ _ before input memory.
(** The checked stage guarantee is the specification's source refinement. *)
Theorem source_stage_outcome_spec : forall target source selector schema (checked:checked_source_stage target source selector schema) input memory,
  source_stage_outcome _ _ _ _ checked input memory <-> source_outcome target source selector (source_stage_launch _ _ _ _ checked) input memory.
Proof. intros;reflexivity. Qed.
Theorem source_stage_callers_spec : forall target source selector schema (checked:checked_source_stage target source selector schema) input,
  source_stage_callers _ _ _ _ checked input <-> launch_caller_contract target (source_stage_kernel _ _ _ _ checked) schema input.
Proof. intros;reflexivity. Qed.
Theorem source_stage_refines_spec : forall target first second selector schema
  (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema),
  source_stage_refines _ _ _ _ _ before after <->
  source_refines target first second selector schema (source_stage_kernel _ _ _ _ before)
    (source_stage_launch _ _ _ _ before) (source_stage_launch _ _ _ _ after).
Proof. intros;reflexivity. Qed.
Theorem source_stage_refines_refl : forall target source selector schema (checked:checked_source_stage target source selector schema),
  source_stage_refines _ _ _ _ _ checked checked.
Proof. intros target source selector schema checked input memory Hi Hout;exact Hout. Qed.
Theorem source_stage_refines_trans : forall target first middle last selector schema
  (before:checked_source_stage target first selector schema) (between:checked_source_stage target middle selector schema)
  (after:checked_source_stage target last selector schema),
  source_stage_parameters _ _ _ _ before=source_stage_parameters _ _ _ _ between ->
  source_stage_refines _ _ _ _ _ before between -> source_stage_refines _ _ _ _ _ between after -> source_stage_refines _ _ _ _ _ before after.
Proof.
  intros target first middle last selector schema before between after Eparameters Hfirst Hlast input memory Hi Hout.
  apply Hfirst;[exact Hi|];apply Hlast;[|exact Hout].
  apply (proj1 (source_stage_same_signature _ _ _ _ _ before between Eparameters input));exact Hi.
Qed.
Theorem source_stage_refinement_bind : forall target first second selector schema
  (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema)
  first_digest first_receipt next_digest next_receipt,
  source_stage_refines _ _ _ _ _ before after -> source_stage_request _ _ _ _ before first_digest first_receipt=true ->
  source_stage_request _ _ _ _ after next_digest next_receipt=true ->
  program_refines exact_source_observation (source_stage_callers _ _ _ _ before)
    (source_stage_program _ _ _ _ before first_digest first_receipt) (source_stage_program _ _ _ _ after next_digest next_receipt).
Proof.
  intros target first second selector schema before after first_digest first_receipt next_digest next_receipt Href Hb Ha input memory Hi Hout.
  apply exact_source_observed_result;apply (proj2 (source_stage_bind_outcome _ _ _ _ before _ _ _ _ Hb)).
  apply Href;[exact Hi|apply (proj1 (source_stage_bind_outcome _ _ _ _ after _ _ _ _ Ha));exact Hout].
Qed.
