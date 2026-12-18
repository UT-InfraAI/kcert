(** * Proved native emission of the i32 subgroup reduction (#1701)

    For a handle with the native plan of analyses/integer/SubgroupNativePlan.v,
    [source_api_emit_native_subgroup] prints the warp program [wsg_program].
    It returns no text unless [wsb_checkb] accepts the decoded typing module;
    the emission is then refused, since emit/TargetMacroPrinter.v gives the
    stage no other native text ([wf_print_function_refuses_proved_stages]).
    [subgroup_emit_proved_sound]: every maximal run of the printed program
    finishes with the bytes of the session's original serial source, on a
    device that satisfies [ptx_shfl_sync_bfly]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedDeclarations NormalizedStructured ExecutionOutcome WarpProgram.
From Kcert.Spec.target Require Import Launch Baseline PtxShflSync PtxReduxSync.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence Interleaving Invocation AttributedInvocation NormalizedInvocation
  Barrier Trace Progress PhaseAdmission WarpExchange.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.NormalizedI32Subgroup integer.SubgroupNativeOrigin
  cache.ReadonlyCacheChecks.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import ContractBoundsPrinter TargetMacroPrinter WarpProgramPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupSelection.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext TrackedExecutionHistory.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram SubgroupBody SubgroupRefinement SubgroupReduxRefinement.
From Kcert.Core Require Import TrackedExecutionFacade OrderedTileSyncEmission.
Import ListNotations.
Open Scope string_scope.

Definition subgroup_emit_text target session (handle:source_handle target session) sites program : option string :=
  let source:=stage_source _ _ _ _ _ handle in
  let parameters:=checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle) in
  if cache_module_contract_checkedb (session_schema _ session) source then
    match contract_native_alignment_plan parameters (session_schema _ session) source with
    | Some aligned=>wp_print_module
        (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32%Z | Index64=>64%Z end)
        (baseline_vector_transport (selected_contract target)) (selected_macro_arithmetic (baseline_floating (selected_contract target)))
        (source_api_native_noalias_mask target session handle)
        (native_bound_plan_text sites++native_alignment_plan_text aligned) program
    | None=>None end else None.

Definition source_api_emit_native_subgroup target session (handle:source_handle target session) : option string :=
  match source_api_selected_subgroup target session handle with
  | Some (function,plan,sites)=>
    let program:=wsg_program (stage_source _ _ _ _ _ handle) function plan in
    match wp_typing_module program with
    | Some typed=>if wsb_checkb function plan typed then subgroup_emit_text target session handle sites program else None
    | None=>None end
  | None=>None end.

(** What a launch of [program] guarantees against the session's serial source. *)
Definition subgroup_program_refines target (session:source_session target) program typed : Prop :=
  let initial:=initial_source_stage _ _ _ _ (session_admission _ session) in
  forall values entries,source_api_input_check target session initial values entries=true ->
  exists final,source_api_execute target session initial values entries=Returned ([],final) /\
  forall device input dynamic digest receipt invocation,ptx_shfl_sync_bfly device ->
  input_values input=values -> input_caller input=entries ->
  prepare_normalized_invocation target typed (session_selector _ session) input dynamic digest receipt=Returned invocation ->
  let action:=wx_action device (wp_exchanges program) in
  let run schedule:=wx_run device (wp_exchanges program) schedule (prepared_initial invocation) in
  (exists schedule state events,run schedule=Returned (state,events) /\ collective_finished state) /\
  (forall schedule state events,run schedule=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,action step state<>Undefined reason) /\
    ((forall step next,action step state<>Returned next) -> collective_finished state /\ byte_memory_equiv final (collective_memory state))).

Theorem subgroup_emit_proved_sound : forall target session (handle:source_handle target session) text,
  source_api_emit_native_subgroup target session handle=Some text ->
  exists function plan sites typed,
    let program:=wsg_program (stage_source _ _ _ _ _ handle) function plan in
    source_api_selected_subgroup target session handle=Some (function,plan,sites) /\
    subgroup_emit_text target session handle sites program=Some text /\
    wp_typing_module program=Some typed /\ subgroup_program_refines target session program typed.
Proof.
  intros target session handle text Emitted;unfold source_api_emit_native_subgroup in Emitted.
  destruct (source_api_selected_subgroup target session handle) as [[[function plan] sites]|] eqn:Selected;[|discriminate].
  destruct (wp_typing_module _) as [typed|] eqn:Typed;[|discriminate].
  destruct (wsb_checkb function plan typed) eqn:Checked;[|discriminate].
  destruct (source_api_selected_subgroup_metadata _ _ _ _ _ _ Selected) as [Plan Bounds].
  exists function,plan,sites,typed;cbv zeta;repeat split;[exact Emitted|exact Typed|].
  intros values entries Input.
  exact (wsg_refines _ _ _ _ _ _ _ _ _ _ _ _ Plan Bounds Typed Checked Input).
Qed.

(** ** Proved [redux.sync] native emission of [loop.reduce_i32_subgroup] ([strings=["redux"]]) *)

Definition subgroup_redux_emit_text target session (handle:source_handle target session) sites program : option string :=
  let source:=stage_source _ _ _ _ _ handle in
  let parameters:=checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle) in
  if cache_module_contract_checkedb (session_schema _ session) source then
    match contract_native_alignment_plan parameters (session_schema _ session) source with
    | Some aligned=>wrp_print_module
        (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32%Z | Index64=>64%Z end)
        (baseline_vector_transport (selected_contract target)) (selected_macro_arithmetic (baseline_floating (selected_contract target)))
        (source_api_native_noalias_mask target session handle)
        (native_bound_plan_text sites++native_alignment_plan_text aligned) program
    | None=>None end else None.

Definition source_api_emit_native_subgroup_redux target session (handle:source_handle target session) : option string :=
  match source_api_selected_subgroup target session handle with
  | Some (function,plan,sites)=>
    let program:=wsg_redux_program (stage_source _ _ _ _ _ handle) function plan in
    match wrp_typing_module program with
    | Some typed=>if wsb_redux_checkb function plan typed then subgroup_redux_emit_text target session handle sites program else None
    | None=>None end
  | None=>None end.

Definition subgroup_redux_program_refines_on target (session:source_session target) program typed device : Prop :=
  let initial:=initial_source_stage _ _ _ _ (session_admission _ session) in
  forall values entries,source_api_input_check target session initial values entries=true ->
  exists final,source_api_execute target session initial values entries=Returned ([],final) /\
  forall input dynamic digest receipt invocation,
  input_values input=values -> input_caller input=entries ->
  prepare_normalized_invocation target typed (session_selector _ session) input dynamic digest receipt=Returned invocation ->
  let action:=wxr_action device (wrp_reduxes program) in
  let run schedule:=wxr_run device (wrp_reduxes program) schedule (prepared_initial invocation) in
  (exists schedule state events,run schedule=Returned (state,events) /\ collective_finished state) /\
  (forall schedule state events,run schedule=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,action step state<>Undefined reason) /\
    ((forall step next,action step state<>Returned next) -> collective_finished state /\ byte_memory_equiv final (collective_memory state))).

Definition subgroup_redux_program_refines target (session:source_session target) program typed : Prop :=
  let initial:=initial_source_stage _ _ _ _ (session_admission _ session) in
  forall values entries,source_api_input_check target session initial values entries=true ->
  exists final,source_api_execute target session initial values entries=Returned ([],final) /\
  forall device input dynamic digest receipt invocation,redux_sync_conformance device ->
  input_values input=values -> input_caller input=entries ->
  prepare_normalized_invocation target typed (session_selector _ session) input dynamic digest receipt=Returned invocation ->
  let action:=wxr_action device (wrp_reduxes program) in
  let run schedule:=wxr_run device (wrp_reduxes program) schedule (prepared_initial invocation) in
  (exists schedule state events,run schedule=Returned (state,events) /\ collective_finished state) /\
  (forall schedule state events,run schedule=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,action step state<>Undefined reason) /\
    ((forall step next,action step state<>Returned next) -> collective_finished state /\ byte_memory_equiv final (collective_memory state))).

Theorem subgroup_redux_emit_proved_sound : forall target session (handle:source_handle target session) text,
  source_api_emit_native_subgroup_redux target session handle=Some text ->
  exists function plan sites typed,
    let program:=wsg_redux_program (stage_source _ _ _ _ _ handle) function plan in
    source_api_selected_subgroup target session handle=Some (function,plan,sites) /\
    subgroup_redux_emit_text target session handle sites program=Some text /\
    wrp_typing_module program=Some typed /\ subgroup_redux_program_refines target session program typed.
Proof.
  intros target session handle text Emitted;unfold source_api_emit_native_subgroup_redux in Emitted.
  destruct (source_api_selected_subgroup target session handle) as [[[function plan] sites]|] eqn:Selected;[|discriminate].
  destruct (wrp_typing_module _) as [typed|] eqn:Typed;[|discriminate].
  destruct (wsb_redux_checkb function plan typed) eqn:Checked;[|discriminate].
  destruct (source_api_selected_subgroup_metadata _ _ _ _ _ _ Selected) as [Plan Bounds].
  exists function,plan,sites,typed;cbv zeta;repeat split;[exact Emitted|exact Typed|].
  intros values entries Input.
  exact (wsg_redux_refines _ _ _ _ _ _ _ _ _ _ _ _ Plan Bounds Typed Checked Input).
Qed.

Corollary subgroup_redux_emit_proved_sound_a100 : forall target session (handle:source_handle target session) text device,
  a100_redux_sync_conformance device ->
  source_api_emit_native_subgroup_redux target session handle=Some text ->
  exists function plan sites typed,
    let program:=wsg_redux_program (stage_source _ _ _ _ _ handle) function plan in
    source_api_selected_subgroup target session handle=Some (function,plan,sites) /\
    subgroup_redux_emit_text target session handle sites program=Some text /\
    wrp_typing_module program=Some typed /\ subgroup_redux_program_refines_on target session program typed device.
Proof.
  intros target session handle text device Hdev Emitted.
  destruct (subgroup_redux_emit_proved_sound target session handle text Emitted)
    as [function [plan [sites [typed [Sel [Txt [Typ Ref]]]]]]].
  exists function,plan,sites,typed;cbv zeta;repeat split;try assumption.
  intros values entries Input.
  destruct (Ref values entries Input) as [final [Exec DevRef]].
  exists final;split;[exact Exec|].
  intros input dynamic digest receipt invocation Hval Hcaller Hprep.
  exact (DevRef device input dynamic digest receipt invocation Hdev Hval Hcaller Hprep).
Qed.

Corollary subgroup_redux_emit_proved_sound_h100 : forall target session (handle:source_handle target session) text device,
  h100_redux_sync_conformance device ->
  source_api_emit_native_subgroup_redux target session handle=Some text ->
  exists function plan sites typed,
    let program:=wsg_redux_program (stage_source _ _ _ _ _ handle) function plan in
    source_api_selected_subgroup target session handle=Some (function,plan,sites) /\
    subgroup_redux_emit_text target session handle sites program=Some text /\
    wrp_typing_module program=Some typed /\ subgroup_redux_program_refines_on target session program typed device.
Proof.
  intros target session handle text device Hdev Emitted.
  destruct (subgroup_redux_emit_proved_sound target session handle text Emitted)
    as [function [plan [sites [typed [Sel [Txt [Typ Ref]]]]]]].
  exists function,plan,sites,typed;cbv zeta;repeat split;try assumption.
  intros values entries Input.
  destruct (Ref values entries Input) as [final [Exec DevRef]].
  exists final;split;[exact Exec|].
  intros input dynamic digest receipt invocation Hval Hcaller Hprep.
  exact (DevRef device input dynamic digest receipt invocation Hdev Hval Hcaller Hprep).
Qed.

(** ** Tracked handles: the exact source handle of [ots_tracked_source_handle] *)
Section Tracked.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Definition tracked_emit_native_subgroup (handle:tracked_execution_handle context) : option string :=
  match ots_tracked_source_handle context handle with
  | Some current=>source_api_emit_native_subgroup target session current | None=>None end.
Theorem tracked_subgroup_emit_proved_sound : forall handle text,
  tracked_emit_native_subgroup handle=Some text ->
  exists current function plan sites typed,
    let program:=wsg_program (tracked_execution_source context handle) function plan in
    ots_tracked_source_handle context handle=Some current /\
    stage_source _ _ _ _ _ current=tracked_execution_source context handle /\
    subgroup_emit_text target session current sites program=Some text /\
    wp_typing_module program=Some typed /\ subgroup_program_refines target session program typed.
Proof.
  intros handle text Emitted;unfold tracked_emit_native_subgroup in Emitted.
  destruct (ots_tracked_source_handle context handle) as [current|] eqn:Found;[|discriminate].
  destruct (ots_tracked_source_handle_stage context handle current Found) as [_ [Source _]].
  destruct (subgroup_emit_proved_sound _ _ _ _ Emitted) as [function [plan [sites [typed [_ [Text [Typed Refines]]]]]]].
  exists current,function,plan,sites,typed;cbv zeta;rewrite <-Source;repeat split;assumption.
Qed.
Definition tracked_emit_native_subgroup_redux (handle:tracked_execution_handle context) : option string :=
  match ots_tracked_source_handle context handle with
  | Some current=>source_api_emit_native_subgroup_redux target session current | None=>None end.
Theorem tracked_subgroup_redux_emit_proved_sound : forall handle text,
  tracked_emit_native_subgroup_redux handle=Some text ->
  exists current function plan sites typed,
    let program:=wsg_redux_program (tracked_execution_source context handle) function plan in
    ots_tracked_source_handle context handle=Some current /\
    stage_source _ _ _ _ _ current=tracked_execution_source context handle /\
    subgroup_redux_emit_text target session current sites program=Some text /\
    wrp_typing_module program=Some typed /\ subgroup_redux_program_refines target session program typed.
Proof.
  intros handle text Emitted;unfold tracked_emit_native_subgroup_redux in Emitted.
  destruct (ots_tracked_source_handle context handle) as [current|] eqn:Found;[|discriminate].
  destruct (ots_tracked_source_handle_stage context handle current Found) as [_ [Source _]].
  destruct (subgroup_redux_emit_proved_sound _ _ _ _ Emitted) as [function [plan [sites [typed [_ [Text [Typed Refines]]]]]]].
  exists current,function,plan,sites,typed;cbv zeta;rewrite <-Source;repeat split;assumption.
Qed.
End Tracked.
