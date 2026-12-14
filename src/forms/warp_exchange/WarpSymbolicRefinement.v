(** * A warp program that passes the symbolic check refines the source (#1701)

    [wsy_refines]: for every session, bound plan and program whose decoded
    typing module passes [wp_checkb] and [wsy_checkb], and for every accepted
    caller, the source has a result [final]. On any device that satisfies the
    shuffle premise, every accepted launch of the program can finish; and every
    run of it is race-free, never undefined, and can only stop finished with
    memory [final]. Like [wsg_refines], it is about the program that
    [wp_print_module] prints, and does not mention the text. The fold and row
    cases are [sy_folds_runs] and [sy_rows_runs]; this file only supplies their
    launch and caller hypotheses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR RuntimeStructured ExecutionOutcome NormalizedTypes NormalizedStructured
  NormalizedDeclarations WarpProgram FloatingValue.
From Kcert.Spec.ir Require PipelineProgram.
From Kcert.Spec.target Require Import Launch Barrier Baseline PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref RankedLayout MemoryEquivalence FixedViews LaunchContext ThreadStep Interleaving Invocation
  StaticScratch StaticAttributions AttributedInvocation SerialInvocation NormalizedInvocation Barrier Trace Progress LaunchCoverage PhaseAdmission WarpExchange.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation base.ContractInitialization correspondence.OriginalInputOutputEvents
  execution.IterationControl integer.SubgroupNativeOrigin warpfold.WarpFoldNormalized phases.PhaseViews.
From Kcert.Analyses Require Import warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicRun warpsymbolic.SymbolicCells warpsymbolic.SymbolicRows warpsymbolic.SymbolicFolds.
From Kcert.Emit Require Import ContractBoundsPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission.
From Kcert.Forms.warp_exchange Require Import SubgroupRefinement WarpSymbolicCheck.
Import ListNotations.
Open Scope Z_scope.

(** ** Caller facts *)
Lemma wsy_flag : forall signature schema position,
  nth position (native_noalias_mask signature schema) false=true -> native_argument_noaliasb signature schema position=true.
Proof.
  intros signature schema position Flag;unfold native_noalias_mask in Flag.
  destruct (Nat.lt_ge_cases position (List.length signature)) as [Below|Above].
  - rewrite (nth_indep _ false (native_argument_noaliasb signature schema 0%nat)) in Flag by (rewrite length_map,length_seq;exact Below).
    rewrite map_nth,seq_nth in Flag by exact Below;exact Flag.
  - rewrite nth_overflow in Flag by (rewrite length_map,length_seq;exact Above);discriminate.
Qed.
Lemma wsy_typed : forall iw (parameters:list (nat*runtime_type)) values position id ty value,runtime_arguments_valid iw (map snd parameters) values ->
  nth_error parameters position=Some (id,ty) -> nth_error values position=Some value -> runtime_binding_check iw ty value=true.
Proof.
  intros iw parameters;induction parameters as [|[i t] parameters IH];intros values position id ty value Typed Position Bound;[destruct position;discriminate|].
  inversion Typed as [|? ? ? rest Head Tail];subst.
  destruct position as [|position];cbn in Position,Bound;[injection Position as -> ->;injection Bound as ->;exact Head|exact (IH _ _ _ _ _ Tail Position Bound)].
Qed.
Lemma wsy_flat : forall iw ty binding,runtime_binding_check iw ty binding=true -> wsy_flatb ty=true ->
  exists view,runtime_view_layout binding=Some view /\ view_strides view=[1].
Proof.
  intros iw ty binding Check Flat.
  assert (Cast:forall view constraints,eval_memref_cast iw view constraints=Returned view ->
    constraint_identity constraints && Nat.eqb (List.length (constraint_extents constraints)) 1=true -> view_strides view=[1]).
  { intros view constraints Result Shape;apply memref_cast_type_guarantee in Result as [_ [_ [_ [_ [_ [Extents [_ Layout]]]]]]].
    apply Bool.andb_true_iff in Shape as [Identity One];apply Nat.eqb_eq in One;destruct (Layout Identity) as [_ ->].
    apply Forall2_length in Extents;rewrite One in Extents;destruct (view_extents view) as [|e [|]];try discriminate;reflexivity. }
  destruct ty as [scalar|constraints|format|format constraints];try discriminate;destruct binding;cbn [runtime_binding_check] in Check;try discriminate.
  - destruct (eval_memref_cast _ _ _) eqn:Result;try discriminate.
    pose proof (memref_cast_keeps_descriptor _ _ _ _ Result) as Same;subst.
    eexists;split;[reflexivity|eapply Cast;[exact Result|exact Flat]].
  - apply Bool.andb_true_iff in Check as [_ Check];destruct (eval_memref_cast _ _ _) eqn:Result;try discriminate.
    pose proof (memref_cast_keeps_descriptor _ _ _ _ Result) as Same;subst.
    eexists;split;[reflexivity|eapply Cast;[exact Result|exact Flat]].
Qed.
Lemma wsy_param : forall ty binding,runtime_binding_check Index64 ty binding=true ->
  (ty=ScalarType Index -> exists bits,binding=ScalarBinding (Bits Index bits)) -> sy_param_ok ty binding.
Proof.
  intros ty binding Check Known;destruct ty as [scalar|constraints|format|format constraints].
  - destruct scalar;cbn [sy_param_ok];try exact I.
    destruct (Known eq_refl) as [bits ->];cbn [runtime_binding_check] in Check;apply Bool.andb_true_iff in Check as [_ Range].
    unfold value_wfb in Range;apply Bool.andb_true_iff in Range as [Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High.
    change (scalar_modulus Index64 Index) with 18446744073709551616 in High;exists bits;split;[reflexivity|lia].
  - destruct binding;cbn [runtime_binding_check] in Check;try discriminate;cbn [sy_param_ok sy_element].
    destruct (eval_memref_cast _ _ _) eqn:Result;try discriminate.
    apply memref_cast_type_guarantee in Result as [-> [_ [Element _]]];rewrite Element;reflexivity.
  - exact I.
  - destruct binding;cbn [runtime_binding_check] in Check;try discriminate;cbn [sy_param_ok sy_element].
    apply Bool.andb_true_iff in Check as [Check _];apply Bool.andb_true_iff in Check as [Format _];apply floating_format_eqb_spec in Format;rewrite Format;reflexivity.
Qed.
Lemma wsy_arguments_same : forall first second,argument_signature first=argument_signature second ->
  map argument_binding first=map argument_binding second -> first=second.
Proof.
  induction first as [|[id ty binding] first IH];intros [|[id' ty' binding'] second] Signature Bindings;cbn in Signature,Bindings;try discriminate;[reflexivity|].
  injection Signature as -> -> Signature;injection Bindings as -> Bindings;f_equal;apply IH;assumption.
Qed.

(** The source run, with its attached arguments. *)
Lemma wsy_source : forall target (session:source_session target) values entries,
  let original:=source_api_native_origin target session in
  source_contract_index target=Index64 ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  exists fuel arguments final,
  attach_arguments (subgroup_origin_parameters original) values=Returned arguments /\ NoDup (map fst (subgroup_origin_parameters original)) /\
  forallb (fun parameter=>identity_argument_type (snd parameter)) (subgroup_origin_parameters original)=true /\
  input_contract_valid Index64 (source_contract_memory target) (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries /\
  check_execution_context Index64 (source_subgroup_context target)=Returned tt /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  eval_region_in_context fuel Index64 (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final).
Proof.
  intros target session values entries original Wide Input.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract _].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract;rewrite Wide in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute];pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [Ids [Types [Program [Function [Launch Rest]]]]]]]]].
  assert (Context:check_execution_context Index64 (source_subgroup_context target)=Returned tt) by (rewrite <-Wide;apply serial_execution_context_checked;exact Launch).
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)))) as budget eqn:Budget in Run.
  rewrite Wide in Run.
  exists budget,arguments,final;split;[reflexivity|split;[exact Unique|split;[exact Identity|split;[exact Contract|
  split;[exact Context|split;[exact Execute|exact Run]]]]]].
Qed.

(** ** The theorem *)
Theorem wsy_refines : forall target (session:source_session target) source fold width sites program typed values entries,
  let original:=source_api_native_origin target session in
  let flags:=native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session) in
  let initial:=initial_source_stage _ _ _ _ (session_admission _ session) in
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  wp_checkb program=true -> wsy_checkb fold width original flags sites program typed=true ->
  source_api_input_check target session initial values entries=true ->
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
Proof.
  intros target session source fold width sites program typed values entries original flags initial BoundPlan Whole Checked Input.
  assert (Wide:source_contract_index target=Index64).
  { unfold wsy_checkb in Checked;change (subgroup_origin_index original) with (source_contract_index target) in Checked.
    destruct (source_contract_index target);try reflexivity;discriminate. }
  subst original flags initial.
  destruct (wsy_source _ _ _ _ Wide Input) as [fuel [arguments [final [Attached [Unique [Identity [Contract [Context [Execute Run]]]]]]]]].
  exists final;split;[exact Execute|].
  intros device input dynamic digest receipt invocation Premise Values Caller Prepare action run;subst values entries.
  set (entries:=input_caller input) in *;set (values:=input_values input) in *;set (cfg:=source_contract_memory target) in *;
    set (context:=source_subgroup_context target) in *.
  set (parameters:=subgroup_origin_parameters (source_api_native_origin target session)) in *.
  set (body:=subgroup_origin_body (source_api_native_origin target session)) in *.
  set (entry:=argument_environment arguments) in *.
  pose proof (attached_parameter_environment _ _ _ Unique Attached) as Parameters;fold entry in Parameters.
  (* the program *)
  unfold wp_checkb in Whole;apply Bool.andb_true_iff in Whole as [Whole _];apply Bool.andb_true_iff in Whole as [Exchanges Results].
  pose proof (PipelineProgram.nodup_natb_sound _ Results) as Distinct.
  assert (Deltas:forall exchange,In exchange (wp_exchanges program) -> In (wpx_delta exchange) shfl_deltas).
  { intros exchange Member;rewrite forallb_forall in Exchanges;specialize (Exchanges _ Member);unfold wp_exchangeb in Exchanges.
    apply existsb_exists in Exchanges as [delta [Listed Equal]];apply Nat.eqb_eq in Equal;rewrite Equal;exact Listed. }
  (* the launch *)
  pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Prepare) as Origin.
  destruct (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Origin) as [Complete [_ [Settings Memory]]].
  destruct (wsr_selected _ _ _ _ _ _ _ _ Prepare) as [gpu [GpuMember KernelMember]].
  destruct Origin as [Module [_ [_ [Shape [_ [Start _]]]]]].
  change (decode_normalized_module (source_contract_index target) typed=Some (prepared_module invocation)) in Module.
  rewrite Wide in Module;unfold wsy_checkb in Checked;change (subgroup_origin_index (source_api_native_origin target session)) with (source_contract_index target) in Checked.
  rewrite Wide,Module in Checked.
  rewrite forallb_forall in Checked;specialize (Checked _ GpuMember);cbn beta iota in Checked;rewrite forallb_forall in Checked;specialize (Checked _ KernelMember).
  set (kernel:=prepared_kernel invocation) in *.
  unfold wsy_kernelb in Checked;cbv zeta in Checked;fold parameters body in Checked.
  apply Bool.andb_true_iff in Checked as [Checked Launch];apply Bool.andb_true_iff in Checked as [KernelParameters NoAttributions].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in KernelParameters.
  destruct (decoded_function_attributions kernel) eqn:Attributions;[|discriminate].
  destruct Shape as [Block Grid];fold kernel in Block,Grid.
  destruct (property_known_block (decoded_function_properties kernel)) as [block|];[|discriminate].
  destruct (property_known_grid (decoded_function_properties kernel)) as [grid|];[|discriminate].
  destruct (sy_parse body) as [syntax|] eqn:Parse;[|discriminate].
  cbn [optional_launch_size] in Block,Grid;repeat rewrite Bool.andb_true_iff in Launch.
  destruct Launch as [[[[[[[[[[SizeMod SizePos] SizeMax] WidthIn] BY] BZ] GPos] GMax] GY] GZ] Rest].
  apply Z.eqb_eq in SizeMod,BY,BZ,GY,GZ;apply Z.ltb_lt in SizePos,GPos;apply Z.leb_le in SizeMax,GMax.
  assert (GridValue:settings_shape (collective_settings (prepared_initial invocation))=
    {|launch_grid:={|dim_x:=dim_x grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=dim_x block;dim_y:=1;dim_z:=1|}|}).
  { rewrite Settings;cbn [baseline_settings settings_shape];destruct (input_shape input) as [actual_grid actual_block];cbn [launch_grid launch_block] in Block,Grid;subst actual_grid actual_block.
    destruct grid,block;cbn in *;subst;reflexivity. }
  assert (Config:settings_memory (collective_settings (prepared_initial invocation))=cfg) by (rewrite Settings;reflexivity).
  assert (Width:launch_index_width (settings_limits (collective_settings (prepared_initial invocation)))=Index64) by (rewrite Settings;exact Wide).
  assert (WidthIn':In width [32;16;8;4;2;1]%nat).
  { apply existsb_exists in WidthIn as [x [Member Equal]];apply Nat.eqb_eq in Equal;subst x;destruct fold;cbn in Member|-*;tauto. }
  assert (GroupsSize:dim_x block/Z.of_nat width*Z.of_nat width=dim_x block).
  { destruct WidthIn' as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[change (Z.of_nat 32) with 32|change (Z.of_nat 16) with 16|change (Z.of_nat 8) with 8|change (Z.of_nat 4) with 4|change (Z.of_nat 2) with 2|change (Z.of_nat 1) with 1];Z.div_mod_to_equations;lia. }
  destruct (wf_parameter_position parameters (src_view syntax)) as [position|] eqn:Position;[|discriminate].
  destruct (sy_checkb _ _ _ _ _ _ _ _) as [columns|] eqn:SyCheck;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Rest;destruct Rest as [[[[Flag Flat] Views] Indices] Sites].
  destruct (wf_position_from_sound _ _ _ _ Position) as [_ [ty OutputType]];rewrite Nat.sub_0_r in OutputType;rewrite OutputType in Flat.
  apply existsb_exists in Sites as [[[at_position identity] upper] [Site SiteOk]].
  unfold wsy_sitesb in SiteOk;repeat rewrite Bool.andb_true_iff in SiteOk;destruct SiteOk as [[[Same UpperPositive] Span] ColumnsBound].
  apply Nat.eqb_eq in Same;apply Z.ltb_lt in UpperPositive,ColumnsBound;apply Z.leb_le in Span;subst identity.
  pose proof (sy_checkb_trace _ _ _ _ _ _ _ _ _ SyCheck) as T.
  assert (Source:tr_source _ _ _ _ _ _ _ _ _ T=syntax) by (pose proof (tr_parse _ _ _ _ _ _ _ _ _ T) as P;rewrite Parse in P;injection P as P;symmetry;exact P).
  pose proof (tr_columns_range _ _ _ _ _ _ _ _ _ T) as Columns.
  (* the threads *)
  fold kernel in Start;rewrite KernelParameters in Start.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Start) as [Globals [_ [_ [Instances _]]]].
  pose proof (wsr_no_instances _ _ _ _ Instances) as NoInstances.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Start) as [_ [_ [_ [_ Disjoint]]]].
  fold entries in Memory;rewrite NoInstances in Memory;unfold invocation_entries,extended_entries in Memory;cbn [invocation_reservations map] in Memory;rewrite app_nil_r in Memory.
  destruct (attributed_invocation_threads _ _ _ _ _ _ _ _ _ _ Start) as [launched [participants [_ [LaunchedSignature [LaunchedValues [_ [Participants Threads]]]]]]].
  destruct (attach_arguments_exact _ _ _ Attached) as [Signature Bindings].
  assert (Launched:launched=arguments) by (apply wsy_arguments_same;[rewrite LaunchedSignature,Signature;reflexivity|rewrite LaunchedValues,Bindings;reflexivity]).
  subst launched.
  assert (Started:forall thread,In thread (collective_threads (prepared_initial invocation)) -> collective_wait thread=None /\ collective_generation thread=0%N /\
    thread_state (collective_thread thread)=ThreadRunning ReturnExit [] (decoded_body (decoded_function_region kernel)) entry FinishThread).
  { intros thread Member;rewrite Threads in Member;apply in_map_iff in Member as [participant [<- Member]];rewrite Forall_forall in Participants.
    specialize (Participants _ Member);cbn [bind_attributions] in Participants;injection Participants as Environment.
    split;[reflexivity|split;[reflexivity|cbn;rewrite <-Environment;reflexivity]]. }
  assert (Closed:forall id,entry id<>None -> In id (map fst parameters)).
  { intros id Present;destruct (entry id) as [binding|] eqn:Found;[|contradiction].
    destruct (lookup_argument_entry _ _ _ Found) as [argument [Member [Id _]]].
    rewrite <-Signature;unfold argument_signature;rewrite map_map;apply in_map_iff;exists argument;split;[exact Id|exact Member]. }
  assert (Global:forall id allocation,collective_memory (prepared_initial invocation) id=Some allocation -> allocation_domain allocation=GlobalDomain).
  { rewrite Memory;intros id found Found;exact (checked_caller_global _ _ _ Globals Found). }
  assert (Disjoint':allocations_disjoint (collective_memory (prepared_initial invocation))) by (rewrite Memory;rewrite Memory in Disjoint;exact Disjoint).
  (* the output *)
  destruct (Parameters _ _ _ OutputType) as [target_binding [OutputValue OutputEntry]].
  destruct (wsy_flat _ _ _ (wsy_typed _ _ _ _ _ _ _ (proj1 Contract) OutputType OutputValue) Flat) as [view [TargetView UnitStride]].
  assert (OutputLayout:forall layout,runtime_view_layout target_binding=Some layout -> view_allocation layout=view_allocation view)
    by (intros layout Layout;rewrite TargetView in Layout;injection Layout as ->;reflexivity).
  destruct (native_argument_noalias_sound _ _ _ _ _ _ _ Contract (wsy_flag _ _ _ Flag)) as [_ Separated].
  assert (Apart:forall parameter binding layout,parameter<>src_view syntax -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
    view_allocation layout<>view_allocation view).
  { intros parameter binding layout Different Found Layout Bad.
    destruct (lookup_argument_entry _ _ _ Found) as [argument [Member [Id Binding]]];apply In_nth_error in Member as [p P].
    assert (PV:nth_error values p=Some binding) by (rewrite <-Bindings,nth_error_map,P;cbn;rewrite Binding;reflexivity).
    assert (PP:nth_error parameters p=Some (parameter,argument_type argument))
      by (rewrite <-Signature;unfold argument_signature;rewrite nth_error_map,P;cbn;rewrite Id;reflexivity).
    assert (Other:position<>p) by (intros <-;rewrite OutputType in PP;injection PP as Same _;exact (Different (eq_sym Same))).
    refine (Separated p view layout Other _ _ (eq_sym Bad)).
    - unfold argument_view;rewrite OutputValue;destruct target_binding;cbn in TargetView;try discriminate;injection TargetView as ->;reflexivity.
    - unfold argument_view;rewrite PV;destruct binding;cbn in Layout;try discriminate;injection Layout as ->;reflexivity. }
  (* the parameters *)
  assert (Params:forall id ty',In (id,ty') parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty' binding).
  { intros id ty' Member;apply In_nth_error in Member as [p P];destruct (Parameters _ _ _ P) as [binding [V E]].
    exists binding;split;[exact E|apply (wsy_param _ _ (wsy_typed _ _ _ _ _ _ _ (proj1 Contract) P V))].
    intros ->;unfold wsy_indicesb in Indices;rewrite forallb_forall in Indices.
    assert (Below:(p<List.length parameters)%nat) by (apply nth_error_Some;congruence).
    specialize (Indices p (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Below)));rewrite P in Indices.
    apply existsb_exists in Indices as [[[q i] u] [Member Equal]];apply Nat.eqb_eq in Equal;subst q.
    destruct (contract_native_bound_plan_predicates_true _ _ _ _ _ _ _ _ Contract BoundPlan _ _ _ Member) as [_ [b [Bv _]]].
    rewrite V in Bv;injection Bv as ->;exists b;reflexivity. }
  destruct (contract_native_bound_plan_predicates_true _ _ _ _ _ _ _ _ Contract BoundPlan _ _ _ Site) as [RowsParameter [bits [RowsValue RowsBelow]]].
  apply Z.ltb_lt in RowsBelow;destruct (Parameters _ _ _ RowsParameter) as [rows_binding [RowsValue' RowsEntry]].
  rewrite RowsValue in RowsValue';injection RowsValue' as <-.
  assert (RowsParam:In (src_rows (tr_source _ _ _ _ _ _ _ _ _ T),ScalarType Index) parameters) by (rewrite Source;exact (nth_error_In _ _ RowsParameter)).
  pose proof (contract_argument_environment_injective _ _ _ _ _ _ _ Contract Identity Attached) as Injective;fold entry in Injective.
  rewrite <-Memory,<-Config in Run.
  assert (Main:(exists schedule state events,wx_run device (wp_exchanges program) schedule (prepared_initial invocation)=Returned (state,events) /\ collective_finished state) /\
    forall schedule state events,wx_run device (wp_exchanges program) schedule (prepared_initial invocation)=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device (wp_exchanges program) step state<>Undefined reason) /\
    ((forall step next,wx_action device (wp_exchanges program) step state<>Returned next) ->
      collective_finished state /\ byte_memory_equiv (collective_memory state) final)).
  { destruct fold;cbv beta iota in Span.
    - refine (sy_folds_runs (prepared_initial invocation) Width Complete (dim_x grid) (dim_x block) SizePos SizeMod SizeMax GMax GridValue width WidthIn'
        (dim_x block/Z.of_nat width) GroupsSize entry context Context (view_allocation view) (src_view syntax) target_binding Apart OutputEntry OutputLayout
        view TargetView UnitStride Global Disjoint' (wp_exchanges program) Distinct Deltas _ Started Views Injective parameters body columns T Params Closed
        RowsParam _ fuel final Run device Premise).
      intros b Entry';rewrite Source,RowsEntry in Entry';injection Entry' as <-;split;nia.
    - refine (sy_rows_runs (prepared_initial invocation) Width Complete (dim_x grid) (dim_x block) SizePos SizeMod SizeMax GMax GridValue width WidthIn'
        (dim_x block/Z.of_nat width) GroupsSize entry context Context (view_allocation view) (src_view syntax) target_binding Apart OutputEntry OutputLayout
        view TargetView UnitStride Global Disjoint' (wp_exchanges program) Distinct Deltas _ Started Views Injective parameters body columns T Params Closed
        RowsParam _ fuel final Run device Premise).
      intros b Entry';rewrite Source,RowsEntry in Entry';injection Entry' as <-;split;nia. }
  destruct Main as [Finish All];split;[exact Finish|intros schedule state trace Reached;destruct (All _ _ _ Reached) as [Order [Defined Stuck]];split;[exact Order|split;[exact Defined|]]].
  intros Maximal;destruct (Stuck Maximal) as [Finished Equivalent];split;[exact Finished|apply byte_memory_equiv_sym;exact Equivalent].
Qed.
