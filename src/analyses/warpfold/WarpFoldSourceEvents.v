(** Actual source-control extraction for warp-fold kernels: a complete
    source execution is a chain of output events in row-major order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes
 StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix prefix.PurePrefixCorrespondence
 prefix.FloatingPrefixExecution memory.RankOneAccess halfdot.HalfDotLoopCoverage halfdot.SerialOutputFoldSourceFocus integer.SubgroupSourceExecution
 warpfold.WarpFoldSyntax.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition wf_column_capture syntax context root group column:=
 bind_execution(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index group)))(fun entered=>
 bind_execution(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)(fun row=>
 bind_fresh row(wf_column syntax)(ScalarBinding(make_bits Index64 Index column)))).
Record wf_event:={
 wf_event_row:Z;wf_event_column:Z;wf_event_env:runtime_environment;
 wf_event_before:byte_memory;wf_event_after:byte_memory;wf_event_fuel:nat}.
Definition wf_event_capture syntax context root event:=
 wf_column_capture syntax context root(wf_event_row event)(wf_event_column event)=Returned(wf_event_env event).
Lemma wf_event_coordinates:forall events group,
 Forall(fun event=>wf_event_row event=group)events ->
 map(fun event=>(wf_event_row event,wf_event_column event))events=
 map(fun column=>(group,column))(map wf_event_column events).
Proof.
 intros events group Groups;rewrite map_map;apply map_ext_in;intros event Member.
 rewrite Forall_forall in Groups;rewrite(Groups event Member);reflexivity.
Qed.

Section ColumnBody.
Variable column_body : warp_fold_syntax -> structured_region.
Theorem wf_row_columns_with:forall syntax cfg context root group fuel memory final cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(wf_row_prefix syntax)=true ->
 root(wf_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(wf_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(wf_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 empty_source_region_body fuel Index64 cfg context root(wf_row syntax)(wf_row_with syntax (column_body syntax))group[]memory=Returned([],final) ->
 exists entered row body_fuel entries,
 bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index group))=Returned entered /\
 eval_pure_prefix Index64 context(wf_row_prefix syntax)entered=Returned row /\
 collect_empty_source_loop body_fuel Index64
  (empty_source_region_body body_fuel Index64 cfg context row(wf_column syntax)(column_body syntax))0 cols memory=
  Returned(entries,final).
Proof.
 intros syntax cfg context root group fuel memory final cols Context Pure Zero One Columns Range Run.
 unfold empty_source_region_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index group)))as[entered| | | |]eqn:Entered;
 cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 unfold subgroup_source_row in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context Pure Run)as[remaining[row[Row Tail]]].
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail)as[body_fuel[after[state[Fuel[Loop End]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End)as[Values Memory];subst state.
 assert(Kept:forall id value,root id=Some value ->row id=Some value).
 { intros id value Known;apply(pure_prefix_preserves_existing _ _ _ _ _ Row);eapply bind_fresh_preserves_known;[exact Entered|exact Known]. }
 pose proof(subgroup_source_bounds_known row(wf_zero syntax)(wf_columns syntax)(wf_one syntax)cols
  (Kept _ _ Zero)(Kept _ _ Columns)(Kept _ _ One)Range)as Bounds.
 destruct(subgroup_source_unit_for_run Index64 cfg context body_fuel row memory
  (wf_zero syntax)(wf_columns syntax)(wf_one syntax)(wf_column syntax)[][][][][]
  (column_body syntax)0 cols after final Bounds eq_refl Loop)as[out[Runtime Bind]].
 destruct out as[|value rest];[|discriminate].
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime)as[Empty[entries Collected]].
 exists entered,row,body_fuel,entries;repeat split;assumption.
Qed.

Definition wf_event_exec_with syntax cfg context event:=
 eval_region_in_context(wf_event_fuel event)Index64 cfg context YieldExit[](column_body syntax)
  (wf_event_env event)(wf_event_before event)=Returned([],(wf_event_after event)).
Inductive wf_chain_with (syntax:warp_fold_syntax) cfg context:byte_memory->list wf_event->byte_memory->Prop:=
 |WarpFoldChainEnd_with:forall memory,wf_chain_with syntax cfg context memory[]memory
 |WarpFoldChainStep_with:forall event following final,wf_event_exec_with syntax cfg context event ->
  wf_chain_with syntax cfg context(wf_event_after event)following final ->
  wf_chain_with syntax cfg context(wf_event_before event)(event::following)final.
Theorem wf_chain_append_with:forall syntax cfg context first middle final before after,
 wf_chain_with syntax cfg context first before middle ->wf_chain_with syntax cfg context middle after final ->
 wf_chain_with syntax cfg context first(before++after)final.
Proof.
 intros syntax cfg context first middle final before after Chain;induction Chain;intros Next;cbn;[exact Next|].
 econstructor;[exact H|apply IHChain;exact Next].
Qed.
Theorem wf_columns_events_with:forall syntax cfg context root group entered row body_fuel lower upper memory entries final,
 bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index group))=Returned entered ->
 eval_pure_prefix Index64 context(wf_row_prefix syntax)entered=Returned row ->
 empty_source_loop_trace Index64
  (empty_source_region_body body_fuel Index64 cfg context row(wf_column syntax)(column_body syntax))
  lower upper memory entries final ->
 exists events,wf_chain_with syntax cfg context memory events final /\
 Forall(wf_event_capture syntax context root)events /\
 Forall(fun event=>wf_event_row event=group)events /\
 map wf_event_column events=map source_entry_index entries.
Proof.
 intros syntax cfg context root group entered row body_fuel lower upper memory entries final Entered Row Trace.
 induction Trace as[lower upper memory Inactive|lower upper memory next following final Active Range Body Trace IH].
 - exists[];repeat split;constructor.
 - unfold empty_source_region_body in Body;cbn[bind_runtime_values]in Body.
   destruct(bind_fresh row(wf_column syntax)(ScalarBinding(make_bits Index64 Index lower)))as[environment| | | |]eqn:Bound;
   cbn[bind_execution bind_runtime_values]in Body;try discriminate.
   destruct IH as[events[Chain[Captures[Groups Columns]]]].
   set(event:={|wf_event_row:=group;wf_event_column:=lower;wf_event_env:=environment;
    wf_event_before:=memory;wf_event_after:=next;wf_event_fuel:=body_fuel|}).
   exists(event::events);split.
   + apply(WarpFoldChainStep_with _ _ _ event events final);[exact Body|exact Chain].
   + split.
     * constructor;[unfold wf_event_capture,wf_column_capture;cbn;rewrite Entered;cbn[bind_execution];rewrite Row;cbn[bind_execution];exact Bound|exact Captures].
     * split;[constructor;[reflexivity|exact Groups]|cbn[map wf_event_column source_entry_index];rewrite Columns;reflexivity].
Qed.
Theorem wf_rows_events_with:forall syntax cfg context root body_fuel lower upper memory rows final cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(wf_row_prefix syntax)=true ->
 root(wf_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(wf_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(wf_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 empty_source_loop_trace Index64
  (empty_source_region_body body_fuel Index64 cfg context root(wf_row syntax)(wf_row_with syntax (column_body syntax)))
  lower upper memory rows final ->
 exists events,wf_chain_with syntax cfg context memory events final /\
 Forall(wf_event_capture syntax context root)events /\
 map(fun event=>(wf_event_row event,wf_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))(map source_entry_index rows).
Proof.
 intros syntax cfg context root body_fuel lower upper memory rows final cols Context Pure Zero One Columns Bound Trace.
 induction Trace as[lower upper memory Inactive|lower upper memory next following final Active Range Body Trace IH].
 - exists[];split;[constructor|split;[constructor|reflexivity]].
 - destruct(wf_row_columns_with _ _ _ _ _ _ _ _ _ Context Pure Zero One Columns Bound Body)
    as[entered[row[column_fuel[entries[Entered[Row Collected]]]]]].
   destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[Runtime[ColumnTrace Indices]].
   destruct(wf_columns_events_with _ _ _ _ _ _ _ _ _ _ _ _ _ Entered Row ColumnTrace)
    as[events[Chain[Captures[Groups ColumnIndices]]]].
   destruct IH as[rest[RestChain[RestCaptures RestIndices]]].
   exists(events++rest);split.
   + eapply wf_chain_append_with;[exact Chain|exact RestChain].
   + split;[apply Forall_app;auto|rewrite map_app,(wf_event_coordinates _ _ Groups),ColumnIndices,Indices,RestIndices].
     replace(cols-0)with cols by lia;reflexivity.
Qed.

Theorem wf_kernel_tail_events_with:forall syntax cfg context root fuel memory values final groups cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(wf_row_prefix syntax)=true ->
 root(wf_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(wf_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(wf_rows syntax)=Some(ScalarBinding(Bits Index groups)) ->0<=groups<scalar_half Index64 Index ->
 root(wf_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[]
  (RegionDo(ForInstruction(wf_zero syntax)(wf_rows syntax)(wf_one syntax)(wf_row syntax)
    [][][][](wf_row_with syntax (column_body syntax)))(RegionEnd ReturnExit[]))root memory=Returned(values,final) ->
 values=[] /\exists events,wf_chain_with syntax cfg context memory events final /\
 Forall(wf_event_capture syntax context root)events /\
 map(fun event=>(wf_event_row event,wf_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat groups)).
Proof.
 intros syntax cfg context root fuel memory values final groups cols Context Pure Zero One Groups GroupBound Columns ColumnBound Run.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)as[body_fuel[after[state[Fuel[Loop End]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End)as[Values Memory];subst state.
 pose proof(subgroup_source_bounds_known root(wf_zero syntax)(wf_rows syntax)(wf_one syntax)groups
  Zero Groups One GroupBound)as Bounds.
 destruct(subgroup_source_unit_for_run Index64 cfg context body_fuel root memory
  (wf_zero syntax)(wf_rows syntax)(wf_one syntax)(wf_row syntax)[][][][][]
  (wf_row_with syntax (column_body syntax))0 groups after final Bounds eq_refl Loop)as[out[Runtime Bind]].
 destruct out;[|discriminate].
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime)as[Empty[entries Collected]].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[RuntimeAgain[Trace Indices]].
 destruct(wf_rows_events_with _ _ _ _ _ _ _ _ _ _ _ Context Pure Zero One Columns ColumnBound Trace)
  as[events[Chain[Captures Coordinates]]].
 split;[exact Values|exists events;split;[exact Chain|split;[exact Captures|]]].
 rewrite Indices in Coordinates;replace(groups-0)with groups in Coordinates by lia;exact Coordinates.
Qed.


End ColumnBody.

Definition wf_row_columns := wf_row_columns_with wf_column_region.
Definition wf_event_exec := wf_event_exec_with wf_column_region.
Definition wf_chain_append := wf_chain_append_with wf_column_region.
Definition wf_columns_events := wf_columns_events_with wf_column_region.
Definition wf_rows_events := wf_rows_events_with wf_column_region.
Definition wf_kernel_tail_events := wf_kernel_tail_events_with wf_column_region.
Definition wf_chain := wf_chain_with wf_column_region.
Definition WarpFoldChainEnd := WarpFoldChainEnd_with wf_column_region.
Definition WarpFoldChainStep := WarpFoldChainStep_with wf_column_region.
