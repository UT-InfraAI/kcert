(** Actual source-control extraction for subgroup kernel observations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes
 StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix prefix.PurePrefixCorrespondence
 prefix.FloatingPrefixExecution memory.RankOneAccess halfdot.HalfDotLoopCoverage halfdot.SerialOutputFoldSourceFocus integer.I32SubgroupEpilogue.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition subgroup_source_bounds iw (env:runtime_environment) lower upper step : execution_outcome(Z*Z) :=
 bind_execution(lookup_scalars env[lower;upper;step])(fun values=>
  if scalar_arguments_check iw[Index;Index;Index]values then match values with
  |[Bits _ lo;Bits _ hi;Bits _ delta]=>if signed_bits iw Index delta=?1 then
    Returned(signed_bits iw Index lo,signed_bits iw Index hi)
   else Unsupported "unit step required"
  |_=>Unsupported "index controls required"end else Unsupported "index control types").
Theorem subgroup_source_region_head:forall iw cfg context fuel expected types instruction following env memory values final,
 eval_region_in_context fuel iw cfg context expected types(RegionDo instruction following)env memory=Returned(values,final)->
 exists rest local state,fuel=S rest /\
 eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory=Returned(local,state) /\
 eval_region_in_context rest iw cfg context expected types following local state=Returned(values,final).
Proof.
 intros iw cfg context fuel expected types instruction following env memory values final Run.
 destruct fuel as[|rest];cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
   as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 exists rest,local,state;auto.
Qed.

Theorem subgroup_source_unit_for_run : forall iw cfg context fuel parent memory lower_id upper_id step_id
 induction arguments initial results types values body lower upper local final,
 subgroup_source_bounds iw parent lower_id upper_id step_id=Returned(lower,upper) ->
 lookup_bindings parent initial=Returned values ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction arguments initial results types body)
   parent memory=Returned(local,final) ->
 exists out,
 run_runtime_for fuel iw types
   (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
     (ScalarBinding(make_bits iw Index index)::carried))
       (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
   lower upper 1 values memory=Returned(out,final) /\bind_runtime_values parent results out=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction arguments initial results types values body lower upper local final
   Bounds Initial Loop.
 unfold subgroup_source_bounds in Bounds;cbn[lookup_scalars]in Bounds.
 destruct(parent lower_id)as[blo|]eqn:Lo;[destruct blo as[lo| | |];try discriminate|discriminate].
 destruct(parent upper_id)as[bhi|]eqn:Hi;[destruct bhi as[hi| | |];try discriminate|discriminate].
 destruct(parent step_id)as[bdelta|]eqn:Delta;[destruct bdelta as[delta| | |];try discriminate|discriminate].
 cbn[bind_execution]in Bounds.
 destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;delta])eqn:Typed;[|discriminate].
 destruct lo as[lot lob|lot],hi as[hit hib|hit],delta as[dt db|dt];try discriminate.
 destruct(signed_bits iw Index db=?1)eqn:Unit;[|discriminate].
 inversion Bounds;subst lower upper;apply Z.eqb_eq in Unit.
 unfold eval_instruction_in_context in Loop.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
   cbn[bind_execution]in Loop;try discriminate.
 unfold lookup_scalar in Loop;rewrite Lo,Hi,Delta in Loop;cbn[bind_execution]in Loop.
 rewrite Initial in Loop;cbn[bind_execution]in Loop.
 destruct(Nat.eqb(List.length arguments)(List.length types)&&Nat.eqb(List.length results)(List.length types));[|discriminate].
 unfold eval_runtime_for,eval_typed_for in Loop.
 rewrite Typed in Loop;cbn[andb]in Loop.
 destruct(runtime_arguments_check iw types values)eqn:ValuesTyped;cbn[andb bind_execution]in Loop;try discriminate.
 rewrite Unit in Loop;cbn[Z.ltb]in Loop.
 change(bind_instruction_results parent results
   (run_runtime_for fuel iw types
    (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
      (ScalarBinding(make_bits iw Index index)::carried))
      (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
     (signed_bits iw Index lob)(signed_bits iw Index hib)1 values memory)=Returned(local,final))in Loop.
 unfold bind_instruction_results in Loop.
 destruct(run_runtime_for fuel iw types
   (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
      (ScalarBinding(make_bits iw Index index)::carried))
      (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
     (signed_bits iw Index lob)(signed_bits iw Index hib)1 values memory)
     as[[out state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Loop;try discriminate.
 destruct(bind_runtime_values parent results out)as[bound|reason| |reason|reason]eqn:Bound;
   cbn[bind_execution]in Loop;try discriminate.
 inversion Loop;subst bound state;exists out;auto.
Qed.


Theorem subgroup_source_bounds_known:forall env lower upper step bound,
 env lower=Some(ScalarBinding(Bits Index 0)) ->env upper=Some(ScalarBinding(Bits Index bound)) ->
 env step=Some(ScalarBinding(Bits Index 1)) ->0<=bound<scalar_half Index64 Index ->
 subgroup_source_bounds Index64 env lower upper step=Returned(0,bound).
Proof.
 intros env lower upper step bound Lower Upper Step Bound.
 assert(Zero:value_wfb Index64(Bits Index 0)=true)by reflexivity.
 assert(One:value_wfb Index64(Bits Index 1)=true)by reflexivity.
 assert(Valid:value_wfb Index64(Bits Index bound)=true).
 { apply value_wfb_spec;pose proof(index_half_modulus Index64);change(0<=bound<scalar_modulus Index64 Index);lia. }
 assert(Args:scalar_arguments_check Index64[Index;Index;Index][Bits Index 0;Bits Index bound;Bits Index 1]=true).
 { cbn[scalar_arguments_check value_type scalar_type_eqb];rewrite Zero,Valid,One;reflexivity. }
 unfold subgroup_source_bounds;cbn[lookup_scalars];rewrite Lower,Upper,Step;cbn[bind_execution];rewrite Args.
 rewrite(signed_nonnegative_index Index64 0 ltac:(change(0<=0<9223372036854775808);lia)),
 (signed_nonnegative_index Index64 bound Bound),(signed_nonnegative_index Index64 1 ltac:(change(0<=1<9223372036854775808);lia));reflexivity.
Qed.
Lemma subgroup_source_empty_end:forall fuel iw cfg context kind env memory values final,
 eval_region_in_context fuel iw cfg context kind[](RegionEnd kind[])env memory=Returned(values,final) ->
 values=[] /\final=memory.
Proof.
 intros fuel iw cfg context kind env memory values final Run;destruct fuel;cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution]in Run;try discriminate.
 destruct kind;injection Run as <- <-;auto.
Qed.

Record subgroup_source_syntax:={
 source_root_prefix:list structured_instruction;source_row_prefix:list structured_instruction;source_column_prefix:list structured_instruction;
 source_zero:nat;source_one:nat;source_groups:nat;source_columns:nat;source_count:nat;source_initial:nat;
 source_group:nat;source_column:nat;source_induction:nat;source_carry:nat;source_sum:nat;
 source_word_region:structured_region;source_epilogue:subgroup_epilogue_ids}.
Definition subgroup_source_column syntax:=fold_right RegionDo
 (RegionDo(ForInstruction(source_zero syntax)(source_count syntax)(source_one syntax)(source_induction syntax)
  [source_carry syntax][source_initial syntax][source_sum syntax][ScalarType(Integer W32)](source_word_region syntax))
  (subgroup_epilogue_region(source_epilogue syntax)))(source_column_prefix syntax).
Definition subgroup_source_row syntax:=fold_right RegionDo
 (RegionDo(ForInstruction(source_zero syntax)(source_columns syntax)(source_one syntax)(source_column syntax)
  [][][][](subgroup_source_column syntax))(RegionEnd YieldExit[]))(source_row_prefix syntax).
Definition subgroup_source_kernel syntax:=fold_right RegionDo
 (RegionDo(ForInstruction(source_zero syntax)(source_groups syntax)(source_one syntax)(source_group syntax)
  [][][][](subgroup_source_row syntax))(RegionEnd ReturnExit[]))(source_root_prefix syntax).
Definition subgroup_source_capture syntax context root group column:=
 bind_execution(bind_fresh root(source_group syntax)(ScalarBinding(make_bits Index64 Index group)))(fun entered=>
 bind_execution(eval_pure_prefix Index64 context(source_row_prefix syntax)entered)(fun row=>
 bind_fresh row(source_column syntax)(ScalarBinding(make_bits Index64 Index column)))).

Theorem subgroup_source_row_columns:forall syntax cfg context root group fuel memory final cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(source_row_prefix syntax)=true ->
 root(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(source_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(source_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 empty_source_region_body fuel Index64 cfg context root(source_group syntax)(subgroup_source_row syntax)group[]memory=Returned([],final) ->
 exists entered row body_fuel entries,
 bind_fresh root(source_group syntax)(ScalarBinding(make_bits Index64 Index group))=Returned entered /\
 eval_pure_prefix Index64 context(source_row_prefix syntax)entered=Returned row /\
 collect_empty_source_loop body_fuel Index64
  (empty_source_region_body body_fuel Index64 cfg context row(source_column syntax)(subgroup_source_column syntax))0 cols memory=
  Returned(entries,final).
Proof.
 intros syntax cfg context root group fuel memory final cols Context Pure Zero One Columns Range Run.
 unfold empty_source_region_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh root(source_group syntax)(ScalarBinding(make_bits Index64 Index group)))as[entered| | | |]eqn:Entered;
 cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 unfold subgroup_source_row in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context Pure Run)as[remaining[row[Row Tail]]].
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail)as[body_fuel[after[state[Fuel[Loop End]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End)as[Values Memory];subst state.
 assert(Kept:forall id value,root id=Some value ->row id=Some value).
 { intros id value Known;apply(pure_prefix_preserves_existing _ _ _ _ _ Row);eapply bind_fresh_preserves_known;[exact Entered|exact Known]. }
 pose proof(subgroup_source_bounds_known row(source_zero syntax)(source_columns syntax)(source_one syntax)cols
  (Kept _ _ Zero)(Kept _ _ Columns)(Kept _ _ One)Range)as Bounds.
 destruct(subgroup_source_unit_for_run Index64 cfg context body_fuel row memory
  (source_zero syntax)(source_columns syntax)(source_one syntax)(source_column syntax)[][][][][]
  (subgroup_source_column syntax)0 cols after final Bounds eq_refl Loop)as[out[Runtime Bind]].
 destruct out as[|value rest];[|discriminate].
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime)as[Empty[entries Collected]].
 exists entered,row,body_fuel,entries;repeat split;assumption.
Qed.

Record subgroup_source_event:={
 source_event_group:Z;source_event_column:Z;source_event_environment:runtime_environment;
 source_event_before:byte_memory;source_event_after:byte_memory;source_event_fuel:nat}.
Definition subgroup_source_event_exec syntax cfg context event:=
 eval_region_in_context(source_event_fuel event)Index64 cfg context YieldExit[](subgroup_source_column syntax)
  (source_event_environment event)(source_event_before event)=Returned([],(source_event_after event)).
Definition subgroup_source_event_capture syntax context root event:=
 subgroup_source_capture syntax context root(source_event_group event)(source_event_column event)=Returned(source_event_environment event).
Inductive subgroup_source_chain syntax cfg context:byte_memory->list subgroup_source_event->byte_memory->Prop:=
 |SubgroupSourceChainEnd:forall memory,subgroup_source_chain syntax cfg context memory[]memory
 |SubgroupSourceChainStep:forall event following final,subgroup_source_event_exec syntax cfg context event ->
  subgroup_source_chain syntax cfg context(source_event_after event)following final ->
  subgroup_source_chain syntax cfg context(source_event_before event)(event::following)final.
Theorem subgroup_source_chain_append:forall syntax cfg context first middle final before after,
 subgroup_source_chain syntax cfg context first before middle ->subgroup_source_chain syntax cfg context middle after final ->
 subgroup_source_chain syntax cfg context first(before++after)final.
Proof.
 intros syntax cfg context first middle final before after Chain;induction Chain;intros Next;cbn;[exact Next|].
 econstructor;[exact H|apply IHChain;exact Next].
Qed.
Theorem subgroup_source_columns_events:forall syntax cfg context root group entered row body_fuel lower upper memory entries final,
 bind_fresh root(source_group syntax)(ScalarBinding(make_bits Index64 Index group))=Returned entered ->
 eval_pure_prefix Index64 context(source_row_prefix syntax)entered=Returned row ->
 empty_source_loop_trace Index64
  (empty_source_region_body body_fuel Index64 cfg context row(source_column syntax)(subgroup_source_column syntax))
  lower upper memory entries final ->
 exists events,subgroup_source_chain syntax cfg context memory events final /\
 Forall(subgroup_source_event_capture syntax context root)events /\
 Forall(fun event=>source_event_group event=group)events /\
 map source_event_column events=map source_entry_index entries.
Proof.
 intros syntax cfg context root group entered row body_fuel lower upper memory entries final Entered Row Trace.
 induction Trace as[lower upper memory Inactive|lower upper memory next following final Active Range Body Trace IH].
 - exists[];repeat split;constructor.
 - unfold empty_source_region_body in Body;cbn[bind_runtime_values]in Body.
   destruct(bind_fresh row(source_column syntax)(ScalarBinding(make_bits Index64 Index lower)))as[environment| | | |]eqn:Bound;
   cbn[bind_execution bind_runtime_values]in Body;try discriminate.
   destruct IH as[events[Chain[Captures[Groups Columns]]]].
   set(event:={|source_event_group:=group;source_event_column:=lower;source_event_environment:=environment;
    source_event_before:=memory;source_event_after:=next;source_event_fuel:=body_fuel|}).
   exists(event::events);split.
   + apply(SubgroupSourceChainStep _ _ _ event events final);[exact Body|exact Chain].
   + split.
     * constructor;[unfold subgroup_source_event_capture,subgroup_source_capture;cbn;rewrite Entered;cbn[bind_execution];rewrite Row;cbn[bind_execution];exact Bound|exact Captures].
     * split;[constructor;[reflexivity|exact Groups]|cbn[map source_event_column source_entry_index];rewrite Columns;reflexivity].
Qed.
Lemma subgroup_source_event_coordinates:forall events group,
 Forall(fun event=>source_event_group event=group)events ->
 map(fun event=>(source_event_group event,source_event_column event))events=
 map(fun column=>(group,column))(map source_event_column events).
Proof.
 intros events group Groups;rewrite map_map;apply map_ext_in;intros event Member.
 rewrite Forall_forall in Groups;rewrite(Groups event Member);reflexivity.
Qed.
Theorem subgroup_source_rows_events:forall syntax cfg context root body_fuel lower upper memory rows final cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(source_row_prefix syntax)=true ->
 root(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(source_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(source_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 empty_source_loop_trace Index64
  (empty_source_region_body body_fuel Index64 cfg context root(source_group syntax)(subgroup_source_row syntax))
  lower upper memory rows final ->
 exists events,subgroup_source_chain syntax cfg context memory events final /\
 Forall(subgroup_source_event_capture syntax context root)events /\
 map(fun event=>(source_event_group event,source_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))(map source_entry_index rows).
Proof.
 intros syntax cfg context root body_fuel lower upper memory rows final cols Context Pure Zero One Columns Bound Trace.
 induction Trace as[lower upper memory Inactive|lower upper memory next following final Active Range Body Trace IH].
 - exists[];split;[constructor|split;[constructor|reflexivity]].
 - destruct(subgroup_source_row_columns _ _ _ _ _ _ _ _ _ Context Pure Zero One Columns Bound Body)
    as[entered[row[column_fuel[entries[Entered[Row Collected]]]]]].
   destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[Runtime[ColumnTrace Indices]].
   destruct(subgroup_source_columns_events _ _ _ _ _ _ _ _ _ _ _ _ _ Entered Row ColumnTrace)
    as[events[Chain[Captures[Groups ColumnIndices]]]].
   destruct IH as[rest[RestChain[RestCaptures RestIndices]]].
   exists(events++rest);split.
   + eapply subgroup_source_chain_append;[exact Chain|exact RestChain].
   + split;[apply Forall_app;auto|rewrite map_app,(subgroup_source_event_coordinates _ _ Groups),ColumnIndices,Indices,RestIndices].
     replace(cols-0)with cols by lia;reflexivity.
Qed.

Theorem subgroup_source_kernel_tail_events:forall syntax cfg context root fuel memory values final groups cols,
 check_execution_context Index64 context=Returned tt ->forallb pure_prefix_instruction(source_row_prefix syntax)=true ->
 root(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->root(source_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 root(source_groups syntax)=Some(ScalarBinding(Bits Index groups)) ->0<=groups<scalar_half Index64 Index ->
 root(source_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->0<=cols<scalar_half Index64 Index ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[]
  (RegionDo(ForInstruction(source_zero syntax)(source_groups syntax)(source_one syntax)(source_group syntax)
    [][][][](subgroup_source_row syntax))(RegionEnd ReturnExit[]))root memory=Returned(values,final) ->
 values=[] /\exists events,subgroup_source_chain syntax cfg context memory events final /\
 Forall(subgroup_source_event_capture syntax context root)events /\
 map(fun event=>(source_event_group event,source_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat groups)).
Proof.
 intros syntax cfg context root fuel memory values final groups cols Context Pure Zero One Groups GroupBound Columns ColumnBound Run.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)as[body_fuel[after[state[Fuel[Loop End]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End)as[Values Memory];subst state.
 pose proof(subgroup_source_bounds_known root(source_zero syntax)(source_groups syntax)(source_one syntax)groups
  Zero Groups One GroupBound)as Bounds.
 destruct(subgroup_source_unit_for_run Index64 cfg context body_fuel root memory
  (source_zero syntax)(source_groups syntax)(source_one syntax)(source_group syntax)[][][][][]
  (subgroup_source_row syntax)0 groups after final Bounds eq_refl Loop)as[out[Runtime Bind]].
 destruct out;[|discriminate].
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime)as[Empty[entries Collected]].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[RuntimeAgain[Trace Indices]].
 destruct(subgroup_source_rows_events _ _ _ _ _ _ _ _ _ _ _ Context Pure Zero One Columns ColumnBound Trace)
  as[events[Chain[Captures Coordinates]]].
 split;[exact Values|exists events;split;[exact Chain|split;[exact Captures|]]].
 rewrite Indices in Coordinates;replace(groups-0)with groups in Coordinates by lia;exact Coordinates.
Qed.

