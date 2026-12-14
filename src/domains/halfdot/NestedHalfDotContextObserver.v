(** Executable diagnostic observation of original nested half-dot operands.
    It executes the admitted original to recover actual reached memories, then
    recomputes only carry-independent operand prefixes for numerical data.
    This observer belongs to host/proof machinery, never the native fast path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome
 NormalizedStructured NormalizedDeclarations FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.HalfDotForm halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus mapping.NestedRowExecution.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceSlots NestedHalfDotSourceAdmission.
Import ListNotations.
Open Scope Z_scope.

Fixpoint source_context_map {A B}(produce:A->execution_outcome B)(items:list A):execution_outcome(list B):=
 match items with []=>Returned []|head::tail=>bind_execution(produce head)(fun value=>
   bind_execution(source_context_map produce tail)(fun rest=>Returned(value::rest)))end.
Theorem source_context_map_complete:forall A B(produce:A->execution_outcome B)(relation:A->B->Prop)items,
 (forall item,In item items->exists value,produce item=Returned value /\relation item value)->
 exists values,source_context_map produce items=Returned values /\Forall2 relation items values.
Proof.
 intros A B produce relation items;induction items as[|head tail IH];intros Complete.
 - exists [];split;[reflexivity|constructor].
 - destruct(Complete head(or_introl eq_refl))as[value[Produced Related]].
   destruct(IH ltac:(intros;apply Complete;right;assumption))as[rest[Following Relations]].
   exists(value::rest);split;[cbn[source_context_map];rewrite Produced;cbn[bind_execution];rewrite Following;reflexivity|constructor;assumption].
Qed.
Theorem source_context_map_members:forall A B(relation:A->B->Prop)items values value,
 Forall2 relation items values->In value values->exists item,In item items /\relation item value.
Proof.
 intros A B relation items values value Relations;induction Relations;intros Member;[contradiction|].
 destruct Member as[<-|Member].
 - exists x;split;[left;reflexivity|assumption].
 - destruct(IHRelations Member)as[item[Included Related]];exists item;split;[right;exact Included|exact Related].
Qed.
Record nested_source_observation:={
 nested_observation_slot:floating_output_slot;
 nested_observation_samples:list(Z*(runtime_binding*runtime_binding))
}.
Definition observe_original_dot_column {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)
 cfg context fuel parent allocation pitch row column:=
 bind_execution(bind_runtime_values parent[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits iw Index(source_entry_index column))])(fun local=>
 bind_execution(eval_instruction_prefix fuel iw cfg context(nested_dot_prefix _ _ _ _ site)local(source_entry_before column))
   (fun '(remaining,(first,memory))=>bind_execution(original_half_dot_source_bounds iw first
     (nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site))
     (fun '(lower,upper)=>bind_execution(collect_original_half_dot_operand_prefixes(Z.to_nat(upper-lower))
       (nested_dot_form _ _ _ _ site)(Nat.pred remaining)iw cfg context first
       (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)lower memory)
       (fun samples=>Returned{|nested_observation_slot:=rectangular_source_slot Binary16 allocation 0 pitch
         (row,source_entry_index column);nested_observation_samples:=samples|})))).
Definition observe_original_dot_row {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)
 cfg context row_fuel root allocation pitch entry:=
 let description:=admitted_nested_description site in let row:=rectangular_row description in
 bind_execution(bind_runtime_values root[rectangular_row_induction description]
   [ScalarBinding(make_bits iw Index(source_entry_index entry))])(fun local=>
 bind_execution(eval_instruction_prefix row_fuel iw cfg context(rectangular_setup row)local(source_entry_before entry))
   (fun '(remaining,(setup,memory))=>bind_execution(original_half_dot_source_bounds iw setup
     (rectangular_lower description)(rectangular_columns row)(rectangular_step description))
     (fun '(lower,upper)=>bind_execution(collect_empty_source_loop(Nat.pred remaining)iw
       (empty_source_region_body(Nat.pred remaining)iw cfg context setup(rectangular_column_induction row)(rectangular_body row))
       lower upper memory)(fun '(columns,final)=>
       source_context_map(observe_original_dot_column site cfg context(Nat.pred remaining)setup allocation pitch(source_entry_index entry))columns)))).
Definition observe_admitted_nested_source target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)input:=
 bind_execution(attach_arguments(decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input))(fun arguments=>
 bind_execution(produce_original_rectangular_source_entries bound
   (decoded_body(decoded_function_region(nested_source_kernel _ _ _ _ site)))(nested_source_rectangular _ _ _ _ site)
   (source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (admitted_nested_source_fuel _ _ _ _ checked)(argument_environment arguments)(listed_memory(input_caller input)))
   (fun boundary=>match source_boundary_environment boundary(nested_dot_output_view _ _ _ _ site)with
    |Some(FloatingMemrefBinding Binary16 view)=>bind_execution(source_context_map
       (observe_original_dot_row site(source_contract_memory target)(admitted_nested_source_context target)
         (source_boundary_row_fuel boundary)(source_boundary_environment boundary)(view_allocation view)(source_boundary_columns boundary))
       (source_boundary_entries boundary))(fun rows=>Returned(List.concat rows))
    |_=>Unsupported "original nested half-dot output view"end)).

Definition nested_observation_at {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)
 row column observation:Prop:=exists local,
 bind_runtime_values(focused_source_setup_environment row)
   [rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local /\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 focused_dot_upper frame=ordinary_source_count focus /\
 local(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16(ordinary_source_view focus)) /\
 collect_original_half_dot_operand_prefixes(Z.to_nat(focused_dot_upper frame))(nested_dot_form _ _ _ _ site)
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=
   Returned(nested_observation_samples observation) /\
 source_half_dot_count(nested_observation_samples observation)=Z.to_nat(ordinary_source_count focus) /\
 map fst(nested_observation_samples observation)=half_dot_iteration_indices 0(Z.to_nat(ordinary_source_count focus)) /\
 nested_observation_slot observation=rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0
   (ordinary_source_columns focus)(source_entry_index(focused_source_row_entry row),source_entry_index column).
Definition nested_row_observations {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row observations:=
 Forall2(nested_observation_at focus row)(focused_source_column_entries row)observations.

Theorem focused_dot_prefix_samples:forall iw cfg context prefix lower upper step iv carry seed result body form truncated postfix view indices
 fuel first memory final(frame:focused_half_dot_execution iw cfg context prefix lower upper step iv carry seed result body form truncated postfix view indices fuel first memory final),
 describe_half_dot_body carry body=Some form->half_dot_left(half_dot_suffix form)<>carry->half_dot_right(half_dot_suffix form)<>carry->
 exists samples,
 collect_original_half_dot_operand_prefixes(Z.to_nat(focused_dot_upper frame))form(focused_dot_fuel frame)iw cfg context
   (focused_dot_parent frame)iv carry 0 memory=Returned samples /\
 source_half_dot_count samples=Z.to_nat(focused_dot_upper frame) /\
 map fst samples=half_dot_iteration_indices 0(Z.to_nat(focused_dot_upper frame)).
Proof.
 intros iw cfg context prefix lower upper step iv carry seed result body form truncated postfix view indices fuel first memory final frame Form LeftId RightId.
 destruct(collect_original_half_dot_complete body carry form(focused_dot_fuel frame)(focused_dot_fuel frame)iw cfg context
   (focused_dot_parent frame)iv 0(focused_dot_upper frame)source_half_dot_zero memory[focused_dot_value frame]memory
   Form(focused_dot_loop_run frame))as[samples[value[Values Collected]]].
 destruct(collect_original_half_dot_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Form Collected)as[_[_[_[Indices Count]]]].
 exists samples;rewrite Z.sub_0_r in Indices,Count;split.
 - pose proof(original_half_dot_prefixes_match_trace(focused_dot_fuel frame)body carry form(focused_dot_fuel frame)iw cfg context
     (focused_dot_parent frame)iv 0(focused_dot_upper frame)source_half_dot_zero memory samples value memory
     Form LeftId RightId Collected)as PrefixSamples;rewrite Z.sub_0_r in PrefixSamples;exact PrefixSamples.
 - split;[exact Count|exact Indices].
Qed.
Theorem observe_original_dot_column_complete:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->exists observation,
 observe_original_dot_column site(source_contract_memory target)(admitted_nested_source_context target)(focused_source_column_fuel row)
   (focused_source_setup_environment row)(view_allocation(ordinary_source_view focus))(ordinary_source_columns focus)
   (source_entry_index(focused_source_row_entry row))column=Returned observation /\nested_observation_at focus row column observation.
Proof.
 intros target source selector schema bound checked site controls input focus row column Row Column.
 destruct(admitted_nested_reached_dot _ _ _ _ _ _ _ _ _ focus row column Row Column)as[local[Binding[frame[Upper[Range View]]]]].
 destruct(focused_dot_prefix_samples _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame
   (nested_dot_described _ _ _ _ site)(nested_dot_left_independent _ _ _ _ site)(nested_dot_right_independent _ _ _ _ site))
   as[samples[Collected[Count Indices]]].
 exists{|nested_observation_slot:=rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)
   (source_entry_index(focused_source_row_entry row),source_entry_index column);nested_observation_samples:=samples|};split.
 - unfold observe_original_dot_column;rewrite Binding;cbn[bind_execution];rewrite(focused_dot_prefix_reached frame);cbn[bind_execution Nat.pred].
   rewrite(focused_dot_bounds frame);cbn[bind_execution];rewrite Z.sub_0_r,Collected;reflexivity.
 - exists local;split;[exact Binding|]. exists frame;split;[exact Upper|]. split;[exact View|]. split;[exact Collected|].
   split;[rewrite <-Upper;exact Count|]. split;[rewrite <-Upper;exact Indices|reflexivity].
Qed.
Theorem observe_original_dot_row_complete:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row,
 In row(ordinary_source_foci focus)->exists observations,
 observe_original_dot_row site(source_contract_memory target)(admitted_nested_source_context target)(ordinary_source_row_fuel focus)
   (ordinary_source_root focus)(view_allocation(ordinary_source_view focus))(ordinary_source_columns focus)(focused_source_row_entry row)=
   Returned observations /\nested_row_observations focus row observations.
Proof.
 intros target source selector schema bound checked site controls input focus row Row.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 destruct Valid as[Binding[Setup[Bounds Collected]]].
 destruct(source_context_map_complete source_loop_entry nested_source_observation
   (observe_original_dot_column site(source_contract_memory target)(admitted_nested_source_context target)(focused_source_column_fuel row)
     (focused_source_setup_environment row)(view_allocation(ordinary_source_view focus))(ordinary_source_columns focus)
     (source_entry_index(focused_source_row_entry row)))(nested_observation_at focus row)(focused_source_column_entries row)
   ltac:(intros;apply observe_original_dot_column_complete;assumption))as[observations[Observed Relations]].
 exists observations;split;[|exact Relations].
 unfold observe_original_dot_row;rewrite Binding;cbn[bind_execution];rewrite Setup;cbn[bind_execution Nat.pred];rewrite Bounds;
 cbn[bind_execution];rewrite Collected;cbn[bind_execution];exact Observed.
Qed.

Definition nested_original_observation_fact target source selector schema bound checked site controls input observation:Prop:=
 exists(focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus) /\In column(focused_source_column_entries row) /\nested_observation_at focus row column observation.
Theorem observe_original_dot_rows_complete:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)entries foci,
 Forall2(admitted_nested_focus_relation site(source_contract_memory target)(admitted_nested_source_context target)
   (ordinary_source_row_fuel focus)(ordinary_source_root focus)(ordinary_source_columns focus))entries foci->
 (forall row,In row foci->In row(ordinary_source_foci focus))->exists observations,
 source_context_map(observe_original_dot_row site(source_contract_memory target)(admitted_nested_source_context target)
   (ordinary_source_row_fuel focus)(ordinary_source_root focus)(view_allocation(ordinary_source_view focus))(ordinary_source_columns focus))entries=
 Returned observations /\Forall2(nested_row_observations focus)foci observations.
Proof.
 intros target source selector schema bound checked site controls input focus entries foci Reached;induction Reached;intros Included.
 - exists [];split;[reflexivity|constructor].
 - destruct(observe_original_dot_row_complete _ _ _ _ _ _ _ _ _ focus y(Included y(or_introl eq_refl)))as[observations[Observed Relations]].
   destruct(IHReached ltac:(intros;apply Included;right;assumption))as[following[Following Rest]].
   destruct H as[Same Valid];subst x.
   exists(observations::following);split;[cbn[source_context_map];rewrite Observed;cbn[bind_execution];rewrite Following;reflexivity|constructor;assumption].
Qed.
Theorem nested_row_observation_slots:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row observations,
 nested_row_observations focus row observations->
 map nested_observation_slot observations=
 map(fun column=>rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)
   (source_entry_index(focused_source_row_entry row),source_entry_index column))(focused_source_column_entries row).
Proof.
 intros target source selector schema bound checked site controls input focus row observations Relations.
 unfold nested_row_observations in Relations;induction Relations;cbn;[reflexivity|].
 f_equal.
 - destruct H as[local[Binding[frame[Upper[View[Samples[Count[Indices Slot]]]]]]]];exact Slot.
 - exact IHRelations.
Qed.
Theorem nested_source_observation_slots:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)foci rows,
 Forall2(nested_row_observations focus)foci rows->
 map nested_observation_slot(List.concat rows)=
 map(rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus))
   (source_rectangular_coordinates foci).
Proof.
 intros target source selector schema bound checked site controls input focus foci rows Relations.
 induction Relations;cbn[List.concat source_rectangular_coordinates flat_map];[reflexivity|].
 rewrite !map_app.
 rewrite(nested_row_observation_slots _ _ _ _ _ _ _ _ _ focus x y H).
 rewrite IHRelations,map_map;reflexivity.
Qed.
Theorem nested_source_observation_facts:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)foci rows,
 Forall2(nested_row_observations focus)foci rows->
 (forall row,In row foci->In row(ordinary_source_foci focus))->
 Forall(nested_original_observation_fact target source selector schema bound checked site controls input)(List.concat rows).
Proof.
 intros target source selector schema bound checked site controls input focus foci rows Relations Included.
 apply Forall_forall;intros observation Member.
 apply in_concat in Member as[observations[Row Observed]].
 destruct(source_context_map_members _ _ _ _ _ _ Relations Row)as[row[RowMember RowRelated]].
 destruct(source_context_map_members _ _ _ _ _ _ RowRelated Observed)as[column[Column Related]].
 exists focus,row,column;split;[apply Included;exact RowMember|]. split;assumption.
Qed.
Theorem observe_admitted_nested_source_focus_complete:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 exists observations,
 observe_admitted_nested_source target source selector schema bound checked site input=Returned observations /\
 Forall(nested_original_observation_fact target source selector schema bound checked site controls input)observations /\
 map nested_observation_slot observations=admitted_nested_active_slots focus.
Proof.
 intros target source selector schema bound checked site controls input focus.
 destruct(observe_original_dot_rows_complete _ _ _ _ _ _ _ _ _ focus _ _(ordinary_source_reached_foci focus)
   ltac:(intros;assumption))as[rows[Observed Relations]].
 exists(List.concat rows);split.
 - unfold observe_admitted_nested_source;rewrite(ordinary_source_attached focus);cbn[bind_execution].
   pose proof(ordinary_source_prefix focus)as Prefix;pose proof(ordinary_source_row_bounds focus)as RowBounds;pose proof(ordinary_source_column_bounds focus)as ColumnBounds.
   pose proof(ordinary_source_entry_collection focus)as Collected;unfold admitted_nested_description in Prefix,RowBounds,ColumnBounds,Collected.
   unfold produce_original_rectangular_source_entries;rewrite Prefix;cbn[bind_execution].
   rewrite RowBounds,ColumnBounds;cbn[bind_execution Nat.pred].
   rewrite Collected;cbn[bind_execution source_boundary_environment source_boundary_row_fuel
     source_boundary_columns source_boundary_entries].
   cbn. rewrite(ordinary_source_root_view focus);cbn[bind_execution]. rewrite Observed;reflexivity.
 - split.
   + eapply nested_source_observation_facts;[exact Relations|intros;assumption].
   + rewrite(nested_source_observation_slots _ _ _ _ _ _ _ _ _ focus _ _ Relations).
     rewrite(ordinary_source_complete_coordinates focus);reflexivity.
Qed.
Theorem observe_admitted_nested_source_complete:forall target source selector schema bound checked site controls input,
 serial_source_contract target source selector schema checked input->exists observations,
 observe_admitted_nested_source target source selector schema bound checked site input=Returned observations /\
 Forall(nested_original_observation_fact target source selector schema bound checked site controls input)observations /\
 NoDup(map nested_observation_slot observations) /\
 exists focus:admitted_nested_source_focus target source selector schema bound checked site controls input,
 map nested_observation_slot observations=admitted_nested_active_slots focus.
Proof.
 intros target source selector schema bound checked site controls input Caller.
 destruct(admitted_nested_source_focus_complete _ _ _ _ _ checked site controls input Caller)as[focus _].
 destruct(observe_admitted_nested_source_focus_complete _ _ _ _ _ _ _ _ _ focus)as[observations[Observed[Facts Slots]]].
 exists observations;split;[exact Observed|]. split;[exact Facts|]. split.
 - rewrite Slots;apply admitted_nested_active_slots_unique.
 - exists focus;exact Slots.
Qed.
