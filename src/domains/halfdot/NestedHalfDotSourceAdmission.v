(** Universal original source facts from existing serial admission.
    Static pass eligibility checks inspect the immutable source and generated
    admission facts. Callers supply only the existing input contract. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ScalarOps RuntimeBinding RuntimeTypes StaticTypes RuntimeStructured StructuredIR
 ExecutionOutcome SequenceAdmission NormalizedStructured NormalizedDeclarations FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref RankedLayout LaunchContext NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Analyses Require Import admission.SourceAdmission admission.ArgumentAdmission base.ContractArguments base.ContractInitialization prefix.PurePrefix prefix.ConstantPrefixBindings prefix.PrefixExecution correspondence.SourcePrefixAffine correspondence.OriginalSourceControls execution.StructuredBindingFrame mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus memory.RankOneAccess halfdot.HalfDotSourceContextTrace mapping.NestedRowExecution execution.IterationControl.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceSlots.
Import ListNotations.
Open Scope Z_scope.

Definition admitted_nested_source_kernel target source selector schema(checked:checked_serial_source target source selector schema):=
 serial_plan_kernel _ _ _ _(serial_source_plan _ _ _ _ checked).
Definition admitted_nested_source_fuel target source selector schema(checked:checked_serial_source target source selector schema):=
 source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _ checked)).
Definition admitted_nested_initial_facts target source selector schema(checked:checked_serial_source target source selector schema):=
 source_initial_facts _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _ checked)).
Definition admitted_nested_source_context target:=PhysicalContext(baseline_launch(selected_contract target))serial_launch_context.

Theorem admitted_nested_selected_kernel:forall target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound),
 admitted_nested_source_kernel _ _ _ _ checked=nested_source_kernel _ _ _ _ site.
Proof.
 intros target source selector schema bound checked site.
 pose(contract:=plan_contract _ _ _ _(serial_source_plan _ _ _ _ checked)).
 pose proof(contract_module_decoded _ _ _ _ contract)as Decoded.
 rewrite(nested_source_decoded _ _ _ _ site)in Decoded;inversion Decoded as[Module].
 pose proof(contract_kernel_selected _ _ _ _ contract)as Selected;rewrite <-Module in Selected.
 rewrite(nested_source_selected _ _ _ _ site)in Selected.
 change(contract_decoded_kernel _ _ _ _ contract=nested_source_kernel _ _ _ _ site);congruence.
Qed.

Theorem admitted_nested_original_complete:forall target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)input,
 serial_source_contract _ _ _ _ checked input ->exists arguments final,
 attach_arguments(decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input)=Returned arguments /\
 eval_region_in_context(admitted_nested_source_fuel _ _ _ _ checked)(source_contract_index target)(source_contract_memory target)
   (admitted_nested_source_context target)ReturnExit[]
   (decoded_body(decoded_function_region(nested_source_kernel _ _ _ _ site)))(argument_environment arguments)
   (listed_memory(input_caller input))=Returned([],final) /\
 admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(admitted_nested_source_context target))(listed_memory(input_caller input))
   (admitted_nested_initial_facts _ _ _ _ checked)(argument_environment arguments) /\
 check_entry_environment(source_contract_index target)
   (map fst(decoded_function_parameters(nested_source_kernel _ _ _ _ site)))
   (map snd(decoded_function_parameters(nested_source_kernel _ _ _ _ site)))(argument_environment arguments)=true.
Proof.
 intros target source selector schema bound checked site input[values[entries[Input[Contract Globals]]]].
 subst input;cbn[input_values input_caller].
 pose proof(admitted_nested_selected_kernel _ _ _ _ _ checked site)as Kernel.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)
   (map snd(decoded_function_parameters(admitted_nested_source_kernel _ _ _ _ checked)))schema values entries)in Contract.
 assert(Length:List.length(decoded_function_parameters(admitted_nested_source_kernel _ _ _ _ checked))=List.length values).
 { destruct Contract as[Types _];pose proof(Forall2_length Types)as Length;rewrite length_map in Length;exact Length. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _ checked))
   as[Attributes[Unique[Serial[Identity[Ids[Types[Target[Function[Launch Rest]]]]]]]]].
 pose proof(serial_execution_context_checked _ Launch)as Context.
 destruct(source_execution_total _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _ checked))
   _ _ _ _ Contract Attached Context)as[final[Execution Initialized]].
 exists arguments,final;split;[rewrite <-Kernel;exact Attached|].
 split;[rewrite <-Kernel;exact Execution|]. split.
 - eapply generated_argument_environment;[exact Contract|exact Attached|apply source_facts_generated].
 - rewrite <-Kernel;eapply contract_entry_environment_checked;[exact Contract|exact Unique|exact Attached].
Qed.

Definition nested_source_literal_controlsb {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in
 let prefix:=rectangular_prefix description in
 forallb pure_prefix_instruction prefix&&
 prefix_has_index_constant prefix(rectangular_lower description)0&&
 prefix_has_index_constant prefix(rectangular_step description)1&&
 prefix_has_index_constant prefix(nested_dot_lower _ _ _ _ site)0&&
 prefix_has_index_constant prefix(nested_dot_step _ _ _ _ site)1.
Definition nested_source_origin_controlsb {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)
 facts rows columns count:=
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in let prefix:=rectangular_prefix description in
 original_index_originb iw facts prefix(rectangular_rows description)rows&&
 original_index_originb iw facts prefix(rectangular_columns(rectangular_row description))columns&&
 original_index_originb iw facts prefix(nested_dot_upper _ _ _ _ site)count&&
 (original_index_upper count-1<?scalar_half iw Index)&&
 (0<?original_index_lower columns)&&
 ((original_index_upper rows-1)*(original_index_upper columns-1)<?scalar_half iw Index).
Definition nested_source_output_parameterb {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)position extent:=
 match nth_error(decoded_function_parameters(nested_source_kernel _ _ _ _ site))position with
 | Some(id,ty)=>Nat.eqb id(nested_dot_output_view _ _ _ _ site)&&
     runtime_type_eqb ty(FloatingMemrefType Binary16(rank_one_constraints Store16 extent))
 | None=>false end.
Record checked_admitted_nested_controls target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound):={
 admitted_source_rows:original_index_origin;
 admitted_source_columns:original_index_origin;
 admitted_source_count:original_index_origin;
 admitted_source_output_position:nat;
 admitted_source_output_extent:Z;
 admitted_source_literals_checked:nested_source_literal_controlsb site=true;
 admitted_source_origins_checked:nested_source_origin_controlsb site(admitted_nested_initial_facts _ _ _ _ checked)
   admitted_source_rows admitted_source_columns admitted_source_count=true;
 admitted_source_output_checked:nested_source_output_parameterb site admitted_source_output_position admitted_source_output_extent=true
}.

Theorem nested_source_parameter_checked:forall source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound)position extent,
 nested_source_output_parameterb site position extent=true ->
 nth_error(decoded_function_parameters(nested_source_kernel _ _ _ _ site))position=
   Some(nested_dot_output_view _ _ _ _ site,FloatingMemrefType Binary16(rank_one_constraints Store16 extent)).
Proof.
 intros source iw selector bound site position extent Checked;unfold nested_source_output_parameterb in Checked.
 destruct(nth_error _ _)as[[id ty]|]eqn:Eparameter;[|discriminate].
 apply andb_true_iff in Checked as[Id TypeChecked];apply Nat.eqb_eq in Id;apply runtime_type_eqb_spec in TypeChecked;subst;reflexivity.
Qed.
Theorem entry_environment_parameter:forall parameters iw env position id ty,
 check_entry_environment iw(map fst parameters)(map snd parameters)env=true ->nth_error parameters position=Some(id,ty)->
 exists value,env id=Some value /\runtime_binding_check iw ty value=true.
Proof.
 induction parameters as[|[head typ]rest IH].
 - intros iw env position id ty Checked ParameterChecked;destruct position;discriminate.
 - intros iw env position id ty Checked ParameterChecked.
   cbn in Checked.
   destruct(env head)as[value|]eqn:Binding;[|discriminate].
   apply andb_true_iff in Checked as[TypeChecked Following].
   destruct position;cbn[nth_error]in ParameterChecked.
   + inversion ParameterChecked;subst;exists value;auto.
   + eapply IH;[exact Following|exact ParameterChecked].
Qed.
Theorem entry_environment_half_identity_view:forall parameters iw env position id extent,
 check_entry_environment iw(map fst parameters)(map snd parameters)env=true ->
 nth_error parameters position=Some(id,FloatingMemrefType Binary16(rank_one_constraints Store16 extent))->
 exists view,env id=Some(FloatingMemrefBinding Binary16 view) /\
 view_element view=Store16 /\view_space view=GlobalSpace /\view_offset view=0 /\view_extents view=[extent] /\view_strides view=[1].
Proof.
 intros parameters iw env position id extent Checked ParameterChecked.
 destruct(entry_environment_parameter _ _ _ _ _ _ Checked ParameterChecked)as[value[Binding Typed]].
 destruct value as[scalar|descriptor|floating|actual view];try discriminate.
 apply runtime_floating_memref_binding_spec in Typed as[Format[View Cast]];subst actual.
 destruct(memref_cast_type_guarantee _ _ _ _ Cast)as[Same[Shape[Element[Space[Offset[Extents[Strides Identity]]]]]]].
 cbn[rank_one_constraints constraint_element constraint_space constraint_offset constraint_extents constraint_strides known_dimension]
   in Element,Space,Offset,Extents,Strides.
 apply known_dimensions_single in Extents,Strides.
 exists view;repeat split;assumption.
Qed.

Theorem nested_source_literal_controls_sound:forall source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound),
 nested_source_literal_controlsb site=true ->
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in let prefix:=rectangular_prefix description in
 forallb pure_prefix_instruction prefix=true /\prefix_has_index_constant prefix(rectangular_lower description)0=true /\
 prefix_has_index_constant prefix(rectangular_step description)1=true /\prefix_has_index_constant prefix(nested_dot_lower _ _ _ _ site)0=true /\
 prefix_has_index_constant prefix(nested_dot_step _ _ _ _ site)1=true.
Proof. intros;unfold nested_source_literal_controlsb in H;cbn zeta;repeat rewrite andb_true_iff in H;tauto. Qed.
Theorem nested_source_origin_controls_sound:forall source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound)facts rows columns count,
 nested_source_origin_controlsb site facts rows columns count=true ->
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in let prefix:=rectangular_prefix description in
 original_index_originb iw facts prefix(rectangular_rows description)rows=true /\
 original_index_originb iw facts prefix(rectangular_columns(rectangular_row description))columns=true /\
 original_index_originb iw facts prefix(nested_dot_upper _ _ _ _ site)count=true /\
 original_index_upper count-1<scalar_half iw Index /\0<original_index_lower columns /\
 (original_index_upper rows-1)*(original_index_upper columns-1)<scalar_half iw Index.
Proof.
 intros;unfold nested_source_origin_controlsb in H;cbn zeta;repeat rewrite andb_true_iff in H.
 repeat rewrite Z.leb_le in H;repeat rewrite Z.ltb_lt in H;tauto.
Qed.
Theorem actual_source_zero_unit_constants:forall prefix fuel iw cfg context initial memory remaining first state lower step,
 forallb pure_prefix_instruction prefix=true ->prefix_has_index_constant prefix lower 0=true ->prefix_has_index_constant prefix step 1=true ->
 eval_instruction_prefix fuel iw cfg context prefix initial memory=Returned(remaining,(first,state))->
 first lower=Some(ScalarBinding(Bits Index 0)) /\first step=Some(ScalarBinding(Bits Index 1)).
Proof.
 intros;pose proof(checked_actual_source_index_constant _ _ _ _ _ _ _ _ _ _ _ _ H H0 H2)as Lower.
 pose proof(checked_actual_source_index_constant _ _ _ _ _ _ _ _ _ _ _ _ H H1 H2)as Step.
 destruct(zero_unit_index_bits iw)as[Zero Unit];rewrite Zero in Lower;rewrite Unit in Step;auto.
Qed.
Theorem actual_source_zero_unit_bounds:forall iw env lower upper step value,
 env lower=Some(ScalarBinding(Bits Index 0))->env upper=Some(ScalarBinding(Bits Index value))->
 env step=Some(ScalarBinding(Bits Index 1))->0<=value<scalar_half iw Index ->
 original_half_dot_source_bounds iw env lower upper step=Returned(0,value).
Proof.
 intros;destruct(original_zero_unit_bounds _ _ _ _ _ _ H H0 H1 H2)as[Arguments Typed].
 unfold original_half_dot_source_bounds;rewrite Arguments;cbn[bind_execution];rewrite Typed;cbn.
 rewrite(signed_nonnegative_index iw value H2);destruct iw;reflexivity.
Qed.

Theorem actual_nested_source_controls:forall source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound)
 cfg context facts rows_origin columns_origin count_origin fuel initial memory remaining first state,
 nested_source_literal_controlsb site=true ->nested_source_origin_controlsb site facts rows_origin columns_origin count_origin=true ->
 admission_environment_models iw cfg(execution_access_context context)memory facts initial ->
 eval_instruction_prefix fuel iw cfg context(rectangular_prefix(serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)))
   initial memory=Returned(remaining,(first,state))->
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in
 exists rows columns count,
 state=memory /\0<=rows /\0<columns /\0<=count<scalar_half iw Index /\0<=rows*columns<scalar_half iw Index /\
 first(rectangular_lower description)=Some(ScalarBinding(Bits Index 0)) /\
 first(rectangular_step description)=Some(ScalarBinding(Bits Index 1)) /\
 first(nested_dot_lower _ _ _ _ site)=Some(ScalarBinding(Bits Index 0)) /\
 first(nested_dot_step _ _ _ _ site)=Some(ScalarBinding(Bits Index 1)) /\
 first(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index count)) /\
 first(nested_dot_seed _ _ _ _ site)=Some source_half_dot_zero /\
 original_half_dot_source_bounds iw first(rectangular_lower description)(rectangular_rows description)(rectangular_step description)=Returned(0,rows) /\
 original_half_dot_source_bounds iw first(rectangular_lower description)(rectangular_columns(rectangular_row description))(rectangular_step description)=Returned(0,columns) /\
 original_half_dot_source_bounds iw first(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)=Returned(0,count).
Proof.
 intros source iw selector bound site cfg context facts rows_origin columns_origin count_origin fuel initial memory remaining first state Literals Origins Models Prefix description.
 destruct(nested_source_literal_controls_sound _ _ _ _ site Literals)as[Pure[Lower[Step[DotLower DotStep]]]].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _ Origins)as[Rows[Columns[Count[CountLimit[ColumnPositive Capacity]]]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure Rows Prefix)as[rows[RowBinding[RowHead RowRange]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure Columns Prefix)as[columns[ColumnBinding[ColumnHead ColumnRange]]].
 destruct(actual_original_index_origin _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pure Count Prefix)as[count[CountBinding[CountHead CountRange]]].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Lower Step Prefix)as[Lo Delta].
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure DotLower DotStep Prefix)as[DotLo DotDelta].
 pose proof(source_half_dot_zero_prefix_provenance _ _ _ _ _ _ _ _ _ _ _ (nested_dot_root_zero _ _ _ _ site)Prefix)as Seed.
 destruct(actual_source_pure_prefix_execution _ _ _ _ _ _ _ _ _ _ Pure Prefix)as[PureRun State].
 exists rows,columns,count;split;[exact State|]. split;[lia|]. split;[lia|]. split;[lia|].
 assert(Space:0<=rows*columns<scalar_half iw Index)by(nia).
 split;[exact Space|]. split;[exact Lo|]. split;[exact Delta|]. split;[exact DotLo|]. split;[exact DotDelta|].
 split;[exact CountBinding|]. split;[exact Seed|].
 split;[eapply actual_source_zero_unit_bounds;eassumption|].
 split;[eapply actual_source_zero_unit_bounds;eassumption|eapply actual_source_zero_unit_bounds;eassumption].
Qed.

Definition admitted_nested_description {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site).
Definition admitted_nested_focus_relation {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)
 cfg context row_fuel first columns entry focus:=
 focused_source_row_entry focus=entry /\
 source_rectangular_row_focus_valid iw cfg context row_fuel first(rectangular_row_induction(admitted_nested_description site))
   (rectangular_setup(rectangular_row(admitted_nested_description site)))(rectangular_lower(admitted_nested_description site))
   (rectangular_columns(rectangular_row(admitted_nested_description site)))(rectangular_step(admitted_nested_description site))
   (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(rectangular_body(rectangular_row(admitted_nested_description site)))columns focus.
Record admitted_nested_source_focus target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)
 (controls:checked_admitted_nested_controls target source selector schema bound checked site)input:={
 ordinary_source_arguments:list kernel_argument;
 ordinary_source_attached:attach_arguments(decoded_function_parameters(nested_source_kernel _ _ _ _ site))(input_values input)=Returned ordinary_source_arguments;
 ordinary_source_final:byte_memory;
 ordinary_source_complete:eval_region_in_context(admitted_nested_source_fuel _ _ _ _ checked)(source_contract_index target)(source_contract_memory target)
   (admitted_nested_source_context target)ReturnExit[](decoded_body(decoded_function_region(nested_source_kernel _ _ _ _ site)))
   (argument_environment ordinary_source_arguments)(listed_memory(input_caller input))=Returned([],ordinary_source_final);
 ordinary_source_rows:Z;ordinary_source_columns:Z;ordinary_source_count:Z;
 ordinary_source_rows_nonnegative:0<=ordinary_source_rows;
 ordinary_source_columns_positive:0<ordinary_source_columns;
 ordinary_source_count_eligible:0<=ordinary_source_count<scalar_half(source_contract_index target)Index;
 ordinary_source_active_headroom:0<=ordinary_source_rows*ordinary_source_columns<scalar_half(source_contract_index target)Index;
 ordinary_source_row_fuel:nat;ordinary_source_root:runtime_environment;
 ordinary_source_prefix:eval_instruction_prefix(admitted_nested_source_fuel _ _ _ _ checked)(source_contract_index target)(source_contract_memory target)
   (admitted_nested_source_context target)(rectangular_prefix(admitted_nested_description site))
   (argument_environment ordinary_source_arguments)(listed_memory(input_caller input))=
   Returned(S ordinary_source_row_fuel,(ordinary_source_root,listed_memory(input_caller input)));
 ordinary_source_row_bounds:original_half_dot_source_bounds(source_contract_index target)ordinary_source_root
   (rectangular_lower(admitted_nested_description site))(rectangular_rows(admitted_nested_description site))(rectangular_step(admitted_nested_description site))=
   Returned(0,ordinary_source_rows);
 ordinary_source_column_bounds:original_half_dot_source_bounds(source_contract_index target)ordinary_source_root
   (rectangular_lower(admitted_nested_description site))(rectangular_columns(rectangular_row(admitted_nested_description site)))(rectangular_step(admitted_nested_description site))=
   Returned(0,ordinary_source_columns);
 ordinary_source_dot_bounds:original_half_dot_source_bounds(source_contract_index target)ordinary_source_root
   (nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)=Returned(0,ordinary_source_count);
 ordinary_source_dot_lower:ordinary_source_root(nested_dot_lower _ _ _ _ site)=Some(ScalarBinding(Bits Index 0));
 ordinary_source_dot_step:ordinary_source_root(nested_dot_step _ _ _ _ site)=Some(ScalarBinding(Bits Index 1));
 ordinary_source_dot_count:ordinary_source_root(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index ordinary_source_count));
 ordinary_source_dot_zero:ordinary_source_root(nested_dot_seed _ _ _ _ site)=Some source_half_dot_zero;
 ordinary_source_view:memref_descriptor;
 ordinary_source_initial_view:argument_environment ordinary_source_arguments(nested_dot_output_view _ _ _ _ site)=
   Some(FloatingMemrefBinding Binary16 ordinary_source_view);
 ordinary_source_root_view:ordinary_source_root(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16 ordinary_source_view);
 ordinary_source_view_layout:view_element ordinary_source_view=Store16 /\view_space ordinary_source_view=GlobalSpace /\
   view_offset ordinary_source_view=0 /\view_extents ordinary_source_view=[admitted_source_output_extent _ _ _ _ _ _ _ controls] /\view_strides ordinary_source_view=[1];
 ordinary_source_entries:list source_loop_entry;
 ordinary_source_foci:list source_rectangular_row_focus;
 ordinary_source_entry_collection:collect_empty_source_loop ordinary_source_row_fuel(source_contract_index target)
   (empty_source_region_body ordinary_source_row_fuel(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
     ordinary_source_root(rectangular_row_induction(admitted_nested_description site))
     (readonly_row_region(rectangular_setup(rectangular_row(admitted_nested_description site)))(rectangular_lower(admitted_nested_description site))
       (rectangular_columns(rectangular_row(admitted_nested_description site)))(rectangular_step(admitted_nested_description site))
       (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(rectangular_body(rectangular_row(admitted_nested_description site)))))
   0 ordinary_source_rows(listed_memory(input_caller input))=Returned(ordinary_source_entries,ordinary_source_final);
 ordinary_source_reached_foci:Forall2(admitted_nested_focus_relation site(source_contract_memory target)(admitted_nested_source_context target)
   ordinary_source_row_fuel ordinary_source_root ordinary_source_columns)ordinary_source_entries ordinary_source_foci;
 ordinary_source_complete_coordinates:source_rectangular_coordinates ordinary_source_foci=
   source_rectangular_active_coordinates ordinary_source_rows ordinary_source_columns
}.

Theorem admitted_nested_source_focus_complete:forall target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)
 (controls:checked_admitted_nested_controls target source selector schema bound checked site)input,
 serial_source_contract _ _ _ _ checked input ->exists focus:admitted_nested_source_focus target source selector schema bound checked site controls input,True.
Proof.
 intros target source selector schema bound checked site controls input Caller.
 destruct(admitted_nested_original_complete _ _ _ _ _ checked site input Caller)as[arguments[final[Attached[Complete[Models Typed]]]]].
 pose proof(nested_source_parameter_checked _ _ _ _ site _ _(admitted_source_output_checked _ _ _ _ _ _ _ controls))as ParameterChecked.
 destruct(entry_environment_half_identity_view _ _ _ _ _ _ Typed ParameterChecked)as[view[View Layout]].
 pose proof Complete as Source.
 rewrite(checked_serial_output_fold_canonical_shape _ _(nested_source_rectangular _ _ _ _ site))in Source.
 unfold iteration_prefix_region in Source.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[remaining[first[state[Prefix Tail]]]].
 destruct(actual_nested_source_controls _ _ _ _ site _ _ _ _ _ _ _ _ _ _ _ _
   (admitted_source_literals_checked _ _ _ _ _ _ _ controls)(admitted_source_origins_checked _ _ _ _ _ _ _ controls)Models Prefix)
   as[rows[columns[count[State[Rows[Columns[Count[Headroom[Lower[Step[DotLower[DotStep[DotCount[DotZero[RowBounds[ColumnBounds DotBounds]]]]]]]]]]]]]]]].
 subst state.
 assert(Controls:forall rest local state,
   eval_instruction_prefix(admitted_nested_source_fuel _ _ _ _ checked)(source_contract_index target)(source_contract_memory target)
     (admitted_nested_source_context target)(rectangular_prefix(admitted_nested_description site))(argument_environment arguments)
     (listed_memory(input_caller input))=Returned(rest,(local,state))->
   original_half_dot_source_bounds(source_contract_index target)local(rectangular_lower(admitted_nested_description site))
     (rectangular_rows(admitted_nested_description site))(rectangular_step(admitted_nested_description site))=Returned(0,rows) /\
   original_half_dot_source_bounds(source_contract_index target)local(rectangular_lower(admitted_nested_description site))
     (rectangular_columns(rectangular_row(admitted_nested_description site)))(rectangular_step(admitted_nested_description site))=Returned(0,columns)).
 { intros rest local state Other;unfold admitted_nested_description in Other;rewrite Prefix in Other;inversion Other;subst;auto. }
 destruct(checked_serial_source_focus_complete _ _(nested_source_rectangular _ _ _ _ site)_ _ _ _ _ _ _ _ _ _ Controls Complete)
   as[Values[row_fuel[root[memory[entries[foci[RootPrefix[Collected[Reached Coordinates]]]]]]]]].
 change(eval_instruction_prefix(admitted_nested_source_fuel _ _ _ _ checked)(source_contract_index target)(source_contract_memory target)
   (admitted_nested_source_context target)(rectangular_prefix(admitted_nested_description site))(argument_environment arguments)
   (listed_memory(input_caller input))=Returned(S row_fuel,(root,memory)))in RootPrefix.
 unfold admitted_nested_description in RootPrefix;rewrite Prefix in RootPrefix;inversion RootPrefix;subst remaining root memory.
 assert(RootView:first(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16 view)).
 { eapply instruction_prefix_preserves_existing;[exact Prefix|exact View]. }
 exists{|ordinary_source_arguments:=arguments;ordinary_source_attached:=Attached;
   ordinary_source_final:=final;ordinary_source_complete:=Complete;
   ordinary_source_rows:=rows;ordinary_source_columns:=columns;ordinary_source_count:=count;
   ordinary_source_rows_nonnegative:=Rows;ordinary_source_columns_positive:=Columns;ordinary_source_count_eligible:=Count;
   ordinary_source_active_headroom:=Headroom;ordinary_source_row_fuel:=row_fuel;ordinary_source_root:=first;
   ordinary_source_prefix:=Prefix;ordinary_source_row_bounds:=RowBounds;ordinary_source_column_bounds:=ColumnBounds;
   ordinary_source_dot_bounds:=DotBounds;ordinary_source_dot_lower:=DotLower;ordinary_source_dot_step:=DotStep;
   ordinary_source_dot_count:=DotCount;ordinary_source_dot_zero:=DotZero;ordinary_source_view:=view;
   ordinary_source_initial_view:=View;ordinary_source_root_view:=RootView;ordinary_source_view_layout:=Layout;
   ordinary_source_entries:=entries;ordinary_source_foci:=foci;ordinary_source_entry_collection:=Collected;
   ordinary_source_reached_foci:=Reached;ordinary_source_complete_coordinates:=Coordinates|};exact I.
Qed.

Definition certify_admitted_nested_controls target source selector schema bound
 (checked:checked_serial_source target source selector schema)
 (site:checked_nested_original_half_dot_site source(source_contract_index target)selector bound)
 (rows columns count:original_index_origin)(position:nat)(extent:Z):option(checked_admitted_nested_controls target source selector schema bound checked site).
Proof.
 destruct(nested_source_literal_controlsb site)eqn:Literals;[|exact None].
 destruct(nested_source_origin_controlsb site(admitted_nested_initial_facts _ _ _ _ checked)rows columns count)eqn:Origins;[|exact None].
 destruct(nested_source_output_parameterb site position extent)eqn:Output;[|exact None].
 exact(Some{|admitted_source_rows:=rows;admitted_source_columns:=columns;admitted_source_count:=count;
   admitted_source_output_position:=position;admitted_source_output_extent:=extent;
   admitted_source_literals_checked:=Literals;admitted_source_origins_checked:=Origins;admitted_source_output_checked:=Output|}).
Defined.

Arguments ordinary_source_arguments {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_attached {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_final {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_complete {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_rows {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_columns {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_count {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_rows_nonnegative {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_columns_positive {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_count_eligible {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_active_headroom {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_row_fuel {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_root {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_prefix {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_row_bounds {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_column_bounds {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_dot_bounds {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_dot_lower {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_dot_step {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_dot_count {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_dot_zero {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_view {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_initial_view {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_root_view {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_view_layout {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_entries {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_foci {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_entry_collection {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_reached_foci {target source selector schema bound checked site controls input} _.
Arguments ordinary_source_complete_coordinates {target source selector schema bound checked site controls input} _.

Definition admitted_nested_active_slots {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input):=
 rectangular_source_slots Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_rows focus)(ordinary_source_columns focus).
Theorem admitted_nested_active_slots_complete:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)slot,
 In slot(admitted_nested_active_slots focus)<->
 In slot(contiguous_source_slots Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_rows focus*ordinary_source_columns focus)).
Proof.
 intros;apply source_rectangular_slots_complete;[exact(ordinary_source_rows_nonnegative focus)|exact(ordinary_source_columns_positive focus)].
Qed.
Theorem admitted_nested_active_slots_unique:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),NoDup(admitted_nested_active_slots focus).
Proof.
 intros;apply source_rectangular_slots_unique;[exact(ordinary_source_rows_nonnegative focus)|exact(ordinary_source_columns_positive focus)].
Qed.
Theorem admitted_nested_active_slot_reached:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)slot,
 In slot(admitted_nested_active_slots focus)->exists row column local,
 In row(ordinary_source_foci focus) /\In column(focused_source_column_entries row) /\
 0<=source_entry_index(focused_source_row_entry row)<ordinary_source_rows focus /\
 0<=source_entry_index column<ordinary_source_columns focus /\
 slot=rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)
   (source_entry_index(focused_source_row_entry row),source_entry_index column) /\
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local /\
 eval_region_in_context(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   YieldExit[](rectangular_body(rectangular_row(admitted_nested_description site)))local(source_entry_before column)=Returned([],source_entry_after column).
Proof.
 intros target source selector schema bound checked site controls input focus slot Member.
 apply admitted_nested_active_slots_complete in Member.
 eapply(original_source_slot_has_reached_body(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (ordinary_source_row_fuel focus)(ordinary_source_root focus)(rectangular_row_induction(admitted_nested_description site))
   (rectangular_setup(rectangular_row(admitted_nested_description site)))(rectangular_lower(admitted_nested_description site))
   (rectangular_columns(rectangular_row(admitted_nested_description site)))(rectangular_step(admitted_nested_description site))
   (rectangular_column_induction(rectangular_row(admitted_nested_description site)))(rectangular_body(rectangular_row(admitted_nested_description site)))
   (ordinary_source_rows focus)(ordinary_source_columns focus)(ordinary_source_entries focus)(ordinary_source_foci focus)
   (view_allocation(ordinary_source_view focus))slot).
 - exact(ordinary_source_rows_nonnegative focus).
 - exact(ordinary_source_columns_positive focus).
 - exact(ordinary_source_reached_foci focus).
 - exact(ordinary_source_complete_coordinates focus).
 - exact Member.
Qed.

Theorem admitted_nested_reached_dot:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->exists local,
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local /\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 focused_dot_upper frame=ordinary_source_count focus /\
 0<=focused_dot_upper frame<scalar_half(source_contract_index target)Index /\
 local(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16(ordinary_source_view focus)).
Proof.
 intros target source selector schema bound checked site controls input focus row column Row Column.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 destruct(nested_original_output_dot_focus _ _ _ _ site _ _ _ _ _ _ _ Valid Column
   (ordinary_source_dot_lower focus)(ordinary_source_dot_step focus)(ordinary_source_dot_zero focus))as[local[Binding[frame Complete]]].
 assert(LocalLower:local(nested_dot_lower _ _ _ _ site)=Some(ScalarBinding(Bits Index 0))).
 { eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Binding|exact(ordinary_source_dot_lower focus)]. }
 assert(LocalStep:local(nested_dot_step _ _ _ _ site)=Some(ScalarBinding(Bits Index 1))).
 { eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Binding|exact(ordinary_source_dot_step focus)]. }
 assert(LocalCount:local(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(ordinary_source_count focus)))).
 { eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Binding|exact(ordinary_source_dot_count focus)]. }
 assert(LocalView:local(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16(ordinary_source_view focus))).
 { eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Binding|exact(ordinary_source_root_view focus)]. }
 assert(ParentLower:focused_dot_parent frame(nested_dot_lower _ _ _ _ site)=Some(ScalarBinding(Bits Index 0))).
 { eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|exact LocalLower]. }
 assert(ParentStep:focused_dot_parent frame(nested_dot_step _ _ _ _ site)=Some(ScalarBinding(Bits Index 1))).
 { eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|exact LocalStep]. }
 assert(ParentCount:focused_dot_parent frame(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(ordinary_source_count focus)))).
 { eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|exact LocalCount]. }
 pose proof(ordinary_source_count_eligible focus)as CountRange.
 pose proof(actual_source_zero_unit_bounds(source_contract_index target)_ _ _ _ _ ParentLower ParentCount ParentStep ltac:(lia))as ActualCount.
 pose proof(focused_dot_bounds frame)as Bounds;rewrite ActualCount in Bounds;inversion Bounds as[Count].
 exists local;split;[exact Binding|]. exists frame;split;[symmetry;exact Count|]. split;[rewrite <-Count;exact CountRange|exact LocalView].
Qed.
