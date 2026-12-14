(** * Actual nested original half-dot output focus.
    A static site fixes the immutable normalized source and its decoded output
    body. Its dynamic frame is constructed from an actual reached body; it has
    no caller-provided term list, norm, trace, or arithmetic result premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes
 FloatingOps FloatingCompute NormalizedStructured NormalizedDeclarations RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref AccessEvents NormalizedInvocation RuntimeTypedEvents.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame readonly.ReadonlyRegion halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Theorem successful_source_region_head:forall iw cfg context fuel expected types instruction following env memory values final,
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
Theorem successful_unit_source_for_bounds:forall iw cfg context fuel parent memory lower_id upper_id step_id induction args initial results types body local final,
 parent lower_id=Some(ScalarBinding(Bits Index 0))->parent step_id=Some(ScalarBinding(Bits Index 1))->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction args initial results types body)parent memory=Returned(local,final)->
 exists upper,original_half_dot_source_bounds iw parent lower_id upper_id step_id=Returned(0,upper).
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction args initial results types body local final Lo Delta Loop.
 unfold eval_instruction_in_context in Loop.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Loop;try discriminate.
 unfold lookup_scalar in Loop;rewrite Lo,Delta in Loop;cbn[bind_execution]in Loop.
 destruct(parent upper_id)as[bhi|]eqn:Hi;[destruct bhi as[hi| | |];try discriminate|discriminate].
 cbn[bind_execution]in Loop.
 destruct(lookup_bindings parent initial)as[carried|reason| |reason|reason];cbn[bind_execution]in Loop;try discriminate.
 destruct(Nat.eqb(List.length args)(List.length types)&&Nat.eqb(List.length results)(List.length types));[|discriminate].
 unfold eval_runtime_for,eval_typed_for in Loop.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index 0;hi;Bits Index 1])eqn:Typed;
 cbn[andb bind_instruction_results bind_execution]in Loop;try discriminate.
 destruct(runtime_arguments_check iw types carried);cbn[andb bind_instruction_results bind_execution]in Loop;try discriminate.
 destruct hi as[ty raw|ty];cbn[bind_instruction_results bind_execution]in Loop;try discriminate.
 destruct ty;cbn[scalar_arguments_check scalar_type_eqb value_type]in Typed;
 try(rewrite Bool.andb_false_r in Typed;discriminate).
 change(scalar_arguments_check iw[Index;Index;Index][Bits Index 0;Bits Index raw;Bits Index 1]=true)in Typed.
 exists(signed_bits iw Index raw);unfold original_half_dot_source_bounds;cbn[lookup_scalars];rewrite Lo,Hi,Delta;cbn[bind_execution].
 rewrite Typed;destruct iw;reflexivity.
Qed.

Record checked_nested_original_half_dot_site original iw selector bound := {
 nested_source_module:decoded_module;
 nested_source_kernel:decoded_function;
 nested_source_decoded:decode_normalized_module iw original=Some nested_source_module;
 nested_source_selected:select_decoded_kernel nested_source_module selector=Some nested_source_kernel;
 nested_source_rectangular:checked_serial_output_fold_form bound(decoded_body(decoded_function_region nested_source_kernel));
 nested_dot_prefix:list structured_instruction;
 nested_dot_lower:nat;nested_dot_upper:nat;nested_dot_step:nat;nested_dot_induction:nat;
 nested_dot_carry:nat;nested_dot_seed:nat;nested_dot_result:nat;
 nested_dot_body:structured_region;nested_dot_form:half_dot_form;
 nested_dot_described:describe_half_dot_body nested_dot_carry nested_dot_body=Some nested_dot_form;
 nested_dot_left_independent:half_dot_left(half_dot_suffix nested_dot_form)<>nested_dot_carry;
 nested_dot_right_independent:half_dot_right(half_dot_suffix nested_dot_form)<>nested_dot_carry;
 nested_dot_truncated:nat;nested_dot_postfix:list structured_instruction;
 nested_dot_output_view:nat;nested_dot_output_indices:list nat;
 nested_dot_prefix_readonly:forallb readonly_primitiveb nested_dot_prefix=true;
 nested_dot_postfix_readonly:forallb readonly_primitiveb nested_dot_postfix=true;
 nested_dot_root_zero:In(FloatingInstruction nested_dot_seed(FloatConstant Binary32 0)[])
   (rectangular_prefix(serial_output_fold_data _ _ nested_source_rectangular));
 nested_dot_output_shape:rectangular_body(rectangular_row(serial_output_fold_data _ _ nested_source_rectangular))=
   fold_right RegionDo
     (RegionDo(ForInstruction nested_dot_lower nested_dot_upper nested_dot_step nested_dot_induction
       [nested_dot_carry][nested_dot_seed][nested_dot_result][FloatingType Binary32]nested_dot_body)
       (RegionDo(FloatingInstruction nested_dot_truncated(FloatTruncate NearestEven)[nested_dot_result])
         (fold_right RegionDo(RegionDo(StoreInstruction nested_dot_output_view nested_dot_truncated nested_dot_output_indices)
           (RegionEnd YieldExit[]))nested_dot_postfix)))nested_dot_prefix
}.
Arguments checked_nested_original_half_dot_site original iw selector bound:clear implicits.
Definition nested_original_half_dot_instruction {original iw selector bound}(site:checked_nested_original_half_dot_site original iw selector bound):=
 ForInstruction(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)[nested_dot_carry _ _ _ _ site][nested_dot_seed _ _ _ _ site][nested_dot_result _ _ _ _ site]
 [FloatingType Binary32](nested_dot_body _ _ _ _ site).
Definition nested_original_half_dot_path {original iw selector bound}(site:checked_nested_original_half_dot_site original iw selector bound):=
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in
 [List.length(rectangular_prefix description);List.length(rectangular_setup(rectangular_row description));
 List.length(nested_dot_prefix _ _ _ _ site)].

Record focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body (form:half_dot_form) truncated postfix view_id indices
 fuel first memory final := {
 focused_dot_fuel:nat;focused_dot_parent:runtime_environment;
 focused_dot_prefix_reached:eval_instruction_prefix fuel iw cfg context prefix first memory=
   Returned(S focused_dot_fuel,(focused_dot_parent,memory));
 focused_dot_upper:Z;
 focused_dot_bounds:original_half_dot_source_bounds iw focused_dot_parent lower_id upper_id step_id=Returned(0,focused_dot_upper);
 focused_dot_zero:focused_dot_parent seed_id=Some source_half_dot_zero;
 focused_dot_value:runtime_binding;focused_dot_environment:runtime_environment;
 focused_dot_loop_reached:eval_instruction_in_context iw cfg context focused_dot_fuel(eval_region_in_context focused_dot_fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction[carry][seed_id][result_id][FloatingType Binary32]body)
   focused_dot_parent memory=Returned(focused_dot_environment,memory);
 focused_dot_loop_result:focused_dot_environment result_id=Some focused_dot_value;
 focused_dot_loop_run:run_runtime_for focused_dot_fuel iw[FloatingType Binary32]
   (half_dot_source_loop_body focused_dot_fuel iw cfg context focused_dot_parent induction carry body)
   0 focused_dot_upper 1[source_half_dot_zero]memory=Returned([focused_dot_value],memory);
 focused_dot_store_fuel:nat;focused_dot_store_environment:runtime_environment;
 focused_dot_truncate_postfix:eval_instruction_prefix focused_dot_fuel iw cfg context
   (FloatingInstruction truncated(FloatTruncate NearestEven)[result_id]::postfix)focused_dot_environment memory=
     Returned(S focused_dot_store_fuel,(focused_dot_store_environment,memory));
 focused_dot_store_reached:eval_instruction_in_context iw cfg context focused_dot_store_fuel
   (eval_region_in_context focused_dot_store_fuel iw cfg context)(StoreInstruction view_id truncated indices)
   focused_dot_store_environment memory=Returned(focused_dot_store_environment,final)
}.

Theorem successful_source_store_environment:forall iw cfg context fuel run view value indices env memory local final,
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view value indices)env memory=Returned(local,final)->local=env.
Proof.
 intros iw cfg context fuel run view value indices env memory local final Store.
 unfold eval_instruction_in_context in Store.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 repeat match type of Store with
 | context[bind_execution ?outcome _]=>let Equation:=fresh "Epart" in let Part:=fresh "part" in let Reason:=fresh "reason" in
 destruct outcome as[Part|Reason| |Reason|Reason]eqn:Equation;cbn[bind_execution]in Store;try discriminate end.
 inversion Store;reflexivity.
Qed.

Theorem actual_focused_half_dot_execution:forall iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final,
 describe_half_dot_body carry body=Some form ->
 forallb readonly_primitiveb prefix=true ->forallb readonly_primitiveb postfix=true ->
 first lower_id=Some(ScalarBinding(Bits Index 0))->first step_id=Some(ScalarBinding(Bits Index 1))->first seed_id=Some source_half_dot_zero ->
 eval_region_in_context fuel iw cfg context YieldExit[]
   (fold_right RegionDo
     (RegionDo(ForInstruction lower_id upper_id step_id induction[carry][seed_id][result_id][FloatingType Binary32]body)
       (RegionDo(FloatingInstruction truncated(FloatTruncate NearestEven)[result_id])
         (fold_right RegionDo(RegionDo(StoreInstruction view_id truncated indices)(RegionEnd YieldExit[]))postfix)))prefix)
   first memory=Returned([],final)->
 exists frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final,True.
Proof.
 intros iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final
 Form PrefixRead PostfixRead Lower Step Seed Source.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[remaining[parent[state[Prefix Tail]]]].
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ PrefixRead Prefix)as State;subst state.
 assert(ParentLower:parent lower_id=Some(ScalarBinding(Bits Index 0)))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(ParentStep:parent step_id=Some(ScalarBinding(Bits Index 1)))by(eapply instruction_prefix_preserves_existing;eassumption).
 assert(ParentSeed:parent seed_id=Some source_half_dot_zero)by(eapply instruction_prefix_preserves_existing;eassumption).
 destruct(successful_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail)as[loop_fuel[loop_env[loop_memory[Fuel[Loop Rest]]]]].
 subst remaining.
 destruct(successful_unit_source_for_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ParentLower ParentStep Loop)as[upper Bounds].
 destruct(original_half_dot_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds ParentSeed Loop)as[values[Run Bound]].
 destruct(source_ordered_half_dot_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Form Run)as[samples[result[Values[Unchanged Trace]]]].
 subst values loop_memory.
 assert(Result:loop_env result_id=Some result).
 { cbn[bind_runtime_values]in Bound.
   destruct(bind_fresh parent result_id result)as[bound_env|reason| |reason|reason]eqn:Fresh;
   cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
   inversion Bound;subst bound_env;eapply bind_fresh_lookup;exact Fresh. }
 change(eval_region_in_context loop_fuel iw cfg context YieldExit[]
   (fold_right RegionDo(RegionDo(StoreInstruction view_id truncated indices)(RegionEnd YieldExit[]))
     (FloatingInstruction truncated(FloatTruncate NearestEven)[result_id]::postfix))loop_env memory=Returned([],final))in Rest.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Rest)as[remaining[store_env[store_memory[TruncatePost StoreTail]]]].
 assert(PostRead:forallb readonly_primitiveb(FloatingInstruction truncated(FloatTruncate NearestEven)[result_id]::postfix)=true)
   by(cbn;exact PostfixRead).
 pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ PostRead TruncatePost)as Unchanged;subst store_memory.
 destruct(successful_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreTail)as[store_fuel[last_env[stored[Fuel[Store End]]]]].
 subst remaining;pose proof(successful_source_store_environment _ _ _ _ _ _ _ _ _ _ _ _ Store)as Last;subst last_env.
 assert(Final:stored=final).
 { destruct store_fuel as[|rest];cbn[eval_region_in_context]in End;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in End;try discriminate.
   cbn[exit_eqb lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check bind_execution]in End;
   inversion End;reflexivity. }
 subst stored.
 exists{|focused_dot_fuel:=loop_fuel;focused_dot_parent:=parent;focused_dot_prefix_reached:=Prefix;
   focused_dot_upper:=upper;focused_dot_bounds:=Bounds;focused_dot_zero:=ParentSeed;
   focused_dot_value:=result;focused_dot_environment:=loop_env;focused_dot_loop_reached:=Loop;
   focused_dot_loop_result:=Result;focused_dot_loop_run:=Run;
   focused_dot_store_fuel:=store_fuel;focused_dot_store_environment:=store_env;
   focused_dot_truncate_postfix:=TruncatePost;focused_dot_store_reached:=Store|};exact I.
Qed.

Arguments focused_dot_fuel {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_parent {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_prefix_reached {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_upper {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_bounds {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_zero {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_value {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_environment {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_loop_reached {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_loop_result {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_loop_run {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_store_fuel {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_store_environment {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_truncate_postfix {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.
Arguments focused_dot_store_reached {iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final} _.

Definition produce_focused_half_dot_operand_context iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final
 (frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final):=
 produce_original_half_dot_operand_context form(focused_dot_fuel frame)iw cfg context(focused_dot_parent frame)induction carry 0(focused_dot_upper frame)memory.
Theorem focused_half_dot_actual_source_samples:forall iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final
 (frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final),
 describe_half_dot_body carry body=Some form ->
 half_dot_left(half_dot_suffix form)<>carry ->half_dot_right(half_dot_suffix form)<>carry ->
 exists samples,
 half_dot_fold_trace iw(half_dot_suffix form)source_half_dot_zero samples(focused_dot_value frame) /\
 map fst samples=half_dot_iteration_indices 0(Z.to_nat(focused_dot_upper frame)) /\
 source_half_dot_count samples=Z.to_nat(focused_dot_upper frame) /\
 produce_focused_half_dot_operand_context iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final frame=Returned(Z.to_nat(focused_dot_upper frame),source_half_dot_norm samples,source_half_dot_finiteb samples).
Proof.
 intros iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final frame Form Left Right.
 destruct(original_half_dot_operand_context_from_execution body carry form(focused_dot_fuel frame)(focused_dot_fuel frame)iw cfg context
   (focused_dot_parent frame)induction 0(focused_dot_upper frame)source_half_dot_zero memory[focused_dot_value frame]memory
   Form Left Right(focused_dot_loop_run frame))as[samples[result[Values[_[Trace[Indices[Count Produced]]]]]]].
 inversion Values;subst result;rewrite Z.sub_0_r in Indices,Count,Produced.
 exists samples;repeat split;assumption.
Qed.

Theorem nested_original_source_zero_reached:forall original iw selector bound(site:checked_nested_original_half_dot_site original iw selector bound)
 cfg context fuel initial memory remaining first state,
 eval_instruction_prefix fuel iw cfg context(rectangular_prefix(serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)))
   initial memory=Returned(remaining,(first,state))->
 first(nested_dot_seed _ _ _ _ site)=Some source_half_dot_zero.
Proof.
 intros;eapply source_half_dot_zero_prefix_provenance;[exact(nested_dot_root_zero _ _ _ _ site)|exact H].
Qed.
Theorem nested_original_output_dot_focus:forall original iw selector bound(site:checked_nested_original_half_dot_site original iw selector bound)
 cfg context row_fuel first columns focus column,
 let description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)in
 source_rectangular_row_focus_valid iw cfg context row_fuel first(rectangular_row_induction description)
   (rectangular_setup(rectangular_row description))(rectangular_lower description)(rectangular_columns(rectangular_row description))
   (rectangular_step description)(rectangular_column_induction(rectangular_row description))(rectangular_body(rectangular_row description))columns focus ->
 In column(focused_source_column_entries focus)->
 first(nested_dot_lower _ _ _ _ site)=Some(ScalarBinding(Bits Index 0))->
 first(nested_dot_step _ _ _ _ site)=Some(ScalarBinding(Bits Index 1))->
 first(nested_dot_seed _ _ _ _ site)=Some source_half_dot_zero ->
 exists local,
 bind_runtime_values(focused_source_setup_environment focus)[rectangular_column_induction(rectangular_row description)]
   [ScalarBinding(make_bits iw Index(source_entry_index column))]=Returned local /\
 exists frame:focused_half_dot_execution iw cfg context(nested_dot_prefix _ _ _ _ site)
   (nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)(nested_dot_induction _ _ _ _ site)
   (nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)(nested_dot_body _ _ _ _ site)
   (nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)
   (focused_source_column_fuel focus)local(source_entry_before column)(source_entry_after column),True.
Proof.
 intros original iw selector bound site cfg context row_fuel first columns focus column description Valid Member Lower Step Seed.
 destruct(source_rectangular_focused_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Member)as[local[ColumnBound Source]].
 exists local;split;[exact ColumnBound|].
 change(eval_region_in_context(focused_source_column_fuel focus)iw cfg context YieldExit[]
   (rectangular_body(rectangular_row(serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site))))
   local(source_entry_before column)=Returned([],source_entry_after column))in Source.
 rewrite(nested_dot_output_shape _ _ _ _ site)in Source.
 eapply actual_focused_half_dot_execution.
 - exact(nested_dot_described _ _ _ _ site).
 - exact(nested_dot_prefix_readonly _ _ _ _ site).
 - exact(nested_dot_postfix_readonly _ _ _ _ site).
 - eapply source_rectangular_focus_preserves_existing;[exact Valid|exact ColumnBound|exact Lower].
 - eapply source_rectangular_focus_preserves_existing;[exact Valid|exact ColumnBound|exact Step].
 - eapply source_rectangular_focus_preserves_existing;[exact Valid|exact ColumnBound|exact Seed].
 - exact Source.
Qed.

Theorem actual_source_floating_store_address:forall iw cfg context fuel run view_id value_id indices env memory local final format view,
 env view_id=Some(FloatingMemrefBinding format view)->
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view_id value_id indices)env memory=Returned(local,final)->
 exists arguments raw offset,
 lookup_scalars env indices=Returned arguments /\env value_id=Some(FloatingBinding(FloatBits format raw)) /\
 floating_raw_valid format raw /\resolve_memref_access iw view arguments=Returned offset /\
 eval_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding format view)arguments
   (FloatingBinding(FloatBits format raw))=Returned final.
Proof.
 intros iw cfg context fuel run view_id value_id indices env memory local final format view View Store.
 unfold eval_instruction_in_context in Store.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 unfold lookup_runtime_view in Store;rewrite View in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding env value_id)as[value|reason| |reason|reason]eqn:Lookup;cbn[bind_execution]in Store;try discriminate.
 assert(Value:env value_id=Some value).
 { unfold lookup_binding in Lookup;destruct(env value_id)as[binding|]eqn:E;[destruct binding|];try discriminate;inversion Lookup;reflexivity. }
 destruct(lookup_scalars env indices)as[arguments|reason| |reason|reason]eqn:Arguments;cbn[bind_execution]in Store;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding format view)arguments value)
   as[stored|reason| |reason|reason]eqn:Stored;cbn[bind_execution]in Store;try discriminate.
 inversion Store;subst.
 destruct(traced_runtime_store_exists _ _ _ _ _ _ _ _ Stored)as[event Event].
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Event)as[layout[container[Layout[Container Base]]]].
 cbn[runtime_view_layout]in Layout;inversion Layout;subst layout.
 destruct(runtime_floating_store_defined _ _ _ _ Container)as[raw[Actual[Valid Encoded]]];subst value.
 pose proof(traced_memref_store_result _ _ _ _ _ _ _ _ _ Base)as Plain.
 destruct(memref_store_success _ _ _ _ _ _ _ _ Plain)as[offset[Resolved ByteStore]].
 exists arguments,raw,offset;split;[reflexivity|]. split;[exact Value|].
 split;[exact Valid|]. split;[exact Resolved|exact Stored].
Qed.
Theorem focused_half_dot_store_view_preserved:forall iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final
 (frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final)
 format view,
 first view_id=Some(FloatingMemrefBinding format view)->
 focused_dot_store_environment frame view_id=Some(FloatingMemrefBinding format view).
Proof.
 intros;eapply instruction_prefix_preserves_existing;[exact(focused_dot_truncate_postfix frame)|].
 eapply structured_instruction_preserves_existing;[exact(focused_dot_loop_reached frame)|].
 eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|exact H].
Qed.
Theorem focused_half_dot_actual_output_slot:forall iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final
 (frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final)
 view,
 first view_id=Some(FloatingMemrefBinding Binary16 view)->exists slot arguments raw,
 output_format slot=Binary16 /\output_allocation slot=view_allocation view /\
 resolve_memref_access iw view arguments=Returned(output_offset slot) /\
 lookup_scalars(focused_dot_store_environment frame)indices=Returned arguments /\
 focused_dot_store_environment frame truncated=Some(FloatingBinding(FloatBits Binary16 raw)) /\floating_raw_valid Binary16 raw /\
 eval_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary16 view)arguments
   (FloatingBinding(FloatBits Binary16 raw))=Returned final.
Proof.
 intros iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final frame view View.
 destruct(actual_source_floating_store_address _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (focused_half_dot_store_view_preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame _ _ View)
   (focused_dot_store_reached frame))as[arguments[raw[offset[Arguments[Value[Valid[Resolved Store]]]]]]].
 exists{|output_format:=Binary16;output_allocation:=view_allocation view;output_offset:=offset|},arguments,raw;
 cbn;split;[reflexivity|]. split;[reflexivity|]. split;[exact Resolved|].
 split;[exact Arguments|]. split;[exact Value|]. split;[exact Valid|exact Store].
Qed.
