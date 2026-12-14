(** * Reconstruct reached rectangular output bodies from actual source execution.
    Bounds come from executed original SSA controls. No numerical fact or norm
    is an input to this constructor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame halfdot.HalfDotLoopCoverage halfdot.SerialOutputFoldSourceFocus mapping.NestedRowExecution execution.IterationControl mapping.SerialRectangularForm mapping.SerialOutputFoldForm.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Theorem source_unit_bounds_preserved:forall iw first next lower_id upper_id step_id lower upper,
 (forall id value,first id=Some value ->next id=Some value)->
 original_half_dot_source_bounds iw first lower_id upper_id step_id=Returned(lower,upper)->
 original_half_dot_source_bounds iw next lower_id upper_id step_id=Returned(lower,upper).
Proof.
 intros iw first next lower_id upper_id step_id lower upper Frame Bounds.
 unfold original_half_dot_source_bounds in *;cbn[lookup_scalars]in Bounds|-*.
 destruct(first lower_id)as[blo|]eqn:Lo;[destruct blo as[lo| | |];try discriminate|discriminate].
 destruct(first upper_id)as[bhi|]eqn:Hi;[destruct bhi as[hi| | |];try discriminate|discriminate].
 destruct(first step_id)as[bdelta|]eqn:Delta;[destruct bdelta as[delta| | |];try discriminate|discriminate].
 rewrite(Frame _ _ Lo),(Frame _ _ Hi),(Frame _ _ Delta);exact Bounds.
Qed.
Theorem source_empty_for_instruction_run:forall iw cfg context fuel parent memory lower_id upper_id step_id induction body
 lower upper local final,
 original_half_dot_source_bounds iw parent lower_id upper_id step_id=Returned(lower,upper)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction[][][][]body)parent memory=Returned(local,final)->
 local=parent /\run_runtime_for fuel iw[](empty_source_region_body fuel iw cfg context parent induction body)
   lower upper 1[]memory=Returned([],final).
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction body lower upper local final Bounds Loop.
 unfold original_half_dot_source_bounds in Bounds;cbn[lookup_scalars]in Bounds.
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
 unfold lookup_scalar in Loop;rewrite Lo,Hi,Delta in Loop;cbn[bind_execution lookup_bindings]in Loop.
 unfold eval_runtime_for,eval_typed_for in Loop;rewrite Typed in Loop;cbn[andb runtime_arguments_check]in Loop.
 rewrite Unit in Loop;cbn[Z.ltb]in Loop.
 change(bind_instruction_results parent[]
   (run_runtime_for fuel iw[](empty_source_region_body fuel iw cfg context parent induction body)
     (signed_bits iw Index lob)(signed_bits iw Index hib)1[]memory)=Returned(local,final))in Loop.
 unfold bind_instruction_results in Loop.
 destruct(run_runtime_for fuel iw[](empty_source_region_body fuel iw cfg context parent induction body)
     (signed_bits iw Index lob)(signed_bits iw Index hib)1[]memory)
     as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Loop;try discriminate.
 destruct values as[|value values];[|discriminate].
 cbn[bind_runtime_values bind_execution]in Loop;inversion Loop;subst;auto.
Qed.
Theorem source_empty_for_region_run:forall iw cfg context fuel parent memory lower_id upper_id step_id induction body expected
 lower upper values final,
 original_half_dot_source_bounds iw parent lower_id upper_id step_id=Returned(lower,upper)->
 eval_region_in_context fuel iw cfg context expected[]
   (RegionDo(ForInstruction lower_id upper_id step_id induction[][][][]body)(RegionEnd expected[]))parent memory=
   Returned(values,final)->
 values=[] /\run_runtime_for(Nat.pred fuel)iw[]
   (empty_source_region_body(Nat.pred fuel)iw cfg context parent induction body)lower upper 1[]memory=Returned([],final).
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction body expected lower upper values final Bounds Region.
 destruct fuel as[|fuel];unfold eval_region_in_context in Region;fold eval_region_in_context in Region;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Region;try discriminate.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction[][][][]body)parent memory)
   as[[local state]|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Region;try discriminate.
 destruct(source_empty_for_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds Loop)as[Local Run];subst local.
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Region;rewrite Context in Region;cbn[bind_execution]in Region;try discriminate.
 destruct expected;cbn[exit_eqb check_runtime_region_result check_typed_region_result lookup_bindings bind_execution runtime_arguments_check]in Region;
 inversion Region;subst values state;split;try reflexivity;exact Run.
Qed.

Record source_rectangular_row_focus:= {
 focused_source_row_entry:source_loop_entry;
 focused_source_row_environment:runtime_environment;
 focused_source_setup_environment:runtime_environment;
 focused_source_setup_memory:byte_memory;
 focused_source_column_fuel:nat;
 focused_source_column_entries:list source_loop_entry
}.
Definition source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns
 (focus:source_rectangular_row_focus):Prop:=
 let entry:=focused_source_row_entry focus in
 bind_runtime_values first[row_induction][ScalarBinding(make_bits iw Index(source_entry_index entry))]=
   Returned(focused_source_row_environment focus) /\
 eval_instruction_prefix row_fuel iw cfg context instructions(focused_source_row_environment focus)(source_entry_before entry)=
   Returned(S(focused_source_column_fuel focus),(focused_source_setup_environment focus,focused_source_setup_memory focus)) /\
 original_half_dot_source_bounds iw(focused_source_setup_environment focus)lower_id upper_id step_id=Returned(0,columns) /\
 collect_empty_source_loop(focused_source_column_fuel focus)iw
   (empty_source_region_body(focused_source_column_fuel focus)iw cfg context(focused_source_setup_environment focus)column_induction body)
   0 columns(focused_source_setup_memory focus)=Returned(focused_source_column_entries focus,source_entry_after entry).
Theorem actual_source_rectangular_row_focus:forall iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns
 lower upper memory entries final entry,
 original_half_dot_source_bounds iw first lower_id upper_id step_id=Returned(0,columns)->
 empty_source_loop_trace iw(empty_source_region_body row_fuel iw cfg context first row_induction
   (readonly_row_region instructions lower_id upper_id step_id column_induction body))lower upper memory entries final ->
 In entry entries ->exists focus,
 focused_source_row_entry focus=entry /\
 source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus.
Proof.
 intros iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns
 lower upper memory entries final entry Bounds Trace Member.
 destruct(empty_source_region_entry_focus _ _ _ _ _ _ _ _ _ _ _ _ _ Trace Member)as[row_env[RowBound RowRun]].
 unfold readonly_row_region in RowRun.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ RowRun)as[remaining[setup_env[setup_memory[Setup Inner]]]].
 assert(SetupBounds:original_half_dot_source_bounds iw setup_env lower_id upper_id step_id=Returned(0,columns)).
 { eapply source_unit_bounds_preserved;[|exact Bounds].
   intros id value Known;eapply instruction_prefix_preserves_existing;[exact Setup|].
   eapply bind_runtime_values_preserves_existing;[exact RowBound|exact Known]. }
 destruct(source_empty_for_region_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SetupBounds Inner)as[Values Run].
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Run)as[_[columns_entries Collected]].
 destruct remaining as[|column_fuel].
 - cbn[eval_region_in_context]in Inner.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];discriminate.
 - exists{|focused_source_row_entry:=entry;focused_source_row_environment:=row_env;
     focused_source_setup_environment:=setup_env;focused_source_setup_memory:=setup_memory;
     focused_source_column_fuel:=column_fuel;focused_source_column_entries:=columns_entries|};split;[reflexivity|].
   unfold source_rectangular_row_focus_valid;cbn;repeat split;assumption.
Qed.

Theorem finite_source_witnesses:forall A B(R:A->B->Prop)values,
 (forall value,In value values ->exists witness,R value witness)->
 exists witnesses,Forall2 R values witnesses.
Proof.
 intros A B R values;induction values as[|value following IH];intros Witness;
 [exists[];constructor|].
 destruct(Witness value(or_introl eq_refl))as[head Head].
 destruct(IH ltac:(intros;apply Witness;right;assumption))as[tail Tail].
 exists(head::tail);constructor;assumption.
Qed.
Definition source_rectangular_coordinates(foci:list source_rectangular_row_focus):list(Z*Z):=
 flat_map(fun focus=>map(fun column=>(source_entry_index(focused_source_row_entry focus),source_entry_index column))
   (focused_source_column_entries focus))foci.
Definition source_rectangular_active_coordinates rows columns:=
 flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat columns)))
   (half_dot_iteration_indices 0(Z.to_nat rows)).
Theorem source_rectangular_focus_coordinates:forall iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id
 column_induction body columns entries foci,
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus)
   entries foci ->
 source_rectangular_coordinates foci=
 flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat columns)))(map source_entry_index entries).
Proof.
 intros iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns entries foci Correspondence.
 induction Correspondence;[reflexivity|].
 destruct H as[Entry[_[_[_ Collected]]]].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[_[_ Indices]].
 change(List.app(map(fun column=>(source_entry_index(focused_source_row_entry y),source_entry_index column))
   (focused_source_column_entries y))(source_rectangular_coordinates l')=
   List.app(map(fun column=>(source_entry_index x,column))(half_dot_iteration_indices 0(Z.to_nat columns)))
   (flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat columns)))(map source_entry_index l))).
 rewrite IHCorrespondence.
 rewrite Z.sub_0_r in Indices. rewrite <-map_map,Indices,Entry;reflexivity.
Qed.
Theorem actual_source_rectangular_focus_complete:forall iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body
 rows columns memory values final,
 original_half_dot_source_bounds iw first lower_id upper_id step_id=Returned(0,columns)->
 run_runtime_for row_fuel iw[]
   (empty_source_region_body row_fuel iw cfg context first row_induction
     (readonly_row_region instructions lower_id upper_id step_id column_induction body))0 rows 1[]memory=Returned(values,final)->
 values=[] /\exists entries foci,
 collect_empty_source_loop row_fuel iw
   (empty_source_region_body row_fuel iw cfg context first row_induction
     (readonly_row_region instructions lower_id upper_id step_id column_induction body))0 rows memory=Returned(entries,final) /\
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus)
   entries foci /\
 source_rectangular_coordinates foci=source_rectangular_active_coordinates rows columns.
Proof.
 intros iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body rows columns memory values final Bounds Run.
 destruct(collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Run)as[Values[entries Collected]];split;[exact Values|].
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[_[Trace Indices]].
 destruct(finite_source_witnesses source_loop_entry source_rectangular_row_focus
   (fun entry focus=>focused_source_row_entry focus=entry /\
    source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus)
   entries ltac:(intros entry Member;eapply actual_source_rectangular_row_focus;[exact Bounds|exact Trace|exact Member]))as[foci Foci].
 exists entries,foci;split;[exact Collected|]. split;[exact Foci|].
 rewrite Z.sub_0_r in Indices. rewrite(source_rectangular_focus_coordinates _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Foci),Indices;reflexivity.
Qed.
Theorem source_rectangular_active_membership:forall rows columns row column,
 0<=rows ->0<=columns ->
 In(row,column)(source_rectangular_active_coordinates rows columns)<->0<=row<rows /\0<=column<columns.
Proof.
 intros rows columns row column Rows Columns;unfold source_rectangular_active_coordinates;rewrite in_flat_map;split.
 - intros[actual_row[Row Member]];apply in_map_iff in Member as[actual_column[Equal Column]].
   inversion Equal;subst actual_row actual_column.
   pose proof(half_dot_iteration_indices_bounds _ _ _ Row);pose proof(half_dot_iteration_indices_bounds _ _ _ Column).
   repeat rewrite Z2Nat.id in * by assumption;lia.
 - intros[Row Column];exists row;split.
   + apply source_iteration_indices_complete;rewrite Z2Nat.id by assumption;lia.
   + apply in_map;apply source_iteration_indices_complete;rewrite Z2Nat.id by assumption;lia.
Qed.
Theorem source_rectangular_focused_body:forall iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns
 focus column,
 source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus ->
 In column(focused_source_column_entries focus)->exists local,
 bind_runtime_values(focused_source_setup_environment focus)[column_induction]
   [ScalarBinding(make_bits iw Index(source_entry_index column))]=Returned local /\
 eval_region_in_context(focused_source_column_fuel focus)iw cfg context YieldExit[]body local(source_entry_before column)=
   Returned([],source_entry_after column).
Proof.
 intros iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus column
 [_[_[_ Collected]]]Member.
 destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected)as[_[Trace _]].
 eapply empty_source_region_entry_focus;[exact Trace|exact Member].
Qed.

Theorem source_rectangular_focus_preserves_existing:forall iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns
 focus column local id value,
 source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus ->
 bind_runtime_values(focused_source_setup_environment focus)[column_induction]
   [ScalarBinding(make_bits iw Index(source_entry_index column))]=Returned local ->
 first id=Some value ->local id=Some value.
Proof.
 intros iw cfg context row_fuel first row_induction instructions lower_id upper_id step_id column_induction body columns focus column local id value
 [RowBound[Setup Rest]]ColumnBound Known.
 eapply bind_runtime_values_preserves_existing;[exact ColumnBound|].
 eapply instruction_prefix_preserves_existing;[exact Setup|].
 eapply bind_runtime_values_preserves_existing;[exact RowBound|exact Known].
Qed.
Theorem source_rectangular_coordinate_focus:forall foci row column,
 In(row,column)(source_rectangular_coordinates foci)->exists focus entry,
 In focus foci /\ In entry(focused_source_column_entries focus) /\
 source_entry_index(focused_source_row_entry focus)=row /\ source_entry_index entry=column.
Proof.
 intros foci row column H;unfold source_rectangular_coordinates in H;apply in_flat_map in H as[focus[Member H]].
 apply in_map_iff in H as[entry[Coordinates Col]];inversion Coordinates;exists focus,entry;auto.
Qed.
Theorem forall2_source_focus_member:forall A B(R:A->B->Prop)first second y,
 Forall2 R first second ->In y second ->exists x,In x first /\R x y.
Proof.
 intros A B R first second y Relation;induction Relation;intros Member;[contradiction|].
 destruct Member as[<-|Member];[exists x;split;[left;reflexivity|exact H]|].
 destruct(IHRelation Member)as[z[Inz Valid]];exists z;split;[right;exact Inz|exact Valid].
Qed.

(** Source completion yields a boundary produced by the original prefix and
    complete focus for every original output coordinate. The control premise
    is ordinary SSA-bound evidence from source admission or affine analysis.
    It contains no numerical operand, norm, result, or context witness. *)
Theorem checked_serial_source_focus_complete:forall bound region(checked:checked_serial_output_fold_form bound region)
 iw cfg context fuel initial memory values final rows columns,
 (forall remaining first state,
   eval_instruction_prefix fuel iw cfg context(rectangular_prefix(serial_output_fold_data _ _ checked))initial memory=
     Returned(remaining,(first,state))->
   original_half_dot_source_bounds iw first(rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_rows(serial_output_fold_data _ _ checked))(rectangular_step(serial_output_fold_data _ _ checked))=Returned(0,rows) /\
   original_half_dot_source_bounds iw first(rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_columns(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_step(serial_output_fold_data _ _ checked))=Returned(0,columns))->
 eval_region_in_context fuel iw cfg context ReturnExit[]region initial memory=Returned(values,final)->
 values=[] /\exists row_fuel first state entries foci,
 eval_instruction_prefix fuel iw cfg context(rectangular_prefix(serial_output_fold_data _ _ checked))initial memory=
   Returned(S row_fuel,(first,state)) /\
 collect_empty_source_loop row_fuel iw
   (empty_source_region_body row_fuel iw cfg context first(rectangular_row_induction(serial_output_fold_data _ _ checked))
     (readonly_row_region(rectangular_setup(rectangular_row(serial_output_fold_data _ _ checked)))
       (rectangular_lower(serial_output_fold_data _ _ checked))
       (rectangular_columns(rectangular_row(serial_output_fold_data _ _ checked)))
       (rectangular_step(serial_output_fold_data _ _ checked))
       (rectangular_column_induction(rectangular_row(serial_output_fold_data _ _ checked)))
       (rectangular_body(rectangular_row(serial_output_fold_data _ _ checked)))))0 rows state=Returned(entries,final) /\
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid iw cfg context row_fuel first
     (rectangular_row_induction(serial_output_fold_data _ _ checked))
     (rectangular_setup(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_columns(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_step(serial_output_fold_data _ _ checked))
     (rectangular_column_induction(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_body(rectangular_row(serial_output_fold_data _ _ checked)))columns focus)entries foci /\
 source_rectangular_coordinates foci=source_rectangular_active_coordinates rows columns.
Proof.
 intros bound region checked iw cfg context fuel initial memory values final rows columns Controls Source.
 rewrite(checked_serial_output_fold_canonical_shape _ _ checked)in Source.
 unfold iteration_prefix_region in Source.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[remaining[first[state[Prefix Tail]]]].
 destruct(Controls _ _ _ Prefix)as[RowBounds ColumnBounds].
 destruct(source_empty_for_region_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RowBounds Tail)as[Values Run].
 destruct remaining as[|row_fuel].
 - cbn[eval_region_in_context]in Tail;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];discriminate.
 - destruct(actual_source_rectangular_focus_complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ColumnBounds Run)
     as[_[entries[foci[Collected[Correspondence Coordinates]]]]].
   split;[exact Values|];exists row_fuel,first,state,entries,foci;repeat split;assumption.
Qed.

Record source_rectangular_execution_boundary:={
 source_boundary_rows:Z;source_boundary_columns:Z;
 source_boundary_row_fuel:nat;source_boundary_environment:runtime_environment;
 source_boundary_memory:byte_memory;source_boundary_entries:list source_loop_entry;
 source_boundary_final:byte_memory
}.
Definition produce_original_rectangular_source_entries bound region(checked:checked_serial_output_fold_form bound region)
 iw cfg context fuel initial memory:execution_outcome source_rectangular_execution_boundary:=
 let description:=serial_output_fold_data _ _ checked in let row:=rectangular_row description in
 bind_execution(eval_instruction_prefix fuel iw cfg context(rectangular_prefix description)initial memory)
   (fun '(remaining,(first,state))=>bind_execution(original_half_dot_source_bounds iw first(rectangular_lower description)
       (rectangular_rows description)(rectangular_step description))
     (fun '(lower,rows)=>bind_execution(original_half_dot_source_bounds iw first(rectangular_lower description)
         (rectangular_columns row)(rectangular_step description))
       (fun '(inner_lower,columns)=>if (lower=?0)&&(inner_lower=?0)then
         bind_execution(collect_empty_source_loop(Nat.pred remaining)iw
           (empty_source_region_body(Nat.pred remaining)iw cfg context first(rectangular_row_induction description)
             (readonly_row_region(rectangular_setup row)(rectangular_lower description)(rectangular_columns row)
               (rectangular_step description)(rectangular_column_induction row)(rectangular_body row)))0 rows state)
           (fun '(entries,final)=>Returned{|source_boundary_rows:=rows;source_boundary_columns:=columns;
             source_boundary_row_fuel:=Nat.pred remaining;source_boundary_environment:=first;
             source_boundary_memory:=state;source_boundary_entries:=entries;source_boundary_final:=final|})
       else Unsupported "source rectangular lower bound"))).
Theorem original_rectangular_source_entries_complete:forall bound region(checked:checked_serial_output_fold_form bound region)
 iw cfg context fuel initial memory values final rows columns,
 (forall remaining first state,
   eval_instruction_prefix fuel iw cfg context(rectangular_prefix(serial_output_fold_data _ _ checked))initial memory=
     Returned(remaining,(first,state))->
   original_half_dot_source_bounds iw first(rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_rows(serial_output_fold_data _ _ checked))(rectangular_step(serial_output_fold_data _ _ checked))=Returned(0,rows) /\
   original_half_dot_source_bounds iw first(rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_columns(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_step(serial_output_fold_data _ _ checked))=Returned(0,columns))->
 eval_region_in_context fuel iw cfg context ReturnExit[]region initial memory=Returned(values,final)->
 exists boundary foci,
 produce_original_rectangular_source_entries bound region checked iw cfg context fuel initial memory=Returned boundary /\
 source_boundary_rows boundary=rows /\source_boundary_columns boundary=columns /\source_boundary_final boundary=final /\
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid iw cfg context(source_boundary_row_fuel boundary)(source_boundary_environment boundary)
     (rectangular_row_induction(serial_output_fold_data _ _ checked))
     (rectangular_setup(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_lower(serial_output_fold_data _ _ checked))
     (rectangular_columns(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_step(serial_output_fold_data _ _ checked))
     (rectangular_column_induction(rectangular_row(serial_output_fold_data _ _ checked)))
     (rectangular_body(rectangular_row(serial_output_fold_data _ _ checked)))columns focus)(source_boundary_entries boundary)foci /\
 source_rectangular_coordinates foci=source_rectangular_active_coordinates rows columns.
Proof.
 intros bound region checked iw cfg context fuel initial memory values final rows columns Controls Source.
 destruct(checked_serial_source_focus_complete _ _ checked _ _ _ _ _ _ _ _ _ _ Controls Source)
   as[_[row_fuel[first[state[entries[foci[Prefix[Collected[Relation Coordinates]]]]]]]]].
 destruct(Controls _ _ _ Prefix)as[Rows Columns].
 exists{|source_boundary_rows:=rows;source_boundary_columns:=columns;source_boundary_row_fuel:=row_fuel;
   source_boundary_environment:=first;source_boundary_memory:=state;source_boundary_entries:=entries;source_boundary_final:=final|},foci.
 split.
 - unfold produce_original_rectangular_source_entries;rewrite Prefix;cbn[bind_execution];rewrite Rows,Columns;
   cbn[bind_execution Nat.pred];rewrite Collected;reflexivity.
 - cbn;repeat split;try reflexivity;assumption.
Qed.
