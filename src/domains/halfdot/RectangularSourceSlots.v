(** * Complete source-coordinate coverage projected to row-major output slots.
    Store correspondence is separate: this file supplies the finite endpoint
    required after actual original stores have been tied to these coordinates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage mapping.RectangularOwnership halfdot.SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
Import ListNotations.
Open Scope Z_scope.
Definition rectangular_source_slot format allocation base pitch coordinate :=
 {|output_format:=format;output_allocation:=allocation;
   output_offset:=base+Z.of_nat(floating_bytes format)*(fst coordinate*pitch+snd coordinate)|}.
Definition rectangular_source_slots format allocation base rows columns :=
 map(rectangular_source_slot format allocation base columns)(source_rectangular_active_coordinates rows columns).
Definition contiguous_source_slots format allocation base total :=
 map(fun index=>{|output_format:=format;output_allocation:=allocation;
   output_offset:=base+Z.of_nat(floating_bytes format)*index|})
   (half_dot_iteration_indices 0(Z.to_nat total)).
Theorem source_contiguous_slot_membership:forall format allocation base total slot,
 0<=total ->In slot(contiguous_source_slots format allocation base total)<->exists index,
 0<=index<total /\slot={|output_format:=format;output_allocation:=allocation;
   output_offset:=base+Z.of_nat(floating_bytes format)*index|}.
Proof.
 intros format allocation base total slot Total;unfold contiguous_source_slots;rewrite in_map_iff;split.
 - intros[index[Value Member]];exists index;split;[|symmetry;exact Value].
   pose proof(half_dot_iteration_indices_bounds _ _ _ Member);rewrite Z2Nat.id in H by assumption;lia.
 - intros[index[Range ->]];exists index;split;[reflexivity|].
   apply source_iteration_indices_complete;rewrite Z2Nat.id by assumption;lia.
Qed.
Theorem source_rectangular_linear_coverage:forall rows columns index,
 0<=rows ->0<columns ->
 (exists row column,0<=row<rows /\0<=column<columns /\index=row*columns+column)<->0<=index<rows*columns.
Proof.
 intros rows columns index Rows Columns;split.
 - intros[row[column[R[C ->]]]];apply rectangular_linear_index_range;assumption.
 - intros Range;exists(index/columns),(index mod columns).
   pose proof(Z.mod_pos_bound index columns Columns)as Mod.
   pose proof(Z.div_mod index columns ltac:(lia))as Division.
   split;[nia|];split;[exact Mod|nia].
Qed.
Theorem source_rectangular_slots_complete:forall format allocation base rows columns slot,
 0<=rows ->0<columns ->
 In slot(rectangular_source_slots format allocation base rows columns)<->
 In slot(contiguous_source_slots format allocation base(rows*columns)).
Proof.
 intros format allocation base rows columns slot Rows Columns.
 rewrite source_contiguous_slot_membership by nia.
 unfold rectangular_source_slots;rewrite in_map_iff;split.
 - intros[[row column][Value Member]].
   apply source_rectangular_active_membership in Member;try lia;destruct Member as[R C].
   exists(row*columns+column);split;[apply rectangular_linear_index_range;assumption|symmetry;exact Value].
 - intros[index[Range Value]].
   apply(source_rectangular_linear_coverage rows columns index Rows Columns)in Range as[row[column[R[C Index]]]].
   exists(row,column);split.
   + unfold rectangular_source_slot;cbn;rewrite <-Index;symmetry;exact Value.
   + apply source_rectangular_active_membership;lia.
Qed.
Lemma source_nodup_map:forall A B(f:A->B)values,
 (forall a b,f a=f b ->a=b)->NoDup values ->NoDup(map f values).
Proof.
 intros A B f values Injective Unique;induction Unique;cbn;constructor;[|exact IHUnique].
 intros Member;apply in_map_iff in Member as[other[Equal Member]];apply H;apply Injective in Equal;subst;exact Member.
Qed.
Lemma source_nodup_append:forall A(first second:list A),
 NoDup first ->NoDup second ->(forall value,In value first ->~In value second)->NoDup(List.app first second).
Proof.
 intros A first second First;induction First;intros Second Disjoint;cbn;[exact Second|].
 constructor.
 - rewrite in_app_iff;intros[Member|Member];[apply H;exact Member|eapply Disjoint;[left;reflexivity|exact Member]].
 - apply IHFirst;[exact Second|intros;apply Disjoint;right;assumption].
Qed.
Theorem source_coordinate_product_unique:forall (rows columns:list Z),
 NoDup rows ->NoDup columns ->NoDup(flat_map(fun row=>map(fun column=>(row,column))columns)rows).
Proof.
 intros rows columns Rows Columns;induction Rows;cbn;[constructor|].
 apply source_nodup_append.
 - apply source_nodup_map;[intros;congruence|exact Columns].
 - exact IHRows.
 - intros value First Second;apply in_map_iff in First as[column[<- Column]].
   apply in_flat_map in Second as[row[Row Pair]];apply in_map_iff in Pair as[other[Equal Other]].
   inversion Equal;subst row;apply H;exact Row.
Qed.
Theorem source_rectangular_coordinates_unique:forall rows columns,
 NoDup(source_rectangular_active_coordinates rows columns).
Proof. intros;apply source_coordinate_product_unique;apply half_dot_iteration_indices_unique. Qed.
Theorem source_rectangular_slots_unique:forall format allocation base rows columns,
 0<=rows ->0<columns ->NoDup(rectangular_source_slots format allocation base rows columns).
Proof.
 intros format allocation base rows columns Rows Columns;unfold rectangular_source_slots.
 assert(Injective:forall first second,
   In first(source_rectangular_active_coordinates rows columns)->
   In second(source_rectangular_active_coordinates rows columns)->
   rectangular_source_slot format allocation base columns first=rectangular_source_slot format allocation base columns second->first=second).
 { intros[row column][other_row other_column]First Second Equal.
   apply source_rectangular_active_membership in First;try lia.
   apply source_rectangular_active_membership in Second;try lia.
   unfold rectangular_source_slot in Equal;cbn in Equal.
   assert(Bytes:0<Z.of_nat(floating_bytes format))by(destruct format;cbn;lia).
   assert(Index:row*columns+column=other_row*columns+other_column)by(inversion Equal;nia).
   destruct(rectangular_linear_index_injective columns row column other_row other_column Columns(proj2 First)(proj2 Second)Index);subst;reflexivity. }
 pose proof(source_rectangular_coordinates_unique rows columns)as Unique.
 remember(source_rectangular_active_coordinates rows columns)as values eqn:Original.
 assert(All:forall value,In value values ->In value(source_rectangular_active_coordinates rows columns))by(intros;subst;assumption).
 clear Original;induction Unique;cbn;[constructor|].
 constructor.
 - intros Member;apply in_map_iff in Member as[other[Equal Member]].
   apply H;assert(other=x)by(eapply Injective;[right;exact Member|left;reflexivity|exact Equal]);subst;exact Member.
 - apply IHUnique.
   + intros;eapply Injective;[right;exact H0|right;exact H1|exact H2].
   + intros;apply All;right;assumption.
Qed.
Theorem source_rectangular_focused_slots_complete:forall format allocation base rows columns foci slot,
 0<=rows ->0<columns ->source_rectangular_coordinates foci=source_rectangular_active_coordinates rows columns ->
 In slot(map(rectangular_source_slot format allocation base columns)(source_rectangular_coordinates foci))<->
 In slot(contiguous_source_slots format allocation base(rows*columns)).
Proof. intros;rewrite H1;apply source_rectangular_slots_complete;assumption. Qed.
Theorem source_rectangular_slots_empty_rows:forall format allocation base columns,
 rectangular_source_slots format allocation base 0 columns=[].
Proof. reflexivity. Qed.
Theorem source_rectangular_slots_empty_columns:forall format allocation base rows,
 rectangular_source_slots format allocation base rows 0=[].
Proof.
 intros;unfold rectangular_source_slots,source_rectangular_active_coordinates;cbn.
 induction(half_dot_iteration_indices 0(Z.to_nat rows));cbn;assumption||reflexivity.
Qed.

Theorem original_source_slot_has_reached_body:forall iw cfg context row_fuel first row_induction setup lower_id upper_id step_id column_induction body
 rows columns entries foci allocation slot,
 0<=rows ->0<columns ->
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction setup lower_id upper_id step_id column_induction body columns focus)
   entries foci ->source_rectangular_coordinates foci=source_rectangular_active_coordinates rows columns ->
 In slot(contiguous_source_slots Binary16 allocation 0(rows*columns))->
 exists focus column local,
 In focus foci /\In column(focused_source_column_entries focus) /\
 0<=source_entry_index(focused_source_row_entry focus)<rows /\0<=source_entry_index column<columns /\
 slot=rectangular_source_slot Binary16 allocation 0 columns(source_entry_index(focused_source_row_entry focus),source_entry_index column) /\
 bind_runtime_values(focused_source_setup_environment focus)[column_induction]
   [ScalarBinding(make_bits iw Index(source_entry_index column))]=Returned local /\
 eval_region_in_context(focused_source_column_fuel focus)iw cfg context YieldExit[]body local(source_entry_before column)=
   Returned([],source_entry_after column).
Proof.
 intros iw cfg context row_fuel first row_induction setup lower_id upper_id step_id column_induction body rows columns entries foci allocation slot
 Rows Columns Correspondence Coordinates Member.
 apply(source_rectangular_focused_slots_complete Binary16 allocation 0 rows columns foci slot Rows Columns Coordinates)in Member.
 apply in_map_iff in Member as[[row column][Slot Coordinate]].
 destruct(source_rectangular_coordinate_focus _ _ _ Coordinate)as[focus[entry[Focus[Entry[Row Column]]]]].
 destruct(forall2_source_focus_member _ _ _ _ _ _ Correspondence Focus)as[source_entry[Outer[Same Valid]]].
 destruct(source_rectangular_focused_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Entry)as[local[Binding Body]].
 pose proof Coordinate as Range;rewrite Coordinates in Range;apply source_rectangular_active_membership in Range;try lia.
 exists focus,entry,local;split;[exact Focus|]. split;[exact Entry|].
 split;[rewrite Row;exact(proj1 Range)|]. split;[rewrite Column;exact(proj2 Range)|].
 split;[rewrite Row,Column;symmetry;exact Slot|]. split;assumption.
Qed.
