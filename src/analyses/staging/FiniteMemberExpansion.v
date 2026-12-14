(** * Finite guarded expansion of a source grid-stride loop.
    The source callback and its memory effects retain their exact order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.
Fixpoint fixed_member_sequence{A}count(check:list A->bool)(body:typed_loop_body A)index upper stride values memory:=
 match count with
 |O=>Returned(values,memory)
 |S rest=>
  let local:=if index<?upper then check_typed_region_result check(body index values memory)else Returned(values,memory)in
  bind_execution local(fun '(next,written)=>fixed_member_sequence rest check body(index+stride)upper stride next written)
 end.
Lemma fixed_member_sequence_inactive{A}:forall count(check:list A->bool)(body:typed_loop_body A)index upper stride values memory,
 0<stride->upper<=index->fixed_member_sequence count check body index upper stride values memory=Returned(values,memory).
Proof.
 induction count as[|count IH];intros;[reflexivity|].
 cbn[fixed_member_sequence];rewrite(proj2(Z.ltb_ge index upper)H0);cbn[bind_execution].
 apply IH;lia.
Qed.
Theorem fixed_members_are_actual_strided_loop{A}:forall count fuel iw(check:list A->bool)(body:typed_loop_body A)index upper stride values memory,
 (count<=fuel)%nat->0<=index->0<stride->upper<=index+Z.of_nat count*stride->
 (forall current,0<=current<upper->signed_index_rangeb iw(current+stride)=true)->
 fixed_member_sequence count check body index upper stride values memory=
 run_typed_for fuel iw check body index upper stride values memory.
Proof.
 induction count as[|count IH];intros fuel iw check body index upper stride values memory Fuel Index Stride Bound Range.
 - rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r in Bound.
   symmetry;apply run_typed_for_zero_iterations;exact Bound.
 - destruct(index<?upper)eqn:Active.
   + destruct fuel as[|fuel];[lia|].
     cbn[fixed_member_sequence run_typed_for];rewrite Active,Range by lia.
     destruct(check_typed_region_result check(body index values memory))as[[out written]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
     apply IH;try assumption;lia.
   + rewrite fixed_member_sequence_inactive by(try assumption;apply Z.ltb_ge;exact Active).
     symmetry;apply run_typed_for_zero_iterations;apply Z.ltb_ge;exact Active.
Qed.

From Kcert.Spec.ir Require Import LoopTotality.
Definition fixed_member_rectangle{A}row_count column_count(check:list A->bool)
 (body:Z->typed_loop_body A)row_start rows row_stride column_start columns column_stride values memory:=
 fixed_member_sequence row_count check
  (fun row current state=>fixed_member_sequence column_count check(body row)column_start columns column_stride current state)
  row_start rows row_stride values memory.
Theorem fixed_rectangle_is_actual_nested_loops{A}:forall row_count column_count row_fuel column_fuel iw(check:list A->bool)
 (body:Z->typed_loop_body A)row_start rows row_stride column_start columns column_stride values memory,
 (row_count<=row_fuel)%nat->(column_count<=column_fuel)%nat->
 0<=row_start->0<=column_start->0<row_stride->0<column_stride->
 rows<=row_start+Z.of_nat row_count*row_stride->columns<=column_start+Z.of_nat column_count*column_stride->
 (forall current,0<=current<rows->signed_index_rangeb iw(current+row_stride)=true)->
 (forall current,0<=current<columns->signed_index_rangeb iw(current+column_stride)=true)->
 fixed_member_rectangle row_count column_count check body row_start rows row_stride column_start columns column_stride values memory=
 run_typed_for row_fuel iw check
  (fun row current state=>run_typed_for column_fuel iw check(body row)column_start columns column_stride current state)
  row_start rows row_stride values memory.
Proof.
 intros row_count column_count row_fuel column_fuel iw check body row_start rows row_stride column_start columns column_stride values memory
 RowFuel ColumnFuel Row Column RowStride ColumnStride RowBound ColumnBound RowRange ColumnRange.
 unfold fixed_member_rectangle.
 rewrite(fixed_members_are_actual_strided_loop row_count row_fuel iw check _ _ _ _ _ _ RowFuel Row RowStride RowBound RowRange).
 apply run_typed_for_extensional;intros selected current state.
 apply fixed_members_are_actual_strided_loop;assumption.
Qed.
Lemma source_member_count_covers_axis : forall maximum active start count stride,
 0<=start->active<=maximum->maximum<=Z.of_nat count*stride->active<=start+Z.of_nat count*stride.
Proof. intros;lia. Qed.
Lemma source_member_indices_are_representable : forall iw maximum start count stride member,
 0<stride->0<=start<stride->(member<count)%nat->
 Z.of_nat count*stride<=maximum+stride->maximum+stride<=scalar_half iw Index->
 0<=start+Z.of_nat member*stride<scalar_half iw Index.
Proof.
 intros iw maximum start count stride member Positive Start Member Cover Capacity.
 assert(Z.of_nat member+1<=Z.of_nat count)by lia;split;nia.
Qed.
