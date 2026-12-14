(** Assembly: enumerate exactly the active finite source points in
    original row/column order, retaining typed callback checks and memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import staging.FiniteMemberExpansion readonly.ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.
Fixpoint active_axis_members count start upper stride:=match count with
 |O=>[]|S rest=>let following:=active_axis_members rest(start+stride)upper stride in
  if start<?upper then start::following else following end.
Fixpoint indexed_source_sequence{A}(check:list A->bool)(body:typed_loop_body A)indices values memory:=match indices with
 |[]=>Returned(values,memory)
 |index::rest=>bind_execution(check_typed_region_result check(body index values memory))
  (fun '(next,written)=>indexed_source_sequence check body rest next written)end.
Theorem finite_members_are_indexed_source{A}:forall count(check:list A->bool)(body:typed_loop_body A)start upper stride values memory,
 fixed_member_sequence count check body start upper stride values memory=
 indexed_source_sequence check body(active_axis_members count start upper stride)values memory.
Proof.
 induction count as[|count IH];intros;[reflexivity|].
 cbn[fixed_member_sequence active_axis_members];destruct(start<?upper);cbn[indexed_source_sequence bind_execution].
 - destruct(check_typed_region_result check(body start values memory))as[[next written]|reason| |reason|reason];
   cbn[bind_execution];try reflexivity;apply IH.
 - apply IH.
Qed.
Theorem indexed_source_result_typed{A}:forall indices(check:list A->bool)(body:typed_loop_body A)values memory out final,
 check values=true->indexed_source_sequence check body indices values memory=Returned(out,final)->check out=true.
Proof.
 induction indices as[|index rest IH];intros check body values memory out final Typed Run.
 - cbn[indexed_source_sequence]in Run;injection Run as <- <-;exact Typed.
 - cbn[indexed_source_sequence]in Run.
   destruct(check_typed_region_result check(body index values memory))as[[next written]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual NextTyped].
   eapply IH;eassumption.
Qed.
Theorem fixed_member_check_redundant{A}:forall count(check:list A->bool)(body:typed_loop_body A)start upper stride values memory,
 check values=true->check_typed_region_result check(fixed_member_sequence count check body start upper stride values memory)=
 fixed_member_sequence count check body start upper stride values memory.
Proof.
 intros;rewrite finite_members_are_indexed_source.
 destruct(indexed_source_sequence check body(active_axis_members count start upper stride)values memory)
 as[[out final]|reason| |reason|reason]eqn:Run;cbn[check_typed_region_result bind_execution];try reflexivity.
 rewrite(indexed_source_result_typed _ _ _ _ _ _ _ H Run);reflexivity.
Qed.
Definition active_rectangle_members row_count column_count row_start rows row_stride column_start columns column_stride:=
 flat_map(fun row=>map(fun column=>(row,column))(active_axis_members column_count column_start columns column_stride))
  (active_axis_members row_count row_start rows row_stride).
Fixpoint source_point_sequence{A}(check:list A->bool)(body:Z->typed_loop_body A)points values memory:=match points with
 |[]=>Returned(values,memory)
 |(row,column)::rest=>bind_execution(check_typed_region_result check(body row column values memory))
  (fun '(next,written)=>source_point_sequence check body rest next written)end.
Theorem source_point_sequence_append{A}:forall first second(check:list A->bool)(body:Z->typed_loop_body A)values memory,
 source_point_sequence check body(first++second)values memory=
 bind_execution(source_point_sequence check body first values memory)
 (fun '(next,written)=>source_point_sequence check body second next written).
Proof.
 induction first as[|[row column]rest IH];intros;[reflexivity|].
 cbn[source_point_sequence app];rewrite bind_execution_associative.
 destruct(check_typed_region_result check(body row column values memory))as[[next written]|reason| |reason|reason];
 cbn[bind_execution];try reflexivity;apply IH.
Qed.
Theorem source_point_sequence_one_row{A}:forall columns(check:list A->bool)(body:Z->typed_loop_body A)row values memory,
 source_point_sequence check body(map(fun column=>(row,column))columns)values memory=
 indexed_source_sequence check(body row)columns values memory.
Proof.
 induction columns as[|column rest IH];intros;[reflexivity|].
 cbn[source_point_sequence indexed_source_sequence map].
 destruct(check_typed_region_result check(body row column values memory))as[[next written]|reason| |reason|reason];
 cbn[bind_execution];try reflexivity;apply IH.
Qed.
Theorem finite_rectangle_is_ordered_source_points{A}:forall row_count column_count(check:list A->bool)(body:Z->typed_loop_body A)
 row_start rows row_stride column_start columns column_stride values memory,
 check values=true->
 fixed_member_rectangle row_count column_count check body row_start rows row_stride column_start columns column_stride values memory=
 source_point_sequence check body(active_rectangle_members row_count column_count row_start rows row_stride column_start columns column_stride)values memory.
Proof.
 induction row_count as[|row_count IH];intros column_count check body row_start rows row_stride column_start columns column_stride values memory Typed;[reflexivity|].
 unfold fixed_member_rectangle;cbn[fixed_member_sequence].
 unfold active_rectangle_members;cbn[active_axis_members].
 destruct(row_start<?rows);cbn[flat_map].
 - rewrite source_point_sequence_append,source_point_sequence_one_row,<-finite_members_are_indexed_source.
   rewrite fixed_member_check_redundant by exact Typed.
   destruct(fixed_member_sequence column_count check(body row_start)column_start columns column_stride values memory)
    as[[next written]|reason| |reason|reason]eqn:Step;cbn[bind_execution];try reflexivity.
   apply IH;rewrite finite_members_are_indexed_source in Step;eapply indexed_source_result_typed;eassumption.
 - cbn[bind_execution];apply IH;exact Typed.
Qed.
