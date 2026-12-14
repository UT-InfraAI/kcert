(** A bounded thread coordinate and a symbolic block coordinate describe every
    one-dimensional launch. Static checks do not construct participant contexts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.IndexProvenance affine.EuclideanAffine.
Import ListNotations.
Open Scope Z_scope.
Definition scalar_one_dimensionalb shape:=
 (dim_y(launch_grid shape)=?1)&&(dim_z(launch_grid shape)=?1)&&
 (dim_y(launch_block shape)=?1)&&(dim_z(launch_block shape)=?1).
Theorem scalar_one_dimensionalb_sound:forall shape,
 scalar_one_dimensionalb shape=true->
 dim_y(launch_grid shape)=1/\dim_z(launch_grid shape)=1/\dim_y(launch_block shape)=1/\dim_z(launch_block shape)=1.
Proof.
 intros shape Checked;unfold scalar_one_dimensionalb in Checked;repeat rewrite Bool.andb_true_iff in Checked;
 repeat rewrite Z.eqb_eq in Checked;tauto.
Qed.
Definition source_case_box shape:affine_coordinate_box:={|affine_row_cap:=dim_x(launch_grid shape)-1;affine_column_cap:=0|}.
Definition source_case_row context:=match context with
 |PhysicalContext _ physical=>dim_x(context_block_coordinates physical)|LogicalContext _=>0 end.
Definition source_case_column(_:thread_execution_context):Z:=0.
Definition source_case_scope shape thread context:=exists limits physical,
 context=PhysicalContext limits physical/\check_bound_launch_context limits shape physical=Returned tt/\
 dim_x(context_thread_coordinates physical)=thread/\scalar_one_dimensionalb shape=true.
Theorem source_case_scope_bounds:forall shape thread context,
 source_case_scope shape thread context->affine_box_contains(source_case_box shape)(source_case_row context)(source_case_column context).
Proof.
 intros shape thread context[limits[physical[-> [Checked[Thread One]]]]].
 destruct(check_bound_launch_context_sound _ _ _ Checked)as[Shape[_[_[Block Threads]]]].
 unfold affine_box_contains,source_case_box,source_case_row,source_case_column;cbn.
 unfold coordinates_in_bounds in Block;rewrite Shape in Block;lia.
Qed.
Definition source_case_query shape thread operation:option affine_index:=
 if scalar_one_dimensionalb shape then Some(match identity_kind operation,identity_axis operation with
 |GpuBlockId,AxisX=>affine_row_index|GpuThreadId,AxisX=>affine_literal thread
 |GpuBlockDim,AxisX=>affine_literal(dim_x(launch_block shape))
 |GpuGridDim,AxisX=>affine_literal(dim_x(launch_grid shape))
 |GpuThreadId,_|GpuBlockId,_=>affine_literal 0
 |_,_=>affine_literal 1 end)else None.
Theorem source_case_query_sound:forall shape thread context operation expression limits physical,
 source_case_scope shape thread context->context=PhysicalContext limits physical->
 source_case_query shape thread operation=Some expression->
 gpu_identity_value physical(identity_kind operation)(identity_axis operation)=
 affine_value expression(source_case_row context)(source_case_column context).
Proof.
 intros shape thread context operation expression limits physical Scope Context Query;subst context.
 destruct Scope as[other[actual[Equal[Checked[Thread One]]]]];injection Equal as <- <-.
 destruct(check_bound_launch_context_sound _ _ _ Checked)as[Shape[_[_[Block Threads]]]].
 destruct(scalar_one_dimensionalb_sound _ One)as[GridY[GridZ[BlockY BlockZ]]].
 unfold coordinates_in_bounds in Block,Threads;rewrite Shape in Block,Threads.
 unfold source_case_query in Query;rewrite One in Query;injection Query as <-.
 unfold gpu_identity_value,source_case_row,source_case_column.
 destruct(identity_kind operation);destruct(identity_axis operation);
 cbn[axis_component];rewrite ?Shape;cbv beta iota zeta delta[affine_value affine_literal affine_row_index affine_row affine_column affine_constant];ring_simplify;lia.
Qed.
Definition check_source_thread_cases shape(check:Z->bool):=
 scalar_one_dimensionalb shape&&(0<?dim_x(launch_block shape))&&
 forallb(fun thread=>check(Z.of_nat thread))(seq 0(Z.to_nat(dim_x(launch_block shape)))).
Theorem check_source_thread_cases_sound:forall shape check limits physical,
 check_source_thread_cases shape check=true->check_bound_launch_context limits shape physical=Returned tt->
 check(dim_x(context_thread_coordinates physical))=true/\
 source_case_scope shape(dim_x(context_thread_coordinates physical))(PhysicalContext limits physical).
Proof.
 intros shape check limits physical Checked Context;unfold check_source_thread_cases in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[One Positive]Cases].
 destruct(check_bound_launch_context_sound _ _ _ Context)as[Shape[_[_[Block Threads]]]].
 unfold coordinates_in_bounds in Threads;rewrite Shape in Threads.
 assert(Member:In(Z.to_nat(dim_x(context_thread_coordinates physical)))(seq 0(Z.to_nat(dim_x(launch_block shape))))).
 { apply in_seq;split;[lia|apply Z2Nat.inj_lt;lia]. }
 apply forallb_forall with(x:=Z.to_nat(dim_x(context_thread_coordinates physical)))in Cases;[|exact Member].
 rewrite Z2Nat.id in Cases by lia;split;[exact Cases|].
 exists limits,physical;repeat split;try reflexivity;assumption.
Qed.
