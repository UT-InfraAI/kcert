(** Typed source view captures are derived from the caller contract and the
    decoded parameter signature, preserving the original descriptor. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl base.ContractArguments.
Import ListNotations.
Definition subgroup_caller_integer_viewb parameters id width:=match find_iteration_view parameters id with
 |Some(position,actual,_)=>storage_eqb actual width&&match nth_error parameters position with
  |Some(_,MemrefType _)=>true|_=>false end
 |None=>false end.
Definition subgroup_caller_fp32_viewb parameters id:=match find_iteration_view parameters id with
 |Some(position,actual,_)=>storage_eqb actual Store32&&match nth_error parameters position with
  |Some(_,FloatingMemrefType Binary32 _)=>true|_=>false end
 |None=>false end.
Theorem subgroup_caller_integer_view:forall iw cfg parameters schema values entries parent id width,
 input_contract_valid iw cfg(map snd parameters)schema values entries ->parameter_environment parameters values parent ->
 subgroup_caller_integer_viewb parameters id width=true ->
 exists descriptor,parent id=Some(MemrefBinding descriptor) /\view_element descriptor=width /\
 view_offset descriptor=0%Z /\view_strides descriptor=[1%Z].
Proof.
 intros iw cfg parameters schema values entries parent id width Contract Parameters Checked.
 unfold subgroup_caller_integer_viewb in Checked.
 destruct(find_iteration_view parameters id)as[[[position actual]extent]|]eqn:Found;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Width Kind];apply storage_eqb_spec in Width;subst actual.
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Member Shape]].
 rewrite Member in Kind;destruct ty as[scalar|constraints|format|format constraints];try discriminate.
 destruct(iteration_view_shape_sound _ _ _ Shape)as[Same|[format Different]];[|discriminate].
 injection Same as Same;subst constraints.
 destruct(Parameters _ _ _ Member)as[binding[Value Known]].
 assert(Signature:nth_error(map snd parameters)position=Some(MemrefType(rank_one_constraints width extent)))
 by(rewrite nth_error_map,Member;reflexivity).
 destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Contract Signature Value)
 as[descriptor[allocation[Binding[Argument[Present[Live[Domain[Admit[Element[Space[Offset[Extents Strides]]]]]]]]]]]].
 subst binding;exists descriptor;repeat split;assumption.
Qed.
Theorem subgroup_caller_fp32_view:forall iw cfg parameters schema values entries parent id,
 input_contract_valid iw cfg(map snd parameters)schema values entries ->parameter_environment parameters values parent ->
 subgroup_caller_fp32_viewb parameters id=true ->
 exists descriptor,parent id=Some(FloatingMemrefBinding Binary32 descriptor) /\view_element descriptor=Store32 /\
 view_offset descriptor=0%Z /\view_strides descriptor=[1%Z].
Proof.
 intros iw cfg parameters schema values entries parent id Contract Parameters Checked.
 unfold subgroup_caller_fp32_viewb in Checked.
 destruct(find_iteration_view parameters id)as[[[position actual]extent]|]eqn:Found;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Width Kind];apply storage_eqb_spec in Width;subst actual.
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Member Shape]].
 rewrite Member in Kind;destruct ty as[scalar|constraints|format|format constraints];try discriminate.
 destruct format;try discriminate.
 destruct(iteration_view_shape_sound _ _ _ Shape)as[Different|[format Same]];[discriminate|].
 injection Same as Format Constraints;subst format constraints.
 destruct(Parameters _ _ _ Member)as[binding[Value Known]].
 assert(Signature:nth_error(map snd parameters)position=Some(FloatingMemrefType Binary32(rank_one_constraints Store32 extent)))
 by(rewrite nth_error_map,Member;reflexivity).
 destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract Signature Value)
 as[descriptor[allocation[Binding[Argument[Present[Live[Domain[Admit[Element[Space[Offset[Extents[Strides Typed]]]]]]]]]]]]].
 subst binding;exists descriptor;repeat split;assumption.
Qed.
