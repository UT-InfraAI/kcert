(** Finite syntax construction for a grouped single-barrier phase.
    The collective certificate and pass registration are separate obligations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedThreadSetup coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall correspondence.SourceContinuationRefocus execution.RegionExitTransport affine.LaunchDimensionConstants.
Import ListNotations.
Record coarsened_phase_source:={
 coarsened_phase_setup:list structured_instruction;
 coarsened_phase_before:list structured_instruction;
 coarsened_phase_barrier:barrier_operation;
 coarsened_phase_after:structured_region
}.
Definition coarsened_phase_source_region source:=fold_right RegionDo
 (fold_right RegionDo(RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))
 (coarsened_phase_before source))(coarsened_phase_setup source).
Fixpoint coarsened_phase_void_returnb body:=match body with
 |RegionEnd ReturnExit[]=>true|RegionDo _ next=>coarsened_phase_void_returnb next|_=>false end.
Definition coarsened_phase_plan_checkb limits factor shape bound parameters source:=
 coarsened_launch_check limits factor shape&&
 forallb(fun id=>Nat.ltb id bound)parameters&&
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)&&
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))&&
 bounded_structured_regionb bound(coarsened_phase_after source)&&
 continuation_independent_of_prefixb(coarsened_phase_before source)(coarsened_phase_after source)&&
 barrier_declaration_check(coarsened_phase_barrier source)&&coarsened_phase_void_returnb(coarsened_phase_after source).
Record checked_coarsened_phase_plan limits factor shape bound parameters source:={
 coarsened_phase_plan_checked:coarsened_phase_plan_checkb limits factor shape bound parameters source=true
}.
Definition certify_coarsened_phase_plan limits factor shape bound parameters source:
 option(checked_coarsened_phase_plan limits factor shape bound parameters source).
Proof.
 destruct(coarsened_phase_plan_checkb limits factor shape bound parameters source)eqn:Checked;
 [exact(Some{|coarsened_phase_plan_checked:=Checked|})|exact None].
Defined.
Definition coarsened_phase_member factor original bound member setup body:=
 IfInstruction bound[][]
 (fold_right RegionDo
 (RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound setup body)(RegionEnd YieldExit[]))
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]]))
 (RegionEnd YieldExit[]).
Definition coarsened_phase_member_calls factor original bound source body:=
 map(fun member=>coarsened_phase_member factor original bound(Z.of_nat member)(coarsened_phase_setup source)body)
 (seq 0(Z.to_nat factor)).
Definition coarsened_phase_program factor original bound source:=
 RegionDo(ScalarInstruction bound{|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])
 (fold_right RegionDo
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])
 (fold_right RegionDo(RegionEnd ReturnExit[])
 (coarsened_phase_member_calls factor original bound source(region_with_exit YieldExit(coarsened_phase_after source)))))
 (coarsened_phase_member_calls factor original bound source
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))).
Theorem coarsened_phase_plan_facts:forall limits factor shape bound parameters source,
 checked_coarsened_phase_plan limits factor shape bound parameters source->
 checked_coarsened_launch limits factor shape/\
 forallb(fun id=>Nat.ltb id bound)parameters=true/\
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true/\
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))=true/\
 bounded_structured_regionb bound(coarsened_phase_after source)=true/\
 continuation_independent_of_prefixb(coarsened_phase_before source)(coarsened_phase_after source)=true/\
 barrier_declaration_check(coarsened_phase_barrier source)=true/\coarsened_phase_void_returnb(coarsened_phase_after source)=true.
Proof.
 intros limits factor shape bound parameters source[Checked];unfold coarsened_phase_plan_checkb in Checked;
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[[[[[Launch Parameters]Setup]Before]After]Capture]Barrier]Void].
 split;[exact{|coarsened_launch_checked:=Launch|}|];repeat split;assumption.
Qed.
Theorem coarsened_phase_has_exactly_factor_calls:forall factor original bound source body,
 length(coarsened_phase_member_calls factor original bound source body)=Z.to_nat factor.
Proof. intros;unfold coarsened_phase_member_calls;rewrite length_map,length_seq;reflexivity. Qed.
