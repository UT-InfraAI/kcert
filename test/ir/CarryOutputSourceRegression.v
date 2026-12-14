(** The decoder retains the actual source loop, tail, and suffix. The source
    execution bridge is exercised with nested readonly carried loops. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Test.ir Require Import ScopedStructuredRenamingRegression CarryComponentRegression.
Import ListNotations.
Open Scope nat_scope.
Definition column_program:carry_column_program:={|
 carry_column_prefix:=[];carry_column_lower:=0;carry_column_upper:=1;carry_column_stride:=2;
 carry_column_induction:=49;carry_column_arguments:=[50;51];carry_column_initial:=[5;5];
 carry_column_results:=[60;61];carry_column_types:=repeat(ScalarType Index)2;carry_column_loop_body:=source_pair;
 carry_column_tail:=second_component;carry_column_reduction:=RegionEnd YieldExit[];carry_column_seed:=5|}.
Definition column:=carry_column_body column_program.
Example actual_column_loop_and_tail_are_decoded:
 match certify_decoded_carry_column column 2(ScalarType Index)with
 |Some checked=>proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ checked)=[16]
 |None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example a_different_initial_carry_is_refused:
 match certify_decoded_carry_column
   (RegionDo(ForInstruction 0 1 2 49[50;51][5;2][60;61](repeat(ScalarType Index)2)source_pair)
   (fold_right RegionDo(RegionEnd YieldExit[])second_component))2(ScalarType Index)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_full_extra_tile_is_not_accepted_as_a_short_tail:
 match certify_decoded_carry_column
   (RegionDo(carry_column_instruction column_program)
   (fold_right RegionDo(RegionEnd YieldExit[])(first_component++second_component)))2(ScalarType Index)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_writing_column_prefix_is_refused:
 match certify_decoded_carry_column(RegionDo(StoreInstruction 70 5[0])column)2(ScalarType Index)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_column_descriptor_is_certified:
 match certify_carry_column_source column 2(ScalarType Index)column_program with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition column_checked:checked_carry_column_source column 2(ScalarType Index)column_program.
Proof.
 destruct(certify_carry_column_source column 2(ScalarType Index)column_program)as[checked|]eqn:Check;[exact checked|].
 pose proof actual_column_descriptor_is_certified as Accepted;rewrite Check in Accepted;discriminate.
Defined.
Lemma actual_nested_source_column_runs:
 eval_region_in_context 120 Index64 cfg context YieldExit[]column first(fun _=>None)=Returned([],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Definition observed_actual_source_carry_boundaries:=actual_carry_column_execution column 2(ScalarType Index)column_program column_checked
 120 Index64 cfg context first(fun _=>None)[](fun _=>None)4%Z(ScalarBinding(Bits Index 0))
 eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(vm_compute;split;congruence)actual_nested_source_column_runs.
Print Assumptions actual_carry_column_execution.
Print Assumptions observed_actual_source_carry_boundaries.
