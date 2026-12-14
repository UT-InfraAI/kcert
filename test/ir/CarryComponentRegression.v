(** Source yields, nested worker execution, and irrelevant earlier carries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeTypes RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection CarryComponentExecution CarryComponentDecode RenamedCarryComponent.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Test.ir Require Import ScopedStructuredRenamingRegression.
Import ListNotations.
Open Scope nat_scope.
Definition first_component:=[ForInstruction 0 1 2 3[4][5][6][ScalarType Index]source_body].
Definition second_body:=RegionDo(ScalarInstruction 17 index_add[14;13])(RegionEnd YieldExit[17]).
Definition second_component:=[ForInstruction 0 1 2 13[14][5][16][ScalarType Index]second_body].
Definition source_pair:=carry_component_source first_component second_component[][6;16].
Definition worker:=RegionDo(ForInstruction 100 101 102 113[114][105][116][ScalarType Index]
 (RegionDo(ScalarInstruction 117 index_add[114;113])(RegionEnd YieldExit[117])))(RegionEnd YieldExit[116]).
Definition second_support:=[0;1;2;5;13;14;16;17].
Definition certificate:=certify_renamed_carry_component source_pair 1 first_component second_component[][6;16]16 second_support renamed_id worker.
Example actual_source_component_is_certified:
 match certificate with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example stale_source_body_is_refused:
 match certify_renamed_carry_component(RegionEnd YieldExit[6;16])1 first_component second_component[][6;16]16 second_support renamed_id worker
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example incorrect_yield_projection_is_refused:
 match certify_carry_component source_pair 0 first_component second_component[][6;16]16 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition suffix_rebinds:=carry_component_source[]first_component first_component[6].
Example following_component_cannot_rebind_the_projected_result:
 match certify_carry_component suffix_rebinds 0[]first_component first_component[6]6 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition writes_memory:=carry_component_source[][StoreInstruction 0 5[1]][][5].
Example writing_component_is_refused:
 match certify_carry_component writes_memory 0[][StoreInstruction 0 5[1]][][5]5 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example earlier_carry_result_in_worker_support_is_refused:
 match certify_renamed_carry_component source_pair 1 first_component second_component[][6;16]16(6::second_support)renamed_id worker
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example aliased_worker_names_are_refused:
 match certify_renamed_carry_component source_pair 1 first_component second_component[][6;16]16 second_support(fun _=>0)worker
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Lemma pair_source_runs:
 eval_region_in_context 40 Index64 cfg context YieldExit(repeat(ScalarType Index)2)source_pair first(fun _=>None)=
 Returned([ScalarBinding(Bits Index 6);ScalarBinding(Bits Index 6)],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Lemma worker_runs:
 eval_region_in_context 20 Index64 cfg context YieldExit[ScalarType Index]worker second(fun _=>None)=
 Returned([ScalarBinding(Bits Index 6)],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Lemma second_entry_agrees:
 scoped_renamed_environment(fun id=>In id second_support)renamed_id first second.
Proof. intros id Included;unfold second,renamed_id;replace(100<=?100+id)with true by(symmetry;apply Nat.leb_le;lia);replace(100+id-100)with id by lia;reflexivity. Qed.
Definition checked:checked_renamed_carry_component source_pair 1 first_component second_component[][6;16]16 second_support renamed_id worker.
Proof.
 destruct certificate as[certified|]eqn:Checked;[exact certified|].
 pose proof actual_source_component_is_certified as Accepted;rewrite Checked in Accepted;discriminate.
Defined.
Example actual_source_yield_is_the_actual_worker_value:
 [ScalarBinding(Bits Index 6)]=singleton_carry_projection 1[ScalarBinding(Bits Index 6);ScalarBinding(Bits Index 6)].
Proof.
 destruct(checked_worker_returns_actual_source_carry source_pair 1 first_component second_component[][6;16]16 second_support renamed_id worker checked
 40 20 Index64 cfg context 2(ScalarType Index)first second(fun _=>None)
 [ScalarBinding(Bits Index 6);ScalarBinding(Bits Index 6)](fun _=>None)[ScalarBinding(Bits Index 6)](fun _=>None)
 ltac:(lia)eq_refl second_entry_agrees pair_source_runs worker_runs)as[Values Rest];exact Values.
Qed.
Print Assumptions checked_worker_returns_actual_source_carry.
Print Assumptions uniform_runtime_carry_projection.

Example decoder_uses_the_actual_second_source_yield:
 match decode_source_carry_component source_pair 1 with
 |Some selected=>source_carry_result _ _ selected=16 /\
   length(source_carry_before _ _ selected)=1
 |None=>False end.
Proof. vm_compute;auto. Qed.
Example decoder_rejects_a_missing_component:
 match decode_source_carry_component source_pair 2 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example decoder_rejects_a_return_terminator:
 match decode_source_carry_component(fold_right RegionDo(RegionEnd ReturnExit[6])first_component)0
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
