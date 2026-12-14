(** Exact zero aliases and checked nested-loop index substitution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import memory.ZeroIndexFacts memory.ZeroIndexRewrite.
Import ListNotations.
Open Scope nat_scope.
Definition zero_test_facts := {|zero_index_ids:=[0];zero_index_aliases:=[(2,1)]|}.
Example zero_poison_add : forall iw,
  eval_scalar iw (zero_index_add []) [Poison Index;make_bits iw Index 0]=Returned (Poison Index).
Proof. intros [];vm_compute;reflexivity. Qed.
Example zero_32_max : eval_scalar Index32 (zero_index_add [])
  [Bits Index 4294967295%Z;make_bits Index32 Index 0]=Returned (Bits Index 4294967295%Z).
Proof. vm_compute;reflexivity. Qed.
Example zero_64_max : eval_scalar Index64 (zero_index_add [OverflowFlags false false])
  [Bits Index 18446744073709551615%Z;make_bits Index64 Index 0]=Returned (Bits Index 18446744073709551615%Z).
Proof. vm_compute;reflexivity. Qed.
Example zero_alias_accept : zero_index_equal_check zero_test_facts 2 1=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_missing_refuse : zero_index_equal_check empty_zero_index_facts 2 1=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_wrong_base_refuse : zero_index_equal_check zero_test_facts 2 3=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_changed_view_refuse : zero_index_memory_check zero_test_facts (LoadInstruction 4 5 [2]) (LoadInstruction 4 6 [1])=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_changed_result_refuse : zero_index_memory_check zero_test_facts (LoadInstruction 4 5 [2]) (LoadInstruction 6 5 [1])=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_changed_value_refuse : zero_index_memory_check zero_test_facts (StoreInstruction 5 4 [2]) (StoreInstruction 5 6 [1])=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_rank_refuse : zero_index_memory_check zero_test_facts (LoadInstruction 4 5 [2;2]) (LoadInstruction 4 5 [1;1])=false.
Proof. vm_compute;reflexivity. Qed.
Definition zero_test_inner index := RegionDo (ScalarInstruction 11 (zero_index_add []) [10;0])
  (RegionDo (LoadInstruction 12 5 [index]) (RegionEnd YieldExit [13])).
Definition zero_test_body index := RegionDo (ScalarInstruction 0 zero_index_constant [])
  (RegionDo (ForInstruction 1 2 3 6 [] [] [] []
    (RegionDo (ForInstruction 1 2 3 10 [13] [4] [14] [FloatingType Binary16] (zero_test_inner index))
      (RegionEnd YieldExit []))) (RegionEnd ReturnExit [])).
Example zero_nested_checked : zero_index_path_check empty_zero_index_facts [1;0;1]
  (zero_test_body 11) (zero_test_body 10)=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_nested_complete : forall fuel iw cfg context env memory values final,
  eval_region_in_context fuel iw cfg context ReturnExit [] (zero_test_body 11) env memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (zero_test_body 10) env memory=Returned (values,final).
Proof.
  intros;exact (checked_zero_index_rewrite_complete _ [1;0;1] _ zero_nested_checked fuel iw cfg context ReturnExit [] env memory values final H).
Qed.
Example zero_changed_loop_bound_refuse : zero_index_path_check empty_zero_index_facts [1;0;1] (zero_test_body 11)
  (RegionDo (ScalarInstruction 0 zero_index_constant [])
    (RegionDo (ForInstruction 1 9 3 6 [] [] [] [] (RegionEnd YieldExit [])) (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_local_facts_do_not_escape : zero_index_path_check empty_zero_index_facts [1]
  (RegionDo (ForInstruction 1 2 3 6 [] [] [] [] (RegionDo (ScalarInstruction 0 zero_index_constant []) (RegionEnd YieldExit [])))
    (RegionDo (LoadInstruction 12 5 [11]) (RegionEnd ReturnExit [])))
  (RegionDo (ForInstruction 1 2 3 6 [] [] [] [] (RegionDo (ScalarInstruction 0 zero_index_constant []) (RegionEnd YieldExit [])))
    (RegionDo (LoadInstruction 12 5 [10]) (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
