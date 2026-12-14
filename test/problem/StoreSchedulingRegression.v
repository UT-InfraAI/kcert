(** Structural and premise checks for the shared store-scheduling consumer. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments memory.StoreSchedulingFacts memory.StoreSchedulingCheck.
Import ListNotations.
Open Scope nat_scope.
Definition schedule_parameters := [(0%nat,MemrefType (rank_one_constraints Store16 8%Z));(1%nat,MemrefType (rank_one_constraints Store16 8%Z));
  (2%nat,ScalarType Index)].
Definition schedule_schema separations : input_contract_schema :=
  {|contract_scalars:=[];contract_buffers:=[];contract_separations:=separations|}.
Definition schedule_constant := ScalarInstruction 5 {|scalar_instruction:=Constant 1%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition schedule_write := StoreInstruction 1 3 [2].
Definition schedule_read := LoadInstruction 4 0 [2].
Definition schedule_end := RegionEnd ReturnExit [].
Definition schedule_before instruction := RegionDo schedule_write (RegionDo instruction schedule_end).
Definition schedule_after instruction := RegionDo instruction (RegionDo schedule_write schedule_end).
Definition schedule_loop body := RegionDo (ForInstruction 6 7 8 9 [] [] [] [] body) schedule_end.

Example schedule_pure_without_separation : store_scheduling_path_check schedule_parameters (schedule_schema []) [0]
  (schedule_before schedule_constant) (schedule_after schedule_constant)=true.
Proof. vm_compute;reflexivity. Qed.
Example schedule_separate_read : store_scheduling_path_check schedule_parameters (schedule_schema [(0,1)]) [0]
  (schedule_before schedule_read) (schedule_after schedule_read)=true.
Proof. vm_compute;reflexivity. Qed.
Example schedule_reverse_separation : store_scheduling_path_check schedule_parameters (schedule_schema [(1,0)]) [0]
  (schedule_before schedule_read) (schedule_after schedule_read)=true.
Proof. vm_compute;reflexivity. Qed.
Example schedule_missing_separation : store_scheduling_path_check schedule_parameters (schedule_schema []) [0]
  (schedule_before schedule_read) (schedule_after schedule_read)=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_same_allocation_argument : store_crossing_check schedule_parameters (schedule_schema [(0,1)]) 1 (LoadInstruction 4 1 [2])=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_derived_view_requires_more_evidence : store_crossing_check schedule_parameters (schedule_schema [(0,1)]) 1 (LoadInstruction 4 12 [2])=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_store_store_refused : store_scheduling_path_check schedule_parameters (schedule_schema [(0,1)]) [0]
  (schedule_before (StoreInstruction 1 4 [2])) (schedule_after (StoreInstruction 1 4 [2]))=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_empty_path_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) []
  (schedule_before schedule_constant) (schedule_after schedule_constant)=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_out_of_range_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) [3]
  (schedule_before schedule_constant) (schedule_after schedule_constant)=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_changed_store_value_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) [0]
  (schedule_before schedule_constant) (RegionDo schedule_constant (RegionDo (StoreInstruction 1 4 [2]) schedule_end))=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_changed_tail_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) [0]
  (schedule_before schedule_constant) (RegionDo schedule_constant (RegionDo schedule_write (RegionEnd ReturnExit [3])))=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_nested_site : store_scheduling_path_check schedule_parameters (schedule_schema [(0,1)]) [0;0]
  (schedule_loop (schedule_before schedule_read)) (schedule_loop (schedule_after schedule_read))=true.
Proof. vm_compute;reflexivity. Qed.
Example schedule_two_nested_sites : store_scheduling_path_check schedule_parameters (schedule_schema [(0,1)]) [0;0;0]
  (schedule_loop (schedule_loop (schedule_before schedule_read))) (schedule_loop (schedule_loop (schedule_after schedule_read)))=true.
Proof. vm_compute;reflexivity. Qed.
Example schedule_changed_loop_bound_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) [0;0]
  (schedule_loop (schedule_before schedule_constant))
  (RegionDo (ForInstruction 6 10 8 9 [] [] [] [] (schedule_after schedule_constant)) schedule_end)=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_cross_loop_refused : store_scheduling_path_check schedule_parameters (schedule_schema []) [0]
  (schedule_before (ForInstruction 6 7 8 9 [] [] [] [] schedule_end))
  (schedule_after (ForInstruction 6 7 8 9 [] [] [] [] schedule_end))=false.
Proof. vm_compute;reflexivity. Qed.
Example schedule_prefix_preserved : store_scheduling_path_check schedule_parameters (schedule_schema [(0,1)]) [1]
  (RegionDo schedule_constant (schedule_before schedule_read)) (RegionDo schedule_constant (schedule_after schedule_read))=true.
Proof. vm_compute;reflexivity. Qed.
