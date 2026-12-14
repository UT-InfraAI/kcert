(** Checked SSA scheduling premises and structural correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import readonly.ReadonlyScheduling memory.LoadSchedulingCheck.
Import ListNotations.
Open Scope nat_scope.
Definition read_schedule_constant := ScalarInstruction 5
  {|scalar_instruction:=Constant 1%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition read_schedule_use := ScalarInstruction 5
  {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [4;2].
Definition read_schedule_load := LoadInstruction 4 0 [2].
Definition read_schedule_end := RegionEnd ReturnExit [].
Definition read_schedule_before instruction := RegionDo instruction (RegionDo read_schedule_load read_schedule_end).
Definition read_schedule_after instruction := RegionDo read_schedule_load (RegionDo instruction read_schedule_end).
Definition read_schedule_loop body := RegionDo (ForInstruction 6 7 8 9 [] [] [] [] body) read_schedule_end.
Example read_schedule_independent_pure : load_scheduling_path_check [0]
  (read_schedule_before read_schedule_constant) (read_schedule_after read_schedule_constant)=true.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_ordinary_read_aliases : load_scheduling_path_check [0]
  (read_schedule_before (LoadInstruction 3 0 [2])) (read_schedule_after (LoadInstruction 3 0 [2]))=true.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_consumed_load_result : load_scheduling_path_check [0]
  (read_schedule_before read_schedule_use) (read_schedule_after read_schedule_use)=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_defined_index : load_scheduling_path_check [0]
  (read_schedule_before (ScalarInstruction 2 {|scalar_instruction:=Constant 1%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []))
  (read_schedule_after (ScalarInstruction 2 {|scalar_instruction:=Constant 1%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []))=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_defined_view : readonly_independence_check (LoadInstruction 0 1 [2]) read_schedule_load=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_duplicate_result : readonly_independence_check (LoadInstruction 4 0 [2]) read_schedule_load=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_store_refused : load_scheduling_path_check [0]
  (read_schedule_before (StoreInstruction 1 3 [2])) (read_schedule_after (StoreInstruction 1 3 [2]))=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_pure_pair : readonly_scheduling_path_check false [0]
  (RegionDo read_schedule_constant (RegionDo (ScalarInstruction 10 {|scalar_instruction:=Constant 2%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []) read_schedule_end))
  (RegionDo (ScalarInstruction 10 {|scalar_instruction:=Constant 2%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []) (RegionDo read_schedule_constant read_schedule_end))=true.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_load_mode_requires_load : readonly_crossing_check true read_schedule_load read_schedule_constant=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_changed_tail : load_scheduling_path_check [0]
  (read_schedule_before read_schedule_constant) (RegionDo read_schedule_load (RegionDo read_schedule_constant (RegionEnd ReturnExit [4])))=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_changed_load : load_scheduling_path_check [0]
  (read_schedule_before read_schedule_constant) (RegionDo (LoadInstruction 4 1 [2]) (RegionDo read_schedule_constant read_schedule_end))=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_nested : load_scheduling_path_check [0;0]
  (read_schedule_loop (read_schedule_before read_schedule_constant)) (read_schedule_loop (read_schedule_after read_schedule_constant))=true.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_two_nested : load_scheduling_path_check [0;0;0]
  (read_schedule_loop (read_schedule_loop (read_schedule_before read_schedule_constant)))
  (read_schedule_loop (read_schedule_loop (read_schedule_after read_schedule_constant)))=true.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_changed_loop : load_scheduling_path_check [0;0]
  (read_schedule_loop (read_schedule_before read_schedule_constant))
  (RegionDo (ForInstruction 6 10 8 9 [] [] [] [] (read_schedule_after read_schedule_constant)) read_schedule_end)=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_empty_path : load_scheduling_path_check []
  (read_schedule_before read_schedule_constant) (read_schedule_after read_schedule_constant)=false.
Proof. vm_compute;reflexivity. Qed.
Example read_schedule_loop_crossing : load_scheduling_path_check [0]
  (read_schedule_before (ForInstruction 6 7 8 9 [] [] [] [] read_schedule_end))
  (read_schedule_after (ForInstruction 6 7 8 9 [] [] [] [] read_schedule_end))=false.
Proof. vm_compute;reflexivity. Qed.
