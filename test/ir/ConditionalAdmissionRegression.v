(** * Typed readonly conditionals: serial completion, lazy selection, and freshness. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingMode FloatingOps RuntimeBinding StructuredIR SequenceAdmission
  ScalarSemantics ExecutionOutcome NormalizedTypes NormalizedPrimitive NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref.
From Kcert.Analyses Require Import admission.AdmissionRegistry admission.AdmissionCertificate admission.ConditionalAdmission readonly.ReadonlyRegion base.ArithmeticObservation.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition ci_facts:admission_facts := [(0%nat,AdmissionScalar (Integer W1));(1%nat,AdmissionScalar (Integer W32))].
Definition ci_types := [ScalarType (Integer W32)].
Definition ci_yes := RegionEnd YieldExit [1%nat].
Definition ci_no := RegionEnd YieldExit [1%nat].
Definition ci_program := RegionDo (IfInstruction 0 [2%nat] ci_types ci_yes ci_no) (RegionEnd ReturnExit []).
Definition ci_accepted facts body := match certify_value_region default_admission_rules Index64 ReturnExit facts [] [] 0 body with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end.
Example ci_scalar_accepted : ci_accepted ci_facts ci_program=true.
Proof. vm_compute;reflexivity. Qed.
Example ci_fp16_accepted : ci_accepted [(0%nat,AdmissionScalar (Integer W1));(1%nat,AdmissionFloating Binary16)]
  (RegionDo (IfInstruction 0 [2%nat] [FloatingType Binary16] ci_yes ci_no) (RegionEnd ReturnExit []))=true.
Proof. vm_compute;reflexivity. Qed.
Example ci_nonfresh_result_refused : ci_accepted ci_facts
  (RegionDo (IfInstruction 0 [1%nat] ci_types ci_yes ci_no) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example ci_wrong_condition_refused : ci_accepted ci_facts
  (RegionDo (IfInstruction 1 [2%nat] ci_types ci_yes ci_no) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example ci_wrong_branch_result_refused : ci_accepted ci_facts
  (RegionDo (IfInstruction 0 [2%nat] ci_types ci_yes (RegionEnd YieldExit [0%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example ci_missing_branch_result_refused : ci_accepted ci_facts
  (RegionDo (IfInstruction 0 [2%nat] ci_types ci_yes (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example ci_multiple_results_refused : readonly_typed_ifb [ScalarType (Integer W32);ScalarType (Integer W32)] ci_yes ci_no=false.
Proof. reflexivity. Qed.
Example ci_store_branch_refused : readonly_typed_ifb ci_types
  (RegionDo (StoreInstruction 3 1 [4%nat]) ci_yes) ci_no=false.
Proof. reflexivity. Qed.
Definition ci_const ty z : scalar_operation := {|scalar_instruction:=Constant z;scalar_operands:=[];scalar_result:=ty;scalar_properties:=[]|}.
Definition ci_scoped := RegionDo (IfInstruction 0 [2%nat] ci_types
  (RegionDo (ScalarInstruction 3 (ci_const (Integer W32) 19) []) (RegionEnd YieldExit [3%nat]))
  (RegionDo (ScalarInstruction 3 (ci_const (Integer W32) 23) []) (RegionEnd YieldExit [3%nat])))
  (RegionEnd ReturnExit [2%nat]).
Example ci_sibling_binding_reuse_accepted : match certify_value_region default_admission_rules Index64 ReturnExit ci_facts ci_types [] 0 ci_scoped with
  | AdmissionAccepted _=>true | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example ci_branch_binding_escape_refused : ci_accepted ci_facts
  (RegionDo (IfInstruction 0 [2%nat] ci_types
    (RegionDo (ScalarInstruction 3 (ci_const (Integer W32) 19) []) (RegionEnd YieldExit [3%nat])) ci_no)
    (RegionDo (ScalarInstruction 4 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|} [3%nat;1%nat]) (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.
Definition ci_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
  config_alignment:=fun w=>Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition ci_ctx : access_context := {|context_block:=0;context_thread:=0|}.
Definition ci_memory : byte_memory := fun _=>None.
Definition ci_env flag : runtime_environment := fun id=>match id with
  | 0%nat=>Some (ScalarBinding (Bits (Integer W1) flag))
  | 1%nat=>Some (ScalarBinding (Bits (Integer W32) 41)) | _=>None end.
Definition ci_values body flag := bind_execution (eval_function 5 Index64 ci_cfg ci_ctx ci_types body (ci_env flag) ci_memory)
  (fun '(values,_)=>Returned values).
Definition ci_failing := RegionDo (UnsupportedInstruction "unselected") ci_yes.
Example ci_true_is_lazy : ci_values
  (RegionDo (IfInstruction 0 [2%nat] ci_types ci_yes ci_failing) (RegionEnd ReturnExit [2%nat])) 1=
  Returned [ScalarBinding (Bits (Integer W32) 41)].
Proof. vm_compute;reflexivity. Qed.
Example ci_false_is_lazy : ci_values
  (RegionDo (IfInstruction 0 [2%nat] ci_types ci_failing ci_no) (RegionEnd ReturnExit [2%nat])) 0=
  Returned [ScalarBinding (Bits (Integer W32) 41)].
Proof. vm_compute;reflexivity. Qed.
Example ci_selected_failure_kept : ci_values
  (RegionDo (IfInstruction 0 [2%nat] ci_types ci_failing ci_no) (RegionEnd ReturnExit [2%nat])) 1=Unsupported "unselected".
Proof. vm_compute;reflexivity. Qed.
Definition ci_op name operands results attrs count : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attrs;
    primitive_region_count:=count;primitive_static_site:=0%N|}.
Definition ci_if := ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [(2%nat,NormalizedInteger 32 Signless)] [] 2.
Example ci_print_shape_accepted : normalized_if_shapeb ci_if=true.
Proof. reflexivity. Qed.
Example ci_print_wrong_region_count_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [(2%nat,NormalizedInteger 32 Signless)] [] 1)=false.
Proof. reflexivity. Qed.
Example ci_print_bad_condition_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 32 Signless)] [(2%nat,NormalizedInteger 32 Signless)] [] 2)=false.
Proof. reflexivity. Qed.
Example ci_print_bad_arity_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [] [] 2)=false.
Proof. reflexivity. Qed.
Example ci_print_store_refused : normalized_readonly_primitiveb (ci_op "memref.store" [] [] [] 0)=false.
Proof. reflexivity. Qed.
Example ci_print_barrier_refused : normalized_readonly_primitiveb (ci_op "gpu.barrier" [] [] [] 0)=false.
Proof. reflexivity. Qed.
Example ci_print_extra_attribute_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [(2%nat,NormalizedInteger 32 Signless)] [("extra",UnsupportedAttribute "extra")] 2)=false.
Proof. reflexivity. Qed.
Example ci_print_memref_result_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [(2%nat,NormalizedMemref 32 GlobalSpace [Some 1] NormalizedIdentity)] [] 2)=false.
Proof. reflexivity. Qed.
Example ci_print_signed_result_refused : normalized_if_shapeb
  (ci_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)] [(2%nat,NormalizedInteger 32 Signed)] [] 2)=false.
Proof. reflexivity. Qed.

Definition ci_fp_arithmetic := RegionDo (FloatingInstruction 4 (FloatFMA Binary16 NearestEven) [1%nat;1%nat;1%nat]) (RegionEnd YieldExit [4%nat]).
Example ci_detect_arithmetic_yes : region_has_binary_arithmetic (RegionDo (IfInstruction 0 [2%nat] [FloatingType Binary16] ci_fp_arithmetic ci_yes) (RegionEnd ReturnExit []))=true.
Proof. reflexivity. Qed.
Example ci_detect_arithmetic_no : region_has_binary_arithmetic (RegionDo (IfInstruction 0 [2%nat] [FloatingType Binary16] ci_yes ci_fp_arithmetic) (RegionEnd ReturnExit []))=true.
Proof. reflexivity. Qed.
Example ci_detect_arithmetic_following : region_has_binary_arithmetic (RegionDo (IfInstruction 0 [2%nat] ci_types ci_yes ci_no) ci_fp_arithmetic)=true.
Proof. reflexivity. Qed.
Example ci_readonly_selection_is_exact_storage : region_has_binary_arithmetic ci_program=false.
Proof. reflexivity. Qed.
Example ci_branch_arithmetic_descriptor_refused : derive_arithmetic_observation Index64 []
  (RegionDo (IfInstruction 0 [2%nat] [FloatingType Binary16] ci_fp_arithmetic ci_yes) (RegionEnd ReturnExit []))=None.
Proof. reflexivity. Qed.
