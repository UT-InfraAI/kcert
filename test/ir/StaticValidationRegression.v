From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding MixedOperands StructuredIR StaticTypes StaticOperations StaticStructured.
From Kcert.Spec.machine Require Import Memref ByteEncoding LaunchContext.
From Kcert.Spec.target Require Import Barrier.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition i1:=ScalarType (Integer W1).
Definition i8:=ScalarType (Integer W8).
Definition i32:=ScalarType (Integer W32).
Definition ix:=ScalarType Index.
Definition view16 : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
     constraint_extents:=[Some 16];constraint_strides:=[Some 1] |}.
Definition view8 : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 4;
     constraint_extents:=[Some 8];constraint_strides:=[Some 1] |}.
Definition dynamic_view : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=None;
     constraint_extents:=[None];constraint_strides:=[None] |}.
Definition shared_view : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=WorkgroupSpace;constraint_offset:=Some 0;
     constraint_extents:=[Some 16];constraint_strides:=[Some 1] |}.
Definition rank0_view : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
     constraint_extents:=[];constraint_strides:=[] |}.
Definition wrong_stride : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 4;
     constraint_extents:=[Some 8];constraint_strides:=[Some 2] |}.
Definition env : type_environment := fun id=>match id with
  | 0%nat | 1%nat=>Some i32 | 2%nat=>Some i1 | 3%nat=>Some ix | 4%nat=>Some i8
  | 5%nat=>Some (MemrefType view16) | _=>None end.
Definition accepted instruction : bool := match check_instruction Index64 env instruction with Some _=>true | None=>false end.
Definition sop instruction operands result : scalar_operation :=
  {| scalar_instruction:=instruction;scalar_operands:=operands;scalar_result:=result;scalar_properties:=[] |}.
Example binary_schemas : forallb (fun op=>accepted (ScalarInstruction 100 (sop (Binary op) [Integer W32;Integer W32] (Integer W32)) [0;1]%nat))
  [Add;Sub;Mul;DivS;DivU;RemS;RemU;And;Or;Xor;ShiftLeft;ShiftRightS;ShiftRightU]=true.
Proof. vm_compute;reflexivity. Qed.
Example comparison_schemas : forallb (fun p=>accepted (ScalarInstruction 100 (sop (Compare p) [Integer W32;Integer W32] (Integer W1)) [0;1]%nat))
  [Eq;Ne;SLt;SLe;SGt;SGe;ULt;ULe;UGt;UGe]=true.
Proof. vm_compute;reflexivity. Qed.
Example cast_schemas : forallb accepted
  [ScalarInstruction 100 (sop (Cast ExtendS) [Integer W8] (Integer W32)) [4]%nat;
   ScalarInstruction 100 (sop (Cast ExtendU) [Integer W8] (Integer W32)) [4]%nat;
   ScalarInstruction 100 (sop (Cast Truncate) [Integer W32] (Integer W8)) [0]%nat;
   ScalarInstruction 100 (sop (Cast IndexCastS) [Index] (Integer W32)) [3]%nat;
   ScalarInstruction 100 (sop (Cast IndexCastU) [Integer W32] Index) [0]%nat]=true.
Proof. vm_compute;reflexivity. Qed.
Example select_schema : accepted (ScalarInstruction 100 (sop Select [Integer W1;Integer W32;Integer W32] (Integer W32)) [2;0;1]%nat)=true.
Proof. vm_compute;reflexivity. Qed.
Example constant_schema : accepted (ScalarInstruction 100 (sop (Constant 42) [] (Integer W32)) [])=true.
Proof. vm_compute;reflexivity. Qed.
Example operand_width_mismatch : accepted (ScalarInstruction 100 (sop (Binary Add) [Integer W32;Integer W32] (Integer W32)) [0;4]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_operand : accepted (ScalarInstruction 100 (sop (Binary Add) [Integer W32;Integer W32] (Integer W32)) [0;99]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_result : accepted (ScalarInstruction 0 (sop (Constant 42) [] (Integer W32)) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_constant : accepted (ScalarInstruction 100 (sop (Constant 256) [] (Integer W8)) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_scalar : accepted (ScalarInstruction 100 (sop (UnknownScalar "arith.not_selected") [] Index) [])=false.
Proof. vm_compute;reflexivity. Qed.
Example memory_schemas : forallb accepted [LoadInstruction 100 5 [3]%nat;StoreInstruction 5 0 [3]%nat;DimInstruction 100 5 3]=true.
Proof. vm_compute;reflexivity. Qed.
Example load_rank_mismatch : accepted (LoadInstruction 100 5 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example index_width_mismatch : accepted (LoadInstruction 100 5 [0]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example store_element_mismatch : accepted (StoreInstruction 5 4 [3]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_cast : accepted (CastInstruction 100 5 dynamic_view)=true.
Proof. vm_compute;reflexivity. Qed.
Example known_cast_mismatch : accepted (CastInstruction 100 5 view8)=false.
Proof. vm_compute;reflexivity. Qed.
Example address_space_cast : accepted (CastInstruction 100 5 shared_view)=false.
Proof. vm_compute;reflexivity. Qed.
Example static_subview : accepted (SubViewInstruction 100 5 [StaticIndex 4] [StaticIndex 8] [StaticIndex 1] view8)=true.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_subview : accepted (SubViewInstruction 100 5 [DynamicIndex 3] [DynamicIndex 3] [StaticIndex 1] dynamic_view)=true.
Proof. vm_compute;reflexivity. Qed.
Example subview_inferred_stride_mismatch : accepted (SubViewInstruction 100 5 [StaticIndex 4] [StaticIndex 8] [StaticIndex 1] wrong_stride)=false.
Proof. vm_compute;reflexivity. Qed.
Example rank_reducing_subview : accepted (SubViewInstruction 100 5 [StaticIndex 0] [StaticIndex 1] [StaticIndex 1] rank0_view)=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_subview_offset : accepted (SubViewInstruction 100 5 [StaticIndex (-1)] [StaticIndex 8] [StaticIndex 1] dynamic_view)=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_subview_step : accepted (SubViewInstruction 100 5 [StaticIndex 0] [StaticIndex 8] [StaticIndex 0] dynamic_view)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_dynamic_subview_type : accepted (SubViewInstruction 100 5 [DynamicIndex 0] [StaticIndex 8] [StaticIndex 1] dynamic_view)=false.
Proof. vm_compute;reflexivity. Qed.
Definition identity : gpu_identity_operation :=
  {| identity_kind:=GpuThreadId;identity_axis:=AxisY;identity_result:=Index;identity_operands:=[];identity_properties:=[] |}.
Definition barrier : barrier_operation :=
  {| barrier_site:=7%N;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[] |}.
Example gpu_schemas : forallb accepted [GpuIdentityInstruction 100 identity [];BarrierInstruction barrier []]=true.
Proof. vm_compute;reflexivity. Qed.
Example identity_operands_rejected : accepted (GpuIdentityInstruction 100 identity [3]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example barrier_operands_rejected : accepted (BarrierInstruction barrier [3]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_instruction : accepted (UnsupportedInstruction "func.call")=false.
Proof. vm_compute;reflexivity. Qed.
Definition yield32:=RegionEnd YieldExit [0]%nat.
Definition yes32:=RegionDo (ScalarInstruction 10 (sop (Constant 42) [] (Integer W32)) []) (RegionEnd YieldExit [10]%nat).
Example if_schemas : accepted (IfInstruction 2 [100]%nat [i32] yes32 yield32)=true.
Proof. vm_compute;reflexivity. Qed.
Example invalid_unselected_branch : accepted (IfInstruction 2 [100]%nat [i32] yes32 (RegionEnd YieldExit [4]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_condition_type : accepted (IfInstruction 0 [100]%nat [i32] yes32 yield32)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_nested_terminator : accepted (IfInstruction 2 [100]%nat [i32] yes32 (RegionEnd ReturnExit [0]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_if_results : accepted (IfInstruction 2 [100;100]%nat [i32;i32] (RegionEnd YieldExit [0;1]%nat) (RegionEnd YieldExit [0;1]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example branch_local_scope : check_region Index64 env ReturnExit [i32]
  (RegionDo (IfInstruction 2 [100]%nat [i32] yes32 yield32) (RegionEnd ReturnExit [10]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example forward_reference : check_region Index64 env ReturnExit [i32]
  (RegionDo (ScalarInstruction 101 (sop (Binary Add) [Integer W32;Integer W32] (Integer W32)) [0;100]%nat)
  (RegionDo (ScalarInstruction 100 (sop (Constant 42) [] (Integer W32)) []) (RegionEnd ReturnExit [101]%nat)))=false.
Proof. vm_compute;reflexivity. Qed.
Definition loopview := ForInstruction 3 3 3 10 [11]%nat [5]%nat [100]%nat [MemrefType view16]
  (RegionDo (LoadInstruction 12 11 [10]%nat) (RegionEnd YieldExit [11]%nat)).
Example memref_carried_loop : accepted loopview=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_wrong_yield_type : accepted (ForInstruction 3 3 3 10 [11]%nat [5]%nat [100]%nat [MemrefType view16] (RegionEnd YieldExit [0]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_duplicate_arguments : accepted (ForInstruction 3 3 3 10 [10]%nat [5]%nat [100]%nat [MemrefType view16] (RegionEnd YieldExit [10]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_bad_initial : accepted (ForInstruction 3 3 3 10 [11]%nat [0]%nat [100]%nat [MemrefType view16] (RegionEnd YieldExit [11]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_scope : check_region Index64 env ReturnExit [i32]
  (RegionDo loopview (RegionEnd ReturnExit [12]%nat))=false.
Proof. vm_compute;reflexivity. Qed.
Example validated_function : validate_function_body Index64 [0;1]%nat [i32;ix] [i32]
  (RegionDo (ScalarInstruction 2 (sop (Binary Add) [Integer W32;Integer W32] (Integer W32)) [0;0]%nat) (RegionEnd ReturnExit [2]%nat))=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_parameters : validate_function_body Index64 [0;0]%nat [i32;ix] [] (RegionEnd ReturnExit [])=false.
Proof. vm_compute;reflexivity. Qed.
Example function_wrong_return : validate_function_body Index64 [0]%nat [i8] [i32] (RegionEnd ReturnExit [0]%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Definition oversized_type : memref_constraints :=
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some (2^31);
     constraint_extents:=[Some 16];constraint_strides:=[Some 1] |}.
Example portable_index_contract : memref_type_validb Index32 oversized_type=false /\ memref_type_validb Index64 oversized_type=true.
Proof. vm_compute;split;reflexivity. Qed.
Example admitted_body_has_relational_proof :
  exists typed_env,fresh_type_bindings empty_type_environment [0;1]%nat [i32;ix] typed_env /\
    type_environment_valid Index64 typed_env /\ region_typed Index64 typed_env ReturnExit [i32]
    (RegionDo (ScalarInstruction 2 (sop (Binary Add) [Integer W32;Integer W32] (Integer W32)) [0;0]%nat) (RegionEnd ReturnExit [2]%nat)).
Proof. pose proof (validate_function_body_sound _ _ _ _ _ validated_function) as [_ [_ H]];exact H. Qed.
