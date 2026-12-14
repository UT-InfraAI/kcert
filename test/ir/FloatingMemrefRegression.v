(** Floating-point views use the shared load, store, cast, and subview instructions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
  FloatingOps StructuredIR StaticTypes StaticOperations StaticStructured MixedOperands.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Trace KernelArguments RuntimeTypedEvents TypedStorage TypedMemref.
From Kcert.Test.ir Require Import TypedMemoryRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition floating_constraints format offset size : memref_constraints :=
  {|constraint_element:=storage_representation (FloatingStorage format);constraint_space:=GlobalSpace;
    constraint_offset:=Some offset;constraint_extents:=[Some size];constraint_strides:=[Some 1];constraint_identity:=false|}.
Definition floating_memref_env format raw : runtime_environment := fun id=>match id with
  | 0%nat=>Some (FloatingMemrefBinding format (typed_view_layout (floating_view format)))
  | 1%nat=>Some (FloatingBinding (FloatBits format raw))
  | 2%nat=>Some (ScalarBinding (Bits Index 0)) | _=>None end.
Definition floating_memref_types format : type_environment := fun id=>match id with
  | 0%nat=>Some (FloatingMemrefType format (floating_constraints format 0 4))
  | 1%nat=>Some (FloatingType format)
  | 2%nat=>Some (ScalarType Index) | _=>None end.
Definition floating_view_program format :=
  RegionDo (CastInstruction 4 0 (floating_constraints format 0 4))
  (RegionDo (SubViewInstruction 5 4 [StaticIndex 1] [StaticIndex 2] [StaticIndex 1] (floating_constraints format 1 2))
  (RegionDo (StoreInstruction 5 1 [2%nat])
  (RegionDo (LoadInstruction 6 5 [2%nat])
  (RegionDo (DimInstruction 7 5 2) (RegionEnd ReturnExit [6%nat]))))).
Definition floating_view_run order format raw :=
  bind_execution (eval_function 8 Index64 (typed_cfg order) typed_ctx [FloatingType format]
    (floating_view_program format) (floating_memref_env format raw) typed_zero_memory)
    (fun '(values,_)=>Returned values).
Example floating_memref_static_all_formats : forall format,
  check_region Index64 (floating_memref_types format) ReturnExit [FloatingType format] (floating_view_program format)=true.
Proof. destruct format;vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_0 :
  floating_view_run LittleEndian Binary16 0=Returned [FloatingBinding (FloatBits Binary16 0)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_1 :
  floating_view_run LittleEndian Binary16 32768=Returned [FloatingBinding (FloatBits Binary16 32768)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_2 :
  floating_view_run LittleEndian Binary16 1=Returned [FloatingBinding (FloatBits Binary16 1)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_3 :
  floating_view_run LittleEndian Binary16 1023=Returned [FloatingBinding (FloatBits Binary16 1023)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_4 :
  floating_view_run LittleEndian Binary16 1024=Returned [FloatingBinding (FloatBits Binary16 1024)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_5 :
  floating_view_run LittleEndian Binary16 15360=Returned [FloatingBinding (FloatBits Binary16 15360)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_6 :
  floating_view_run LittleEndian Binary16 31743=Returned [FloatingBinding (FloatBits Binary16 31743)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_7 :
  floating_view_run LittleEndian Binary16 31744=Returned [FloatingBinding (FloatBits Binary16 31744)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_8 :
  floating_view_run LittleEndian Binary16 64512=Returned [FloatingBinding (FloatBits Binary16 64512)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_9 :
  floating_view_run LittleEndian Binary16 31745=Returned [FloatingBinding (FloatBits Binary16 31745)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_10 :
  floating_view_run LittleEndian Binary16 32256=Returned [FloatingBinding (FloatBits Binary16 32256)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_LittleEndian_11 :
  floating_view_run LittleEndian Binary16 65535=Returned [FloatingBinding (FloatBits Binary16 65535)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_0 :
  floating_view_run BigEndian Binary16 0=Returned [FloatingBinding (FloatBits Binary16 0)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_1 :
  floating_view_run BigEndian Binary16 32768=Returned [FloatingBinding (FloatBits Binary16 32768)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_2 :
  floating_view_run BigEndian Binary16 1=Returned [FloatingBinding (FloatBits Binary16 1)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_3 :
  floating_view_run BigEndian Binary16 1023=Returned [FloatingBinding (FloatBits Binary16 1023)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_4 :
  floating_view_run BigEndian Binary16 1024=Returned [FloatingBinding (FloatBits Binary16 1024)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_5 :
  floating_view_run BigEndian Binary16 15360=Returned [FloatingBinding (FloatBits Binary16 15360)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_6 :
  floating_view_run BigEndian Binary16 31743=Returned [FloatingBinding (FloatBits Binary16 31743)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_7 :
  floating_view_run BigEndian Binary16 31744=Returned [FloatingBinding (FloatBits Binary16 31744)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_8 :
  floating_view_run BigEndian Binary16 64512=Returned [FloatingBinding (FloatBits Binary16 64512)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_9 :
  floating_view_run BigEndian Binary16 31745=Returned [FloatingBinding (FloatBits Binary16 31745)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_10 :
  floating_view_run BigEndian Binary16 32256=Returned [FloatingBinding (FloatBits Binary16 32256)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary16_BigEndian_11 :
  floating_view_run BigEndian Binary16 65535=Returned [FloatingBinding (FloatBits Binary16 65535)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_0 :
  floating_view_run LittleEndian Binary32 0=Returned [FloatingBinding (FloatBits Binary32 0)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_1 :
  floating_view_run LittleEndian Binary32 2147483648=Returned [FloatingBinding (FloatBits Binary32 2147483648)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_2 :
  floating_view_run LittleEndian Binary32 1=Returned [FloatingBinding (FloatBits Binary32 1)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_3 :
  floating_view_run LittleEndian Binary32 8388607=Returned [FloatingBinding (FloatBits Binary32 8388607)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_4 :
  floating_view_run LittleEndian Binary32 8388608=Returned [FloatingBinding (FloatBits Binary32 8388608)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_5 :
  floating_view_run LittleEndian Binary32 1065353216=Returned [FloatingBinding (FloatBits Binary32 1065353216)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_6 :
  floating_view_run LittleEndian Binary32 2139095039=Returned [FloatingBinding (FloatBits Binary32 2139095039)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_7 :
  floating_view_run LittleEndian Binary32 2139095040=Returned [FloatingBinding (FloatBits Binary32 2139095040)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_8 :
  floating_view_run LittleEndian Binary32 4286578688=Returned [FloatingBinding (FloatBits Binary32 4286578688)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_9 :
  floating_view_run LittleEndian Binary32 2139095041=Returned [FloatingBinding (FloatBits Binary32 2139095041)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_10 :
  floating_view_run LittleEndian Binary32 2143289344=Returned [FloatingBinding (FloatBits Binary32 2143289344)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_LittleEndian_11 :
  floating_view_run LittleEndian Binary32 4294967295=Returned [FloatingBinding (FloatBits Binary32 4294967295)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_0 :
  floating_view_run BigEndian Binary32 0=Returned [FloatingBinding (FloatBits Binary32 0)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_1 :
  floating_view_run BigEndian Binary32 2147483648=Returned [FloatingBinding (FloatBits Binary32 2147483648)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_2 :
  floating_view_run BigEndian Binary32 1=Returned [FloatingBinding (FloatBits Binary32 1)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_3 :
  floating_view_run BigEndian Binary32 8388607=Returned [FloatingBinding (FloatBits Binary32 8388607)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_4 :
  floating_view_run BigEndian Binary32 8388608=Returned [FloatingBinding (FloatBits Binary32 8388608)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_5 :
  floating_view_run BigEndian Binary32 1065353216=Returned [FloatingBinding (FloatBits Binary32 1065353216)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_6 :
  floating_view_run BigEndian Binary32 2139095039=Returned [FloatingBinding (FloatBits Binary32 2139095039)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_7 :
  floating_view_run BigEndian Binary32 2139095040=Returned [FloatingBinding (FloatBits Binary32 2139095040)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_8 :
  floating_view_run BigEndian Binary32 4286578688=Returned [FloatingBinding (FloatBits Binary32 4286578688)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_9 :
  floating_view_run BigEndian Binary32 2139095041=Returned [FloatingBinding (FloatBits Binary32 2139095041)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_10 :
  floating_view_run BigEndian Binary32 2143289344=Returned [FloatingBinding (FloatBits Binary32 2143289344)].
Proof. vm_compute;reflexivity. Qed.

Example floating_view_Binary32_BigEndian_11 :
  floating_view_run BigEndian Binary32 4294967295=Returned [FloatingBinding (FloatBits Binary32 4294967295)].
Proof. vm_compute;reflexivity. Qed.

Example floating_entry_scalar : forall format,
  check_argument Index64 (typed_cfg LittleEndian) typed_zero_memory (FloatingType format) (FloatingBinding (FloatBits format 1))=true.
Proof. destruct format;vm_compute;reflexivity. Qed.
Example floating_entry_view : forall format,
  check_argument Index64 (typed_cfg LittleEndian) typed_zero_memory (FloatingMemrefType format (floating_constraints format 0 4))
    (FloatingMemrefBinding format (typed_view_layout (floating_view format)))=true.
Proof. destruct format;vm_compute;reflexivity. Qed.
Example floating_entry_poison_rejected : forall format,
  check_argument Index64 (typed_cfg LittleEndian) typed_zero_memory (FloatingType format) (FloatingBinding (FloatPoison format))=false.
Proof. reflexivity. Qed.
Example floating_wrong_format_rejected :
  eval_runtime_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    (FloatingMemrefBinding Binary16 (typed_layout Store16)) [Bits Index 0] (FloatingBinding (FloatBits Binary32 1))=
  Unsupported "floating store format or representation".
Proof. vm_compute;reflexivity. Qed.
Example floating_integer_value_rejected :
  eval_runtime_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    (FloatingMemrefBinding Binary16 (typed_layout Store16)) [Bits Index 0] (ScalarBinding (Bits (Integer W16) 1))=
  Unsupported "memref store operand interpretation".
Proof. vm_compute;reflexivity. Qed.
Example floating_poison_store_rejected :
  eval_runtime_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    (FloatingMemrefBinding Binary16 (typed_layout Store16)) [Bits Index 0] (FloatingBinding (FloatPoison Binary16))=
  Unsupported "poison storage is excluded from the baseline".
Proof. vm_compute;reflexivity. Qed.
Example floating_wrong_width_load_rejected :
  eval_runtime_memref_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    (FloatingMemrefBinding Binary16 (typed_layout Store32)) [Bits Index 0]=Unsupported "memref interpretation or width".
Proof. vm_compute;reflexivity. Qed.
Example floating_invalid_store_bits_rejected :
  eval_runtime_memref_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    (FloatingMemrefBinding Binary16 (typed_layout Store16)) [Bits Index 0] (FloatingBinding (FloatBits Binary16 65536))=
  Unsupported "floating store format or representation".
Proof. vm_compute;reflexivity. Qed.
Example floating_integer_load_static_distinct :
  primitive_signature Index64 (floating_memref_types Binary32) (LoadInstruction 6 0 [2%nat])=
    Some ([6%nat],[FloatingType Binary32]).
Proof. vm_compute;reflexivity. Qed.
Example floating_reinterpretation_static_rejected :
  primitive_signature Index64 (floating_memref_types Binary16)
    (CastInstruction 6 0 (floating_constraints Binary32 0 4))=None.
Proof. vm_compute;reflexivity. Qed.
