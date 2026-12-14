(** Checked floating operations and their shared structured dispatch. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingCompute FloatingConversions FloatingResult FloatingOps StructuredIR StaticTypes StaticOperations StaticStructured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Trace ThreadRank.
Import ListNotations.
Open Scope Z_scope.
Definition half raw := FloatingBinding (FloatBits Binary16 raw).
Definition single raw := FloatingBinding (FloatBits Binary32 raw).
Definition int width raw := ScalarBinding (make_bits Index64 (Integer width) raw).


Example Binary16_constant : eval_floating Index64 (FloatConstant Binary16 15360) []=Returned (half 15360).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_add : eval_floating Index64 (FloatBinary Binary16 NearestEven ComputeAdd) [half 15360;half 16384]=Returned (half 16896).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_multiply : eval_floating Index64 (FloatBinary Binary16 NearestEven ComputeMultiply) [half 15360;half 16384]=Returned (half 16384).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_fma : eval_floating Index64 (FloatFMA Binary16 NearestEven) [half 15360;half 16384;half 15360]=Returned (half 16896).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_compare : eval_floating Index64 (FloatCompare Binary16 FloatOrderedLess) [half 15360;half 16384]=Returned (int W1 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_compare_nan : eval_floating Index64 (FloatCompare Binary16 FloatUnordered) [half 32256;half 16384]=Returned (int W1 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_select_yes : eval_floating Index64 (FloatSelect Binary16) [int W1 1;half 32257;FloatingBinding (FloatPoison Binary16)]=Returned (half 32257).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_select_no : eval_floating Index64 (FloatSelect Binary16) [int W1 0;FloatingBinding (FloatPoison Binary16);half 32257]=Returned (half 32257).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_select_poison : eval_floating Index64 (FloatSelect Binary16) [ScalarBinding (Poison (Integer W1));half 15360;half 16384]=Returned (FloatingBinding (FloatPoison Binary16)).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_binary_poison : eval_floating Index64 (FloatBinary Binary16 NearestEven ComputeAdd) [half 15360;FloatingBinding (FloatPoison Binary16)]=Returned (FloatingBinding (FloatPoison Binary16)).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_compare_poison : eval_floating Index64 (FloatCompare Binary16 FloatAlwaysTrue) [half 15360;FloatingBinding (FloatPoison Binary16)]=Returned (ScalarBinding (Poison (Integer W1))).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_from_integer : eval_floating Index64 (FloatFromInteger true W8 Binary16 NearestEven) [int W8 1]=Returned (half 15360).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_to_integer : eval_floating Index64 (FloatToInteger Binary16 true W8) [half 16896]=Returned (int W8 3).
Proof. vm_compute. reflexivity. Qed.

Example Binary16_to_integer_nan : eval_floating Index64 (FloatToInteger Binary16 true W32) [half 32256]=Returned (ScalarBinding (Poison (Integer W32))).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_constant : eval_floating Index64 (FloatConstant Binary32 1065353216) []=Returned (single 1065353216).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_add : eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd) [single 1065353216;single 1073741824]=Returned (single 1077936128).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_multiply : eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeMultiply) [single 1065353216;single 1073741824]=Returned (single 1073741824).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_fma : eval_floating Index64 (FloatFMA Binary32 NearestEven) [single 1065353216;single 1073741824;single 1065353216]=Returned (single 1077936128).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_compare : eval_floating Index64 (FloatCompare Binary32 FloatOrderedLess) [single 1065353216;single 1073741824]=Returned (int W1 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_compare_nan : eval_floating Index64 (FloatCompare Binary32 FloatUnordered) [single 2143289344;single 1073741824]=Returned (int W1 1).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_select_yes : eval_floating Index64 (FloatSelect Binary32) [int W1 1;single 2143289345;FloatingBinding (FloatPoison Binary32)]=Returned (single 2143289345).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_select_no : eval_floating Index64 (FloatSelect Binary32) [int W1 0;FloatingBinding (FloatPoison Binary32);single 2143289345]=Returned (single 2143289345).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_select_poison : eval_floating Index64 (FloatSelect Binary32) [ScalarBinding (Poison (Integer W1));single 1065353216;single 1073741824]=Returned (FloatingBinding (FloatPoison Binary32)).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_binary_poison : eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd) [single 1065353216;FloatingBinding (FloatPoison Binary32)]=Returned (FloatingBinding (FloatPoison Binary32)).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_compare_poison : eval_floating Index64 (FloatCompare Binary32 FloatAlwaysTrue) [single 1065353216;FloatingBinding (FloatPoison Binary32)]=Returned (ScalarBinding (Poison (Integer W1))).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_from_integer : eval_floating Index64 (FloatFromInteger true W8 Binary32 NearestEven) [int W8 1]=Returned (single 1065353216).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_to_integer : eval_floating Index64 (FloatToInteger Binary32 true W8) [single 1077936128]=Returned (int W8 3).
Proof. vm_compute. reflexivity. Qed.

Example Binary32_to_integer_nan : eval_floating Index64 (FloatToInteger Binary32 true W32) [single 2143289344]=Returned (ScalarBinding (Poison (Integer W32))).
Proof. vm_compute. reflexivity. Qed.

Example extend : eval_floating Index64 (FloatExtend) [half 15360]=Returned (single 1065353216).
Proof. vm_compute. reflexivity. Qed.

Example truncate : eval_floating Index64 (FloatTruncate NearestEven) [single 1065353216]=Returned (half 15360).
Proof. vm_compute. reflexivity. Qed.

Example signed_source : eval_floating Index64 (FloatFromInteger true W8 Binary16 NearestEven) [int W8 255]=Returned (half 48128).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_source : eval_floating Index64 (FloatFromInteger false W8 Binary16 NearestEven) [int W8 255]=Returned (half 23544).
Proof. vm_compute. reflexivity. Qed.

Example invalid_constant : match eval_floating Index64 (FloatConstant Binary16 65536) [] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.

Example cross_format : match eval_floating Index64 (FloatBinary Binary16 NearestEven ComputeAdd) [half 15360;single 1065353216] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.

Example bad_arity : match eval_floating Index64 (FloatFMA Binary16 NearestEven) [half 15360;half 15360] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.

Example integer_as_float : match eval_floating Index64 (FloatExtend) [int W16 15360] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.

Example wrong_integer_width : match eval_floating Index64 (FloatFromInteger false W8 Binary16 NearestEven) [int W16 1] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.

Example invalid_raw : match eval_floating Index64 (FloatSelect Binary16) [int W1 0;half 65536;half 15360] with Unsupported _=>true|_=>false end=true.
Proof. vm_compute. reflexivity. Qed.


Definition fp_env : runtime_environment := fun id =>
  match id with 0%nat=>Some (half 15360) | 1%nat=>Some (half 16384) | 2%nat=>Some (half 15360) | _=>None end.
Definition fp_types : type_environment := fun id =>
  match id with 0%nat | 1%nat | 2%nat=>Some (FloatingType Binary16) | _=>None end.
Definition fp_body := RegionDo (FloatingInstruction 3 (FloatFMA Binary16 NearestEven) [0%nat;1%nat;2%nat])
  (RegionEnd ReturnExit [3%nat]).
Definition fp_cfg : byte_memory_config :=
  {|config_address_width:=fun _=>Index64;config_byte_order:=LittleEndian;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition fp_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition fp_memory : byte_memory := fun _=>None.

Example static_fma_region : check_region Index64 fp_types ReturnExit [FloatingType Binary16] fp_body=true.
Proof. vm_compute. reflexivity. Qed.

Example structured_fma_result : eval_region_in_context 3 Index64 fp_cfg fp_context ReturnExit [FloatingType Binary16] fp_body fp_env fp_memory=Returned ([half 16896],fp_memory).
Proof. vm_compute. reflexivity. Qed.

Example thread_fma_result : match step_thread Index64 fp_cfg fp_context (ThreadRunning ReturnExit [FloatingType Binary16] fp_body fp_env FinishThread) fp_memory with Returned (ThreadRunning _ _ _ env _,_)=>env 3%nat|_=>None end=Some (half 16896).
Proof. vm_compute. reflexivity. Qed.

Example thread_fma_no_memory_event : thread_access Index64 fp_cfg fp_context (ThreadRunning ReturnExit [FloatingType Binary16] fp_body fp_env FinishThread) fp_memory=Returned None.
Proof. vm_compute. reflexivity. Qed.

Example fma_structural_rank : region_weight Index64 fp_body=2.
Proof. vm_compute. reflexivity. Qed.


Example arithmetic_nan_choice : floating_operation_outcome Index64
  (FloatBinary Binary16 NearestEven ComputeAdd) [half 31744;half 64512] (half 65025).
Proof. exists (half 32256);split;[vm_compute;reflexivity|].
  cbn [floating_operation_arithmetic floating_binding_result half].
  split;[reflexivity|apply floating_result_equivb_spec;vm_compute;reflexivity]. Qed.
Example select_cannot_change_nan : ~ floating_operation_outcome Index64
  (FloatSelect Binary16) [int W1 1;half 32257;half 15360] (half 65025).
Proof. intros [reference [H E]];vm_compute in H;inversion H;subst;discriminate. Qed.
