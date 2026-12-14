(** Floating-point data transport through the actual shared region and thread interpreters. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR StaticTypes StaticStructured ScalarOps NormalizedTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref FloatingSSA
  LaunchContext ThreadStep ThreadCorrespondence KernelArguments.
From Kcert.Test.ir Require Import TypedMemoryRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition fp_env : runtime_environment := fun id => match id with
  | 1%nat => Some (ScalarBinding (Bits Index 0))
  | 2%nat => Some (ScalarBinding (Bits Index 3))
  | 3%nat => Some (ScalarBinding (Bits Index 1))
  | 4%nat => Some (ScalarBinding (Bits (Integer W1) 1))
  | _ => None end.
Definition fp_loop format := ForInstruction 1 2 3 10 [11%nat] [0%nat] [12%nat] [FloatingType format]
  (RegionEnd YieldExit [11%nat]).
Definition fp_if format := IfInstruction 4 [13%nat] [FloatingType format]
  (RegionEnd YieldExit [12%nat]) (RegionEnd YieldExit [12%nat]).
Definition fp_region format := RegionDo (fp_loop format)
  (RegionDo (fp_if format) (RegionEnd ReturnExit [13%nat])).
Definition fp_type_env format : type_environment := fun id => match id with
  | 0%nat => Some (FloatingType format)
  | 1%nat | 2%nat | 3%nat => Some (ScalarType Index)
  | 4%nat => Some (ScalarType (Integer W1))
  | _ => None end.
Definition fp_loaded_env format raw : runtime_environment := fun id =>
  if Nat.eqb id 0 then Some (FloatingBinding (FloatBits format raw)) else fp_env id.
Definition fp_control_output control := match control with ThreadFinished => true | _ => false end.
Definition fp_pipeline order format raw :=
  bind_execution (eval_typed_memref_store Index64 (typed_cfg order) typed_ctx typed_zero_memory
    (floating_view format) [Bits Index 0] (floating_cell format raw)) (fun stored =>
  bind_execution (floating_ssa_load Index64 (typed_cfg order) typed_ctx stored (floating_view format)
    [Bits Index 0] fp_env 0) (fun env =>
  bind_execution (eval_function 16 Index64 (typed_cfg order) typed_ctx [FloatingType format]
    (fp_region format) env stored) (fun '(values,memory) =>
  bind_execution (bind_runtime_values fp_env [20%nat] values) (fun returned =>
  bind_execution (floating_ssa_store Index64 (typed_cfg order) typed_ctx memory (floating_view format)
    [Bits Index 1] returned 20) (fun next =>
  bind_execution (eval_typed_memref_load Index64 (typed_cfg order) typed_ctx next (floating_view format)
    [Bits Index 1]) (fun reloaded => Returned (values,reloaded))))))).

Example fp_static_transport_all_formats : forall format,
  check_region Index64 (fp_type_env format) ReturnExit [FloatingType format] (fp_region format) = true.
Proof. destruct format; vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_0 :
  fp_pipeline LittleEndian Binary16 0 = Returned ([FloatingBinding (FloatBits Binary16 0)], floating_cell Binary16 0).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_1 :
  fp_pipeline LittleEndian Binary16 32768 = Returned ([FloatingBinding (FloatBits Binary16 32768)], floating_cell Binary16 32768).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_2 :
  fp_pipeline LittleEndian Binary16 1 = Returned ([FloatingBinding (FloatBits Binary16 1)], floating_cell Binary16 1).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_3 :
  fp_pipeline LittleEndian Binary16 1023 = Returned ([FloatingBinding (FloatBits Binary16 1023)], floating_cell Binary16 1023).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_4 :
  fp_pipeline LittleEndian Binary16 1024 = Returned ([FloatingBinding (FloatBits Binary16 1024)], floating_cell Binary16 1024).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_5 :
  fp_pipeline LittleEndian Binary16 31743 = Returned ([FloatingBinding (FloatBits Binary16 31743)], floating_cell Binary16 31743).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_6 :
  fp_pipeline LittleEndian Binary16 31744 = Returned ([FloatingBinding (FloatBits Binary16 31744)], floating_cell Binary16 31744).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_7 :
  fp_pipeline LittleEndian Binary16 64512 = Returned ([FloatingBinding (FloatBits Binary16 64512)], floating_cell Binary16 64512).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_8 :
  fp_pipeline LittleEndian Binary16 32257 = Returned ([FloatingBinding (FloatBits Binary16 32257)], floating_cell Binary16 32257).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_LittleEndian_9 :
  fp_pipeline LittleEndian Binary16 65025 = Returned ([FloatingBinding (FloatBits Binary16 65025)], floating_cell Binary16 65025).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_0 :
  fp_pipeline BigEndian Binary16 0 = Returned ([FloatingBinding (FloatBits Binary16 0)], floating_cell Binary16 0).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_1 :
  fp_pipeline BigEndian Binary16 32768 = Returned ([FloatingBinding (FloatBits Binary16 32768)], floating_cell Binary16 32768).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_2 :
  fp_pipeline BigEndian Binary16 1 = Returned ([FloatingBinding (FloatBits Binary16 1)], floating_cell Binary16 1).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_3 :
  fp_pipeline BigEndian Binary16 1023 = Returned ([FloatingBinding (FloatBits Binary16 1023)], floating_cell Binary16 1023).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_4 :
  fp_pipeline BigEndian Binary16 1024 = Returned ([FloatingBinding (FloatBits Binary16 1024)], floating_cell Binary16 1024).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_5 :
  fp_pipeline BigEndian Binary16 31743 = Returned ([FloatingBinding (FloatBits Binary16 31743)], floating_cell Binary16 31743).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_6 :
  fp_pipeline BigEndian Binary16 31744 = Returned ([FloatingBinding (FloatBits Binary16 31744)], floating_cell Binary16 31744).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_7 :
  fp_pipeline BigEndian Binary16 64512 = Returned ([FloatingBinding (FloatBits Binary16 64512)], floating_cell Binary16 64512).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_8 :
  fp_pipeline BigEndian Binary16 32257 = Returned ([FloatingBinding (FloatBits Binary16 32257)], floating_cell Binary16 32257).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary16_BigEndian_9 :
  fp_pipeline BigEndian Binary16 65025 = Returned ([FloatingBinding (FloatBits Binary16 65025)], floating_cell Binary16 65025).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_0 :
  fp_pipeline LittleEndian Binary32 0 = Returned ([FloatingBinding (FloatBits Binary32 0)], floating_cell Binary32 0).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_1 :
  fp_pipeline LittleEndian Binary32 2147483648 = Returned ([FloatingBinding (FloatBits Binary32 2147483648)], floating_cell Binary32 2147483648).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_2 :
  fp_pipeline LittleEndian Binary32 1 = Returned ([FloatingBinding (FloatBits Binary32 1)], floating_cell Binary32 1).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_3 :
  fp_pipeline LittleEndian Binary32 8388607 = Returned ([FloatingBinding (FloatBits Binary32 8388607)], floating_cell Binary32 8388607).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_4 :
  fp_pipeline LittleEndian Binary32 8388608 = Returned ([FloatingBinding (FloatBits Binary32 8388608)], floating_cell Binary32 8388608).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_5 :
  fp_pipeline LittleEndian Binary32 2139095039 = Returned ([FloatingBinding (FloatBits Binary32 2139095039)], floating_cell Binary32 2139095039).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_6 :
  fp_pipeline LittleEndian Binary32 2139095040 = Returned ([FloatingBinding (FloatBits Binary32 2139095040)], floating_cell Binary32 2139095040).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_7 :
  fp_pipeline LittleEndian Binary32 4286578688 = Returned ([FloatingBinding (FloatBits Binary32 4286578688)], floating_cell Binary32 4286578688).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_8 :
  fp_pipeline LittleEndian Binary32 2143289345 = Returned ([FloatingBinding (FloatBits Binary32 2143289345)], floating_cell Binary32 2143289345).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_LittleEndian_9 :
  fp_pipeline LittleEndian Binary32 4290772993 = Returned ([FloatingBinding (FloatBits Binary32 4290772993)], floating_cell Binary32 4290772993).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_0 :
  fp_pipeline BigEndian Binary32 0 = Returned ([FloatingBinding (FloatBits Binary32 0)], floating_cell Binary32 0).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_1 :
  fp_pipeline BigEndian Binary32 2147483648 = Returned ([FloatingBinding (FloatBits Binary32 2147483648)], floating_cell Binary32 2147483648).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_2 :
  fp_pipeline BigEndian Binary32 1 = Returned ([FloatingBinding (FloatBits Binary32 1)], floating_cell Binary32 1).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_3 :
  fp_pipeline BigEndian Binary32 8388607 = Returned ([FloatingBinding (FloatBits Binary32 8388607)], floating_cell Binary32 8388607).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_4 :
  fp_pipeline BigEndian Binary32 8388608 = Returned ([FloatingBinding (FloatBits Binary32 8388608)], floating_cell Binary32 8388608).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_5 :
  fp_pipeline BigEndian Binary32 2139095039 = Returned ([FloatingBinding (FloatBits Binary32 2139095039)], floating_cell Binary32 2139095039).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_6 :
  fp_pipeline BigEndian Binary32 2139095040 = Returned ([FloatingBinding (FloatBits Binary32 2139095040)], floating_cell Binary32 2139095040).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_7 :
  fp_pipeline BigEndian Binary32 4286578688 = Returned ([FloatingBinding (FloatBits Binary32 4286578688)], floating_cell Binary32 4286578688).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_8 :
  fp_pipeline BigEndian Binary32 2143289345 = Returned ([FloatingBinding (FloatBits Binary32 2143289345)], floating_cell Binary32 2143289345).
Proof. vm_compute; reflexivity. Qed.

Example fp_pipeline_Binary32_BigEndian_9 :
  fp_pipeline BigEndian Binary32 4290772993 = Returned ([FloatingBinding (FloatBits Binary32 4290772993)], floating_cell Binary32 4290772993).
Proof. vm_compute; reflexivity. Qed.

Example fp_same_width_integer_rejected :
  runtime_binding_check Index64 (ScalarType (Integer W32)) (FloatingBinding (FloatBits Binary32 0)) = false.
Proof. reflexivity. Qed.
Example fp_same_width_float_rejected :
  runtime_binding_check Index64 (FloatingType Binary32) (ScalarBinding (Bits (Integer W32) 0)) = false.
Proof. reflexivity. Qed.
Example fp_wrong_format_rejected :
  runtime_binding_check Index64 (FloatingType Binary16) (FloatingBinding (FloatBits Binary32 0)) = false.
Proof. reflexivity. Qed.
Example fp_negative_raw_rejected :
  runtime_binding_check Index64 (FloatingType Binary16) (FloatingBinding (FloatBits Binary16 (-1))) = false.
Proof. vm_compute; reflexivity. Qed.
Example fp_large_raw_rejected :
  runtime_binding_check Index64 (FloatingType Binary32) (FloatingBinding (FloatBits Binary32 4294967296)) = false.
Proof. vm_compute; reflexivity. Qed.
Example fp_poison_typed :
  runtime_binding_check Index64 (FloatingType Binary32) (FloatingBinding (FloatPoison Binary32)) = true.
Proof. reflexivity. Qed.
Example fp_return_poison_transport :
  eval_function 1 Index64 (typed_cfg LittleEndian) typed_ctx [FloatingType Binary32]
    (RegionEnd ReturnExit [0%nat]) (fun _ => Some (FloatingBinding (FloatPoison Binary32))) typed_zero_memory =
    Returned ([FloatingBinding (FloatPoison Binary32)],typed_zero_memory).
Proof. vm_compute; reflexivity. Qed.
Example fp_poison_store_rejected :
  floating_ssa_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary32)
    [Bits Index 0] (fun _ => Some (FloatingBinding (FloatPoison Binary32))) 0 =
    Unsupported "poison storage is excluded from the baseline".
Proof. reflexivity. Qed.
Example fp_missing_store_rejected :
  floating_ssa_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary32)
    [Bits Index 0] (fun _ => None) 0 = Unsupported "missing or nonfloating SSA binding".
Proof. reflexivity. Qed.
Example fp_integer_store_binding_rejected :
  floating_ssa_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary32)
    [Bits Index 0] (fun _ => Some (ScalarBinding (Bits (Integer W32) 0))) 0 = Unsupported "missing or nonfloating SSA binding".
Proof. reflexivity. Qed.
Example fp_store_wrong_view_rejected :
  floating_ssa_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16)
    [Bits Index 0] (fp_loaded_env Binary32 0) 0 = Unsupported "memref store interpretation or bits".
Proof. vm_compute; reflexivity. Qed.
Example fp_store_invalid_raw_rejected :
  floating_ssa_store Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16)
    [Bits Index 0] (fp_loaded_env Binary16 65536) 0 = Unsupported "memref store interpretation or bits".
Proof. vm_compute; reflexivity. Qed.
Example fp_load_integer_view_rejected :
  floating_ssa_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory
    {| typed_view_kind := IntegerStorage Store32; typed_view_layout := typed_layout Store32 |}
    [Bits Index 0] fp_env 0 = Unsupported "floating SSA load requires floating view".
Proof. reflexivity. Qed.
Example fp_load_duplicate_id_rejected :
  floating_ssa_load Index64 (typed_cfg LittleEndian) typed_ctx typed_zero_memory (floating_view Binary16)
    [Bits Index 0] fp_env 1 = Unsupported "SSA identifier already bound".
Proof. vm_compute; reflexivity. Qed.
Example fp_branch_condition_rejected :
  eval_function 3 Index64 (typed_cfg LittleEndian) typed_ctx []
    (RegionDo (IfInstruction 0 [] [] (RegionEnd YieldExit []) (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))
    (fp_loaded_env Binary16 1) typed_zero_memory = Unsupported "missing or nonscalar SSA binding".
Proof. vm_compute; reflexivity. Qed.
Example fp_loop_control_rejected :
  eval_function 3 Index64 (typed_cfg LittleEndian) typed_ctx [FloatingType Binary16]
    (RegionDo (ForInstruction 0 2 3 10 [11%nat] [0%nat] [12%nat] [FloatingType Binary16] (RegionEnd YieldExit [11%nat]))
      (RegionEnd ReturnExit [12%nat])) (fp_loaded_env Binary16 1) typed_zero_memory = Unsupported "missing or nonscalar SSA binding".
Proof. vm_compute; reflexivity. Qed.
Example fp_bad_yield_rejected :
  eval_function 3 Index64 (typed_cfg LittleEndian) typed_ctx [FloatingType Binary16]
    (RegionDo (IfInstruction 4 [13%nat] [FloatingType Binary16] (RegionEnd YieldExit [1%nat]) (RegionEnd YieldExit [0%nat]))
      (RegionEnd ReturnExit [13%nat])) (fp_loaded_env Binary16 0) typed_zero_memory = Unsupported "region result types or values".
Proof. vm_compute; reflexivity. Qed.
Example fp_nonselected_poison_preserved :
  eval_runtime_if Index64 [FloatingType Binary16] (Bits (Integer W1) 1)
    (fun m => Returned ([FloatingBinding (FloatBits Binary16 32768)],m))
    (fun m => Returned ([FloatingBinding (FloatPoison Binary16)],m)) typed_zero_memory =
    Returned ([FloatingBinding (FloatBits Binary16 32768)],typed_zero_memory).
Proof. vm_compute; reflexivity. Qed.
Example fp_zero_trip_preserves :
  eval_runtime_for 0 Index64 [FloatingType Binary16] (fun _ values m => Returned (values,m))
    (Bits Index 3) (Bits Index 3) (Bits Index 1) [FloatingBinding (FloatBits Binary16 65025)] typed_zero_memory =
    Returned ([FloatingBinding (FloatBits Binary16 65025)],typed_zero_memory).
Proof. vm_compute; reflexivity. Qed.
Example fp_positive_trip_exhausts :
  eval_runtime_for 0 Index64 [FloatingType Binary16] (fun _ values m => Returned (values,m))
    (Bits Index 0) (Bits Index 3) (Bits Index 1) [FloatingBinding (FloatBits Binary16 65025)] typed_zero_memory = Exhausted.
Proof. vm_compute; reflexivity. Qed.
Example fp_loop_update_overflow :
  eval_runtime_for 1 Index32 [FloatingType Binary16] (fun _ values m => Returned (values,m))
    (Bits Index 2147483646) (Bits Index 2147483647) (Bits Index 2)
    [FloatingBinding (FloatBits Binary16 0)] typed_zero_memory = Undefined "loop induction update overflow".
Proof. vm_compute; reflexivity. Qed.
Example fp_checked_floating_entry_admitted :
  check_argument Index64 (typed_cfg LittleEndian) typed_zero_memory (FloatingType Binary16)
    (FloatingBinding (FloatBits Binary16 0)) = true.
Proof. reflexivity. Qed.
Example fp_old_normalized_type_rejected :
  decode_normalized_type Index64 (UnsupportedType "f32") = None.
Proof. reflexivity. Qed.
Example fp_static_both_branches_checked :
  check_region Index64 (fp_type_env Binary16) ReturnExit [FloatingType Binary16]
    (RegionDo (IfInstruction 4 [13%nat] [FloatingType Binary16] (RegionEnd YieldExit [0%nat]) (RegionEnd YieldExit [1%nat]))
      (RegionEnd ReturnExit [13%nat])) = false.
Proof. vm_compute; reflexivity. Qed.
Example fp_static_wrong_carried_format :
  check_region Index64 (fp_type_env Binary32) ReturnExit [FloatingType Binary16] (fp_region Binary16) = false.
Proof. vm_compute; reflexivity. Qed.
Example fp_scope_restored :
  bind_execution (eval_instruction Index64 (typed_cfg LittleEndian) typed_ctx 8
    (eval_region 8 Index64 (typed_cfg LittleEndian) typed_ctx) (fp_loop Binary16)
    (fp_loaded_env Binary16 65025) typed_zero_memory) (fun '(env,_) =>
      Returned (env 0%nat,env 10%nat,env 11%nat,env 12%nat)) =
    Returned (Some (FloatingBinding (FloatBits Binary16 65025)),None,None,
      Some (FloatingBinding (FloatBits Binary16 65025))).
Proof. vm_compute; reflexivity. Qed.
Example fp_thread_continuations_preserve :
  bind_execution (run_thread_steps 7 Index64 (typed_cfg LittleEndian) (LogicalContext typed_ctx)
    (ThreadRunning ReturnExit [] (RegionDo (fp_loop Binary32) (RegionDo (fp_if Binary32) (RegionEnd ReturnExit []))) (fp_loaded_env Binary32 4290772993) FinishThread)
    typed_zero_memory) (fun '(control,_) => Returned (fp_control_output control)) = Returned true.
Proof. vm_compute; reflexivity. Qed.

Example fp_symbolic_raw_return : forall format raw,
  floating_raw_valid format raw ->
  eval_function 1 Index64 (typed_cfg LittleEndian) typed_ctx [FloatingType format]
    (RegionEnd ReturnExit [0%nat]) (fp_loaded_env format raw) typed_zero_memory =
    Returned ([FloatingBinding (FloatBits format raw)],typed_zero_memory).
Proof. intros; unfold eval_function, eval_region.
  eapply floating_region_return_exact with (value := FloatBits format raw); [reflexivity|reflexivity|exact H]. Qed.

Example fp_thread_value_and_scope :
  bind_execution (run_thread_steps 6 Index64 (typed_cfg LittleEndian) (LogicalContext typed_ctx)
    (ThreadRunning ReturnExit [] (RegionDo (fp_loop Binary32) (RegionDo (fp_if Binary32) (RegionEnd ReturnExit [])))
      (fp_loaded_env Binary32 4290772993) FinishThread) typed_zero_memory)
    (fun '(control,_) => match control with
      | ThreadRunning _ _ _ env _ => Returned (env 10%nat,env 11%nat,env 13%nat)
      | _ => Unsupported "unexpected thread state" end) =
    Returned (None,None,Some (FloatingBinding (FloatBits Binary32 4290772993))).
Proof. vm_compute; reflexivity. Qed.
