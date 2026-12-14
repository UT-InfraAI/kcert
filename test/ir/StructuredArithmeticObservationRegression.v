From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute FloatingResult StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref.
From Kcert.Analyses Require Import base.ArithmeticObservation execution.StructuredArithmeticProvenance execution.StructuredFoldObservation mapping.SerialRectangularForm prefix.ConstantPrefixBindings memory.IndexProvenance.
Import ListNotations.
Open Scope Z_scope.
Definition index_constant id literal := ScalarInstruction id {|scalar_instruction:=Constant literal;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition provenance_accepts types facts body :=
  match certify_arithmetic_region 80 types facts body with Some _=>true | None=>false end.
Definition half_arithmetic_yield result :=
  RegionDo (FloatingInstruction result (FloatFMA Binary16 NearestEven) [0%nat;0%nat;0%nat])
    (RegionEnd YieldExit [result]).
Definition two_safe_branches := RegionDo
  (IfInstruction 9 [10%nat] [FloatingType Binary16] (half_arithmetic_yield 11) (half_arithmetic_yield 12))
  (RegionEnd YieldExit [10%nat]).
Example branch_arithmetic_both_arms : provenance_accepts [FloatingType Binary16] [] two_safe_branches=true.
Proof. vm_compute;reflexivity. Qed.
Example branch_loaded_nan_refused : provenance_accepts [FloatingType Binary16] []
  (RegionDo (IfInstruction 9 [10%nat] [FloatingType Binary16] (half_arithmetic_yield 11)
    (RegionDo (LoadInstruction 12 0 [8%nat]) (RegionEnd YieldExit [12%nat])))
    (RegionEnd YieldExit [10%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example branch_wrong_format_refused : provenance_accepts [FloatingType Binary32] [] two_safe_branches=false.
Proof. vm_compute;reflexivity. Qed.
Example branch_wrong_yield_arity_refused : provenance_accepts [FloatingType Binary16] []
  (RegionDo (IfInstruction 9 [10%nat] [FloatingType Binary16] (half_arithmetic_yield 11)
    (RegionEnd YieldExit [])) (RegionEnd YieldExit [10%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example branch_write_refused : provenance_accepts [] []
  (RegionDo (IfInstruction 9 [] []
    (RegionDo (StoreInstruction 1 0 [8%nat]) (RegionEnd YieldExit [])) (RegionEnd YieldExit []))
    (RegionEnd YieldExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example select_loaded_nan_refused : provenance_accepts [FloatingType Binary16] [(1%nat,Binary16)]
  (RegionDo (FloatingInstruction 3 (FloatSelect Binary16) [9%nat;1%nat;2%nat]) (RegionEnd YieldExit [3%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example select_both_safe : provenance_accepts [FloatingType Binary16] [(1%nat,Binary16);(2%nat,Binary16)]
  (RegionDo (FloatingInstruction 3 (FloatSelect Binary16) [9%nat;1%nat;2%nat]) (RegionEnd YieldExit [3%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Example finite_zero_seed_safe : provenance_accepts [FloatingType Binary16] []
  (RegionDo (FloatingInstruction 1 (FloatConstant Binary16 0) []) (RegionEnd YieldExit [1%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Example literal_nan_seed_refused : provenance_accepts [FloatingType Binary16] []
  (RegionDo (FloatingInstruction 1 (FloatConstant Binary16 32256) []) (RegionEnd YieldExit [1%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Definition half_bool_fold initial :=
  RegionDo (ForInstruction 3 6 4 14 [15%nat;16%nat] initial [17%nat;18%nat]
    [FloatingType Binary16;ScalarType (Integer W1)]
    (RegionDo (FloatingInstruction 19 (FloatFMA Binary16 NearestEven) [15%nat;13%nat;13%nat])
      (RegionEnd YieldExit [19%nat;16%nat])))
    (RegionEnd YieldExit [17%nat;18%nat]).
Example mixed_carries_ordered : provenance_accepts [FloatingType Binary16;ScalarType (Integer W1)]
  [(7%nat,Binary16)] (half_bool_fold [7%nat;8%nat])=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_zero_trip_seed_refused : provenance_accepts [FloatingType Binary16;ScalarType (Integer W1)]
  [] (half_bool_fold [7%nat;8%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Example malformed_seed_arity_refused : provenance_accepts [FloatingType Binary16;ScalarType (Integer W1)]
  [(7%nat,Binary16)] (half_bool_fold [7%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Example reordered_output_types_refused : provenance_accepts [ScalarType (Integer W1);FloatingType Binary16]
  [(7%nat,Binary16)] (half_bool_fold [7%nat;8%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Definition observation_view := {|constraint_element:=Store16;constraint_space:=GlobalSpace;
  constraint_offset:=Some 0;constraint_extents:=[Some 2];constraint_strides:=[Some 1];constraint_identity:=true|}.
Example non_scalar_carry_refused : arithmetic_safe_carriesb [] [1%nat] [MemrefType observation_view]=false.
Proof. reflexivity. Qed.
Definition structured_prefix := [index_constant 3 0;index_constant 4 1;index_constant 5 1;index_constant 6 2;
  FloatingInstruction 7 (FloatConstant Binary16 0) [];
  ScalarInstruction 8 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|} [];
  FloatingInstruction 9 (FloatConstant Binary32 0) []].
Definition fallback_half :=
  RegionDo (ForInstruction 3 6 4 22 [20%nat] [9%nat] [21%nat] [FloatingType Binary32]
    (RegionDo (FloatingInstruction 25 FloatExtend [13%nat])
      (RegionDo (FloatingInstruction 23 (FloatFMA Binary32 NearestEven) [25%nat;25%nat;20%nat])
        (RegionEnd YieldExit [23%nat]))))
    (RegionDo (FloatingInstruction 26 (FloatTruncate NearestEven) [21%nat]) (RegionEnd YieldExit [26%nat])).
Definition wrapped_guarded_output :=
  RegionDo (ScalarInstruction 31 {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [10%nat;5%nat])
  (RegionDo (ScalarInstruction 12 {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [31%nat;11%nat])
  (RegionDo (LoadInstruction 13 0 [12%nat])
  (RegionDo (ForInstruction 3 6 4 14 [15%nat;16%nat] [7%nat;8%nat] [17%nat;18%nat]
    [FloatingType Binary16;ScalarType (Integer W1)]
    (RegionDo (FloatingInstruction 19 (FloatFMA Binary16 NearestEven) [15%nat;13%nat;13%nat])
      (RegionEnd YieldExit [19%nat;16%nat])))
  (RegionDo (ForInstruction 3 4 4 27 [30%nat] [7%nat] [28%nat] [FloatingType Binary16]
    (RegionDo (IfInstruction 18 [29%nat] [FloatingType Binary16]
      (RegionEnd YieldExit [17%nat]) fallback_half) (RegionEnd YieldExit [29%nat])))
  (RegionDo (StoreInstruction 1 28 [12%nat]) (RegionEnd YieldExit [])))))).
Definition structured_description :=
  {|rectangular_prefix:=structured_prefix;rectangular_lower:=3;rectangular_rows:=2;rectangular_step:=4;
    rectangular_row_induction:=10;rectangular_row:={|rectangular_setup:=[];rectangular_inner_lower:=3;
      rectangular_columns:=5;rectangular_inner_step:=4;rectangular_column_induction:=11;
      rectangular_body:=wrapped_guarded_output|}|}.
Definition structured_body := described_rectangular_region structured_description.

Definition observation_parameters := [(0%nat,FloatingMemrefType Binary16 observation_view);
  (1%nat,FloatingMemrefType Binary16 observation_view);(2%nat,ScalarType Index)].
Example guarded_structured_scope_accepted :
  derive_structured_fold_observation Index64 64 80 observation_parameters structured_body=
  Some {|arithmetic_format:=Binary16;arithmetic_count_argument:=2;
    arithmetic_elements_per_count:=1;arithmetic_output_arguments:=[1%nat]|}.
Proof. vm_compute;reflexivity. Qed.
Example float32_scope_cannot_label_half_output :
  derive_structured_arithmetic_scope Index64 64 80 Binary32 observation_parameters structured_body=None.
Proof. vm_compute;reflexivity. Qed.
Example source_bound_too_small_refused :
  derive_structured_fold_observation Index64 12 80 observation_parameters structured_body=None.
Proof. vm_compute;reflexivity. Qed.
Example checker_fuel_exhaustion_refused :
  derive_structured_fold_observation Index64 64 0 observation_parameters structured_body=None.
Proof. vm_compute;reflexivity. Qed.
Example candidate_naive_metadata_reuse_refused :
  certify_structured_arithmetic_stores 80 Binary16 1 [(28%nat,Binary16)] [(12%nat,affine_row_index)]
    (RegionDo (StoreInstruction 1 28 [12%nat]) (RegionEnd YieldExit []))=None.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_nan_non_nan_results_remain_exact : forall reference actual,
  floating_result_equiv Binary16 reference actual -> ~ floating_is_nan Binary16 reference -> reference=actual.
Proof. intros;eapply floating_result_equiv_non_nan_exact;eassumption. Qed.
