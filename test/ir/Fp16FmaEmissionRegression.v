(** Exact FP16 FMA selection, strict attributes, and retained SSA identifiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingOps RuntimeTypes
  NormalizedTypes NormalizedFloating NormalizedPrimitive StaticTypes StructuredIR SequenceAdmission FloatingArithmeticTotality.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Definition half_fma_op attrs : normalized_primitive :=
  {|primitive_name:="math.fma";
    primitive_operands:=[(1%nat,NormalizedFloating Binary16);(2%nat,NormalizedFloating Binary16);(3%nat,NormalizedFloating Binary16)];
    primitive_results:=[(4%nat,NormalizedFloating Binary16)];primitive_attributes:=attrs;
    primitive_region_count:=0%nat;primitive_static_site:=1%N|}.
Definition half_fma_env id : option runtime_type :=
  if (1<=?id)%nat && (id<=?3)%nat then Some (FloatingType Binary16) else None.
Definition half_fma_decoded op := match decode_normalized_primitive Index64 half_fma_env op with
  | Some (instruction,_)=>Some instruction | None=>None end.
Definition replace_half_fma name operands results attrs regions : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attrs;primitive_region_count:=regions;primitive_static_site:=1%N|}.
Example half_fma_empty_attributes_selected:
  normalized_fp16_fma_shape (half_fma_op [])=Some (1%nat,2%nat,3%nat,4%nat).
Proof. reflexivity. Qed.
Example half_fma_empty_fastmath_selected:
  normalized_fp16_fma_shape (half_fma_op [("fastmath",FloatingAttribute (FloatingFastMath []))])=
    Some (1%nat,2%nat,3%nat,4%nat).
Proof. reflexivity. Qed.
Example half_fma_native_emission:
  normalized_print_operation (half_fma_op [])=
  Some ("      %v4 = llvm.call_intrinsic ""llvm.nvvm.fma.rn.f16""(%v1, %v2, %v3) : (f16, f16, f16) -> f16"++normalized_newline).
Proof. vm_compute;reflexivity. Qed.
Example half_fma_decode_retains_identifiers:
  half_fma_decoded (half_fma_op [])=
  Some (FloatingInstruction 4 (FloatFMA Binary16 NearestEven) [1%nat;2%nat;3%nat]).
Proof. vm_compute;reflexivity. Qed.
Example half_fma_empty_fastmath_decode:
  half_fma_decoded (half_fma_op [("fastmath",FloatingAttribute (FloatingFastMath []))])=
  Some (FloatingInstruction 4 (FloatFMA Binary16 NearestEven) [1%nat;2%nat;3%nat]).
Proof. vm_compute;reflexivity. Qed.
Example half_fma_nonempty_fastmath_refused:
  normalized_fp16_fma_shape (half_fma_op [("fastmath",FloatingAttribute (FloatingFastMath [FastContract]))])=None /\
  half_fma_decoded (half_fma_op [("fastmath",FloatingAttribute (FloatingFastMath [FastContract]))])=None.
Proof. vm_compute;split;reflexivity. Qed.
Example half_fma_duplicate_fastmath_refused:
  normalized_fp16_fma_shape (half_fma_op [("fastmath",FloatingAttribute (FloatingFastMath []));
    ("fastmath",FloatingAttribute (FloatingFastMath []))])=None.
Proof. reflexivity. Qed.
Example half_fma_extra_attribute_refused:
  normalized_fp16_fma_shape (half_fma_op [("roundingmode",FloatingAttribute (FloatingRounding NearestEven))])=None.
Proof. reflexivity. Qed.
Example half_fma_integer_attribute_refused:
  normalized_fp16_fma_shape (half_fma_op [("value",IntegerLiteral 0 NormalizedIndex)])=None.
Proof. reflexivity. Qed.
Example half_fma_nonzero_regions_refused:
  normalized_fp16_fma_shape (replace_half_fma "math.fma" (primitive_operands (half_fma_op []))
    (primitive_results (half_fma_op [])) [] 1)=None.
Proof. reflexivity. Qed.
Example half_fma_wrong_arity_refused:
  normalized_fp16_fma_shape (replace_half_fma "math.fma"
    [(1%nat,NormalizedFloating Binary16);(2%nat,NormalizedFloating Binary16)]
    (primitive_results (half_fma_op [])) [] 0)=None.
Proof. reflexivity. Qed.
Example half_fma_wrong_result_refused:
  normalized_fp16_fma_shape (replace_half_fma "math.fma" (primitive_operands (half_fma_op []))
    [(4%nat,NormalizedFloating Binary32)] [] 0)=None.
Proof. reflexivity. Qed.
Example half_fma_wrong_operand_refused:
  normalized_fp16_fma_shape (replace_half_fma "math.fma"
    [(1%nat,NormalizedFloating Binary16);(2%nat,NormalizedFloating Binary32);(3%nat,NormalizedFloating Binary16)]
    (primitive_results (half_fma_op [])) [] 0)=None.
Proof. reflexivity. Qed.
Example half_fma_wrong_opcode_refused:
  normalized_fp16_fma_shape (replace_half_fma "arith.addf" (primitive_operands (half_fma_op []))
    (primitive_results (half_fma_op [])) [] 0)=None.
Proof. reflexivity. Qed.
Example half_fma_fresh_binding_required:
  half_fma_decoded (replace_half_fma "math.fma" (primitive_operands (half_fma_op []))
    [(1%nat,NormalizedFloating Binary16)] [] 0)=None.
Proof. vm_compute;reflexivity. Qed.
Example half_fma_totality_selected : floating_scalar_total_check (FloatFMA Binary16 NearestEven)=true.
Proof. reflexivity. Qed.
Example half_fma_admission : check_admission_instruction Index64
  [(1%nat,AdmissionFloating Binary16);(2%nat,AdmissionFloating Binary16);(3%nat,AdmissionFloating Binary16)]
  (FloatingInstruction 4 (FloatFMA Binary16 NearestEven) [1%nat;2%nat;3%nat])<>
  None.
Proof. vm_compute;discriminate. Qed.
Example half_fma_issue45_one_round:
  floating_compute_fma Binary16 NearestEven 15361 15872 32769=Some 15873%Z.
Proof. vm_compute;reflexivity. Qed.
