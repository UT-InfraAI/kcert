(** Runtime binding decoders, actual floating operations, and boundary cases. *)
From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding
  FloatingOps FloatingCompute FloatingConversions AccumulationBudget.
From Kcert.Spec.numerics Require Import FloatingArithmetic HalfDotScalar.
Import ListNotations.
Open Scope Z_scope.

Example half_binding_smallest_subnormal :
  half_binding_units (FloatingBinding (FloatBits Binary16 1))=Some 1.
Proof. vm_compute; reflexivity. Qed.
Example half_binding_negative_subnormal :
  half_binding_units (FloatingBinding (FloatBits Binary16 32769))=Some (-1).
Proof. vm_compute; reflexivity. Qed.
Example half_binding_signed_zero :
  half_binding_units (FloatingBinding (FloatBits Binary16 32768))=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example half_binding_poison_rejected :
  half_binding_units (FloatingBinding (FloatPoison Binary16))=None.
Proof. reflexivity. Qed.
Example product_binding_poison_rejected :
  float_binding_product_units (FloatingBinding (FloatPoison Binary32))=None.
Proof. reflexivity. Qed.
Example half_binding_infinity_rejected :
  half_binding_units (FloatingBinding (FloatBits Binary16 31744))=None.
Proof. vm_compute; reflexivity. Qed.
Example half_binding_nan_rejected :
  half_binding_units (FloatingBinding (FloatBits Binary16 32256))=None.
Proof. vm_compute; reflexivity. Qed.
Example half_binding_invalid_raw_rejected :
  half_binding_units (FloatingBinding (FloatBits Binary16 65536))=None.
Proof. vm_compute; reflexivity. Qed.
Example half_binding_wrong_format_rejected :
  half_binding_units (FloatingBinding (FloatBits Binary32 0))=None.
Proof. reflexivity. Qed.
Example product_binding_wrong_format_rejected :
  float_binding_product_units (FloatingBinding (FloatBits Binary16 0))=None.
Proof. reflexivity. Qed.
Example product_binding_off_grid_rejected :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 1))=None.
Proof. vm_compute; reflexivity. Qed.
Example product_binding_infinity_rejected :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 2139095040))=None.
Proof. vm_compute; reflexivity. Qed.
Example product_binding_nan_rejected :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 2143289344))=None.
Proof. vm_compute; reflexivity. Qed.
Example scalar_binding_rejected :
  float_binding_product_units (ScalarBinding (Bits (Integer W32) 0))=None.
Proof. reflexivity. Qed.

Example actual_extend_derives_product_grid :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 864026624))=Some 16777216.
Proof.
  apply (eval_half_extend_units Index64
    (FloatingBinding (FloatBits Binary16 1))
    (FloatingBinding (FloatBits Binary32 864026624)) 1);
    vm_compute; reflexivity.
Qed.

Example actual_product_forward_order :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 864026624))=Some 16777216.
Proof.
  apply (eval_half_product_units Index64
    (FloatingBinding (FloatBits Binary16 1)) (FloatingBinding (FloatBits Binary16 15360))
    (FloatingBinding (FloatBits Binary32 864026624)) (FloatingBinding (FloatBits Binary32 1065353216))
    [FloatingBinding (FloatBits Binary32 864026624);FloatingBinding (FloatBits Binary32 1065353216)]
    (FloatingBinding (FloatBits Binary32 864026624)) 1 16777216).
  all: try (left; reflexivity).
  all: vm_compute; reflexivity.
Qed.

Example actual_product_reverse_order :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 864026624))=Some 16777216.
Proof.
  apply (eval_half_product_units Index64
    (FloatingBinding (FloatBits Binary16 1)) (FloatingBinding (FloatBits Binary16 15360))
    (FloatingBinding (FloatBits Binary32 864026624)) (FloatingBinding (FloatBits Binary32 1065353216))
    [FloatingBinding (FloatBits Binary32 1065353216);FloatingBinding (FloatBits Binary32 864026624)]
    (FloatingBinding (FloatBits Binary32 864026624)) 1 16777216).
  all: try (right; reflexivity).
  all: vm_compute; reflexivity.
Qed.

Example actual_add_forward_order :
  reference_below_overflow Binary32 NearestEven
    (numerical_binding_real (FloatingBinding (FloatBits Binary32 0))+
     numerical_binding_real (FloatingBinding (FloatBits Binary32 864026624)))%R=true ->
  exists next, float_binding_product_units (FloatingBinding (FloatBits Binary32 864026624))=Some next /\
    16777216*Z.abs(next-(0+16777216))<=Z.abs(0+16777216).
Proof.
  intro Head; apply (eval_float_add_product_units Index64
    (FloatingBinding (FloatBits Binary32 0)) (FloatingBinding (FloatBits Binary32 864026624))
    [FloatingBinding (FloatBits Binary32 0);FloatingBinding (FloatBits Binary32 864026624)]
    (FloatingBinding (FloatBits Binary32 864026624)) 0 16777216).
  all: try exact Head.
  all: try (left; reflexivity).
  all: vm_compute; reflexivity.
Qed.

Example actual_add_reverse_order :
  reference_below_overflow Binary32 NearestEven
    (numerical_binding_real (FloatingBinding (FloatBits Binary32 0))+
     numerical_binding_real (FloatingBinding (FloatBits Binary32 864026624)))%R=true ->
  exists next, float_binding_product_units (FloatingBinding (FloatBits Binary32 864026624))=Some next /\
    16777216*Z.abs(next-(0+16777216))<=Z.abs(0+16777216).
Proof.
  intro Head; apply (eval_float_add_product_units Index64
    (FloatingBinding (FloatBits Binary32 0)) (FloatingBinding (FloatBits Binary32 864026624))
    [FloatingBinding (FloatBits Binary32 864026624);FloatingBinding (FloatBits Binary32 0)]
    (FloatingBinding (FloatBits Binary32 864026624)) 0 16777216).
  all: try exact Head.
  all: try (right; reflexivity).
  all: vm_compute; reflexivity.
Qed.

Example actual_truncate_underflow_error :
  reference_below_overflow Binary16 NearestEven
    (numerical_binding_real (FloatingBinding (FloatBits Binary32 662700032)))=true ->
  exists next, half_binding_units (FloatingBinding (FloatBits Binary16 0))=Some next /\
    2048*Z.abs(16777216*next-1)<=Z.abs 1+2048*8388608.
Proof.
  intro Head; apply (eval_float_truncate_product_error Index64
    (FloatingBinding (FloatBits Binary32 662700032)) (FloatingBinding (FloatBits Binary16 0)) 1).
  - vm_compute; reflexivity.
  - exact Head.
  - vm_compute; reflexivity.
Qed.

Example actual_truncate_final_budget :
  reference_below_overflow Binary16 NearestEven
    (numerical_binding_real (FloatingBinding (FloatBits Binary32 662700032)))=true ->
  exists next, half_binding_units (FloatingBinding (FloatBits Binary16 0))=Some next /\
    Z.abs(16777216*next-1)<=final_rounding_budget 2048 8388608 1 0.
Proof.
  intro Head; apply (eval_float_truncate_final_rounding Index64
    (FloatingBinding (FloatBits Binary32 662700032)) (FloatingBinding (FloatBits Binary16 0)) 1 1 1 0).
  - vm_compute; reflexivity.
  - exact Head.
  - vm_compute; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Example actual_zero_constant_seed :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 0))=Some 0.
Proof.
  apply (eval_float32_zero_seed Index64 (FloatingBinding (FloatBits Binary32 0))).
  vm_compute; reflexivity.
Qed.
Example actual_poison_extend :
  eval_floating Index64 FloatExtend [FloatingBinding (FloatPoison Binary16)]=
    Returned (FloatingBinding (FloatPoison Binary32)).
Proof. vm_compute; reflexivity. Qed.
Example actual_poison_multiply :
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeMultiply)
    [FloatingBinding (FloatPoison Binary32);FloatingBinding (FloatBits Binary32 0)]=
    Returned (FloatingBinding (FloatPoison Binary32)).
Proof. vm_compute; reflexivity. Qed.
Example actual_nan_extend_is_not_finite :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 2143289344))=None /\
  eval_floating Index64 FloatExtend [FloatingBinding (FloatBits Binary16 32256)]=
    Returned (FloatingBinding (FloatBits Binary32 2143289344)).
Proof. split; vm_compute; reflexivity. Qed.
