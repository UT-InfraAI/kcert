(** Exact fusion cases include nonfinite operands and signed zeros. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingOps
  FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import HalfProductFma BFloatProductFma.
From Kcert.Analyses.numerics Require Import HalfProductFmaLaw.
From Kcert.Spec.numerics Require Import HalfDotScalar.
Import ListNotations.
Open Scope Z_scope.

Definition fusion_case (left right carry : Z) : bool :=
  match floating_compute_format Binary16 Binary32 NearestEven left,
    floating_compute_format Binary16 Binary32 NearestEven right with
  | Some extended_left,Some extended_right =>
    match floating_compute_binary Binary32 NearestEven ComputeMultiply extended_left extended_right with
    | Some product =>
      match floating_compute_binary Binary32 NearestEven ComputeAdd product carry,
        floating_compute_fma Binary32 NearestEven extended_left extended_right carry with
      | Some separate,Some fused => separate=?fused
      | _,_ => false end
    | None => false end
  | _,_ => false end.

Definition half_fusion_inputs : list Z :=
  [0;32768;1;32769;1023;1024;15360;48128;31743;64511;
   31744;64512;31745;64513;32256;65024;65535].
Definition float_fusion_carries : list Z :=
  [0;2147483648;1;2147483649;662700032;2810183680;1065353216;3212836864;
   2139095039;4286578687;2139095040;4286578688;2139095041;4286578689;2143289344;4294967295].

Example fusion_boundary_matrix :
  forallb (fun left => forallb (fun right => forallb (fusion_case left right) float_fusion_carries)
    half_fusion_inputs) half_fusion_inputs=true.
Proof. vm_compute; reflexivity. Qed.

Example fusion_negative_zero_preserved : fusion_case 32768 15360 2147483648=true.
Proof. vm_compute; reflexivity. Qed.
Example fused_negative_zero_result :
  floating_compute_fma Binary32 NearestEven 2147483648 1065353216 2147483648=Some 2147483648.
Proof. vm_compute; reflexivity. Qed.
Example fused_opposite_zero_result :
  floating_compute_fma Binary32 NearestEven 2147483648 1065353216 0=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example fused_exact_cancellation_positive_zero :
  floating_compute_fma Binary32 NearestEven 1065353216 1065353216 3212836864=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example fusion_smallest_product : fusion_case 1 1 0=true.
Proof. vm_compute; reflexivity. Qed.
Example fusion_zero_times_infinity : fusion_case 0 31744 0=true.
Proof. vm_compute; reflexivity. Qed.
Example fusion_infinity_opposite_carry : fusion_case 31744 15360 4286578688=true.
Proof. vm_compute; reflexivity. Qed.
Example fusion_signaling_nan_operand : fusion_case 31745 15360 0=true.
Proof. vm_compute; reflexivity. Qed.
Example fusion_negative_signaling_nan_carry : fusion_case 15360 15360 4286578689=true.
Proof. vm_compute; reflexivity. Qed.
Example fusion_largest_finite_carry : fusion_case 31743 31743 2139095039=true.
Proof. vm_compute; reflexivity. Qed.
Example fused_general_overflow :
  floating_compute_fma Binary32 NearestEven 1602224128 1593835520 2130706432=Some 2139095040.
Proof. vm_compute; reflexivity. Qed.

Example exact_product_fusion_all_valid_carries : forall carry,
  floating_raw_valid Binary32 carry ->
  floating_compute_fma Binary32 NearestEven 864026624 864026624 carry=
    floating_compute_binary Binary32 NearestEven ComputeAdd 662700032 carry.
Proof.
  intros carry Valid; apply (compute_half_product_fma 1 1 864026624 864026624 carry 662700032).
  - unfold floating_raw_valid; change (0<=1<65536); lia.
  - unfold floating_raw_valid; change (0<=1<65536); lia.
  - exact Valid.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

Example exceptional_product_fusion_all_valid_carries : forall carry,
  floating_raw_valid Binary32 carry ->
  floating_compute_fma Binary32 NearestEven 0 2139095040 carry=
    floating_compute_binary Binary32 NearestEven ComputeAdd carry 2143289344.
Proof.
  intros carry Valid; apply (compute_half_product_fma_carry_first 0 31744 0 2139095040 carry 2143289344).
  - unfold floating_raw_valid; change (0<=0<65536); lia.
  - unfold floating_raw_valid; change (0<=31744<65536); lia.
  - exact Valid.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

Example runtime_negative_zero_fusion :
  eval_floating Index64 (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 2147483648);FloatingBinding (FloatBits Binary32 1065353216);
      FloatingBinding (FloatBits Binary32 2147483648)]=
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 2147483648);FloatingBinding (FloatBits Binary32 2147483648)].
Proof.
  apply (eval_half_product_fma_bits Index64 32768 15360 2147483648 1065353216 2147483648 2147483648).
  - unfold floating_raw_valid; change (0<=32768<65536); lia.
  - unfold floating_raw_valid; change (0<=15360<65536); lia.
  - unfold floating_raw_valid; change (0<=2147483648<4294967296); lia.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

Example runtime_exceptional_carry_first_fusion :
  eval_floating Index64 (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 0);FloatingBinding (FloatBits Binary32 2139095040);
      FloatingBinding (FloatBits Binary32 4286578689)]=
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatBits Binary32 4286578689);FloatingBinding (FloatBits Binary32 2143289344)].
Proof.
  apply (eval_half_product_fma_carry_first_bits Index64 0 31744 0 2139095040 4286578689 2143289344).
  - unfold floating_raw_valid; change (0<=0<65536); lia.
  - unfold floating_raw_valid; change (0<=31744<65536); lia.
  - unfold floating_raw_valid; change (0<=4286578689<4294967296); lia.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

Example runtime_complete_for_arbitrary_carries : forall carry,
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd)
    [carry;FloatingBinding (FloatBits Binary32 662700032)]=
  eval_floating Index64 (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 864026624);FloatingBinding (FloatBits Binary32 864026624);carry].
Proof.
  intro carry; apply (eval_half_product_fma_runtime Index64
    (FloatingBinding (FloatBits Binary16 1)) (FloatingBinding (FloatBits Binary16 1))
    (FloatingBinding (FloatBits Binary32 864026624)) (FloatingBinding (FloatBits Binary32 864026624))
    (FloatingBinding (FloatBits Binary32 662700032)) carry
    [FloatingBinding (FloatBits Binary32 864026624);FloatingBinding (FloatBits Binary32 864026624)]
    [carry;FloatingBinding (FloatBits Binary32 662700032)]).
  all: try (left; reflexivity).
  all: vm_compute; reflexivity.
Qed.

Example runtime_poison_source_for_arbitrary_carries : forall carry,
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd)
    [carry;FloatingBinding (FloatPoison Binary32)]=
  eval_floating Index64 (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatBits Binary32 1065353216);FloatingBinding (FloatPoison Binary32);carry].
Proof.
  intro carry; apply (eval_half_product_fma_runtime Index64
    (FloatingBinding (FloatPoison Binary16)) (FloatingBinding (FloatBits Binary16 15360))
    (FloatingBinding (FloatPoison Binary32)) (FloatingBinding (FloatBits Binary32 1065353216))
    (FloatingBinding (FloatPoison Binary32)) carry
    [FloatingBinding (FloatBits Binary32 1065353216);FloatingBinding (FloatPoison Binary32)]
    [carry;FloatingBinding (FloatPoison Binary32)]).
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - right; reflexivity.
  - vm_compute; reflexivity.
  - left; reflexivity.
Qed.

Example runtime_both_poison_and_wrong_format_carry :
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd)
    [FloatingBinding (FloatPoison Binary32);FloatingBinding (FloatBits Binary16 0)]=
  eval_floating Index64 (FloatFMA Binary32 NearestEven)
    [FloatingBinding (FloatPoison Binary32);FloatingBinding (FloatPoison Binary32);
     FloatingBinding (FloatBits Binary16 0)].
Proof.
  apply (eval_half_product_fma_runtime Index64
    (FloatingBinding (FloatPoison Binary16)) (FloatingBinding (FloatPoison Binary16))
    (FloatingBinding (FloatPoison Binary32)) (FloatingBinding (FloatPoison Binary32))
    (FloatingBinding (FloatPoison Binary32)) (FloatingBinding (FloatBits Binary16 0))
    [FloatingBinding (FloatPoison Binary32);FloatingBinding (FloatPoison Binary32)]
    [FloatingBinding (FloatPoison Binary32);FloatingBinding (FloatBits Binary16 0)]).
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - left; reflexivity.
  - vm_compute; reflexivity.
  - right; reflexivity.
Qed.

From Kcert.Analyses Require Import halfdot.HalfDotFmaExecution.
Example exact_fma_operation_law_available : forall iw,half_dot_fma_operation_law iw.
Proof. apply proved_half_dot_fma_operation_law. Qed.

Example bfloat_product_fma_inside_range : forall carry,
  floating_raw_valid Binary32 carry ->
  floating_compute_fma Binary32 NearestEven 0x3fc00000 0x40200000 carry =
    floating_compute_binary Binary32 NearestEven ComputeAdd 0x40700000 carry.
Proof.
  intros carry Valid.
  apply (compute_bfloat_product_fma 0x3fc0 0x4020); try exact Valid;
    try (apply floating_raw_validb_spec); vm_compute; reflexivity.
Qed.

Example bfloat_product_fma_refuses_underflow :
  bfloat_widening_fma_guardb 1 0x3700=false /\
  floating_compute_fma Binary32 NearestEven 0x00010000 0x37000000 1=Some 2 /\
  floating_compute_binary Binary32 NearestEven ComputeMultiply 0x00010000 0x37000000=Some 0.
Proof. vm_compute; auto. Qed.

Example bfloat_product_fma_refuses_overflow :
  bfloat_widening_fma_guardb 0x7f00 0x4000=false /\
  floating_compute_fma Binary32 NearestEven 0x7f000000 0x40000000 0xff000000=Some 0x7f000000 /\
  floating_compute_binary Binary32 NearestEven ComputeMultiply 0x7f000000 0x40000000=Some 0x7f800000.
Proof. vm_compute; auto. Qed.
