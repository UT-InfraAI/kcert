(** * Conditional FP16 [wgmma.mma_async] numerical envelope for Hopper (sm_90a).

    Minimal ISA specification and conditional device premise for
    [wgmma.mma_async.sync.aligned.m64nNk16.f32.f16.f16].
    Common integer lattice of [2^-149]: finite Binary16 inputs are multiples of
    [2^-24], exact FP16*FP16 products are multiples of [2^-48], scaled by
    [2^101] to match FP32 accumulators. Subnormal operands are excluded from A
    and B; subnormal accumulators remain admitted under the [2^-126] flush term.
    Derived budget and chained error theorems live in
    [Kcert.Analyses.wgmma.WgmmaFp16Theory]. *)
From Stdlib Require Import ZArith.ZArith Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope.
Open Scope Z_scope.

(** ** Operand guard: finite Binary16 zero or normal *)

Definition wgmma_fp16_not_subnormalb (raw : Z) : bool :=
  match floating_classify Binary16 (floating_unpack Binary16 raw) with
  | FloatingSubnormal => false
  | _ => true
  end.

Definition wgmma_fp16_operandb (raw : Z) : bool :=
  floating_raw_validb Binary16 raw &&
  match floating_classify Binary16 (floating_unpack Binary16 raw) with
  | FloatingZero | FloatingNormal => true
  | _ => false
  end.

Definition wgmma_fp16_product_scale : Z := 2^101.
Definition wgmma_fp16_maximum : Z := (2^24 - 1) * 2^(104 + 149).

(** ** Envelope specification *)

Definition wgmma_fp16_spec : mma_envelope_spec.
Proof.
  refine {| mma_left_format := Binary16;
            mma_right_format := Binary16;
            mma_acc_format := Binary32;
            mma_left_operandb := wgmma_fp16_operandb;
            mma_right_operandb := wgmma_fp16_operandb;
            mma_acc_operandb := floating_raw_validb Binary32;
            mma_seed_scale := 1;
            mma_product_scale := wgmma_fp16_product_scale;
            mma_maximum := wgmma_fp16_maximum |}.
  reflexivity.
Defined.

(** ** H100 parameters and conformance premise *)

Definition h100_wgmma_fp16_parameters : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 16%nat;
            mma_denominator := 2^23;
            mma_flush_noise := 2^23;
            mma_rounding_allowances := 20%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

Definition h100_wgmma_fp16_envelope_name : string :=
  "h100-wgmma-f32-f16-m64nNk16-envelope/v0"%string.

Definition h100_wgmma_fp16_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64nNk16.f32.f16.f16"%string.

Definition wgmma_fp16_numerical_conformance (parameters : mma_envelope_parameters)
    (native : mma_dot -> Z -> Prop) : Prop :=
  mma_numerical_conformance wgmma_fp16_spec parameters native.

Definition h100_wgmma_fp16_conformance (native : mma_dot -> Z -> Prop) : Prop :=
  wgmma_fp16_numerical_conformance h100_wgmma_fp16_parameters native.

(** ** Sequential tile budget *)

Definition wgmma_fp16_tile_budget (steps : nat) (parameters : mma_envelope_parameters) (norm : Z) : Z :=
  accumulation_error_budget (steps * mma_rounding_allowances parameters)%nat
    (mma_denominator parameters) (mma_flush_noise parameters) norm.
