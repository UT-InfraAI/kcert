(** Exact BF16 input products and FP32 accumulators in units of 2^-266. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import MmaEnvelope.
Open Scope Z_scope.

Definition bf16_mma_spec : mma_envelope_spec.
Proof.
  refine {|mma_left_format:=BFloat16;mma_right_format:=BFloat16;
    mma_acc_format:=Binary32;
    mma_left_operandb:=floating_raw_validb BFloat16;
    mma_right_operandb:=floating_raw_validb BFloat16;
    mma_acc_operandb:=floating_raw_validb Binary32;
    mma_seed_scale:=2^117;mma_product_scale:=1;
    mma_maximum:=(2^24-1)*2^(104+266)|}.
  reflexivity.
Defined.

(** The operands of the A100 [mma.sync] and Hopper [wgmma] premises are zero
    or normal. Subnormal operands are excluded: on the A100 and the GH200 a
    subnormal operand next to larger products exceeds the envelope by up to 28
    times (docs/validation/mma_edge_operands/README.md, #1648). *)
Definition bf16_not_subnormalb raw :=
  match floating_classify BFloat16 (floating_unpack BFloat16 raw) with FloatingSubnormal=>false | _=>true end.
Definition bf16_normal_operandb raw := floating_raw_validb BFloat16 raw && bf16_not_subnormalb raw.

(** [bf16_mma_spec] with zero-or-normal operands. *)
Definition bf16_mma_normal_spec : mma_envelope_spec.
Proof.
  refine {|mma_left_format:=BFloat16;mma_right_format:=BFloat16;
    mma_acc_format:=Binary32;
    mma_left_operandb:=bf16_normal_operandb;
    mma_right_operandb:=bf16_normal_operandb;
    mma_acc_operandb:=floating_raw_validb Binary32;
    mma_seed_scale:=2^117;mma_product_scale:=1;
    mma_maximum:=(2^24-1)*2^(104+266)|}.
  reflexivity.
Defined.

(** One allowance per term and two for issuing and storing the accumulator.
    The absolute term allows an FP32 minimum-normal amount per step. *)
Definition bf16_mma_k16_parameters : mma_envelope_parameters.
Proof.
  refine {|mma_inner_dimension:=16;mma_denominator:=2^23;
    mma_flush_noise:=2^140;mma_rounding_allowances:=18|};
    vm_compute; discriminate || reflexivity.
Defined.

