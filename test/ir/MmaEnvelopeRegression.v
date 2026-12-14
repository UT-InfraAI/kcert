(** Mixed FP16/FP32 products and FP32 seeds expressed in units of 2^-174. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

Local Definition normal_half raw :=
  match floating_classify Binary16 (floating_unpack Binary16 raw) with
  | FloatingNormal => true | _ => false
  end.

Local Definition mixed : mma_envelope_spec.
Proof.
  refine {| mma_left_format := Binary16; mma_right_format := Binary32;
            mma_acc_format := Binary32; mma_left_operandb := normal_half;
            mma_right_operandb := floating_raw_validb Binary32;
            mma_acc_operandb := floating_raw_validb Binary32;
            mma_seed_scale := 2^25; mma_product_scale := 2;
            mma_maximum := 8 * 2^25 |}; vm_compute; reflexivity.
Defined.

Local Definition one_term : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 1; mma_denominator := 1;
            mma_flush_noise := 0; mma_rounding_allowances := 0 |}; lia.
Defined.

(** -1 in FP16 times -3 minimum FP32 subnormals adds 3 FP32 units. *)
Local Definition term seed :=
  {| mma_left := [0xbc00]; mma_right := [0x80000003]; mma_accumulator := seed |}.

Example mixed_decode :
  decode_mma_dot mixed one_term (term 2) =
    Some {| mma_initial_units := 2 * 2^25; mma_product_units := [3 * 2^25] |}.
Proof. vm_compute. reflexivity. Qed.

Example mixed_operand_support :
  mma_products mixed [1] [0xbc00] = None /\
  mma_products mixed [0xbc00] [1] = Some [-(2^25)].
Proof. vm_compute. split; reflexivity. Qed.

Example mixed_headroom_and_output :
  mma_guardb mixed one_term (term 5) = true /\
  mma_guardb mixed one_term (term 6) = false /\
  mma_output_check mixed one_term (term 2) 5 = true /\
  mma_output_check mixed one_term (term 2) 6 = false.
Proof. vm_compute. repeat split. Qed.

Example mixed_chain_products :
  mma_chain_products mixed [([0xbc00], [0x80000003]); ([0xbc00], [0x80000003])] =
    Some [3 * 2^25; 3 * 2^25].
Proof. vm_compute. reflexivity. Qed.

Example mixed_two_step_chain :
  mma_chain mixed one_term 2 [([0xbc00], [0x80000003]); ([0xbc00], [0x80000003])] 8.
Proof.
  eapply MmaChainStep with (middle := 5).
  - apply mma_output_check_spec. reflexivity.
  - eapply MmaChainStep with (middle := 8).
    + apply mma_output_check_spec. reflexivity.
    + apply MmaChainDone.
Qed.
