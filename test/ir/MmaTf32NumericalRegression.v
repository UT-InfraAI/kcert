(** Finite checks of the TF32 rounding and the A100 TF32 MMA envelope (#366).
    These examples check the model; test/native/check_a100_mma_tf32_envelope.py
    supplies the hardware evidence. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
Import ListNotations.
Open Scope Z_scope.

(** Rounding: ties away from zero, carries into the exponent, overflow, NaN. *)
Example tf32_tie_up : tf32_rna_word 1065357312=1065361408. (* 0x3f801000 -> 0x3f802000 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_below_tie : tf32_rna_word 1065357311=1065353216. (* 0x3f800fff -> 0x3f800000 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_negative_tie : tf32_rna_word 3212840960=3212845056. (* 0xbf801000 -> 0xbf802000 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_subnormal_tie : tf32_rna_word 4096=8192. (* 0x1000 -> 0x2000 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_smallest_subnormal : tf32_rna_word 1=0.
Proof. vm_compute;reflexivity. Qed.
Example tf32_overflow : tf32_rna_word 2139091968=2139095040. (* 0x7f7ff000 -> +inf *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_largest_finite : tf32_rna_word 2139090943=2139086848. (* 0x7f7fefff -> 0x7f7fe000 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_infinity : tf32_rna_word 4286578688=4286578688. (* -inf *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_low_payload_nan : tf32_rna_word 2139095041=tf32_canonical_nan. (* 0x7f800001 *)
Proof. vm_compute;reflexivity. Qed.
Example tf32_negative_nan : tf32_rna_word 4290772993=tf32_canonical_nan. (* 0xffc00001 *)
Proof. vm_compute;reflexivity. Qed.

Definition one := 1065353216.
Definition dot left right seed := {|mma_tf32_left:=left;mma_tf32_right:=right;mma_tf32_accumulator:=seed|}.
Definition p := a100_mma_tf32_envelope_parameters.
Example unit_tile_guard : mma_tf32_guardb p (dot (repeat one 8) (repeat one 8) 0)=true.
Proof. vm_compute;reflexivity. Qed.
Example unit_tile_exact : mma_tf32_output_check p (dot (repeat one 8) (repeat one 8) 0) 1090519040=true. (* 8.0 *)
Proof. vm_compute;reflexivity. Qed.
Example unit_tile_nearby : mma_tf32_output_check p (dot (repeat one 8) (repeat one 8) 0) 1090519041=true.
Proof. vm_compute;reflexivity. Qed.
Example unit_tile_far : mma_tf32_output_check p (dot (repeat one 8) (repeat one 8) 0) 1090519296=false.
Proof. vm_compute;reflexivity. Qed.
Example subnormal_operands_rejected : mma_tf32_guardb p (dot (repeat 524288 8) (repeat one 8) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example subnormal_accumulator_supported : mma_tf32_guardb p (dot (repeat one 8) (repeat one 8) 1)=true.
Proof. vm_compute;reflexivity. Qed.
Example non_tf32_operand_rejected : mma_tf32_guardb p (dot (1065353217::repeat one 7) (repeat one 8) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example nan_operand_rejected : mma_tf32_guardb p (dot (tf32_canonical_nan::repeat one 7) (repeat one 8) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example infinite_seed_rejected : mma_tf32_guardb p (dot (repeat one 8) (repeat one 8) 2139095040)=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_headroom_rejected : mma_tf32_guardb p (dot (repeat 2139086848 8) (repeat 1073741824 8) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example short_tile_rejected : mma_tf32_guardb p (dot (repeat one 7) (repeat one 7) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example infinite_result_fails_check : mma_tf32_output_check p (dot (repeat one 8) (repeat one 8) 0) 2139095040=false.
Proof. vm_compute;reflexivity. Qed.
(** The measured worst case "seed 1 plus eight products 2^-25" (2 FP32 units low) is accepted. *)
Example truncated_accumulation_accepted :
  mma_tf32_output_check p (dot (repeat 855638016 8) (repeat one 8) one) one=true.
Proof. vm_compute;reflexivity. Qed.
