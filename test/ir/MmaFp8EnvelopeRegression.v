(** The FP8 wgmma envelopes (#1549) are not vacuous: concrete dots are guarded and
    their exact results pass, a result outside the budget fails, and non-finite
    operands are outside the guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics.
Import ListNotations.
Open Scope Z_scope.

(* 32 lanes of 1.0: E4M3FN 0x38, E5M2 0x3c. The exact dot is 32.0 = 0x42000000. *)
Definition ones_e4m3 := {| mma_left := repeat 56 32; mma_right := repeat 56 32; mma_accumulator := 0 |}.
Definition ones_e5m2 := {| mma_left := repeat 60 32; mma_right := repeat 60 32; mma_accumulator := 0 |}.

Example e4m3_ones_guarded : mma_guardb e4m3_mma_spec fp8_mma_k32_parameters ones_e4m3 = true.
Proof. vm_compute. reflexivity. Qed.
Example e5m2_ones_guarded : mma_guardb e5m2_mma_spec fp8_mma_k32_parameters ones_e5m2 = true.
Proof. vm_compute. reflexivity. Qed.
Example e4m3_exact_result_checked :
  mma_output_check e4m3_mma_spec fp8_mma_k32_parameters ones_e4m3 1107296256 = true.
Proof. vm_compute. reflexivity. Qed.
Example e5m2_exact_result_checked :
  mma_output_check e5m2_mma_spec fp8_mma_k32_parameters ones_e5m2 1107296256 = true.
Proof. vm_compute. reflexivity. Qed.

(* 32.5 = 0x42020000 is 2^-6 of the norm away, well outside 34 * 2^-13. *)
Example e4m3_far_result_rejected :
  mma_output_check e4m3_mma_spec fp8_mma_k32_parameters ones_e4m3 1107427328 = false.
Proof. vm_compute. reflexivity. Qed.

(* E4M3FN 0x7f is NaN; E5M2 0x7c is +infinity. *)
Example e4m3_nan_operand_unguarded : mma_guardb e4m3_mma_spec fp8_mma_k32_parameters
  {| mma_left := 127 :: repeat 56 31; mma_right := repeat 56 32; mma_accumulator := 0 |} = false.
Proof. vm_compute. reflexivity. Qed.
Example e5m2_infinite_operand_unguarded : mma_guardb e5m2_mma_spec fp8_mma_k32_parameters
  {| mma_left := 124 :: repeat 60 31; mma_right := repeat 60 32; mma_accumulator := 0 |} = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_inner_dimension_unguarded : mma_guardb e4m3_mma_spec fp8_mma_k32_parameters
  {| mma_left := repeat 56 16; mma_right := repeat 56 16; mma_accumulator := 0 |} = false.
Proof. vm_compute. reflexivity. Qed.

(** The bound of the premise (#1648). With normal operands it is the bound of
    [mma_error] at the norm, so the exact result passes and 32.5 fails as above. *)
Example e4m3_ones_bound_is_norm_bound :
  match decode_mma_dot e4m3_mma_spec fp8_mma_k32_parameters ones_e4m3 with
  | Some d => Z.eqb (fp8_mma_error e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters ones_e4m3 d)
      (mma_error fp8_mma_k32_parameters (mma_norm d))
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
Example e4m3_ones_checked_under_bound :
  fp8_mma_output_check e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters ones_e4m3 1107296256 = true /\
  fp8_mma_output_check e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters ones_e4m3 1107427328 = false /\
  fp8_mma_output_check e5m2_mma_spec fp8_mma_k32_parameters e5m2_mma_cap_parameters ones_e5m2 1107296256 = true.
Proof. vm_compute. repeat split. Qed.

(* The GH200 words of docs/validation/mma_edge_operands/gh200-worst.json. One
   subnormal operand (0x01) times 2^8 (E4M3 0x78) gives 0.5 at nominal binade
   2^2; the 31 other products (1.875 * 2^-12 each) are dropped, and the device
   returns 0.5 (0x3f000000), 6.64 times the norm bound. The premise bound
   admits it; the result 0 is outside it. *)
Definition worst_e4m3 :=
  {| mma_left := 1 :: repeat 15 31; mma_right := 120 :: repeat 8 31; mma_accumulator := 0 |}.
Definition worst_e5m2 :=
  {| mma_left := 1 :: repeat 7 31; mma_right := 60 :: repeat 4 31; mma_accumulator := 0 |}.

Example e4m3_worst_binade : fp8_mma_binade e4m3_mma_spec worst_e4m3 = 2^151.
Proof. vm_compute. reflexivity. Qed.
Example e4m3_worst_word :
  mma_guardb e4m3_mma_spec fp8_mma_k32_parameters worst_e4m3 = true /\
  mma_output_check e4m3_mma_spec fp8_mma_k32_parameters worst_e4m3 1056964608 = false /\
  fp8_mma_output_check e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters worst_e4m3 1056964608 = true /\
  fp8_mma_output_check e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters worst_e4m3 0 = false.
Proof. vm_compute. repeat split. Qed.
Example e5m2_worst_word :
  mma_guardb e5m2_mma_spec fp8_mma_k32_parameters worst_e5m2 = true /\
  mma_output_check e5m2_mma_spec fp8_mma_k32_parameters worst_e5m2 931135488 = false /\
  fp8_mma_output_check e5m2_mma_spec fp8_mma_k32_parameters e5m2_mma_cap_parameters worst_e5m2 931135488 = true /\
  fp8_mma_output_check e5m2_mma_spec fp8_mma_k32_parameters e5m2_mma_cap_parameters worst_e5m2 0 = false.
Proof. vm_compute. repeat split. Qed.
