(** * Scalar semantics and rejection cases *)

From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition i1 := Integer W1.
Definition i8 := Integer W8.
Definition i32 := Integer W32.
Definition i64 := Integer W64.

Definition operation (code : scalar_opcode) (inputs : list scalar_type)
    (output : scalar_type) : scalar_operation :=
  {| scalar_instruction := code; scalar_operands := inputs;
     scalar_result := output; scalar_properties := [] |}.

Definition with_properties (o : scalar_operation) (props : list scalar_property) :=
  {| scalar_instruction := scalar_instruction o; scalar_operands := scalar_operands o;
     scalar_result := scalar_result o; scalar_properties := props |}.

Definition binary (code : binary_opcode) (t : scalar_type) := operation (Binary code) [t; t] t.
Definition comparison (p : integer_predicate) (t : scalar_type) := operation (Compare p) [t; t] i1.

Example add_wraps : eval_scalar Index64 (binary Add i8) [Bits i8 255; Bits i8 1] = Returned (Bits i8 0).
Proof. vm_compute. reflexivity. Qed.

Example subtract_wraps : eval_scalar Index64 (binary Sub i8) [Bits i8 0; Bits i8 1] = Returned (Bits i8 255).
Proof. vm_compute. reflexivity. Qed.

Example multiply_wraps : eval_scalar Index64 (binary Mul i8) [Bits i8 128; Bits i8 2] = Returned (Bits i8 0).
Proof. vm_compute. reflexivity. Qed.

Example index_width_changes_result :
  (eval_scalar Index32 (binary Add Index) [Bits Index 4294967295; Bits Index 1],
   eval_scalar Index64 (binary Add Index) [Bits Index 4294967295; Bits Index 1]) =
  (Returned (Bits Index 0), Returned (Bits Index 4294967296)).
Proof. vm_compute. reflexivity. Qed.

Example ten_comparisons_use_signed_and_unsigned_views :
  map (fun p => eval_scalar Index64 (comparison p i8) [Bits i8 128; Bits i8 127])
    [Eq; Ne; SLt; SLe; SGt; SGe; ULt; ULe; UGt; UGe] =
  map (fun z => Returned (Bits i1 z)) [0; 1; 1; 1; 0; 0; 0; 0; 1; 1].
Proof. vm_compute. reflexivity. Qed.

Example signed_division_rounds_toward_zero :
  eval_scalar Index64 (binary DivS i8) [Bits i8 249; Bits i8 3] = Returned (Bits i8 254).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_division_uses_high_bit :
  eval_scalar Index64 (binary DivU i8) [Bits i8 249; Bits i8 3] = Returned (Bits i8 83).
Proof. vm_compute. reflexivity. Qed.

Example signed_remainder_keeps_dividend_sign :
  eval_scalar Index64 (binary RemS i8) [Bits i8 249; Bits i8 3] = Returned (Bits i8 255).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_remainder :
  eval_scalar Index64 (binary RemU i8) [Bits i8 250; Bits i8 3] = Returned (Bits i8 1).
Proof. vm_compute. reflexivity. Qed.

Example zero_divisor_is_undefined :
  eval_scalar Index64 (binary DivS i8) [Bits i8 1; Bits i8 0] = Undefined "division or remainder by zero".
Proof. vm_compute. reflexivity. Qed.

Example signed_division_overflow_is_undefined :
  eval_scalar Index64 (binary DivS i8) [Bits i8 128; Bits i8 255] = Undefined "signed division overflow".
Proof. vm_compute. reflexivity. Qed.

Example signed_remainder_corner_has_distinct_admission :
  (eval_scalar Index64 (binary RemS i8) [Bits i8 128; Bits i8 255],
   scalar_defined_check Index64 (binary RemS i8) [Bits i8 128; Bits i8 255]) =
  (Returned (Bits i8 0), false).
Proof. vm_compute. reflexivity. Qed.

Example poison_propagates_without_becoming_undefined :
  eval_scalar Index64 (binary DivS i8) [Poison i8; Bits i8 1] = Returned (Poison i8).
Proof. vm_compute. reflexivity. Qed.

Example zero_divisor_is_not_hidden_by_poison_dividend :
  eval_scalar Index64 (binary DivU i8) [Poison i8; Bits i8 0] = Undefined "division or remainder by zero".
Proof. vm_compute. reflexivity. Qed.

Example bitwise_operations :
  map (fun code => eval_scalar Index64 (binary code i8) [Bits i8 170; Bits i8 15]) [And; Or; Xor] =
  map (fun z => Returned (Bits i8 z)) [10; 175; 165].
Proof. vm_compute. reflexivity. Qed.

Example shift_left_wraps :
  eval_scalar Index64 (binary ShiftLeft i8) [Bits i8 255; Bits i8 1] = Returned (Bits i8 254).
Proof. vm_compute. reflexivity. Qed.

Example right_shifts_have_different_fill :
  map (fun code => eval_scalar Index64 (binary code i8) [Bits i8 128; Bits i8 1]) [ShiftRightS; ShiftRightU] =
  map (fun z => Returned (Bits i8 z)) [192; 64].
Proof. vm_compute. reflexivity. Qed.

Example oversized_shifts_produce_poison :
  map (fun code => eval_scalar Index64 (binary code i8) [Bits i8 1; Bits i8 8])
    [ShiftLeft; ShiftRightS; ShiftRightU] =
  [Returned (Poison i8); Returned (Poison i8); Returned (Poison i8)].
Proof. vm_compute. reflexivity. Qed.

Example high_bit_shift_count_is_unsigned :
  eval_scalar Index64 (binary ShiftRightS i8) [Bits i8 128; Bits i8 255] = Returned (Poison i8).
Proof. vm_compute. reflexivity. Qed.

Example poison_result_fails_defined_check :
  scalar_defined_check Index64 (binary ShiftLeft i8) [Bits i8 1; Bits i8 8] = false.
Proof. vm_compute. reflexivity. Qed.

Example i1_extensions_differ :
  map (fun code => eval_scalar Index64 (operation (Cast code) [i1] i8) [Bits i1 1]) [ExtendS; ExtendU] =
  [Returned (Bits i8 255); Returned (Bits i8 1)].
Proof. vm_compute. reflexivity. Qed.

Example truncation_keeps_low_bits :
  eval_scalar Index64 (operation (Cast Truncate) [i32] i8) [Bits i32 65535] = Returned (Bits i8 255).
Proof. vm_compute. reflexivity. Qed.

Example index_cast_extension_differ :
  map (fun code => eval_scalar Index64 (operation (Cast code) [i32] Index) [Bits i32 4294967295])
    [IndexCastS; IndexCastU] = [Returned (Bits Index 18446744073709551615); Returned (Bits Index 4294967295)].
Proof. vm_compute. reflexivity. Qed.

Example index_cast_narrows_at_configured_width :
  eval_scalar Index32 (operation (Cast IndexCastU) [i64] Index) [Bits i64 4294967296] = Returned (Bits Index 0).
Proof. vm_compute. reflexivity. Qed.

Example select_ignores_unselected_poison :
  eval_scalar Index64 (operation Select [i1; i8; i8] i8) [Bits i1 0; Poison i8; Bits i8 7] = Returned (Bits i8 7).
Proof. vm_compute. reflexivity. Qed.

Example select_poison_condition_produces_poison :
  eval_scalar Index64 (operation Select [i1; i8; i8] i8) [Poison i1; Bits i8 1; Bits i8 2] = Returned (Poison i8).
Proof. vm_compute. reflexivity. Qed.

Example constant_payload_is_canonical :
  (validate_scalar_operation Index64 (operation (Constant 255) [] i8),
   validate_scalar_operation Index64 (operation (Constant 256) [] i8)) = (true, false).
Proof. vm_compute. reflexivity. Qed.

Example unsupported_property_and_duplicate_are_rejected :
  map (fun props => validate_scalar_operation Index64 (with_properties (binary Add i8) props))
    [[OverflowFlags false false]; [OverflowFlags true false]; [ExactFlag];
     [OverflowFlags false false; OverflowFlags false false]; [UnknownProperty "new_mode"]] =
  [true; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Example wrong_operand_or_result_type_is_rejected :
  map (validate_scalar_operation Index64)
    [operation (Binary Add) [i8; i32] i8;
     operation (Compare ULt) [i8; i8] i8;
     operation (Cast ExtendU) [i32] i8;
     operation (Cast IndexCastS) [Index] Index;
     operation (Binary Add) [i8] i8;
     operation (UnknownScalar "arith.ceildivui") [i8; i8] i8] =
  [false; false; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Example bad_runtime_binding_is_unsupported :
  eval_scalar Index64 (binary Add i8) [Bits i8 256; Bits i8 0] = Unsupported "scalar operand binding".
Proof. vm_compute. reflexivity. Qed.

Example exhaustion_and_blocking_are_distinct :
  @Exhausted scalar_value <> Blocked "barrier".
Proof. discriminate. Qed.
