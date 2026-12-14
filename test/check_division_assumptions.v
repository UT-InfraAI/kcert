(** Supplemental strict audit: all original strict entries remain unchanged. *)
From Kcert.Spec.ir Require Import FloatingCompute NormalizedFloating NormalizedPrimitive FloatingArithmeticTotality.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.profiles.a100_v0 Require Import Floating.
Print Assumptions floating_compute_divide.
Print Assumptions floating_compute_binary_supported.
Print Assumptions floating_compute_binary_total.
Print Assumptions floating_compute_binary_valid.
Print Assumptions floating_compute_binary_congruent.
Print Assumptions construct_normalized_floating_sound.
Print Assumptions decode_normalized_primitive_sound.
Print Assumptions floating_scalar_total.
Print Assumptions a100_half_division_excluded.
Print Assumptions a100_round_nearest_away_excluded.
