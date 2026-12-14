(** * Software FP8 decode on targets without FP8 conversions (#1549).

    sm_80 has no FP8 [cvt], so an FP8-weight kernel on A100 decodes the stored
    bytes with integer operations. For E4M3FN the magnitude bits move into an
    FP32 word ([bits << 20]) whose value is the FP8 value times [2^-120]; one
    FP32 multiply by [2^120] is exact, and the single NaN code [0x7f] is
    selected separately. For E5M2 the byte is the upper half of an FP16 word,
    so [bits << 8] reinterpreted as FP16 and widened exactly to FP32 is the
    decoded value, infinities and NaNs included. Both decodes are checked
    against the IR's [FloatConvert] semantics on all 256 codes. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingMode FloatingResult.
Import ListNotations.
Open Scope Z_scope.

(** FP32 bits of [2^120] and of the canonical quiet NaN the decode selects. *)
Definition fp32_two_pow_120 : Z := 2071986176.
Definition fp32_quiet_nan : Z := 2143289344.

Definition e4m3_software_decode (raw : Z) : option Z :=
  let sign := Z.shiftl (Z.land raw 128) 24 in
  let magnitude := Z.land raw 127 in
  if magnitude =? 127 then Some fp32_quiet_nan
  else floating_compute_binary Binary32 NearestEven ComputeMultiply
    (Z.lor sign (Z.shiftl magnitude 20)) fp32_two_pow_120.

Definition e5m2_software_decode (raw : Z) : option Z :=
  floating_compute_format_sat Binary16 Binary32 NearestEven false (Z.shiftl raw 8).

(** Decoded FP32 words agree, except that any FP8 NaN may decode to any FP32
    NaN: NaN payloads are not observed. *)
Definition fp32_word_agreeb (left right : option Z) : bool :=
  match left, right with
  | Some x, Some y =>
      (x =? y) || (floating_nanb Binary32 x && floating_nanb Binary32 y)
  | _, _ => false
  end.

Definition fp8_software_decode_checkb fp8 decode : bool :=
  forallb (fun raw => fp32_word_agreeb (decode raw)
    (floating_compute_format_sat fp8 Binary32 NearestEven false raw))
    (map Z.of_nat (seq 0 256)).

Lemma fp8_software_decode_check_sound : forall fp8 decode raw,
  fp8_software_decode_checkb fp8 decode = true -> 0 <= raw < 256 ->
  fp32_word_agreeb (decode raw) (floating_compute_format_sat fp8 Binary32 NearestEven false raw) = true.
Proof.
  intros fp8 decode raw Check Range.
  unfold fp8_software_decode_checkb in Check.
  rewrite forallb_forall in Check; apply Check.
  apply in_map_iff; exists (Z.to_nat raw); split; [apply Z2Nat.id; lia|].
  apply in_seq; lia.
Qed.

Theorem e4m3_software_decode_exact : forall raw, 0 <= raw < 256 ->
  fp32_word_agreeb (e4m3_software_decode raw)
    (floating_compute_format_sat Float8E4M3FN Binary32 NearestEven false raw) = true.
Proof.
  intros raw Range; apply fp8_software_decode_check_sound; [vm_compute; reflexivity|exact Range].
Qed.

Theorem e5m2_software_decode_exact : forall raw, 0 <= raw < 256 ->
  fp32_word_agreeb (e5m2_software_decode raw)
    (floating_compute_format_sat Float8E5M2 Binary32 NearestEven false raw) = true.
Proof.
  intros raw Range; apply fp8_software_decode_check_sound; [vm_compute; reflexivity|exact Range].
Qed.
