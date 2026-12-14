(** Compact #49 schedule entry shapes and published indexing. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Analyses.numerics Require Import PhaseTailLayout WgmmaVolumeWord.
From Kcert.Spec.target Require Import TmaIm2col5.
From Kcert.Emit Require Import WgmmaConvPrinter WgmmaCompactVolumePrinter CompactVolumeChannelGate.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout CompactIm2col CompactStore
  CompactChannel CompactMaximum CompactReductionBounds CompactArithmetic CompactTailAddress CompactView.
Import ListNotations.
Local Open Scope nat_scope.

Example compact_49_accepts_eight_tap_shapes :
  forallb (fun d=>forallb (fun h=>forallb (fun w=>
    wcvc_layoutb (wp3_shape 32 64 16 32 32 d h w)) [1;2]) [1;2]) [1;2] = true.
Proof. vm_compute. reflexivity. Qed.

Example compact_49_rejects_an_incompatible_input_channel_count :
  wcvc_layoutb (wp3_shape 16 64 16 32 32 2 2 2) = false.
Proof. vm_compute. reflexivity. Qed.

Example compact_49_distinguishes_high_border_and_zero_fill :
  i5_width (l49_im2col_map 16) = 32%Z /\
  i5_upper_w (l49_im2col_map 16) = 0%Z /\
  i5_lower_w (l49_im2col_map 16) = 0%Z.
Proof. repeat split; reflexivity. Qed.

Example compact_49_last_channel_pair :
  let n := l49_tile_word 0 0 3 (l49_accumulator_register 14 0) in
  n = 62%nat /\ l49_tile_word 0 0 3 (l49_accumulator_register 14 1) = 63%nat.
Proof. vm_compute. split; reflexivity. Qed.

Example compact_49_last_phase_byte :
  (l49_slice_words * 4 * 8 = 536870912)%Z.
Proof. vm_compute. reflexivity. Qed.
