(** * Equal loads of dense FP32 words have equal byte cells (#1639 step 3b, item (2), phase A).
    A successful load through a dense rank-one Store32 view ([StoreEvents.gp_dense32]) reads the four byte cells
    of its word and decodes them; the decoding is injective on four valid bytes. So two dense words whose loads
    return the same binding hold the same bytes ([gp_load_same_cells]). Phase A uses it for the workgroup
    duplicate WT of a kept intermediate T: the kernel's run leaves equal loads of T[CR*r + k] and WT[k - KA*d]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents TypedMemory TypedStorage.
From Kcert.Analyses.phases Require Import PhaseRun WordCells.
From Kcert.Forms.loop_map_group_pipeline Require Import StoreEvents.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_load_word : forall iw cfg ctx m b dv E i val, runtime_view_layout b = Some dv -> gp_dense32 dv E ->
  eval_runtime_memref_load iw cfg ctx m b [Bits Index i] = Returned val ->
  exists bytes, length bytes = 4%nat /\ Forall byte_valid bytes /\
    (forall n, (n < 4)%nat -> phase_cell m (view_allocation dv) (4 * (view_offset dv + i) + Z.of_nat n) = nth_error bytes n) /\
    runtime_load_value b (make_bits iw (storage_type Store32) (decode_integer (config_byte_order cfg) bytes)) = Returned val.
Proof.
  intros iw cfg ctx m b dv E i val L De Ld.
  destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Ld) as [ev Tr].
  destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Tr) as [dv' [cont [L' [Tm Lv]]]].
  rewrite L in L'; injection L' as <-.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Tm) as [Vd [[_ [a [Fa [Rb Ev]]]] [_ [Al [Wd [Ec Off]]]]]].
  destruct (gp_dense_cell iw dv E _ _ De Off) as [i' [Ai [_ Oi]]]; injection Ai as <-.
  pose proof (proj1 De) as W32; rewrite W32 in Wd.
  rewrite Wd in Rb, Ev; rewrite Oi in Rb; rewrite Al in Fa.
  destruct Vd as [a' [_ [_ [_ [_ [_ [_ [_ [Len Val]]]]]]]]]; rewrite Wd in Len.
  exists (event_bytes ev); split; [exact Len|split; [exact Val|split]].
  - intros n Hn; unfold phase_cell; rewrite Fa; exact (cells_read_bytes _ _ _ _ Rb n Hn).
  - rewrite <- Ev, Ec; exact Lv.
Qed.

Lemma gp_load_value_inj : forall b1 b2 t z1 z2 val,
  runtime_load_value b1 (Bits t z1) = Returned val -> runtime_load_value b2 (Bits t z2) = Returned val -> z1 = z2.
Proof.
  intros b1 b2 t z1 z2 val L1 L2.
  destruct b1; cbn in L1; try discriminate; destruct b2; cbn in L2; try discriminate;
    injection L1 as <-; injection L2 as E; congruence.
Qed.

Theorem gp_load_same_cells : forall iw cfg ctx m b1 b2 d1 d2 E1 E2 i1 i2 val,
  runtime_view_layout b1 = Some d1 -> gp_dense32 d1 E1 -> runtime_view_layout b2 = Some d2 -> gp_dense32 d2 E2 ->
  eval_runtime_memref_load iw cfg ctx m b1 [Bits Index i1] = Returned val ->
  eval_runtime_memref_load iw cfg ctx m b2 [Bits Index i2] = Returned val ->
  forall n, (n < 4)%nat ->
    phase_cell m (view_allocation d1) (4 * (view_offset d1 + i1) + Z.of_nat n) =
    phase_cell m (view_allocation d2) (4 * (view_offset d2 + i2) + Z.of_nat n).
Proof.
  intros iw cfg ctx m b1 b2 d1 d2 E1 E2 i1 i2 val L1 D1 L2 D2 Ld1 Ld2 n Hn.
  destruct (gp_load_word _ _ _ _ _ _ _ _ _ L1 D1 Ld1) as [y1 [Ln1 [V1 [C1 R1]]]].
  destruct (gp_load_word _ _ _ _ _ _ _ _ _ L2 D2 Ld2) as [y2 [Ln2 [V2 [C2 R2]]]].
  unfold make_bits in R1, R2.
  pose proof (gp_load_value_inj _ _ _ _ _ _ R1 R2) as Z12.
  unfold normalize_bits in Z12.
  change (scalar_modulus iw (storage_type Store32)) with (2^32) in Z12.
  pose proof (decode_integer_range (config_byte_order cfg) y1 V1) as Q1; rewrite Ln1 in Q1.
  pose proof (decode_integer_range (config_byte_order cfg) y2 V2) as Q2; rewrite Ln2 in Q2.
  change (byte_capacity 4) with (2^32) in Q1, Q2.
  rewrite !Z.mod_small in Z12 by assumption.
  assert (y1 = y2) as <-.
  { rewrite <- (encode_decode_integer (config_byte_order cfg) Store32 y1 Ln1 V1).
    rewrite <- (encode_decode_integer (config_byte_order cfg) Store32 y2 Ln2 V2).
    rewrite Z12; reflexivity. }
  rewrite (C1 n Hn), (C2 n Hn); reflexivity.
Qed.
