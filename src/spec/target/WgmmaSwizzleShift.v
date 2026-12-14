(** * The shifted 128-byte swizzle descriptor premise of h100@v0 (restated 2026-11-24, #1117)

    A [wgmma] shared-memory matrix descriptor names a K-major operand by its start address, its leading and stride
    byte offsets (LBO, SBO), its swizzle mode and its matrix base offset (PTX ISA 9.7.17.5.1.2.2,
    spec/machine/WgmmaTf32Contraction.v). The machine's address map [wg_k_address] reads element [(r, k)] of an
    operand at the 128-byte swizzle ([Swizzle<3,4,3>]: bits 4-6 XOR bits 7-9) of the absolute linear address
    [S + (r/8)*SBO + (r mod 8)*128 + 4*k]. For the descriptors it accepts ([wg_descriptor_validb]) each 8-row group
    starts at a 1024-byte pattern boundary and the base offset is 0, the documented case.

    The tap-reuse form of the direct TF32 [wgmma] convolution (analyses/wgmma/WgmmaConvPlan.v,
    [wc_tap_reuse_adopted]) stages one input region per filter row and points the [A] descriptor of tap [kw] at the
    region's row [kw]: its start lies [128*j] bytes ([j = kw mod 8] rows) past a 1024-byte pattern boundary. The
    premise is that the device then reads what the machine's map says, the absolute swizzle:

    - for a 128-byte swizzle K-major descriptor with LBO 16 and SBO 1024 bytes (the canonical layout of 128-byte
      rows, 8-row groups 1024 bytes apart), a start that is 32-byte aligned (a K slice of 8 TF32 words) whose row
      phase [j = (start >> 7) & 7] is one of the listed shifts, and the base offset field [0];
    - each element [(r, k)], [r < rows], [k < 8], is read at [wg_k_address]: the word that the 128-byte swizzle
      places at row [j + r] past the pattern boundary ([wg_sw128_descriptor_reads]).

    History. The premise was first adopted (2026-11-16, profile h100-wgmma-sw128-shift/v1) with the base offset
    field [j], as the PTX ISA formula "base offset = (pattern start addr >> 0x7) & 0x7" says. Its litmus on a TACC
    Vista GH200 (2026-11-17, docs/validation/h100_device_premises/) refuted that form: with base offset [j] the
    device swizzles relative to the start (24 of 24 premise rows mismatched, every output matched the relative map).
    The same run's diagnostic rows with base offset [0] (as CuTe sets it) matched the absolute map on all 32 rows
    (shifts 0..7, N = 32 and 64, generic and TMA placement, 16 rounds each), and a wrong base offset [(j+1) & 7]
    matched neither map. All 96 rows agree with a device row phase [(j + r - base offset) mod 8]. The premise is
    restated (profile h100-wgmma-sw128-shift/v2) with the base offset field [0]; the evidence of its form so far
    is that diagnostic, and the restated litmus asserts it.

    Phase [0] with base offset [0] is the documented case that the machine already models (and that the CuTe
    cross-check of docs/validation/wgmma_tf32_model/ covers). The h100@v0 instance lists only the shifts the tap
    reuse kernel uses: [0..6], one per filter column of a filter at most 7 columns wide.

    [read d r k] is the device's behaviour: the shared-memory byte address from which a [wgmma] with descriptor
    [d] reads element [(r, k)] of its operand. It is a parameter of the theorems that use the premise, never an
    axiom. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Import ListNotations.
Open Scope Z_scope.

(** ** The descriptors of the premise *)
(** The row of the start within its 1024-byte pattern: [(start address >> 7) & 7]. *)
Definition wg_sw128_phase (d:wg_descriptor) : Z := (wg_start d/8) mod 8.
Definition wg_sw128_modeb (d:wg_descriptor) : bool :=
  match wg_swizzle_mode d with WgSwizzle128=>true | _=>false end.
(** The narrow class: fields in range, 128-byte swizzle, LBO 16 and SBO 1024 bytes, a 32-byte aligned start whose
    phase is a listed shift, base offset 0, [rows] a positive multiple of 8 up to 256, and every row line
    read below [2^18]. *)
Definition wg_sw128_shiftedb (shifts:list Z) (d:wg_descriptor) (rows:nat) : bool :=
  wg_fields_rangeb d && wg_sw128_modeb d && (wg_leading d=?1) && (wg_stride d=?64) &&
  (wg_start d mod 2=?0) && existsb (Z.eqb (wg_sw128_phase d)) shifts && (wg_base_offset d=?0) &&
  Nat.ltb 0 rows && Nat.eqb (rows mod 8) 0 && Nat.leb rows 256 &&
  (16*wg_start d-(16*wg_start d) mod 128+128*Z.of_nat rows<=?2^18).

(** ** The premise *)
Definition wgmma_sw128_shift_conformance (shifts:list Z) (read:wg_descriptor->nat->nat->Z) : Prop :=
  forall d rows r k,wg_sw128_shiftedb shifts d rows=true -> (r<rows)%nat -> (k<8)%nat -> read d r k=wg_k_address d r k.
(** The shifts of the tap-reuse kernel: one per filter column, filters at most 7 columns wide. *)
Definition h100_wgmma_sw128_shifts : list Z := [0;1;2;3;4;5;6].
(** The h100@v0 instance (h100-wgmma-sw128-shift/v2, restated 2026-11-24 with base offset 0, #1117). *)
Definition h100_wgmma_sw128_shift_conformance (read:wg_descriptor->nat->nat->Z) : Prop :=
  wgmma_sw128_shift_conformance h100_wgmma_sw128_shifts read.

(** ** Facts of the model (no premise) *)
(** The word the 128-byte swizzle places at row [rho] and word [c] of a pattern-aligned region at byte [P] (the
    TMA [SWIZZLE_128B] placement of a box of 128-byte rows at a 1024-byte aligned address). *)
Definition wg_sw128_placed (P rho c:Z) : Z := wg_xor_swizzle 3 (P+128*rho+4*c).
(** The descriptor of the operand whose first row starts at byte [address]: base offset [0] (#1117). *)
Definition wg_sw128_descriptor (address:Z) : wg_descriptor :=
  {|wg_start:=address/16;wg_leading:=1;wg_stride:=64;wg_base_offset:=0;
    wg_swizzle_mode:=WgSwizzle128|}.

(** A descriptor of the class reads row [r] at [128*r] bytes past its start. *)
Lemma wg_sw128_shifted_linear : forall shifts d rows r k,wg_sw128_shiftedb shifts d rows=true ->
  wg_k_address d r k=wg_xor_swizzle 3 (16*wg_start d+128*Z.of_nat r+4*Z.of_nat k).
Proof.
  intros shifts d rows r k Class;unfold wg_sw128_shiftedb in Class.
  repeat rewrite andb_true_iff in Class.
  destruct Class as [[[[[[[[[[_ Mode] Lead] Stride] _] _] _] _] _] _] _].
  apply Z.eqb_eq in Stride.
  unfold wg_k_address,wg_linear_address;unfold wg_sw128_modeb in Mode.
  destruct (wg_swizzle_mode d);try discriminate;cbn [wg_swizzle_bits wg_swizzle_width].
  rewrite Stride;f_equal.
  pose proof (Nat.div_mod_eq r 8) as R.
  assert (E:Z.of_nat r=8*Z.of_nat (r/8)+Z.of_nat (r mod 8)) by lia.
  rewrite E;change (wg_swizzle_width WgSwizzle128) with 128;lia.
Qed.

(** The descriptor [wg_sw128_descriptor] at [j] rows and [q] K slices past a pattern boundary [P] is in the class
    of a listed shift [j] when its rows end below [2^18]. *)
Lemma wg_sw128_descriptor_shifted : forall shifts P j q rows,
  0<=P -> P mod 1024=0 -> 0<=j<8 -> 0<=q<4 -> In j shifts ->
  (0<rows)%nat -> (rows mod 8=0)%nat -> (rows<=256)%nat -> P+128*j+128*Z.of_nat rows<=2^18 ->
  wg_sw128_shiftedb shifts (wg_sw128_descriptor (P+128*j+32*q)) rows=true.
Proof.
  intros shifts P j q rows P0 PA J Q Member R0 R8 R256 Fit.
  assert (Pk:P=1024*(P/1024)) by (pose proof (Z.div_mod P 1024 ltac:(lia));lia).
  set (p:=P/1024) in *.
  assert (Start:(P+128*j+32*q)/16=64*p+8*j+2*q).
  { rewrite Pk;replace (1024*p+128*j+32*q) with ((64*p+8*j+2*q)*16) by ring;apply Z.div_mul;lia. }
  assert (Phase:(P+128*j+32*q)/128=8*p+j).
  { rewrite Pk;replace (1024*p+128*j+32*q) with (32*q+(8*p+j)*128) by ring.
    rewrite Z.div_add by lia;rewrite (Z.div_small (32*q) 128) by lia;ring. }
  assert (Pm:(8*p+j) mod 8=j) by (rewrite Z.add_comm,Z.mul_comm,Z.mod_add by lia;apply Z.mod_small;lia).
  unfold wg_sw128_shiftedb,wg_sw128_descriptor,wg_sw128_phase,wg_sw128_modeb,wg_fields_rangeb;
    cbn [wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  rewrite Start.
  assert (Ph:(64*p+8*j+2*q)/8 mod 8=j).
  { replace (64*p+8*j+2*q) with (2*q+(8*p+j)*8) by ring.
    rewrite Z.div_add by lia;rewrite (Z.div_small (2*q) 8) by lia;rewrite Z.add_0_l;exact Pm. }
  rewrite Ph.
  assert (Low:(16*(64*p+8*j+2*q)) mod 128=32*q).
  { replace (16*(64*p+8*j+2*q)) with (32*q+(8*p+j)*128) by ring.
    rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  rewrite Low.
  assert (Ex:existsb (Z.eqb j) shifts=true) by (apply existsb_exists;exists j;split;[exact Member|apply Z.eqb_refl]).
  rewrite Ex.
  assert (Mod2:(64*p+8*j+2*q) mod 2=0).
  { replace (64*p+8*j+2*q) with ((32*p+4*j+q)*2) by ring;apply Z.mod_mul;lia. }
  rewrite Mod2.
  repeat rewrite andb_true_iff;repeat split;
    first [apply Z.leb_le|apply Z.ltb_lt|apply Z.eqb_eq|apply Nat.ltb_lt|apply Nat.eqb_eq|apply Nat.leb_le];
    try lia;try reflexivity.
Qed.

(** The descriptor at [j] rows and [q] K slices past a pattern boundary [P] reads element [(r, k)] at the word that
    the 128-byte swizzle places at row [j + r] and word [8*q + k] of the region at [P]. *)
Lemma wg_sw128_descriptor_reads : forall P j q r k,
  P mod 1024=0 -> 0<=j -> 0<=q<4 ->
  wg_k_address (wg_sw128_descriptor (P+128*j+32*q)) r k=wg_sw128_placed P (j+Z.of_nat r) (8*q+Z.of_nat k).
Proof.
  intros P j q r k PA J Q.
  assert (Pk:P=1024*(P/1024)) by (pose proof (Z.div_mod P 1024 ltac:(lia));lia).
  set (p:=P/1024) in *.
  assert (Start:(P+128*j+32*q)/16=64*p+8*j+2*q).
  { rewrite Pk;replace (1024*p+128*j+32*q) with ((64*p+8*j+2*q)*16) by ring;apply Z.div_mul;lia. }
  unfold wg_k_address,wg_linear_address,wg_sw128_descriptor,wg_sw128_placed;
    cbn [wg_start wg_leading wg_stride wg_swizzle_mode wg_swizzle_bits wg_swizzle_width].
  rewrite Start;f_equal.
  pose proof (Nat.div_mod_eq r 8) as R.
  assert (E:Z.of_nat r=8*Z.of_nat (r/8)+Z.of_nat (r mod 8)) by lia.
  rewrite E;change (wg_swizzle_width WgSwizzle128) with 128;rewrite Pk;ring.
Qed.

(** Under the premise, a descriptor of the class reads the region's shifted rows. *)
Theorem wgmma_sw128_shift_reads : forall shifts read,wgmma_sw128_shift_conformance shifts read ->
  forall P j q rows r k,
  0<=P -> P mod 1024=0 -> 0<=j<8 -> 0<=q<4 -> In j shifts ->
  (0<rows)%nat -> (rows mod 8=0)%nat -> (rows<=256)%nat -> P+128*j+128*Z.of_nat rows<=2^18 ->
  (r<rows)%nat -> (k<8)%nat ->
  read (wg_sw128_descriptor (P+128*j+32*q)) r k=wg_sw128_placed P (j+Z.of_nat r) (8*q+Z.of_nat k).
Proof.
  intros shifts read Conforming P j q rows r k P0 PA J Q Member R0 R8 R256 Fit R K.
  rewrite (Conforming _ rows r k (wg_sw128_descriptor_shifted shifts P j q rows P0 PA J Q Member R0 R8 R256 Fit) R K).
  apply wg_sw128_descriptor_reads;lia.
Qed.
