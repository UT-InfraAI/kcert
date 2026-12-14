(** * The printed plan of the pre-split TF32 [wgmma] GEMM kernel (#798, part B3; part of #594 and #598).
    emit/WgmmaPresplitGemmPrinter.v prints the pre-split kernel with 384
    threads per block: a producer warpgroup and two consumer warpgroups, which
    compute the two [64]-row halves of one [128 x 160] block tile at a time
    (spec/machine/WgmmaPresplitContraction.v, the tile order of
    spec/machine/WgmmaWideContraction.v).

    The operands are the two-plane workspaces of the pre-split stage
    (spec/machine/PresplitTf32Gemm.v): word [r*Kp + k] of a workspace is the
    hi word of row [r] at term [k] and word [LO + r*Kp + k] its lo word. The
    machine instance of a caller ([wpl_shape]) has the depth [D] of the
    [64 x 128] kernels, [kact] rounded up to a multiple of 32, with
    [pad = D - kact] leading [+0] terms ([wgg_depth], [wgg_pad]), and its
    expanded words are [wps_xa gs A pad], [wps_xb gs B pad].

    A K chunk is 32 terms. The ring has [wpl_stages = 3] stages of 73728
    bytes from the 1024-byte aligned shared address [base]; a stage holds,
    each in the canonical K-major layout with the 128-byte swizzle (rows of
    128 bytes, 32 words):
    - at 0 the A hi block tile ([128] rows, 16384 bytes, half [j] at [8192*j]),
      at 16384 the A lo block tile;
    - at 32768 the B hi tile ([160] rows, 20480 bytes), at 53248 the B lo tile.
    Each operand is one rank-3 TMA box ([32] terms x rows x the [2] planes)
    with [SWIZZLE_128B]: the box element of term [kk], row [r] and plane [l] lands at
    word [wgg_swizzle_word (32*r + kk)] of the plane's tile ([wpl_box_a],
    [wpl_box_b], [wpl_image_a], [wpl_image_b]). The box of chunk [c] starts
    at the K coordinate [32*c - pad] ([wpl_box_k]); its out-of-bounds
    elements (terms before the start of the row, rows beyond the matrix) are
    [+0]. The start is a multiple of 4 words exactly when [kact] is
    ([wpl_box_k_aligned]): the fast path of the kernel requires it
    ([wpl_fast]), and otherwise every tile takes the scalar fallback.

    Step [st] of a tile is chunk [st/12], K slice [q = (st mod 12)/3] (bytes
    [32*q] of a row) and part [st mod 3]: part 0 reads the A lo and B hi
    tiles, part 1 the A hi and B lo tiles, part 2 the hi tiles. The block's
    chunks are numbered across its tiles, and chunk [g] uses stage [g mod 3].

    The tile was [128 x 192] with 2 stages of 81920 bytes before. Three
    stages of that tile would take 245760 bytes, more than the 232448 bytes
    of dynamic shared memory an H100 block can have; three stages of the
    [128 x 160] tile take 221184. The plan is the same plan at the new
    constants: no lemma statement changed.

    This file proves:
    - the descriptors of the plan are valid for every base it accepts
      ([wpl_plan_valid]), so staged images exist ([wpl_staging_exists]);
    - their element addresses are the swizzled words of the boxes
      ([wpl_a_address], [wpl_b_address]), and each descriptor is the encoding
      of its slice descriptor plus its tile address over 16 ([wpl_a_encode],
      [wpl_b_encode]);
    - the staging lemma: under the fast-path guard, the images the TMA boxes
      place are staged images of the expanded instance at the pre-split words
      ([wpl_staged]). The guard makes every staged word a TF32 fixed point,
      so the word the box copies is [rna] of itself.
    The TMA copies, the mbarriers and their phases, the vote and register
    reallocation are printer details outside the proofs, as the machine
    states. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm
  WgmmaPresplitContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan
  WgmmaPresplitWords.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The machine instance of a caller *)
Definition wpl_tile_n : nat := 160.
Definition wpl_shape (gs:gps_shape) (rows kact:nat) : wg_shape :=
  {|wg_rows:=rows;wg_cols:=gps_columns gs;wg_depth:=wgg_depth kact;wg_tile_n:=wpl_tile_n|}.
(** The block-uniform condition of the fast path: every box starts on a multiple of 4 words. *)
Definition wpl_fast (kact:nat) : bool := Nat.eqb (kact mod 4) 0.

(** ** Geometry *)
Definition wpl_chunk : nat := 32.
Definition wpl_chunk_steps : nat := 12.
Definition wpl_stages : nat := 3.
Definition wpl_a_bytes : Z := 16384.
Definition wpl_b_bytes : Z := 20480.
Definition wpl_b_offset : Z := 32768.
Definition wpl_stage_bytes : Z := 73728.
Definition wpl_ring_bytes : Z := (Z.of_nat wpl_stages*wpl_stage_bytes)%Z.
Definition wpl_tile_chunks s := wg_depth s/wpl_chunk.
Definition wpl_stage s grid tile st := (ww_tile_count s grid tile*wpl_tile_chunks s+st/wpl_chunk_steps) mod wpl_stages.
Definition wpl_slice st := (st mod wpl_chunk_steps)/3.
(** The plane a step reads: A lo for part 0, B lo for part 1. *)
Definition wpl_a_lo st := if Nat.eqb (st mod 3) 0 then 1 else 0.
Definition wpl_b_lo st := if Nat.eqb (st mod 3) 1 then 1 else 0.
Definition wpl_stage_base (base:Z) stage : Z := (base+Z.of_nat stage*wpl_stage_bytes)%Z.
Definition wpl_a_tile (base:Z) stage lo : Z := (wpl_stage_base base stage+wpl_a_bytes*Z.of_nat lo)%Z.
Definition wpl_b_tile (base:Z) stage lo : Z := (wpl_stage_base base stage+wpl_b_offset+wpl_b_bytes*Z.of_nat lo)%Z.
(** The K coordinate of the boxes of chunk [c]. *)
Definition wpl_box_k pad c : Z := (32*Z.of_nat c-Z.of_nat pad)%Z.

(** ** Descriptors and the plan *)
Definition wpl_a_descriptor s grid (base:Z) tile st : wg_descriptor :=
  {|wg_start:=((wpl_a_tile base (wpl_stage s grid tile st) (wpl_a_lo st)+8192*Z.of_nat (ww_half s tile)+
      32*Z.of_nat (wpl_slice st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition wpl_b_descriptor s grid (base:Z) tile st : wg_descriptor :=
  {|wg_start:=((wpl_b_tile base (wpl_stage s grid tile st) (wpl_b_lo st)+32*Z.of_nat (wpl_slice st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition wpl_plan s grid (base:Z) : wg_plan :=
  {|wg_plan_a:=wpl_a_descriptor s grid base;wg_plan_b:=wpl_b_descriptor s grid base|}.
Definition wpl_base_validb (base:Z) :=
  (0<=?base)%Z && (base mod 1024=?0)%Z && (base+wpl_ring_bytes<=?2^18)%Z.

(** ** The TMA boxes and the images they place
    The box of chunk [c] of an operand (rank 3: [32] terms, the rows of the
    tile, the two planes) at the coordinates [(32*c - pad, row0, 0)].
    Element [(kk, r, lo)] is the workspace word of plane [lo], row
    [row0 + r] and term [32*c + kk - pad], or [+0] out of bounds. *)
Definition wpl_box_a gs (A:nat->Z) (rows pad row0 c:nat) (lo:bool) (r kk:nat) : Z :=
  let k:=32*c+kk in
  if Nat.ltb (row0+r) rows && Nat.leb pad k && Nat.ltb (k-pad) (gps_pitch gs)
  then A ((if lo then gps_a_lo gs else 0)+gps_a_index gs (row0+r) (k-pad)) else 0%Z.
Definition wpl_box_b gs (B:nat->Z) (cols pad col0 c:nat) (lo:bool) (n kk:nat) : Z :=
  let k:=32*c+kk in
  if Nat.ltb (col0+n) cols && Nat.leb pad k && Nat.ltb (k-pad) (gps_pitch gs)
  then B ((if lo then gps_b_lo gs else 0)+gps_b_index gs (col0+n) (k-pad)) else 0%Z.
(** The A image of step [st]: the A tiles of its stage as the box of its
    chunk places them with the 128-byte swizzle (an involution on the words
    of a tile, [wpl_swizzle_facts]). *)
Definition wpl_image_a gs (A:nat->Z) pad s grid (base:Z) tile st (address:Z) : Z :=
  let o:=((address-wpl_stage_base base (wpl_stage s grid tile st))/4)%Z in
  if (0<=?o)%Z && (o<?8192)%Z then
    let u:=Z.to_nat (wgg_swizzle_word (o mod 4096)) in
    wpl_box_a gs A (wg_rows s) pad (128*(ww_row_tile s tile/2)) (st/wpl_chunk_steps) (Z.eqb (o/4096) 1) (u/32) (u mod 32)
  else 0%Z.
Definition wpl_image_b gs (B:nat->Z) pad s grid (base:Z) tile st (address:Z) : Z :=
  let o:=((address-wpl_stage_base base (wpl_stage s grid tile st)-wpl_b_offset)/4)%Z in
  if (0<=?o)%Z && (o<?10240)%Z then
    let u:=Z.to_nat (wgg_swizzle_word (o mod 5120)) in
    wpl_box_b gs B (wg_cols s) pad (wg_tile_col s tile) (st/wpl_chunk_steps) (Z.eqb (o/5120) 1) (u/32) (u mod 32)
  else 0%Z.

(** ** Constants *)
Lemma wpl_ring_bytes_value : wpl_ring_bytes=221184%Z.
Proof. reflexivity. Qed.
Lemma wpl_stage_bound : forall s grid tile st,wpl_stage s grid tile st<wpl_stages.
Proof. intros;unfold wpl_stage;apply Nat.mod_upper_bound;unfold wpl_stages;lia. Qed.
Lemma wpl_slice_bound : forall st,wpl_slice st<4.
Proof.
  intros st;unfold wpl_slice,wpl_chunk_steps;pose proof (Nat.mod_upper_bound st 12 ltac:(lia)).
  apply Nat.Div0.div_lt_upper_bound;lia.
Qed.
Lemma wpl_a_lo_bound : forall st,wpl_a_lo st<2.
Proof. intros;unfold wpl_a_lo;destruct (Nat.eqb _ 0);lia. Qed.
Lemma wpl_b_lo_bound : forall st,wpl_b_lo st<2.
Proof. intros;unfold wpl_b_lo;destruct (Nat.eqb _ 1);lia. Qed.
(** The start of every box is a multiple of 4 words exactly when [kact] is. *)
Theorem wpl_box_k_aligned : forall kact c,wpl_fast kact=true -> (wpl_box_k (wgg_pad kact) c mod 4=0)%Z.
Proof.
  intros kact c Fast;unfold wpl_fast in Fast;apply Nat.eqb_eq in Fast.
  pose proof (wgg_pad_sum kact) as P;destruct (wgg_depth_facts kact) as [_ [M _]].
  pose proof (Nat.div_mod (wgg_depth kact) 32 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  pose proof (Nat.div_mod kact 4 ltac:(lia)) as Ek;rewrite Fast,Nat.add_0_r in Ek.
  unfold wpl_box_k;replace (32*Z.of_nat c-Z.of_nat (wgg_pad kact))%Z
    with ((8*Z.of_nat c-8*Z.of_nat (wgg_depth kact/32)+Z.of_nat (kact/4))*4)%Z by lia.
  apply Z.mod_mul;lia.
Qed.

(** ** Validity of the plan *)
Lemma wpl_unpack_base : forall base,wpl_base_validb base=true ->
  (0<=base)%Z /\ (base mod 1024=0)%Z /\ (base+221184<=2^18)%Z.
Proof.
  intros base V;unfold wpl_base_validb in V;repeat rewrite Bool.andb_true_iff in V.
  destruct V as [[B0 B1024] Bw];apply Z.leb_le in B0,Bw;apply Z.eqb_eq in B1024;auto.
Qed.
Lemma wpl_tile_atom : forall base x,(base mod 1024=0)%Z -> (x mod 1024=0)%Z -> ((base+x) mod 1024=0)%Z.
Proof. intros base x B X;rewrite Z.add_mod,B,X by lia;reflexivity. Qed.
Lemma wpl_a_tile_atom : forall base stage lo,(base mod 1024=0)%Z ->
  (wpl_a_tile base stage lo=1024*(base/1024+72*Z.of_nat stage+16*Z.of_nat lo))%Z.
Proof. intros base stage lo B;pose proof (wgg_atom_base base B);unfold wpl_a_tile,wpl_stage_base,wpl_stage_bytes,wpl_a_bytes;lia. Qed.
Lemma wpl_b_tile_atom : forall base stage lo,(base mod 1024=0)%Z ->
  (wpl_b_tile base stage lo=1024*(base/1024+72*Z.of_nat stage+32+20*Z.of_nat lo))%Z.
Proof.
  intros base stage lo B;pose proof (wgg_atom_base base B);
    unfold wpl_b_tile,wpl_stage_base,wpl_stage_bytes,wpl_b_bytes,wpl_b_offset;lia.
Qed.
Theorem wpl_a_descriptor_valid : forall s grid base tile st,wpl_base_validb base=true ->
  wg_descriptor_validb (wpl_a_descriptor s grid base tile st) 64=true.
Proof.
  intros s grid base tile st V;destruct (wpl_unpack_base base V) as [B0 [B Bw]].
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  pose proof (wgg_atom_base base B).
  pose proof (wpl_stage_bound s grid tile st) as Sg;pose proof (ww_half_bound s tile) as Hh.
  pose proof (wpl_slice_bound st) as Q;pose proof (wpl_a_lo_bound st) as L;unfold wpl_stages in Sg.
  unfold wpl_a_descriptor;rewrite wpl_a_tile_atom by exact B.
  apply (wgg_swizzled_valid (base/1024+72*Z.of_nat (wpl_stage s grid tile st)+16*Z.of_nat (wpl_a_lo st)+8*Z.of_nat (ww_half s tile))
    (Z.of_nat (wpl_slice st)));try lia;try reflexivity;change (2^18)%Z with 262144%Z in *;try lia;f_equal;lia.
Qed.
Theorem wpl_b_descriptor_valid : forall s grid base tile st,wpl_base_validb base=true ->
  wg_descriptor_validb (wpl_b_descriptor s grid base tile st) wpl_tile_n=true.
Proof.
  intros s grid base tile st V;destruct (wpl_unpack_base base V) as [B0 [B Bw]].
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  pose proof (wgg_atom_base base B).
  pose proof (wpl_stage_bound s grid tile st) as Sg;pose proof (wpl_slice_bound st) as Q.
  pose proof (wpl_b_lo_bound st) as L;unfold wpl_stages in Sg.
  unfold wpl_b_descriptor;rewrite wpl_b_tile_atom by exact B.
  apply (wgg_swizzled_valid (base/1024+72*Z.of_nat (wpl_stage s grid tile st)+32+20*Z.of_nat (wpl_b_lo st))
    (Z.of_nat (wpl_slice st)));unfold wpl_tile_n;try lia;try reflexivity;
    change (2^18)%Z with 262144%Z in *;try lia;try (f_equal;lia).
Qed.
(** The descriptors of the plan are valid for every tile of a caller instance. *)
Theorem wpl_plan_valid : forall gs rows kact grid base tile,wpl_base_validb base=true ->
  wg_plan_validb (wsp_shape (wpl_shape gs rows kact)) (wpl_plan (wpl_shape gs rows kact) grid base) tile=true.
Proof.
  intros gs rows kact grid base tile Valid;unfold wg_plan_validb;apply forallb_forall;intros st _.
  cbn [wpl_plan wg_plan_a wg_plan_b wsp_shape wpl_shape wg_tile_n].
  rewrite wpl_a_descriptor_valid,(wpl_b_descriptor_valid _ _ _ _ _ Valid) by exact Valid;reflexivity.
Qed.
Theorem wpl_staging_exists : forall gs rows kact grid base xa xb tile,wpl_base_validb base=true ->
  exists image_a image_b,wg_staged (wsp_shape (wpl_shape gs rows kact)) (wpl_plan (wpl_shape gs rows kact) grid base)
    (wx_a (wpl_shape gs rows kact) xa) (wx_b (wpl_shape gs rows kact) xb) tile image_a image_b.
Proof. intros;apply wg_staging_exists,wpl_plan_valid;assumption. Qed.

(** ** Element addresses *)
Lemma wpl_a_address_at : forall x h q m k,(0<=x)%Z -> (x mod 1024=0)%Z -> h<2 -> q<4 -> m<64 -> k<8 ->
  wg_k_address {|wg_start:=((x+8192*Z.of_nat h+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} m k=
  (x+4*wgg_swizzle_word (Z.of_nat (((64*h+m)/8)*256+((64*h+m) mod 8)*32+(8*q+k))))%Z.
Proof.
  intros x h q m k X0 X H Q M K;unfold wg_k_address,wg_linear_address;
    cbn [wg_start wg_leading wg_stride wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  assert (Xh:((x+8192*Z.of_nat h) mod 16=0)%Z).
  { apply ww_atom_mod16;replace (x+8192*Z.of_nat h)%Z with (x+(8*Z.of_nat h)*1024)%Z by lia;rewrite Z.mod_add by lia;exact X. }
  destruct (ww_exact_start _ (Z.of_nat q) Xh) as [Se _];rewrite Se.
  destruct (ww_row_split h m M) as [D8 M8].
  replace (x+8192*Z.of_nat h+32*Z.of_nat q+Z.of_nat (m/8)*(16*64)+Z.of_nat (m mod 8)*128+4*Z.of_nat k)%Z
    with (x+(32*Z.of_nat q+Z.of_nat ((64*h+m)/8)*(16*64)+Z.of_nat ((64*h+m) mod 8)*128+4*Z.of_nat k))%Z
    by (rewrite D8,M8;lia).
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite ww_swizzle_offset by lia;reflexivity.
Qed.
Lemma wpl_b_address_at : forall x q n k,(0<=x)%Z -> (x mod 1024=0)%Z -> q<4 -> n<256 -> k<8 ->
  wg_k_address {|wg_start:=((x+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} n k=
  (x+4*wgg_swizzle_word (Z.of_nat ((n/8)*256+(n mod 8)*32+(8*q+k))))%Z.
Proof.
  intros x q n k X0 X Q Nn K;unfold wg_k_address,wg_linear_address;
    cbn [wg_start wg_leading wg_stride wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  destruct (ww_exact_start _ (Z.of_nat q) (ww_atom_mod16 _ X)) as [Se _];rewrite Se.
  replace (x+32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k)%Z
    with (x+(32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k))%Z by lia.
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite ww_swizzle_offset by lia;reflexivity.
Qed.
Lemma wpl_row_word : forall r kk,kk<32 -> (r/8)*256+(r mod 8)*32+kk=32*r+kk.
Proof. intros r kk K;pose proof (Nat.div_mod r 8 ltac:(lia));lia. Qed.
(** Element [(m, k)] of the A operand of a step is the swizzled word of row
    [64*half + m] and stage position [8*slice + k] of the A tile (hi, or lo
    for part 0) of its stage; element [(n, k)] of the B operand is that of
    row [n] of the B tile (hi, or lo for part 1). *)
Theorem wpl_a_address : forall s grid base tile st m k,(0<=base)%Z -> (base mod 1024=0)%Z -> m<64 -> k<8 ->
  wg_k_address (wpl_a_descriptor s grid base tile st) m k=
  (wpl_a_tile base (wpl_stage s grid tile st) (wpl_a_lo st)+
   4*wgg_swizzle_word (Z.of_nat (32*(64*ww_half s tile+m)+(8*wpl_slice st+k))))%Z.
Proof.
  intros s grid base tile st m k B0 B M K;unfold wpl_a_descriptor.
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  rewrite wpl_a_address_at;try apply ww_half_bound;try apply wpl_slice_bound;try assumption.
  - rewrite wpl_row_word by (pose proof (wpl_slice_bound st);lia);reflexivity.
  - rewrite wpl_a_tile_atom by exact B;lia.
  - rewrite wpl_a_tile_atom by exact B;rewrite Z.mul_comm;apply Z.mod_mul;lia.
Qed.
Theorem wpl_b_address : forall s grid base tile st n k,(0<=base)%Z -> (base mod 1024=0)%Z -> n<wpl_tile_n -> k<8 ->
  wg_k_address (wpl_b_descriptor s grid base tile st) n k=
  (wpl_b_tile base (wpl_stage s grid tile st) (wpl_b_lo st)+4*wgg_swizzle_word (Z.of_nat (32*n+(8*wpl_slice st+k))))%Z.
Proof.
  intros s grid base tile st n k B0 B Nn K;unfold wpl_b_descriptor,wpl_tile_n in *.
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  rewrite wpl_b_address_at;try apply wpl_slice_bound;try assumption;try lia.
  - rewrite wpl_row_word by (pose proof (wpl_slice_bound st);lia);reflexivity.
  - rewrite wpl_b_tile_atom by exact B;lia.
  - rewrite wpl_b_tile_atom by exact B;rewrite Z.mul_comm;apply Z.mod_mul;lia.
Qed.

(** ** The printed descriptors
    The printer computes a descriptor as the encoding of the slice
    descriptor ([ww_slice_descriptor]) plus the tile address over 16 (A:
    plus [8192*half]). *)
Theorem wpl_a_encode : forall s grid base tile st,(base mod 1024=0)%Z ->
  wg_descriptor_encode (wpl_a_descriptor s grid base tile st)=
  (wg_descriptor_encode (ww_slice_descriptor (wpl_slice st))+
   (wpl_a_tile base (wpl_stage s grid tile st) (wpl_a_lo st)+8192*Z.of_nat (ww_half s tile))/16)%Z.
Proof.
  intros s grid base tile st B;unfold wg_descriptor_encode;
    cbn [wpl_a_descriptor ww_slice_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  assert (X:((wpl_a_tile base (wpl_stage s grid tile st) (wpl_a_lo st)+8192*Z.of_nat (ww_half s tile)) mod 16=0)%Z).
  { rewrite wpl_a_tile_atom by exact B;apply ww_atom_mod16.
    replace (1024*(base/1024+72*Z.of_nat (wpl_stage s grid tile st)+16*Z.of_nat (wpl_a_lo st))+8192*Z.of_nat (ww_half s tile))%Z
      with ((base/1024+72*Z.of_nat (wpl_stage s grid tile st)+16*Z.of_nat (wpl_a_lo st)+8*Z.of_nat (ww_half s tile))*1024)%Z by lia.
    apply Z.mod_mul;lia. }
  destruct (ww_exact_start _ (Z.of_nat (wpl_slice st)) X) as [_ E];rewrite E;lia.
Qed.
Theorem wpl_b_encode : forall s grid base tile st,(base mod 1024=0)%Z ->
  wg_descriptor_encode (wpl_b_descriptor s grid base tile st)=
  (wg_descriptor_encode (ww_slice_descriptor (wpl_slice st))+wpl_b_tile base (wpl_stage s grid tile st) (wpl_b_lo st)/16)%Z.
Proof.
  intros s grid base tile st B;unfold wg_descriptor_encode;
    cbn [wpl_b_descriptor ww_slice_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  assert (X:(wpl_b_tile base (wpl_stage s grid tile st) (wpl_b_lo st) mod 16=0)%Z).
  { rewrite wpl_b_tile_atom by exact B;apply ww_atom_mod16;rewrite Z.mul_comm;apply Z.mod_mul;lia. }
  destruct (ww_exact_start _ (Z.of_nat (wpl_slice st)) X) as [_ E];rewrite E;lia.
Qed.

(** ** The staging lemma *)
(** The 128-byte swizzle on the words of a tile of at most 192 rows keeps the
    row and is an involution. *)
Definition wpl_swizzle_checkb :=
  forallb (fun r=>forallb (fun c=>let w:=(32*Z.of_nat r+Z.of_nat c)%Z in let v:=wgg_swizzle_word w in
    (0<=?v)%Z && (v/32=?Z.of_nat r)%Z && (wgg_swizzle_word v=?w)%Z) (seq 0 32)) (seq 0 192).
Lemma wpl_swizzle_check : wpl_swizzle_checkb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wpl_swizzle_facts : forall w,w<32*192 ->
  (0<=wgg_swizzle_word (Z.of_nat w))%Z /\ (wgg_swizzle_word (Z.of_nat w)/32=Z.of_nat w/32)%Z /\
  wgg_swizzle_word (wgg_swizzle_word (Z.of_nat w))=Z.of_nat w.
Proof.
  intros w W;pose proof wpl_swizzle_check as C;unfold wpl_swizzle_checkb in C;rewrite forallb_forall in C.
  pose proof (Nat.div_mod w 32 ltac:(lia)) as E;pose proof (Nat.mod_upper_bound w 32 ltac:(lia)) as Cm.
  assert (Rw:w/32<192) by lia.
  specialize (C (w/32) ltac:(apply in_seq;lia));rewrite forallb_forall in C.
  specialize (C (w mod 32) ltac:(apply in_seq;lia));cbv zeta in C;repeat rewrite Bool.andb_true_iff in C.
  assert (Ew:Z.of_nat w=(32*Z.of_nat (w/32)+Z.of_nat (w mod 32))%Z) by lia.
  assert (Dw:(Z.of_nat w/32=Z.of_nat (w/32))%Z).
  { rewrite Ew;replace (32*Z.of_nat (w/32)+Z.of_nat (w mod 32))%Z with (Z.of_nat (w mod 32)+Z.of_nat (w/32)*32)%Z by lia.
    rewrite Z.div_add,Z.div_small by lia;lia. }
  rewrite <-Ew in C;destruct C as [[A0 A1] A2];apply Z.leb_le in A0;apply Z.eqb_eq in A1,A2.
  rewrite Dw;auto.
Qed.
(** Swizzled word [v] of a tile of [rows] rows, with its row [w/32] below [rows]. *)
Lemma wpl_swizzle_range : forall w rows,w<32*rows -> rows<=192 ->
  (0<=wgg_swizzle_word (Z.of_nat w)<32*Z.of_nat rows)%Z /\ Z.to_nat (wgg_swizzle_word (wgg_swizzle_word (Z.of_nat w)))=w.
Proof.
  intros w rows W R;destruct (wpl_swizzle_facts w ltac:(lia)) as [P [D I]].
  rewrite I,Nat2Z.id;split;[|reflexivity].
  pose proof (Z.div_mod (wgg_swizzle_word (Z.of_nat w)) 32 ltac:(lia)).
  pose proof (Z.mod_pos_bound (wgg_swizzle_word (Z.of_nat w)) 32 ltac:(lia)).
  assert (Z.of_nat w/32<Z.of_nat rows)%Z by (apply Z.div_lt_upper_bound;lia).
  split;[exact P|lia].
Qed.
(** A fixed point that the TF32 machine guard admits is its own [rna]. *)
Lemma wpl_rna_fixed : forall raw,floating_raw_valid Binary32 raw -> wpm_fixedb raw=true -> wg_operand_okb raw=true ->
  tf32_rna_word raw=raw.
Proof.
  intros raw Valid Fixed Ok;unfold wg_operand_okb in Ok;apply Bool.andb_true_iff in Ok as [Small _].
  apply tf32_rna_word_fixed.
  - unfold tf32_wordb;rewrite Bool.andb_true_iff;split;[apply floating_raw_validb_spec;exact Valid|exact Fixed].
  - unfold tf32_nan_wordb;unfold tc_smallb in Small;apply Z.ltb_lt in Small;apply Z.ltb_ge.
    unfold tc_limit,tf32_infinity_bits in *;lia.
Qed.
(** Expanded term [8*st + k] of a step: part [st mod 3] of term [32*(st/12) + 8*slice + k]. *)
Lemma wpl_term : forall st k,k<8 ->
  wsp_part (8*st+k)=st mod 3 /\ wsp_term (8*st+k)=32*(st/wpl_chunk_steps)+(8*wpl_slice st+k).
Proof.
  intros st k K;unfold wpl_slice,wpl_chunk_steps.
  pose proof (Nat.div_mod st 3 ltac:(lia)) as E3;pose proof (Nat.mod_upper_bound st 3 ltac:(lia)).
  destruct (wsp_decompose (st/3) (st mod 3) k ltac:(lia) K) as [Pp Pt].
  replace (8*st+k) with (st/3*24+(st mod 3*8+k)) by lia;rewrite Pp,Pt;split;[reflexivity|].
  pose proof (Nat.div_mod st 12 ltac:(lia)) as E12;pose proof (Nat.mod_upper_bound st 12 ltac:(lia)).
  pose proof (Nat.div_mod (st mod 12) 3 ltac:(lia)) as Er;pose proof (Nat.mod_upper_bound (st mod 12) 3 ltac:(lia)).
  assert (D:st/3=4*(st/12)+(st mod 12)/3) by (apply eq_sym,(Nat.div_unique st 3 _ ((st mod 12) mod 3));lia).
  lia.
Qed.
Lemma wpl_nat_word : forall r kk,kk<32 -> (32*r+kk)/32=r /\ (32*r+kk) mod 32=kk.
Proof.
  intros r kk K;replace (32*r+kk) with (kk+r*32) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia.
  rewrite Nat.div_small,Nat.mod_small by exact K;split;lia.
Qed.

(** The fixed points of a tile under the fast-path guard. *)
Lemma wpl_fixed_left : forall s xa xb tile m,wpm_fixed_tileb s xa xb tile=true -> m<64 ->
  wg_tile_row s tile+m<wg_rows s -> forall p k,p<3 -> k<wg_depth s -> wpm_fixedb (xa p (wg_tile_row s tile+m) k)=true.
Proof.
  intros s xa xb tile m F M R p k P K;unfold wpm_fixed_tileb in F;apply Bool.andb_true_iff in F as [F _].
  rewrite forallb_forall in F;specialize (F m ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in R;rewrite R,forallb_forall in F;specialize (F k ltac:(apply in_seq;lia)).
  rewrite forallb_forall in F;apply F,in_seq;lia.
Qed.
Lemma wpl_fixed_right : forall s xa xb tile n,wpm_fixed_tileb s xa xb tile=true -> n<wg_tile_n s ->
  wg_tile_col s tile+n<wg_cols s -> forall p k,p<3 -> k<wg_depth s -> wpm_fixedb (xb p (wg_tile_col s tile+n) k)=true.
Proof.
  intros s xa xb tile n F N C p k P K;unfold wpm_fixed_tileb in F;apply Bool.andb_true_iff in F as [_ F].
  rewrite forallb_forall in F;specialize (F n ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in C;rewrite C,forallb_forall in F;specialize (F k ltac:(apply in_seq;lia)).
  rewrite forallb_forall in F;apply F,in_seq;lia.
Qed.
Lemma wpl_guard_parts : forall fast s xa xb tile,wpm_guardb fast s xa xb tile=true ->
  wx_guardb s xa xb tile=true /\ wpm_fixed_tileb s xa xb tile=true.
Proof.
  intros fast s xa xb tile G;unfold wpm_guardb in G;repeat rewrite Bool.andb_true_iff in G.
  destruct G as [[_ G] F];split;assumption.
Qed.
(** The word offset of a step's element in its plane: [span*lo + v]. *)
Lemma wpl_plane_offset : forall (x v span:Z) (lo:nat),lo<2 -> (0<=v<span)%Z ->
  (((x+4*span*Z.of_nat lo)+4*v-x)/4=span*Z.of_nat lo+v)%Z /\
  ((span*Z.of_nat lo+v) mod span=v)%Z /\ ((span*Z.of_nat lo+v)/span=Z.of_nat lo)%Z.
Proof.
  intros x v span lo L V.
  replace ((x+4*span*Z.of_nat lo)+4*v-x)%Z with ((span*Z.of_nat lo+v)*4)%Z by lia;rewrite Z.div_mul by lia.
  replace (span*Z.of_nat lo+v)%Z with (v+Z.of_nat lo*span)%Z by lia.
  rewrite Z.mod_add,Z.div_add,Z.mod_small,Z.div_small by lia;split;[reflexivity|split;lia].
Qed.
Lemma wpl_lo_bool : forall lo,lo<2 -> Z.eqb (Z.of_nat lo) 1=Nat.eqb lo 1.
Proof. intros [|[|lo]] L;[reflexivity|reflexivity|lia]. Qed.
Lemma wpl_k3 : forall s st k,wg_depth s mod 8=0 -> st<wg_steps (wsp_shape s) -> k<8 -> 8*st+k<3*wg_depth s.
Proof.
  intros s st k M St K;destruct (wsp_depth s M) as [D3 S3];rewrite S3 in St.
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E;lia.
Qed.
Lemma wpl_term_bound : forall s st k,wg_depth s mod 8=0 -> st<wg_steps (wsp_shape s) -> k<8 ->
  wsp_term (8*st+k)<wg_depth s.
Proof.
  intros s st k M St K;pose proof (wpl_k3 s st k M St K) as K3;unfold wsp_term.
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  assert ((8*st+k)/24<wg_depth s/8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  pose proof (Nat.mod_upper_bound (8*st+k) 8 ltac:(lia));lia.
Qed.
Lemma wpl_row0 : forall s tile,128*(ww_row_tile s tile/2)+64*ww_half s tile=wg_tile_row s tile.
Proof.
  intros s tile;unfold ww_half,wg_tile_row,ww_row_tile.
  pose proof (Nat.div_mod (tile/wg_col_tiles s) 2 ltac:(lia));lia.
Qed.
Lemma wpl_shape_facts : forall gs rows kact,
  wg_depth (wpl_shape gs rows kact) mod 8=0 /\ wg_depth (wpl_shape gs rows kact)=wgg_pad kact+kact.
Proof.
  intros gs rows kact;unfold wpl_shape;cbn [wg_depth];destruct (wgg_depth_facts kact) as [_ [M _]].
  split;[|rewrite wgg_pad_sum;reflexivity].
  pose proof (Nat.div_mod (wgg_depth kact) 32 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  rewrite E;replace (32*(wgg_depth kact/32)) with ((4*(wgg_depth kact/32))*8) by lia;apply Nat.Div0.mod_mul.
Qed.

(** Under the fast-path guard the images the TMA boxes place are staged
    images of the expanded instance at the pre-split words. *)
Theorem wpl_staged : forall gs (A B:nat->Z) rows kact grid base tile,
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  (0<=base)%Z -> (base mod 1024=0)%Z -> kact<=gps_pitch gs -> tc_words_valid A -> tc_words_valid B ->
  wpm_guardb (wpl_fast kact) s (wps_xa gs A pad) (wps_xb gs B pad) tile=true ->
  wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs A pad)) (wx_b s (wps_xb gs B pad)) tile
    (wpl_image_a gs A pad s grid base tile) (wpl_image_b gs B pad s grid base tile).
Proof.
  intros gs A B rows kact grid base tile s pad B0 B1024 Pitch Av Bv G.
  destruct (wpl_guard_parts _ _ _ _ _ G) as [Gx Gf].
  destruct (wpl_shape_facts gs rows kact) as [M8 Depth];fold s in M8,Depth;fold pad in Depth.
  intros st St.
  pose proof (wpl_slice_bound st) as Q.
  set (stage:=wpl_stage s grid tile st) in *;set (q:=wpl_slice st) in *.
  assert (P3:st mod 3<3) by (apply Nat.mod_upper_bound;lia).
  split.
  - intros m k M K.
    cbn [wpl_plan wg_plan_a];rewrite wpl_a_address by assumption;fold stage q.
    pose proof (ww_half_bound s tile) as H;pose proof (wpl_a_lo_bound st) as L.
    set (lo:=wpl_a_lo st) in *.
    set (nv:=32*(64*ww_half s tile+m)+(8*q+k)).
    destruct (wpl_swizzle_range nv 128 ltac:(unfold nv;lia) ltac:(lia)) as [Vr Inv].
    set (v:=wgg_swizzle_word (Z.of_nat nv)) in *.
    destruct (wpl_plane_offset (wpl_stage_base base stage) v 4096 lo L ltac:(lia)) as [Off [Mod Div]].
    unfold wpl_image_a;fold stage.
    replace (wpl_a_tile base stage lo+4*v-wpl_stage_base base stage)%Z
      with ((wpl_stage_base base stage+4*4096*Z.of_nat lo)+4*v-wpl_stage_base base stage)%Z
      by (unfold wpl_a_tile,wpl_a_bytes;lia).
    rewrite Off,Mod,Div,(wpl_lo_bool lo L).
    replace ((0<=?4096*Z.of_nat lo+v)%Z && (4096*Z.of_nat lo+v<?8192)%Z) with true
      by (symmetry;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
    rewrite Inv;destruct (wpl_nat_word (64*ww_half s tile+m) (8*q+k) ltac:(lia)) as [Er Ek];fold nv in Er,Ek;rewrite Er,Ek.
    destruct (wpl_term st k K) as [Pp Pt];fold q in Pt.
    unfold wpl_box_a;cbv zeta;rewrite <-Pt,Nat.add_assoc,(wpl_row0 s tile).
    unfold wg_a_word;change (wg_tile_row (wsp_shape s) tile) with (wg_tile_row s tile);
      change (wg_rows (wsp_shape s)) with (wg_rows s).
    destruct (Nat.ltb (wg_tile_row s tile+m) (wg_rows s)) eqn:Row;[|reflexivity].
    apply Nat.ltb_lt in Row.
    assert (K3:=wpl_k3 s st k M8 St K).
    pose proof (wpl_term_bound s st k M8 St K) as Tk.
    rewrite wx_a_at by exact K3;rewrite Pp;rewrite Pt in Tk|-*.
    set (T:=32*(st/wpl_chunk_steps)+(8*q+k)) in *.
    rewrite (wpl_rna_fixed _ (wps_xa_valid gs A pad Av _ _ _)
      (wpl_fixed_left _ _ _ _ m Gf M Row _ _ P3 Tk)).
    2:{ destruct (wx_k3 s T (st mod 3) M8 Tk P3) as [k3 [K3' [P' T']]].
        pose proof (wgg_guard_left (wsp_shape s) _ _ tile m Gx M Row k3 K3') as Ok.
        change (wg_tile_row (wsp_shape s) tile) with (wg_tile_row s tile) in Ok.
        rewrite wx_a_at in Ok by exact K3';rewrite P',T' in Ok;exact Ok. }
    unfold wps_xa;cbn [andb].
    destruct (Nat.leb pad T) eqn:Le.
    + apply Nat.leb_le in Le.
      assert (Lt:Nat.ltb T pad=false) by (apply Nat.ltb_ge;exact Le);rewrite Lt.
      assert (In:Nat.ltb (T-pad) (gps_pitch gs)=true) by (apply Nat.ltb_lt;lia);rewrite In.
      unfold lo,wpl_a_lo;destruct (Nat.eqb (st mod 3) 0);reflexivity.
    + apply Nat.leb_gt in Le.
      assert (Lt:Nat.ltb T pad=true) by (apply Nat.ltb_lt;exact Le);rewrite Lt;reflexivity.
  - intros n k N K.
    cbn [wpl_plan wg_plan_b];assert (Nt:n<wpl_tile_n) by exact N.
    rewrite wpl_b_address by assumption;fold stage q.
    pose proof (wpl_b_lo_bound st) as L;set (lo:=wpl_b_lo st) in *.
    set (nv:=32*n+(8*q+k)).
    destruct (wpl_swizzle_range nv 160 ltac:(unfold nv,wpl_tile_n in *;lia) ltac:(lia)) as [Vr Inv].
    set (v:=wgg_swizzle_word (Z.of_nat nv)) in *.
    destruct (wpl_plane_offset (wpl_stage_base base stage+wpl_b_offset) v 5120 lo L ltac:(lia)) as [Off [Mod Div]].
    unfold wpl_image_b;fold stage.
    replace (wpl_b_tile base stage lo+4*v-wpl_stage_base base stage-wpl_b_offset)%Z
      with ((wpl_stage_base base stage+wpl_b_offset+4*5120*Z.of_nat lo)+4*v-(wpl_stage_base base stage+wpl_b_offset))%Z
      by (unfold wpl_b_tile,wpl_b_bytes;lia).
    rewrite Off,Mod,Div,(wpl_lo_bool lo L).
    replace ((0<=?5120*Z.of_nat lo+v)%Z && (5120*Z.of_nat lo+v<?10240)%Z) with true
      by (symmetry;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
    rewrite Inv;destruct (wpl_nat_word n (8*q+k) ltac:(lia)) as [Er Ek];fold nv in Er,Ek;rewrite Er,Ek.
    destruct (wpl_term st k K) as [Pp Pt];fold q in Pt.
    unfold wpl_box_b;cbv zeta;rewrite <-Pt.
    unfold wg_b_word;change (wg_tile_col (wsp_shape s) tile) with (wg_tile_col s tile);
      change (wg_cols (wsp_shape s)) with (wg_cols s).
    destruct (Nat.ltb (wg_tile_col s tile+n) (wg_cols s)) eqn:Col;[|reflexivity].
    apply Nat.ltb_lt in Col.
    assert (K3:=wpl_k3 s st k M8 St K).
    pose proof (wpl_term_bound s st k M8 St K) as Tk.
    rewrite wx_b_at by exact K3;rewrite Pp;rewrite Pt in Tk|-*.
    set (T:=32*(st/wpl_chunk_steps)+(8*q+k)) in *.
    rewrite (wpl_rna_fixed _ (wps_xb_valid gs B pad Bv _ _ _)
      (wpl_fixed_right _ _ _ _ n Gf N Col _ _ P3 Tk)).
    2:{ destruct (wx_k3 s T (st mod 3) M8 Tk P3) as [k3 [K3' [P' T']]].
        pose proof (wgg_guard_right (wsp_shape s) _ _ tile n Gx N Col k3 K3') as Ok.
        change (wg_tile_col (wsp_shape s) tile) with (wg_tile_col s tile) in Ok.
        rewrite wx_b_at in Ok by exact K3';rewrite P',T' in Ok;exact Ok. }
    unfold wps_xb;cbn [andb].
    destruct (Nat.leb pad T) eqn:Le.
    + apply Nat.leb_le in Le.
      assert (Lt:Nat.ltb T pad=false) by (apply Nat.ltb_ge;exact Le);rewrite Lt.
      assert (In:Nat.ltb (T-pad) (gps_pitch gs)=true) by (apply Nat.ltb_lt;lia);rewrite In.
      unfold lo,wpl_b_lo;destruct (Nat.eqb (st mod 3) 1);reflexivity.
    + apply Nat.leb_gt in Le.
      assert (Lt:Nat.ltb T pad=true) by (apply Nat.ltb_lt;exact Le);rewrite Lt;reflexivity.
Qed.

(** ** Batched B boxes (L1 #3)
    A batched kernel reads B through one rank-4 TMA map [Kp, N, batches, 2]
    (box [32, 160, 1, 2]) at the coordinates [(32*c - pad, col0, b, 0)], [b]
    the batch of the block tile's first row ([wpl_batch]). Element
    [(kk, n, lo)] of the box is the workspace word [b*SB + LO*lo + (col0+n)*Kp + k]
    when [col0 + n < N] and [b < batches] (the batch extent, [gps_batches]),
    and [+0] otherwise: the column edge of a batch is zero-filled, never read
    from the next batch. So the image is the unbatched image over the
    workspace shifted to batch [b] ([wpl_bimage_b]). The A workspace rows are
    flattened over the batches and keep their rank-3 box. For an unbatched
    shape [b = 0 < 1 = batches] and the image is [wpl_image_b]. *)
Definition wpl_batch gs s tile := 128*(ww_row_tile s tile/2)/gps_batch_rows gs.
Definition wpl_bimage_b gs (B:nat->Z) pad s grid (base:Z) tile st (address:Z) : Z :=
  if Nat.ltb (wpl_batch gs s tile) (gps_batches gs)
  then wpl_image_b gs (fun i=>B (wpl_batch gs s tile*gps_batch_stride gs+i)) pad s grid base tile st address else 0%Z.

(** With batches of a multiple of 128 rows, the batch of the block tile is the batch of each of its tiles. *)
Lemma wpl_batch_tile : forall gs s tile,gps_batch_rows gs mod 128=0 ->
  wpl_batch gs s tile*gps_batch_stride gs=gps_b_batch gs (wg_tile_row s tile).
Proof.
  intros gs s tile R;unfold wpl_batch,gps_b_batch;rewrite <-(wpl_row0 s tile).
  pose proof (ww_half_bound s tile) as H.
  pose proof (Nat.div_mod (gps_batch_rows gs) 128 ltac:(lia)) as E;rewrite R,Nat.add_0_r in E;rewrite E.
  rewrite <-!Nat.Div0.div_div.
  replace (128*(ww_row_tile s tile/2)/128) with (ww_row_tile s tile/2) by (apply (Nat.div_unique _ _ _ 0);lia).
  replace ((128*(ww_row_tile s tile/2)+64*ww_half s tile)/128) with (ww_row_tile s tile/2)
    by (apply (Nat.div_unique _ _ _ (64*ww_half s tile));lia).
  reflexivity.
Qed.
(** Every tile of a caller instance lies in a batch of the map. *)
Lemma wpl_batch_bound : forall gs rows kact tile,rows<=gps_rows_cap gs ->
  tile<wg_tiles (wpl_shape gs rows kact) -> wpl_batch gs (wpl_shape gs rows kact) tile<gps_batches gs.
Proof.
  intros gs rows kact tile Rows Tile;set (s:=wpl_shape gs rows kact) in *.
  assert (Row:wg_tile_row s tile<rows).
  { unfold wg_tiles,wg_row_tiles in Tile;unfold wg_tile_row.
    change (wg_rows s) with rows in Tile.
    destruct (wg_col_tiles s) as [|ct] eqn:Ct;[lia|].
    assert (Q:tile/S ct<(rows+63)/64) by (apply Nat.Div0.div_lt_upper_bound;lia).
    pose proof (Nat.div_mod (rows+63) 64 ltac:(lia));pose proof (Nat.mod_upper_bound (rows+63) 64 ltac:(lia));lia. }
  pose proof (wpl_row0 s tile) as R0.
  unfold wpl_batch,gps_batches.
  destruct (gps_batch_rows gs) as [|rb] eqn:Rb;[cbn;lia|].
  assert (Le:128*(ww_row_tile s tile/2)/S rb<=(gps_rows_cap gs-1)/S rb) by (apply Nat.Div0.div_le_mono;lia).
  assert (Up:(gps_rows_cap gs-1)/S rb<(gps_rows_cap gs+S rb-1)/S rb).
  { apply (Nat.lt_le_trans _ ((gps_rows_cap gs-1)/S rb+1));[lia|].
    apply Nat.div_le_lower_bound;[lia|].
    pose proof (Nat.Div0.mul_div_le (gps_rows_cap gs-1) (S rb));lia. }
  lia.
Qed.

(** Under the fast-path guard of a tile at the B words of its batch, the
    images the batched boxes place are staged images of the expanded instance
    at those words. *)
Theorem wpl_bstaged : forall gs (A B:nat->Z) rows kact grid base tile,
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  (0<=base)%Z -> (base mod 1024=0)%Z -> kact<=gps_pitch gs -> tc_words_valid A -> tc_words_valid B ->
  gps_batch_rows gs mod 128=0 -> wpl_batch gs s tile<gps_batches gs ->
  wpm_guardb (wpl_fast kact) s (wps_xa gs A pad) (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad) tile=true ->
  wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs A pad))
    (wx_b s (wps_xb gs (gps_b_at gs B (wg_tile_row s tile)) pad)) tile
    (wpl_image_a gs A pad s grid base tile) (wpl_bimage_b gs B pad s grid base tile).
Proof.
  intros gs A B rows kact grid base tile s pad B0 B1024 Pitch Av Bv Batch Bt G.
  assert (Img:wpl_bimage_b gs B pad s grid base tile=wpl_image_b gs (gps_b_at gs B (wg_tile_row s tile)) pad s grid base tile).
  { unfold wpl_bimage_b;apply Nat.ltb_lt in Bt;rewrite Bt,(wpl_batch_tile gs s tile Batch);reflexivity. }
  rewrite Img.
  exact (wpl_staged gs A (gps_b_at gs B (wg_tile_row s tile)) rows kact grid base tile B0 B1024 Pitch Av (fun i=>Bv _) G).
Qed.
