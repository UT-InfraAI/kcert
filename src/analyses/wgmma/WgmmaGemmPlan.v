(** * The printed plan of the TF32 [wgmma] GEMM kernel (#581, part of #560).
    emit/WgmmaTf32GemmPrinter.v prints one warpgroup of 128 threads per block
    and one [64 x 128] output tile at a time. A static workgroup buffer at
    shared address [base] holds one K chunk of [32] positions: the A tile
    ([64 x 32] words, 8192 bytes) and then the B tile ([128 x 32] words,
    16384 bytes), each in the canonical K-major layout with the 128-byte
    swizzle (#583): one row of the chunk is one 128-byte swizzle row and an
    8-row group one 1024-byte atom ([SBO] 1024 bytes). This is the layout
    CuTe's [Layout_K_SW128_Atom<tfloat32_t>] tiles M first. Step [st] of a
    chunk reads the [st mod 4]-th 8-column slice. The printer fills the
    buffer as a ring of two stages of 16 positions (slices 0-1 and 2-3); how
    and when a slice is written is a printer detail, as below.

    This file defines the machine instance of a caller ([wgg_shape], the
    operand words [wgg_a] and [wgg_b]) and the plan ([wgg_plan]), and proves:
    - the descriptors of the plan are valid for every 1024-byte aligned base whose
      stage ends inside the 18-bit shared window ([wgg_plan_valid]), so a staged
      image exists for every tile and step ([wgg_staging_exists]);
    - their element addresses are the word indices the printer stores to
      ([wgg_a_address], [wgg_b_address]), and the printed descriptor constants
      are the base-0 encodings plus [base/16] ([wgg_a_encode_base]);
    - the K dimension is padded to a multiple of 32 in front of the source
      terms with [+0] words, so the machine's declared chain is the source's
      single-TF32 chain over [kact] terms ([wgg_source_value_chain]);
    analyses/numerics/WgmmaGemmNumerics.v composes the output relation.

    The staging copies, [fence.proxy.async], [wgmma.fence],
    [wgmma.commit_group], [wgmma.wait_group], the barriers and the vote are
    printer details outside these proofs, as the machine states. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output.
Import ListNotations.
Open Scope nat_scope.

(** ** The tile and the stages
    The buffer holds one K chunk of 32 positions: the A tile ([64 x 32]
    words, 8192 bytes) at [base] and the B tile ([128 x 32] words, 16384
    bytes) at [base + 8192], each in CuTe's [Layout_K_SW128_Atom<tfloat32_t>]
    tiled M first: row [r] is one 128-byte swizzle row (its 32 K positions),
    an 8-row group is one 1024-byte atom ([SBO] 1024 bytes), and the 16-byte
    chunks of a row are permuted by [Swizzle<3,4,3>]. Step [st] reads the
    [st mod 4]-th 32-byte K slice: its start is [32*(st mod 4)] bytes into the
    first row. [LBO] is unused by a swizzled K-major layout whose K extent is
    inside the swizzle row; it is encoded as 1, as CuTe encodes it. *)
Definition wgg_tile_n : nat := 128.
Definition wgg_chunk : nat := 32.
Definition wgg_stage_bytes : Z := 24576.
Definition wgg_a_descriptor (base:Z) (st:nat) : wg_descriptor :=
  {|wg_start:=((base+32*Z.of_nat (st mod 4))/16)%Z;wg_leading:=1;wg_stride:=64;wg_base_offset:=0;
    wg_swizzle_mode:=WgSwizzle128|}.
Definition wgg_b_descriptor (base:Z) (st:nat) : wg_descriptor :=
  {|wg_start:=((base+8192+32*Z.of_nat (st mod 4))/16)%Z;wg_leading:=1;wg_stride:=64;wg_base_offset:=0;
    wg_swizzle_mode:=WgSwizzle128|}.
Definition wgg_plan (base:Z) : wg_plan :=
  {|wg_plan_a:=fun _ st=>wgg_a_descriptor base st;wg_plan_b:=fun _ st=>wgg_b_descriptor base st|}.
(** A base the plan accepts: aligned to the 1024-byte swizzle atom, with the
    stage inside the 18-bit window. *)
Definition wgg_base_validb (base:Z) := (0<=?base)%Z && (base mod 1024=?0)%Z && (base+wgg_stage_bytes<=?2^18)%Z.

(** The workgroup word the printer stores element [(m, kk)] of a chunk to,
    [kk < 32] its position in the chunk: the 128-byte swizzle on word
    indices, [w XOR (((w/32) mod 8)*4)], of the linear K-major index. *)
Definition wgg_swizzle_word (w:Z) : Z := Z.lxor w (((w/32) mod 8)*4).
Definition wgg_a_word_index (m kk:nat) : Z := wgg_swizzle_word (Z.of_nat ((m/8)*256+(m mod 8)*32+kk)).
Definition wgg_b_word_index (n kk:nat) : Z := (2048+wgg_swizzle_word (Z.of_nat ((n/8)*256+(n mod 8)*32+kk)))%Z.

(** ** The machine instance of a caller
    The machine's K is [kact] rounded up to a multiple of 32 (at least 32);
    the first [wgg_pad kact] positions are [+0] words of both operands. *)
Definition wgg_depth (kact:nat) := 32*Nat.max 1 ((kact+31)/32).
Definition wgg_pad (kact:nat) := wgg_depth kact-kact.
Definition wgg_shape (gs:gt_shape) (rows kact:nat) : wg_shape :=
  {|wg_rows:=rows;wg_cols:=gt_columns gs;wg_depth:=wgg_depth kact;wg_tile_n:=wgg_tile_n|}.
Definition wgg_a (gs:gt_shape) (A:nat->Z) (kact index:nat) : Z :=
  let D:=wgg_depth kact in let k:=index mod D in
  if Nat.ltb k (wgg_pad kact) then 0%Z else A (gt_a_index gs (index/D) (k-wgg_pad kact)).
Definition wgg_b (gs:gt_shape) (B:nat->Z) (kact index:nat) : Z :=
  let D:=wgg_depth kact in let k:=index mod D in
  if Nat.ltb k (wgg_pad kact) then 0%Z else B (gt_b_index gs 0 (k-wgg_pad kact) (index/D)).

(** ** Descriptor facts *)
Lemma wgg_quarter : forall st,(st mod 4<4)%nat.
Proof. intros;apply Nat.mod_upper_bound;lia. Qed.
Lemma wgg_atom_base : forall base,(base mod 1024=0)%Z -> base=(1024*(base/1024))%Z.
Proof. intros base B;pose proof (Z.div_mod base 1024 ltac:(lia));lia. Qed.
Lemma wgg_start_exact : forall j off,(0<=off<1024)%Z -> (off mod 32=0)%Z ->
  ((1024*j+off)/16=64*j+off/16)%Z /\ (16*((1024*j+off)/16)=1024*j+off)%Z.
Proof.
  intros j off O M;pose proof (Z.div_mod off 32 ltac:(lia)) as E;rewrite M,Z.add_0_r in E.
  rewrite E;set (c:=(off/32)%Z).
  replace (1024*j+32*c)%Z with ((64*j+2*c)*16)%Z by lia;replace (32*c)%Z with ((2*c)*16)%Z by lia.
  rewrite !Z.div_mul by lia;split;lia.
Qed.
Lemma wgg_row_line : forall j q,(0<=q<4)%Z ->
  ((1024*j+32*q) mod 128=32*q)%Z /\ ((1024*j+32*q) mod 32=0)%Z.
Proof.
  intros j q Q;split.
  - replace (1024*j+32*q)%Z with (32*q+(8*j)*128)%Z by lia;rewrite Z.mod_add by lia;apply Z.mod_small;lia.
  - replace (1024*j+32*q)%Z with ((32*j+q)*32)%Z by lia;apply Z.mod_mul;lia.
Qed.

Ltac wgg_bool :=
  repeat (apply andb_true_intro;split);
  first [apply Z.leb_le;lia|apply Z.ltb_lt;lia|apply Z.eqb_eq;lia|apply Nat.ltb_lt;lia|apply Nat.leb_le;lia|reflexivity|idtac].

(** The descriptor of a 128-byte swizzled K-major operand of [rows] rows
    that starts [off = 32*q] bytes into an atom-aligned tile at [1024*j]. *)
Lemma wgg_swizzled_valid : forall j q (rows:nat) start,(0<=j)%Z -> (0<=q<4)%Z ->
  (0<rows)%nat -> (rows mod 8=0)%nat -> (1024*j+128*Z.of_nat rows<=2^18)%Z ->
  start=((1024*j+32*q)/16)%Z ->
  wg_descriptor_validb {|wg_start:=start;wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} rows=true.
Proof.
  intros j q rows start J Q R R8 Fit S.
  destruct (wgg_start_exact j (32*q) ltac:(lia) ltac:(replace (32*q)%Z with (q*32)%Z by lia;apply Z.mod_mul;lia)) as [Sd Se].
  destruct (wgg_row_line j q Q) as [Line Al].
  assert (Rows:(Z.of_nat (rows/8)*8=Z.of_nat rows)%Z).
  { pose proof (Nat.div_mod rows 8 ltac:(lia));rewrite R8,Nat.add_0_r in H;lia. }
  unfold wg_descriptor_validb,wg_fields_rangeb,wg_footprint_high,wg_footprint_low;
    cbn [wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode];
    change (wg_swizzle_width WgSwizzle128) with 128%Z;change (wg_swizzle_atom WgSwizzle128) with 1024%Z.
  rewrite S,Se,Line.
  replace (1024*j+32*q-32*q)%Z with (1024*j)%Z by lia.
  rewrite R8;cbn [Nat.eqb].
  assert (Fd:((1024*j) mod 1024=0)%Z) by (rewrite Z.mul_comm;apply Z.mod_mul;lia).
  rewrite Al,Fd;change ((16*64) mod 1024)%Z with 0%Z.
  assert (Lt:Nat.ltb 0 rows=true) by (apply Nat.ltb_lt;lia);rewrite Lt.
  pose proof (Z.div_pos (1024*j+32*q) 16 ltac:(lia) ltac:(lia)).
  rewrite Sd;wgg_bool;rewrite ?Bool.orb_true_r;wgg_bool.
Qed.

Theorem wgg_a_descriptor_valid : forall base st,wgg_base_validb base=true ->
  wg_descriptor_validb (wgg_a_descriptor base st) 64=true.
Proof.
  intros base st Valid;unfold wgg_base_validb,wgg_stage_bytes in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[B0 B1024] Bw];apply Z.leb_le in B0,Bw;apply Z.eqb_eq in B1024.
  pose proof (wgg_quarter st) as Q;rewrite (wgg_atom_base base B1024) in *.
  unfold wgg_a_descriptor;apply (wgg_swizzled_valid (base/1024) (Z.of_nat (st mod 4)));
    [pose proof (Z.div_pos base 1024);lia|lia|lia|reflexivity|change (Z.of_nat 64) with 64%Z;lia|reflexivity].
Qed.
Theorem wgg_b_descriptor_valid : forall base st,wgg_base_validb base=true ->
  wg_descriptor_validb (wgg_b_descriptor base st) 128=true.
Proof.
  intros base st Valid;unfold wgg_base_validb,wgg_stage_bytes in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[B0 B1024] Bw];apply Z.leb_le in B0,Bw;apply Z.eqb_eq in B1024.
  pose proof (wgg_quarter st) as Q;rewrite (wgg_atom_base base B1024) in *.
  unfold wgg_b_descriptor;apply (wgg_swizzled_valid (base/1024+8) (Z.of_nat (st mod 4)));
    [pose proof (Z.div_pos base 1024);lia|lia|lia|reflexivity|change (Z.of_nat 128) with 128%Z;lia|f_equal;lia].
Qed.

Theorem wgg_plan_valid : forall gs rows kact base tile,wgg_base_validb base=true ->
  wg_plan_validb (wgg_shape gs rows kact) (wgg_plan base) tile=true.
Proof.
  intros gs rows kact base tile Valid;unfold wg_plan_validb;apply forallb_forall;intros st _.
  cbn [wgg_plan wg_plan_a wg_plan_b wgg_shape wg_tile_n].
  rewrite wgg_a_descriptor_valid,wgg_b_descriptor_valid by exact Valid;reflexivity.
Qed.
(** Every tile has a staged image for each of its steps. *)
Theorem wgg_staging_exists : forall gs rows kact base a b tile,wgg_base_validb base=true ->
  exists image_a image_b,wg_staged (wgg_shape gs rows kact) (wgg_plan base) a b tile image_a image_b.
Proof. intros;apply wg_staging_exists,wgg_plan_valid;assumption. Qed.

(** ** The element addresses of a step are the printed word indices *)
Section Bits.
Local Open Scope Z_scope.
(** XOR with a mask below [2^n] keeps the bits from [n]. *)
Lemma wgg_land_disjoint : forall x y n,0<=n ->
  (forall i,0<=i<n -> Z.testbit x i=false) -> (forall i,n<=i -> Z.testbit y i=false) -> Z.land x y=0.
Proof.
  intros x y n N Low High;apply Z.bits_inj';intros i I;rewrite Z.land_spec,Z.bits_0.
  destruct (Z.lt_ge_cases i n) as [Lt|Ge];[rewrite (Low i ltac:(lia));reflexivity|rewrite (High i Ge);apply Bool.andb_false_r].
Qed.
Lemma wgg_small_bits : forall x n,0<=x<2^n -> forall i,n<=i -> Z.testbit x i=false.
Proof.
  intros x n X i I;destruct (Z.eq_dec x 0) as [Z0|NZ];[subst x;apply Z.bits_0|].
  apply Z.bits_above_log2;[lia|].
  assert (0<=n) by (destruct (Z.lt_ge_cases n 0) as [Neg|];[rewrite Z.pow_neg_r in X by exact Neg;lia|assumption]).
  pose proof (Z.log2_lt_pow2 x n ltac:(lia));lia.
Qed.
Lemma wgg_lxor_low : forall H L M n,0<=n -> 0<=H -> 0<=L<2^n -> 0<=M<2^n ->
  Z.lxor (H*2^n+L) M=H*2^n+Z.lxor L M.
Proof.
  intros H L M n N HH HL HM.
  assert (Low:forall i,0<=i<n -> Z.testbit (H*2^n) i=false)
    by (intros i I;rewrite <-Z.shiftl_mul_pow2 by exact N;apply Z.shiftl_spec_low;lia).
  assert (Xh:forall i,n<=i -> Z.testbit (Z.lxor L M) i=false)
    by (intros i I;rewrite Z.lxor_spec,(wgg_small_bits L n HL i I),(wgg_small_bits M n HM i I);reflexivity).
  rewrite (Z.add_nocarry_lxor (H*2^n) L) by (apply (wgg_land_disjoint _ _ n N Low (wgg_small_bits L n HL))).
  rewrite (Z.add_nocarry_lxor (H*2^n) (Z.lxor L M)) by (apply (wgg_land_disjoint _ _ n N Low Xh)).
  apply Z.lxor_assoc.
Qed.
(** The swizzle of an atom-aligned base plus an offset is the base plus the
    swizzled offset. *)
Lemma wgg_swizzle_base : forall base y,(0<=base)%Z -> (base mod 1024=0)%Z -> (0<=y)%Z ->
  wg_xor_swizzle 3 (base+y)=(base+wg_xor_swizzle 3 y)%Z.
Proof.
  intros base y B0 B Y;rewrite (wgg_atom_base base B);set (j:=base/1024).
  assert (J:0<=j) by (apply Z.div_pos;lia).
  unfold wg_xor_swizzle;change (2^3)%Z with 8%Z.
  assert (Q:((1024*j+y)/128) mod 8=(y/128) mod 8).
  { replace (1024*j+y)%Z with (y+(8*j)*128)%Z by lia;rewrite Z.div_add by lia.
    replace (y/128+8*j)%Z with (y/128+j*8)%Z by lia;apply Z.mod_add;lia. }
  rewrite Q;set (M:=((y/128) mod 8*16)%Z).
  assert (Mb:(0<=M<2^7)%Z) by (unfold M;pose proof (Z.mod_pos_bound (y/128) 8 ltac:(lia));change (2^7)%Z with 128%Z;lia).
  pose proof (Z.div_mod y 128 ltac:(lia)) as Ey;pose proof (Z.mod_pos_bound y 128 ltac:(lia)) as Ry.
  pose proof (Z.div_pos y 128 ltac:(lia) ltac:(lia)).
  assert (E1:Z.lxor (1024*j+y) M=((8*j+y/128)*2^7+Z.lxor (y mod 128) M)%Z).
  { transitivity (Z.lxor ((8*j+y/128)*2^7+y mod 128) M);[f_equal;change (2^7)%Z with 128%Z;lia|].
    apply wgg_lxor_low;change (2^7)%Z with 128%Z in *;lia. }
  assert (E2:Z.lxor y M=((y/128)*2^7+Z.lxor (y mod 128) M)%Z).
  { transitivity (Z.lxor ((y/128)*2^7+y mod 128) M);[f_equal;change (2^7)%Z with 128%Z;lia|].
    apply wgg_lxor_low;change (2^7)%Z with 128%Z in *;lia. }
  rewrite E1,E2;change (2^7)%Z with 128%Z;lia.
Qed.
End Bits.
(** The finite part: the model's swizzled address of every element of a
    128-row tile is four times the printer's word index. *)
Definition wgg_swizzle_checkb :=
  forallb (fun r=>forallb (fun q=>forallb (fun k=>
    Z.eqb (wg_xor_swizzle 3 (32*Z.of_nat q+Z.of_nat (r/8)*(16*64)+Z.of_nat (r mod 8)*128+4*Z.of_nat k))
      (4*wgg_swizzle_word (Z.of_nat ((r/8)*256+(r mod 8)*32+(8*q+k)))))
    (seq 0 8)) (seq 0 4)) (seq 0 128).
Lemma wgg_swizzle_check : wgg_swizzle_checkb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wgg_swizzle_offset : forall r q k,(r<128)%nat -> (q<4)%nat -> (k<8)%nat ->
  wg_xor_swizzle 3 (32*Z.of_nat q+Z.of_nat (r/8)*(16*64)+Z.of_nat (r mod 8)*128+4*Z.of_nat k)=
  (4*wgg_swizzle_word (Z.of_nat ((r/8)*256+(r mod 8)*32+(8*q+k))))%Z.
Proof.
  intros r q k R Q K;pose proof wgg_swizzle_check as C;unfold wgg_swizzle_checkb in C.
  rewrite forallb_forall in C;specialize (C r ltac:(apply in_seq;lia)).
  rewrite forallb_forall in C;specialize (C q ltac:(apply in_seq;lia)).
  rewrite forallb_forall in C;specialize (C k ltac:(apply in_seq;lia)).
  apply Z.eqb_eq in C;exact C.
Qed.
Theorem wgg_a_address : forall base st m k,(0<=base)%Z -> (base mod 1024=0)%Z -> (m<64)%nat -> (k<8)%nat ->
  wg_k_address (wgg_a_descriptor base st) m k=(base+4*wgg_a_word_index m (8*(st mod 4)+k))%Z.
Proof.
  intros base st m k B0 B M K;unfold wg_k_address,wg_linear_address;cbn [wgg_a_descriptor wg_start wg_leading wg_stride
    wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  pose proof (wgg_quarter st) as Q;set (q:=st mod 4) in *.
  pose proof (wgg_atom_base base B) as Eb.
  destruct (wgg_start_exact (base/1024) (32*Z.of_nat q) ltac:(lia)
    ltac:(replace (32*Z.of_nat q)%Z with (Z.of_nat q*32)%Z by lia;apply Z.mod_mul;lia)) as [_ Se].
  rewrite <-Eb in Se;rewrite Se.
  replace (base+32*Z.of_nat q+Z.of_nat (m/8)*(16*64)+Z.of_nat (m mod 8)*128+4*Z.of_nat k)%Z
    with (base+(32*Z.of_nat q+Z.of_nat (m/8)*(16*64)+Z.of_nat (m mod 8)*128+4*Z.of_nat k))%Z by lia.
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite wgg_swizzle_offset by lia;unfold wgg_a_word_index;reflexivity.
Qed.
Theorem wgg_b_address : forall base st n k,(0<=base)%Z -> (base mod 1024=0)%Z -> (n<128)%nat -> (k<8)%nat ->
  wg_k_address (wgg_b_descriptor base st) n k=(base+4*wgg_b_word_index n (8*(st mod 4)+k))%Z.
Proof.
  intros base st n k B0 B Nn K;unfold wg_k_address,wg_linear_address;cbn [wgg_b_descriptor wg_start wg_leading wg_stride
    wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  pose proof (wgg_quarter st) as Q;set (q:=st mod 4) in *.
  assert (B8:((base+8192) mod 1024=0)%Z) by (rewrite Z.add_mod,B by lia;reflexivity).
  pose proof (wgg_atom_base (base+8192) B8) as Eb.
  destruct (wgg_start_exact ((base+8192)/1024) (32*Z.of_nat q) ltac:(lia)
    ltac:(replace (32*Z.of_nat q)%Z with (Z.of_nat q*32)%Z by lia;apply Z.mod_mul;lia)) as [_ Se].
  rewrite <-Eb in Se;rewrite Se.
  replace (base+8192+32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k)%Z
    with (base+8192+(32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k))%Z by lia.
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite wgg_swizzle_offset by lia;unfold wgg_b_word_index;lia.
Qed.
(** The printed descriptor is the base-0 encoding plus [base/16]. *)
Theorem wgg_a_encode_base : forall base st,(base mod 16=0)%Z ->
  wg_descriptor_encode (wgg_a_descriptor base st)=(base/16+wg_descriptor_encode (wgg_a_descriptor 0 st))%Z.
Proof.
  intros base st B;unfold wg_descriptor_encode;cbn [wgg_a_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  pose proof (wgg_quarter st);rewrite Z.add_0_l.
  replace (32*Z.of_nat (st mod 4))%Z with (Z.of_nat (st mod 4)*2*16)%Z by lia.
  rewrite Z.div_add,Z.div_mul by lia;lia.
Qed.
Theorem wgg_b_encode_base : forall base st,(base mod 16=0)%Z ->
  wg_descriptor_encode (wgg_b_descriptor base st)=(base/16+wg_descriptor_encode (wgg_b_descriptor 0 st))%Z.
Proof.
  intros base st B;unfold wg_descriptor_encode;cbn [wgg_b_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  pose proof (wgg_quarter st);rewrite Z.add_0_l.
  replace (base+8192+32*Z.of_nat (st mod 4))%Z with (base+(512+2*Z.of_nat (st mod 4))*16)%Z by lia.
  replace (8192+32*Z.of_nat (st mod 4))%Z with ((512+2*Z.of_nat (st mod 4))*16)%Z by lia.
  rewrite Z.div_add,Z.div_mul by lia;lia.
Qed.

(** ** The shape of a caller *)
Lemma wgg_depth_facts : forall kact,kact<=wgg_depth kact /\ wgg_depth kact mod 32=0 /\ 32<=wgg_depth kact /\
  (kact<=wg_depth_limit -> wgg_depth kact<=wg_depth_limit).
Proof.
  intros kact;unfold wgg_depth.
  pose proof (Nat.div_mod (kact+31) 32 ltac:(lia)) as E;pose proof (Nat.mod_upper_bound (kact+31) 32 ltac:(lia)) as U.
  set (c:=(kact+31)/32) in *.
  split;[lia|split;[rewrite Nat.mul_comm,Nat.Div0.mod_mul;reflexivity|split;[lia|intros Le;unfold wg_depth_limit in *]]].
  assert (c<=512) by lia;lia.
Qed.
Lemma wgg_pad_sum : forall kact,wgg_pad kact+kact=wgg_depth kact.
Proof. intros kact;unfold wgg_pad;pose proof (wgg_depth_facts kact);lia. Qed.

Theorem wgg_shape_valid : forall gs rows kact,(0<rows)%nat -> (0<gt_columns gs)%nat -> (kact<=wg_depth_limit)%nat ->
  wg_shape_validb (wgg_shape gs rows kact)=true.
Proof.
  intros gs rows kact R C K;destruct (wgg_depth_facts kact) as [_ [M [Lo Hi]]];specialize (Hi K).
  unfold wg_shape_validb,wgg_shape,wg_tile_n_validb;cbn [wg_tile_n wg_depth wg_rows wg_cols];unfold wgg_tile_n.
  assert (M8:wgg_depth kact mod 8=0).
  { pose proof (Nat.div_mod (wgg_depth kact) 32 ltac:(lia));rewrite M in H.
    rewrite H,Nat.add_0_r;replace (32*(wgg_depth kact/32)) with ((4*(wgg_depth kact/32))*8) by lia;apply Nat.Div0.mod_mul. }
  rewrite M8;wgg_bool.
Qed.

(** ** The declared chain is the source's single-TF32 chain *)
Lemma wgg_fold_ext : forall (f g:Z->nat->Z) l acc,(forall a x,In x l -> f a x=g a x) -> fold_left f l acc=fold_left g l acc.
Proof.
  intros f g l;induction l as [|x rest IH];intros acc Same;[reflexivity|].
  cbn [fold_left];rewrite (Same acc x (or_introl eq_refl));apply IH;intros;apply Same;right;assumption.
Qed.
Lemma wgg_fold_shift : forall (f:Z->nat->Z) start n acc,
  fold_left f (seq start n) acc=fold_left (fun a j=>f a (start+j)) (seq 0 n) acc.
Proof.
  intros f start n;revert f start;induction n as [|n IH];intros f start acc;[reflexivity|].
  cbn [seq fold_left];rewrite (IH f (S start)),(IH (fun a j=>f a (start+j)) 1);cbv beta;rewrite Nat.add_0_r.
  apply wgg_fold_ext;intros a x _;f_equal;lia.
Qed.
Lemma wgg_fold_zero : forall (f:Z->nat->Z) l,(forall x,In x l -> f 0%Z x=0%Z) -> fold_left f l 0%Z=0%Z.
Proof.
  intros f l;induction l as [|x rest IH];intros Zero;[reflexivity|].
  cbn [fold_left];rewrite (Zero x (or_introl eq_refl));apply IH;intros;apply Zero;right;assumption.
Qed.
Lemma wgg_padding_step : fp32_fma_word (tf32_rna_word 0) (tf32_rna_word 0) 0=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma wgg_index_split : forall D row k,(k<D)%nat -> (row*D+k) mod D=k /\ (row*D+k)/D=row.
Proof.
  intros D row k K;split.
  - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small,K.
  - rewrite Nat.add_comm,Nat.div_add by lia;rewrite Nat.div_small by exact K;reflexivity.
Qed.

Theorem wgg_source_value_chain : forall gs A B kact rows row col,
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0 ->
  wg_source_value (wgg_shape gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col=gt_chain gs A B kact row col.
Proof.
  intros gs A B kact rows row col Arith Unbatched.
  unfold wg_source_value,gt_chain;cbn [wgg_shape wg_depth].
  replace (seq 0 (wgg_depth kact)) with (seq 0 (wgg_pad kact)++seq (wgg_pad kact) kact)
    by (rewrite <-seq_app,(wgg_pad_sum kact);reflexivity).
  rewrite fold_left_app.
  rewrite wgg_fold_zero.
  2:{ intros k Hk;apply in_seq in Hk;unfold wg_source_step,wgg_a,wgg_b,wg_index;cbn [wgg_shape wg_depth].
      assert (Kd:(k<wgg_depth kact)%nat) by (rewrite <-(wgg_pad_sum kact);lia).
      destruct (wgg_index_split _ row k Kd) as [Mr _];destruct (wgg_index_split _ col k Kd) as [Mc _].
      cbv zeta;rewrite Mr,Mc;assert (Lt:Nat.ltb k (wgg_pad kact)=true) by (apply Nat.ltb_lt;lia);rewrite Lt.
      exact wgg_padding_step. }
  rewrite wgg_fold_shift;apply wgg_fold_ext;intros acc j Hj;apply in_seq in Hj.
  unfold wg_source_step,wgg_a,wgg_b,wg_index;cbn [wgg_shape wg_depth].
  assert (Kd:(wgg_pad kact+j<wgg_depth kact)%nat) by (rewrite <-(wgg_pad_sum kact);lia).
  destruct (wgg_index_split _ row _ Kd) as [Mr Dr];destruct (wgg_index_split _ col _ Kd) as [Mc Dc].
  cbv zeta;rewrite Mr,Mc,Dr,Dc.
  assert (Ge:Nat.ltb (wgg_pad kact+j) (wgg_pad kact)=false) by (apply Nat.ltb_ge;lia);rewrite Ge.
  replace (wgg_pad kact+j-wgg_pad kact) with j by lia.
  unfold gt_step;rewrite Arith;unfold gt_tf32_step,gt_fma_word,fp32_fma_word.
  unfold gt_b_index;rewrite Unbatched;reflexivity.
Qed.

(** The operand words of a caller are valid FP32 words when the caller's are. *)
Lemma wgg_a_valid : forall gs A kact,tc_words_valid A -> tc_words_valid (wgg_a gs A kact).
Proof.
  intros gs A kact Valid i;unfold wgg_a;cbv zeta;destruct (Nat.ltb _ _);[unfold floating_raw_valid;cbn;lia|apply Valid].
Qed.
Lemma wgg_b_valid : forall gs B kact,tc_words_valid B -> tc_words_valid (wgg_b gs B kact).
Proof.
  intros gs B kact Valid i;unfold wgg_b;cbv zeta;destruct (Nat.ltb _ _);[unfold floating_raw_valid;cbn;lia|apply Valid].
Qed.
