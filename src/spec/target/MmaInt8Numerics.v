(** * Exact INT8 Tensor Core ISA Specification for Ampere A100 & Hopper H100/GH200
    Minimal TCB target specification for all four sign combinations
    [{s8, u8} x {s8, u8} -> s32]:
    - Packed 32-bit register byte extraction, INT8 decoding, exact Z dot
      product, and two's-complement s32 wrapping ([wrap_s32]).
    - Ampere A100 [mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32]
      lane maps and K-chained step semantics.
    - Hopper H100/GH200 [wgmma.mma_async.sync.aligned.m64nNk32.s32.{s8,u8}.{s8,u8}]
      valid N-shapes, D-accumulator lane maps, and K-chained step semantics.

    All derived bijectivity, dot-product equivalence, chain overflow-freedom,
    and threshold/overflow proofs live in [Kcert.Analyses.ordered_gemm.MmaInt8Theory]. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
Open Scope Z_scope.

(** ** 1. INT8 sign modes, byte packing, and exact decoding *)

Inductive int8_sign : Type := Int8Signed | Int8Unsigned.

Definition int8_sign_eqb (s1 s2 : int8_sign) : bool :=
  match s1, s2 with
  | Int8Signed, Int8Signed | Int8Unsigned, Int8Unsigned => true
  | _, _ => false
  end.

Definition byte_valid (b : Z) : Prop := 0 <= b < 256.
Definition u32_valid (w : Z) : Prop := 0 <= w < 2 ^ 32.

Definition decode_int8 (s : int8_sign) (b : Z) : Z :=
  let u := b mod 256 in
  match s with
  | Int8Signed => if u <? 128 then u else u - 256
  | Int8Unsigned => u
  end.

Definition int8_max_abs (s : int8_sign) : Z :=
  match s with Int8Signed => 128 | Int8Unsigned => 255 end.

Definition int8_max_prod (sa sb : int8_sign) : Z :=
  int8_max_abs sa * int8_max_abs sb.

Definition pack_u32_bytes (b0 b1 b2 b3 : Z) : Z :=
  (b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256).

Definition unpack_u32_byte (w : Z) (idx : Z) : Z :=
  (w / (2 ^ (8 * idx))) mod 256.

Definition decode_u32_lane (s : int8_sign) (w : Z) (idx : Z) : Z :=
  decode_int8 s (unpack_u32_byte w idx).

(** ** 2. Two's-complement s32 wrapping and exact Z dot-product sums *)

Definition s32_min : Z := -(2 ^ 31).
Definition s32_max : Z := 2 ^ 31 - 1.
Definition s32_modulus : Z := 2 ^ 32.

Definition in_s32_range (x : Z) : Prop := s32_min <= x <= s32_max.

Definition wrap_s32 (x : Z) : Z :=
  let u := x mod s32_modulus in
  if u <? 2 ^ 31 then u else u - s32_modulus.

Fixpoint int8_dot_range_Z (sa sb : int8_sign) (k0 : Z) (k : nat) (a b : Z -> Z) : Z :=
  match k with
  | O => 0
  | S k' =>
      int8_dot_range_Z sa sb k0 k' a b +
      decode_int8 sa (a (k0 + Z.of_nat k')) * decode_int8 sb (b (k0 + Z.of_nat k'))
  end.

Definition int8_dot_Z (sa sb : int8_sign) (k : nat) (a b : Z -> Z) : Z :=
  int8_dot_range_Z sa sb 0 k a b.

(** ** 3. Ampere A100 [mma.sync.aligned.m16n8k32] lane maps and step semantics *)

Definition mma_int8_a_lane (lane reg byte : Z) : Z * Z :=
  (lane / 4 + 8 * (reg mod 2), 16 * (reg / 2) + 4 * (lane mod 4) + byte).

Definition mma_int8_a_inv (row k : Z) : Z * Z * Z :=
  (4 * (row mod 8) + (k mod 16) / 4, row / 8 + 2 * (k / 16), k mod 4).

Definition mma_int8_b_lane (lane reg byte : Z) : Z * Z :=
  (16 * reg + 4 * (lane mod 4) + byte, lane / 4).

Definition mma_int8_b_inv (k col : Z) : Z * Z * Z :=
  (4 * col + (k mod 16) / 4, k / 16, k mod 4).

Definition mma_int8_d_lane (lane reg : Z) : Z * Z :=
  (lane / 4 + 8 * (reg / 2), 2 * (lane mod 4) + (reg mod 2)).

Definition mma_int8_load_a_frag (A : Z -> Z -> Z) (lane reg : Z) : Z :=
  let '(r0, k0) := mma_int8_a_lane lane reg 0 in
  let '(r1, k1) := mma_int8_a_lane lane reg 1 in
  let '(r2, k2) := mma_int8_a_lane lane reg 2 in
  let '(r3, k3) := mma_int8_a_lane lane reg 3 in
  pack_u32_bytes (A r0 k0) (A r1 k1) (A r2 k2) (A r3 k3).

Definition mma_int8_load_b_frag (B : Z -> Z -> Z) (lane reg : Z) : Z :=
  let '(k0, c0) := mma_int8_b_lane lane reg 0 in
  let '(k1, c1) := mma_int8_b_lane lane reg 1 in
  let '(k2, c2) := mma_int8_b_lane lane reg 2 in
  let '(k3, c3) := mma_int8_b_lane lane reg 3 in
  pack_u32_bytes (B k0 c0) (B k1 c1) (B k2 c2) (B k3 c3).

Definition mma_int8_load_c_frag (C : Z -> Z -> Z) (lane reg : Z) : Z :=
  let '(row, col) := mma_int8_d_lane lane reg in C row col.

Definition mma_int8_frag_read_a (sa : int8_sign) (fragA : Z -> Z -> Z) (row k : Z) : Z :=
  let '(lane, reg, byte) := mma_int8_a_inv row k in
  decode_u32_lane sa (fragA lane reg) byte.

Definition mma_int8_frag_read_b (sb : int8_sign) (fragB : Z -> Z -> Z) (k col : Z) : Z :=
  let '(lane, reg, byte) := mma_int8_b_inv k col in
  decode_u32_lane sb (fragB lane reg) byte.

Fixpoint mma_int8_frag_dot_Z (sa sb : int8_sign) (fragA fragB : Z -> Z -> Z)
    (row col : Z) (k : nat) : Z :=
  match k with
  | O => 0
  | S k' =>
      mma_int8_frag_dot_Z sa sb fragA fragB row col k' +
      mma_int8_frag_read_a sa fragA row (Z.of_nat k') *
      mma_int8_frag_read_b sb fragB (Z.of_nat k') col
  end.

Definition mma_int8_step_Z (sa sb : int8_sign) (fragA fragB fragC : Z -> Z -> Z)
    (lane reg : Z) : Z :=
  let '(row, col) := mma_int8_d_lane lane reg in
  fragC lane reg + mma_int8_frag_dot_Z sa sb fragA fragB row col 32%nat.

Definition mma_int8_step_s32 (sa sb : int8_sign) (fragA fragB fragC : Z -> Z -> Z)
    (lane reg : Z) : Z :=
  wrap_s32 (mma_int8_step_Z sa sb fragA fragB fragC lane reg).

(** ** 4. Hopper H100/GH200 [wgmma.mma_async.sync.aligned.m64nNk32] & K-chains *)

Definition wgmma_int8_n_valid (N : Z) : Prop :=
  (8 <= N <= 32 /\ N mod 8 = 0) \/ (32 < N <= 256 /\ N mod 16 = 0).

Definition wgmma_int8_n_validb (N : Z) : bool :=
  ((8 <=? N) && (N <=? 32) && (N mod 8 =? 0)) ||
  ((32 <? N) && (N <=? 256) && (N mod 16 =? 0)).

Definition wgmma_int8_d_lane (tid reg : Z) : Z * Z :=
  (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2),
   8 * (reg / 4) + 2 * (tid mod 4) + (reg mod 2)).

Definition wgmma_int8_load_c_frag (C : Z -> Z -> Z) (tid reg : Z) : Z :=
  let '(row, col) := wgmma_int8_d_lane tid reg in C row col.

Definition wgmma_int8_step_Z (sa sb : int8_sign) (A B : Z -> Z -> Z)
    (fragC : Z -> Z -> Z) (tid reg : Z) : Z :=
  let '(row, col) := wgmma_int8_d_lane tid reg in
  fragC tid reg + int8_dot_Z sa sb 32%nat (A row) (fun j => B j col).

Definition wgmma_int8_step_s32 (sa sb : int8_sign) (A B : Z -> Z -> Z)
    (fragC : Z -> Z -> Z) (tid reg : Z) : Z :=
  wrap_s32 (wgmma_int8_step_Z sa sb A B fragC tid reg).

Definition slice_a_tile (A : Z -> Z -> Z) (t : nat) (row k : Z) : Z :=
  A row (32 * Z.of_nat t + k).

Definition slice_b_tile (B : Z -> Z -> Z) (t : nat) (k col : Z) : Z :=
  B (32 * Z.of_nat t + k) col.

Fixpoint mma_int8_chain_s32 (sa sb : int8_sign) (A B C : Z -> Z -> Z) (k_tiles : nat)
    (lane reg : Z) : Z :=
  match k_tiles with
  | O => wrap_s32 (mma_int8_load_c_frag C lane reg)
  | S t =>
      mma_int8_step_s32 sa sb (mma_int8_load_a_frag (slice_a_tile A t))
        (mma_int8_load_b_frag (slice_b_tile B t))
        (mma_int8_chain_s32 sa sb A B C t) lane reg
  end.

Fixpoint wgmma_int8_chain_s32 (sa sb : int8_sign) (A B C : Z -> Z -> Z) (k_tiles : nat)
    (tid reg : Z) : Z :=
  match k_tiles with
  | O => wrap_s32 (wgmma_int8_load_c_frag C tid reg)
  | S t =>
      wgmma_int8_step_s32 sa sb (slice_a_tile A t) (slice_b_tile B t)
        (wgmma_int8_chain_s32 sa sb A B C t) tid reg
  end.

Definition int8_safe_k_threshold (sa sb : int8_sign) : Z :=
  match sa, sb with
  | Int8Signed, Int8Signed => 131071
  | Int8Signed, Int8Unsigned | Int8Unsigned, Int8Signed => 65792
  | Int8Unsigned, Int8Unsigned => 33025
  end.
