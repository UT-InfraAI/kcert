(** * 2:4 Structured Sparse & INT4 Tensor Core ISA Spec (Ampere sm_80 & Hopper sm_90a)

    Minimal TCB target specification (zero proofs, zero axioms):
    1. 2:4 Structured Sparsity ([mma.sp.sync.m16n8k32] A100 /
       [wgmma.mma_async.sp.sync.aligned.m64nNk32] Hopper):
       [group_is_2_4_sparse], 2-bit metadata [(idx0, idx1)], [decompress_2_4_group],
       and sparse MMA step semantics ([mma_sp_m16n8k32_step], [wgmma_sp_m64nNk32_step]).
    2. Ampere INT4 ([mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32]):
       [decode_int4], packed 8x4-bit nibbles per u32, [m16n8k64] A/B/D lane maps,
       K-chained s32 step semantics, and [int4_max_prod] (64, 120, 225).

    Derived proofs live in [Kcert.Analyses.ordered_gemm.MmaSparseAndInt4Theory]. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.target Require Import MmaInt8Numerics.
Open Scope Z_scope.

(** ** 1. 2:4 Structured Sparsity (A100 mma.sp.m16n8k32 & Hopper wgmma.mma_async.sp.sync.aligned.m64nNk32) *)

Definition meta_2_4_valid (idx0 idx1 : Z) : Prop := 0 <= idx0 /\ idx0 < idx1 /\ idx1 < 4.

Definition group_is_2_4_sparse {V : Type} (v0 : V) (g : Z -> V) (idx0 idx1 : Z) : Prop :=
  meta_2_4_valid idx0 idx1 /\
  forall j, 0 <= j < 4 -> j <> idx0 -> j <> idx1 -> g j = v0.

Definition compress_2_4_group {V : Type} (g : Z -> V) (idx0 idx1 : Z) : V * V :=
  (g idx0, g idx1).

Definition decompress_2_4_group {V : Type} (v0 : V) (vals : V * V) (idx0 idx1 j : Z) : V :=
  if j =? idx0 then fst vals else if j =? idx1 then snd vals else v0.

Definition sparse_group_dot {V : Type} (vadd vmul : V -> V -> V)
    (vals : V * V) (idx0 idx1 : Z) (b : Z -> V) : V :=
  vadd (vmul (fst vals) (b idx0)) (vmul (snd vals) (b idx1)).

Fixpoint sparse_groups_dot {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
    (ng : nat) (compA : Z -> V * V) (metaA : Z -> Z * Z) (b : Z -> V) : V :=
  match ng with
  | O => v0
  | S ng' =>
      let g := Z.of_nat ng' in let '(i0, i1) := metaA g in
      vadd (sparse_groups_dot v0 vadd vmul ng' compA metaA b)
           (sparse_group_dot vadd vmul (compA g) i0 i1 (fun j => b (4 * g + j)))
  end.

Fixpoint dense_dot_k {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
    (k : nat) (a b : Z -> V) : V :=
  match k with
  | O => v0
  | S k' => vadd (dense_dot_k v0 vadd vmul k' a b) (vmul (a (Z.of_nat k')) (b (Z.of_nat k')))
  end.

Definition mma_sp_d_lane (lane reg : Z) : Z * Z :=
  (lane / 4 + 8 * (reg / 2), 2 * (lane mod 4) + (reg mod 2)).

Definition mma_sp_m16n8k32_step {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
    (compA : Z -> Z -> V * V) (metaA : Z -> Z -> Z * Z)
    (B C : Z -> Z -> V) (lane reg : Z) : V :=
  let '(row, col) := mma_sp_d_lane lane reg in
  vadd (C row col) (sparse_groups_dot v0 vadd vmul 8%nat (compA row) (metaA row) (fun k => B k col)).

Definition wgmma_sp_d_lane (tid reg : Z) : Z * Z :=
  (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2),
   8 * (reg / 4) + 2 * (tid mod 4) + (reg mod 2)).

Definition wgmma_sp_m64nNk32_step {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
    (compA : Z -> Z -> V * V) (metaA : Z -> Z -> Z * Z)
    (B C : Z -> Z -> V) (tid reg : Z) : V :=
  let '(row, col) := wgmma_sp_d_lane tid reg in
  vadd (C row col) (sparse_groups_dot v0 vadd vmul 8%nat (compA row) (metaA row) (fun k => B k col)).

(** ** 2. Ampere INT4 ([mma.sync.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32]) *)

Inductive int4_sign : Type := Int4Signed | Int4Unsigned.

Definition decode_int4 (s : int4_sign) (n : Z) : Z :=
  let u := n mod 16 in
  match s with Int4Signed => if u <? 8 then u else u - 16 | Int4Unsigned => u end.

Definition int4_max_abs (s : int4_sign) : Z :=
  match s with Int4Signed => 8 | Int4Unsigned => 15 end.

Definition int4_max_prod (sa sb : int4_sign) : Z := int4_max_abs sa * int4_max_abs sb.

Definition int4_safe_k_threshold (sa sb : int4_sign) : Z :=
  match sa, sb with
  | Int4Signed, Int4Signed => 33554431
  | Int4Signed, Int4Unsigned | Int4Unsigned, Int4Signed => 17895697
  | Int4Unsigned, Int4Unsigned => 9544371
  end.

Fixpoint pack_u32_nibbles_aux (f : Z -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S n' => pack_u32_nibbles_aux f n' + (f (Z.of_nat n') mod 16) * 2 ^ (4 * Z.of_nat n')
  end.

Definition pack_u32_nibbles (f : Z -> Z) : Z := pack_u32_nibbles_aux f 8.
Definition unpack_u32_nibble (w idx : Z) : Z := (w / 2 ^ (4 * idx)) mod 16.
Definition decode_u32_nibble (s : int4_sign) (w idx : Z) : Z :=
  decode_int4 s (unpack_u32_nibble w idx).

Definition mma_int4_a_lane (lane reg nib : Z) : Z * Z :=
  (lane / 4 + 8 * (reg mod 2), 32 * (reg / 2) + 8 * (lane mod 4) + nib).
Definition mma_int4_a_inv (row k : Z) : Z * Z * Z :=
  (4 * (row mod 8) + (k mod 32) / 8, row / 8 + 2 * (k / 32), k mod 8).
Definition mma_int4_b_lane (lane reg nib : Z) : Z * Z :=
  (32 * reg + 8 * (lane mod 4) + nib, lane / 4).
Definition mma_int4_b_inv (k col : Z) : Z * Z * Z :=
  (4 * col + (k mod 32) / 8, k / 32, k mod 8).
Definition mma_int4_d_lane (lane reg : Z) : Z * Z :=
  (lane / 4 + 8 * (reg / 2), 2 * (lane mod 4) + (reg mod 2)).

Definition mma_int4_load_a_frag (A : Z -> Z -> Z) (lane reg : Z) : Z :=
  pack_u32_nibbles (fun nib => let '(r, k) := mma_int4_a_lane lane reg nib in A r k).
Definition mma_int4_load_b_frag (B : Z -> Z -> Z) (lane reg : Z) : Z :=
  pack_u32_nibbles (fun nib => let '(k, c) := mma_int4_b_lane lane reg nib in B k c).
Definition mma_int4_frag_read_a (sa : int4_sign) (fragA : Z -> Z -> Z) (row k : Z) : Z :=
  let '(lane, reg, nib) := mma_int4_a_inv row k in decode_u32_nibble sa (fragA lane reg) nib.
Definition mma_int4_frag_read_b (sb : int4_sign) (fragB : Z -> Z -> Z) (k col : Z) : Z :=
  let '(lane, reg, nib) := mma_int4_b_inv k col in decode_u32_nibble sb (fragB lane reg) nib.

Fixpoint int4_dot_range_Z (sa sb : int4_sign) (k0 : Z) (k : nat) (a b : Z -> Z) : Z :=
  match k with
  | O => 0
  | S k' => int4_dot_range_Z sa sb k0 k' a b +
            decode_int4 sa (a (k0 + Z.of_nat k')) * decode_int4 sb (b (k0 + Z.of_nat k'))
  end.

Definition mma_int4_step_s32 (sa sb : int4_sign) (fragA fragB fragC : Z -> Z -> Z)
    (lane reg : Z) : Z :=
  let '(row, col) := mma_int4_d_lane lane reg in
  wrap_s32 (fragC lane reg +
    dense_dot_k 0 Z.add Z.mul 64%nat
      (mma_int4_frag_read_a sa fragA row) (fun k => mma_int4_frag_read_b sb fragB k col)).

Fixpoint mma_int4_chain_s32 (sa sb : int4_sign) (A B C : Z -> Z -> Z) (k_tiles : nat)
    (lane reg : Z) : Z :=
  match k_tiles with
  | O => let '(r, c) := mma_int4_d_lane lane reg in wrap_s32 (C r c)
  | S t =>
      mma_int4_step_s32 sa sb
        (mma_int4_load_a_frag (fun r k => A r (64 * Z.of_nat t + k)))
        (mma_int4_load_b_frag (fun k c => B (64 * Z.of_nat t + k) c))
        (mma_int4_chain_s32 sa sb A B C t) lane reg
  end.
