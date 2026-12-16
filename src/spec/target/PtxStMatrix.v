(** * PTX [stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16] specification (PTX ISA 8.3+, sm_90a)

    Minimal ISA specification and conditional device premises for Hopper's
    warp-cooperative shared-memory matrix store [stmatrix] and its inverse
    [ldmatrix]. Derived 128-byte swizzle math, race-freedom proofs, and
    round-trip theorems live in [Kcert.Analyses.staged.StMatrixTheory]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.

Inductive stmatrix_num : Type := StMatrixX1 | StMatrixX2 | StMatrixX4.

Definition stmatrix_num_count (n : stmatrix_num) : nat :=
  match n with StMatrixX1 => 1 | StMatrixX2 => 2 | StMatrixX4 => 4 end.

Definition stmatrix_num_rows (n : stmatrix_num) : nat :=
  8 * stmatrix_num_count n.

(** ** Lane-to-[(matrix, row, col)] mapping *)
Definition stmatrix_elem_row (trans : bool) (lane half : nat) : nat :=
  if trans then 2 * (lane mod 4) + half else lane / 4.

Definition stmatrix_elem_col (trans : bool) (lane half : nat) : nat :=
  if trans then lane / 4 else 2 * (lane mod 4) + half.

Definition stmatrix_lane_to_mrc (trans : bool) (lane reg half : nat) : nat * nat * nat :=
  (reg, stmatrix_elem_row trans lane half, stmatrix_elem_col trans lane half).

(** ** Halfword packing/unpacking in 32-bit registers *)
Local Open Scope Z_scope.

Definition pack_b16x2 (lo hi : Z) : Z :=
  lo mod 65536 + 65536 * (hi mod 65536).

Definition unpack_b16_lo (w : Z) : Z := w mod 65536.
Definition unpack_b16_hi (w : Z) : Z := (w / 65536) mod 65536.

Definition unpack_b16 (w : Z) (half : nat) : Z :=
  if Nat.eqb half 0 then unpack_b16_lo w else unpack_b16_hi w.

(** ** Row-pointer alignment, disjointness, and byte addressing *)
Definition stmatrix_row_aligned (p : Z) : Prop :=
  0 <= p /\ p mod 16 = 0.

Definition stmatrix_row_ptrs_valid (num : stmatrix_num) (row_ptrs : nat -> Z) : Prop :=
  (forall t, (t < stmatrix_num_rows num)%nat -> stmatrix_row_aligned (row_ptrs t)) /\
  (forall t1 t2,
    (t1 < stmatrix_num_rows num)%nat -> (t2 < stmatrix_num_rows num)%nat ->
    t1 <> t2 -> Z.abs (row_ptrs t1 - row_ptrs t2) >= 16).

Definition stmatrix_write_addr (trans : bool) (row_ptrs : nat -> Z) (lane reg half : nat) : Z :=
  let '(m, r, c) := stmatrix_lane_to_mrc trans lane reg half in
  row_ptrs (8 * m + r)%nat + 2 * Z.of_nat c.

(** ** Reference semantics *)
Definition smem_b16 : Type := Z -> Z.

Definition stmatrix_all_entries (num : stmatrix_num) : list (nat * nat * nat) :=
  flat_map (fun lane =>
    flat_map (fun reg => [(lane, reg, 0%nat); (lane, reg, 1%nat)])
      (seq 0 (stmatrix_num_count num)))
    (seq 0 32).

Definition stmatrix_apply_entry (trans : bool) (row_ptrs : nat -> Z) (regs : nat -> nat -> Z)
    (mem : smem_b16) (entry : nat * nat * nat) : smem_b16 :=
  let '(lane, reg, half) := entry in
  let addr := stmatrix_write_addr trans row_ptrs lane reg half in
  fun a => if Z.eqb a addr then unpack_b16 (regs lane reg) half else mem a.

Definition stmatrix_spec (num : stmatrix_num) (trans : bool) (row_ptrs : nat -> Z)
    (regs : nat -> nat -> Z) (mem : smem_b16) : smem_b16 :=
  fold_left (stmatrix_apply_entry trans row_ptrs regs) (stmatrix_all_entries num) mem.

Definition ldmatrix_spec (trans : bool) (row_ptrs : nat -> Z) (mem : smem_b16)
    (lane reg : nat) : Z :=
  pack_b16x2
    (mem (stmatrix_write_addr trans row_ptrs lane reg 0))
    (mem (stmatrix_write_addr trans row_ptrs lane reg 1)).

(** ** Conditional device premises (zero axioms) *)
Record stmatrix_call : Type := mk_stmatrix_call {
  stm_num : stmatrix_num; stm_trans : bool;
  stm_row_ptrs : nat -> Z; stm_regs : nat -> nat -> Z; stm_mem_in : smem_b16
}.

Record ldmatrix_call : Type := mk_ldmatrix_call {
  ldm_num : stmatrix_num; ldm_trans : bool;
  ldm_row_ptrs : nat -> Z; ldm_mem_in : smem_b16
}.

Definition stmatrix_device : Type := stmatrix_call -> smem_b16 -> Prop.
Definition ldmatrix_device : Type := ldmatrix_call -> (nat -> nat -> Z) -> Prop.

Definition h100_stmatrix_conformance (device : stmatrix_device) : Prop :=
  forall call mem_out,
    stmatrix_row_ptrs_valid (stm_num call) (stm_row_ptrs call) ->
    device call mem_out ->
    forall addr,
      mem_out addr =
      stmatrix_spec (stm_num call) (stm_trans call) (stm_row_ptrs call)
        (stm_regs call) (stm_mem_in call) addr.

Definition h100_ldmatrix_conformance (device : ldmatrix_device) : Prop :=
  forall call regs_out,
    stmatrix_row_ptrs_valid (ldm_num call) (ldm_row_ptrs call) ->
    device call regs_out ->
    forall lane reg,
      (lane < 32)%nat -> (reg < stmatrix_num_count (ldm_num call))%nat ->
      regs_out lane reg =
      ldmatrix_spec (ldm_trans call) (ldm_row_ptrs call) (ldm_mem_in call) lane reg.
