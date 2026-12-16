(** * Phase-separated atomic and commutative reduction semantics (minimal TCB spec)
    Standalone word-level machine definitions for:
    1. 32-bit atomic reduction operators ([AtomAddI32], [AtomMinI32], [AtomMaxI32],
       [AtomAddU32], [AtomMinU32], [AtomMaxU32], [AtomCasI32], [AtomAddF32])
       and two's-complement 32-bit integer arithmetic.
    2. Phase-separated reduction epoch state, region overlap/containment
       predicates, and event stepping semantics.

    All derived integer permutation-invariance, non-overflow, and epoch
    determinism proofs live in [Kcert.Analyses.staged.AtomicReductionTheory].
    The Flocq IEEE 754 binary32 order-independent Higham error envelope lives
    in [Kcert.Analyses.numerics.AtomicFloatReduction]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Atomic reduction operators and 32-bit integer arithmetic *)

Inductive atomic_op :=
| AtomAddI32
| AtomMinI32
| AtomMaxI32
| AtomAddU32
| AtomMinU32
| AtomMaxU32
| AtomCasI32
| AtomAddF32.

Definition atomic_op_eqb (a b : atomic_op) : bool :=
  match a, b with
  | AtomAddI32, AtomAddI32 | AtomMinI32, AtomMinI32 | AtomMaxI32, AtomMaxI32
  | AtomAddU32, AtomAddU32 | AtomMinU32, AtomMinU32 | AtomMaxU32, AtomMaxU32
  | AtomCasI32, AtomCasI32 | AtomAddF32, AtomAddF32 => true
  | _, _ => false
  end.

Definition atomic_op_is_int_commutative (op : atomic_op) : bool :=
  match op with
  | AtomAddI32 | AtomMinI32 | AtomMaxI32
  | AtomAddU32 | AtomMinU32 | AtomMaxU32 => true
  | AtomCasI32 | AtomAddF32 => false
  end.

Definition atomic_op_is_reduction (op : atomic_op) : bool :=
  match op with AtomCasI32 => false | _ => true end.

Definition atomic_op_width (_ : atomic_op) : storage_width := Store32.
Definition atomic_op_bytes (op : atomic_op) : Z := Z.of_nat (storage_bytes (atomic_op_width op)).

Definition u32_modulus : Z := 4294967296.
Definition i32_half : Z := 2147483648.
Definition i32_min : Z := -2147483648.
Definition i32_max : Z := 2147483647.

Definition wrap_u32 (x : Z) : Z := x mod u32_modulus.

Definition to_s32 (x : Z) : Z :=
  let u := wrap_u32 x in
  if u <? i32_half then u else u - u32_modulus.

Definition s32_in_range (x : Z) : Prop := i32_min <= x <= i32_max.

Definition apply_atomic_int_op (op : atomic_op) (acc u : Z) : Z :=
  match op with
  | AtomAddI32 => wrap_u32 (acc + u)
  | AtomAddU32 => wrap_u32 (acc + u)
  | AtomMinI32 => wrap_u32 (Z.min (to_s32 acc) (to_s32 u))
  | AtomMaxI32 => wrap_u32 (Z.max (to_s32 acc) (to_s32 u))
  | AtomMinU32 => Z.min (wrap_u32 acc) (wrap_u32 u)
  | AtomMaxU32 => Z.max (wrap_u32 acc) (wrap_u32 u)
  | AtomCasI32 | AtomAddF32 => wrap_u32 acc
  end.

Definition apply_atomic_cas_i32 (old expected desired : Z) : Z * Z :=
  let cur := wrap_u32 old in
  if to_s32 cur =? to_s32 expected then (cur, wrap_u32 desired) else (cur, cur).

Definition fold_atomic_int (op : atomic_op) (init : Z) (updates : list Z) : Z :=
  fold_left (apply_atomic_int_op op) updates (wrap_u32 init).

Definition sum_Z (xs : list Z) : Z := fold_right Z.add 0 xs.
Definition sum_abs_Z (xs : list Z) : Z := fold_right (fun x acc => Z.abs x + acc) 0 xs.

(** ** 2. Phase-separated reduction epoch state and stepping semantics *)

Record reduction_region := {
  rr_alloc : nat;
  rr_offset : Z;
  rr_length : Z;
  rr_op : atomic_op;
  rr_scope : memory_domain;
}.

Definition range_overlaps (off1 len1 off2 len2 : Z) : Prop :=
  0 < len1 /\ 0 < len2 /\ off1 < off2 + len2 /\ off2 < off1 + len1.

Definition range_overlapsb (off1 len1 off2 len2 : Z) : bool :=
  (0 <? len1) && (0 <? len2) && (off1 <? off2 + len2) && (off2 <? off1 + len1).

Definition addr_overlaps_region (alloc : nat) (off size : Z) (r : reduction_region) : Prop :=
  alloc = rr_alloc r /\ range_overlaps off size (rr_offset r) (rr_length r).

Definition addr_overlaps_regionb (alloc : nat) (off size : Z) (r : reduction_region) : bool :=
  Nat.eqb alloc (rr_alloc r) && range_overlapsb off size (rr_offset r) (rr_length r).

Definition reduction_region_disjoint (alloc : nat) (off size : Z)
    (active : list reduction_region) : Prop :=
  Forall (fun r => ~ addr_overlaps_region alloc off size r) active.

Definition reduction_region_disjointb (alloc : nat) (off size : Z)
    (active : list reduction_region) : bool :=
  forallb (fun r => negb (addr_overlaps_regionb alloc off size r)) active.

Definition word_in_region (alloc : nat) (off : Z) (r : reduction_region) : Prop :=
  alloc = rr_alloc r /\ rr_offset r <= off /\
  off + 4 <= rr_offset r + rr_length r /\ off mod 4 = 0.

Definition word_in_regionb (alloc : nat) (off : Z) (r : reduction_region) : bool :=
  Nat.eqb alloc (rr_alloc r) && (rr_offset r <=? off) &&
  (off + 4 <=? rr_offset r + rr_length r) && (off mod 4 =? 0).

Definition word_memory := nat -> Z -> Z.

Definition word_mem_write (m : word_memory) (alloc : nat) (off val : Z) : word_memory :=
  fun a o => if Nat.eqb a alloc && Z.eqb o off then wrap_u32 val else m a o.

Definition word_mem_atomic (m : word_memory) (alloc : nat) (off : Z)
    (op : atomic_op) (val : Z) : word_memory :=
  fun a o =>
    if Nat.eqb a alloc && Z.eqb o off
    then apply_atomic_int_op op (m a o) val
    else m a o.

Record reduction_epoch_state := {
  res_mem : word_memory;
  res_active : list reduction_region;
  res_closed : bool;
}.

Inductive epoch_event :=
| EvRegularRead (ctx : access_context) (alloc : nat) (off : Z)
| EvRegularWrite (ctx : access_context) (alloc : nat) (off : Z) (val : Z)
| EvAtomicUpdate (ctx : access_context) (alloc : nat) (off : Z) (op : atomic_op) (val : Z)
| EvFenceRelease.

Definition step_epoch_event (ev : epoch_event) (st : reduction_epoch_state)
    : reduction_epoch_state :=
  match ev with
  | EvRegularRead _ _ _ => st
  | EvRegularWrite _ alloc off val =>
      {| res_mem := word_mem_write (res_mem st) alloc off val;
         res_active := res_active st; res_closed := res_closed st |}
  | EvAtomicUpdate _ alloc off op val =>
      {| res_mem := word_mem_atomic (res_mem st) alloc off op val;
         res_active := res_active st; res_closed := res_closed st |}
  | EvFenceRelease =>
      {| res_mem := res_mem st; res_active := []; res_closed := true |}
  end.

Fixpoint run_epoch_events (evs : list epoch_event) (st : reduction_epoch_state)
    : reduction_epoch_state :=
  match evs with
  | [] => st
  | ev :: rest => run_epoch_events rest (step_epoch_event ev st)
  end.

Definition regions_pairwise_disjoint (rs : list reduction_region) : Prop :=
  forall r1 r2 alloc off,
    In r1 rs -> In r2 rs ->
    word_in_region alloc off r1 -> word_in_region alloc off r2 -> r1 = r2.

Definition active_event_wf (active : list reduction_region) (ev : epoch_event) : Prop :=
  match ev with
  | EvRegularRead _ alloc off | EvRegularWrite _ alloc off _ =>
      off mod 4 = 0 /\ reduction_region_disjoint alloc off 4 active
  | EvAtomicUpdate ctx alloc off op _ =>
      exists r, In r active /\ word_in_region alloc off r /\
        domain_visible ctx (rr_scope r) /\
        rr_op r = op /\ atomic_op_is_int_commutative op = true
  | EvFenceRelease => False
  end.
