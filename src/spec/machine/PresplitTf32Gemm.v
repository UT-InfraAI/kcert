(** * The pre-split split-TF32 GEMM source form (#798, part B2; part of #594 and #598).

    The pre-split GEMM reads its operands from the two-plane workspaces the
    pre-split stage writes (bench/problems/kernelbench_tf32_wgmma/presplit.py):
    for an operand of [R] rows (A: the rows of C; B: the columns of C, so B is
    K-major) and the pitch [Kp] (a multiple of 16), word [r*Kp + k] is the hi
    word of row [r] and term [k] (the hi plane), and word [LO + r*Kp + k],
    [LO = R*Kp], its lo word (the lo plane).

    Its source (analyses/ordered_gemm/GemmPresplitTemplate.v) is the ordered
    GEMM loop nest over the two workspaces whose K step loads the four words
    [ah = A[r*Kp + k]], [al = A[LOA + r*Kp + k]], [bh = B[c*Kp + k]],
    [bl = B[LOB + c*Kp + k]], rounds each of them with [tf32-rna/v1] and
    performs the three FP32 FMAs of the split body in its order:

      acc = fma(rna ah, rna bh, fma(rna ah, rna bl, fma(rna al, rna bh, acc)))

    from [+0], [k] ascending ([gps_step], [gps_chain]). [rna] is idempotent on
    every word the pre-split stage writes, so the rounding changes no such
    word; it makes the source meaning exact for any workspace words.

    The pre-split expanded words [wps_xa], [wps_xb] are the per-part words
    of the expanded TF32 [wgmma] machine
    (spec/machine/WgmmaExpandedTf32Contraction.v) that a pre-split kernel
    stages, after [pad] leading [+0] terms: part 0 is (lo A, hi B), part 1 is
    (hi A, lo B) and part 2 is (hi A, hi B), the parts of the split words
    [wsp_xa], [wsp_xb]. The source chain is the expanded source chain at these
    words (analyses/wgmma/WgmmaPresplitWords.v: [wps_source_value_chain]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** The constants of a pre-split source. *)
Record gps_shape := {
  gps_rows_cap:nat;  (* rows of C and of the A workspace planes *)
  gps_columns:nat;   (* N: columns of C, rows of the B workspace planes, and the C row pitch *)
  gps_pitch:nat;     (* Kp: the K pitch of both workspaces *)
  gps_a_lo:nat;      (* the first word of the lo plane of A *)
  gps_b_lo:nat;      (* the first word of the lo plane of B *)
  gps_batch_rows:nat;   (* RB: rows of C per batch; 0 when the GEMM is not batched (L1 #3) *)
  gps_batch_stride:nat  (* SB: B workspace words per batch *)
}.
(** The hi words of row [r] (A) and column [c] (B) at term [k]. *)
Definition gps_a_index s r k := r*gps_pitch s+k.
Definition gps_b_index s c k := c*gps_pitch s+k.

(** ** Batches (L1 #3)
    A batched pre-split GEMM reads the B workspace of batch [r / RB] for the
    outputs of row [r]: its B words are those of an unbatched GEMM over the
    workspace shifted by [(r / RB) * SB] words ([gps_b_at]), and its rows (and
    so its A workspace and C) are flattened over the batches. [r / 0 = 0], so
    an unbatched shape ([RB = 0]) reads the workspace itself. *)
Definition gps_b_batch s r := r/gps_batch_rows s*gps_batch_stride s.
Definition gps_b_at s (B:nat->Z) r : nat->Z := fun i=>B (gps_b_batch s r+i).
(** The batches of the B workspace: [ceil(rows_cap / RB)], one when not batched. *)
Definition gps_batches s := match gps_batch_rows s with
  | O=>1 | S _=>(gps_rows_cap s+gps_batch_rows s-1)/gps_batch_rows s end.

(** One source step over the loaded hi and lo words: [lo a * hi b], then
    [hi a * lo b], then [hi a * hi b], each one FP32 FMA of rounded words. *)
Definition gps_step (ah al bh bl acc:Z) : Z :=
  gt_fma_word (tf32_rna_word ah) (tf32_rna_word bh)
    (gt_fma_word (tf32_rna_word ah) (tf32_rna_word bl) (gt_fma_word (tf32_rna_word al) (tf32_rna_word bh) acc)).
Arguments gps_step : simpl never.
(** The declared chain of output [(r, c)] over the workspace words [A] and [B]. *)
Definition gps_chain s (A B:nat->Z) kact r c : Z :=
  fold_left (fun acc k=>gps_step (A (gps_a_index s r k)) (A (gps_a_lo s+gps_a_index s r k))
    (B (gps_b_index s c k)) (B (gps_b_lo s+gps_b_index s c k)) acc) (seq 0 kact) 0%Z.

(** The declared chain of a batched source: the chain of row [r] over its batch's B words. *)
Definition gps_bchain s (A B:nat->Z) kact r c : Z := gps_chain s A (gps_b_at s B r) kact r c.

(** The pre-split expanded words: part [p] of term [k] after [pad] leading
    [+0] terms. Part 0 reads the lo word of A, part 1 the lo word of B; every
    other part reads the hi word. *)
Definition wps_xa s (A:nat->Z) (pad p row k:nat) : Z :=
  if Nat.ltb k pad then 0%Z else A ((if Nat.eqb p 0 then gps_a_lo s else 0)+gps_a_index s row (k-pad)).
Definition wps_xb s (B:nat->Z) (pad p col k:nat) : Z :=
  if Nat.ltb k pad then 0%Z else B ((if Nat.eqb p 1 then gps_b_lo s else 0)+gps_b_index s col (k-pad)).
