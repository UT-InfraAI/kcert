(** * The words the exact pre-split stage writes (#798, part D; part of #594 and #598).

    The pre-split stage (bench/problems/kernelbench_tf32_wgmma/presplit.py) is
    an exact source under [bitwise/v1]. For an operand [X] of [R] rows of [K]
    terms it writes a workspace [W] of two planes of [R x Kp] words,
    [Kp = 16 * ceil(K / 16)] ([presplit_pitch]). Word [i < 2*R*Kp] belongs to
    the lo plane when [i >= R*Kp], to row [r = (i mod R*Kp) / Kp] and to term
    [k = (i mod R*Kp) mod Kp]. The stage loads [x] at the in-bounds term
    [k mod K], replaces it by [+0] when [k >= K], and stores [rna(x)]
    ([gt_split_hi]) in the hi plane and [rna(x - rna x)] ([gt_split_lo],
    strict FP32 subtraction) in the lo plane. It reads [X[r*K + k]] for a
    row-major A and for a TN B ([PresplitRows]), and [X[k*R + r]] for an NN
    B and for a transposed A stored [K x M] (L1 #16, #18: [PresplitColumns]);
    so both workspaces are K-major, one row per output row (A) or column (B).
    A batched operand (L1 #3) is the stack of its batches: a batched NN B
    stored [batches x K x N] (and a batched transposed A stored
    [batches x K x M]) is read at [X[(r/G)*K*G + k*G + r mod G]], [G = N]
    (resp. [M]) the rows per batch ([PresplitBatchColumns G]): workspace row
    [r] is row [r mod G] of batch [r / G]. A batched TN B stored
    [batches x N x K] and a batched row-major A stored [batches x M x K]
    are [PresplitRows] over all the rows.

    [presplit_words] spells that loop body word for word, as a function of
    the operand. The caller-level theorem
    (numerics/output/WgmmaPresplitCallerRefinement.v) assumes the workspaces
    hold these words ([presplit_written]). The link from a run of the exact
    pre-split source to this function is not proved here: the written words
    are checked word for word against the host model, through the extracted
    checker, by test/compiler/test_tf32_wgmma_presplit_api.py
    (docs/TRUST_BOUNDARY.md). *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Open Scope nat_scope.

(** Where the stage reads term [k] of row [r]. *)
Inductive presplit_layout := PresplitRows | PresplitColumns | PresplitBatchColumns (G:nat).
Definition presplit_operand layout (R K:nat) (X:nat->Z) r k : Z := match layout with
  | PresplitRows=>X (r*K+k)
  | PresplitColumns=>X (k*R+r)
  | PresplitBatchColumns G=>X (r/G*(K*G)+k*G+r mod G) end.
(** The layouts the stage has: the rows per batch of a batched one are positive. *)
Definition presplit_layout_valid layout := match layout with PresplitBatchColumns G=>0<G | _=>True end.
(** The K pitch of the workspace: [K] rounded up to a multiple of 16. *)
Definition presplit_pitch (K:nat) := 16*((K+15)/16).
(** Word [i] the stage writes, for [i < 2*R*Kp]. *)
Definition presplit_words layout (R K:nat) (X:nat->Z) (i:nat) : Z :=
  let Kp:=presplit_pitch K in let plane:=R*Kp in
  let q:=i mod plane in let r:=q/Kp in let k:=q mod Kp in
  let w:=if Nat.ltb k K then presplit_operand layout R K X r (k mod K) else 0%Z in
  if Nat.leb plane i then gt_split_lo w else gt_split_hi w.
(** A workspace [W] holds what the stage writes from [X]. *)
Definition presplit_written layout (R K:nat) (X W:nat->Z) :=
  forall i,i<2*(R*presplit_pitch K) -> W i=presplit_words layout R K X i.

(** ** Leading zero terms (L1 #8)
    With [L] leading zero terms ([presplit.py] [lead]; the pipeline sets
    [L = (-K) mod 4]) the stage writes the words of the operand of [K + L]
    terms whose term [t] is [+0] for [t < L] and term [t - L] of [X]
    otherwise, in the same layout: [presplit_written layout R (K+L)
    (presplit_lead layout R K L X) W]. Its source reads [X] at the column
    [(t + S) mod K], [S = (K - L) mod K], and replaces the word by [+0]
    unless [L <= t < L + K]; that is the same word. The GEMM then runs over
    [L + kact] terms. *)
Definition presplit_lead layout (R K L:nat) (X:nat->Z) (j:nat) : Z := match layout with
  | PresplitRows=>if Nat.ltb (j mod (K+L)) L then 0%Z else X (j/(K+L)*K+(j mod (K+L)-L))
  | PresplitColumns=>if Nat.ltb j (L*R) then 0%Z else X (j-L*R)
  | PresplitBatchColumns G=>let q:=j mod ((K+L)*G) in
    if Nat.ltb (q/G) L then 0%Z else X (j/((K+L)*G)*(K*G)+(q/G-L)*G+q mod G) end.
