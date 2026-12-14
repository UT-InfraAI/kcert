(** * Native machine for the split-TF32 (3xTF32) tensor-core GEMM (#433).
    The reference scalar IR is unchanged. This optional native machine models
    the persistent kernel printed by emit/SplitTf32GemmPrinter.v for the
    ordered GEMM source with the split body (spec/machine/OrderedTileGemm.v,
    arithmetic [GtSplitTf32]):

      for r < rows { for c < N { acc = +0;
        for k < kact { acc = fma(hi a, hi b, fma(hi a, lo b, fma(lo a, hi b, acc))) }; C[r*N+c] = acc } }

    with [a = A[ia(r,k)]], [b = B[ib(r,k,c)]] in the operand layout of the
    source (#411), [hi w = rna(w)] and [lo w = rna(w - hi w)].

    - The output is split into [BM x BN] block tiles, numbered as in the
      ordered tiled GEMM: tile [tile] is tile row [tile / TN_] and tile column
      [tile mod TN_]. A tile that would cross the row or column capacity is
      staged from the shifted origin [gt_row_base] (resp. [gt_col_base]), so
      every staged word lies inside the caller views; a batched tile lies
      inside one batch. Only the [(rows+BM-1)/BM] tile rows with an active row
      are scheduled. Block [bid] of [grid] blocks runs tiles [bid, bid+grid, ...].
    - A tile stages the raw words [A[ia(row_base+rho, k)]] and
      [B[ib(row_base, k, col_base+gam)]] for [k < kact] and [+0] from [kact]
      on. Every staged word is split into its TF32 words by integer
      operations ([tf32-rna/v1]) and the strict FP32 subtraction.
    - A block-uniform guard requires every staged raw word [w] with [k < kact],
      and its difference [w - hi w], to have magnitude bits below [tc_limit]
      (|value| < 2^56; the second test follows from the first, and is checked
      so that the operand facts need no real analysis). Then output
      [(rho, gam)] of the tile is the result of [3*ceil(kact/8)] chained
      [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] instructions from
      [+0]: for the eight K positions [8*st .. 8*st+7], instruction [3*st]
      takes [lo A, hi B], [3*st+1] takes [hi A, lo B] and [3*st+2] takes
      [hi A, hi B]. Its registers follow the PTX fragment layout of
      Tf32MmaContraction.v for the m-tile [16*(rho/16)] and the n-tile
      [8*(gam/8)].
    - Otherwise every output of the tile is the declared source chain
      [gt_chain]: [kact] split steps of three FP32 FMAs from [+0].
    - A tile publishes the outputs of rows [row0 <= r < rows] and columns
      [c >= col0] (shifted rows and columns belong to the neighbouring tile).

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [a100_mma_tf32_numerical_conformance native] as a hypothesis.
    Shared-memory staging, the in-register split, barriers, the block vote and
    the output stores are printer details inside the external correspondence
    boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** ** Accepted shapes and tiles
    The source has the split body and no mask; the tile is an ordered GEMM tile
    whose [BM] is a multiple of 16 and [BN] a multiple of 8. At most
    [sg_kact_limit] K positions: [3*kact] FMAs and [3*ceil(kact/8)] instructions
    stay inside the split chain limits (30720 and 3840, #444), whose running
    bounds stay inside the FP32 range for guarded operands. *)
Definition sg_kact_limit := 10240.
Definition sg_shape_validb s :=
  match gt_arith s,gt_mask s with GtSplitTf32,GtMaskNone=>true | _,_=>false end.
Definition sg_tile_validb s t :=
  gt_validb s t && Nat.eqb (gt_bm t mod 16) 0 && Nat.eqb (gt_bn t mod 8) 0.
Definition sg_steps kact := (kact+7)/8.
Definition sg_instructions kact := 3*sg_steps kact.
Definition sg_tile_rows t rows := (rows+gt_bm t-1)/gt_bm t.
(** Scheduled tile rows for [rows] active rows: [ceil(rows/BM)], or with per-batch tile rows ([gt_batch_shift])
    every tile row of the batches the active rows reach ([ceil(rows/RB)*TPB]; a tile row past the active rows
    owns no output). *)
Definition sg_sched_rows s t rows :=
  if gt_batch_shift (gt_operands s)
  then (rows+gt_batch_rows (gt_operands s)-1)/gt_batch_rows (gt_operands s)*gt_batch_tiles s t
  else sg_tile_rows t rows.
Definition sg_tiles s t rows := sg_sched_rows s t rows*gt_tiles_n s t.

(** ** Staged words and their split *)
Definition sg_a_raw s t (A:nat->Z) kact tile rho k : Z :=
  if Nat.ltb k kact then A (gt_a_index s (gt_row_base s t tile+rho) k) else 0%Z.
Definition sg_b_raw s t (B:nat->Z) kact tile gam k : Z :=
  if Nat.ltb k kact then B (gt_b_index s (gt_row_base s t tile) k (gt_col_base s t tile+gam)) else 0%Z.
(** The TF32 word an instruction part takes: part 0 is [lo A, hi B], part 1
    is [hi A, lo B] and part 2 is [hi A, hi B]. *)
Definition sg_part_a part (w:Z) : Z := if Nat.eqb part 0 then gt_split_lo w else gt_split_hi w.
Definition sg_part_b part (w:Z) : Z := if Nat.eqb part 1 then gt_split_lo w else gt_split_hi w.

(** Registers of instruction [j] (K step [j/3], part [j mod 3]) for the m-tile
    at [m0] and the n-tile at [n0]: lane [l = 4*g + t], register [i]. *)
Definition sg_a_register s t (A:nat->Z) kact tile m0 j l i :=
  let g:=l/4 in let tt:=l mod 4 in
  sg_part_a (j mod 3) (sg_a_raw s t A kact tile (m0+g+8*(i mod 2)) (8*(j/3)+tt+4*(i/2))).
Definition sg_b_register s t (B:nat->Z) kact tile n0 j l i :=
  let g:=l/4 in let tt:=l mod 4 in
  sg_part_b (j mod 3) (sg_b_raw s t B kact tile (n0+g) (8*(j/3)+tt+4*i)).
Definition sg_step_input s t A B kact tile m0 n0 j seed row col :=
  ptx_mma_input (sg_a_register s t A kact tile m0 j) (sg_b_register s t B kact tile n0 j) seed row col.
(** The chained instructions of one scalar output: row [row < 16] of the
    m-tile at [m0] and column [col < 8] of the n-tile at [n0]. *)
Inductive sg_native_chain (native:mma_tf32_dot->Z->Prop) s t A B kact tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| SgChainDone : forall seed,sg_native_chain native s t A B kact tile m0 n0 row col [] seed seed
| SgChainStep : forall j rest seed middle final,
    native (sg_step_input s t A B kact tile m0 n0 j seed row col) middle ->
    sg_native_chain native s t A B kact tile m0 n0 row col rest middle final ->
    sg_native_chain native s t A B kact tile m0 n0 row col (j::rest) seed final.

(** ** Guard
    Every staged raw A and B word with [k < kact], and its difference
    [w - hi w], is below [2^56]. *)
Definition sg_smallb (w:Z) := tc_smallb w && tc_smallb (gt_binary_word ComputeSubtract w (tf32_rna_word w)).
Definition sg_guardb s t (A B:nat->Z) kact tile :=
  forallb (fun rho=>forallb (fun k=>sg_smallb (A (gt_a_index s (gt_row_base s t tile+rho) k))) (seq 0 kact))
    (seq 0 (gt_bm t)) &&
  forallb (fun gam=>forallb (fun k=>sg_smallb (B (gt_b_index s (gt_row_base s t tile) k (gt_col_base s t tile+gam))))
    (seq 0 kact)) (seq 0 (gt_bn t)).

(** ** Publication *)
Definition sg_owned s t rows tile rho gam :=
  let r:=gt_row_base s t tile+rho in let c:=gt_col_base s t tile+gam in
  (gt_row0 s t tile<=?r) && (r<?rows) && (gt_col0 s t tile<=?c).
(** A block publishes every owned output of its tile; [value rho gam] is the
    word of local row [rho] and local column [gam]. *)
Definition sg_tile_outputs s t rows tile (value:nat->nat->Z) : list (nat*Z) :=
  flat_map (fun rho=>flat_map (fun gam=>
    if sg_owned s t rows tile rho gam
    then [((gt_row_base s t tile+rho)*gt_columns s+(gt_col_base s t tile+gam),value rho gam)] else [])
    (seq 0 (gt_bn t))) (seq 0 (gt_bm t)).
(** The values a block may publish for a tile. *)
Definition sg_tile_values native s t (A B:nat->Z) rows kact tile (value:nat->nat->Z) : Prop :=
  forall rho gam,rho<gt_bm t -> gam<gt_bn t -> sg_owned s t rows tile rho gam=true ->
    if sg_guardb s t A B kact tile then
      sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
        (seq 0 (sg_instructions kact)) 0%Z (value rho gam)
    else value rho gam=gt_chain s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam).

Record sg_state := {
  sg_progress:nat->nat;   (* tiles completed by block *)
  sg_log:list (nat*Z)      (* published outputs, latest first *)
}.
Definition sg_initial : sg_state := {|sg_progress:=fun _=>0;sg_log:=[]|}.
Definition sg_set_progress (progress:nat->nat) bid value := fun bid'=>if Nat.eqb bid' bid then value else progress bid'.
(** Physical action: block [bid] completes its next tile. *)
Inductive sg_step native s t (A B:nat->Z) rows kact grid : nat -> sg_state -> sg_state -> Prop :=
| SgStep : forall bid state value,
    bid<grid ->
    let tile:=tc_block_tile grid bid (sg_progress state bid) in
    tile<sg_tiles s t rows ->
    sg_tile_values native s t A B rows kact tile value ->
    sg_step native s t A B rows kact grid bid state
      {|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
        sg_log:=rev (sg_tile_outputs s t rows tile value)++sg_log state|}.
Inductive sg_run native s t (A B:nat->Z) rows kact grid : list nat -> sg_state -> sg_state -> Prop :=
| SgRunDone : forall state,sg_run native s t A B rows kact grid [] state state
| SgRunStep : forall action actions state middle final,
    sg_step native s t A B rows kact grid action state middle ->
    sg_run native s t A B rows kact grid actions middle final ->
    sg_run native s t A B rows kact grid (action::actions) state final.
(** Number of tiles assigned to block [bid]. *)
Definition sg_block_count s t rows grid bid :=
  if Nat.ltb bid (sg_tiles s t rows) then (sg_tiles s t rows-bid+grid-1)/grid else 0.
Definition sg_finished s t rows grid state :=
  forall bid,bid<grid -> sg_progress state bid=sg_block_count s t rows grid bid.
(** Final output words: the latest publication of an index, if any. *)
Fixpoint sg_log_word (log:list (nat*Z)) index : option Z := match log with
  | []=>None
  | (written,word)::older=>if Nat.eqb written index then Some word else sg_log_word older index end.
