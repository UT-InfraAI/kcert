(** * Native machine for the single-pass TF32 tensor-core GEMM on the A100.
    The reference scalar IR is unchanged. This optional native machine models
    the persistent pipelined kernel printed by emit/Tf32MmaGemmPrinter.v for
    the ordered GEMM source with the single-TF32 body
    (spec/machine/OrderedTileGemm.v, arithmetic [GtTf32], #581):

      for r < rows { for c < N { acc = +0;
        for k < kact { acc = fma(rna a, rna b, acc) }; C[r*N+c] = acc } }

    with [a = A[ia(r,k)]], [b = B[ib(r,k,c)]] in the operand layout of the
    source and [rna] the declared [tf32-rna/v1] rounding.

    The tile structure is that of the split-TF32 machine (SplitTf32Gemm.v);
    its arithmetic-independent definitions (staged raw words, owned outputs,
    tile publication, the persistent schedule and the state) are reused here:

    - The output is split into [BM x BN] block tiles, numbered as in the
      ordered tiled GEMM; a tile that would cross the row or column capacity is
      staged from the shifted origin. Block [bid] of [grid] blocks runs the slots
      [bid, bid+grid, ...] of the [sg_tiles] scheduled tiles; slot [slot] is tile [tm_order_tile slot], the
      group-M order: groups of [tm_group_of] tile rows ([tm_group], or for the K slices of a split-K partials
      source at most the tile rows of one slice, #1340), the tile rows of a group varying fastest (a bijection,
      analyses/split_tf32/Tf32MmaGemmOrder.v).
    - A tile stages the raw words of its rows and columns for [k < kact] and
      [+0] from [kact] on; every word an instruction reads is [tf32_rna_word]
      of the staged word.
    - A block-uniform guard requires every staged word with [k < kact] to
      round to a word with magnitude bits below [tc_limit] (|rna w| < 2^56,
      not NaN). Then output
      [(rho, gam)] of the tile is the result of [ceil(kact/8)] chained
      [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] instructions from
      [+0]: instruction [st] takes the eight K positions [8*st .. 8*st+7], in
      the PTX fragment layout of Tf32MmaContraction.v for the m-tile
      [16*(rho/16)] and the n-tile [8*(gam/8)].
    - Otherwise every output of the tile is the declared source chain
      [gt_chain]: [kact] FP32 FMAs of the rounded words from [+0].
    - A tile publishes the outputs of rows [row0 <= r < rows] and columns
      [c >= col0].
    - A masked source (#1334: [GtMaskUpper], [GtMaskLower]) publishes [+0]
      at every owned output the mask discards; a zero tile
      ([gt_zero_tileb], OrderedTileGemm.v: every owned output discarded)
      publishes [+0] at every owned output without staging, instructions or
      guard ([tm_keepb]).

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [a100_mma_tf32_numerical_conformance native] as a hypothesis.
    The cp.async pipeline, shared-memory layout and swizzle, ldmatrix fragment
    loads, the in-register rounding, barriers, the block vote and the output
    stores are printer details inside the external correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
Import ListNotations.
Open Scope nat_scope.

(** ** Accepted shapes
    The source has the single-TF32 body, with no mask or a triangular mask (#1334). At most [tm_kact_limit]
    K positions: [kact] FMAs and [ceil(kact/8)] instructions. *)
Definition tm_kact_limit := 16384.
Definition tm_shape_validb s :=
  match gt_arith s with GtTf32=>true | _=>false end.
Definition tm_steps kact := (kact+7)/8.

(** Registers of instruction [st] for the m-tile at [m0] and the n-tile at
    [n0]: lane [l = 4*g + t], register [i]. *)
Definition tm_a_register s t (A:nat->Z) kact tile m0 st l i :=
  let g:=l/4 in let tt:=l mod 4 in
  tf32_rna_word (sg_a_raw s t A kact tile (m0+g+8*(i mod 2)) (8*st+tt+4*(i/2))).
Definition tm_b_register s t (B:nat->Z) kact tile n0 st l i :=
  let g:=l/4 in let tt:=l mod 4 in
  tf32_rna_word (sg_b_raw s t B kact tile (n0+g) (8*st+tt+4*i)).
Definition tm_step_input s t A B kact tile m0 n0 st seed row col :=
  ptx_mma_input (tm_a_register s t A kact tile m0 st) (tm_b_register s t B kact tile n0 st) seed row col.
(** The chained instructions of one scalar output: row [row < 16] of the
    m-tile at [m0] and column [col < 8] of the n-tile at [n0]. *)
Inductive tm_native_chain (native:mma_tf32_dot->Z->Prop) s t A B kact tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TmChainDone : forall seed,tm_native_chain native s t A B kact tile m0 n0 row col [] seed seed
| TmChainStep : forall st rest seed middle final,
    native (tm_step_input s t A B kact tile m0 n0 st seed row col) middle ->
    tm_native_chain native s t A B kact tile m0 n0 row col rest middle final ->
    tm_native_chain native s t A B kact tile m0 n0 row col (st::rest) seed final.

(** ** Guard
    Every staged A and B word with [k < kact] rounds to a TF32 word whose
    magnitude bits are below [tc_limit] (|rna w| < 2^56; a NaN fails) and that is
    zero or not subnormal ([tc_okb], #1116). The kernel tests the rounded words
    its instructions read. *)
Definition tm_guardb s t (A B:nat->Z) kact tile :=
  forallb (fun rho=>forallb (fun k=>tc_okb (tf32_rna_word (A (gt_a_index s (gt_row_base s t tile+rho) k)))) (seq 0 kact))
    (seq 0 (gt_bm t)) &&
  forallb (fun gam=>forallb (fun k=>tc_okb (tf32_rna_word (B (gt_b_index s (gt_row_base s t tile) k (gt_col_base s t tile+gam)))))
    (seq 0 kact)) (seq 0 (gt_bn t)).

(** ** Tile order
    Slot [slot] of [tr] tile rows by [tn] tile columns, in groups of [G = tm_group] tile rows: group
    [slot / (G*tn)] covers the tile rows [first = G*group ..] ([size = min (tr-first) G] of them); inside it
    the slot runs down the column [(slot mod (G*tn)) / size] at row [first + (slot mod (G*tn)) mod size].
    [tm_order_slot_of] is the inverse. *)
Definition tm_group := 8.
Definition tm_order_tile_of tr tn slot :=
  let span:=tm_group*tn in let first:=slot/span*tm_group in let size:=Nat.min (tr-first) tm_group in
  (first+slot mod span mod size)*tn+slot mod span/size.
Definition tm_order_slot_of tr tn tile :=
  let r:=tile/tn in let c:=tile mod tn in let first:=r/tm_group*tm_group in
  let size:=Nat.min (tr-first) tm_group in first*tn+c*size+(r-first).
(** The same order over groups of [G] tile rows; [tm_order_tile_in tm_group] is [tm_order_tile_of]. *)
Definition tm_order_tile_in G tr tn slot :=
  let span:=G*tn in let first:=slot/span*G in let size:=Nat.min (tr-first) G in
  (first+slot mod span mod size)*tn+slot mod span/size.
Definition tm_order_slot_in G tr tn tile :=
  let r:=tile/tn in let c:=tile mod tn in let first:=r/G*G in
  let size:=Nat.min (tr-first) G in first*tn+c*size+(r-first).
(** The group of a shape (#1340). The batches of a row-major batched A that start inside one A row
    ([0 < SA < P]) are the K slices of a split-K partials source (row [q*RB + i] reads [A[q*SA + i*P + k]]);
    its group is at most the [gt_batch_tiles] tile rows of one slice, so that a group never spans two slices:
    the slices run one after the other (slice-major), and with one tile row per slice the slot order is the
    tile order, the [S] slices of a column tile [tn] slots apart rather than on neighbouring blocks. Every other
    shape groups [tm_group] tile rows. *)
Definition tm_k_slicesb s :=
  let o:=gt_operands s in
  gt_a_batched o && negb (gt_a_transposed o) && negb (Nat.eqb (gt_batch_rows o) 0) &&
  Nat.ltb 0 (gt_a_batch_stride o) && Nat.ltb (gt_a_batch_stride o) (gt_pitch s).
Definition tm_group_of s t := if tm_k_slicesb s then Nat.max 1 (Nat.min tm_group (gt_batch_tiles s t)) else tm_group.
Definition tm_order_tile s t rows slot := tm_order_tile_in (tm_group_of s t) (sg_sched_rows s t rows) (gt_tiles_n s t) slot.
Definition tm_order_slot s t rows tile := tm_order_slot_in (tm_group_of s t) (sg_sched_rows s t rows) (gt_tiles_n s t) tile.

(** ** Masked outputs (#1334)
    Local output [(rho, gam)] of a tile is computed exactly when the tile is not a zero tile and the mask keeps
    its output [(row_base+rho, col_base+gam)]; every other owned output publishes [+0]. Without a mask every
    output is computed. *)
Definition tm_keepb s t tile rho gam :=
  negb (gt_zero_tileb s t tile) && gt_keepb (gt_mask s) (gt_row_base s t tile+rho) (gt_col_base s t tile+gam).

(** The values a block may publish for a tile. *)
Definition tm_tile_values native s t (A B:nat->Z) rows kact tile (value:nat->nat->Z) : Prop :=
  forall rho gam,rho<gt_bm t -> gam<gt_bn t -> sg_owned s t rows tile rho gam=true ->
    if tm_keepb s t tile rho gam then
      if tm_guardb s t A B kact tile then
        tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
          (seq 0 (tm_steps kact)) 0%Z (value rho gam)
      else value rho gam=gt_chain s A B kact (gt_row_base s t tile+rho) (gt_col_base s t tile+gam)
    else value rho gam=0%Z.

(** Physical action: block [bid] completes the tile of its next slot (states as in SplitTf32Gemm.v). *)
Inductive tm_step native s t (A B:nat->Z) rows kact grid : nat -> sg_state -> sg_state -> Prop :=
| TmStep : forall bid state value,
    bid<grid ->
    let slot:=tc_block_tile grid bid (sg_progress state bid) in
    let tile:=tm_order_tile s t rows slot in
    slot<sg_tiles s t rows ->
    tm_tile_values native s t A B rows kact tile value ->
    tm_step native s t A B rows kact grid bid state
      {|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
        sg_log:=rev (sg_tile_outputs s t rows tile value)++sg_log state|}.
Inductive tm_run native s t (A B:nat->Z) rows kact grid : list nat -> sg_state -> sg_state -> Prop :=
| TmRunDone : forall state,tm_run native s t A B rows kact grid [] state state
| TmRunStep : forall action actions state middle final,
    tm_step native s t A B rows kact grid action state middle ->
    tm_run native s t A B rows kact grid actions middle final ->
    tm_run native s t A B rows kact grid (action::actions) state final.
