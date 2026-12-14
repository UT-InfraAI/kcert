(** * Native machine for a split-TF32 (3xTF32) [wgmma] contraction on Hopper (#594, part of #560).
    The reference scalar IR is unchanged. This machine models the persistent
    kernel that emit/WgmmaTf32GemmPrinter.v prints for an ordered GEMM source
    with the split body ([GtSplitTf32], spec/machine/OrderedTileGemm.v):

      acc = +0; for k { acc = fma(hi a, hi b, fma(hi a, lo b, fma(lo a, hi b, acc))) }

    with [hi w = rna(w)] and [lo w = rna(w - hi w)] ([gt_split_hi],
    [gt_split_lo]). It reuses the TF32 [wgmma] machine of
    spec/machine/WgmmaTf32Contraction.v on an expanded instance:

    - the instance [wsp_shape s] has the rows, columns and instruction tile of
      [s] and three times its depth. Term [24*st + 8*p + k] of the expanded
      instance is part [p] of source term [8*st + k]: an instruction [j] of the
      chain is K step [j/3] and part [j mod 3], and part 0 takes [lo A, hi B],
      part 1 [hi A, lo B] and part 2 [hi A, hi B], the order of the source;
    - the expanded caller words ([wsp_a], [wsp_b]) are the raw word for a hi
      part and the FP32 difference [w - rna(w)] ([wsp_difference]) for a lo
      part. The TF32 machine stages [rna] of every caller word, so the staged
      operand of a hi part is [hi w] and that of a lo part is [lo w];
    - a block-uniform guard is the TF32 machine's guard on the expanded words:
      every raw word and every difference has magnitude bits below [tc_limit]
      and rounds to a zero or normal TF32 word ([wg_guardb (wsp_shape s)]).
      Then the [3*K/8] [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32]
      instructions of output [(m, n)] of the tile, over images staged at the
      plan's descriptors ([wg_staged] of the expanded instance), run in groups
      of 48 (accumulator promotion, #596): each group is a chain of the TF32
      machine from [+0] ([wg_native_chain]), and the output is the FP32 sum of
      the group results from [+0] in group order, each added by one FP32 FMA
      with [1.0] ([wsp_promoted]);
    - otherwise every output of the tile is the declared split source chain
      [wsp_source_value]: [K] split steps of three FP32 FMAs from [+0].

    [native] is the instruction relation of one scalar output; theorems that
    need its behavior take the device premise
    [wgmma_tf32_numerical_conformance params native] as a hypothesis, as for
    the TF32 machine. Staging, the in-register split, the fences, the
    [wgmma] groups, barriers, the vote and the output stores are printer
    details inside the external correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction.
Import ListNotations.
Open Scope nat_scope.

(** ** Accepted shapes
    The source depth is a multiple of 8 and at most [wsp_depth_limit] =
    10240 terms (3840 chained instructions, 30720 FMAs of the source chain;
    the split chain limits of #444). The limit is written [1280*8]: a [nat]
    literal above 5000 is abstracted. *)
Definition wsp_depth_limit : nat := 1280*8.
Definition wsp_shape_validb s :=
  wg_tile_n_validb (wg_tile_n s) && Nat.eqb (wg_depth s mod 8) 0 && Nat.ltb 0 (wg_depth s) &&
  Nat.leb (wg_depth s) wsp_depth_limit && Nat.ltb 0 (wg_rows s) && Nat.ltb 0 (wg_cols s).

(** ** The expanded instance *)
Definition wsp_shape s : wg_shape :=
  {|wg_rows:=wg_rows s;wg_cols:=wg_cols s;wg_depth:=3*wg_depth s;wg_tile_n:=wg_tile_n s|}.
Definition wsp_difference (w:Z) : Z := gt_binary_word ComputeSubtract w (tf32_rna_word w).
(** Expanded term [k3] of a row: K step [k3/24], part [(k3 mod 24)/8], source term [8*(k3/24) + k3 mod 8]. *)
Definition wsp_term (k3:nat) := 8*(k3/24)+k3 mod 8.
Definition wsp_part (k3:nat) := (k3 mod 24)/8.
Definition wsp_a s (a:nat->Z) (index:nat) : Z :=
  let row:=index/(3*wg_depth s) in let k3:=index mod (3*wg_depth s) in
  let w:=a (wg_index s row (wsp_term k3)) in if Nat.eqb (wsp_part k3) 0 then wsp_difference w else w.
Definition wsp_b s (b:nat->Z) (index:nat) : Z :=
  let col:=index/(3*wg_depth s) in let k3:=index mod (3*wg_depth s) in
  let w:=b (wg_index s col (wsp_term k3)) in if Nat.eqb (wsp_part k3) 1 then wsp_difference w else w.

(** ** Guard and declared split source chain *)
Definition wsp_guardb s (a b:nat->Z) tile := wg_guardb (wsp_shape s) (wsp_a s a) (wsp_b s b) tile.
Definition wsp_source_step s (a b:nat->Z) row col acc k :=
  gt_split_step (a (wg_index s row k)) (b (wg_index s col k)) acc.
Definition wsp_source_value s a b row col := fold_left (wsp_source_step s a b row col) (seq 0 (wg_depth s)) 0%Z.

(** ** Accumulator promotion
    The chained instructions of a guarded output are cut into groups of
    [wsp_group] = 48 instructions (8 chunks of 16 K positions, 6 instructions
    per chunk), the last group possibly shorter. Each group is a chain of the
    TF32 machine from [+0]; its result is folded into an FP32 accumulator,
    from [+0] in group order, by one FP32 FMA with [1.0] ([wsp_one]):
    [acc = fma(1.0, partial g, acc)], the FP32 addition [acc + partial g]. *)
Definition wsp_group : nat := 48.
Definition wsp_one : Z := 1065353216.
Definition wsp_groups s := (wg_steps (wsp_shape s)+wsp_group-1)/wsp_group.
Definition wsp_group_steps s g := seq (wsp_group*g) (Nat.min wsp_group (wg_steps (wsp_shape s)-wsp_group*g)).
Definition wsp_promoted (partial:nat->Z) groups :=
  fold_left (fun acc g=>fp32_fma_word wsp_one (partial g) acc) (seq 0 groups) 0%Z.

(** ** Publications *)
Definition wsp_tile_values native s plan a b tile image_a image_b (value:nat->nat->Z) : Prop :=
  forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) ->
    wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
    if wsp_guardb s a b tile then
      exists partial:nat->Z,
        (forall g,g<wsp_groups s ->
          wg_native_chain native plan tile image_a image_b (wg_d_row t i) (wg_d_col t i) (wsp_group_steps s g) 0%Z (partial g)) /\
        value t i=wsp_promoted partial (wsp_groups s)
    else value t i=wsp_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).
(** Physical action: the warpgroup of block [bid] completes its next tile,
    each of its instructions reading an image staged for the expanded instance. *)
Inductive wsp_step native s plan grid a b : nat -> wg_state -> wg_state -> Prop :=
| WspStep : forall bid state image_a image_b value,
    bid<grid ->
    let tile:=wg_block_tile grid bid (wg_progress state bid) in
    tile<wg_tiles s ->
    wg_staged (wsp_shape s) plan (wsp_a s a) (wsp_b s b) tile image_a image_b ->
    wsp_tile_values native s plan a b tile image_a image_b value ->
    wsp_step native s plan grid a b bid state
      {|wg_progress:=wg_set_progress (wg_progress state) bid (S (wg_progress state bid));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wsp_run native s plan grid a b : list nat -> wg_state -> wg_state -> Prop :=
| WspRunDone : forall state,wsp_run native s plan grid a b [] state state
| WspRunStep : forall action actions state middle final,
    wsp_step native s plan grid a b action state middle ->
    wsp_run native s plan grid a b actions middle final ->
    wsp_run native s plan grid a b (action::actions) state final.
