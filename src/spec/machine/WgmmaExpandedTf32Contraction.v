(** * The TF32 [wgmma] machine on an expanded instance of three parts per K step (#798, part of #594 and #560).
    The split-TF32 [wgmma] kernels (spec/machine/WgmmaSplitTf32Contraction.v,
    spec/machine/WgmmaWideContraction.v) run the TF32 [wgmma] machine of
    spec/machine/WgmmaTf32Contraction.v on an expanded instance whose caller
    words are, for each source term and part, one A word and one B word. This
    file states that machine for any such words, so that every kernel of this
    form is an instance of one machine:

    - the split kernel (#594) computes its expanded words from the caller
      words: the raw word, or its FP32 difference [w - rna(w)];
    - the pre-split kernel of #798 loads them from the hi and lo planes of a
      caller workspace.

    The instance:
    - [wsp_shape s] has the rows, columns and instruction tile of [s] and
      three times its depth. Term [24*st + 8*p + k] of the expanded instance is
      part [p] of source term [8*st + k] ([wsp_term], [wsp_part]): an
      instruction [j] of the chain is K step [j/3] and part [j mod 3];
    - the expanded words are given per part, row (resp. column) and source term
      ([xa p row k], [xb p col k]); [wx_a] and [wx_b] lay them out as the
      caller words of the expanded instance. The TF32 machine stages [rna] of
      every caller word, so the staged operands of part [p] of term [k] are
      [rna (xa p row k)] and [rna (xb p col k)];
    - a block-uniform guard is the TF32 machine's guard on the expanded words
      ([wx_guardb]: every expanded word has magnitude bits below [tc_limit] and
      rounds to a zero or normal TF32 word). Then the [3*K/8]
      [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32] instructions of
      output [(m, n)] of the tile, over images staged at the plan's descriptors
      ([wg_staged] of the expanded instance), run in groups of 48 (accumulator
      promotion, #596): each group is a chain of the TF32 machine from [+0]
      ([wg_native_chain]), and the output is the FP32 sum of the group results
      from [+0] in group order, each added by one FP32 FMA with [1.0]
      ([wsp_promoted]);
    - otherwise every output of the tile is the declared source chain
      [wx_source_value]: [K] steps from [+0], each three FP32 FMAs over the
      rounded expanded words of parts 0, 1 and 2 in that order:
      [acc = fma(rna xa2, rna xb2, fma(rna xa1, rna xb1, fma(rna xa0, rna xb0, acc)))].

    [native] is the instruction relation of one scalar output; theorems that
    need its behavior take the device premise
    [wgmma_tf32_numerical_conformance params native] as a hypothesis, as for
    the TF32 machine. Staging, any in-register arithmetic that forms the
    expanded words, the fences, the [wgmma] groups, barriers, the vote and the
    output stores are printer details inside the external correspondence
    boundary.

    The layout of the expanded instance and the promotion schedule are those of
    spec/machine/WgmmaSplitTf32Contraction.v ([wsp_shape], [wsp_term],
    [wsp_part], [wsp_group], [wsp_groups], [wsp_group_steps], [wsp_promoted]),
    which this file reuses. The split machine of that file is this machine at
    the split words [wsp_xa], [wsp_xb] below (the raw word, or its FP32
    difference for the A word of part 0 and the B word of part 1): its caller
    words, guard, source chain and register values are those of this machine
    at these words by definition, and its runs are runs of this machine
    (analyses/wgmma/WgmmaSplitOutput.v: [wsp_a_expanded], ...,
    [wsp_run_expanded]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction.
Import ListNotations.
Open Scope nat_scope.

(** ** The expanded words
    The layout of the expanded instance is that of the split machine:
    [wsp_shape], [wsp_term], [wsp_part]. *)
(** The caller words of the expanded instance, from the expanded words of
    each part ([xa p row k], [xb p col k] for part [p] of source term [k]). *)
Definition wx_a s (xa:nat->nat->nat->Z) (index:nat) : Z :=
  let row:=index/(3*wg_depth s) in let k3:=index mod (3*wg_depth s) in xa (wsp_part k3) row (wsp_term k3).
Definition wx_b s (xb:nat->nat->nat->Z) (index:nat) : Z :=
  let col:=index/(3*wg_depth s) in let k3:=index mod (3*wg_depth s) in xb (wsp_part k3) col (wsp_term k3).

(** ** Guard and declared source chain *)
Definition wx_guardb s (xa xb:nat->nat->nat->Z) tile := wg_guardb (wsp_shape s) (wx_a s xa) (wx_b s xb) tile.
(** One source step: parts 0, 1 and 2, each one FP32 FMA of the rounded expanded words. *)
Definition wx_source_step (xa xb:nat->nat->nat->Z) row col acc k :=
  gt_fma_word (tf32_rna_word (xa 2 row k)) (tf32_rna_word (xb 2 col k))
    (gt_fma_word (tf32_rna_word (xa 1 row k)) (tf32_rna_word (xb 1 col k))
      (gt_fma_word (tf32_rna_word (xa 0 row k)) (tf32_rna_word (xb 0 col k)) acc)).
Definition wx_source_value s xa xb row col := fold_left (wx_source_step xa xb row col) (seq 0 (wg_depth s)) 0%Z.

(** ** Accumulator promotion
    As for the split machine: groups of [wsp_group] = 48 chained instructions
    ([wsp_groups], [wsp_group_steps]), each a chain of the TF32 machine from
    [+0], folded from [+0] in group order by [fma(1.0, partial g, acc)]
    ([wsp_promoted]). *)

(** ** Publications *)
Definition wx_tile_values native s plan xa xb tile image_a image_b (value:nat->nat->Z) : Prop :=
  forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) ->
    wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
    if wx_guardb s xa xb tile then
      exists partial:nat->Z,
        (forall g,g<wsp_groups s ->
          wg_native_chain native plan tile image_a image_b (wg_d_row t i) (wg_d_col t i) (wsp_group_steps s g) 0%Z (partial g)) /\
        value t i=wsp_promoted partial (wsp_groups s)
    else value t i=wx_source_value s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).
(** Physical action: the warpgroup of block [bid] completes its next tile,
    each of its instructions reading an image staged for the expanded instance. *)
Inductive wx_step native s plan grid xa xb : nat -> wg_state -> wg_state -> Prop :=
| WxStep : forall bid state image_a image_b value,
    bid<grid ->
    let tile:=wg_block_tile grid bid (wg_progress state bid) in
    tile<wg_tiles s ->
    wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile image_a image_b ->
    wx_tile_values native s plan xa xb tile image_a image_b value ->
    wx_step native s plan grid xa xb bid state
      {|wg_progress:=wg_set_progress (wg_progress state) bid (S (wg_progress state bid));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wx_run native s plan grid xa xb : list nat -> wg_state -> wg_state -> Prop :=
| WxRunDone : forall state,wx_run native s plan grid xa xb [] state state
| WxRunStep : forall action actions state middle final,
    wx_step native s plan grid xa xb action state middle ->
    wx_run native s plan grid xa xb actions middle final ->
    wx_run native s plan grid xa xb (action::actions) state final.

(** ** The split words
    Part [p] of source term [k] of the split kernel (#594): the raw words of
    the term, except the A word of part 0 and the B word of part 1, which are
    their FP32 differences [w - rna(w)] ([wsp_difference]). *)
Definition wsp_xa s (a:nat->Z) (p row k:nat) : Z :=
  let w:=a (wg_index s row k) in if Nat.eqb p 0 then wsp_difference w else w.
Definition wsp_xb s (b:nat->Z) (p col k:nat) : Z :=
  let w:=b (wg_index s col k) in if Nat.eqb p 1 then wsp_difference w else w.
