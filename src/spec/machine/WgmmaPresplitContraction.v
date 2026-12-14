(** * The pre-split TF32 [wgmma] GEMM machine (#798, part B3; part of #594 and #598).
    The pre-split kernel (emit/WgmmaPresplitGemmPrinter.v) runs the TF32
    [wgmma] machine of the expanded instance
    (spec/machine/WgmmaExpandedTf32Contraction.v) on the words it loads from
    the hi and lo planes of the caller's workspaces, with the paired
    warpgroup tile order of spec/machine/WgmmaWideContraction.v.

    It does not round. Its TMA boxes copy the workspace words straight into
    the operand stages, so a staged image is the image the TF32 machine stages
    ([rna] of each word) only when every word is a TF32 fixed point. The
    kernel checks this at run time: each consumer thread folds, over its share
    of every staged chunk, whether each word has its 13 low fraction bits zero
    ([wpm_fixedb]) and satisfies the TF32 machine guard, and at the end of a
    tile each unit votes on its A half and the whole B tile. So the fast-path
    guard of a tile is strengthened ([wpm_guardb]):
    - a block-uniform condition [fast] of the instance (for the kernel: the
      K start of every box is a multiple of 4 words, analyses/wgmma/WgmmaPresplitPlan.v);
    - the guard of the expanded machine ([wx_guardb]);
    - every expanded word of the tile's active rows and columns is a TF32
      fixed point ([wpm_fixed_tileb]).
    When the guard holds the tile's register values are the promoted native
    chains of the expanded machine; otherwise they are the declared source
    chain of the expanded instance ([wx_source_value]), which the kernel's
    scalar fallback computes over the workspace words.

    The machine is stated for any expanded words [xa], [xb]; the pre-split
    kernel is the instance at [wps_xa], [wps_xb] of
    spec/machine/PresplitTf32Gemm.v. The output relation is
    analyses/numerics/WgmmaPresplitNumerics.v ([wps_run_related]).

    Outside the model, as printer details inside the external correspondence
    boundary: the producer warpgroup, the TMA copies (with the 128-byte
    swizzle and out-of-bounds zero fill), the full and empty mbarriers of the
    stage ring and their phases, register reallocation ([setmaxnreg]), the
    fixed-point and guard fold, the votes and named barriers, and the number
    of [wgmma] groups in flight. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction WgmmaTf32Contraction WgmmaSplitTf32Contraction
  WgmmaExpandedTf32Contraction WgmmaWideContraction.
Import ListNotations.
Open Scope nat_scope.

(** ** The strengthened guard *)
(** A TF32 fixed point: the 13 low fraction bits are zero. *)
Definition wpm_fixedb (raw:Z) : bool := Z.eqb (Z.land raw tf32_low_bits) 0.
(** Every expanded word of the tile's active rows and columns, of every part and term, is a fixed point. *)
Definition wpm_fixed_tileb s (xa xb:nat->nat->nat->Z) tile :=
  forallb (fun m=>if Nat.ltb (wg_tile_row s tile+m) (wg_rows s) then
      forallb (fun k=>forallb (fun p=>wpm_fixedb (xa p (wg_tile_row s tile+m) k)) (seq 0 3)) (seq 0 (wg_depth s)) else true)
    (seq 0 64) &&
  forallb (fun n=>if Nat.ltb (wg_tile_col s tile+n) (wg_cols s) then
      forallb (fun k=>forallb (fun p=>wpm_fixedb (xb p (wg_tile_col s tile+n) k)) (seq 0 3)) (seq 0 (wg_depth s)) else true)
    (seq 0 (wg_tile_n s)).
Definition wpm_guardb (fast:bool) s xa xb tile := fast && wx_guardb s xa xb tile && wpm_fixed_tileb s xa xb tile.

(** ** Publications *)
Definition wpm_tile_values native (fast:bool) s plan xa xb tile image_a image_b (value:nat->nat->Z) : Prop :=
  forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) ->
    wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
    if wpm_guardb fast s xa xb tile then
      exists partial:nat->Z,
        (forall g,g<wsp_groups s ->
          wg_native_chain native plan tile image_a image_b (wg_d_row t i) (wg_d_col t i) (wsp_group_steps s g) 0%Z (partial g)) /\
        value t i=wsp_promoted partial (wsp_groups s)
    else value t i=wx_source_value s xa xb (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).

(** Physical action: unit [unit] (consumer warpgroup [unit mod 2] of block
    [unit/2]) completes its next tile, its instructions reading images staged
    for the expanded instance. *)
Inductive wpm_step native fast s plan grid xa xb : nat -> wg_state -> wg_state -> Prop :=
| WpmStep : forall unit state image_a image_b value,
    unit<ww_units grid ->
    let tile:=ww_unit_tile s grid unit (wg_progress state unit) in
    ww_block_tile grid unit (wg_progress state unit)<ww_block_tiles s ->
    tile<wg_tiles s ->
    wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile image_a image_b ->
    wpm_tile_values native fast s plan xa xb tile image_a image_b value ->
    wpm_step native fast s plan grid xa xb unit state
      {|wg_progress:=wg_set_progress (wg_progress state) unit (S (wg_progress state unit));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wpm_run native fast s plan grid xa xb : list nat -> wg_state -> wg_state -> Prop :=
| WpmRunDone : forall state,wpm_run native fast s plan grid xa xb [] state state
| WpmRunStep : forall action actions state middle final,
    wpm_step native fast s plan grid xa xb action state middle ->
    wpm_run native fast s plan grid xa xb actions middle final ->
    wpm_run native fast s plan grid xa xb (action::actions) state final.

(** ** Batched runs (L1 #3)
    A batched pre-split kernel stages, for each tile, the B words of the batch
    of the tile's rows (spec/machine/PresplitTf32Gemm.v [gps_b_at]). Its B
    words are a family [xb] indexed by the output row: a step of a unit is a
    step of the machine above at the B words [xb (wg_tile_row s tile)] of the
    unit's next tile. A run at a constant family is a run of the machine
    above (analyses/numerics/WgmmaPresplitNumerics.v [wpm_brun_constant]). *)
Inductive wpm_brun native fast s plan grid xa (xb:nat->nat->nat->nat->Z) : list nat -> wg_state -> wg_state -> Prop :=
| WpmBRunDone : forall state,wpm_brun native fast s plan grid xa xb [] state state
| WpmBRunStep : forall unit xbt actions state middle final,
    xbt=xb (wg_tile_row s (ww_unit_tile s grid unit (wg_progress state unit))) ->
    wpm_step native fast s plan grid xa xbt unit state middle ->
    wpm_brun native fast s plan grid xa xb actions middle final ->
    wpm_brun native fast s plan grid xa xb (unit::actions) state final.
