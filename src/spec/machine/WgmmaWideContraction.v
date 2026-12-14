(** * Paired-warpgroup tile order of the TF32 [wgmma] machines (#598, part of #594 and #560).
    The machines of WgmmaTf32Contraction.v and WgmmaSplitTf32Contraction.v
    give block [bid] of [G] blocks the tiles [bid, bid+G, ...] of [64] rows,
    each computed by one warpgroup. A block of the wide kernel has two
    consumer warpgroups. They compute the two [64]-row halves of one block
    tile of [128] rows by [NT] columns, and share its B operand.

    The machine models the consumer warpgroups as units: unit [u] is
    warpgroup [u mod 2] of block [u/2], with [2*G] units for [G] blocks. At
    its [count]-th tile, block [u/2] owns the block tile
    [bt = u/2 + count*G] in row-major order over (row pairs, column tiles).
    Unit [u] then computes the [64 x NT] machine tile of row tile
    [2*(bt / col_tiles) + u mod 2] and column tile [bt mod col_tiles].
    When the row tiles are odd, the second unit has no tile in the last row
    pair and takes no step there.

    Everything else is the machine of each instruction kind, unchanged: the
    staged image of a tile ([wg_staged]), its register values ([wg_tile_values],
    or [wsp_tile_values] for the split instance with accumulator promotion,
    and [wx_tile_values] for an expanded instance at any expanded words, #798),
    its guard, and its publications ([wg_tile_outputs]). The guard is per
    machine tile, so each unit decides between its native chain and the
    source chain on its own.

    Outside the model, as printer details inside the external correspondence
    boundary: the producer warpgroup, the TMA copies and the rounding pass
    that writes each staged image, the full and empty mbarriers of the
    stage ring and their phases, register reallocation ([setmaxnreg]), named
    barriers, and the number of [wgmma] groups in flight. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction WgmmaTf32Contraction WgmmaSplitTf32Contraction
  WgmmaExpandedTf32Contraction.
Import ListNotations.
Open Scope nat_scope.

(** ** The tile order *)
Definition ww_units grid := 2*grid.
Definition ww_row_pairs s := (wg_row_tiles s+1)/2.
Definition ww_block_tiles s := ww_row_pairs s*wg_col_tiles s.
Definition ww_block_tile grid unit count := unit/2+count*grid.
Definition ww_unit_tile s grid unit count :=
  let bt:=ww_block_tile grid unit count in
  (2*(bt/wg_col_tiles s)+unit mod 2)*wg_col_tiles s+bt mod wg_col_tiles s.

(** ** Single TF32: the unit completes its next tile *)
Inductive ww_step native s plan grid a b : nat -> wg_state -> wg_state -> Prop :=
| WwStep : forall unit state image_a image_b value,
    unit<ww_units grid ->
    let tile:=ww_unit_tile s grid unit (wg_progress state unit) in
    ww_block_tile grid unit (wg_progress state unit)<ww_block_tiles s ->
    tile<wg_tiles s ->
    wg_staged s plan a b tile image_a image_b ->
    wg_tile_values native s plan a b tile image_a image_b value ->
    ww_step native s plan grid a b unit state
      {|wg_progress:=wg_set_progress (wg_progress state) unit (S (wg_progress state unit));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive ww_run native s plan grid a b : list nat -> wg_state -> wg_state -> Prop :=
| WwRunDone : forall state,ww_run native s plan grid a b [] state state
| WwRunStep : forall action actions state middle final,
    ww_step native s plan grid a b action state middle ->
    ww_run native s plan grid a b actions middle final ->
    ww_run native s plan grid a b (action::actions) state final.

(** ** Split TF32 with accumulator promotion: the expanded instance *)
Inductive wws_step native s plan grid a b : nat -> wg_state -> wg_state -> Prop :=
| WwsStep : forall unit state image_a image_b value,
    unit<ww_units grid ->
    let tile:=ww_unit_tile s grid unit (wg_progress state unit) in
    ww_block_tile grid unit (wg_progress state unit)<ww_block_tiles s ->
    tile<wg_tiles s ->
    wg_staged (wsp_shape s) plan (wsp_a s a) (wsp_b s b) tile image_a image_b ->
    wsp_tile_values native s plan a b tile image_a image_b value ->
    wws_step native s plan grid a b unit state
      {|wg_progress:=wg_set_progress (wg_progress state) unit (S (wg_progress state unit));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wws_run native s plan grid a b : list nat -> wg_state -> wg_state -> Prop :=
| WwsRunDone : forall state,wws_run native s plan grid a b [] state state
| WwsRunStep : forall action actions state middle final,
    wws_step native s plan grid a b action state middle ->
    wws_run native s plan grid a b actions middle final ->
    wws_run native s plan grid a b (action::actions) state final.

(** ** Expanded instances with accumulator promotion (#798)
    The unit completes its next tile on the expanded-instance machine of
    spec/machine/WgmmaExpandedTf32Contraction.v, for any expanded words
    [xa], [xb]. The split machine above is this machine at the split words
    [wsp_xa], [wsp_xb] (analyses/wgmma/WgmmaWidePlan.v, [wws_run_expanded]). *)
Inductive wxw_step native s plan grid xa xb : nat -> wg_state -> wg_state -> Prop :=
| WxwStep : forall unit state image_a image_b value,
    unit<ww_units grid ->
    let tile:=ww_unit_tile s grid unit (wg_progress state unit) in
    ww_block_tile grid unit (wg_progress state unit)<ww_block_tiles s ->
    tile<wg_tiles s ->
    wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile image_a image_b ->
    wx_tile_values native s plan xa xb tile image_a image_b value ->
    wxw_step native s plan grid xa xb unit state
      {|wg_progress:=wg_set_progress (wg_progress state) unit (S (wg_progress state unit));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wxw_run native s plan grid xa xb : list nat -> wg_state -> wg_state -> Prop :=
| WxwRunDone : forall state,wxw_run native s plan grid xa xb [] state state
| WxwRunStep : forall action actions state middle final,
    wxw_step native s plan grid xa xb action state middle ->
    wxw_run native s plan grid xa xb actions middle final ->
    wxw_run native s plan grid xa xb (action::actions) state final.
