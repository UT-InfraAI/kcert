(** * The direct TF32 [wgmma] convolution machine on Hopper (study/compiler_requests/h100-wgmma-conv).
    The reference scalar IR is unchanged. This machine models the persistent
    implicit-GEMM convolution kernel of the [h100@v0] mixed pipeline
    [rounded NHWC input -> rounded KRSC weight -> wgmma conv]: its source is
    the generalized TF32 convolution template of spec/machine/Tf32ConvContraction.v
    (one declared chain [tg_source_chain] per output), its instruction is
    [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32] with N the output
    channel count, and both multiplicands are in shared memory (the SS form).

    - A block tile is [128] output pixels by all [OC] channels. In a
      rectangular geometry ([wc_linear = false]) it is a [TW x TH] rectangle
      of one batch ([TW*TH = 128], [wc_geometry]) whose slot [n < 128] is
      output row [oh0 + n/TW] and column [ow0 + n mod TW]. In a linear
      geometry (the im2col form, [wc_linear = true]) slot [n] of tile [t] is
      the output position [P = 128*t + n] of the flattened (batch, row,
      column) order: batch [P / OP], row [(P mod OP) / OW], column
      [P mod OW] ([OP] the output plane); a tile may cross output rows and
      batches, and a slot of a batch at or past [ceil(rows/OC)] is never
      published. Block [bid] of
      [grid] runs the block tiles [bid, bid+grid, ...]; its two consumer
      warpgroups (the units [2*bid] and [2*bid+1]) compute the [64]-slot
      halves of each. Slots outside the output are inactive: they are staged
      and computed but never published.
    - A unit is a [64 x OC] TF32 [wgmma] GEMM instance ([wc_unit_shape]) of
      depth [D = 8*ceil(K/8)]: row [m] is the slot [64*half + m] of the tile,
      column [oc] the output channel, and term [k] the source term of the
      template, in source order. Its A word at [(m, k)] is the input word the
      slot's window reads at term [k] ([wc_virtual_raw]), [+0] when the term
      is outside the input or [k >= K]; its B word at [(oc, k)] is the weight
      word of channel [oc] at term [k], [+0] for [k >= K]. An active slot
      reads exactly the words of its source chain; an inactive slot reads its
      window as if the output extended past the edge, the word a TMA box of
      the tile places for it.
    - Instruction [st] of a unit reads A and B from a shared-memory image
      through the descriptors the plan gives for its unit tile [2*t + half]
      and step [st], with the address map of spec/machine/WgmmaTf32Contraction.v
      ([wg_staged] of the unit instance). Every operand is rounded with
      [tf32_rna_word] (tf32-rna/v1).
    - A unit-uniform guard ([wc_guardb]) is the TF32 [wgmma] machine guard
      of the unit instance (every raw A word of its 64 slots and every raw
      weight word has magnitude bits below [tc_limit] and rounds to a zero or
      normal TF32 word), and every such word is a TF32 fixed point. Then every published output of the unit is the result
      of [ceil(K/8)] chained instructions from [+0]; otherwise it is the
      declared source chain [tg_source_chain] (the FP32 FMAs of the inside
      terms from [+0] in source order).

    The source's term order of the NHWC form is [(kh, kw, ic)]
    (bench/problems/kernelbench_conv_standard/nhwc.py), so the kernel's K
    loop over taps and channel chunks issues the instructions in source term
    order. The machine does not need that: the native chain and the source
    chain meet at the exact ideal of the products, which is
    order-independent (analyses/numerics/WgmmaConvNumerics.v).

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [wgmma_tf32_numerical_conformance params native] as a hypothesis.

    Outside the model, as printer details inside the external correspondence
    boundary (as for the pre-split GEMM, spec/machine/WgmmaPresplitContraction.v):
    the producer warpgroup, the TMA copies of the rounded workspaces (the
    out-of-bounds zero fill gives the padding and the edges), the mbarriers
    and their phases, register reallocation ([setmaxnreg]), the fixed-point
    and guard fold over the staged words, the votes and named barriers, the
    number of [wgmma] groups in flight and the output stores. The machine
    only requires that each instruction reads an image that holds the staged
    operands at the addresses of its descriptors. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction.
Import ListNotations.
Open Scope nat_scope.

(** ** Block tiles and slots *)
Record wc_geometry := {wc_tw:nat; wc_th:nat; wc_linear:bool}.
Definition wc_geometry_validb g := Nat.ltb 0 (wc_tw g) && Nat.eqb (wc_tw g*wc_th g) 128.
Definition wc_col_tiles s g := (tg_out_w s+wc_tw g-1)/wc_tw g.
Definition wc_row_tiles s g := (tg_out_h s+wc_th g-1)/wc_th g.
Definition wc_tiles_per_batch s g := wc_row_tiles s g*wc_col_tiles s g.
(** The block tiles of the active batches ([rows = batches*OC] active output rows, [tg_active_batches]): whole
    rectangles per batch, or [ceil(batches*OP/128)] linear tiles. *)
Definition wc_tiles s g rows :=
  if wc_linear g then (tg_active_batches s rows*tg_out_plane s+127)/128
  else tg_active_batches s rows*wc_tiles_per_batch s g.
Definition wc_tile_batch s g t := t/wc_tiles_per_batch s g.
Definition wc_tile_oh0 s g t := ((t mod wc_tiles_per_batch s g)/wc_col_tiles s g)*wc_th g.
Definition wc_tile_ow0 s g t := ((t mod wc_tiles_per_batch s g) mod wc_col_tiles s g)*wc_tw g.
(** The flattened output position of a slot of a linear tile. *)
Definition wc_slot_pixel t n := 128*t+n.
Definition wc_slot_batch s g t n := if wc_linear g then wc_slot_pixel t n/tg_out_plane s else wc_tile_batch s g t.
Definition wc_slot_oh s g t n :=
  if wc_linear g then (wc_slot_pixel t n mod tg_out_plane s)/tg_out_w s else wc_tile_oh0 s g t+n/wc_tw g.
Definition wc_slot_ow s g t n :=
  if wc_linear g then wc_slot_pixel t n mod tg_out_w s else wc_tile_ow0 s g t+n mod wc_tw g.
Definition wc_slot_activeb s g t n := Nat.ltb (wc_slot_oh s g t n) (tg_out_h s) && Nat.ltb (wc_slot_ow s g t n) (tg_out_w s).
(** The output position of a slot (a 2D convolution: one depth plane). *)
Definition wc_slot_position s g t n := wc_slot_oh s g t n*tg_out_w s+wc_slot_ow s g t n.

(** ** The window a slot reads
    Output row [oh] and column [ow] (of depth plane 0) and term [k] give the
    padded coordinates [(kd*DD, oh*SH + kh*DH, ow*SW + kw*DW)] of
    [tg_spread_*]. The word is the input word there when every axis is inside,
    else [+0]. *)
Definition wc_spread_d s k := tg_term_kd s k*tg_dilation_d s.
Definition wc_spread_h s oh k := oh*tg_stride_h s+tg_term_kh s k*tg_dilation_h s.
Definition wc_spread_w s ow k := ow*tg_stride_w s+tg_term_kw s k*tg_dilation_w s.
Definition wc_insideb s oh ow k :=
  tg_axis_inb (tg_pad_d s) (tg_depth s) (wc_spread_d s k) && tg_axis_inb (tg_pad_h s) (tg_height s) (wc_spread_h s oh k) &&
  tg_axis_inb (tg_pad_w s) (tg_width s) (wc_spread_w s ow k).
Definition wc_virtual_raw s (x:nat->Z) b oh ow k : Z :=
  if Nat.ltb k (tg_terms s) && wc_insideb s oh ow k then
    x (tg_input_at s b (tg_term_channel s k) (wc_spread_d s k) (wc_spread_h s oh k) (wc_spread_w s ow k))
  else 0%Z.

(** ** The [wgmma] instance of a unit *)
Definition wc_depth s := 8*tg_steps s.
Definition wc_unit_shape s : wg_shape :=
  {|wg_rows:=64;wg_cols:=tg_out_channels s;wg_depth:=wc_depth s;wg_tile_n:=tg_out_channels s|}.
(** A slot is live when its batch is active ([tg_active_batches s rows]); every slot of a rectangular tile is (its
    tile lies in one active batch). A linear tile may run into the next batch, whose input words the caller has not
    written at a partial activity: the A words of its dead slots are [+0], so that neither the guard nor any
    published word depends on them, and the kernel stages them but folds [+0] in their place into its guard. *)
Definition wc_slot_liveb s g rows t n :=
  negb (wc_linear g) || Nat.ltb (wc_slot_batch s g t n) (tg_active_batches s rows).
(** A words of half [half] of block tile [t] at [wg_index m k = m*D + k]. *)
Definition wc_unit_a s g rows (x:nat->Z) t half (index:nat) : Z :=
  let m:=index/wc_depth s in let k:=index mod wc_depth s in
  if wc_slot_liveb s g rows t (64*half+m) then
    wc_virtual_raw s x (wc_slot_batch s g t (64*half+m)) (wc_slot_oh s g t (64*half+m)) (wc_slot_ow s g t (64*half+m)) k
  else 0%Z.
(** B words at [wg_index oc k = oc*D + k]. *)
Definition wc_unit_b s (w:nat->Z) (index:nat) : Z :=
  let oc:=index/wc_depth s in let k:=index mod wc_depth s in
  if Nat.ltb k (tg_terms s) then w (tg_weight_index s oc k) else 0%Z.
(** A plan gives the descriptors of every unit tile [2*t + half] and step; the unit
    instance has one tile, tile 0. *)
Definition wc_unit_tile t half := 2*t+half.
Definition wc_unit_plan (plan:wg_plan) ut : wg_plan :=
  {|wg_plan_a:=fun _ st=>wg_plan_a plan ut st;wg_plan_b:=fun _ st=>wg_plan_b plan ut st|}.
Definition wc_staged s g rows plan w x t half image_a image_b : Prop :=
  wg_staged (wc_unit_shape s) (wc_unit_plan plan (wc_unit_tile t half)) (wc_unit_a s g rows x t half) (wc_unit_b s w) 0
    image_a image_b.
(** The kernel stages the workspace words as they are (no rounding): a staged image is the image of the instance
    ([rna] of each word) when every staged word is a TF32 fixed point, which the guard checks
    ([wc_fixed_tileb], as [wpm_fixed_tileb] of the pre-split machine). The earlier exact stages write such words:
    the rounded NHWC input (a separate round stage, or the fused rounded transpose) and the rounded KRSC weight. *)
Definition wc_fixedb (raw:Z) : bool := Z.eqb (Z.land raw tf32_low_bits) 0.
Definition wc_fixed_tileb s g rows w x t half :=
  forallb (fun m=>forallb (fun k=>wc_fixedb (wc_unit_a s g rows x t half (wg_index (wc_unit_shape s) m k))) (seq 0 (wc_depth s)))
    (seq 0 64) &&
  forallb (fun n=>forallb (fun k=>wc_fixedb (wc_unit_b s w (wg_index (wc_unit_shape s) n k))) (seq 0 (wc_depth s)))
    (seq 0 (tg_out_channels s)).
Definition wc_guardb s g rows w x t half :=
  wg_guardb (wc_unit_shape s) (wc_unit_a s g rows x t half) (wc_unit_b s w) 0 && wc_fixed_tileb s g rows w x t half.

(** ** Publications *)
Definition wc_unit_outputs s g rows t half (value:nat->nat->Z) : list (nat*Z) :=
  flat_map (fun m=>flat_map (fun oc=>
    let r:=wc_slot_batch s g t (64*half+m)*tg_out_channels s+oc in
    if wc_slot_activeb s g t (64*half+m) && Nat.ltb r rows
    then [(tg_output_index s r (wc_slot_position s g t (64*half+m)),value m oc)] else [])
    (seq 0 (tg_out_channels s))) (seq 0 64).
(** The values a unit may publish: under the guard the native chain of its row [m] and
    column [oc], else the declared source chain of the output. *)
Definition wc_unit_values native s g rows plan w x t half image_a image_b (value:nat->nat->Z) : Prop :=
  forall m oc,let b:=wc_slot_batch s g t (64*half+m) in
    m<64 -> oc<tg_out_channels s -> wc_slot_activeb s g t (64*half+m)=true -> b*tg_out_channels s+oc<rows ->
    if wc_guardb s g rows w x t half then
      wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc (seq 0 (tg_steps s)) 0%Z
        (value m oc)
    else value m oc=tg_source_chain s w x b oc (wc_slot_position s g t (64*half+m)).

Record wc_state := {
  wc_progress:nat->nat;   (* block tiles completed by unit *)
  wc_log:list (nat*Z)     (* published outputs, latest first *)
}.
Definition wc_initial : wc_state := {|wc_progress:=fun _=>0;wc_log:=[]|}.
Definition wc_set_progress (progress:nat->nat) unit value := fun unit'=>if Nat.eqb unit' unit then value else progress unit'.
(** Physical action: unit [unit] (consumer warpgroup [unit mod 2] of block [unit/2]) completes the
    half [unit mod 2] of its next block tile [unit/2 + count*grid], its instructions reading staged images. *)
Inductive wc_step native s g rows plan grid w x : nat -> wc_state -> wc_state -> Prop :=
| WcStep : forall unit state image_a image_b value,
    unit<2*grid ->
    let t:=unit/2+wc_progress state unit*grid in
    let half:=unit mod 2 in
    t<wc_tiles s g rows ->
    wc_staged s g rows plan w x t half image_a image_b ->
    wc_unit_values native s g rows plan w x t half image_a image_b value ->
    wc_step native s g rows plan grid w x unit state
      {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
        wc_log:=rev (wc_unit_outputs s g rows t half value)++wc_log state|}.
Inductive wc_run native s g rows plan grid w x : list nat -> wc_state -> wc_state -> Prop :=
| WcRunDone : forall state,wc_run native s g rows plan grid w x [] state state
| WcRunStep : forall action actions state middle final,
    wc_step native s g rows plan grid w x action state middle ->
    wc_run native s g rows plan grid w x actions middle final ->
    wc_run native s g rows plan grid w x (action::actions) state final.
