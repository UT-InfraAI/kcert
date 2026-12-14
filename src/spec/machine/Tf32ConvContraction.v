(** * Native machine for the generalized TF32 tensor-core convolution.
    The reference scalar IR is unchanged. This optional native machine models
    the persistent kernel printed by emit/Tf32ConvPrinter.v for 1D, 2D and 3D
    convolutions with any input-channel count, per-axis stride, dilation and
    padding, and an optional bias:

    - the contraction index [k < K = IC*KD*KH*KW] is the source term order
      [k = ((ic*KD + kd)*KH + kh)*KW + kw]; the instruction step [st] reads the
      eight indices [8*st .. 8*st+7] and indices from [K] on are zero on both
      operands, so [steps = ceil(K/8)];
    - output coordinate [o] and tap [k] of an axis give the padded coordinate
      [v = o*stride + k*dilation]; the term is inside when every axis has
      [pad <= v < pad + extent], and then reads input coordinate [v - pad].
      An outside term is a zero input operand on the machine and is skipped by
      the source chain;
    - a tile is one block of [mblock] output channels (channels [>= OC] of the last block are
      inactive: zero A rows, never published; #443) of one batch by a
      rectangle of [trows] output rows of one depth plane and [cols] output
      columns; slot [n < slots] of the tile is row [n / cols] and column
      [n mod cols]; block [bid] of [grid] blocks runs tiles [bid, bid+grid, ...];
    - every operand is rounded with [tf32_rna_word] (tf32-rna/v1) by integer
      operations; the kernel streams both operands through shared memory in
      chunks of the contraction, with a fixed register footprint;
    - a block-uniform guard requires every raw weight of the tile's channel block
      (its active channels, every contraction index), and every inside input
      word of the staged window of the tile, to have magnitude bits below
      [tc_limit] (|value| < 2^56); then every output of the tile is the result
      of [steps] chained [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32]
      instructions from [+0] in the PTX fragment layout;
    - otherwise every output of the tile is the declared source chain: the
      FP32 FMAs of the inside terms from [+0] in source order;
    - with a bias, both branches publish one FP32 addition of the chain and the
      bias word of the output channel ([tg_epilogue]);
    - the weight word of channel [oc] and index [k] is [tg_weight_index]: the direct
      layout, or with [tg_weight_flipped] the transposed, tap-reversed layout of a
      stride-1 transposed convolution (#431).

    With unit stride and dilation and no padding every term is inside and the
    staged window is exactly the input words of the active outputs (#427).

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [a100_mma_tf32_numerical_conformance native] as a hypothesis.
    Chunking, staging, barriers, the warp vote and output staging are printer
    details inside the external correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingMode.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Import ListNotations.
Open Scope nat_scope.

Record tg_shape := {
  tg_out_channels:nat;
  tg_in_channels:nat;
  tg_depth:nat; tg_height:nat; tg_width:nat;
  tg_kernel_d:nat; tg_kernel_h:nat; tg_kernel_w:nat;
  tg_stride_d:nat; tg_stride_h:nat; tg_stride_w:nat;
  tg_dilation_d:nat; tg_dilation_h:nat; tg_dilation_w:nat;
  tg_pad_d:nat; tg_pad_h:nat; tg_pad_w:nat;
  tg_bias:bool;
  tg_weight_flipped:bool
}.
(** Output extent of one axis: [(extent + 2*pad - dilation*(kernel-1) - 1)/stride + 1]. *)
Definition tg_axis_out extent kernel stride dilation pad := (extent+2*pad-dilation*(kernel-1)-1)/stride+1.
Definition tg_out_d s := tg_axis_out (tg_depth s) (tg_kernel_d s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s).
Definition tg_out_h s := tg_axis_out (tg_height s) (tg_kernel_h s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s).
Definition tg_out_w s := tg_axis_out (tg_width s) (tg_kernel_w s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s).
Definition tg_taps s := tg_kernel_d s*tg_kernel_h s*tg_kernel_w s.
Definition tg_terms s := tg_in_channels s*tg_taps s.
Definition tg_plane s := tg_depth s*tg_height s*tg_width s.
Definition tg_out_plane s := tg_out_d s*tg_out_h s*tg_out_w s.
Definition tg_steps s := (tg_terms s+7)/8.
Definition tg_term_limit : nat := 9*2048.
(** At most 4096 output channels. A tile holds one channel block ([tg_mblocks] blocks cover [OC]); the
    printed kernel uses one block of all channels up to 128, and blocks of 64 or 128 channels beyond. *)
Definition tg_channel_limit : nat := 4096.
(** An axis: a positive kernel, stride and dilation, padding below the extent, one complete
    dilated window inside the padded extent, and stride and dilation at most the padded extent. *)
Definition tg_axis_validb extent kernel stride dilation pad :=
  Nat.ltb 0 kernel && Nat.ltb 0 stride && Nat.ltb 0 dilation && Nat.ltb pad extent &&
  Nat.leb (dilation*(kernel-1)+1) (extent+2*pad) && Nat.leb stride (extent+2*pad) && Nat.leb dilation (extent+2*pad).
(** Accepted shapes: [OC] a positive multiple of 8 up to [tg_channel_limit] (#443: a block of [OC] not a
    multiple of 16 has inactive A rows), valid axes, and at most 4608 terms (576 instructions). *)
Definition tg_shape_validb s :=
  Nat.eqb (tg_out_channels s mod 8) 0 && Nat.ltb 0 (tg_out_channels s) && Nat.leb (tg_out_channels s) tg_channel_limit &&
  Nat.ltb 0 (tg_in_channels s) &&
  tg_axis_validb (tg_depth s) (tg_kernel_d s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s) &&
  tg_axis_validb (tg_height s) (tg_kernel_h s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s) &&
  tg_axis_validb (tg_width s) (tg_kernel_w s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s) &&
  Nat.leb (tg_terms s) tg_term_limit.

(** Coordinates of a contraction index [k] (source term order) and of an output position [p]
    (row-major over the output dims), and the input element both read. *)
Definition tg_term_channel s k := k/tg_taps s.
Definition tg_term_kw s k := (k mod tg_taps s) mod tg_kernel_w s.
Definition tg_term_kh s k := ((k mod tg_taps s)/tg_kernel_w s) mod tg_kernel_h s.
Definition tg_term_kd s k := ((k mod tg_taps s)/tg_kernel_w s)/tg_kernel_h s.
Definition tg_pos_w s p := p mod tg_out_w s.
Definition tg_pos_h s p := (p/tg_out_w s) mod tg_out_h s.
Definition tg_pos_d s p := (p/tg_out_w s)/tg_out_h s.
(** The padded coordinate of each axis, [o*stride + k*dilation], and whether a term is inside. *)
Definition tg_spread_d s p k := tg_pos_d s p*tg_stride_d s+tg_term_kd s k*tg_dilation_d s.
Definition tg_spread_h s p k := tg_pos_h s p*tg_stride_h s+tg_term_kh s k*tg_dilation_h s.
Definition tg_spread_w s p k := tg_pos_w s p*tg_stride_w s+tg_term_kw s k*tg_dilation_w s.
Definition tg_axis_inb pad extent v := Nat.leb pad v && Nat.ltb v (pad+extent).
Definition tg_insideb s p k :=
  tg_axis_inb (tg_pad_d s) (tg_depth s) (tg_spread_d s p k) && tg_axis_inb (tg_pad_h s) (tg_height s) (tg_spread_h s p k) &&
  tg_axis_inb (tg_pad_w s) (tg_width s) (tg_spread_w s p k).
(** The input element at padded coordinates [(vd, vh, vw)] of channel [ic] of batch [b]. *)
Definition tg_input_at s b ic vd vh vw :=
  (b*tg_in_channels s+ic)*tg_plane s+((vd-tg_pad_d s)*tg_height s+(vh-tg_pad_h s))*tg_width s+(vw-tg_pad_w s).
Definition tg_input_index s b p k :=
  tg_input_at s b (tg_term_channel s k) (tg_spread_d s p k) (tg_spread_h s p k) (tg_spread_w s p k).
(** The weight word of channel [oc] and contraction index [k]: the direct layout [[OC, IC, taps]]
    reads [oc*K + k]; the flipped layout reads the transposed weight [[IC, OC, taps]] at the
    reversed tap, [(ic*OC + oc)*taps + (taps-1-tap)] (a stride-1 transposed convolution, #431). *)
Definition tg_weight_index s oc k :=
  if tg_weight_flipped s then
    (tg_term_channel s k*tg_out_channels s+oc)*tg_taps s+(tg_taps s-1-k mod tg_taps s)
  else oc*tg_terms s+k.

(** The operand words: rounded caller words for [k < K], zero beyond; an outside input term is zero;
    an A row of a channel [oc >= OC] (an inactive row of the last channel block, #443) is zero. *)
Definition tg_a_word s (w:nat->Z) oc k : Z :=
  if Nat.ltb k (tg_terms s) && Nat.ltb oc (tg_out_channels s) then tf32_rna_word (w (tg_weight_index s oc k)) else 0%Z.
Definition tg_b_word s (x:nat->Z) b p k : Z :=
  if Nat.ltb k (tg_terms s) && tg_insideb s p k then tf32_rna_word (x (tg_input_index s b p k)) else 0%Z.

(** ** Tiles *)
Record tg_geometry := {tg_mblock:nat; tg_slots:nat; tg_cols:nat; tg_trows:nat}.
(** The channel blocks cover the channels: [ceil(OC/mblock)] blocks; channels [>= OC] of the last block
    are inactive (#443). *)
Definition tg_geometry_validb (s:tg_shape) g :=
  Nat.ltb 0 (tg_mblock g) && Nat.eqb (tg_mblock g mod 16) 0 &&
  Nat.ltb 0 (tg_cols g) && Nat.ltb 0 (tg_trows g) && Nat.leb (tg_cols g*tg_trows g) (tg_slots g) &&
  Nat.eqb (tg_slots g mod 8) 0.
Definition tg_mblocks s g := (tg_out_channels s+tg_mblock g-1)/tg_mblock g.
Definition tg_col_tiles s g := (tg_out_w s+tg_cols g-1)/tg_cols g.
Definition tg_row_tiles s g := (tg_out_h s+tg_trows g-1)/tg_trows g.
Definition tg_tiles_per_batch s g := tg_out_d s*tg_row_tiles s g*tg_col_tiles s g.
Definition tg_active_batches s rows := (rows+tg_out_channels s-1)/tg_out_channels s.
Definition tg_tiles s g rows := tg_active_batches s rows*tg_tiles_per_batch s g*tg_mblocks s g.
(** Tile [t]: channel block [t mod MB], then batch, depth plane, row group and column segment
    of [t / MB], column segment fastest. *)
Definition tg_tile_mblock s g t := t mod tg_mblocks s g.
Definition tg_tile_rest s g t := t/tg_mblocks s g.
Definition tg_tile_batch s g t := tg_tile_rest s g t/tg_tiles_per_batch s g.
Definition tg_tile_cseg s g t := (tg_tile_rest s g t mod tg_tiles_per_batch s g) mod tg_col_tiles s g.
Definition tg_tile_rgroup s g t := ((tg_tile_rest s g t mod tg_tiles_per_batch s g)/tg_col_tiles s g) mod tg_row_tiles s g.
Definition tg_tile_plane s g t := ((tg_tile_rest s g t mod tg_tiles_per_batch s g)/tg_col_tiles s g)/tg_row_tiles s g.
Definition tg_slot_activeb s g t n :=
  Nat.ltb (n/tg_cols g) (tg_trows g) && Nat.ltb (tg_tile_rgroup s g t*tg_trows g+n/tg_cols g) (tg_out_h s) &&
  Nat.ltb (tg_tile_cseg s g t*tg_cols g+n mod tg_cols g) (tg_out_w s).
Definition tg_slot_position s g t n :=
  (tg_tile_plane s g t*tg_out_h s+(tg_tile_rgroup s g t*tg_trows g+n/tg_cols g))*tg_out_w s+
  (tg_tile_cseg s g t*tg_cols g+n mod tg_cols g).
Definition tg_tile_channel s g t m := tg_tile_mblock s g t*tg_mblock g+m.

(** ** PTX fragment registers of one tile
    The m-tile starting at channel [m0] and the n-tile starting at slot [n0]; lane
    [l = 4*g + t] (Tf32MmaContraction's fragment layout). Inactive slots read zero. *)
Definition tg_a_register s (w:nat->Z) m0 st l i :=
  let g:=l/4 in let t:=l mod 4 in tg_a_word s w (m0+g+8*(i mod 2)) (8*st+t+4*(i/2)).
Definition tg_b_register s gm (x:nat->Z) tile n0 st l i :=
  let g:=l/4 in let t:=l mod 4 in
  if tg_slot_activeb s gm tile (n0+g) then
    tg_b_word s x (tg_tile_batch s gm tile) (tg_slot_position s gm tile (n0+g)) (8*st+t+4*i)
  else 0%Z.
Definition tg_step_input s gm w x tile m0 n0 st seed row col :=
  ptx_mma_input (tg_a_register s w m0 st) (tg_b_register s gm x tile n0 st) seed row col.
(** The chained instructions of one scalar output: row [row < 16] of the m-tile at [m0] and
    column [col < 8] of the n-tile at [n0]. *)
Inductive tg_native_chain (native:mma_tf32_dot->Z->Prop) s gm w x tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TgChainDone : forall seed,tg_native_chain native s gm w x tile m0 n0 row col [] seed seed
| TgChainStep : forall st rest seed middle final,
    native (tg_step_input s gm w x tile m0 n0 st seed row col) middle ->
    tg_native_chain native s gm w x tile m0 n0 row col rest middle final ->
    tg_native_chain native s gm w x tile m0 n0 row col (st::rest) seed final.

(** ** Guard and declared source chain
    The guard reads every weight word of the tile's active channels and the staged input window of
    the tile: for every window
    row [(ic, kd, kh)] and active tile row, the padded columns from the first active output to the
    last tap of the last active output. Words outside the input are zero and pass. *)
Definition tg_tile_ow0 s g t := tg_tile_cseg s g t*tg_cols g.
Definition tg_tile_oh0 s g t := tg_tile_rgroup s g t*tg_trows g.
Definition tg_tile_active_cols s g t := Nat.min (tg_cols g) (tg_out_w s-tg_tile_ow0 s g t).
Definition tg_tile_span s g t := (tg_tile_active_cols s g t-1)*tg_stride_w s+(tg_kernel_w s-1)*tg_dilation_w s+1.
Definition tg_staged_smallb s g (x:nat->Z) t :=
  let b:=tg_tile_batch s g t in let od:=tg_tile_plane s g t in let oh0:=tg_tile_oh0 s g t in let ow0:=tg_tile_ow0 s g t in
  forallb (fun ic=>forallb (fun kd=>forallb (fun kh=>forallb (fun br=>
    if Nat.ltb (oh0+br) (tg_out_h s) then
      forallb (fun c=>
        let vd:=od*tg_stride_d s+kd*tg_dilation_d s in let vh:=(oh0+br)*tg_stride_h s+kh*tg_dilation_h s in
        let vw:=ow0*tg_stride_w s+c in
        if tg_axis_inb (tg_pad_d s) (tg_depth s) vd && tg_axis_inb (tg_pad_h s) (tg_height s) vh &&
          tg_axis_inb (tg_pad_w s) (tg_width s) vw then tc_okb (x (tg_input_at s b ic vd vh vw)) else true)
        (seq 0 (tg_tile_span s g t))
    else true) (seq 0 (tg_trows g))) (seq 0 (tg_kernel_h s))) (seq 0 (tg_kernel_d s))) (seq 0 (tg_in_channels s)).
(** The weights the tile's instructions read: every word of every active channel of its channel block. Since
    #1116 the staged and weight checks are [tc_okb]: small, and zero or not subnormal. *)
Definition tg_block_weights_smallb s g (w:nat->Z) t :=
  forallb (fun m=>if Nat.ltb (tg_tile_channel s g t m) (tg_out_channels s) then
      forallb (fun k=>tc_okb (w (tg_weight_index s (tg_tile_channel s g t m) k))) (seq 0 (tg_terms s))
    else true) (seq 0 (tg_mblock g)).
Definition tg_guardb s g (w:nat->Z) (x:nat->Z) t :=
  tg_block_weights_smallb s g w t && tg_staged_smallb s g x t.
(** One source step: the FMA of an inside term; an outside term keeps the accumulator. *)
Definition tg_source_step s (w:nat->Z) (x:nat->Z) b oc p acc k :=
  if tg_insideb s p k then
    fp32_fma_word (tf32_rna_word (w (tg_weight_index s oc k))) (tf32_rna_word (x (tg_input_index s b p k))) acc
  else acc.
Definition tg_source_chain s w x b oc p := fold_left (tg_source_step s w x b oc p) (seq 0 (tg_terms s)) 0%Z.
(** The bias epilogue: one FP32 addition (round to nearest even) of the bias word of the channel. *)
Definition fp32_add_word a b := match floating_compute_binary Binary32 NearestEven ComputeAdd a b with Some r=>r | None=>0%Z end.
Definition tg_epilogue s (e:nat->Z) oc v := if tg_bias s then fp32_add_word v (e oc) else v.
Definition tg_source_value s w x e b oc p := tg_epilogue s e oc (tg_source_chain s w x b oc p).

(** ** Work items and the persistent launch *)
Definition tg_output_index s r p := r*tg_out_plane s+p.
(** A block publishes every active output of its tile, of its active channels; [value m n] is the
    word of channel [m] of the block and slot [n]. *)
Definition tg_tile_outputs s g rows t (value:nat->nat->Z) : list (nat*Z) :=
  let b:=tg_tile_batch s g t in
  flat_map (fun m=>flat_map (fun n=>
    let r:=b*tg_out_channels s+tg_tile_channel s g t m in
    if tg_slot_activeb s g t n && Nat.ltb (tg_tile_channel s g t m) (tg_out_channels s) && Nat.ltb r rows
    then [(tg_output_index s r (tg_slot_position s g t n),value m n)] else [])
    (seq 0 (tg_slots g))) (seq 0 (tg_mblock g)).
(** The values a block may publish for a tile: the epilogue of the native chain under the
    guard, else the declared source word. *)
Definition tg_tile_values native s g rows w x e t (value:nat->nat->Z) : Prop :=
  let b:=tg_tile_batch s g t in
  forall m n,m<tg_mblock g -> n<tg_slots g -> tg_slot_activeb s g t n=true ->
    tg_tile_channel s g t m<tg_out_channels s -> b*tg_out_channels s+tg_tile_channel s g t m<rows ->
    let oc:=tg_tile_channel s g t m in
    if tg_guardb s g w x t then
      exists chain,tg_native_chain native s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tg_steps s)) 0%Z chain /\
        value m n=tg_epilogue s e oc chain
    else value m n=tg_source_value s w x e b oc (tg_slot_position s g t n).

Record tg_state := {
  tg_progress:nat->nat;   (* tiles completed by block *)
  tg_log:list (nat*Z)      (* published outputs, latest first *)
}.
Definition tg_initial : tg_state := {|tg_progress:=fun _=>0;tg_log:=[]|}.
Definition tg_set_progress (progress:nat->nat) bid value := fun bid'=>if Nat.eqb bid' bid then value else progress bid'.
(** Physical action: block [bid] completes its next tile. *)
Inductive tg_step native s g rows grid w x e : nat -> tg_state -> tg_state -> Prop :=
| TgStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tg_tiles s g rows ->
    tg_tile_values native s g rows w x e t value ->
    tg_step native s g rows grid w x e bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tg_tile_outputs s g rows t value)++tg_log state|}.
Inductive tg_run native s g rows grid w x e : list nat -> tg_state -> tg_state -> Prop :=
| TgRunDone : forall state,tg_run native s g rows grid w x e [] state state
| TgRunStep : forall action actions state middle final,
    tg_step native s g rows grid w x e action state middle ->
    tg_run native s g rows grid w x e actions middle final ->
    tg_run native s g rows grid w x e (action::actions) state final.
(** Number of tiles assigned to block [bid]. *)
Definition tg_block_count s g rows grid bid :=
  if Nat.ltb bid (tg_tiles s g rows) then (tg_tiles s g rows-bid+grid-1)/grid else 0.
Definition tg_finished s g rows grid state :=
  forall bid,bid<grid -> tg_progress state bid=tg_block_count s g rows grid bid.
