(** * Native machine for strided transposed TF32 convolutions by output phases (#442).
    The reference scalar IR is unchanged. This optional native machine models
    the persistent kernel printed by emit/Tf32PhaseConvPrinter.v for the gather
    form of a transposed convolution with a stride [s > 1] on some axis
    (bench/problems/kernelbench_conv_transpose_common/workload.py):

    - the contraction index [k < K = IC*KD*KH*KW] is the source term order
      [k = ((ic*KD + kd)*KH + kh)*KW + kw], over the flipped taps;
    - output coordinate [o] and tap [k] of an axis give the zero-inserted
      coordinate [v = o + k*dilation]; the term is present when
      [pad <= v <= pad + step*(extent-1)] and [v - pad] is a multiple of [step],
      and then reads input coordinate [(v - pad)/step]. An absent term is skipped
      by the source chain;
    - sub-pixel decomposition: whether a term can be present at an output
      depends on the output only through its phase [o mod step] on every axis
      ([tq_phase_termb]). The contraction of an output of phase class [ph]
      runs over that class's terms in source order ([tq_phase_terms]): index
      [j] reads term [nth j terms]. The instruction step [st] reads the eight
      indices [8*st .. 8*st+7], indices from [|terms|] on are zero on both
      operands, and an absent term of an output (a border term) is a zero
      input operand, so an output of class [ph] takes [ceil(|terms|/8)]
      instructions;
    - a tile is one block of [mblock] output channels of one batch, one phase
      class [(rd, rh)] of the depth and height axes, one phase-domain depth
      plane [qd], and a rectangle of [trows] phase-domain rows by [cols]
      phase-domain columns in each of the [step_w] width phases: slot [n] is
      in sub-block [rw = n / sub] ([sub = slots/step_w]) at row [l / cols] and
      column [l mod cols] of [l = n mod sub], the output
      [(step_d*qd + rd, step_h*(qh0 + l/cols) + rh, step_w*(qw0 + l mod cols) + rw)].
      An n-tile of eight slots lies in one sub-block, so the outputs of one
      instruction share a phase class, and the outputs of a tile cover
      contiguous output columns. Block [bid] of [grid] blocks runs tiles
      [bid, bid+grid, ...];
    - every operand is rounded with [tf32_rna_word] (tf32-rna/v1);
    - a block-uniform guard requires every raw weight, and every input word read
      by a present term of an active output of the tile, to have magnitude bits
      below [tc_limit] (|value| < 2^56); then every output of the tile is the
      result of its chained [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32]
      instructions from [+0] in the PTX fragment layout;
    - otherwise every output of the tile is the declared source chain: the FP32
      FMAs of the present terms from [+0] in source order;
    - the weight is the transposed [[IC, OC, taps]] layout read at the reversed
      tap, [(ic*OC + oc)*taps + (taps-1-tap)]; there is no bias.

    Skipping the zero-inserted terms is exact for every value: the source
    itself skips them with [select(inside, fma, acc)], and the machine never
    multiplies a weight by an inserted zero.

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [a100_mma_tf32_numerical_conformance native] as a hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingMode.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** Per axis: input extent [L], kernel [K], step (transposed stride) [s], dilation [d], the
    gather-form low padding [P = d*(K-1) - p] and the output extent. An axis the source does not
    have is the unit axis (all ones, padding 0). *)
Record tq_shape := {
  tq_out_channels:nat;
  tq_in_channels:nat;
  tq_depth:nat; tq_height:nat; tq_width:nat;
  tq_kernel_d:nat; tq_kernel_h:nat; tq_kernel_w:nat;
  tq_step_d:nat; tq_step_h:nat; tq_step_w:nat;
  tq_dilation_d:nat; tq_dilation_h:nat; tq_dilation_w:nat;
  tq_pad_d:nat; tq_pad_h:nat; tq_pad_w:nat;
  tq_out_d:nat; tq_out_h:nat; tq_out_w:nat
}.
Definition tq_taps s := tq_kernel_d s*tq_kernel_h s*tq_kernel_w s.
Definition tq_terms s := tq_in_channels s*tq_taps s.
Definition tq_plane s := tq_depth s*tq_height s*tq_width s.
Definition tq_out_plane s := tq_out_d s*tq_out_h s*tq_out_w s.
(** An axis: positive extent, kernel, step, dilation and output extent. *)
Definition tq_axis_validb extent kernel step dilation out :=
  Nat.ltb 0 extent && Nat.ltb 0 kernel && Nat.ltb 0 step && Nat.ltb 0 dilation && Nat.ltb 0 out.
(** Accepted shapes: [OC] a positive multiple of 16 up to 128, valid axes, a step above 1 on some
    axis, and at most 4096 terms. *)
Definition tq_shape_validb s :=
  Nat.eqb (tq_out_channels s mod 16) 0 && Nat.ltb 0 (tq_out_channels s) && Nat.leb (tq_out_channels s) 128 &&
  Nat.ltb 0 (tq_in_channels s) &&
  tq_axis_validb (tq_depth s) (tq_kernel_d s) (tq_step_d s) (tq_dilation_d s) (tq_out_d s) &&
  tq_axis_validb (tq_height s) (tq_kernel_h s) (tq_step_h s) (tq_dilation_h s) (tq_out_h s) &&
  tq_axis_validb (tq_width s) (tq_kernel_w s) (tq_step_w s) (tq_dilation_w s) (tq_out_w s) &&
  (Nat.ltb 1 (tq_step_d s) || Nat.ltb 1 (tq_step_h s) || Nat.ltb 1 (tq_step_w s)) &&
  Nat.leb (tq_terms s) 4096.

(** Coordinates of a contraction index [k] and of an output position [p] (row-major). *)
Definition tq_term_channel s k := k/tq_taps s.
Definition tq_term_kw s k := (k mod tq_taps s) mod tq_kernel_w s.
Definition tq_term_kh s k := ((k mod tq_taps s)/tq_kernel_w s) mod tq_kernel_h s.
Definition tq_term_kd s k := ((k mod tq_taps s)/tq_kernel_w s)/tq_kernel_h s.
Definition tq_pos_w s p := p mod tq_out_w s.
Definition tq_pos_h s p := (p/tq_out_w s) mod tq_out_h s.
Definition tq_pos_d s p := (p/tq_out_w s)/tq_out_h s.
(** The zero-inserted coordinate [o + k*dilation] of each axis, and whether a term is present. *)
Definition tq_spread_d s p k := tq_pos_d s p+tq_term_kd s k*tq_dilation_d s.
Definition tq_spread_h s p k := tq_pos_h s p+tq_term_kh s k*tq_dilation_h s.
Definition tq_spread_w s p k := tq_pos_w s p+tq_term_kw s k*tq_dilation_w s.
Definition tq_axis_inb pad step extent v :=
  Nat.leb pad v && Nat.leb v (pad+step*(extent-1)) && Nat.eqb ((v-pad) mod step) 0.
Definition tq_insideb s p k :=
  tq_axis_inb (tq_pad_d s) (tq_step_d s) (tq_depth s) (tq_spread_d s p k) &&
  tq_axis_inb (tq_pad_h s) (tq_step_h s) (tq_height s) (tq_spread_h s p k) &&
  tq_axis_inb (tq_pad_w s) (tq_step_w s) (tq_width s) (tq_spread_w s p k).
(** The input coordinate of a present term of an axis, and the input element. *)
Definition tq_axis_coord pad step v := (v-pad)/step.
Definition tq_input_at s b ic cd ch cw := (b*tq_in_channels s+ic)*tq_plane s+(cd*tq_height s+ch)*tq_width s+cw.
Definition tq_input_index s b p k :=
  tq_input_at s b (tq_term_channel s k) (tq_axis_coord (tq_pad_d s) (tq_step_d s) (tq_spread_d s p k))
    (tq_axis_coord (tq_pad_h s) (tq_step_h s) (tq_spread_h s p k)) (tq_axis_coord (tq_pad_w s) (tq_step_w s) (tq_spread_w s p k)).
(** The transposed weight [[IC, OC, taps]] at the reversed tap. *)
Definition tq_weight_index s oc k :=
  (tq_term_channel s k*tq_out_channels s+oc)*tq_taps s+(tq_taps s-1-k mod tq_taps s).

(** ** Phases
    Phase [r] of an axis is the residue [o mod step] of its outputs. Tap [k] can be present at an
    output of phase [r] only when [(r + k*dilation) mod step = pad mod step]. *)
Definition tq_tap_phaseb pad step dilation r k := Nat.eqb ((r+k*dilation) mod step) (pad mod step).
Definition tq_phases s := tq_step_d s*tq_step_h s*tq_step_w s.
Definition tq_phase_rw s ph := ph mod tq_step_w s.
Definition tq_phase_rh s ph := (ph/tq_step_w s) mod tq_step_h s.
Definition tq_phase_rd s ph := (ph/tq_step_w s)/tq_step_h s.
Definition tq_phase_termb s ph k :=
  tq_tap_phaseb (tq_pad_d s) (tq_step_d s) (tq_dilation_d s) (tq_phase_rd s ph) (tq_term_kd s k) &&
  tq_tap_phaseb (tq_pad_h s) (tq_step_h s) (tq_dilation_h s) (tq_phase_rh s ph) (tq_term_kh s k) &&
  tq_tap_phaseb (tq_pad_w s) (tq_step_w s) (tq_dilation_w s) (tq_phase_rw s ph) (tq_term_kw s k).
(** The terms of phase class [ph], in source order. *)
Definition tq_phase_terms s ph := filter (tq_phase_termb s ph) (seq 0 (tq_terms s)).
Definition tq_phase_count s ph := List.length (tq_phase_terms s ph).
Definition tq_phase_term s ph j := nth j (tq_phase_terms s ph) 0.
Definition tq_phase_steps s ph := (tq_phase_count s ph+7)/8.

(** The operand words of index [j] of a phase: the rounded caller words of its term, zero past the
    class's terms; an absent term is a zero input word. *)
Definition tq_a_word s (w:nat->Z) ph oc j : Z :=
  if Nat.ltb j (tq_phase_count s ph) then tf32_rna_word (w (tq_weight_index s oc (tq_phase_term s ph j))) else 0%Z.
Definition tq_b_word s (x:nat->Z) ph b p j : Z :=
  if Nat.ltb j (tq_phase_count s ph) && tq_insideb s p (tq_phase_term s ph j) then
    tf32_rna_word (x (tq_input_index s b p (tq_phase_term s ph j))) else 0%Z.

(** ** Tiles
    The phase domain of an axis has [ceil(out/step)] coordinates. A tile holds one phase class of
    the depth and height axes ([tq_dh_phases] classes) and every phase of the width axis: its
    slots form [step_w] sub-blocks of [tq_sub] slots, sub-block [rw] holding outputs of width
    phase [rw]. The outputs of a tile are thus a contiguous run of output columns of each of its
    rows. *)
Definition tq_qd s := (tq_out_d s+tq_step_d s-1)/tq_step_d s.
Definition tq_qh s := (tq_out_h s+tq_step_h s-1)/tq_step_h s.
Definition tq_qw s := (tq_out_w s+tq_step_w s-1)/tq_step_w s.
Definition tq_dh_phases s := tq_step_d s*tq_step_h s.
Definition tq_sub s g := tg_slots g/tq_step_w s.
Definition tq_geometry_validb s g :=
  Nat.ltb 0 (tg_mblock g) && Nat.eqb (tg_mblock g mod 16) 0 && Nat.eqb (tq_out_channels s mod tg_mblock g) 0 &&
  Nat.ltb 0 (tg_cols g) && Nat.ltb 0 (tg_trows g) && Nat.eqb (tg_slots g mod (8*tq_step_w s)) 0 &&
  Nat.leb (tg_cols g*tg_trows g) (tq_sub s g).
Definition tq_mblocks s g := tq_out_channels s/tg_mblock g.
Definition tq_col_tiles s g := (tq_qw s+tg_cols g-1)/tg_cols g.
Definition tq_row_tiles s g := (tq_qh s+tg_trows g-1)/tg_trows g.
(** Tiles of one batch: the depth/height phase class fastest, then column segment, row group and
    phase-domain plane. *)
Definition tq_tiles_per_batch s g := tq_qd s*tq_row_tiles s g*tq_col_tiles s g*tq_dh_phases s.
Definition tq_active_batches s rows := (rows+tq_out_channels s-1)/tq_out_channels s.
Definition tq_tiles s g rows := tq_active_batches s rows*tq_tiles_per_batch s g*tq_mblocks s g.
Definition tq_tile_mblock s g t := t mod tq_mblocks s g.
Definition tq_tile_rest s g t := t/tq_mblocks s g.
Definition tq_tile_batch s g t := tq_tile_rest s g t/tq_tiles_per_batch s g.
Definition tq_tile_within s g t := tq_tile_rest s g t mod tq_tiles_per_batch s g.
Definition tq_tile_dh s g t := tq_tile_within s g t mod tq_dh_phases s.
Definition tq_tile_spatial s g t := tq_tile_within s g t/tq_dh_phases s.
Definition tq_tile_cseg s g t := tq_tile_spatial s g t mod tq_col_tiles s g.
Definition tq_tile_rgroup s g t := (tq_tile_spatial s g t/tq_col_tiles s g) mod tq_row_tiles s g.
Definition tq_tile_plane s g t := (tq_tile_spatial s g t/tq_col_tiles s g)/tq_row_tiles s g.
(** The phase class of slot [n]: the tile's depth/height class and the width phase of its sub-block
    (in the indexing of [tq_phase_rd], [tq_phase_rh] and [tq_phase_rw]). *)
Definition tq_slot_rw s g n := n/tq_sub s g.
Definition tq_slot_local s g n := n mod tq_sub s g.
Definition tq_slot_phase s g t n := tq_tile_dh s g t*tq_step_w s+tq_slot_rw s g n.
(** The output coordinates of slot [n]. *)
Definition tq_slot_od s g t := tq_step_d s*tq_tile_plane s g t+tq_tile_dh s g t/tq_step_h s.
Definition tq_slot_oh s g t n :=
  tq_step_h s*(tq_tile_rgroup s g t*tg_trows g+tq_slot_local s g n/tg_cols g)+tq_tile_dh s g t mod tq_step_h s.
Definition tq_slot_ow s g t n :=
  tq_step_w s*(tq_tile_cseg s g t*tg_cols g+tq_slot_local s g n mod tg_cols g)+tq_slot_rw s g n.
Definition tq_slot_activeb s g t n :=
  Nat.ltb (tq_slot_rw s g n) (tq_step_w s) && Nat.ltb (tq_slot_local s g n/tg_cols g) (tg_trows g) &&
  Nat.ltb (tq_slot_od s g t) (tq_out_d s) && Nat.ltb (tq_slot_oh s g t n) (tq_out_h s) && Nat.ltb (tq_slot_ow s g t n) (tq_out_w s).
Definition tq_slot_position s g t n := (tq_slot_od s g t*tq_out_h s+tq_slot_oh s g t n)*tq_out_w s+tq_slot_ow s g t n.
Definition tq_tile_channel s g t m := tq_tile_mblock s g t*tg_mblock g+m.
(** The instructions of slot [n]: those of its phase class. *)
Definition tq_slot_steps s g t n := tq_phase_steps s (tq_slot_phase s g t n).

(** ** PTX fragment registers of one tile (Tf32MmaContraction's fragment layout). The n-tile at
    slot [n0] lies in one sub-block, and its A fragment holds the weights of that sub-block's
    phase. *)
Definition tq_a_register s gm (w:nat->Z) tile m0 n0 st l i :=
  let g:=l/4 in let t:=l mod 4 in tq_a_word s w (tq_slot_phase s gm tile n0) (m0+g+8*(i mod 2)) (8*st+t+4*(i/2)).
Definition tq_b_register s gm (x:nat->Z) tile n0 st l i :=
  let g:=l/4 in let t:=l mod 4 in
  if tq_slot_activeb s gm tile (n0+g) then
    tq_b_word s x (tq_slot_phase s gm tile (n0+g)) (tq_tile_batch s gm tile) (tq_slot_position s gm tile (n0+g)) (8*st+t+4*i)
  else 0%Z.
Definition tq_step_input s gm w x tile m0 n0 st seed row col :=
  ptx_mma_input (tq_a_register s gm w tile m0 n0 st) (tq_b_register s gm x tile n0 st) seed row col.
Inductive tq_native_chain (native:mma_tf32_dot->Z->Prop) s gm w x tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TqChainDone : forall seed,tq_native_chain native s gm w x tile m0 n0 row col [] seed seed
| TqChainStep : forall st rest seed middle final,
    native (tq_step_input s gm w x tile m0 n0 st seed row col) middle ->
    tq_native_chain native s gm w x tile m0 n0 row col rest middle final ->
    tq_native_chain native s gm w x tile m0 n0 row col (st::rest) seed final.

(** ** Guard and declared source chain
    The guard reads every weight word and, for every active slot of the tile and every term of its
    phase, the input word of a present term. *)
Definition tq_staged_smallb s g (x:nat->Z) t :=
  let b:=tq_tile_batch s g t in
  forallb (fun n=>
    if tq_slot_activeb s g t n then
      let ph:=tq_slot_phase s g t n in
      forallb (fun j=>
        let p:=tq_slot_position s g t n in let k:=tq_phase_term s ph j in
        if tq_insideb s p k then tc_okb (x (tq_input_index s b p k)) else true) (seq 0 (tq_phase_count s ph))
    else true) (seq 0 (tg_slots g)).
Definition tq_guardb s g (w:nat->Z) (x:nat->Z) t :=
  forallb (fun index=>tc_okb (w index)) (seq 0 (tq_out_channels s*tq_terms s)) && tq_staged_smallb s g x t.
(** One source step: the FMA of a present term; an absent term keeps the accumulator. *)
Definition tq_source_step s (w:nat->Z) (x:nat->Z) b oc p acc k :=
  if tq_insideb s p k then
    fp32_fma_word (tf32_rna_word (w (tq_weight_index s oc k))) (tf32_rna_word (x (tq_input_index s b p k))) acc
  else acc.
Definition tq_source_chain s w x b oc p := fold_left (tq_source_step s w x b oc p) (seq 0 (tq_terms s)) 0%Z.

(** ** Work items and the persistent launch *)
Definition tq_output_index s r p := r*tq_out_plane s+p.
Definition tq_tile_outputs s g rows t (value:nat->nat->Z) : list (nat*Z) :=
  let b:=tq_tile_batch s g t in
  flat_map (fun m=>flat_map (fun n=>
    let r:=b*tq_out_channels s+tq_tile_channel s g t m in
    if tq_slot_activeb s g t n && Nat.ltb r rows then [(tq_output_index s r (tq_slot_position s g t n),value m n)] else [])
    (seq 0 (tg_slots g))) (seq 0 (tg_mblock g)).
(** The values a block may publish for a tile: the native chain under the guard, else the
    declared source word. *)
Definition tq_tile_values native s g rows w x t (value:nat->nat->Z) : Prop :=
  let b:=tq_tile_batch s g t in
  forall m n,m<tg_mblock g -> n<tg_slots g -> tq_slot_activeb s g t n=true ->
    b*tq_out_channels s+tq_tile_channel s g t m<rows ->
    let oc:=tq_tile_channel s g t m in
    if tq_guardb s g w x t then
      tq_native_chain native s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tq_slot_steps s g t n)) 0%Z
        (value m n)
    else value m n=tq_source_chain s w x b oc (tq_slot_position s g t n).

(** Physical action: block [bid] completes its next tile (the state is that of the conv machine). *)
Inductive tq_step native s g rows grid w x : nat -> tg_state -> tg_state -> Prop :=
| TqStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tq_tiles s g rows ->
    tq_tile_values native s g rows w x t value ->
    tq_step native s g rows grid w x bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tq_tile_outputs s g rows t value)++tg_log state|}.
Inductive tq_run native s g rows grid w x : list nat -> tg_state -> tg_state -> Prop :=
| TqRunDone : forall state,tq_run native s g rows grid w x [] state state
| TqRunStep : forall action actions state middle final,
    tq_step native s g rows grid w x action state middle ->
    tq_run native s g rows grid w x actions middle final ->
    tq_run native s g rows grid w x (action::actions) state final.
Definition tq_block_count s g rows grid bid :=
  if Nat.ltb bid (tq_tiles s g rows) then (tq_tiles s g rows-bid+grid-1)/grid else 0.
Definition tq_finished s g rows grid state :=
  forall bid,bid<grid -> tg_progress state bid=tq_block_count s g rows grid bid.
