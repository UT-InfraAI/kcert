(** * Guard-free native machine of the block-tap TF32 phase convolution
    (study/compiler_requests/tf32-phase-opt/DESIGN_blocktap.md).

    The reference scalar IR is unchanged. This optional native machine models the input-ring kernel
    printed by emit/Tf32PhaseBlockTapPrinter.v for a strided transposed convolution whose weights were
    reordered by the exact stage of [Session.expand(conv, via="pack_phase_weights")]. It reuses the
    shape, the term coordinates, the presence test, the input addresses and the declared source chain
    of [Tf32PhaseConvContraction]; only the weight addressing, the term order of the instruction steps,
    the operand roles and the tiles differ.

    - Eligible shapes ([tb_shape_validb]): the accepted phase shapes ([tq_shape_validb]) with step 2 and
      dilation 1 on all three axes, every output extent twice its input extent, [IC] a multiple of 8,
      [OC] a multiple of 64 and the input width a multiple of 16. So there are 8 output phases
      ([ph = (rd*2 + rh)*2 + rw], the indexing of [tq_phase_rd], [tq_phase_rh], [tq_phase_rw]), and the
      phase domain of every axis is the input extent.
    - Packed weights: the weight argument [w] of the stage is the packed buffer. Source word
      [(ic*OC + oc)*TAPS + u] of the caller's weights is at [tb_pack s ic oc u]
      ([u] is the stored, flipped tap; [tq_weight_index] reads tap [TAPS-1-k mod TAPS]).
      [tb_weight_view s w] is the caller-layout view of the packed buffer, so the declared source chain of
      the stage is [tq_source_chain s (tb_weight_view s w) x].
    - Block-tap term order: the taps of phase [ph] are its present taps in increasing tap index
      ([tb_taps]); step [st] of an output of phase [ph] reads the channel block [kc = st / |taps|] and the
      tap [nth (st mod |taps|) taps], index [j = 8*st + l] being term [(8*kc + l)*TAPS + tap]. An output
      of phase [ph] takes [tb_steps s ph = (IC/8)*|taps|] instructions: exactly [tq_phase_steps s ph].
      The source chain runs over the same terms in source order (channel outer).
    - Operand roles: A (16x8) holds input words, its rows being 16 consecutive slots of the tile (output
      positions of one phase); B (8x8) holds weight words, its columns being 8 consecutive output
      channels. Every operand is rounded with [tf32_rna_word] (tf32-rna/v1); an absent term of an output
      (a border term) is a zero input word.
    - A tile is batch [b], a block of 64 output channels [ocb], an input-domain plane [qd] and a band of
      [tb_band g] phase-domain rows [qh0 ..] by every column, in all 8 phases. Slot [n < band*W] is row
      [qh0 + n / W] and column [n mod W]; with phase [(rd,rh,rw)] it is the output
      [(2*qd + rd, 2*qh + rh, 2*qw + rw)]. Every slot of a tile is an output. Tiles are numbered band
      fastest, then plane, channel block and batch; block [bid] of [grid] blocks runs tiles
      [bid, bid+grid, ...] ([tc_block_tile]).
    - There is no operand guard and no source fallback: every tile publishes its native chains. The
      theorems that relate the machine to the source take the caller's value premises as hypotheses.

    [native] is the instruction relation of one scalar output; the machine asserts nothing about it.
    Theorems that need its behavior take the device premise as a hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** ** Eligible shapes and geometry *)
Definition tb_shape_validb s :=
  tq_shape_validb s &&
  Nat.eqb (tq_step_d s) 2 && Nat.eqb (tq_step_h s) 2 && Nat.eqb (tq_step_w s) 2 &&
  Nat.eqb (tq_dilation_d s) 1 && Nat.eqb (tq_dilation_h s) 1 && Nat.eqb (tq_dilation_w s) 1 &&
  Nat.eqb (tq_out_d s) (2*tq_depth s) && Nat.eqb (tq_out_h s) (2*tq_height s) && Nat.eqb (tq_out_w s) (2*tq_width s) &&
  Nat.eqb (tq_in_channels s mod 8) 0 && Nat.eqb (tq_out_channels s mod 64) 0 && Nat.eqb (tq_width s mod 16) 0.
(** The band: phase-domain rows per tile. *)
Record tb_geometry := {tb_band:nat}.
Definition tb_geometry_validb s g := Nat.ltb 0 (tb_band g) && Nat.eqb (tq_height s mod tb_band g) 0.

(** ** Packed weights
    [KC = IC/8] channel blocks, [NT = OC/8] channel octets. Within one (tap, channel block, octet) the 64
    words are ordered by lane [4*(oc mod 8) + ic mod 4] and then [(ic mod 8)/4], so one 8-byte load per
    lane yields the B fragment [(b0, b1)] of an mma.m16n8k8 step. *)
Definition tb_kc s := tq_in_channels s/8.
Definition tb_nt s := tq_out_channels s/8.
Definition tb_pack s ic oc u :=
  (((u*tb_kc s+ic/8)*tb_nt s+oc/8)*32+4*(oc mod 8)+ic mod 4)*2+(ic mod 8)/4.
(** The caller-layout view of the packed buffer: word [(ic*OC + oc)*TAPS + u] of the view is word
    [tb_pack s ic oc u] of [w]. *)
Definition tb_weight_view s (w:nat->Z) (index:nat) : Z :=
  let u:=index mod tq_taps s in let r:=index/tq_taps s in
  w (tb_pack s (r/tq_out_channels s) (r mod tq_out_channels s) u).

(** ** Block-tap term order *)
Definition tb_taps s ph := filter (tq_phase_termb s ph) (seq 0 (tq_taps s)).
Definition tb_ntaps s ph := List.length (tb_taps s ph).
Definition tb_steps s ph := tb_kc s*tb_ntaps s ph.
Definition tb_term s ph j :=
  let st:=j/8 in let n:=tb_ntaps s ph in
  (8*(st/n)+j mod 8)*tq_taps s+nth (st mod n) (tb_taps s ph) 0.

(** ** Tiles *)
Definition tb_ocb s := tq_out_channels s/64.
Definition tb_bands s g := tq_height s/tb_band g.
Definition tb_tiles_per_batch s g := tb_ocb s*tq_depth s*tb_bands s g.
Definition tb_tiles s g rows := tq_active_batches s rows*tb_tiles_per_batch s g.
Definition tb_tile_band s g t := t mod tb_bands s g.
Definition tb_tile_plane s g t := (t/tb_bands s g) mod tq_depth s.
Definition tb_tile_ocb s g t := (t/(tb_bands s g*tq_depth s)) mod tb_ocb s.
Definition tb_tile_batch s g t := t/(tb_bands s g*tq_depth s*tb_ocb s).
Definition tb_slots s g := tb_band g*tq_width s.
Definition tb_channels := 64.
Definition tb_tile_channel s g t m := 64*tb_tile_ocb s g t+m.
(** The output position of slot [n] of tile [t] in phase [ph]. *)
Definition tb_slot_qh s g t n := tb_band g*tb_tile_band s g t+n/tq_width s.
Definition tb_slot_qw s n := n mod tq_width s.
Definition tb_position s g t ph n :=
  ((2*tb_tile_plane s g t+tq_phase_rd s ph)*tq_out_h s+(2*tb_slot_qh s g t n+tq_phase_rh s ph))*tq_out_w s+
  (2*tb_slot_qw s n+tq_phase_rw s ph).

(** ** Operand words and PTX fragment registers (Tf32MmaContraction's fragment layout) *)
Definition tb_a_word s (x:nat->Z) b p ph j : Z :=
  let k:=tb_term s ph j in
  if tq_insideb s p k then tf32_rna_word (x (tq_input_index s b p k)) else 0%Z.
Definition tb_b_word s (w:nat->Z) oc ph j : Z :=
  tf32_rna_word (tb_weight_view s w (tq_weight_index s oc (tb_term s ph j))).
(** The A fragment of the m-tile at slot [n0] (rows: slots [n0 .. n0+15]); the B fragment of the n-tile
    at tile channel [m0] (columns: channels [m0 .. m0+7]). *)
Definition tb_a_register s g (x:nat->Z) t ph n0 st l i :=
  let row:=l/4+8*(i mod 2) in let c:=l mod 4+4*(i/2) in
  tb_a_word s x (tb_tile_batch s g t) (tb_position s g t ph (n0+row)) ph (8*st+c).
Definition tb_b_register s g (w:nat->Z) t ph m0 st l i :=
  let k:=l mod 4+4*i in let n:=l/4 in
  tb_b_word s w (tb_tile_channel s g t (m0+n)) ph (8*st+k).
Definition tb_step_input s g w x t ph n0 m0 st seed row col :=
  ptx_mma_input (tb_a_register s g x t ph n0 st) (tb_b_register s g w t ph m0 st) seed row col.
Inductive tb_native_chain (native:mma_tf32_dot->Z->Prop) s g w x t ph n0 m0 row col : list nat -> Z -> Z -> Prop :=
| TbChainDone : forall seed,tb_native_chain native s g w x t ph n0 m0 row col [] seed seed
| TbChainStep : forall st rest seed middle final,
    native (tb_step_input s g w x t ph n0 m0 st seed row col) middle ->
    tb_native_chain native s g w x t ph n0 m0 row col rest middle final ->
    tb_native_chain native s g w x t ph n0 m0 row col (st::rest) seed final.

(** ** Work items and the persistent launch
    [value ph n m] is the word of phase [ph], slot [n] and tile channel [m]. An output is published when
    its row [b*OC + oc] is below [rows]. *)
Definition tb_tile_outputs s g rows t (value:nat->nat->nat->Z) : list (nat*Z) :=
  let b:=tb_tile_batch s g t in
  flat_map (fun ph=>flat_map (fun m=>flat_map (fun n=>
    let r:=b*tq_out_channels s+tb_tile_channel s g t m in
    if Nat.ltb r rows then [(tq_output_index s r (tb_position s g t ph n),value ph n m)] else [])
    (seq 0 (tb_slots s g))) (seq 0 tb_channels)) (seq 0 8).
(** The values a block may publish for a tile: the native chain of every published output, the m-tile
    and n-tile of slot [n] and channel [m] being at [16*(n/16)] and [8*(m/8)]. *)
Definition tb_tile_values native s g rows w x t (value:nat->nat->nat->Z) : Prop :=
  let b:=tb_tile_batch s g t in
  forall ph n m,ph<8 -> n<tb_slots s g -> m<tb_channels ->
    b*tq_out_channels s+tb_tile_channel s g t m<rows ->
    tb_native_chain native s g w x t ph (16*(n/16)) (8*(m/8)) (n mod 16) (m mod 8) (seq 0 (tb_steps s ph)) 0%Z
      (value ph n m).

(** Physical action: block [bid] completes its next tile (the state is that of the conv machine). *)
Inductive tb_step native s g rows grid w x : nat -> tg_state -> tg_state -> Prop :=
| TbStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tb_tiles s g rows ->
    tb_tile_values native s g rows w x t value ->
    tb_step native s g rows grid w x bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tb_tile_outputs s g rows t value)++tg_log state|}.
Inductive tb_run native s g rows grid w x : list nat -> tg_state -> tg_state -> Prop :=
| TbRunDone : forall state,tb_run native s g rows grid w x [] state state
| TbRunStep : forall action actions state middle final,
    tb_step native s g rows grid w x action state middle ->
    tb_run native s g rows grid w x actions middle final ->
    tb_run native s g rows grid w x (action::actions) state final.
Definition tb_block_count s g rows grid bid :=
  if Nat.ltb bid (tb_tiles s g rows) then (tb_tiles s g rows-bid+grid-1)/grid else 0.
Definition tb_finished s g rows grid state :=
  forall bid,bid<grid -> tg_progress state bid=tb_block_count s g rows grid bid.
