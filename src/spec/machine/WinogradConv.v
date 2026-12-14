(** * Native machine for the fused FP32 Winograd F(2x2, 3x3) transposed convolution (#466).

    The reference scalar IR is unchanged. This optional native machine models
    the persistent kernel printed by emit/WinogradConvPrinter.v for the
    explicit Winograd source of a stride-1, 3x3, one-group 2D transposed
    convolution (bench/problems/kernelbench_conv_transpose_common/winograd.py):

      for r < rows { b = r / OC; oc = r mod OC;
        for p < OH*OW { (oh, ow) = (p / OW, p mod OW);
          y[r*OH*OW + p] = wg_output (patches of tile (oh/2, ow/2)) (filters of oc) IC (oh mod 2) (ow mod 2) } }

    where [wg_output] (spec/numerics/PolicyWinograd.v) is the strict FP32
    Winograd value: the input transform of the 4x4 patch of padded rows
    [2*(oh/2) .. 2*(oh/2)+3] (+0 outside the input), the weight transform of
    the flipped filter, one ascending FMA chain over the input channels per
    transform entry from +0, and the output transform at the output's position
    in its 2x2 tile.

    - a tile is one batch and a rectangle of [trows x tcols] 2x2 output tiles,
      all [OC] channels; worker [w] of [workers] (block [w / groups], thread
      group [w mod groups]) runs tiles [w, w+workers, ...];
    - every value a tile publishes is [wg_value] of its output: the kernel
      computes each transform entry and chain once per tile and channel, with
      the operations of the source, so its words are the source's words.

    No device or numerical premise is involved. The correspondence between the
    printed kernel and this machine is part of the external printer and
    backend boundary (docs/SOURCE_REFINEMENT_MODEL.md). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains PolicyWinograd.
Import ListNotations.
Open Scope nat_scope.

(** The shape: [OC] output and [IC] input channels, an [H x W] input and the low padding
    [P = 2 - p] of the equivalent direct convolution on each axis. *)
Record wg_shape := {wg_oc:nat; wg_ic:nat; wg_height:nat; wg_width:nat; wg_pad_h:nat; wg_pad_w:nat}.
Definition wg_out_h s := wg_height s+2*wg_pad_h s-2.
Definition wg_out_w s := wg_width s+2*wg_pad_w s-2.
Definition wg_plane s := wg_height s*wg_width s.
Definition wg_out_plane s := wg_out_h s*wg_out_w s.
(** Accepted shapes: positive channels and extents, padding at most 2 and at most the extent,
    and at least one output per axis. *)
Definition wg_shape_validb s :=
  Nat.ltb 0 (wg_oc s) && Nat.ltb 0 (wg_ic s) && Nat.ltb 0 (wg_height s) && Nat.ltb 0 (wg_width s) &&
  Nat.leb (wg_pad_h s) 2 && Nat.leb (wg_pad_w s) 2 && Nat.leb (wg_pad_h s) (wg_height s) &&
  Nat.leb (wg_pad_w s) (wg_width s) && Nat.ltb 2 (wg_height s+2*wg_pad_h s) && Nat.ltb 2 (wg_width s+2*wg_pad_w s).

(** The input word at padded coordinates [(r, c)] of channel [ic] of batch [b]; +0 outside. *)
Definition wg_input_at s (X:nat->Z) b ic r c : Z :=
  if Nat.leb (wg_pad_h s) r && Nat.ltb r (wg_pad_h s+wg_height s) &&
     Nat.leb (wg_pad_w s) c && Nat.ltb c (wg_pad_w s+wg_width s)
  then X (b*(wg_ic s*wg_plane s)+ic*wg_plane s+(r-wg_pad_h s)*wg_width s+(c-wg_pad_w s)) else 0%Z.
(** The 4x4 patch of tile [(ti, tj)] and the flipped filter [g[k][l] = w[ic, oc, 2-k, 2-l]]. *)
Definition wg_patch s X b ti tj ic i j := wg_input_at s X b ic (2*ti+i) (2*tj+j).
Definition wg_filter s (W:nat->Z) oc ic k l := W (ic*(wg_oc s*9)+oc*9+(8-(3*k+l))).
(** The declared word of output [idx = r*OH*OW + oh*OW + ow]. *)
Definition wg_value s W X (idx:nat) : Z :=
  let r:=idx/wg_out_plane s in let p:=idx mod wg_out_plane s in
  let oh:=p/wg_out_w s in let ow:=p mod wg_out_w s in
  wg_output (fun ic=>wg_patch s X (r/wg_oc s) (oh/2) (ow/2) ic) (fun ic=>wg_filter s W (r mod wg_oc s) ic)
    (wg_ic s) (oh mod 2) (ow mod 2).

(** ** Tiles *)
Record wg_geometry := {wq_trows:nat; wq_tcols:nat; wq_groups:nat}.
Definition wg_geometry_validb g := Nat.ltb 0 (wq_trows g) && Nat.ltb 0 (wq_tcols g) && Nat.ltb 0 (wq_groups g).
Definition wg_tiles_h s := (wg_out_h s+1)/2.
Definition wg_tiles_w s := (wg_out_w s+1)/2.
Definition wg_row_tiles s g := (wg_tiles_h s+wq_trows g-1)/wq_trows g.
Definition wg_col_tiles s g := (wg_tiles_w s+wq_tcols g-1)/wq_tcols g.
Definition wg_tiles_per_batch s g := wg_row_tiles s g*wg_col_tiles s g.
Definition wg_active_batches s rows := (rows+wg_oc s-1)/wg_oc s.
Definition wg_tiles s g rows := wg_active_batches s rows*wg_tiles_per_batch s g.
(** Tile [t]: the column group fastest, then the row group, then the batch. *)
Definition wg_tile_batch s g t := t/wg_tiles_per_batch s g.
Definition wg_tile_within s g t := t mod wg_tiles_per_batch s g.
Definition wg_tile_rgroup s g t := wg_tile_within s g t/wg_col_tiles s g.
Definition wg_tile_cgroup s g t := wg_tile_within s g t mod wg_col_tiles s g.
(** Slot [n = (((tr*TC + tc)*2 + p)*2 + q)]: output row [2*(rgroup*TR + tr) + p], column
    [2*(cgroup*TC + tc) + q]. *)
Definition wg_slots g := wq_trows g*wq_tcols g*4.
Definition wg_slot_oh s g t n := 2*(wg_tile_rgroup s g t*wq_trows g+n/4/wq_tcols g)+n/2 mod 2.
Definition wg_slot_ow s g t n := 2*(wg_tile_cgroup s g t*wq_tcols g+n/4 mod wq_tcols g)+n mod 2.
Definition wg_slot_activeb s g t n := Nat.ltb (wg_slot_oh s g t n) (wg_out_h s) && Nat.ltb (wg_slot_ow s g t n) (wg_out_w s).
Definition wg_slot_position s g t n := wg_slot_oh s g t n*wg_out_w s+wg_slot_ow s g t n.

(** ** Work items and the persistent launch *)
Definition wg_output_index s r p := r*wg_out_plane s+p.
(** The outputs a worker publishes for a tile: every active slot of every channel. *)
Definition wg_tile_outputs s g rows (W X:nat->Z) t : list (nat*Z) :=
  let b:=wg_tile_batch s g t in
  flat_map (fun oc=>flat_map (fun n=>
    let r:=b*wg_oc s+oc in let p:=wg_slot_position s g t n in
    if wg_slot_activeb s g t n && Nat.ltb r rows then [(wg_output_index s r p,wg_value s W X (wg_output_index s r p))] else [])
    (seq 0 (wg_slots g))) (seq 0 (wg_oc s)).
Definition wg_workers g grid := grid*wq_groups g.

(** Physical action: worker [w] completes its next tile (the state is that of the conv machine). *)
Inductive wg_machine_step s g rows grid W X : nat -> tg_state -> tg_state -> Prop :=
| WgStep : forall w state,
    w<wg_workers g grid ->
    let t:=tc_block_tile (wg_workers g grid) w (tg_progress state w) in
    t<wg_tiles s g rows ->
    wg_machine_step s g rows grid W X w state
      {|tg_progress:=tg_set_progress (tg_progress state) w (S (tg_progress state w));
        tg_log:=rev (wg_tile_outputs s g rows W X t)++tg_log state|}.
Inductive wg_run s g rows grid W X : list nat -> tg_state -> tg_state -> Prop :=
| WgRunDone : forall state,wg_run s g rows grid W X [] state state
| WgRunStep : forall action actions state middle final,
    wg_machine_step s g rows grid W X action state middle ->
    wg_run s g rows grid W X actions middle final ->
    wg_run s g rows grid W X (action::actions) state final.
Definition wg_worker_count s g rows grid w :=
  if Nat.ltb w (wg_tiles s g rows) then (wg_tiles s g rows-w+wg_workers g grid-1)/wg_workers g grid else 0.
Definition wg_finished s g rows grid state :=
  forall w,w<wg_workers g grid -> tg_progress state w=wg_worker_count s g rows grid w.
(** What a finished run publishes: every active output index exactly once, each with [word]. *)
Definition wg_outputs_source s rows (word:nat->Z) (state:tg_state) :=
  NoDup (map fst (tg_log state)) /\ Permutation (map fst (tg_log state)) (seq 0 (rows*wg_out_plane s)) /\
  forall idx v,In (idx,v) (tg_log state) -> v=word idx.
