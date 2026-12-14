(** * Native machine for the exact FP32 strided, padded, grouped transposed convolution by output phases (#453).

    The reference scalar IR is unchanged. This optional native machine models
    the persistent CUDA-core kernel printed by emit/OrderedPhaseConvPrinter.v
    for the strict FP32 gather form of a grouped transposed convolution
    (bench/problems/kernelbench_conv_transpose_common/workload.py with
    [rounded=False]):

      for r < rows { b = r / OC; oc = r mod OC; g = oc / OCg;
        for p < OP { acc = +0;
          for k < TERMS { acc = inside(p, k) ? fma(w[wi(oc, k)], x[xi(b, g, p, k)], acc) : acc };
          y[r*OP + p] = acc } }

    with [OC = G*OCg] output and [IC = G*ICg] input channels, [TERMS = ICg*TAPS]
    in the source term order [k = ic*TAPS + tap] over the flipped taps, and an
    absent term ([inside] false) skipped by [select]. Per group the window is
    that of the TF32 phase machine (spec/machine/Tf32PhaseConvContraction.v,
    #442) over the group shape [xq_group] (ICg input and OCg output channels):
    the presence test [tq_insideb], the input index [tq_input_index] of the
    group's input batch [b*G + g] and the reversed-tap weight index
    [tq_weight_index] inside the group's weight block.

    - sub-pixel decomposition: whether a term can be present at an output
      depends on the output only through its phase class [o mod step] on every
      axis ([xq_pos_phase]); the kernel contracts an output over the terms of
      its class in source order ([tq_phase_terms], the phase term map of #442),
      applying the same select-guarded FMA of each;
    - a tile is one block of [mblock] output channels inside one group, of one
      batch, one phase class [(rd, rh, rw)], one phase-domain depth plane [qd]
      and a rectangle of [trows] phase-domain rows by [cols] phase-domain
      columns: slot [n] is the output
      [(step_d*qd + rd, step_h*(qh0 + n/cols) + rh, step_w*(qw0 + n mod cols) + rw)].
      Block [bid] of [grid] blocks runs tiles [bid, bid+grid, ...];
    - every value a tile publishes is the chain of its output over the terms
      of the output's phase class from [+0]: the source's own FP32 FMA of every
      present term, in source order.

    No device or numerical premise is involved. The correspondence between the
    printed kernel and this machine is part of the external printer and
    backend boundary (docs/SOURCE_REFINEMENT_MODEL.md). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The shape: [G] groups of the group shape (OCg output and ICg input channels, the spatial axes). *)
Record xq_shape := {xq_groups:nat; xq_group:tq_shape}.
Definition xq_ocg s := tq_out_channels (xq_group s).
Definition xq_icg s := tq_in_channels (xq_group s).
Definition xq_oc s := xq_groups s*xq_ocg s.
Definition xq_ic s := xq_groups s*xq_icg s.
Definition xq_taps s := tq_taps (xq_group s).
Definition xq_terms s := tq_terms (xq_group s).
Definition xq_plane s := tq_plane (xq_group s).
Definition xq_out_plane s := tq_out_plane (xq_group s).
(** Accepted shapes: positive groups and channels, and valid axes. *)
Definition xq_shape_validb s :=
  let q:=xq_group s in
  Nat.ltb 0 (xq_groups s) && Nat.ltb 0 (xq_ocg s) && Nat.ltb 0 (xq_icg s) &&
  tq_axis_validb (tq_depth q) (tq_kernel_d q) (tq_step_d q) (tq_dilation_d q) (tq_out_d q) &&
  tq_axis_validb (tq_height q) (tq_kernel_h q) (tq_step_h q) (tq_dilation_h q) (tq_out_h q) &&
  tq_axis_validb (tq_width q) (tq_kernel_w q) (tq_step_w q) (tq_dilation_w q) (tq_out_w q).

(** The weight [[IC, OCg, taps]]: group [oc/OCg] owns [ICg*OCg*TAPS] words, read at the reversed tap
    of the group-local channel. *)
Definition xq_weight_index s oc k :=
  (oc/xq_ocg s)*(xq_icg s*xq_ocg s*xq_taps s)+tq_weight_index (xq_group s) (oc mod xq_ocg s) k.
(** The input [[B, IC, L...]]: the group's channels are the input batch [b*G + oc/OCg] of the group shape. *)
Definition xq_input_index s b oc p k := tq_input_index (xq_group s) (b*xq_groups s+oc/xq_ocg s) p k.

(** One source step: the FMA of a present term; an absent term keeps the accumulator. *)
Definition xq_step s (W X:nat->Z) b oc p (acc:Z) k : Z :=
  if tq_insideb (xq_group s) p k then fp32_fma_word (W (xq_weight_index s oc k)) (X (xq_input_index s b oc p k)) acc
  else acc.
(** The declared chain of output [(r, p)]: every term in source order from +0. *)
Definition xq_chain s W X r p : Z :=
  fold_left (xq_step s W X (r/xq_oc s) (r mod xq_oc s) p) (seq 0 (xq_terms s)) 0%Z.

(** ** Phases
    The phase class of an output position: its residues [o mod step] (depth outer), in the
    indexing of [tq_phase_rd], [tq_phase_rh] and [tq_phase_rw]. *)
Definition xq_pos_phase s p :=
  let q:=xq_group s in
  ((tq_pos_d q p mod tq_step_d q)*tq_step_h q+tq_pos_h q p mod tq_step_h q)*tq_step_w q+tq_pos_w q p mod tq_step_w q.
(** The chain the kernel runs: the same steps over the terms of the output's phase class. *)
Definition xq_phase_chain s W X r p : Z :=
  fold_left (xq_step s W X (r/xq_oc s) (r mod xq_oc s) p) (tq_phase_terms (xq_group s) (xq_pos_phase s p)) 0%Z.

(** ** Tiles *)
Record xq_geometry := {xg_mblock:nat; xg_cols:nat; xg_trows:nat}.
Definition xq_geometry_validb s g :=
  Nat.ltb 0 (xg_mblock g) && Nat.eqb (xq_ocg s mod xg_mblock g) 0 && Nat.ltb 0 (xg_cols g) && Nat.ltb 0 (xg_trows g).
Definition xq_slots g := xg_cols g*xg_trows g.
(** The phase domain of an axis has [ceil(out/step)] coordinates. *)
Definition xq_qd s := (tq_out_d (xq_group s)+tq_step_d (xq_group s)-1)/tq_step_d (xq_group s).
Definition xq_qh s := (tq_out_h (xq_group s)+tq_step_h (xq_group s)-1)/tq_step_h (xq_group s).
Definition xq_qw s := (tq_out_w (xq_group s)+tq_step_w (xq_group s)-1)/tq_step_w (xq_group s).
Definition xq_phases s := tq_phases (xq_group s).
Definition xq_mblocks s g := xq_oc s/xg_mblock g.
Definition xq_col_tiles s g := (xq_qw s+xg_cols g-1)/xg_cols g.
Definition xq_row_tiles s g := (xq_qh s+xg_trows g-1)/xg_trows g.
(** Tiles of one batch: the phase class fastest, then column segment, row group and phase-domain plane. *)
Definition xq_tiles_per_batch s g := xq_qd s*xq_row_tiles s g*xq_col_tiles s g*xq_phases s.
Definition xq_active_batches s rows := (rows+xq_oc s-1)/xq_oc s.
Definition xq_tiles s g rows := xq_active_batches s rows*xq_tiles_per_batch s g*xq_mblocks s g.
(** Tile [t]: channel block [t mod MB] fastest, then the batch and the in-batch tile of [t / MB]. *)
Definition xq_tile_mblock s g t := t mod xq_mblocks s g.
Definition xq_tile_rest s g t := t/xq_mblocks s g.
Definition xq_tile_batch s g t := xq_tile_rest s g t/xq_tiles_per_batch s g.
Definition xq_tile_within s g t := xq_tile_rest s g t mod xq_tiles_per_batch s g.
Definition xq_tile_phase s g t := xq_tile_within s g t mod xq_phases s.
Definition xq_tile_spatial s g t := xq_tile_within s g t/xq_phases s.
Definition xq_tile_cseg s g t := xq_tile_spatial s g t mod xq_col_tiles s g.
Definition xq_tile_rgroup s g t := (xq_tile_spatial s g t/xq_col_tiles s g) mod xq_row_tiles s g.
Definition xq_tile_plane s g t := (xq_tile_spatial s g t/xq_col_tiles s g)/xq_row_tiles s g.
(** The output coordinates of slot [n]. *)
Definition xq_slot_od s g t :=
  tq_step_d (xq_group s)*xq_tile_plane s g t+tq_phase_rd (xq_group s) (xq_tile_phase s g t).
Definition xq_slot_oh s g t n :=
  tq_step_h (xq_group s)*(xq_tile_rgroup s g t*xg_trows g+n/xg_cols g)+tq_phase_rh (xq_group s) (xq_tile_phase s g t).
Definition xq_slot_ow s g t n :=
  tq_step_w (xq_group s)*(xq_tile_cseg s g t*xg_cols g+n mod xg_cols g)+tq_phase_rw (xq_group s) (xq_tile_phase s g t).
Definition xq_slot_activeb s g t n :=
  Nat.ltb (xq_slot_od s g t) (tq_out_d (xq_group s)) && Nat.ltb (xq_slot_oh s g t n) (tq_out_h (xq_group s)) &&
  Nat.ltb (xq_slot_ow s g t n) (tq_out_w (xq_group s)).
Definition xq_slot_position s g t n :=
  (xq_slot_od s g t*tq_out_h (xq_group s)+xq_slot_oh s g t n)*tq_out_w (xq_group s)+xq_slot_ow s g t n.
Definition xq_tile_channel s g t m := xq_tile_mblock s g t*xg_mblock g+m.

(** ** Work items and the persistent launch *)
Definition xq_output_index s r p := r*xq_out_plane s+p.
(** The outputs a block publishes for a tile: the phase chain of every active slot of every row. *)
Definition xq_tile_outputs s g rows (W X:nat->Z) t : list (nat*Z) :=
  let b:=xq_tile_batch s g t in
  flat_map (fun m=>flat_map (fun n=>
    let r:=b*xq_oc s+xq_tile_channel s g t m in let p:=xq_slot_position s g t n in
    if xq_slot_activeb s g t n && Nat.ltb r rows then [(xq_output_index s r p,xq_phase_chain s W X r p)] else [])
    (seq 0 (xq_slots g))) (seq 0 (xg_mblock g)).

(** Physical action: block [bid] completes its next tile (the state is that of the conv machine). *)
Inductive xq_machine_step s g rows grid W X : nat -> tg_state -> tg_state -> Prop :=
| XqStep : forall bid state,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<xq_tiles s g rows ->
    xq_machine_step s g rows grid W X bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (xq_tile_outputs s g rows W X t)++tg_log state|}.
Inductive xq_run s g rows grid W X : list nat -> tg_state -> tg_state -> Prop :=
| XqRunDone : forall state,xq_run s g rows grid W X [] state state
| XqRunStep : forall action actions state middle final,
    xq_machine_step s g rows grid W X action state middle ->
    xq_run s g rows grid W X actions middle final ->
    xq_run s g rows grid W X (action::actions) state final.
Definition xq_block_count s g rows grid bid :=
  if Nat.ltb bid (xq_tiles s g rows) then (xq_tiles s g rows-bid+grid-1)/grid else 0.
Definition xq_finished s g rows grid state :=
  forall bid,bid<grid -> tg_progress state bid=xq_block_count s g rows grid bid.
(** What a finished run publishes: every active output index exactly once, each with [word]. *)
Definition xq_outputs_source s rows (word:nat->Z) (state:tg_state) :=
  NoDup (map fst (tg_log state)) /\ Permutation (map fst (tg_log state)) (seq 0 (rows*xq_out_plane s)) /\
  forall idx v,In (idx,v) (tg_log state) -> v=word idx.
