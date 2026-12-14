(** * Balanced last-wave schedule of the ordered FP32 tiled GEMM.

    The machine of spec/machine/OrderedTileGemm.v has one block per
    [BM x BN] output tile. When the tile count is not a multiple of the
    resident block count, the last wave leaves most SMs idle. This optional
    machine models the kernel printed by emit/OrderedTileGemmBalancedPrinter.v:
    one launch whose first blocks are full tiles and whose last blocks are
    smaller tiles, so the work of the last wave is cut finer.

    The output rows are split at [R1 = r1 * BM1]:

    - the top region, rows [0, R1), is the machine of OrderedTileGemm.v on the
      shape with [R1] rows and the tile [t1];
    - the bottom region, rows [R1, M), is the same machine on the shape with
      [M - R1] rows and the tile [t2], over the A view shifted by [R1 * P]
      words (a row-major A, so bottom row [r'] is row [R1 + r']); its published
      indices are shifted by [R1 * N].

    The grid is the top grid followed by the bottom grid; both tiles have the
    same thread count. Every output is still one thread's full k-ascending
    chain: the inner chain, the windows and the register tile of a block are
    those of OrderedTileGemm.v unchanged. Only the unmasked, row-major-A,
    unbatched form is modelled; a transposed or batched A, a batched B tiling
    or a masked epilogue are refused by [gb_validb].

    One machine action is a thread publishing all of its outputs, as there.
    Shared-memory copies, barriers, register fragments, the block's dispatch on
    its index and the absolute (rather than region-relative) row arithmetic of
    the printed kernel are inside the external printer/backend correspondence
    boundary (docs/SOURCE_REFINEMENT_MODEL.md). No device premise is involved. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** The first row of the bottom region. *)
Definition gb_split t1 (r1:nat) := r1*gt_bm t1.
(** The two regions: same columns, pitch, arithmetic and operands, fewer rows. *)
Definition gb_top (s:gt_shape) t1 r1 : gt_shape :=
  {|gt_rows_cap:=gb_split t1 r1;gt_columns:=gt_columns s;gt_pitch:=gt_pitch s;gt_arith:=gt_arith s;
    gt_operands:=gt_operands s;gt_mask:=gt_mask s|}.
Definition gb_bottom (s:gt_shape) t1 r1 : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap s-gb_split t1 r1;gt_columns:=gt_columns s;gt_pitch:=gt_pitch s;gt_arith:=gt_arith s;
    gt_operands:=gt_operands s;gt_mask:=gt_mask s|}.
Definition gb_grid s t1 t2 r1 := gt_grid (gb_top s t1 r1) t1+gt_grid (gb_bottom s t1 r1) t2.
(** The bottom region reads A from [R1] rows further on. *)
Definition gb_bottom_a s t1 r1 (A:nat->Z) : nat->Z := fun i=>A (i+gb_split t1 r1*gt_pitch s).

(** Accepted schedules: an unmasked, unbatched, row-major-A shape; each region a valid tile
    geometry (the top with at least one full tile row); equal thread counts. *)
Definition gb_validb s t1 t2 r1 :=
  (0<?r1) && gt_validb (gb_top s t1 r1) t1 && gt_validb (gb_bottom s t1 r1) t2 &&
  Nat.eqb (gt_threads t1) (gt_threads t2) &&
  negb (gt_a_transposed (gt_operands s)) && negb (gt_a_batched (gt_operands s)) &&
  Nat.eqb (gt_batch_rows (gt_operands s)) 0 && (match gt_mask s with GtMaskNone=>true | _=>false end).

(** Publication of one thread of block [tile]: the top region's blocks come first. *)
Definition gb_thread_outputs s t1 t2 r1 (A B:nat->Z) rows kact tile tid : list (nat*Z) :=
  if tile<?gt_grid (gb_top s t1 r1) t1
  then gt_thread_outputs (gb_top s t1 r1) t1 A B (Nat.min rows (gb_split t1 r1)) kact tile tid
  else map (fun p=>(fst p+gb_split t1 r1*gt_columns s,snd p))
    (gt_thread_outputs (gb_bottom s t1 r1) t2 (gb_bottom_a s t1 r1 A) B (rows-gb_split t1 r1) kact
      (tile-gt_grid (gb_top s t1 r1) t1) tid).

Inductive gb_machine_step s t1 t2 r1 A B rows kact : nat*nat -> gt_state -> gt_state -> Prop :=
| GbStep : forall tile tid state,
    tile<gb_grid s t1 t2 r1 -> tid<gt_threads t1 -> gt_done state tile tid=false ->
    gb_machine_step s t1 t2 r1 A B rows kact (tile,tid) state
      {|gt_done:=gt_mark (gt_done state) tile tid;
        gt_log:=rev (gb_thread_outputs s t1 t2 r1 A B rows kact tile tid)++gt_log state|}.
Inductive gb_run s t1 t2 r1 A B rows kact : list (nat*nat) -> gt_state -> gt_state -> Prop :=
| GbRunDone : forall state,gb_run s t1 t2 r1 A B rows kact [] state state
| GbRunStep : forall action actions state middle final,
    gb_machine_step s t1 t2 r1 A B rows kact action state middle ->
    gb_run s t1 t2 r1 A B rows kact actions middle final ->
    gb_run s t1 t2 r1 A B rows kact (action::actions) state final.
Definition gb_finished s t1 t2 r1 state :=
  forall tile tid,tile<gb_grid s t1 t2 r1 -> tid<gt_threads t1 -> gt_done state tile tid=true.
