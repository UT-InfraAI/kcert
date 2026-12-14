(** The checked native recipe of a mapped single-pass TF32 GEMM stage for the
    A100 [mma.sync] kernel (spec/machine/Tf32MmaGemm.v): the ordered GEMM
    recipe (GemmRecipe.v) whose source has the single-TF32 body, a row-major
    A (its rows possibly batched, #425: the K slices of a split-K partials
    source) or an unbatched transposed A (#1333: A[k*P + r], the NT and TT
    layouts), and no mask or a triangular mask (#1334: [GtMaskUpper],
    [GtMaskLower]; the masked outputs publish [+0]). Native selection must
    additionally match the immutable original source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
Import ListNotations.
Open Scope nat_scope.

Definition tm_recipe_singleb (recipe:gm_recipe) :=
  match gmr_arith recipe with
  | GtTf32=>let f:=gm_form_of (gmr_syntax recipe) in negb (gf_at f && (gf_batched f || gf_ab f))
  | _=>false end.
(** A recipe without a mask: the stages whose relation is the chain itself (the mixed pipeline's single-pass
    stage). *)
Definition tm_recipe_unmaskedb (recipe:gm_recipe) :=
  match gm_mask_of (gmr_syntax recipe) with GtMaskNone=>true | _=>false end.
Definition tm_check_recipe (function:normalized_function) : option gm_recipe :=
  match gm_check_recipe function with
  | Some recipe=>if tm_recipe_singleb recipe then Some recipe else None
  | None=>None end.

(** The printed block tile rows. *)
Definition tm_print_bm : nat := 128.
(** Per-batch tile rows: a batched layout whose batch the printed [BM] does not divide is tiled batch by batch
    ([gt_batch_shift]); every other layout is the source's. *)
Definition tm_layout (o:gt_layout) : gt_layout :=
  if Nat.ltb 0 (gt_batch_rows o) && negb (Nat.eqb (gt_batch_rows o mod tm_print_bm) 0) then
    {|gt_a_transposed:=gt_a_transposed o;gt_b_transposed:=gt_b_transposed o;gt_b_pitch:=gt_b_pitch o;
      gt_batch_rows:=gt_batch_rows o;gt_batch_stride:=gt_batch_stride o;gt_a_batched:=gt_a_batched o;
      gt_a_batch_stride:=gt_a_batch_stride o;gt_batch_shift:=true|}
  else o.
(** [tm_layout] keeps every operand index: it changes the tiling only. *)
Theorem tm_layout_indices : forall o,
  gt_a_transposed (tm_layout o)=gt_a_transposed o /\ gt_b_transposed (tm_layout o)=gt_b_transposed o /\
  gt_b_pitch (tm_layout o)=gt_b_pitch o /\ gt_batch_rows (tm_layout o)=gt_batch_rows o /\
  gt_batch_stride (tm_layout o)=gt_batch_stride o /\ gt_a_batched (tm_layout o)=gt_a_batched o /\
  gt_a_batch_stride (tm_layout o)=gt_a_batch_stride o.
Proof. intros o;unfold tm_layout;destruct (_ && _);repeat split;reflexivity. Qed.

(** A shape with the layout of [tm_layout]: the same chains and outputs (the tiling only changes). *)
Definition tm_relayout (s:gt_shape) : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap s;gt_columns:=gt_columns s;gt_pitch:=gt_pitch s;gt_arith:=gt_arith s;
    gt_operands:=tm_layout (gt_operands s);gt_mask:=gt_mask s|}.
Theorem tm_relayout_chain : forall s A B kact r c,gt_chain (tm_relayout s) A B kact r c=gt_chain s A B kact r c.
Proof.
  intros s A B kact r c;destruct (tm_layout_indices (gt_operands s)) as (E1&E2&E3&E4&E5&E6&E7).
  unfold gt_chain,gt_step,gt_a_index,gt_b_index,gt_b_inner,tm_relayout;cbn [gt_operands gt_arith gt_pitch gt_columns].
  rewrite E1,E2,E3,E4,E5,E6,E7;reflexivity.
Qed.
Theorem tm_relayout_output : forall s A B kact r c,gt_output (tm_relayout s) A B kact r c=gt_output s A B kact r c.
Proof. intros s A B kact r c;unfold gt_output;cbn [gt_mask tm_relayout];rewrite tm_relayout_chain;reflexivity. Qed.

(** The machine shape of a recipe for a row capacity. *)
Definition tm_recipe_shape (recipe:gm_recipe) rows_cap : gt_shape :=
  {|gt_rows_cap:=rows_cap;gt_columns:=gmd_columns (gmr_dims recipe);gt_pitch:=gmd_pitch (gmr_dims recipe);
    gt_arith:=gmr_arith recipe;gt_operands:=tm_layout (gm_layout (gm_form_of (gmr_syntax recipe)) (gmr_dims recipe));
    gt_mask:=gm_mask_of (gmr_syntax recipe)|}.

Theorem tm_check_recipe_sound : forall function recipe,tm_check_recipe function=Some recipe ->
  gm_check_recipe function=Some recipe /\ tm_recipe_singleb recipe=true.
Proof.
  intros function recipe Checked;unfold tm_check_recipe in Checked.
  destruct (gm_check_recipe function) as [found|];[|discriminate].
  destruct (tm_recipe_singleb found) eqn:Single;[|discriminate].
  injection Checked as <-;split;[reflexivity|exact Single].
Qed.
Theorem tm_recipe_shape_valid : forall recipe rows_cap,tm_recipe_singleb recipe=true ->
  tm_shape_validb (tm_recipe_shape recipe rows_cap)=true.
Proof.
  intros recipe rows_cap Single;unfold tm_recipe_singleb in Single;unfold tm_shape_validb,tm_recipe_shape;cbn [gt_arith gt_mask].
  destruct (gmr_arith recipe);try discriminate;reflexivity.
Qed.

(** The printed block tile: 128 x 128 outputs per block of four warps, each
    warp 64 x 64 (four m16 tiles by eight n8 tiles); K windows of 32
    positions. The machine uses only [BM] and [BN]. *)
Definition tm_print_tile : gt_tile := {|gt_bm:=tm_print_bm;gt_bn:=128;gt_bk:=32;gt_wm:=64;gt_wn:=64;gt_lm:=4|}.
Definition tm_print_threads : nat := 128.
(** The narrow printed tile, for sources of fewer than 128 columns (head dimensions 64 and 96): 128 x 64
    outputs per block of four warps (two by two), each warp 64 x 32 (four m16 tiles by four n8 tiles). The
    tile of a shape is the narrow one exactly when the wide one does not fit its columns ([gt_validb] needs
    [BN <= N]), so every shape the wide tile accepts keeps it. *)
Definition tm_print_tile_narrow : gt_tile := {|gt_bm:=tm_print_bm;gt_bn:=64;gt_bk:=32;gt_wm:=64;gt_wn:=32;gt_lm:=4|}.
Definition tm_tile_of (s:gt_shape) : gt_tile :=
  if Nat.ltb (gt_columns s) (gt_bn tm_print_tile) then tm_print_tile_narrow else tm_print_tile.
(** Both printed tiles have blocks of [tm_print_threads] threads. *)
Theorem tm_tile_of_threads : forall s,gt_threads (tm_tile_of s)=tm_print_threads.
Proof. intros s;unfold tm_tile_of;destruct (Nat.ltb _ _);reflexivity. Qed.
(** A shape the wide tile accepts keeps it. *)
Theorem tm_tile_of_wide : forall s,sg_tile_validb s tm_print_tile=true -> tm_tile_of s=tm_print_tile.
Proof.
  intros s Valid;unfold tm_tile_of.
  destruct (Nat.ltb_spec (gt_columns s) (gt_bn tm_print_tile)) as [Narrow|];[|reflexivity].
  assert (Columns:(gt_bn tm_print_tile<=?gt_columns s)=true).
  { unfold sg_tile_validb,gt_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid;tauto. }
  apply Nat.leb_le in Columns;lia.
Qed.

(** Optional native schedules for a checked single-pass GEMM. [TmTileSetup] (#1404) prints the default kernel with
    its per-thread setup inside each vx path's tile loop (emit/Tf32MmaGemmPrinter.v, [tm_tile_local]); it applies to
    the plain kernels (not the epilogue pass) of a transposed B with K windows of 32 (an A pitch of at least 16384).
    [TmWide256] (#1362, "wide-128x256") prints a 128 x 256 output tile of eight 64 x 64 warps (256 threads) with K
    windows of 32 through three shared-memory stages (four would need 196 KB): the plain kernels (split-K partials) of
    a row-major A and a transposed B with an A pitch of at least 16384, at least 256 columns, no mask, and rows per
    batch (or, unbatched, a row capacity) that 128 divides, so a tile never needs per-batch tile rows.
    [TmStagedCs] (#1339, "staged-cs") keeps the default tile and machine; only the printed stores of a fully owned
    tile change (shared-memory staging and [st.global.cs.v4], emit/Tf32MmaGemmPrinter.v). A request names one
    schedule, so staged-cs never combines with tile-setup or wide-128x256. [TmSmall64] (#1472 S2, "small-64x64w2")
    prints a 64 x 64 output tile of two 64 x 32 warps side by side (64 threads; the warp tile of the narrow tile), for
    sources whose 128 x 128 tiles are too few for the A100's 108 multiprocessors (L3 #28's 394-row projections): the
    plain kernels (not the epilogue pass), no mask, and, for batched rows, rows per batch that 64 divides. Rows and
    columns of at least 64 are the tile's [gt_validb]. *)
Inductive tm_schedule := TmDefault | TmTail128 | TmSteadyPeel | TmTileSetup | TmWide256 | TmStagedCs | TmSmall64.
Definition tm_parse_schedule (names:list string) : option tm_schedule :=
  match names with
  | [] => Some TmDefault
  | [name] => if String.eqb name "tail-128x128" then Some TmTail128
              else if String.eqb name "steady-peel" then Some TmSteadyPeel
              else if String.eqb name "tile-setup" then Some TmTileSetup
              else if String.eqb name "wide-128x256" then Some TmWide256
              else if String.eqb name "staged-cs" then Some TmStagedCs
              else if String.eqb name "small-64x64w2" then Some TmSmall64 else None
  | _ => None
  end.
Definition tm_tail_tile : gt_tile :=
  {|gt_bm:=128; gt_bn:=128; gt_bk:=32; gt_wm:=64; gt_wn:=32; gt_lm:=4|}.
(** The [TmWide256] tile: 128 x 256 outputs per block of eight warps (two by four), each warp 64 x 64. *)
Definition tm_wide_tile : gt_tile :=
  {|gt_bm:=128; gt_bn:=256; gt_bk:=32; gt_wm:=64; gt_wn:=64; gt_lm:=4|}.
(** The [TmSmall64] tile: 64 x 64 outputs per block of two warps (one by two), each warp 64 x 32 (four m16 tiles by
    four n8 tiles). *)
Definition tm_small_tile : gt_tile :=
  {|gt_bm:=64; gt_bn:=64; gt_bk:=32; gt_wm:=64; gt_wn:=32; gt_lm:=4|}.
Definition tm_schedule_tile schedule s :=
  match schedule with TmTail128=>tm_tail_tile | TmWide256=>tm_wide_tile | TmSmall64=>tm_small_tile | _=>tm_tile_of s end.
Definition tm_schedule_eligibleb schedule (epilogue:bool) (s:gt_shape) :=
  let o:=gt_operands s in
  match schedule with
  | TmDefault=>true
  | TmTail128=>negb epilogue && gt_a_batched o && gt_b_transposed o &&
      Nat.eqb (gt_batch_rows o) 128 && Nat.leb 16384 (gt_pitch s) && Nat.leb 256 (gt_columns s)
  | TmSteadyPeel=>Nat.leb 1024 (gt_rows_cap s) && Nat.leb 8192 (gt_pitch s) && Nat.ltb (gt_pitch s) 16384
  | TmTileSetup=>negb epilogue && gt_b_transposed o && Nat.leb 16384 (gt_pitch s)
  | TmWide256=>negb epilogue && gt_b_transposed o && negb (gt_a_transposed o) &&
      (match gt_mask s with GtMaskNone=>true | _=>false end) &&
      Nat.leb 16384 (gt_pitch s) && Nat.leb 256 (gt_columns s) &&
      (if Nat.eqb (gt_batch_rows o) 0 then Nat.eqb (gt_rows_cap s mod 128) 0 else Nat.eqb (gt_batch_rows o mod 128) 0)
  | TmStagedCs=>negb epilogue && Nat.leb 128 (gt_columns s) &&
      match gt_mask s with GtMaskNone=>true | _=>false end
  | TmSmall64=>negb epilogue && (match gt_mask s with GtMaskNone=>true | _=>false end) &&
      Nat.eqb (gt_batch_rows o mod gt_bm tm_small_tile) 0
  end.
(** The wide tile has eight warps. *)
Theorem tm_wide_tile_threads : gt_threads tm_wide_tile=256.
Proof. reflexivity. Qed.
(** The small tile has two warps, one warp row: the printed guarded kernel folds every fragment of each warp (the lean
    guard roles of Tf32MmaGemmOperandBits.v need two warp rows). *)
Theorem tm_small_tile_threads : gt_threads tm_small_tile=64.
Proof. reflexivity. Qed.
Theorem tm_small_tile_warps : gt_warps_m tm_small_tile=1 /\ gt_warps_n tm_small_tile=2.
Proof. split;reflexivity. Qed.
(** A shape the small tile accepts has at least 64 rows and 64 columns. Its layout is still [tm_layout]'s (per-batch
    tile rows when 128 does not divide the batch rows): the machine's per-batch tiling is generic in [BM], and with the
    64 | RB of [tm_schedule_eligibleb] no batch's last tile is shifted. *)
Theorem tm_small_tile_valid_bounds : forall s,sg_tile_validb s tm_small_tile=true ->
  64<=gt_rows_cap s /\ 64<=gt_columns s.
Proof.
  intros s Valid.
  assert (Bounds:(gt_bm tm_small_tile<=?gt_rows_cap s)=true /\ (gt_bn tm_small_tile<=?gt_columns s)=true).
  { unfold sg_tile_validb,gt_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid;tauto. }
  destruct Bounds as [Rows Columns];apply Nat.leb_le in Rows;apply Nat.leb_le in Columns;split;[exact Rows|exact Columns].
Qed.

(** With [stages] pipeline stages, a peeled window issues its prefetch [stages - 1] windows ahead: three with the
    four stages of every tile but the wide one, two with its three. The drain resumes at the first unproved
    prefetch. *)
Lemma tm_steady_prefetch_full_stages : forall stages full w,
  w < full - (stages-1) -> w + (stages-1) < full.
Proof. intros;lia. Qed.
Lemma tm_steady_prefetch_full : forall full w,
  w < full - 3 -> w + 3 < full.
Proof. intros;lia. Qed.
Lemma tm_steady_drain_partition : forall full windows,
  full <= windows ->
  full - 3 <= windows - 1 /\
  seq 0 (windows-1) = seq 0 (full-3) ++ seq (full-3) (windows-1-(full-3)).
Proof.
 intros full windows B;assert (Cut:full-3<=windows-1) by lia.
 split;[exact Cut|]. replace (windows-1) with ((full-3)+(windows-1-(full-3))) at 1 by lia.
 rewrite seq_app;reflexivity.
Qed.
