(** The checked native recipe of a mapped split-TF32 GEMM stage (#433): the
    ordered GEMM recipe (GemmRecipe.v) whose source has the split body and no
    masked epilogue. Native selection must additionally match the immutable
    original source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
Import ListNotations.
Open Scope nat_scope.

Definition sg_recipe_splitb (recipe:gm_recipe) :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with GtSplitTf32,GtMaskNone=>true | _,_=>false end.
Definition sg_check_recipe (function:normalized_function) : option gm_recipe :=
  match gm_check_recipe function with
  | Some recipe=>if sg_recipe_splitb recipe then Some recipe else None
  | None=>None end.

(** The machine shape of a recipe for a row capacity. *)
Definition sg_recipe_shape (recipe:gm_recipe) rows_cap : gt_shape :=
  {|gt_rows_cap:=rows_cap;gt_columns:=gmd_columns (gmr_dims recipe);gt_pitch:=gmd_pitch (gmr_dims recipe);
    gt_arith:=gmr_arith recipe;gt_operands:=gm_layout (gm_form_of (gmr_syntax recipe)) (gmr_dims recipe);
    gt_mask:=gm_mask_of (gmr_syntax recipe)|}.

Theorem sg_check_recipe_sound : forall function recipe,sg_check_recipe function=Some recipe ->
  gm_check_recipe function=Some recipe /\ sg_recipe_splitb recipe=true.
Proof.
  intros function recipe Checked;unfold sg_check_recipe in Checked.
  destruct (gm_check_recipe function) as [found|];[|discriminate].
  destruct (sg_recipe_splitb found) eqn:Split;[|discriminate].
  injection Checked as <-;split;[reflexivity|exact Split].
Qed.
Theorem sg_recipe_shape_valid : forall recipe rows_cap,sg_recipe_splitb recipe=true ->
  sg_shape_validb (sg_recipe_shape recipe rows_cap)=true.
Proof.
  intros recipe rows_cap Split;unfold sg_recipe_splitb in Split;unfold sg_shape_validb,sg_recipe_shape;cbn [gt_arith gt_mask].
  destruct (gmr_arith recipe),(gm_mask_of (gmr_syntax recipe));try discriminate;reflexivity.
Qed.

(** The printed block tile: 128 x 128 outputs per block of eight warps, each
    warp 64 x 32 (four m16 tiles by four n8 tiles); K windows of 16 positions.
    The machine uses only [BM] and [BN]. *)
Definition sg_print_tile : gt_tile := {|gt_bm:=128;gt_bn:=128;gt_bk:=16;gt_wm:=64;gt_wn:=32;gt_lm:=4|}.
Definition sg_print_threads : nat := 256.

(** The printed tiles: [BM] in {128, 64} and [BN] in {128, 96, 64, 32}, every
    one with blocks of the same eight warps (two along M, four along N), each
    warp [BM/2 x BN/4] outputs ([BM/32] m16 tiles by [BN/32] n8 tiles). The
    machine uses only [BM] and [BN]; the warp fields are the nominal
    decomposition [64 x 32] that [gt_validb] accepts for every listed tile. A
    shape takes the first listed tile that is valid for it, so every shape the
    [128 x 128] tile accepts keeps that tile. *)
Definition sg_tile_of bm bn : gt_tile := {|gt_bm:=bm;gt_bn:=bn;gt_bk:=16;gt_wm:=64;gt_wn:=32;gt_lm:=4|}.
Definition sg_print_tiles : list gt_tile :=
  sg_print_tile :: map (fun p=>sg_tile_of (fst p) (snd p)) [(128,96);(128,64);(128,32);(64,128);(64,96);(64,64);(64,32)].
Definition sg_select_tile s : option gt_tile := find (sg_tile_validb s) sg_print_tiles.

Theorem sg_select_tile_sound : forall s t,sg_select_tile s=Some t -> sg_tile_validb s t=true /\ In t sg_print_tiles.
Proof.
  intros s t Selected;unfold sg_select_tile in Selected.
  destruct (find_some _ _ Selected) as [Member Valid];split;assumption.
Qed.
(** A shape that the [128 x 128] tile accepts selects it. *)
Theorem sg_select_tile_print_tile : forall s,sg_tile_validb s sg_print_tile=true -> sg_select_tile s=Some sg_print_tile.
Proof. intros s Valid;unfold sg_select_tile,sg_print_tiles;cbn [find];rewrite Valid;reflexivity. Qed.
(** Every printed tile has [BM] in {128, 64}, [BN] in {128, 96, 64, 32} and the K window 16. *)
Theorem sg_print_tiles_shape : forall t,In t sg_print_tiles ->
  (gt_bm t=128 \/ gt_bm t=64) /\ (gt_bn t=128 \/ gt_bn t=96 \/ gt_bn t=64 \/ gt_bn t=32) /\ gt_bk t=16.
Proof.
  intros t Member;cbn [sg_print_tiles map In fst snd] in Member.
  repeat (destruct Member as [<-|Member];[cbn;lia|]);contradiction.
Qed.
