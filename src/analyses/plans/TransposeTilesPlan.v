(** * Printer of the exact NCHW -> NHWC transpose kernel (#470).

    The launch [TP; GRID] of [contraction.ordered_fp32_conv] for a checked transpose source
    (analyses/transpose/TransposeSource.v): one block of 256 threads per worker of spec/machine/TransposeTiles.v,
    tiles of [TP] output rows (pixels of one image) and all [C] channels; [GRID] blocks.

    The printed kernel uses only static workgroup memory ([C x (TP+1)] words, at most 48 KiB, the A100 target
    contract of spec/target/Resources.v). Block [bid] runs tiles [bid, bid+GRID, ...]. Per tile:

    - warp [w] reads channels [w, w+8, ...] of the tile's [TP] pixels, 32 consecutive words per load (one image
      row of the NCHW input per channel), into row [c] of the workgroup words;
    - after a barrier, thread [e] of every 256 assembles four consecutive channels of one pixel and stores them
      with one 16-byte store when the output pointer allows, else word by word;
    - only rows below [rows] are read and written, and a barrier closes the tile.

    The kernel moves words and computes nothing on them, except for a rounded shape ([tt_rounded], the fused
    rounded NHWC layout): each loaded word is rounded once with [tf32-rna/v1] (the full graph, NaN select
    included, the word [tf32_rna_word]) before it is staged. The correspondence between this text and the machine
    is part of the external printer and backend boundary (docs/SOURCE_REFINEMENT_MODEL.md). Selection, which
    binds this text to a checked recipe of the immutable original source, is proved separately. Every other
    stage keeps the existing Winograd, phase and ordered convolution selections: this file only adds a printer
    and a selection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import TransposeTiles.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.transpose Require Import TransposeSource TransposeRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32ConvPlan.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.

Local Infix "+++" := (@app string) (right associativity, at level 60).

(** The request [TP; GRID]: [TP] a multiple of 32 in [32, 256] and a grid in [1, 65535]. *)
Record tt_launch := {tl_tile:nat; tl_grid:nat}.
Definition tt_requested (integers:list Z) : option tt_launch := match integers with
  | [tp;grid]=>
    if (32<=?tp)%Z && (tp<=?256)%Z && (Z.modulo tp 32=?0)%Z && (0<?grid)%Z && (grid<=?65535)%Z then
      Some {|tl_tile:=Z.to_nat tp;tl_grid:=Z.to_nat grid|}
    else None
  | _=>None end.
Definition tt_threads := 256.

(** ** The printed geometry
    A printable shape: a multiple of 8 channels, tiles inside one image ([TP] divides [P]), whole rounds of
    256 four-word groups, and [C x (TP+1)] workgroup words in the static 48 KiB. *)
Definition tt_row_words l := tl_tile l+1.
Definition tt_words s l := tt_channels s*tt_row_words l.
Definition tt_shape_printb (limit:nat) s l :=
  Nat.eqb (tt_channels s mod 8) 0 && Nat.eqb (tt_pixels s mod tl_tile l) 0 &&
  Nat.eqb ((tl_tile l*tt_channels s) mod 1024) 0 && Nat.leb (tt_words s l*4) limit.

Record tt_print_plan := {
  ttp_shape:tt_shape;
  ttp_launch:tt_launch;
  ttp_input:nat; ttp_output:nat; ttp_rows:nat;
  ttp_input_extent:Z; ttp_output_extent:Z
}.

Definition tt_ranges_checkb s := (tc_fast_z (tt_channels s*tt_pixels s+tt_channels s+tt_pixels s)<?4611686018427387904)%Z.
Definition tt_sizes_boundb s (upper:Z) :=
  ((upper-1)*tc_fast_z (tt_channels s*tt_pixels s)+tc_fast_z (tt_pixels s)+(upper-1)*tc_fast_z (tt_channels s)+
    tc_fast_z (tt_channels s*tt_pixels s)+tc_fast_z (tt_channels s)<?4611686018427387904)%Z.
Definition tt_bound_siteb (recipe:tt_recipe) (launch:tt_launch) (input_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=ttr_shape recipe in
  let batches:=(Z.to_nat (upper-1)+tt_pixels s-1)/tt_pixels s in
  Nat.eqb position (ttr_rows_position recipe) && Nat.eqb identity (wf_rows (ttr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tt_channels s)<=?output_extent)%Z &&
  tt_sizes_boundb s upper &&
  (tc_fast_z (batches*tt_channels s*tt_pixels s)<=?input_extent)%Z &&
  (* the kernel computes offsets, items and rows in I32 *)
  (input_extent<?2147483648)%Z && (output_extent<?2147483648)%Z &&
  (upper+tc_fast_z (tl_tile launch)+tc_fast_z (tl_grid launch)<?2147483648)%Z.
Definition tt_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option tt_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tt_check_recipe function,tt_requested integers with
    | Some recipe,Some launch=>
      let s:=ttr_shape recipe in
      let parameters:=decoded_function_parameters (ttr_decoded recipe) in
      if tt_origin_matchesb original recipe && nth (ttr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (ttr_input_position recipe),
        tc_parameter_extent function (ttr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some output_extent=>
        if tt_shape_printb (subgroup_origin_workgroup_bytes original) s launch && tt_ranges_checkb s &&
          Z.eqb block (tc_fast_z tt_threads) && Z.eqb grid (tc_fast_z (tl_grid launch)) &&
          existsb (tt_bound_siteb recipe launch input_extent output_extent) sites then
          Some {|ttp_shape:=s;ttp_launch:=launch;
            ttp_input:=fst (nth (ttr_input_position recipe) parameters (0%nat,ScalarType Index));
            ttp_output:=fst (nth (ttr_output_position recipe) parameters (0%nat,ScalarType Index));
            ttp_rows:=fst (nth (ttr_rows_position recipe) parameters (0%nat,ScalarType Index));
            ttp_input_extent:=input_extent;ttp_output_extent:=output_extent|}
        else None
      | _,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.

(** The transpose printer runs for a selected stage; every other stage keeps the Winograd selection
    (emit/WinogradConvPrinter.v), whose own fallbacks are the phase and ordered convolution selections. *)
Lemma tt_requested_length : forall integers launch,tt_requested integers=Some launch -> List.length integers=2%nat.
Proof. intros integers launch R;destruct integers as [|a [|b [|c rest]]];try discriminate;reflexivity. Qed.
Theorem tt_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  tt_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tt_check_recipe function=Some recipe /\
  tt_requested integers=Some (ttp_launch plan) /\
  tt_origin_matchesb original recipe=true /\ nth (ttr_output_position recipe) flags false=true /\
  ttp_shape plan=ttr_shape recipe /\ tt_ranges_checkb (ttr_shape recipe)=true /\
  exists block grid input_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=tc_fast_z tt_threads /\
  grid=tc_fast_z (tl_grid (ttp_launch plan)) /\
  tc_parameter_extent function (ttr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (ttr_output_position recipe)=Some output_extent /\
  existsb (tt_bound_siteb recipe (ttp_launch plan) input_extent output_extent) sites=true.
Proof.
  intros origin bits integers flags sites function plan Selected;unfold tt_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tt_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tt_requested integers) as [launch|] eqn:Requested;[|discriminate].
  destruct (tt_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (ttr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (ttr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  match type of Selected with (if ?gate then _ else _)=_=>destruct gate eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[[[Print Ranges] Block] Grid] Site].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,oe;repeat split;assumption.
Qed.
(** A requested launch has positive tile rows and grid. *)
Lemma tt_requested_positive : forall integers launch,tt_requested integers=Some launch ->
  (0<tl_tile launch)%nat /\ (0<tl_grid launch)%nat.
Proof.
  intros integers launch R;unfold tt_requested in R.
  destruct integers as [|tp [|grid rest]];try discriminate;destruct rest;try discriminate.
  destruct (_ && _) eqn:Gate;[|discriminate];injection R as <-.
  repeat rewrite Bool.andb_true_iff in Gate;cbn [tl_tile tl_grid].
  destruct Gate as [[[[T0 _] _] G0] _];apply Z.leb_le in T0;apply Z.ltb_lt in G0;lia.
Qed.
