(** * Launch plan and geometry for fused FP32 Winograd F(2x2, 3x3) convolution
      (#1706 Wave 2).

    Extracted from the retired legacy printer emit/WinogradConvPrinter.v.
    This module prints no synchronization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import WinogradTemplate WinogradRecipe.
From Kcert.Analyses.plans Require Import Tf32ConvPlan.
Import ListNotations.
Open Scope nat_scope.

Record wq_launch := {wl_trows:nat; wl_groups:nat; wl_grid:nat}.
Definition wq_requested (integers:list Z) : option wq_launch := match integers with
  | [tr;groups;grid]=>
    if (0<?tr)%Z && (tr<=?32)%Z && (0<?groups)%Z && (groups<=?2)%Z && (0<?grid)%Z && (grid<=?65535)%Z then
      Some {|wl_trows:=Z.to_nat tr;wl_groups:=Z.to_nat groups;wl_grid:=Z.to_nat grid|}
    else None
  | _=>None end.
Definition wq_threads l := 256*wl_groups l.
Definition wq_geometry l : wg_geometry := {|wq_trows:=wl_trows l;wq_tcols:=32/wl_trows l;wq_groups:=wl_groups l|}.

Definition wq_kc := 8.
Definition wq_lead s := (4-wg_pad_w s mod 4) mod 4.
Definition wq_prows l := 2*wl_trows l+2.
Definition wq_pcols s l := (2*(32/wl_trows l)+2+wq_lead s+3)/4*4.
Definition wq_stage_words s l := wq_kc*wq_prows l*wq_pcols s l.
Definition wq_entry_words := 16*wq_kc*32.
Definition wq_ms_o := 36.
Definition wq_ms_x := 16*wq_ms_o+16.
Definition wq_ms_words := 16*wq_ms_x.
Definition wq_words s l := 2*wq_stage_words s l+2*wq_entry_words.
Definition wq_launch_printb (l:wq_launch) :=
  Nat.eqb (wl_groups l) 1 && Nat.eqb (32 mod wl_trows l) 0 && Nat.eqb ((32/wl_trows l) mod 2) 0.
Definition wq_shape_printb (s:wg_shape) :=
  Nat.eqb (wg_oc s) 32 && Nat.eqb (wg_ic s mod wq_kc) 0 && Nat.eqb (wg_height s mod 2) 0 && Nat.eqb (wg_width s mod 4) 0.
Definition wq_shared_validb (limit:nat) s l :=
  Nat.leb (wq_words s l*4) limit && Nat.leb wq_ms_words (2*wq_entry_words+wq_stage_words s l).

Record wq_print_plan := {
  wqp_shape:wg_shape;
  wqp_launch:wq_launch;
  wqp_input:nat; wqp_weight:nat; wqp_output:nat; wqp_rows:nat;
  wqp_input_extent:Z; wqp_weight_extent:Z; wqp_output_extent:Z
}.

Definition wq_ranges_checkb s :=
  (tc_fast_z (wg_oc s*9*wg_ic s+wg_ic s*wg_plane s+wg_out_plane s+wg_height s*wg_width s+wg_out_w s+wg_height s+
    wg_width s+16)<?4611686018427387904)%Z.
Definition wq_sizes_boundb s (upper:Z) :=
  ((upper-1)*tc_fast_z (wg_ic s*wg_plane s)+(upper-1)*tc_fast_z (wg_out_plane s)+2*tc_fast_z (wg_oc s*9*wg_ic s)+64
    <?4611686018427387904)%Z.
Definition wq_bound_siteb (recipe:wg_recipe) (launch:wq_launch) (input_extent weight_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=wgr_shape recipe in
  let batches:=wg_active_batches s (Z.to_nat (upper-1)) in
  Nat.eqb position (wgr_rows_position recipe) && Nat.eqb identity (wf_rows (wgr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (wg_out_plane s)<=?output_extent)%Z &&
  wq_sizes_boundb s upper &&
  (tc_fast_z (batches*wg_ic s*wg_plane s)<=?input_extent)%Z &&
  (tc_fast_z (wg_ic s*wg_oc s*9)<=?weight_extent)%Z &&
  (input_extent<?2147483648)%Z && (weight_extent<?2147483648)%Z && (output_extent<?2147483648)%Z &&
  (tc_fast_z (batches*wg_tiles_per_batch s (wq_geometry launch))+tc_fast_z (wl_grid launch)<?2147483648)%Z.
Definition wq_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option wq_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match wg_check_recipe function,wq_requested integers with
    | Some recipe,Some launch=>
      let s:=wgr_shape recipe in
      let parameters:=decoded_function_parameters (wgr_decoded recipe) in
      if wg_origin_matchesb original recipe && nth (wgr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (wgr_input_position recipe),
        tc_parameter_extent function (wgr_weight_position recipe),tc_parameter_extent function (wgr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        if wg_geometry_validb (wq_geometry launch) && wq_launch_printb launch && wq_shape_printb s &&
          wq_shared_validb (subgroup_origin_workgroup_bytes original) s launch && wq_ranges_checkb s &&
          Z.eqb block (tc_fast_z (wq_threads launch)) && Z.eqb grid (tc_fast_z (wl_grid launch)) &&
          existsb (wq_bound_siteb recipe launch input_extent weight_extent output_extent) sites then
          Some {|wqp_shape:=s;wqp_launch:=launch;
            wqp_input:=fst (nth (wgr_input_position recipe) parameters (0%nat,ScalarType Index));
            wqp_weight:=fst (nth (wgr_weight_position recipe) parameters (0%nat,ScalarType Index));
            wqp_output:=fst (nth (wgr_output_position recipe) parameters (0%nat,ScalarType Index));
            wqp_rows:=fst (nth (wgr_rows_position recipe) parameters (0%nat,ScalarType Index));
            wqp_input_extent:=input_extent;wqp_weight_extent:=weight_extent;wqp_output_extent:=output_extent|}
        else None
      | _,_,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.

Lemma wq_requested_length : forall integers launch,wq_requested integers=Some launch -> List.length integers=3%nat.
Proof. intros integers launch R;destruct integers as [|a [|b [|c [|d rest]]]];try discriminate;reflexivity. Qed.

Theorem wq_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  wq_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ wg_check_recipe function=Some recipe /\
  wq_requested integers=Some (wqp_launch plan) /\
  wg_origin_matchesb original recipe=true /\ nth (wgr_output_position recipe) flags false=true /\
  wqp_shape plan=wgr_shape recipe /\ wg_geometry_validb (wq_geometry (wqp_launch plan))=true /\
  wq_ranges_checkb (wgr_shape recipe)=true /\
  exists block grid input_extent weight_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=tc_fast_z (wq_threads (wqp_launch plan)) /\
  grid=tc_fast_z (wl_grid (wqp_launch plan)) /\
  tc_parameter_extent function (wgr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (wgr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (wgr_output_position recipe)=Some output_extent /\
  existsb (wq_bound_siteb recipe (wqp_launch plan) input_extent weight_extent output_extent) sites=true.
Proof.
  intros origin bits integers flags sites function plan Selected;unfold wq_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (wq_requested integers) as [launch|] eqn:Requested;[|discriminate].
  destruct (wg_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (wgr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (wgr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (wgr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  match type of Selected with (if ?gate then _ else _)=_=>destruct gate eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[[[[[[Valid Print] ShapePrint] Shared] Ranges] Block] Grid] Site].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe;repeat split;assumption.
Qed.
