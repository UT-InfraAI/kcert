(** * Native printer for the exact FP32 grouped strided transposed convolution by output phases (#453).

    Prints the persistent CUDA-core kernel modeled by spec/machine/OrderedPhaseConv.v. Block [bid]
    of [GRID] blocks of [NT] threads runs tiles [bid, bid+GRID, ...]; a tile is a block of [MB]
    output channels inside one group, of one batch, one phase class [(rd, rh, rw)] and a
    [TR x C] rectangle of one phase-domain plane (the decomposition of [xq_tile_*]). Per tile:

    - a term table in workgroup memory: for index [e] of the phase's terms in source order
      ([ic] outer, then the taps of the class on each axis, [k_a = k0_a(r_a) + j_a*step_a/gcd(step_a,dil_a)]),
      the in-batch input offset [ic*PLANE + c_d*H*W + c_h*W + c_w] and the per-axis offsets
      [c_a = (r_a + k_a*dil_a - pad_a)/step_a], and the [MB] weights
      [w[(g*ICg + ic)*OCg*TAPS + (oc mod OCg)*TAPS + TAPS-1-tap]] of the block's channels;
    - thread [tid] owns slots [tid + NT*u] for [u < NT/(C*TR)... ] (column [tid mod C], rows
      [tid/C + (NT/C)*u]) and all [MB] channels: it runs the source's own step over the phase's
      terms in order, [acc = inside ? fma(w, x, acc) : acc] with the per-axis inside test
      [q_a + c_a < L_a] (unsigned), loading [x] only at a present term's address;
    - every active slot of every active row stores its accumulator.

    The correspondence between this text and the machine is part of the external printer and
    backend boundary (docs/SOURCE_REFINEMENT_MODEL.md). Selection, which binds this text to a
    checked recipe of the immutable original source, is proved separately. Every other stage keeps
    the existing ordered convolution selection: this file only adds a printer and a selection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseTemplate OrderedPhaseRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32ConvPlan Tf32PhaseConvPlan.
Import ListNotations.
Open Scope string_scope.

Local Infix "+++" := (@app string) (right associativity, at level 60).

(** The requested launch: [MB; C; TR; NT; GRID]. *)
Record xq_launch := {xl_geometry:xq_geometry; xl_threads:nat; xl_grid:nat}.
Definition xq_requested (integers:list Z) : option xq_launch := match integers with
  | [mb;c;tr;nt;grid]=>
    if (0<?mb)%Z && (mb<=?64)%Z && (0<?c)%Z && (c<=?1024)%Z && (0<?tr)%Z && (tr<=?1024)%Z &&
      (0<?nt)%Z && (nt<=?1024)%Z && (0<?grid)%Z && (grid<=?65535)%Z then
      Some {|xl_geometry:={|xg_mblock:=Z.to_nat mb;xg_cols:=Z.to_nat c;xg_trows:=Z.to_nat tr|};
        xl_threads:=Z.to_nat nt;xl_grid:=Z.to_nat grid|}
    else None
  | _=>None end.
(** A printable launch: [C] divides [NT], [NT] divides the slots, at most 64 accumulators per thread. *)
Definition xq_slots_per_thread (l:xq_launch) := (xq_slots (xl_geometry l)/xl_threads l)%nat.
Definition xq_launch_printb (l:xq_launch) :=
  let g:=xl_geometry l in
  Nat.eqb (xl_threads l mod xg_cols g) 0 && Nat.eqb (xq_slots g mod xl_threads l) 0 &&
  Nat.leb (xg_mblock g*xq_slots_per_thread l) 64.

Record xq_print_plan := {
  xqp_shape:xq_shape;
  xqp_launch:xq_launch;
  xqp_input:nat; xqp_weight:nat; xqp_output:nat; xqp_rows:nat;
  xqp_input_extent:Z; xqp_weight_extent:Z; xqp_output_extent:Z
}.

(** The terms of the largest phase class, and the workgroup words of a tile. *)
Definition xq_max_terms s := tq_max_terms (xq_group s).
Definition xq_entry := 4%nat.
Definition xq_tab_words s := (Nat.max 1 (xq_max_terms s)*xq_entry)%nat.
Definition xq_wsm_words s g := (Nat.max 1 (xq_max_terms s)*xg_mblock g)%nat.
Definition xq_shared_validb (limit:nat) s g := Nat.leb ((xq_tab_words s+xq_wsm_words s g)*4) limit.


Definition xq_sizes_boundb s (upper:Z) :=
  let q:=xq_group s in
  let bs:=tc_fast_z (xq_ic s*tq_plane q) in let lo:=tc_fast_z (tq_out_plane q) in
  let terms:=tc_fast_z (tq_terms q) in let plane:=tc_fast_z (tq_plane q) in
  ((upper-1)*bs+tc_fast_z (xq_oc s)*terms+tc_fast_z (xq_ocg s)*tc_fast_z (tq_taps q)+(upper-1)*lo+terms*plane+plane+terms+lo+
   tc_fast_z (xq_ocg s)*terms*terms+
   tc_fast_z (tq_step_d q*tq_depth q+tq_pad_d q+tq_out_d q+tq_kernel_d q*tq_dilation_d q)+
   tc_fast_z (tq_step_h q*tq_height q+tq_pad_h q+tq_out_h q+tq_kernel_h q*tq_dilation_h q)+
   tc_fast_z (tq_step_w q*tq_width q+tq_pad_w q+tq_out_w q+tq_kernel_w q*tq_dilation_w q)<?4611686018427387904)%Z.
(** Every table word (an input offset or an axis offset) is an I32 word. *)
Definition xq_table_boundb s :=
  let q:=xq_group s in
  (tc_fast_z (xq_icg s*tq_plane q+tq_step_d q*tq_depth q+tq_pad_d q+tq_out_d q+tq_kernel_d q*tq_dilation_d q+
    tq_step_h q*tq_height q+tq_pad_h q+tq_out_h q+tq_kernel_h q*tq_dilation_h q+
    tq_step_w q*tq_width q+tq_pad_w q+tq_out_w q+tq_kernel_w q*tq_dilation_w q)<?1073741824)%Z.
Definition xq_bound_siteb (recipe:xq_recipe) (input_extent weight_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=xqr_shape recipe in let q:=xq_group s in
  Nat.eqb position (xqr_rows_position recipe) && Nat.eqb identity (wf_rows (xqr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tq_out_plane q)<=?output_extent)%Z &&
  xq_sizes_boundb s upper &&
  (tc_fast_z (xq_active_batches s (Z.to_nat (upper-1))*xq_ic s*tq_plane q)<=?input_extent)%Z &&
  (tc_fast_z (xq_ic s*xq_ocg s*tq_taps q)<=?weight_extent)%Z &&
  (* the term loop computes input offsets and coordinates in I32 *)
  (input_extent<?2147483648)%Z.
Definition xq_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option xq_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match xq_check_recipe function,xq_requested integers with
    | Some recipe,Some launch=>
      let s:=xqr_shape recipe in
      let parameters:=decoded_function_parameters (xqr_decoded recipe) in
      if xq_origin_matchesb original recipe && nth (xqr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (xqr_input_position recipe),
        tc_parameter_extent function (xqr_weight_position recipe),tc_parameter_extent function (xqr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        if xq_geometry_validb s (xl_geometry launch) && xq_launch_printb launch &&
          xq_shared_validb (subgroup_origin_workgroup_bytes original) s (xl_geometry launch) && xq_table_boundb s &&
          Z.eqb block (tc_fast_z (xl_threads launch)) && Z.eqb grid (tc_fast_z (xl_grid launch)) &&
          existsb (xq_bound_siteb recipe input_extent weight_extent output_extent) sites then
          Some {|xqp_shape:=s;xqp_launch:=launch;
            xqp_input:=fst (nth (xqr_input_position recipe) parameters (0%nat,ScalarType Index));
            xqp_weight:=fst (nth (xqr_weight_position recipe) parameters (0%nat,ScalarType Index));
            xqp_output:=fst (nth (xqr_output_position recipe) parameters (0%nat,ScalarType Index));
            xqp_rows:=fst (nth (xqr_rows_position recipe) parameters (0%nat,ScalarType Index));
            xqp_input_extent:=input_extent;xqp_weight_extent:=weight_extent;xqp_output_extent:=output_extent|}
        else None
      | _,_,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.

(** The phase printer runs for a selected stage; every other stage keeps the ordered convolution
    selection (emit/OrderedTileConvPrinter.v), whose own fallback is the existing native selection. *)
Theorem xq_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  xq_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ xq_check_recipe function=Some recipe /\
  xq_requested integers=Some (xqp_launch plan) /\
  xq_origin_matchesb original recipe=true /\ nth (xqr_output_position recipe) flags false=true /\
  xqp_shape plan=xqr_shape recipe /\ xq_geometry_validb (xqr_shape recipe) (xl_geometry (xqp_launch plan))=true /\
  exists block grid input_extent weight_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=tc_fast_z (xl_threads (xqp_launch plan)) /\
  grid=tc_fast_z (xl_grid (xqp_launch plan)) /\
  tc_parameter_extent function (xqr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (xqr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (xqr_output_position recipe)=Some output_extent /\
  existsb (xq_bound_siteb recipe input_extent weight_extent output_extent) sites=true.
Proof.
  intros origin bits integers flags sites function plan Selected;unfold xq_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (xq_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (xq_requested integers) as [launch|] eqn:Requested;[|discriminate].
  destruct (xq_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (xqr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (xqr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (xqr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  match type of Selected with (if ?gate then _ else _)=_=>destruct gate eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[[[[[Valid Print] Shared] Table] Block] Grid] Site].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe;repeat split;assumption.
Qed.
