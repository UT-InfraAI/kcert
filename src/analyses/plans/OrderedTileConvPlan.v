(** * Launch plan for the exact ordered FP32 implicit-GEMM convolution (#434).

    Pure non-synchronizing plan record and geometry/extent validation shared by
    [core/OrderedTileConvRefinement.v], [core/OrderedTileConvSyncEmission.v],
    [core/OrderedTileSmemCompositeEmission.v], [emit/OrderedConvTailPlan.v],
    [emit/OrderedTileSmemCompositePrinter.v], and
    [forms/ordered_conv_epilogue/ConvEpiloguePlan.v].

    The legacy raw-string printer [emit/OrderedTileConvPrinter.v] was deleted
    in Wave 4 of #1706 after clearing all A100 and GH200 parity records; all
    [contraction.ordered_fp32_conv] stages now emit through either the proved
    normalized-IR candidate ([core/OrderedTileConvSyncEmission.v]) or the proved
    sync-SMEM composite ([analyses/staged/OrderedTileSmemComposite.v]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate ConvRecipe.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
Import ListNotations.
Open Scope string_scope.

(** What the emitters need: the GEMM plan of the instance and the convolution shape. *)
Record oc_print_plan := {
  ocp_gemm:gt_print_plan;
  ocp_conv:oc_shape
}.

(** The view extents a launch reads and writes: with row capacity [Rc], the
    weight spans [OC*TERMS] words, the input [ceil(Rc/OC)] batches of
    [IC*PLANE] words, and the output [Rc*OP] words; every term offset is below [2^31]. *)
Definition oc_extents_validb cs (rows_cap x_extent w_extent y_extent:Z) :=
  let OC:=tc_fast_z (oc_out_channels cs) in
  (0<?OC)%Z &&
  ((rows_cap+OC-1)/OC*tc_fast_z (oc_in_channels cs*oc_plane cs)<=?x_extent)%Z &&
  (tc_fast_z (oc_out_channels cs*oc_terms cs)<=?w_extent)%Z &&
  (rows_cap*tc_fast_z (oc_out_plane cs)<=?y_extent)%Z &&
  (x_extent<?gt_limit)%Z && (w_extent<?gt_limit)%Z && (y_extent<?gt_limit)%Z &&
  (tc_fast_z (oc_terms cs*oc_plane cs)<?gt_limit)%Z &&
  (* every term offset is an I32 table word *)
  (tc_fast_z (oc_in_channels cs*oc_plane cs)<?2147483648)%Z &&
  (* every index the source computes for [rows <= Rc] stays below 2^62 *)
  (0<=?rows_cap)%Z &&
  (rows_cap*tc_fast_z (oc_in_channels cs*oc_plane cs)+OC*tc_fast_z (oc_terms cs)+rows_cap*tc_fast_z (oc_out_plane cs)+
   tc_fast_z (oc_terms cs)*tc_fast_z (oc_plane cs)+tc_fast_z (oc_plane cs)+tc_fast_z (oc_terms cs)<?4611686018427387904)%Z.

(** The term offset table fits beside the staging buffers in static workgroup memory. *)
Definition oc_shared_validb (limit:nat) cs s t := (gt_shared_bytes_of s t+4*oc_terms cs<=?limit)%nat.

Definition oc_plan_for_geometry (limit:nat) cs syntax parameters input weight output rows tile blocks sites function : option oc_print_plan :=
  match wf_launch_dimensions function,gt_parameter_extent function input,
    gt_parameter_extent function weight,gt_parameter_extent function output,
    gt_site_upper rows (wf_rows syntax) sites with
  | Some (block,grid),Some x_extent,Some w_extent,Some y_extent,Some rows_upper=>
    let s:=oc_gemm_shape cs (Z.to_nat (rows_upper-1)) in
    if gt_validb s tile && gt_print_tileb limit tile && gt_print_layoutb limit s tile && oc_shared_validb limit cs s tile &&
      Z.eqb block (tc_fast_z (gt_threads tile)) && Z.eqb grid (tc_fast_z (gt_grid s tile)) &&
      oc_extents_validb cs (rows_upper-1) x_extent w_extent y_extent then
      Some {|ocp_gemm:={|gtp_shape:=s;gtp_tile:=tile;gtp_blocks:=blocks;
        gtp_register_vector_store:=false;gtp_group_m:=false;gtp_stagger_k8:=false;
        gtp_a:=fst (nth weight parameters (0%nat,ScalarType Index));
        gtp_b:=fst (nth input parameters (0%nat,ScalarType Index));
        gtp_c:=fst (nth output parameters (0%nat,ScalarType Index));
        gtp_rows:=fst (nth rows parameters (0%nat,ScalarType Index));
        gtp_count:=0%nat;
        gtp_a_extent:=w_extent;gtp_b_extent:=x_extent;gtp_c_extent:=y_extent|};
        ocp_conv:=cs|}
    else None
  | _,_,_,_,_=>None end.

Definition oc_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option oc_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match cs_check_recipe function,gt_requested_tile integers with
    | Some recipe,Some (tile,blocks)=>
      if cs_origin_matchesb original recipe && nth (csr_output_position recipe) flags false then
        oc_plan_for_geometry (subgroup_origin_workgroup_bytes original) (csr_shape recipe) (csr_syntax recipe) (decoded_function_parameters (csr_decoded recipe))
          (csr_input_position recipe) (csr_weight_position recipe) (csr_output_position recipe)
          (csr_rows_position recipe) tile blocks sites function
      else None
    | _,_=>None end else None
  | None=>None end.
