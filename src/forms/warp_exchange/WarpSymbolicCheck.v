(** * The check that admits a warp program
    It compares the decoded typing module with the body of the admitted
    original source. It knows nothing about the builder of the program. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations WarpProgram StaticTypes.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses Require Import execution.StructuredEquality integer.SubgroupNativeOrigin warpfold.WarpFoldNormalized warpsymbolic.SymbolicRun
  phases.PhaseViews.
Import ListNotations.
Open Scope Z_scope.

(** [fold]: a warp computes one output. Otherwise [width] lanes compute one row. *)
Definition wsy_sitesb rows groups grid span columns (site:nat*nat*Z) := let '(_,identity,upper):=site in
  Nat.eqb identity rows && (0<?upper) && ((upper-1)*span<=?groups*grid) && ((upper-1)*columns<?2147483648).
(** The output is a rank-one view with the identity layout, so its stride is one. *)
Definition wsy_flatb (ty:runtime_type) := match ty with
  | MemrefType constraints | FloatingMemrefType _ constraints=>constraint_identity constraints && Nat.eqb (List.length (constraint_extents constraints)) 1
  | _=>false end.
(** Every index parameter has a contract bound, so the caller passes its bits. *)
Definition wsy_indicesb (parameters:list (nat*runtime_type)) (sites:list (nat*nat*Z)) :=
  forallb (fun position=>match nth_error parameters position with
    | Some (_,ScalarType Index)=>existsb (fun site=>let '(at_position,_,_):=site in Nat.eqb at_position position) sites
    | _=>true end) (seq 0 (List.length parameters)).
Definition wsy_kernelb (fold:bool) width original flags (sites:list (nat*nat*Z)) exchanges kernel :=
  let parameters:=subgroup_origin_parameters original in
  list_equalb subgroup_origin_parameter_eqb (decoded_function_parameters kernel) parameters &&
  match decoded_function_attributions kernel with []=>true | _=>false end &&
  match property_known_block (decoded_function_properties kernel),property_known_grid (decoded_function_properties kernel),sy_parse (subgroup_origin_body original) with
  | Some block,Some grid,Some source=>let size:=dim_x block in let groups:=size/Z.of_nat width in
    (size mod 32=?0) && (0<?size) && (size<=?1024) && existsb (Nat.eqb width) (if fold then [32] else [32;16;8;4;2;1])%nat &&
    (dim_y block=?1) && (dim_z block=?1) && (0<?dim_x grid) && (dim_x grid<=?2147483648) && (dim_y grid=?1) && (dim_z grid=?1) &&
    match wf_parameter_position parameters (src_view source),sy_checkb fold width groups (src_view source) parameters
        (subgroup_origin_body original) exchanges (decoded_body (decoded_function_region kernel)) with
    | Some position,Some columns=>nth position flags false &&
      match nth_error parameters position with Some (_,ty)=>wsy_flatb ty | None=>false end &&
      phase_fixed_views_region (decoded_body (decoded_function_region kernel)) && wsy_indicesb parameters sites &&
      existsb (wsy_sitesb (src_rows source) groups (dim_x grid) (if fold then columns else 1) columns) sites
    | _,_=>false end
  | _,_,_=>false end.
Definition wsy_checkb fold width original flags sites program typed := match subgroup_origin_index original with
  | Index64=>match decode_normalized_module Index64 typed with
    | Some module=>forallb (fun item=>match item with
      | DecodedGpuItem gpu=>forallb (wsy_kernelb fold width original flags sites (wp_exchanges program)) (decoded_gpu_functions gpu) | _=>true end)
      (decoded_module_items module)
    | None=>false end
  | Index32=>false end.
