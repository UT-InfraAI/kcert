(** Canonical decoded candidate. A finite equality check connects the actual
    normalized rewrite to this structured execution shape. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission tiling.OrderedTileAffinePrefix tiling.OrderedTileControlPrefix tiling.OrderedTileRegionComparison.
Import ListNotations.
Open Scope Z_scope.
Definition ordered_tile_runtime_constant := tile_index_constant.
Definition ordered_tile_runtime_controls := tile_control_prefix.
Definition ordered_tile_runtime_instruction base width stride instruction:=match instruction with
 |ForInstruction lower upper step induction arguments initial results types body=>
 let n:=List.length arguments in
 let outer_args:=seq(base+16)%nat n in
 let group_args:=seq(base+16+n)%nat n in
 let group_results:=seq(base+16+2*n)%nat n in
 let inner_results:=seq(base+16+3*n)%nat n in
 let tail_results:=seq(base+16+4*n)%nat n in
 Some(ForInstruction lower step step(base+10)%nat outer_args initial results types
  (fold_right RegionDo(tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
   (ordered_tile_runtime_controls base width stride lower upper)))
 |_=>None end.
