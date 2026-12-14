(** * The launch plans of the deleted warp row printers (#1701)

    The proved emitter of core/WarpSymbolicEmission.v and the builders of
    forms/warp_exchange/RowProgram.v start from these plans: the gathered,
    shifted and contiguous LayerNorm rows ([rlgb], [rlnhb], [rlnb]) and the
    gathered softmax row ([wrgb]), the [single] row ([wrs]), the packet row
    ([wrp]) and the plain row ([wr]). They print nothing. The hand printers
    that once printed them were deleted at the parity rule of
    docs/TRUST_BOUNDARY.md or retired as unreachable;
    emit/TargetMacroPrinter.v refuses every one of those stages. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
 NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames BoundedStructured.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowSingleCheck
 WarpRowSingleNormalized.
From Kcert.Analyses.warprow Require Import WarpRowPacketFold WarpRowPacketCheck WarpRowPacketNormalized WarpRowCheck WarpRowNormalized.
From Kcert.Spec.ir Require Import NormalizedVector.
From Kcert.Spec.machine Require Import TypedStorage VectorTransport.
From Kcert.Analyses.warprow Require Import WarpRowLayerNormPlan WarpRowLayerNormNormalized WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPlan
 WarpRowLayerNormShiftedNormalized WarpRowLayerNormGatherElement WarpRowLayerNormGatherFold WarpRowLayerNormGatherFinish
 WarpRowLayerNormGatherPlan WarpRowLayerNormGatherNormalized WarpRowGatherFold WarpRowGatherPlan WarpRowGatherNormalized.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition wr_launch_dimensions function:=
 match lookup_declaration(function_attributes function)"known_block_size",
  lookup_declaration(function_attributes function)"known_grid_size"with
 | Some(I32DimensionsDeclaration[block;block_y;block_z]),Some(I32DimensionsDeclaration[grid;grid_y;grid_z])=>
   if Z.eqb block_y 1&&Z.eqb block_z 1&&Z.eqb grid_y 1&&Z.eqb grid_z 1 then Some(block,grid)else None
 | _,_=>None end.
Definition wrs_primitive_ids(operation:normalized_primitive):=
 (map fst(primitive_operands operation)++map fst(primitive_results operation))%list.
Definition wrs_ids_bound(operations:list normalized_primitive):nat:=
 S(fold_right Nat.max 0%nat(flat_map wrs_primitive_ids operations)).
Definition wrs_fresh bound slot id:=(bound*S slot+id)%nat.

(** ** [rlgb]: the plan of emit/WarpRowLayerNormGatherPrinter.v (deleted). *)
Record rlgb_native_plan:={rlgb_recipe:rlgn_recipe;rlgb_warps:nat;rlgb_grid:Z}.
Definition rlgn_recipe_width recipe:=warp_row_width(rlgp_levels(rlgn_plan recipe)).
Definition rlgb_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(rlgn_rows_position recipe)&&Nat.eqb identity(wf_rows(rlgn_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(rlgp_levels(rlgn_plan recipe)))*grid)&&
 ((upper-1)*rlgn_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition rlgb_reuseb recipe:=
 Z.eqb(rlgn_pitch recipe)(Z.of_nat(rlgn_recipe_width recipe))&&Z.eqb(rlgn_count recipe*rlgn_pitch recipe)(rlgn_columns recipe)&&
 Z.leb 1(rlgn_count recipe)&&Z.leb(rlgn_count recipe)64.
Definition rlgb_native_plan_of origin(bits:Z)(flags:list bool)sites function:option rlgb_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match rlgn_check_recipe function with
   | Some recipe=>if rlgn_origin_matchesb original recipe&&nth(rlgn_out_position recipe)flags false&&rlgb_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(rlgb_bound_siteb recipe warps grid)sites
       then Some{|rlgb_recipe:=recipe;rlgb_warps:=warps;rlgb_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

Definition rlgb_external_ids(recipe:rlgn_recipe):list nat:=
 let function:=rlgn_reference recipe in let mapped:=rlgn_mapped recipe in let outer:=wsm_outer_view mapped in
 let top:=match function_body function with NormalizedRegion header _=>header end in
 map fst(function_parameters function++function_workgroup function++function_private function)++
 flat_map(fun header=>map fst(normalized_block_arguments header))
  [top;wfm_outer_header outer;wfm_inner_header outer;wfm_fold_header outer;wsm_fold_header mapped].
Definition rlgb_ids_bound recipe all:=S(fold_right Nat.max(wrs_ids_bound all)(rlgb_external_ids recipe)).
Theorem rlgb_native_plan_requires_recipe:forall origin bits flags sites function native,
 rlgb_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\rlgn_check_recipe function=Some(rlgb_recipe native) /\
 rlgn_origin_matchesb original(rlgb_recipe native)=true /\nth(rlgn_out_position(rlgb_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\rlgb_grid native=grid /\
 rlgb_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(rlgb_bound_siteb(rlgb_recipe native)(rlgb_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold rlgb_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(rlgn_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(rlgn_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

(** ** [rlnhb]: the plan of emit/WarpRowLayerNormShiftedPrinter.v (deleted). *)
Record rlnhb_native_plan:={rlnhb_recipe:rlnhn_recipe;rlnhb_warps:nat;rlnhb_grid:Z}.
Definition rlnhn_recipe_width recipe:=warp_row_width(rlnp_levels(rlnhp_base(rlnhn_plan recipe))).
Definition rlnhb_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(rlnhn_rows_position recipe)&&Nat.eqb identity(wf_rows(rlnhn_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(rlnp_levels(rlnhp_base(rlnhn_plan recipe))))*grid)&&
 ((upper-1)*rlnhn_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition rlnhb_reuseb recipe:=
 Z.eqb(rlnhn_pitch recipe)(Z.of_nat(rlnhn_recipe_width recipe))&&Z.eqb(rlnhn_count recipe*rlnhn_pitch recipe)(rlnhn_columns recipe)&&
 Z.leb 1(rlnhn_count recipe)&&Z.leb(rlnhn_count recipe)64.
Definition rlnhb_native_plan_of origin(bits:Z)(flags:list bool)sites function:option rlnhb_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match rlnhn_check_recipe function with
   | Some recipe=>if rlnhn_origin_matchesb original recipe&&nth(rlnhn_out_position recipe)flags false&&rlnhb_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(rlnhb_bound_siteb recipe warps grid)sites
       then Some{|rlnhb_recipe:=recipe;rlnhb_warps:=warps;rlnhb_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

Definition rlnhb_external_ids(recipe:rlnhn_recipe):list nat:=
 let function:=rlnhn_reference recipe in let mapped:=rlnhn_mapped recipe in let outer:=wsm_outer_view mapped in
 let top:=match function_body function with NormalizedRegion header _=>header end in
 map fst(function_parameters function++function_workgroup function++function_private function)++
 flat_map(fun header=>map fst(normalized_block_arguments header))
  [top;wfm_outer_header outer;wfm_inner_header outer;wfm_fold_header outer;wsm_fold_header mapped].
Definition rlnhb_ids_bound recipe all:=S(fold_right Nat.max(wrs_ids_bound all)(rlnhb_external_ids recipe)).
Theorem rlnhb_native_plan_requires_recipe:forall origin bits flags sites function native,
 rlnhb_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\rlnhn_check_recipe function=Some(rlnhb_recipe native) /\
 rlnhn_origin_matchesb original(rlnhb_recipe native)=true /\nth(rlnhn_out_position(rlnhb_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\rlnhb_grid native=grid /\
 rlnhb_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(rlnhb_bound_siteb(rlnhb_recipe native)(rlnhb_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold rlnhb_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(rlnhn_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(rlnhn_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

(** ** [rlnb]: the plan of emit/WarpRowLayerNormPrinter.v (deleted). *)
Record rlnb_native_plan:={rlnb_recipe:rlnn_recipe;rlnb_warps:nat;rlnb_grid:Z}.
Definition rlnn_recipe_width recipe:=warp_row_width(rlnp_levels(rlnn_plan recipe)).
Definition rlnb_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(rlnn_rows_position recipe)&&Nat.eqb identity(wf_rows(rlnn_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(rlnp_levels(rlnn_plan recipe)))*grid)&&
 ((upper-1)*rlnn_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition rlnb_reuseb recipe:=
 Z.eqb(rlnn_pitch recipe)(Z.of_nat(rlnn_recipe_width recipe))&&Z.eqb(rlnn_count recipe*rlnn_pitch recipe)(rlnn_columns recipe)&&
 Z.leb 1(rlnn_count recipe)&&Z.leb(rlnn_count recipe)64.
Definition rlnb_native_plan_of origin(bits:Z)(flags:list bool)sites function:option rlnb_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match rlnn_check_recipe function with
   | Some recipe=>if rlnn_origin_matchesb original recipe&&nth(rlnn_out_position recipe)flags false&&rlnb_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(rlnb_bound_siteb recipe warps grid)sites
       then Some{|rlnb_recipe:=recipe;rlnb_warps:=warps;rlnb_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

Definition rlnb_external_ids(recipe:rlnn_recipe):list nat:=
 let function:=rlnn_reference recipe in let mapped:=rlnn_mapped recipe in let outer:=wsm_outer_view mapped in
 let top:=match function_body function with NormalizedRegion header _=>header end in
 map fst(function_parameters function++function_workgroup function++function_private function)++
 flat_map(fun header=>map fst(normalized_block_arguments header))
  [top;wfm_outer_header outer;wfm_inner_header outer;wfm_fold_header outer;wsm_fold_header mapped].
Definition rlnb_ids_bound recipe all:=S(fold_right Nat.max(wrs_ids_bound all)(rlnb_external_ids recipe)).
Theorem rlnb_native_plan_requires_recipe:forall origin bits flags sites function native,
 rlnb_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\rlnn_check_recipe function=Some(rlnb_recipe native) /\
 rlnn_origin_matchesb original(rlnb_recipe native)=true /\nth(rlnn_out_position(rlnb_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\rlnb_grid native=grid /\
 rlnb_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(rlnb_bound_siteb(rlnb_recipe native)(rlnb_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold rlnb_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(rlnn_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(rlnn_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

(** ** [wrgb]: the plan of emit/WarpRowGatherPrinter.v (deleted). *)
Record wrgb_native_plan:={wrgb_recipe:wrgn_recipe;wrgb_warps:nat;wrgb_grid:Z}.
Definition wrgb_recipe_width recipe:=warp_row_width(wrgp_levels(wrgn_plan recipe)).
Definition wrgb_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(wrgn_rows_position recipe)&&Nat.eqb identity(wf_rows(wrgn_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(wrgp_levels(wrgn_plan recipe)))*grid)&&
 ((upper-1)*wrgn_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition wrgb_reuseb recipe:=
 let packet:=wrgp_packet(wrgn_plan recipe)in
 (Nat.eqb packet 1||Nat.eqb packet 2||Nat.eqb packet 4)&&
 Z.eqb(wrgn_pitch recipe)(Z.of_nat(wrgb_recipe_width recipe*packet))&&
 Z.eqb(wrgn_count recipe*wrgn_pitch recipe)(wrgn_columns recipe)&&
 Z.leb 1(wrgn_count recipe)&&Z.leb(wrgn_count recipe*Z.of_nat packet)512.
Definition wrgb_native_plan_of origin(bits:Z)(flags:list bool)sites function:option wrgb_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match wrgn_check_recipe function with
   | Some recipe=>if wrgn_origin_matchesb original recipe&&nth(wrgn_out_position recipe)flags false&&wrgb_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(wrgb_bound_siteb recipe warps grid)sites
       then Some{|wrgb_recipe:=recipe;wrgb_warps:=warps;wrgb_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

(** Include header-only and unused parameter identities as well as primitive
    identities. Intake numbering is not required to be dense. *)
Definition wrgb_renderer_ids recipe:=
 let mapped:=wrgn_mapped recipe in let outer:=wsm_outer_view mapped in
 let all:=(wfm_root outer++wfm_row_prefix outer++wfm_fold_body outer++wsm_mid mapped++wsm_fold_body mapped++wsm_after mapped)%list in
 (flat_map wrs_primitive_ids all++map fst(decoded_function_parameters(wrgn_decoded recipe))++
  structured_region_identities(wf_kernel(wrgn_main recipe))++
  [wfm_block_id outer;wfm_grid_dim outer;wfm_thread_id outer;wfm_block_dim outer])%list.
Definition wrgb_renderer_bound recipe:=Nat.max 8(S(fold_right Nat.max 0%nat(wrgb_renderer_ids recipe))).
Definition wrgb_renderer_steps recipe:=(Z.to_nat(wrgn_count recipe)*wrgp_packet(wrgn_plan recipe))%nat.
Definition wrgb_renderer_component1 recipe k:=
 nth(k mod wrgp_packet(wrgn_plan recipe))(wpc_words(nth 0(wrgp_comps1(wrgn_plan recipe))wrp_default_component))wrs_default_component.
Definition wrgb_renderer_component2 recipe k:=
 nth(k mod wrgp_packet(wrgn_plan recipe))(wpc_words(nth 0(wrgp_comps2(wrgn_plan recipe))wrp_default_component))wrs_default_component.
Definition wrgb_renderer_kept_index recipe k:=
 wrs_fresh(wrgb_renderer_bound recipe)(3*wrgb_renderer_steps recipe+k)%nat(wc_index(wrgb_renderer_component1 recipe k)).
Definition wrgb_renderer_element_rename recipe k id:=
 let plan:=wrgn_plan recipe in let main:=wrgn_main recipe in let head:=wrgp_head plan in
 let steps:=wrgb_renderer_steps recipe in let fresh:=wrs_fresh(wrgb_renderer_bound recipe)in
 if Nat.eqb id(gh_difference head)then fresh(steps+k)%nat(wc_first(wrgb_renderer_component2 recipe k))
 else if Nat.eqb id(gh_index head)then wrgb_renderer_kept_index recipe k
 else if Nat.eqb id(wf_column main)then fresh(7*steps+k)%nat 0%nat
 else if wf_inb id(gh_index head::runtime_prefix_result_ids(wrgp_rest plan))then fresh(2*steps+k)%nat id else id.
Theorem wrgb_native_plan_requires_recipe:forall origin bits flags sites function native,
 wrgb_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\wrgn_check_recipe function=Some(wrgb_recipe native) /\
 wrgn_origin_matchesb original(wrgb_recipe native)=true /\nth(wrgn_out_position(wrgb_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\wrgb_grid native=grid /\
 wrgb_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(wrgb_bound_siteb(wrgb_recipe native)(wrgb_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wrgb_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(wrgn_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(wrgn_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

(** The [single] warp row plan (#1701). Its printer, emit/WarpRowSinglePrinter.v, was retired as
    selector-unreachable (docs/validation/printer_parity/1701-single-unreachable.json);
    emit/TargetMacroPrinter.v refuses the plan. The admission theorem of
    framework/SourceWarpRowSingleAdmission.v and the renaming of the packet and row builders stay. *)
Record wrs_native_plan:={wsn_recipe:wrs_recipe;wsn_warps:nat;wsn_grid:Z}.
Definition wrs_recipe_width recipe:=warp_row_width(wsp_levels(wsr_plan recipe)).
Definition wrs_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(wsr_rows_position recipe)&&Nat.eqb identity(wf_rows(wsr_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(wsp_levels(wsr_plan recipe)))*grid)&&
 ((upper-1)*wsr_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition wrs_reuseb recipe:=
 Z.eqb(wsr_pitch recipe)(Z.of_nat(wrs_recipe_width recipe))&&Z.eqb(wsr_count recipe*wsr_pitch recipe)(wsr_columns recipe)&&
 Z.leb 1(wsr_count recipe)&&Z.leb(wsr_count recipe)64.
Definition wrs_native_plan_of origin(bits:Z)(flags:list bool)sites function:option wrs_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match wrs_check_recipe function with
   | Some recipe=>if wrs_origin_matchesb original recipe&&nth(wsr_out_position recipe)flags false&&wrs_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(wrs_bound_siteb recipe warps grid)sites
       then Some{|wsn_recipe:=recipe;wsn_warps:=warps;wsn_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

(** Fresh names: slot [s] renames identity [id] to [bound*(s+1)+id]. *)
Definition wrs_rename(f:nat->nat)(operation:normalized_primitive):normalized_primitive:=
 {|primitive_name:=primitive_name operation;
   primitive_operands:=map(fun operand=>(f(fst operand),snd operand))(primitive_operands operation);
   primitive_results:=map(fun result=>(f(fst result),snd result))(primitive_results operation);
   primitive_attributes:=primitive_attributes operation;primitive_region_count:=primitive_region_count operation;
   primitive_static_site:=primitive_static_site operation|}.
Fixpoint wrs_concat(items:list(option string)):option string:=match items with
 | []=>Some""
 | Some text::rest=>match wrs_concat rest with Some others=>Some(text++others)|None=>None end
 | None::_=>None end.

Theorem wrs_native_plan_requires_recipe:forall origin bits flags sites function native,
 wrs_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\wrs_check_recipe function=Some(wsn_recipe native) /\
 wrs_origin_matchesb original(wsn_recipe native)=true /\nth(wsr_out_position(wsn_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\wsn_grid native=grid /\
 wsn_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(wrs_bound_siteb(wsn_recipe native)(wsn_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wrs_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(wrs_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(wrs_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

(** ** The packet and plain warp row plans (#1701). Their printers,
    emit/WarpRowPacketPrinter.v and emit/WarpRowPrinter.v, were deleted at the
    parity rule of docs/TRUST_BOUNDARY.md (ci/printer_parity.json);
    emit/TargetMacroPrinter.v refuses both plans. The proved emitter of
    core/WarpSymbolicEmission.v, the builders of
    forms/warp_exchange/RowProgram.v and the admission theorems of
    framework/SourceWarpRow{,Packet,PacketVector}Admission.v start from
    them. They print nothing. *)
Record wr_native_plan:={wrn_recipe:wr_recipe;wrn_warps:nat;wrn_grid:Z}.
Definition wr_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(wrr_rows_position recipe)&&Nat.eqb identity(wf_rows(wrr_syntax recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(wrp_levels(wrr_plan recipe)))*grid)&&
 ((upper-1)*wrr_columns recipe<?2147483648).
Definition wr_native_plan_of origin(bits:Z)(flags:list bool)sites function:option wr_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match wr_check_recipe function with
   | Some recipe=>if wr_origin_matchesb original recipe&&nth(wrr_out_position recipe)flags false then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(wr_bound_siteb recipe warps grid)sites
       then Some{|wrn_recipe:=recipe;wrn_warps:=warps;wrn_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

Theorem wr_native_plan_requires_recipe:forall origin bits flags sites function native,
 wr_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\wr_check_recipe function=Some(wrn_recipe native) /\
 wr_origin_matchesb original(wrn_recipe native)=true /\nth(wrr_out_position(wrn_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\wrn_grid native=grid /\
 wrn_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(wr_bound_siteb(wrn_recipe native)(wrn_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wr_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(wr_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(wr_origin_matchesb original recipe&&_)eqn:Origin;[|discriminate].
 apply Bool.andb_true_iff in Origin as[Origin Flag].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

Record wrp_native_plan:={wpn_recipe:wrp_recipe;wpn_warps:nat;wpn_grid:Z}.
Definition wrp_recipe_width recipe:=warp_row_width(wpp_levels(wpr_plan recipe)).
Definition wrp_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(wpr_rows_position recipe)&&Nat.eqb identity(wf_rows(wpr_main recipe))&&(0<?upper)&&
 (upper-1<=?Z.of_nat(warp_row_groups warps(wpp_levels(wpr_plan recipe)))*grid)&&
 ((upper-1)*wpr_columns recipe<?2147483648).
(** The kept words are the owned columns' words. *)
Definition wrp_reuseb recipe:=
 let packet:=wpp_packet(wpr_plan recipe)in
 (Nat.eqb packet 1||Nat.eqb packet 2||Nat.eqb packet 4)&&
 Z.eqb(wpr_pitch recipe)(Z.of_nat(wrp_recipe_width recipe*packet))&&
 Z.eqb(wpr_count recipe*wpr_pitch recipe)(wpr_columns recipe)&&
 Z.leb 1(wpr_count recipe)&&Z.leb(wpr_count recipe*Z.of_nat packet)512.
Definition wrp_native_plan_of origin(bits:Z)(flags:list bool)sites function:option wrp_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match wrp_check_recipe function with
   | Some recipe=>if wrp_origin_matchesb original recipe&&nth(wpr_out_position recipe)flags false&&wrp_reuseb recipe then
     match wr_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(wrp_bound_siteb recipe warps grid)sites
       then Some{|wpn_recipe:=recipe;wpn_warps:=warps;wpn_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

(** Include header-only and unused parameter identities as well as primitive
    identities. Intake numbering is not required to be dense. *)
Definition wrp_renderer_ids recipe:=
 let mapped:=wpr_mapped recipe in let outer:=wsm_outer_view mapped in
 let all:=(wfm_root outer++wfm_row_prefix outer++wfm_fold_body outer++wsm_mid mapped++wsm_fold_body mapped++wsm_after mapped)%list in
 (flat_map wrs_primitive_ids all++map fst(decoded_function_parameters(wpr_decoded recipe))++
  structured_region_identities(wf_kernel(wpr_main recipe))++
  [wfm_block_id outer;wfm_grid_dim outer;wfm_thread_id outer;wfm_block_dim outer])%list.
Definition wrp_renderer_bound recipe:=Nat.max 8(S(fold_right Nat.max 0%nat(wrp_renderer_ids recipe))).
Definition wrp_renderer_steps recipe:=(Z.to_nat(wpr_count recipe)*wpp_packet(wpr_plan recipe))%nat.
Definition wrp_renderer_component1 recipe k:=
 nth(k mod wpp_packet(wpr_plan recipe))(wpc_words(nth 0(wpp_comps1(wpr_plan recipe))wrp_default_component))wrs_default_component.
Definition wrp_renderer_component2 recipe k:=
 nth(k mod wpp_packet(wpr_plan recipe))(wpc_words(nth 0(wpp_comps2(wpr_plan recipe))wrp_default_component))wrs_default_component.
Definition wrp_renderer_kept_index recipe k:=
 wrs_fresh(wrp_renderer_bound recipe)(3*wrp_renderer_steps recipe+k)%nat(wc_index(wrp_renderer_component1 recipe k)).
Definition wrp_renderer_element_rename recipe k id:=
 let plan:=wpr_plan recipe in let main:=wpr_main recipe in let head:=wpp_head plan in
 let steps:=wrp_renderer_steps recipe in let fresh:=wrs_fresh(wrp_renderer_bound recipe)in
 if Nat.eqb id(wh_numerator head)then fresh(steps+k)%nat(wc_second(wrp_renderer_component2 recipe k))
 else if Nat.eqb id(wh_index head)then wrp_renderer_kept_index recipe k
 else if Nat.eqb id(wf_column main)then fresh(7*steps+k)%nat 0%nat
 else if wf_inb id(wh_index head::runtime_prefix_result_ids(wpp_rest plan))then fresh(2*steps+k)%nat id else id.
Definition wrp_renderer_fold1_loads recipe k:=
 let outer:=wsm_outer_view(wpr_mapped recipe)in let packet:=wpp_packet(wpr_plan recipe)in
 (firstn 2(wfm_fold_body outer)++firstn 2(skipn(2+6*(k mod packet))(wfm_fold_body outer)))%list.
Definition wrp_renderer_store_transport recipe step:=
 let outer:=wsm_outer_view(wpr_mapped recipe)in let plan:=wpr_plan recipe in let main:=wpr_main recipe in
 let store:=last(wsm_after(wpr_mapped recipe))(wfm_fold_yield outer)in let k:=(step*4)%nat in
 {|normalized_vector_mode:=NormalizedVectorStore;normalized_vector_kind:=FloatingStorage Binary32;
   normalized_vector_view:=wf_view main;
   normalized_vector_view_type:=snd(nth 1(primitive_operands store)(0%nat,UnsupportedType "packet store view"));
   normalized_vector_index:=wrp_renderer_kept_index recipe k;
   normalized_vector_lanes:={|lane_zero:=wrp_renderer_element_rename recipe k(wf_value main);
    lane_one:=wrp_renderer_element_rename recipe(k+1)%nat(wf_value main);
    lane_two:=wrp_renderer_element_rename recipe(k+2)%nat(wf_value main);
    lane_three:=wrp_renderer_element_rename recipe(k+3)%nat(wf_value main)|};
   normalized_vector_fresh_base:=wrs_fresh(wrp_renderer_bound recipe)(11*wrp_renderer_steps recipe+step)%nat 0%nat|}.

Theorem wrp_native_plan_requires_recipe:forall origin bits flags sites function native,
 wrp_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\wrp_check_recipe function=Some(wpn_recipe native) /\
 wrp_origin_matchesb original(wpn_recipe native)=true /\nth(wpr_out_position(wpn_recipe native))flags false=true /\
 exists block grid,wr_launch_dimensions function=Some(block,grid) /\wpn_grid native=grid /\
 wpn_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(wrp_bound_siteb(wpn_recipe native)(wpn_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wrp_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(wrp_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(wrp_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[Origin Flag]_].
 destruct(wr_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.

Theorem wrp_native_plan_reuse:forall origin bits flags sites function native,
 wrp_native_plan_of origin bits flags sites function=Some native->wrp_reuseb(wpn_recipe native)=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wrp_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64);[|discriminate].
 destruct(wrp_check_recipe function)as[recipe|];[|discriminate].
 destruct(wrp_origin_matchesb original recipe&&_&&_)eqn:Origin;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Origin;destruct Origin as[[_ _]Reuse].
 destruct(wr_launch_dimensions function)as[[block grid]|];[|discriminate].
 destruct(_&&_);[|discriminate];injection Plan as <-;exact Reuse.
Qed.

Theorem wrp_reuseb_facts:forall recipe,wrp_reuseb recipe=true->
 In(wpp_packet(wpr_plan recipe))[1%nat;2%nat;4%nat] /\
 wpr_pitch recipe=Z.of_nat(wrp_recipe_width recipe*wpp_packet(wpr_plan recipe)) /\
 wpr_count recipe*wpr_pitch recipe=wpr_columns recipe /\
 1<=wpr_count recipe /\wpr_count recipe*Z.of_nat(wpp_packet(wpr_plan recipe))<=512.
Proof.
 intros recipe Checked;unfold wrp_reuseb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[Packets Pitch]Complete]Count]Words].
 repeat rewrite Bool.orb_true_iff in Packets.
 split.
 - destruct Packets as[[One|Two]|Four];apply Nat.eqb_eq in One||apply Nat.eqb_eq in Two||apply Nat.eqb_eq in Four;
   cbn;auto.
 - apply Z.eqb_eq in Pitch,Complete;apply Z.leb_le in Count,Words;auto.
Qed.

Theorem wrp_reuse_packet4_dimensions:forall recipe,
 wrp_reuseb recipe=true->wpp_packet(wpr_plan recipe)=4%nat->
 Z.to_nat(wpr_columns recipe)=(wrp_recipe_width recipe*4*Z.to_nat(wpr_count recipe))%nat.
Proof.
 intros recipe Reuse Packet.
 destruct(wrp_reuseb_facts _ Reuse)as[_[Pitch[Complete[Count Words]]]].
 rewrite Packet in Pitch;rewrite <-Complete,Pitch,Z2Nat.inj_mul by lia.
 rewrite Nat2Z.id;lia.
Qed.
