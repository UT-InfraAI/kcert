(** * The launch plan of a warp fold (#1701)

    [wf_native_plan_of] decides whether a [loop.warp_fold_tree] stage has a
    warp-cooperative launch: the checked fold recipe of the stage function, an
    immutable original that matches it, a noalias output, a one-dimensional
    launch of whole warps and an index bound site that covers every output.
    The proved emitter of core/WarpSymbolicEmission.v builds its warp program
    from this plan. The plan prints nothing; the hand printer that once printed
    it (emit/WarpFoldPrinter.v) was deleted at the parity rule of
    docs/TRUST_BOUNDARY.md. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFold WarpFoldPlan WarpFoldNormalized.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record wf_native_plan:={wfn_recipe:wf_recipe;wfn_warps:nat;wfn_grid:Z}.
Definition wf_launch_dimensions function:=
 match lookup_declaration(function_attributes function)"known_block_size",
  lookup_declaration(function_attributes function)"known_grid_size"with
 | Some(I32DimensionsDeclaration[block;block_y;block_z]),Some(I32DimensionsDeclaration[grid;grid_y;grid_z])=>
   if Z.eqb block_y 1&&Z.eqb block_z 1&&Z.eqb grid_y 1&&Z.eqb grid_z 1 then Some(block,grid)else None
 | _,_=>None end.
Definition wf_bound_siteb recipe warps grid(site:nat*nat*Z):=let '(position,identity,upper):=site in
 Nat.eqb position(wfr_rows_position recipe)&&Nat.eqb identity(wf_rows(wfr_syntax recipe))&&(0<?upper)&&
 ((upper-1)*wfr_columns recipe<=?Z.of_nat warps*grid)&&((upper-1)*wfr_columns recipe<?2147483648).
Definition wf_native_plan_of origin(bits:Z)(flags:list bool)sites function:option wf_native_plan:=
 match origin with
 | Some original=>if Z.eqb bits 64 then match wf_check_recipe function with
   | Some recipe=>if wf_origin_matchesb original recipe&&nth(wfr_out_position recipe)flags false then
     match wf_launch_dimensions function with
     | Some(block,grid)=>let warps:=Z.to_nat(block/32)in
       if Z.eqb(block mod 32)0&&(0<?block)&&(block<=?1024)&&(0<?grid)&&existsb(wf_bound_siteb recipe warps grid)sites
       then Some{|wfn_recipe:=recipe;wfn_warps:=warps;wfn_grid:=grid|}else None
     | None=>None end else None
   | None=>None end else None
 | None=>None end.

Theorem wf_native_plan_requires_recipe:forall origin bits flags sites function native,
 wf_native_plan_of origin bits flags sites function=Some native->
 exists original,origin=Some original /\bits=64 /\wf_check_recipe function=Some(wfn_recipe native) /\
 wf_origin_matchesb original(wfn_recipe native)=true /\nth(wfr_out_position(wfn_recipe native))flags false=true /\
 exists block grid,wf_launch_dimensions function=Some(block,grid) /\wfn_grid native=grid /\
 wfn_warps native=Z.to_nat(block/32) /\block mod 32=0 /\0<block<=1024 /\0<grid /\
 existsb(wf_bound_siteb(wfn_recipe native)(wfn_warps native)grid)sites=true.
Proof.
 intros origin bits flags sites function native Plan;unfold wf_native_plan_of in Plan.
 destruct origin as[original|];[|discriminate].
 destruct(Z.eqb bits 64)eqn:Bits;[|discriminate];apply Z.eqb_eq in Bits.
 destruct(wf_check_recipe function)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(wf_origin_matchesb original recipe&&_)eqn:Origin;[|discriminate].
 apply Bool.andb_true_iff in Origin as[Origin Flag].
 destruct(wf_launch_dimensions function)as[[block grid]|]eqn:Dimensions;[|discriminate].
 destruct(_&&_)eqn:Gate;[|discriminate];injection Plan as <-;cbn.
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[[[Aligned Positive]Bounded]Grid]Site].
 exists original;split;[reflexivity|split;[exact Bits|split;[reflexivity|split;[exact Origin|split;[exact Flag|]]]]].
 exists block,grid;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_eq;exact Aligned|]]]].
 apply Z.ltb_lt in Positive,Grid;apply Z.leb_le in Bounded;repeat split;try lia;exact Site.
Qed.
