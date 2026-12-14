(** The standalone NHWC pointwise consumer. One threadgroup takes one
    128-pixel tile of 64 channels, computes its checked channel epilogue
    while the input is coalesced, then publishes contiguous NCHW quads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations Scalar RuntimeTypes
  RuntimeBinding StructuredIR StaticTypes FloatingValue.
From Kcert.Analyses Require Import execution.StructuredEquality integer.SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.transpose Require Import ActivatedTransposeRecipe PhaseTransposeTile SquarePhaseTile.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32ConvPlan.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.
Local Infix "+++" := (@app string) (right associativity, at level 60).

Definition ta_tile_pixels := 128.
Definition ta_threads := 256.
Definition ta_shared_bytes := 32768.
Definition ta_image_tiles plane := (plane+ta_tile_pixels-1)/ta_tile_pixels.

Record ta_print_plan := {
  tap_recipe:ta_recipe;tap_grid:nat;tap_inputs:list (nat*Z);tap_output_extent:Z;
  tap_views:list (nat*Z)
}.

Fixpoint ta_view_extents fn parameters channels views :=
  match views with
  | []=>Some []
  | id::rest=>match wf_parameter_position parameters id,ta_view_extents fn parameters channels rest with
    | Some position,Some other=>match tc_parameter_extent fn position with
      | Some extent=>if (tc_fast_z channels<=?extent)%Z then Some ((id,extent)::other) else None
      | None=>None end
    | _,_=>None end end.
Fixpoint ta_input_extents (fn : normalized_function) (inputs : list (nat*nat)) : option (list (nat*Z)) :=
  match inputs with
  | []=>Some []
  | (position,id)::rest=>match tc_parameter_extent fn position,ta_input_extents fn rest with
    | Some extent,Some other=>Some ((id,extent)::other) | _,_=>None end
  end.

Definition ta_boundb recipe (inputs : list (nat*Z)) output_extent site :=
  let '(position,identity,upper):=site in
  let rows:=Z.to_nat (upper-1)%Z in let projection:=tar_projection recipe in
  let plane:=ta_plane projection in
  let layout:=ta_read_layout (ta_read_spec projection) in
  let channels:=ta_layout_channels layout in
  let planes:=ta_input_planes layout plane in
  let batches:=(rows+channels-1)/channels in
  let launch_bound:=match layout with
    | TaSquarePhases _=>batches*ta_image_tiles plane*(channels/ta_channels)+65535
    | _=>batches*plane+ta_tile_pixels end in
  Nat.eqb position (tar_rows recipe) && Nat.eqb identity (wf_rows (tar_syntax recipe)) &&
  (0<?upper)%Z && (tc_fast_z (rows*plane)<=?output_extent)%Z &&
  Nat.eqb (List.length planes) (List.length inputs) &&
  forallb (fun '(pixels,(_,extent))=>
    (tc_fast_z (batches*pixels*channels)<=?extent)%Z && (extent<?2147483648)%Z) (combine planes inputs) &&
  (output_extent<?2147483648)%Z &&
  (tc_fast_z launch_bound<?2147483648)%Z.
Definition ta_alignedb position id (sites:list ((nat*nat)*(Z*string))%type) :=
  existsb (fun site=>let '((p,i),(align,_)):=site in
    Nat.eqb p position && Nat.eqb i id && (16<=?align)%Z && (Z.modulo align 16=?0)%Z) sites.
Definition ta_inputs_alignedb recipe aligned :=
  forallb (fun '(position,id)=>ta_alignedb position id aligned) (tar_inputs recipe).

Definition ta_plan_of origin (bits:Z) (grid:nat) flags sites aligned fn : option ta_print_plan :=
  match origin with
  | Some original=>match subgroup_origin_index original,wf_parse_mapped fn with
    | Index64,Some mapped=>if Z.eqb bits 64 && wf_mapped_headersb mapped then
      match wf_reference_function fn mapped with
      | Some reference=>match decode_normalized_function Index64 reference with
        | Some decoded=>let parameters:=decoded_function_parameters decoded in
          let body:=decoded_body (decoded_function_region decoded) in
          if list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters original) parameters &&
             structured_region_equalb (subgroup_origin_body original) body &&
             Nat.leb ta_shared_bytes (subgroup_origin_workgroup_bytes original) then
            match ta_parse parameters body with
            | Some recipe=>let syntax:=tar_syntax recipe in let p:=tar_projection recipe in
              match wf_launch_dimensions fn,ta_input_extents fn (tar_inputs recipe),
                tc_parameter_extent fn (tar_output recipe),
                ta_view_extents fn parameters (ta_layout_channels (ta_read_layout (ta_read_spec p)))
                  (nodup Nat.eq_dec (ep_tail_views (ta_epilogue p))) with
              | Some (block,launched),Some inputs,Some output_extent,Some views=>
                if Z.eqb block (tc_fast_z ta_threads) && Z.eqb launched (tc_fast_z grid) &&
                   nth (tar_output recipe) flags false && existsb (ta_boundb recipe inputs output_extent) sites &&
                   ta_inputs_alignedb recipe aligned &&
                   ta_alignedb (tar_output recipe) (wf_view syntax) aligned then
                  Some {|tap_recipe:=recipe;tap_grid:=grid;tap_inputs:=inputs;
                         tap_output_extent:=output_extent;tap_views:=views|}
                else None
              | _,_,_,_=>None end
            | None=>None end
          else None
        | None=>None end
      | None=>None end else None
    | _,_=>None end
  | None=>None end.

Theorem ta_plan_immutable_layout origin bits grid flags sites aligned fn plan :
  ta_plan_of origin bits grid flags sites aligned fn=Some plan ->
  exists original,
    origin=Some original /\
    ta_parse (subgroup_origin_parameters original) (subgroup_origin_body original)=Some (tap_recipe plan) /\
    existsb (ta_boundb (tap_recipe plan) (tap_inputs plan) (tap_output_extent plan)) sites=true /\
    ta_inputs_alignedb (tap_recipe plan) aligned=true /\
    ta_alignedb (tar_output (tap_recipe plan)) (wf_view (tar_syntax (tap_recipe plan))) aligned=true.
Proof.
  unfold ta_plan_of. destruct origin as [original|];[|discriminate].
  destruct (subgroup_origin_index original), (wf_parse_mapped fn) as [mapped|];try discriminate.
  destruct (_ && _);[|discriminate].
  destruct (wf_reference_function fn mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|];[|discriminate].
  match goal with |- context [if ?guard then _ else _] => destruct guard eqn:Original end;[|discriminate].
  destruct (ta_parse _ _) as [recipe|] eqn:Source;[|discriminate].
  destruct (wf_launch_dimensions fn) as [[block launched]|];[|discriminate].
  destruct (ta_input_extents fn (tar_inputs recipe)) as [inputs|];[|discriminate].
  destruct (tc_parameter_extent fn (tar_output recipe)) as [output|];[|discriminate].
  destruct (ta_view_extents _ _ _ _) as [views|];[|discriminate].
  match goal with |- context [if ?guard then _ else _] => destruct guard eqn:Bound end;[|discriminate].
  intro Selected. inversion Selected. subst plan. cbn.
  apply Bool.andb_true_iff in Original as [Origin _].
  apply Bool.andb_true_iff in Origin as [Parameters Body].
  apply Bool.andb_true_iff in Bound as [B4 Output].
  apply Bool.andb_true_iff in B4 as [B3 Input].
  apply Bool.andb_true_iff in B3 as [_ Bounds].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Parameters.
  apply structured_region_equalb_spec in Body.
  exists original. split;[reflexivity|].
  rewrite Parameters,Body. auto.
Qed.
