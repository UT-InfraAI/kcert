(** Selection and kernel of the im2col [wgmma] conv with half-tile fragment moments (#988, moments part;
    study/compiler_requests/gh200-l2-moments-fold).

    The source is the fused form of analyses/tf32conv/WgmmaConvMomentsRecipe.v (bench/problems/kernelbench_l2_conv_norm/
    fragments.fused_source), requested as [contraction.tf32_wgmma [grid] ["conv-premised"]] or [["conv-pingpong"]] and
    taking the pass's serial path (no loop is mapped; the request marks the outer loop). The plan is the guard-free
    im2col plan of its conv (the conv words go to [y] as the plain kernel stores them) plus the anchor view, the slot
    count and the base of the partial pairs in the same output view. The kernel is [wc_moments_body]
    (emit/WgmmaConvPrinter.v).

    Selection also requires what the printed fold assumes and the source does not: a half-tile meets at most two
    images ([OP >= 64]), and every image of the capacity spans exactly [slots] half-tiles ([wcmm_uniformb]), so no
    slot is empty and every slot is the fold of its own half-tile (WgmmaFoldFragments.wmf_frag_emitter).

    The stage runs at the request's native dimensions (the retained serial reference of the guarded phase store,
    core/Tf32NativeEmission.v): the plan requires them to be the recipe's grid and 320 threads ([wcmm_launchb]). The
    stage theorem is numerics/output/Tf32PipelineStage.v [wcmm_mixed_stage_sound] / [_progress]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeTypes RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate WgmmaConvFoldRecipe WgmmaConvMomentsRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaFoldFragments.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

From Kcert.Analyses.plans Require Import Tf32ConvPlan WgmmaConvPlanBase WgmmaConvFoldPlan.
Record wcmm_print_plan := {
  wcmmp_conv:wc_print_plan; wcmmp_anchor:nat; wcmmp_anchor_position:nat; wcmmp_anchor_extent:Z;
  wcmmp_slots:nat; wcmmp_ybase:Z; wcmmp_pingpong:bool
}.

Definition wcmm_origin_matchesb origin r :=
  match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (wcmm_decoded r)) && structured_region_equalb (subgroup_origin_body origin)
    (decoded_body (decoded_function_region (wcmm_decoded r)))
  | Index32=>false end.

(** Every image [b < images] spans exactly [slots] half-tiles. *)
Definition wcmm_uniformb (plane slots images:nat) :=
  forallb (fun b=>Nat.eqb (wmf_last plane b-wmf_first plane b+1) slots) (seq 0 images).

(** The rows bound [upper] of the contract site: capacity [cap = upper - 1] rows, [ceil(cap/OC)] images. *)
Definition wcmm_bound_siteb r xe we oe ae (site:nat*nat*Z) :=
  let '(pos,id,upper):=site in let s:=wcmm_shape r in let cap:=upper-1 in
  let oc:=tc_fast_z (tg_out_channels s) in let plane:=tc_fast_z (tg_out_plane s) in
  let slots:=wcmm_slot_count r in let images:=(cap+oc-1)/oc in
  let half:=4611686018427387904 in
  Nat.eqb pos (wcmm_rows_position r) && Nat.eqb id (wf_rows (wcmm_conv (wcmm_syntax r))) &&
  (0<?upper) && (cap<?half) && (cap*plane<=?wcmm_ybase r) && (wcmm_ybase r<?half) &&
  (wcmm_ybase r+2*cap*slots<=?oe) && (oe<?half) && (cap<=?ae) &&
  (images*tc_fast_z (tg_in_channels s*tg_plane s)<=?xe) && (tc_fast_z (tg_out_channels s*tg_terms s)<=?we) &&
  wcmm_uniformb (tg_out_plane s) (Z.to_nat slots) (Z.to_nat images) &&
  (* the source's index sizes (WgmmaConvMomentsKernel.wcmm_sizes): the conv's, and the candidates of the last slot *)
  tg_sizes_boundb s upper && (cap*plane+64*(slots+1)<?half).

Definition wcmm_make_plan r grid pingpong xe we oe ae :=
  let s:=wcmm_shape r in let c:=wcmm_conv (wcmm_syntax r) in let base:=tgi_base (wcmm_conv_ids r) in
  {|wcmmp_conv:={|wcp_shape:=s;wcp_geometry:=wc_i2_geometry;wcp_grid:=wc_machine_grid s (Z.to_nat grid);
    wcp_input:=tid_input base;wcp_weight:=tid_weight base;wcp_output:=wf_view c;wcp_rows:=wf_rows c;
    wcp_input_extent:=xe;wcp_weight_extent:=we;wcp_output_extent:=oe;
    wcp_input_position:=wcmm_input_position r;wcp_weight_position:=wcmm_weight_position r;
    wcp_output_position:=wcmm_output_position r;wcp_rows_position:=wcmm_rows_position r;
    wcp_block:=wc_gf_threads;wcp_guard_free:=true|};
    wcmmp_anchor:=wmi_anchor (wcmm_propose (wcmm_syntax r));wcmmp_anchor_position:=wcmm_anchor_position r;
    wcmmp_anchor_extent:=ae;wcmmp_slots:=Z.to_nat (wcmm_slot_count r);wcmmp_ybase:=wcmm_ybase r;
    wcmmp_pingpong:=pingpong|}.

(** The source maps no loop: it is the retained serial reference of the request. Its native launch is the request's
    ([WgmmaPhaseStorePrinter.wci_request_dimensions]: [wc_gf_threads] threads in the requested persistent grid), which
    the session records as the stage's native dimensions and sets on the function it plans
    ([WgmmaPhaseStorePrinter.wci_scheduled_function]), as for the guarded phase store. The plan requires that launch,
    with the grid the source names (the recipe's [wcmm_grid]). *)
Definition wcmm_launchb (f:normalized_function) grid :=
  match wf_launch_dimensions f with
  | Some (block,g)=>Z.eqb block (Z.of_nat wc_gf_threads) && Z.eqb g grid
  | None=>false end.
Definition wcmm_native_plan_of origin bits flags sites f : option (wcmm_print_plan*wcmm_recipe) :=
  match origin,wcm_request f,wcmm_check_recipe f with
  | Some original,Some pingpong,Some r=>
    let s:=wcmm_shape r in let grid:=wcmm_grid r in
    if Z.eqb bits 64 && (0<?grid) && (grid<?65536) && wcmm_launchb f grid &&
      wcmm_origin_matchesb original r && nth (wcmm_output_position r) flags false &&
      wc_shape_gateb s && wc_im2colb s && Nat.eqb (tg_out_channels s) 128 && Nat.eqb (tg_out_d s) 1 &&
      Nat.leb 64 (tg_out_plane s) then
    match tc_parameter_extent f (wcmm_input_position r),tc_parameter_extent f (wcmm_weight_position r),
      tc_parameter_extent f (wcmm_output_position r),tc_parameter_extent f (wcmm_anchor_position r) with
    | Some xe,Some we,Some oe,Some ae=>
      if existsb (wcmm_bound_siteb r xe we oe ae) sites then Some (wcmm_make_plan r grid pingpong xe we oe ae,r)
      else None
    | _,_,_,_=>None end else None
  | _,_,_=>None end.

Theorem wcmm_native_plan_sound original bits flags sites f plan r :
  wcmm_native_plan_of (Some original) bits flags sites f=Some (plan,r) ->
  wcmm_check_recipe f=Some r /\ wf_launch_dimensions f=Some (Z.of_nat wc_gf_threads,wcmm_grid r) /\
  wcmm_origin_matchesb original r=true /\ nth (wcmm_output_position r) flags false=true /\
  tg_out_channels (wcmm_shape r)=128%nat /\ tg_out_d (wcmm_shape r)=1%nat /\ (64<=tg_out_plane (wcmm_shape r))%nat /\
  exists grid pingpong xe we oe ae site,plan=wcmm_make_plan r grid pingpong xe we oe ae /\
    In site sites /\ wcmm_bound_siteb r xe we oe ae site=true /\ (0<grid)%Z.
Proof.
  unfold wcmm_native_plan_of. destruct (wcm_request f) as [pp|];[|discriminate].
  destruct (wcmm_check_recipe f) as [found|] eqn:R;[|discriminate].
  destruct (_ && Nat.leb _ _) eqn:Checks;[|discriminate].
  repeat match goal with |- context [tc_parameter_extent ?fn ?p] =>
    destruct (tc_parameter_extent fn p) eqn:?;[|discriminate] end.
  destruct (existsb _ sites) eqn:Sites;[|discriminate]. intros Eq;injection Eq as <- <-.
  repeat rewrite andb_true_iff in Checks. destruct Checks as [[[[[[[[[[_ G0] _] Launch] Origin] Flag] _] _] OC] D] P].
  apply Nat.eqb_eq in OC,D. apply Nat.leb_le in P. apply Z.ltb_lt in G0. apply existsb_exists in Sites as [site [Member Passed]].
  unfold wcmm_launchb in Launch. destruct (wf_launch_dimensions f) as [[block g]|];[|discriminate].
  apply andb_true_iff in Launch as [Block G]. apply Z.eqb_eq in Block,G. subst block g.
  do 2 (split;[assumption || reflexivity|]).
  do 5 (split;[assumption || reflexivity|]). do 6 eexists. exists site. repeat split; eassumption || reflexivity.
Qed.


Definition wcmm_printableb (plan:wcmm_print_plan) :=
  let c:=wcmmp_conv plan in let s:=wcp_shape c in
  wc_im2colb s && wcp_guard_free c && Nat.eqb (wcp_block c) wc_gf_threads && Nat.eqb (tg_out_channels s) 128 &&
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_out_d s) 1 && Nat.leb 64 (tg_out_plane s).

