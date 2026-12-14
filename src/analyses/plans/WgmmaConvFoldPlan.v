(** Selection shared by the mixed pipeline and the channel-fold printer.
    The scalar argument counts images. The im2col machine consumes
    images times OC convolution rows and publishes images times OP words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeTypes RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate WgmmaConvFoldRecipe WgmmaConvFoldEvent.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import WgmmaConvIm2col WgmmaFoldMachine.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32ConvPlan WgmmaConvPlanBase.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** [wcmp_sum] (#1093): the fold is the sum of exponentials ([wcmp_scale] is then its shift word), else the
    minimum. *)
Record wcm_print_plan := {
  wcmp_conv:wc_print_plan; wcmp_bias:nat; wcmp_bias_position:nat; wcmp_bias_extent:Z;
  wcmp_scale:Z; wcmp_pingpong:bool; wcmp_groups:nat; wcmp_sum:bool
}.

(** Read the established request mark on the outer loop. The generic
    GEMM mark reader also parses a single primitive-only reduction. *)
Definition wcm_request f : option bool :=
  let '(NormalizedRegion _ body):=function_body f in
  match snd (wf_take_primitives body) with
  | NormalizedDo (NormalizedForInstruction outer _) _ =>
    match primitive_attributes outer with
    | [(key,IntegerLiteral value (NormalizedInteger width Signless))] =>
      if Z.eqb value 1 && Nat.eqb width 32 then
        if String.eqb key "kcert.wgmma_split" then Some false else
        if String.eqb key "kcert.wgmma_tma" then Some true else None
      else None
    | _=>None end
  | _=>None end.

Definition wcm_origin_matchesb origin r :=
  match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (wcm_decoded r)) && structured_region_equalb (subgroup_origin_body origin)
    (decoded_body (decoded_function_region (wcm_decoded r)))
  | Index32=>false end.

Definition wcm_sizesb s n cap :=
  let half:=9223372036854775808 in
  let stride:=tc_fast_z (tg_in_channels s*tg_plane s) in let plane:=tc_fast_z (tg_out_plane s) in
  let oc:=tc_fast_z (tg_out_channels s) in let gplane:=tc_fast_z (n*tg_out_plane s) in
  (cap<?half) && (stride<?half) && (0<?plane) && (plane<?half) && (0<?oc) && (oc<?half) &&
  (4*tc_fast_z (tg_plane s)<?half) && (2*(oc*tc_fast_z (tg_terms s))<?half) &&
  (cap*stride<?half) && (0<?gplane) && (gplane<?half) && (cap*gplane<?half).
Lemma wcm_sizesb_sound s n cap images :
  wcm_sizesb s n cap=true -> 0<=images<=cap -> wcm_sizes s n images.
Proof.
  unfold wcm_sizesb,wcm_sizes;intros H Range. repeat rewrite andb_true_iff in H.
  repeat rewrite Z.ltb_lt in H. repeat rewrite tc_fast_z_spec in H. rewrite Nat2Z.inj_mul in H.
  change (scalar_half Index64 Index) with 9223372036854775808.
  destruct H as [[[[[[[[[[[Cap Stride] P] Plane] O] OC] Input] W] X] G0] G1] Y].
  repeat split;try assumption;try lia;nia.
Qed.

Definition wcm_bound_siteb r xe we oe be (site:nat*nat*Z) :=
  let '(pos,id,upper):=site in let s:=wcm_shape r in let cap:=upper-1 in
  let n:=wcm_groups (wcm_syntax r) in
  Nat.eqb pos (wcm_images_position r) && Nat.eqb id (wf_rows (wcm_terms (wcm_syntax r))) &&
  (0<?upper) && wcm_sizesb s n cap &&
  (cap*tc_fast_z (tg_in_channels s*tg_plane s)<=?xe) && (tc_fast_z (tg_out_channels s*tg_terms s)<=?we) &&
  (cap*tc_fast_z (n*tg_out_plane s)<=?oe) && (tc_fast_z (tg_out_channels s/n)<=?be).

Definition wcm_make_plan r grid pingpong xe we oe be :=
  let s:=wcm_shape r in let t:=wcm_terms (wcm_syntax r) in let base:=tgi_base (wcm_conv_ids r) in
  {|wcmp_conv:={|wcp_shape:=s;wcp_geometry:=wc_i2_geometry;wcp_grid:=wc_machine_grid s (Z.to_nat grid);
    wcp_input:=tid_input base;wcp_weight:=tid_weight base;wcp_output:=wf_view t;wcp_rows:=wf_rows t;
    wcp_input_extent:=xe;wcp_weight_extent:=we;wcp_output_extent:=oe;
    wcp_input_position:=wcm_input_position r;wcp_weight_position:=wcm_weight_position r;
    wcp_output_position:=wcm_output_position r;wcp_rows_position:=wcm_images_position r;
    wcp_block:=wc_gf_threads;wcp_guard_free:=true|};
    wcmp_bias:=wcml_bias (wcm_lane r);wcmp_bias_position:=wcm_bias_position r;
    wcmp_bias_extent:=be;wcmp_scale:=wcm_scale (wcm_fold r);wcmp_pingpong:=pingpong;
    wcmp_groups:=wcm_groups (wcm_syntax r);wcmp_sum:=wcm_sum (wcm_fold r)|}.

Definition wcm_native_plan_of origin bits flags sites f : option (wcm_print_plan*wcm_recipe) :=
  match origin,wcm_request f,wf_launch_dimensions f,wcm_check_recipe f with
  | Some original,Some pingpong,Some (block,grid),Some r=>
    let s:=wcm_shape r in
    if Z.eqb bits 64 && Z.eqb block (Z.of_nat wc_gf_threads) && (0<?grid) &&
      wcm_origin_matchesb original r && nth (wcm_output_position r) flags false &&
      wc_shape_gateb s && wc_im2colb s && wcm_channelsb (tg_out_channels s) (wcm_groups (wcm_syntax r)) &&
      Nat.eqb (tg_out_d s) 1 &&
      (Nat.eqb (wcm_groups (wcm_syntax r)) 1 || Nat.eqb (wcm_groups (wcm_syntax r)) 2) then
    match tc_parameter_extent f (wcm_input_position r),tc_parameter_extent f (wcm_weight_position r),
      tc_parameter_extent f (wcm_output_position r),tc_parameter_extent f (wcm_bias_position r) with
    | Some xe,Some we,Some oe,Some be=>
      if existsb (wcm_bound_siteb r xe we oe be) sites then Some (wcm_make_plan r grid pingpong xe we oe be,r)
      else None
    | _,_,_,_=>None end else None
  | _,_,_,_=>None end.

Theorem wcm_native_plan_sound original bits flags sites f plan r :
  wcm_native_plan_of (Some original) bits flags sites f=Some (plan,r) ->
  wcm_check_recipe f=Some r /\ wcm_origin_matchesb original r=true /\ nth (wcm_output_position r) flags false=true /\
  wcm_channelsb (tg_out_channels (wcm_shape r)) (wcm_groups (wcm_syntax r))=true /\
  tg_out_d (wcm_shape r)=1%nat /\
  (wcm_groups (wcm_syntax r)=1%nat \/ wcm_groups (wcm_syntax r)=2%nat) /\
  exists grid pingpong xe we oe be site,plan=wcm_make_plan r grid pingpong xe we oe be /\
    In site sites /\ wcm_bound_siteb r xe we oe be site=true.
Proof.
  unfold wcm_native_plan_of. destruct (wcm_request f) as [pp|];[|discriminate].
  destruct (wf_launch_dimensions f) as [[block grid]|];[|discriminate].
  destruct (wcm_check_recipe f) as [found|] eqn:R;[|discriminate].
  destruct (_ && (_ || _)) eqn:Checks;[|discriminate].
  repeat match goal with |- context [tc_parameter_extent ?fn ?p] =>
    destruct (tc_parameter_extent fn p) eqn:?;[|discriminate] end.
  destruct (existsb _ sites) eqn:Sites;[|discriminate]. intros Eq;injection Eq as <- <-.
  repeat rewrite andb_true_iff in Checks. destruct Checks as [[[[[[[[[_ _] _] Origin] Flag] _] _] OC] D] Groups].
  apply Nat.eqb_eq in D. apply existsb_exists in Sites as [site [Member Passed]].
  apply orb_true_iff in Groups. rewrite !Nat.eqb_eq in Groups.
  do 6 (split;[assumption || reflexivity|]). do 6 eexists. exists site. repeat split; eassumption || reflexivity.
Qed.
