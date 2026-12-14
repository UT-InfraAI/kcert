(** Launch and ABI conditions for the compact volumetric convolution. *)
From Stdlib Require Import Bool.Bool Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes NormalizedDeclarations.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe CompactVolumeSource.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Kcert.Analyses.plans Require Import Tf32ConvPlan WgmmaConvPlanBase WgmmaConvFoldPlan.
Definition wcv_rows_siteb recipe (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  Nat.eqb position (tgr_rows_position recipe) && Nat.eqb identity (wf_rows (tgr_syntax recipe)) &&
  (0 <? upper) && (upper <=? 1025).

Definition wcv_output_alignmentb position (site:((nat*nat)*(Z*string))%type) :=
  let '((arg,_),(alignment,_)):=site in
  Nat.eqb position arg && (8 <=? alignment) && Z.eqb (alignment mod 8) 0.

Definition wcv_plan recipe (grid:Z) input_extent weight_extent :=
  let s:=tgr_shape recipe in let syntax:=tgr_syntax recipe in
  let base:=tgi_base (tgr_ids recipe) in
  {| wcp_shape:=s;wcp_geometry:=wc_select_geometry s;wcp_grid:=wc_machine_grid s (Z.to_nat grid);
    wcp_input:=tid_input base;wcp_weight:=tid_weight base;wcp_output:=wf_view syntax;wcp_rows:=wf_rows syntax;
    wcp_input_extent:=input_extent;wcp_weight_extent:=weight_extent;wcp_output_extent:=wcv_source_capacity;
    wcp_input_position:=tgr_input_position recipe;wcp_weight_position:=tgr_weight_position recipe;
    wcp_output_position:=tgr_output_position recipe;wcp_rows_position:=tgr_rows_position recipe;
    wcp_block:=wc_gf_threads;wcp_guard_free:=true |}.

Definition wcv_native_plan_of (origin:option subgroup_native_origin) bits flags aligned sites function :=
  match origin,wcm_request function,wf_launch_dimensions function,wcv_check_recipe function with
  | Some original,Some true,Some (block,grid),Some compact=>
    let recipe:=wcv_dense compact in let s:=tgr_shape recipe in
    match tc_parameter_extent function (tgr_input_position recipe),tc_parameter_extent function (tgr_weight_position recipe),
      tc_parameter_extent function (tgr_output_position recipe) with
    | Some ie,Some we,Some oe=>
      if Z.eqb bits 64 && Z.eqb block (Z.of_nat wc_gf_threads) && (0 <? grid) && (grid <=? 65535) &&
         tg_origin_matchesb original recipe && wc_im2colb s && negb (wc_storesb s) &&
         nth (tgr_output_position recipe) flags false && existsb (wcv_output_alignmentb (tgr_output_position recipe)) aligned &&
         Z.eqb ie 8388608 && Z.eqb we (Z.of_nat (64*32*(tg_kernel_d s)*(wc_kh s)*(wc_kw s))%nat) &&
         Z.eqb oe wcv_source_capacity && existsb (wcv_rows_siteb recipe) sites
      then Some (wcv_plan recipe grid ie we,compact) else None
    | _,_,_=>None end
  | _,_,_,_=>None end.

Theorem wcv_native_plan_sound : forall original bits flags aligned sites function plan compact,
  wcv_native_plan_of (Some original) bits flags aligned sites function=Some (plan,compact) ->
  let recipe:=wcv_dense compact in let shape:=tgr_shape recipe in
  wcv_check_recipe function=Some compact /\ tg_origin_matchesb original recipe=true /\
  wc_im2colb shape=true /\ wc_storesb shape=false /\ bits=64 /\
  nth (tgr_output_position recipe) flags false=true /\
  exists alignment position identity upper,
    In ((tgr_output_position recipe,identity),(alignment,position)) aligned /\
    8<=alignment /\ alignment mod 8=0 /\
    In (tgr_rows_position recipe,wf_rows (tgr_syntax recipe),upper) sites /\ 0<upper<=1025.
Proof.
  intros original bits flags aligned sites function plan compact H.
  unfold wcv_native_plan_of in H.
  destruct (wcm_request function) as [[|]|]; [|discriminate|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|]; [|discriminate].
  destruct (wcv_check_recipe function) as [found|] eqn:Recipe; [|discriminate].
  repeat match type of H with context[tc_parameter_extent ?f ?n]=>
    destruct (tc_parameter_extent f n); [|discriminate] end.
  destruct (_ && existsb _ sites) eqn:Checks; [|discriminate].
  injection H as _ <-. cbv zeta.
  repeat rewrite andb_true_iff in Checks.
  destruct Checks as [[[[[[[[[[[[Bits _] _] _] Origin] Im2col] Store] Noalias] Alignment] _] _] _] Bounds].
  apply Z.eqb_eq in Bits. apply negb_true_iff in Store.
  apply existsb_exists in Alignment as [[[arg identity] [alignment ty]] [A CheckAlign]].
  apply existsb_exists in Bounds as [[[arg' identity'] upper] [Bound CheckBound]].
  unfold wcv_output_alignmentb,wcv_rows_siteb in *. repeat rewrite andb_true_iff in CheckAlign.
  repeat rewrite andb_true_iff in CheckBound.
  destruct CheckAlign as [[Arg Positive] Divide]. destruct CheckBound as [[[Arg' Id] Lower] Upper].
  apply Nat.eqb_eq in Arg, Arg', Id. apply Z.leb_le in Positive, Upper.
  apply Z.eqb_eq in Divide. apply Z.ltb_lt in Lower. subst arg arg' identity'.
  repeat split; auto. exists alignment,ty,identity,upper. repeat split; assumption.
Qed.

Lemma wcv_selected_shape_grid : forall original bits flags aligned sites function plan compact,
  wcv_native_plan_of original bits flags aligned sites function=Some (plan,compact) ->
  wcp_shape plan=tgr_shape (wcv_dense compact) /\ (0<wcp_grid plan)%nat.
Proof.
  intros [original|] bits flags aligned sites function plan compact Select; [|discriminate].
  unfold wcv_native_plan_of in Select.
  destruct (wcm_request function) as [[|]|]; try discriminate.
  destruct (wf_launch_dimensions function) as [[block grid]|]; [|discriminate].
  destruct (wcv_check_recipe function) as [recipe|]; [|discriminate].
  repeat match type of Select with context[tc_parameter_extent ?f ?n]=>
    destruct (tc_parameter_extent f n); [|discriminate] end.
  destruct (_ && existsb _ sites) eqn:Checks; [|discriminate].
  injection Select as <- <-. split; [reflexivity|].
  repeat rewrite andb_true_iff in Checks.
  destruct Checks as [[[[[[[[[[[_ Grid] _] _] Im2col] _] _] _] _] _] _] _].
  apply Z.ltb_lt in Grid. cbn [wcv_plan wcp_grid].
  unfold wc_machine_grid. rewrite Im2col.
  apply Nat.mul_pos_pos; [lia|]. lia.
Qed.

