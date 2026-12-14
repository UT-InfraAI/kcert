(** * The launch plan of the i32 subgroup reduction (#1701)

    [subgroup_selected_native_plan] decides whether a
    [loop.reduce_i32_subgroup] stage has a full-warp launch. Selection uses the
    immutable original, the noalias mask and the index-bound plan, never a
    request's arithmetic assertions. The proved emitter of
    core/WarpSubgroupEmission.v builds its warp program from this plan. The
    plan prints nothing; the hand printer that once printed it
    (emit/I32SubgroupPrinter.v) was deleted at the parity rule of
    docs/TRUST_BOUNDARY.md. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedPrimitive NormalizedStructured NormalizedDeclarations NormalizedTernaryDot.
From Kcert.Analyses.integer Require Import NormalizedI32Subgroup SubgroupNativeRecipe SubgroupNativeOrigin.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition subgroup_bound_siteb plan site:=let '(position,identity,upper):=site in
 Nat.eqb position 4&&Nat.eqb identity(subgroup_groups plan)&&(0<?upper)&&
 (upper<=?subgroup_output_count plan/subgroup_column_count plan+1).
Definition subgroup_native_plan bits capabilities(enabled:bool)flags sites function:=
 if Z.eqb bits 64&&enabled&&nth 3 flags false then
 match capabilities with
 |Some checked=>if ternary_dot_transportb bits checked then match subgroup_check_function true function with
   |Some plan=>if existsb(subgroup_bound_siteb plan)sites&&subgroup_native_recipe_checkb function plan
    then Some plan else None|None=>None end else None
 |None=>None end else None.
Definition subgroup_selected_native_plan origin bits capabilities enabled flags sites function:=match origin with
 |Some original=>match subgroup_native_plan bits capabilities enabled flags sites function with
  |Some plan=>match subgroup_check_native_recipe function plan with
   |Some recipe=>if subgroup_origin_matchesb original recipe then Some plan else None|None=>None end
  |None=>None end
 |None=>None end.

Theorem subgroup_native_plan_requires_metadata:forall bits capabilities enabled flags sites function plan,
 subgroup_native_plan bits capabilities enabled flags sites function=Some plan ->
 bits=64%Z /\enabled=true /\nth 3 flags false=true /\subgroup_check_function true function=Some plan /\
 exists site,In site sites /\subgroup_bound_siteb plan site=true.
Proof.
 intros bits capabilities enabled flags sites function plan Planned;unfold subgroup_native_plan in Planned.
 destruct(Z.eqb bits 64&&enabled&&nth 3 flags false)eqn:Gate;[|discriminate].
 destruct capabilities as[checked|];[|discriminate];destruct(ternary_dot_transportb bits checked);[|discriminate].
 destruct(subgroup_check_function true function)as[found|]eqn:Form;[|discriminate].
 destruct(existsb(subgroup_bound_siteb found)sites&&subgroup_native_recipe_checkb function found)eqn:Bounds;
 [|discriminate];injection Planned as <-.
 apply Bool.andb_true_iff in Bounds as[Bounds Recipe].
 repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as[[Bits Enabled]Output];apply Z.eqb_eq in Bits.
 repeat split;try assumption;apply existsb_exists in Bounds;exact Bounds.
Qed.

Theorem subgroup_native_plan_requires_source_recipe:forall bits capabilities enabled flags sites function plan,
 subgroup_native_plan bits capabilities enabled flags sites function=Some plan ->
 exists recipe,subgroup_check_native_recipe function plan=Some recipe /\
 subgroup_native_word_valid(subgroup_recipe_source recipe)(subgroup_recipe_word recipe).
Proof.
 intros bits capabilities enabled flags sites function plan Planned;unfold subgroup_native_plan in Planned.
 destruct(Z.eqb bits 64&&enabled&&nth 3 flags false);[|discriminate].
 destruct capabilities as[checked|];[|discriminate];destruct(ternary_dot_transportb bits checked);[|discriminate].
 destruct(subgroup_check_function true function)as[found|];[|discriminate].
 destruct(existsb(subgroup_bound_siteb found)sites&&subgroup_native_recipe_checkb function found)eqn:Gate;
 [|discriminate];injection Planned as <-.
 apply Bool.andb_true_iff in Gate as[Bounds Recipe];unfold subgroup_native_recipe_checkb in Recipe.
 destruct(subgroup_check_native_recipe function found)as[recipe|]eqn:Checked;[|discriminate].
 exists recipe;split;[reflexivity|].
 destruct(subgroup_native_recipe_checked _ _ _ Checked)as[Reference Word].
 eapply subgroup_native_word_checked;exact Word.
Qed.

Theorem subgroup_selected_plan_origin:forall origin bits capabilities enabled flags sites function plan,
 subgroup_selected_native_plan origin bits capabilities enabled flags sites function=Some plan ->
 exists original recipe,origin=Some original /\
 subgroup_native_plan bits capabilities enabled flags sites function=Some plan /\
 subgroup_check_native_recipe function plan=Some recipe /\subgroup_origin_matchesb original recipe=true.
Proof.
 intros origin bits capabilities enabled flags sites function plan Selected;unfold subgroup_selected_native_plan in Selected.
 destruct origin as[original|];[|discriminate].
 destruct(subgroup_native_plan _ _ _ _ _ _)as[found|]eqn:Plan;[|discriminate].
 destruct(subgroup_check_native_recipe _ _)as[recipe|]eqn:Recipe;[|discriminate].
 destruct(subgroup_origin_matchesb original recipe)eqn:Origin;[|discriminate];injection Selected as <-.
 exists original,recipe;repeat split;assumption||reflexivity.
Qed.
Theorem subgroup_selected_plan_requires_original:forall bits capabilities enabled flags sites function,
 subgroup_selected_native_plan None bits capabilities enabled flags sites function=None.
Proof. reflexivity. Qed.

