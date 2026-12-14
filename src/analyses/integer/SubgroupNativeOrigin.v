(** Native scheduling is anchored to the immutable admitted serial source.
    Exact decoded-body and parameter equality connect the native reference
    to source admission; a matching shape alone cannot enable scheduling.
    The origin also carries the selected target's static workgroup limit in
    bytes (#561): the native printers that stage through workgroup memory
    select only tiles that fit it. It takes no part in matching. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes StructuredIR NormalizedDeclarations NormalizedStructured.
From Kcert.Analyses Require Import execution.StructuredEquality integer.SubgroupNativeRecipe integer.SubgroupEmptyProperties.
Record subgroup_native_origin:={subgroup_origin_index:index_width;
 subgroup_origin_parameters:list(nat*runtime_type);subgroup_origin_body:structured_region;
 subgroup_origin_workgroup_bytes:nat;subgroup_origin_optin_workgroup_bytes:nat}.
Definition subgroup_origin_parameter_eqb(first second:nat*runtime_type):=
 Nat.eqb(fst first)(fst second)&&runtime_type_eqb(snd first)(snd second).
Lemma subgroup_origin_parameter_eqb_spec:forall first second,
 subgroup_origin_parameter_eqb first second=true <->first=second.
Proof.
 intros[id ty][other actual];unfold subgroup_origin_parameter_eqb;cbn.
 rewrite Bool.andb_true_iff,Nat.eqb_eq,runtime_type_eqb_spec;split;[intros[-> ->];reflexivity|intros Same;injection Same as -> ->;auto].
Qed.
Definition subgroup_origin_body_matchesb origin recipe:=
 match subgroup_empty_region(subgroup_origin_body origin),
  subgroup_empty_region(decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))with
 |Some original,Some reference=>structured_region_equalb original reference|_,_=>false end.
Definition subgroup_origin_matchesb origin recipe:=match subgroup_origin_index origin with
 |Index64=>list_equalb subgroup_origin_parameter_eqb(subgroup_origin_parameters origin)
   (decoded_function_parameters(subgroup_recipe_decoded recipe))&&
  subgroup_origin_body_matchesb origin recipe
 |Index32=>false end.
Theorem subgroup_native_origin_checked:forall origin recipe,
 subgroup_origin_matchesb origin recipe=true ->
 subgroup_origin_index origin=Index64 /\
 subgroup_origin_parameters origin=decoded_function_parameters(subgroup_recipe_decoded recipe) /\
 exists canonical,subgroup_empty_region(subgroup_origin_body origin)=Some canonical /\
 subgroup_empty_region(decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))=Some canonical.
Proof.
 intros origin recipe Checked;unfold subgroup_origin_matchesb in Checked.
 destruct(subgroup_origin_index origin)eqn:Index;[discriminate|].
 apply Bool.andb_true_iff in Checked as[Parameters Body].
 apply(list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec)in Parameters.
 unfold subgroup_origin_body_matchesb in Body.
 destruct(subgroup_empty_region(subgroup_origin_body origin))as[original|]eqn:Original;[|discriminate].
 destruct(subgroup_empty_region(decoded_body(decoded_function_region(subgroup_recipe_decoded recipe))))as[reference|]eqn:Reference;[|discriminate].
 apply structured_region_equalb_spec in Body;subst reference;split;[reflexivity|split;[exact Parameters|exists original;auto]].
Qed.

Theorem subgroup_native_origin_execution:forall origin recipe,
 subgroup_origin_matchesb origin recipe=true ->forall fuel cfg context expected types env memory,
 eval_region_in_context fuel Index64 cfg context expected types(subgroup_origin_body origin)env memory=
 eval_region_in_context fuel Index64 cfg context expected types
  (decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))env memory.
Proof.
 intros origin recipe Checked fuel cfg context expected types env memory.
 destruct(subgroup_native_origin_checked _ _ Checked)as[Index[Parameters[canonical[Original Reference]]]].
 rewrite(subgroup_empty_region_execution fuel _ _ Original),(subgroup_empty_region_execution fuel _ _ Reference);reflexivity.
Qed.
