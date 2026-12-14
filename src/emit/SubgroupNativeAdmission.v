(** Native selection's bounds and separation are derived from immutable
    caller metadata. Its reference is the actual admitted original body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StaticTypes NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation memory.NativeIndexBounds execution.IterationControl
 integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe integer.SubgroupNativeOrigin integer.SubgroupRecipeFacts
 integer.SubgroupRootCaptures integer.SubgroupSourceExecution.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import ContractBoundsPrinter.
Import ListNotations.
Open Scope Z_scope.
Lemma subgroup_noalias_mask_selected:forall signature schema,
 nth 3(native_noalias_mask signature schema)false=true ->native_argument_noaliasb signature schema 3=true.
Proof.
 intros signature schema Selected;destruct signature as[|a[|b[|c[|d rest]]]];
 cbn[native_noalias_mask List.length seq map nth]in Selected;try discriminate;exact Selected.
Qed.
Lemma subgroup_reference_group_identity:forall function plan reference decoded syntax,
 subgroup_reference_checked function plan=Some(reference,decoded,syntax) ->source_groups syntax=subgroup_groups plan.
Proof.
 intros function plan reference decoded syntax Checked;unfold subgroup_reference_checked in Checked.
 destruct(subgroup_reference_function _ _)as[original|];[|discriminate].
 destruct(SubgroupSourceRecipe.subgroup_decode_source_function original)as[[actual description]|];[|discriminate].
 destruct(_&&_)eqn:Valid;[|discriminate];injection Checked as <- <- <-.
 repeat rewrite Bool.andb_true_iff in Valid;apply Nat.eqb_eq;tauto.
Qed.
Theorem subgroup_bound_plan_upper:forall iw parameters schema source sites position identity upper,
 contract_native_bound_plan iw parameters schema source=Some sites ->In(position,identity,upper)sites ->
 native_index_upper iw(map snd parameters)schema position=Some upper.
Proof.
 intros iw parameters schema source sites position identity upper Plan Member.
 unfold contract_native_bound_plan in Plan.
 destruct(module_items source)as[|item remaining];[discriminate|].
 destruct item as[reference|gpu|name];try discriminate.
 destruct remaining;[|discriminate].
 destruct(gpu_module_functions gpu)as[|function following];[discriminate|].
 destruct following;[|discriminate].
 destruct(list_equalb _ _ _);[|discriminate].
 unfold checked_native_bound_plan in Plan.
 destruct(native_bound_plan iw 0(function_parameters function)(native_index_bound_mask iw(map snd parameters)schema))
 as[actual|]eqn:Actual;[|discriminate].
 destruct(distinct_symbolsb _);[|discriminate];injection Plan as <-.
 pose proof(native_bound_plan_origins _ _ _ _ _ Actual)as Origins;rewrite Forall_forall in Origins.
 destruct(Origins _ Member)as[relative[Position[ParameterOrigin Bound]]];cbn in Position,Bound;subst relative.
 eapply native_index_bound_mask_lookup;exact Bound.
Qed.

Theorem subgroup_selected_caller_facts:forall original bits capabilities enabled parameters schema source sites function plan cfg values entries environment,
 subgroup_selected_native_plan(Some original)bits capabilities enabled(native_noalias_mask(map snd parameters)schema)sites function=Some plan ->
 contract_native_bound_plan Index64 parameters schema source=Some sites ->
 input_contract_valid Index64 cfg(map snd parameters)schema values entries ->parameter_environment parameters values environment ->
 exists recipe groups,
 subgroup_check_native_recipe function plan=Some recipe /\subgroup_origin_matchesb original recipe=true /\
 native_argument_noaliasb(map snd parameters)schema 3=true /\
 environment(source_groups(subgroup_recipe_source recipe))=Some(ScalarBinding(Bits Index groups)) /\
 0<=groups<scalar_half Index64 Index /\groups*subgroup_column_count plan<=subgroup_output_count plan.
Proof.
 intros original bits capabilities enabled parameters schema source sites function plan cfg values entries environment
 Selected BoundPlan Contract Parameters.
 destruct(subgroup_selected_plan_origin _ _ _ _ _ _ _ _ Selected)
 as[actual[recipe[Original[Plan[Recipe Origin]]]]];injection Original as <-.
 destruct(subgroup_native_plan_requires_metadata _ _ _ _ _ _ _ Plan)
 as[Bits[Enabled[Noalias[Function[site[Member Site]]]]]].
 apply subgroup_noalias_mask_selected in Noalias.
 destruct site as[[position identity]upper];unfold subgroup_bound_siteb in Site.
 repeat rewrite Bool.andb_true_iff in Site;destruct Site as[[[Position Identity]Positive]Upper].
 apply Nat.eqb_eq in Position,Identity;subst position identity;apply Z.ltb_lt in Positive;apply Z.leb_le in Upper.
 pose proof(subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan Member)as Bound.
 destruct(native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound)as[groups[Value[WellFormed[Range UpperRange]]]].
 destruct(contract_native_bound_plan_predicates_true _ _ _ _ _ _ _ _ Contract BoundPlan _ _ _ Member)
 as[ParameterOrigin Predicate].
 destruct(Parameters _ _ _ ParameterOrigin)as[binding[Binding Known]];rewrite Value in Binding;injection Binding as <-.
 destruct(subgroup_native_recipe_checked _ _ _ Recipe)as[Reference Word].
 pose proof(subgroup_reference_group_identity _ _ _ _ _ Reference)as GroupIdentity.
 destruct(subgroup_recipe_source_read_facts _ _ _ Recipe)as[Dimensions Other].
 destruct(subgroup_dimensions_source_bounds _ Dimensions)as[Columns[ColumnsOutputs[Outputs Rest]]].
 exists recipe,groups;split;[exact Recipe|split;[exact Origin|split;[exact Noalias|split]]].
 - rewrite GroupIdentity;exact Known.
 - split;[lia|].
   pose proof(Z.div_mod(subgroup_output_count plan)(subgroup_column_count plan)ltac:(lia))as Divide.
   pose proof(Z.mod_pos_bound(subgroup_output_count plan)(subgroup_column_count plan)Columns)as Remainder.
   assert(Quotient:groups<=subgroup_output_count plan/subgroup_column_count plan)by lia.
   assert(Product:groups*subgroup_column_count plan<=
    (subgroup_output_count plan/subgroup_column_count plan)*subgroup_column_count plan)
   by(apply Z.mul_le_mono_nonneg_r;lia).
   nia.
Qed.
