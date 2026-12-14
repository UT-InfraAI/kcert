(** Bind the public emitter's actual selector and immutable metadata to
    the subgroup admission theorem's source-independent parameters. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.NormalizedI32Subgroup
 integer.SubgroupNativeRecipe integer.SubgroupNativeOrigin.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import TargetMacroPrinter ContractBoundsPrinter.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission.
Import ListNotations.
Definition source_api_selected_subgroup target session(handle:source_handle target session):=
 match source_api_native_bound_plan target session handle with
 |Some sites=>match module_items(stage_source _ _ _ _ _ handle)with
  |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
   |[function]=>match subgroup_selected_native_plan(Some(source_api_native_origin target session))
    (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32%Z|Index64=>64%Z end)
    (baseline_vector_transport(selected_contract target))(selected_macro_arithmetic(baseline_floating(selected_contract target)))
    (source_api_native_noalias_mask target session handle)sites function with
    |Some plan=>Some(function,plan,sites)|None=>None end
   |_=>None end
  |_=>None end
 |None=>None end.
Theorem source_api_selected_subgroup_metadata:forall target session(handle:source_handle target session)function plan sites,
 source_api_selected_subgroup target session handle=Some(function,plan,sites) ->
 subgroup_selected_native_plan(Some(source_api_native_origin target session))
  (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32%Z|Index64=>64%Z end)
  (baseline_vector_transport(selected_contract target))(selected_macro_arithmetic(baseline_floating(selected_contract target)))
  (native_noalias_mask(map snd(subgroup_origin_parameters(source_api_native_origin target session)))(session_schema _ session))sites function=Some plan /\
 contract_native_bound_plan Index64(subgroup_origin_parameters(source_api_native_origin target session))(session_schema _ session)
  (stage_source _ _ _ _ _ handle)=Some sites.
Proof.
 intros target session handle function plan sites Checked;unfold source_api_selected_subgroup in Checked.
 destruct(source_api_native_bound_plan target session handle)as[actualsites|]eqn:Bounds;[|discriminate].
 destruct(module_items _)as[|item remaining];[discriminate|].
 destruct item as[reference|gpu|name];try discriminate;destruct remaining;[|discriminate].
 destruct(gpu_module_functions gpu)as[|actual following];[discriminate|];destruct following;[|discriminate].
 destruct(subgroup_selected_native_plan _ _ _ _ _ _ _)as[found|]eqn:Selected;[|discriminate];injection Checked as <- <- <-.
 assert(Parameters:checked_parameters _ _ _ _(stage_checked _ _ _ _ _ handle)=
  subgroup_origin_parameters(source_api_native_origin target session)).
 { symmetry;exact(stage_parameters _ _ _ _ _ handle). }
 unfold source_api_native_noalias_mask in Selected;rewrite Parameters in Selected.
 split;[exact Selected|].
 destruct(subgroup_selected_plan_origin _ _ _ _ _ _ _ _ Selected)as[original[recipe[Origin[Plan[Recipe Matches]]]]].
 injection Origin as <-;apply subgroup_native_origin_checked in Matches as[Index Other].
 change(source_contract_index target=Index64)in Index.
 unfold source_api_native_bound_plan in Bounds;rewrite Parameters,Index in Bounds;exact Bounds.
Qed.
