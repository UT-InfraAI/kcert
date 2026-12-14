(** Shared source selection for the explicit three-component direct window.
    This module has no dependency on mixed-pipeline or numerical-stage APIs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Tf32ConvContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.SubgroupNativeOrigin.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe.
From Kcert.Emit Require Import ContractBoundsPrinter Tf32ConvPlan.
From Kcert.Framework Require Import SourceInputContract SourcePass SourceApi SourcePipeline.
Import ListNotations.
Open Scope string_scope.
Definition t3_single_function (source:normalized_module) : option normalized_function :=
 match module_items source with
 | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function | _=>None end
 | _=>None end.
Definition t3_module_requestedb source :=
 match t3_single_function source with Some function=>t3_requestedb function | None=>false end.
(** The target declares the TF32 m16n8k8 [mma.sync] instruction for its architecture (#561), as the other TF32
    gates do; on the A100 contracts this is the former check of the architecture ["sm_80"]. *)
Definition t3_targetb target := target_capableb capability_tf32_mma_m16n8k8 target.
Definition t3_pipeline_requestedb target (component:source_pipeline_component target) :=
 t3_module_requestedb (stage_source _ _ _ _ _ (pipeline_handle _ component)).
Definition t3_pipeline_plan target (component:source_pipeline_component target) premises : option (tg_print_plan*tg_recipe) :=
 let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
 let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
 if t3_targetb target then
 match contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source,
   t3_single_function source with
 | Some sites,Some function=>
   match t3_native_plan_of premises (Some original)
     (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
     (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function,
     tg_check_recipe function with
   | Some plan,Some recipe=>Some (plan,recipe) | _,_=>None end
 | _,_=>None end else None.

Theorem t3_pipeline_plan_premises : forall target component premises plan recipe,
 t3_pipeline_plan target component premises=Some (plan,recipe) ->
 let session:=pipeline_session _ component in let original:=source_api_native_origin target session in
 exists sites function,
 t3_native_plan_of premises (Some original)
  (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
  (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan /\
 contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session)
  (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some sites /\ tg_check_recipe function=Some recipe.
Proof.
 intros target component premises plan recipe Planned session original;unfold t3_pipeline_plan in Planned.
 destruct (t3_targetb target);[|discriminate].
 destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
 destruct (t3_single_function _) as [function|];[|discriminate].
 destruct (t3_native_plan_of _ _ _ _ _ _) as [found|] eqn:Selected;[|discriminate].
 destruct (tg_check_recipe function) as [checked|] eqn:Recipe;[|discriminate].
 injection Planned as <- <-.
 exists sites,function;split;[first [exact Selected|reflexivity]|split;[first [exact Sites|reflexivity]|first [exact Recipe|reflexivity]]].
Qed.
