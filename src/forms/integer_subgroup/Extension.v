(** A checked subgroup schedule retains the admitted scalar reference.
    Native lowering additionally requires its execution/observation certificate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe base.NativeArgumentSeparation memory.NativeIndexBounds.
From Kcert.Forms.integer_ternary_dot Require Import Extension.
From Kcert.Forms.loop_output_fold Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition subgroup_requestb parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[],[width],[]=>Z.eqb width 32
 |[],[width],[mode]=>Z.eqb width 32 && String.eqb mode "redux"
 |_,_,_=>false end.
Definition subgroup_caller_gate signature schema plan:=
 native_argument_noaliasb signature schema 3&&
 match native_index_upper Index64 signature schema 4 with
 |Some upper=>(upper<=?subgroup_output_count plan/subgroup_column_count plan+1)|None=>false end.
Definition subgroup_identity_step target source selector schema(checked:checked_source_stage target source selector schema)
 :source_step target source selector schema checked:=
 {|step_source:=source;step_checked:=checked;step_parameters:=eq_refl;
 step_refinement:=checked_source_refinement_refl _ _ _ _ checked|}.
Definition subgroup_compose_steps target source selector schema checked
 (first:source_step target source selector schema checked)
 (second:source_step target(step_source _ _ _ _ _ first)selector schema(step_checked _ _ _ _ _ first))
 :source_step target source selector schema checked.
Proof.
 refine{|step_source:=step_source _ _ _ _ _ second;step_checked:=step_checked _ _ _ _ _ second;
 step_parameters:=eq_trans(step_parameters _ _ _ _ _ first)(step_parameters _ _ _ _ _ second)|}.
 eapply checked_source_refinement_trans;[exact(step_parameters _ _ _ _ _ first)|
 exact(step_refinement _ _ _ _ _ first)|exact(step_refinement _ _ _ _ _ second)].
Defined.
Definition subgroup_pack_reference target source selector schema checked:=
 match checked_ternary_dot_extension target source selector schema checked
 {|parameter_sites:=[];parameter_integers:=[];parameter_strings:=[]|}with
 |Some step=>step|None=>subgroup_identity_step _ _ _ _ checked end.
Definition checked_i32_subgroup_extension target source selector schema
 (checked:checked_source_stage target source selector schema)(parameters:pass_parameters)
 :option(source_step target source selector schema checked).
Proof.
 destruct checked as[serial|launched];[|exact None].
 destruct(subgroup_requestb parameters&&ternary_dot_targetb target&&
  match source_contract_index target with Index64=>true|Index32=>false end);[|exact None].
 pose(first:=subgroup_pack_reference target source selector schema(SerialSourceStage serial)).
 destruct(subgroup_check_module false(step_source _ _ _ _ _ first))as[plan|];[|exact None].
 destruct(subgroup_module_recipe_checkb(step_source _ _ _ _ _ first)plan);[|exact None].
 destruct(subgroup_caller_gate(map snd(checked_parameters _ _ _ _(SerialSourceStage serial)))schema plan);[|exact None].
 destruct(checked_output_fold_extension target(step_source _ _ _ _ _ first)selector schema(step_checked _ _ _ _ _ first)
 {|parameter_sites:=[subgroup_outer_site plan];parameter_integers:=[subgroup_output_count plan/4;128];parameter_strings:=[]|})as[second|];[|exact None].
 exact(Some(subgroup_compose_steps _ _ _ _ _ first second)).
Defined.
Definition i32_subgroup_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.reduce_i32_subgroup";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_i32_subgroup_extension _ _ _ _ checked parameters|}.
