(** Semantic consumers use facts proved from the checked recipe's booleans. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Analyses Require Import vector.Fp16LoadRunExecution readonly.ReadonlyPrefixReadSetTransport
 integer.SubgroupNativeRecipe integer.SubgroupCallerViews integer.SubgroupInputPositions
 integer.SubgroupSourceExecution integer.SubgroupCapturedAddress integer.I32SubgroupEpilogue.
Import ListNotations.
Theorem subgroup_recipe_source_read_facts:forall function plan recipe,
 subgroup_check_native_recipe function plan=Some recipe ->
 let syntax:=subgroup_recipe_source recipe in let word:=subgroup_recipe_word recipe in
 let parameters:=decoded_function_parameters(subgroup_recipe_decoded recipe)in
 subgroup_native_dimensions_checkb plan=true /\
 subgroup_capture_address_checkb syntax=true /\Forall readonly_instruction(source_row_prefix syntax) /\
 readonly_prefix_checkb(subgroup_epilogue_prefix(source_epilogue syntax))=true /\
 readonly_prefix_checkb(subgroup_native_word_prefix syntax word)=true /\
 subgroup_parameter_read_views_checkb parameters 3(readonly_prefix_views(subgroup_native_word_prefix syntax word))=true /\
 subgroup_parameter_read_views_checkb parameters 3(readonly_prefix_views(subgroup_epilogue_prefix(source_epilogue syntax)))=true /\
 subgroup_parameter_read_views_checkb parameters 3(subgroup_activation_view_ids word)=true /\
 subgroup_caller_fp32_viewb parameters(epi_output(source_epilogue syntax))=true /\
 (match nth_error parameters 3 with Some(id,_)=>Nat.eqb id(epi_output(source_epilogue syntax))|None=>false end)=true.
Proof.
 intros function plan recipe Checked syntax word parameters.
 pose proof(subgroup_native_recipe_source_checks _ _ _ Checked)as Checks.
 unfold subgroup_native_source_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks.
 destruct Checks as[[[[[Roots Address]Row]Epilogue]Word]Inputs].
 unfold subgroup_native_root_checks in Roots;repeat rewrite Bool.andb_true_iff in Roots.
 destruct Roots as[[[[[[Dimensions Count]Initial]Scales]Output]Position]Captures].
 unfold subgroup_parameter_read_views_checkb in Inputs;rewrite !forallb_app in Inputs.
 repeat rewrite Bool.andb_true_iff in Inputs.
 destruct Inputs as[WordInputs[EpiInputs ActivationInputs]].
 unfold subgroup_capture_arithmetic_checkb in Row;apply Bool.andb_true_iff in Row as[Row Column].
 repeat split;try assumption.
 apply Forall_forall;intros instruction Member;rewrite forallb_forall in Row;specialize(Row instruction Member).
 destruct instruction;cbn[readonly_prefix_primitiveb]in Row;try discriminate;exact I.
Qed.
