(** Registered exact distribution from the current admitted serial source.
    The proposal is data; every source/candidate and runtime-name check must
    succeed before the universal caller-byte proof constructs a transition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite.
From Kcert.Forms.distribute_carries Require Import IndependentCarryRewrite.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceCatalog SourceNumericalPolicy SourceNumericalContext OwnedStageRepresentation NumericalExecutionHandle NumericalExecutionCatalog TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryReductionEntry IndependentCarryOwnedStage.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_carry_entry_name:string:="loop.distribute_carries".
Definition independent_carry_entry_description:source_catalog_entry:=
 {|catalog_entry_name:=independent_carry_entry_name;catalog_entry_version:=1;catalog_entry_stage:=NormalizedGpuStage|}.
Definition independent_carry_parameters parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[outer_site;row_site;fold_site],[rows;columns;group;shift],[]=>if (0<=?group)&&(0<=?shift)then Some([outer_site;row_site;fold_site],rows,columns,Z.to_nat group,Z.to_nat shift,carry_dynamic_setup)else None
 |[outer_site;row_site;fold_site],[rows;columns;group;shift;group_scale;group_divisor;group_offset;shift_scale;shift_divisor;shift_offset],[]=>
   if (0<=?group)&&(0<=?shift)&&(0<=?group_scale)&&(0<?group_divisor)&&(0<=?group_offset)&&
      (0<=?shift_scale)&&(0<?shift_divisor)&&(0<=?shift_offset)
   then Some([outer_site;row_site;fold_site],rows,columns,Z.to_nat group,Z.to_nat shift,
     carry_profiled_dynamic_setup group_scale group_divisor group_offset shift_scale shift_divisor shift_offset)else None
 |_,_,_=>None end.
Definition independent_carry_fresh_bound source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>Some(normalized_rewrite_fresh_base function)|_=>None end|_=>None end.

Definition prepare_independent_carry_exact_step_profile target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked).
Proof.
 destruct(independent_carry_parameters parameters)as[[[[[[path rows]columns]group]shift]setup]|];[|exact None].
 destruct(independent_carry_fresh_bound source)as[bound|];[|exact None].
 destruct checked as[previous|original original_selector previous shape owned];[|exact None].
 destruct previous as[serial|launched];[|exact None].
 pose(current:={|session_original:=source;session_selector:=session_selector _ session;session_schema:=session_schema _ session;session_admission:=serial|}).
 destruct(certify_independent_carry_source target current bound rows columns)as[site|];[|exact None].
 destruct(carry_source_with_setup setup(carry_site_lanes _ _ _ _ _ site)(carry_decoded_groups _ (carry_site_column _ _ _ _ _ site)(carry_site_full_tiles _ _ _ _ _ site))
   columns rows group shift path source)as[next|];[|exact None].
 destruct(certify_independent_carry_candidate target current bound rows columns site next)as[candidate|];[|exact None].
 destruct(certify_independent_runtime_names target current bound rows columns site next candidate)as[names|];[|exact None].
 destruct(certify_independent_reduction_entry target current bound rows columns site next candidate names)as[reduction|];[|exact None].
 pose(step:=independent_carry_exact_step target current bound rows columns site next candidate names reduction).
 refine(Some(@Build_exact_execution_step target session source(ExistingExecutionStage(SerialSourceStage serial))
   (exact_execution_source _ _ step)(exact_execution_checked _ _ step)
   (exact_execution_parameters _ _ step)(exact_execution_refinement _ _ step))).
Defined.

Theorem independent_carry_profile_refuses_malformed:forall target session source checked parameters,
 independent_carry_parameters parameters=None->prepare_independent_carry_exact_step_profile target session source checked parameters=None.
Proof. intros;unfold prepare_independent_carry_exact_step_profile;rewrite H;reflexivity. Qed.

End OutputProfile.

(** Existing FP16 sources retain the first checked route. A second checked
    instantiation admits FP32 output without changing the caller contract. *)
Definition prepare_independent_carry_exact_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked):=
 match @prepare_independent_carry_exact_step_profile half_output_profile target session source checked parameters with
 |Some step=>Some step
 |None=>@prepare_independent_carry_exact_step_profile single_output_profile target session source checked parameters
 end.

Theorem independent_carry_exact_step_refuses_malformed:forall target session source checked parameters,
 independent_carry_parameters parameters=None->prepare_independent_carry_exact_step target session source checked parameters=None.
Proof.
 intros target session source checked parameters Malformed.
 unfold prepare_independent_carry_exact_step.
 rewrite (@independent_carry_profile_refuses_malformed half_output_profile target session source checked parameters Malformed).
 exact (@independent_carry_profile_refuses_malformed single_output_profile target session source checked parameters Malformed).
Qed.
