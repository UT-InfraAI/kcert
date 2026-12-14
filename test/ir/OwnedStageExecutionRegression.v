(** * Concrete invocation behavior and generic stage compatibility. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Barrier Progress AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass SourceRefinement.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceStageApi.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Test.ir Require Import OwnedSourcePreparationRegression.
From Kcert.Framework Require Import OwnedSourceStage.
From Kcert.Framework Require Import OwnedStageProgram.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Core Require Import OwnedStageApi.
Import ListNotations.
Open Scope string_scope.
Module F:=OwnedSourcePreparationRegression.

Definition owned_program:=CompilerOwnedProgram F.target F.module F.selector F.shape F.prepared "binary"(F.receipt "binary" "reduce").
Definition legacy_program:modeled_program:={|program_target:=F.target;program_source:=F.module;program_selector:=F.selector;
  program_dynamic:=0;program_digest:="binary";program_receipt:=F.receipt "binary" "reduce";program_adapter:=identity_launch_adapter|}.
Definition legacy:=LegacyProgram legacy_program.
Definition is_returned {A}(outcome:execution_outcome A):=match outcome with Returned _=>true|_=>false end.
Example owned_program_retains_exact_source:extended_program_source owned_program=F.module.
Proof. reflexivity. Qed.
Example owned_program_retains_selected_symbol:extended_program_selector owned_program=F.selector.
Proof. reflexivity. Qed.
Example owned_program_retains_target:extended_program_target owned_program=F.target.
Proof. reflexivity. Qed.
Example owned_program_retains_receipt:extended_program_receipt owned_program=F.receipt "binary" "reduce".
Proof. reflexivity. Qed.
Example owned_program_retains_digest:extended_program_digest owned_program="binary".
Proof. reflexivity. Qed.
Example owned_program_has_no_dynamic_scratch:extended_program_dynamic owned_program=0%Z.
Proof. reflexivity. Qed.
Example owned_values_equal_original:input_values(extended_program_input owned_program F.input)=F.values.
Proof. reflexivity. Qed.
Example owned_caller_table_equals_original:input_caller(extended_program_input owned_program F.input)=F.caller.
Proof. reflexivity. Qed.
Example actual_owned_program_has_four_instances:List.length(input_instances(extended_program_input owned_program F.input))=4%nat.
Proof. vm_compute;reflexivity. Qed.
Example legacy_adapter_preserves_original_empty_instances:input_instances(extended_program_input legacy F.input)=[].
Proof. reflexivity. Qed.
Example actual_owned_program_prepares:is_returned(extended_program_prepare owned_program F.input)=true.
Proof. vm_compute;reflexivity. Qed.
Example legacy_raw_program_requires_its_declared_instances:is_returned(extended_program_prepare legacy F.input)=false.
Proof. vm_compute;reflexivity. Qed.
Definition actual_execution:=extended_program_execute owned_program F.input 32.
Definition execution_summary:=bind_execution actual_execution(fun '(_,(final,events))=>
  Returned(collective_finishedb final,List.length events,
    option_map allocation_live(collective_memory final 100%nat),
    option_map(fun allocation=>allocation_cells allocation 0)(collective_memory final 7%nat))).
Example normalized_owned_invocation_finishes_and_retires_scratch:
  execution_summary=Returned(true,0%nat,Some false,Some(Some 35%Z)).
Proof. vm_compute;reflexivity. Qed.
Example actual_scratch_is_excluded_from_caller_observation:
  bind_execution actual_execution(fun '(_,(final,_))=>Returned(caller_result F.input(collective_memory final)100%nat))=Returned None.
Proof. vm_compute;reflexivity. Qed.
Example source_arguments_are_unchanged_after_native_binding:
  input_values(extended_program_input owned_program F.input)=input_values F.input.
Proof. apply extended_program_input_preserves_values. Qed.
Example native_binding_uses_frozen_actual_prepare:
  extended_program_prepare owned_program F.input=owned_source_bound_prepare _ _ _ _ F.prepared "binary"(F.receipt "binary" "reduce")F.input.
Proof. apply extended_program_prepare_owned. Qed.
Example legacy_model_preparation_is_exact:forall program input,
  extended_program_prepare(LegacyProgram program)input=program_prepare program input.
Proof. apply extended_program_prepare_legacy. Qed.
Example legacy_model_outcomes_are_exact:forall program input memory,
  extended_program_outcome(LegacyProgram program)input memory <->program_outcome program input memory.
Proof. apply extended_program_outcome_legacy. Qed.
Example legacy_observation_policies_are_exact:forall program policy input memory,
  extended_source_observed_result(LegacyProgram program)policy input memory <->source_observed_result program policy input memory.
Proof. apply extended_source_observed_result_legacy. Qed.
Example legacy_refinement_policies_are_exact:forall policy contract first second,
  extended_program_refines policy contract(LegacyProgram first)(LegacyProgram second) <->program_refines policy contract first second.
Proof. apply extended_program_refines_legacy. Qed.
Example common_existing_stage_api_is_exact:forall target source selector schema previous values entries,
  execution_stage_api_execute target source selector schema(ExistingExecutionStage previous)values entries=
    source_stage_api_execute _ _ _ _ previous values entries.
Proof. apply execution_stage_execute_existing. Qed.
Example owned_stage_keeps_original_caller_checker:forall target original original_selector schema previous source selector shape owned values entries,
  execution_stage_api_input_check target source selector schema(OwnedExecutionStage original original_selector previous shape owned)values entries=
    source_stage_api_input_check _ _ _ _ previous values entries.
Proof. apply execution_stage_input_check_owned. Qed.
Example original_allowed_callers_complete_the_compiler_admitted_owned_stage:
  forall target original original_selector schema previous source selector shape
    (owned:admitted_owned_source_stage target original original_selector schema previous source selector shape)input,
  source_stage_callers _ _ _ _ previous input ->exists memory,execute_owned_stage _ _ _ _ _ _ _ _ owned input=Returned([],memory).
Proof. intros;apply execute_owned_stage_total;exact H. Qed.
Example common_stage_admission_is_nonempty:forall target source selector schema(stage:checked_execution_stage target source selector schema),
  exists input,execution_stage_callers _ _ _ _ stage input.
Proof. apply execution_stage_nonempty. Qed.
Example exact_observations_still_use_complete_outcomes:forall program input memory,
  extended_source_observed_result program exact_source_observation input memory <->extended_program_outcome program input memory.
Proof. apply extended_exact_observed_result. Qed.
