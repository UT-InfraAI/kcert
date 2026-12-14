(** * Checked premises for grouped elementwise mapping.
    loop.output-group uses the elementwise mapping of loop.parallelize and
    replaces its iteration independence by a checked grouped access plan. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.machine Require Import CompactParticipants NormalizedInvocation SourceInitialization Invocation
  FiniteMemory KernelArguments MemoryTotality FixedViews Progress CollectiveRank PhaseAdmission.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import base.AnalysisInterface base.OperationQueries execution.IterationIndependence admission.MappedSourceAdmission admission.ArgumentAdmission base.ContractInitialization base.LaunchInitialization base.CompleteLaunchInitialization admission.MappedCollectiveAdmission mapping.SerialElementwiseForm execution.StructuredEquality execution.IterationControl.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport MappedSourceInitialization.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded Preparation.
From Kcert.Analyses Require Import memory.GroupedAccessPlan.
Import ListNotations.
Open Scope Z_scope.

Record grouped_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  grouped_mapped:mapped_preparation target source selector schema checked parameters;
  grouped_prepared_plan:grouped_access_plan;
  grouped_plan_checked:let description:=serial_elementwise_data _ _ (mapped_original_form _ _ _ _ _ _ grouped_mapped) in
    check_grouped_access_plan (checked_parameters _ _ _ _ (SerialSourceStage checked)) (elementwise_induction description)
      (elementwise_prefix description++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ grouped_mapped))
      (elementwise_body description)=Some grouped_prepared_plan;
  grouped_capacity_checked:let description:=serial_elementwise_data _ _ (mapped_original_form _ _ _ _ _ _ grouped_mapped) in
    grouped_capacity_check (source_contract_index target) (mapped_initial_facts _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ grouped_mapped))
      (elementwise_upper description) grouped_prepared_plan=true;
  grouped_independence_checked:grouped_independence_check schema grouped_prepared_plan=true;
}.

Definition prepare_grouped_source target source selector schema
  (checked:checked_serial_source target source selector schema) parameters
  : option (grouped_preparation target source selector schema checked parameters).
Proof.
  destruct (prepare_mapped_source target source selector schema checked parameters) as [mapped|];[|exact None].
  pose (description:=serial_elementwise_data _ _ (mapped_original_form _ _ _ _ _ _ mapped)).
  destruct (check_grouped_access_plan (checked_parameters _ _ _ _ (SerialSourceStage checked)) (elementwise_induction description)
    (elementwise_prefix description++parallel_decoded_generated (mapped_decoded_base _ _ _ _ _ _ mapped))
    (elementwise_body description)) as [access_plan|] eqn:Eplan;[|exact None].
  destruct (grouped_capacity_check (source_contract_index target) (mapped_initial_facts _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ mapped))
    (elementwise_upper description) access_plan) eqn:Ecapacity;[|exact None].
  destruct (grouped_independence_check schema access_plan) eqn:Eindependence;[|exact None].
  exact (Some {|grouped_mapped:=mapped;grouped_prepared_plan:=access_plan;grouped_plan_checked:=Eplan;
    grouped_capacity_checked:=Ecapacity;grouped_independence_checked:=Eindependence|}).
Defined.
