(** * Source-bound preparation for rectangular mapping.
    Each field is obtained by a shared checker. The record retains the actual
    normalized rewrite, decoded bodies, caller facts, access plan, and launch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants NormalizedInvocation SourceInitialization Invocation
  KernelArguments Interleaving Barrier.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import admission.AdmissionCertificate mapping.SerialRectangularForm mapping.RectangularCallerIdentities mapping.RectangularBounds mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings mapping.NestedOwnership mapping.RectangularAccessPlan mapping.RectangularIndependence contextual.ContextualSourceAdmission base.LaunchInitialization base.CompleteLaunchInitialization execution.StructuredEquality rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport MappedSourceInitialization.
From Kcert.Forms.loop_rectangular Require Import Rewrite Decoded Refinement.
Import ListNotations.
Open Scope Z_scope.
Definition rectangular_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.
Definition rectangular_mapping_ids base description : nested_loop_ids :=
  {|nested_row_lower:=base; nested_row_upper:=rectangular_rows description; nested_row_step:=(base+1)%nat;
    nested_row_induction:=rectangular_row_induction description; nested_column_lower:=(base+2)%nat;
    nested_column_upper:=rectangular_columns (rectangular_row description); nested_column_step:=(base+3)%nat;
    nested_column_induction:=rectangular_column_induction (rectangular_row description)|}.
Definition rectangular_mapping_prefix base description := rectangular_prefix description++rectangular_generated_prefix base.
Theorem rectangular_mapping_nested_shape : forall base description,
  rectangular_decoded_mapping base description=nested_top_region (rectangular_mapping_ids base description)
    (rectangular_mapping_prefix base description) (rectangular_setup (rectangular_row description)) (rectangular_body (rectangular_row description)).
Proof. intros;reflexivity. Qed.

Record rectangular_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  rectangular_next_source:normalized_module;
  rectangular_next_contract:checked_source_input_contract target rectangular_next_source selector schema;
  rectangular_prepared_site:nat;
  rectangular_prepared_grid:Z;
  rectangular_prepared_block:Z;
  rectangular_schema_checked:rectangular_parameter_schema parameters=Some (rectangular_prepared_site,rectangular_prepared_grid,rectangular_prepared_block);
  rectangular_rewrite_checked:rectangular_rewrite_source parameters source=Some rectangular_next_source;
  rectangular_launch_checked:check_launch (baseline_launch (selected_contract target))
    (rectangular_launch rectangular_prepared_grid rectangular_prepared_block)=Returned tt;
  rectangular_parameters_equal:checked_parameters _ _ _ _ (SerialSourceStage checked)=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ rectangular_next_contract);
  rectangular_decoded_base:nat;
  rectangular_fresh_source_checked:rectangular_source_fresh_base source=Some rectangular_decoded_base;
  rectangular_decoded_checked:checked_rectangular_decoded_mapping rectangular_decoded_base rectangular_prepared_site
    (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ rectangular_next_contract)));
  rectangular_caller_identities_checked:let description:=serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ rectangular_decoded_checked) in
    rectangular_parameter_identities_check rectangular_decoded_base (rectangular_row_induction description)
      (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))=true;
  rectangular_source_bounds_checked:rectangular_source_bounds (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) _ _ _ _ rectangular_decoded_checked rectangular_prepared_grid rectangular_prepared_block;
  rectangular_thread_execution:checked_contextual_mapped_tree (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ rectangular_next_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ rectangular_next_contract)))
    (rectangular_launch rectangular_prepared_grid rectangular_prepared_block);
  rectangular_prepared_access_plan:rectangular_access_plan;
  rectangular_access_plan_checked:let description:=serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ rectangular_decoded_checked) in
    check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
      (rectangular_mapping_ids rectangular_decoded_base description) (rectangular_mapping_prefix rectangular_decoded_base description)
      (rectangular_setup (rectangular_row description)) (rectangular_body (rectangular_row description))=Some rectangular_prepared_access_plan;
  rectangular_capacity_checked:let description:=serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ rectangular_decoded_checked) in
    rectangular_index_capacity_check (source_contract_index target) (contextual_tree_initial_facts _ _ _ _ _ _ rectangular_thread_execution)
      (rectangular_rows description) rectangular_prepared_access_plan=true;
  rectangular_independence_checked:rectangular_independence_check schema rectangular_prepared_access_plan=true;
  rectangular_kernel_checked:launch_kernel_check target (rectangular_launch rectangular_prepared_grid rectangular_prepared_block)
    (contract_decoded_kernel _ _ _ _ rectangular_next_contract)=true;
  rectangular_initialization:checked_launch_initialization
    (baseline_settings target (rectangular_launch rectangular_prepared_grid rectangular_prepared_block)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ rectangular_next_contract)))
    (materialize_participants (rectangular_launch rectangular_prepared_grid rectangular_prepared_block) CompleteLaunchParticipants);
}.
Definition prepare_rectangular_source target source selector schema (checked:checked_serial_source target source selector schema) parameters
  : option (rectangular_preparation target source selector schema checked parameters).
Proof.
  destruct (rectangular_parameter_schema parameters) as [[[site grid] block]|] eqn:Eschema;[|exact None].
  destruct (check_launch (baseline_launch (selected_contract target)) (rectangular_launch grid block)) as [[]|r| |r|r] eqn:Elaunch;
    [|exact None|exact None|exact None|exact None].
  destruct (rectangular_rewrite_source parameters source) as [next|] eqn:Erewrite;[|exact None].
  destruct (rectangular_source_fresh_base source) as [base|] eqn:Ebase;[|exact None].
  destruct (transport_source_input_contract target source next selector schema
    (plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked))) as [contract|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) eqn:Eparameters;[|exact None].
  destruct (certify_rectangular_decoded_mapping base site (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [mapping|];[|exact None].
  pose (description:=serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ mapping)).
  destruct (rectangular_parameter_identities_check base (rectangular_row_induction description)
    (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))) eqn:Eidentities;[|exact None].
  destruct (certify_rectangular_bounds default_admission_rules (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) (rectangular_prefix description) (rectangular_rows description)
    (rectangular_columns (rectangular_row description)) grid block) as [bounds|];[|exact None].
  destruct (certify_contextual_mapped_execution_tree (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) (rectangular_launch grid block)) as [tree|];[|exact None].
  destruct (check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (rectangular_mapping_ids base description) (rectangular_mapping_prefix base description)
    (rectangular_setup (rectangular_row description)) (rectangular_body (rectangular_row description))) as [plan|] eqn:Eplan;[|exact None].
  destruct (rectangular_index_capacity_check (source_contract_index target) (contextual_tree_initial_facts _ _ _ _ _ _ tree)
    (rectangular_rows description) plan) eqn:Ecapacity;[|exact None].
  destruct (rectangular_independence_check schema plan) eqn:Eindependence;[|exact None].
  destruct (launch_kernel_check target (rectangular_launch grid block) (contract_decoded_kernel _ _ _ _ contract)) eqn:Ekernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target (rectangular_launch grid block)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [initialization|];[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  exact (Some {|rectangular_next_source:=next;rectangular_next_contract:=contract;rectangular_prepared_site:=site;
    rectangular_prepared_grid:=grid;rectangular_prepared_block:=block;rectangular_schema_checked:=Eschema;rectangular_rewrite_checked:=Erewrite;
    rectangular_launch_checked:=Elaunch;rectangular_parameters_equal:=Eparameters;rectangular_decoded_base:=base;rectangular_fresh_source_checked:=Ebase;
    rectangular_decoded_checked:=mapping;rectangular_caller_identities_checked:=Eidentities;rectangular_source_bounds_checked:=bounds;
    rectangular_thread_execution:=tree;rectangular_prepared_access_plan:=plan;rectangular_access_plan_checked:=Eplan;
    rectangular_capacity_checked:=Ecapacity;rectangular_independence_checked:=Eindependence;rectangular_kernel_checked:=Ekernel;
    rectangular_initialization:=initialization|}).
Defined.
Definition prepared_rectangular_shape target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  rectangular_launch (rectangular_prepared_grid _ _ _ _ _ _ prepared) (rectangular_prepared_block _ _ _ _ _ _ prepared).
Definition prepared_rectangular_launch_plan target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) : source_launch_plan :=
  {|source_plan_shape:=prepared_rectangular_shape _ _ _ _ _ _ prepared;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}.
Theorem prepared_rectangular_adapter_preserves_caller target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) : forall input,
  input_values (source_launch_input (prepared_rectangular_launch_plan _ _ _ _ _ _ prepared) input)=input_values input /\
  input_caller (source_launch_input (prepared_rectangular_launch_plan _ _ _ _ _ _ prepared) input)=input_caller input /\
  input_instances (source_launch_input (prepared_rectangular_launch_plan _ _ _ _ _ _ prepared) input)=input_instances input.
Proof. intros;repeat split;reflexivity. Qed.
