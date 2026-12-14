(** * Source-bound preparation for rectangular mapping.
    Each field is obtained by a shared checker. The record retains the actual
    normalized rewrite, decoded bodies, caller facts, access plan, and launch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants NormalizedInvocation SourceInitialization Invocation
  KernelArguments Interleaving Barrier.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import admission.AdmissionCertificate mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularCallerIdentities mapping.RectangularBounds mapping.RectangularLaunchGroups mapping.RectangularPrefixBindings mapping.NestedOwnership mapping.RectangularAccessPlan mapping.RectangularIndependence contextual.ContextualSourceAdmission contextual.ContextualValueSourceAdmission execution.StructuredFootprints mapping.OutputFoldAccess execution.FoldStridedAccessIndependence mapping.NestedIndexOwnership affine.AffineAccessFootprints execution.IterationFootprints base.LaunchInitialization base.CompleteLaunchInitialization execution.StructuredEquality rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport MappedSourceInitialization.
From Kcert.Forms.loop_output_fold Require Import Rewrite Decoded Refinement.
Import ListNotations.
Open Scope Z_scope.
Definition output_fold_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.
Definition output_fold_mapping_ids base description : nested_loop_ids :=
  {|nested_row_lower:=base; nested_row_upper:=rectangular_rows description; nested_row_step:=(base+1)%nat;
    nested_row_induction:=rectangular_row_induction description; nested_column_lower:=(base+2)%nat;
    nested_column_upper:=rectangular_columns (rectangular_row description); nested_column_step:=(base+3)%nat;
    nested_column_induction:=rectangular_column_induction (rectangular_row description)|}.
Definition output_fold_mapping_prefix base description := rectangular_prefix description++rectangular_generated_prefix base.
Theorem output_fold_mapping_nested_shape : forall base description,
  output_fold_decoded_mapping base description=nested_top_region (output_fold_mapping_ids base description)
    (output_fold_mapping_prefix base description) (rectangular_setup (rectangular_row description)) (rectangular_body (rectangular_row description)).
Proof. intros;reflexivity. Qed.

Record output_fold_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  output_fold_next_source:normalized_module;
  output_fold_next_contract:checked_source_input_contract target output_fold_next_source selector schema;
  output_fold_prepared_site:nat;
  output_fold_prepared_grid:Z;
  output_fold_prepared_block:Z;
  output_fold_schema_checked:output_fold_parameter_schema parameters=Some (output_fold_prepared_site,output_fold_prepared_grid,output_fold_prepared_block);
  output_fold_rewrite_checked:output_fold_rewrite_source parameters source=Some output_fold_next_source;
  output_fold_launch_checked:check_launch (baseline_launch (selected_contract target))
    (rectangular_launch output_fold_prepared_grid output_fold_prepared_block)=Returned tt;
  output_fold_parameters_equal:checked_parameters _ _ _ _ (SerialSourceStage checked)=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ output_fold_next_contract);
  output_fold_decoded_base:nat;
  output_fold_fresh_source_checked:output_fold_source_fresh_base source=Some output_fold_decoded_base;
  output_fold_decoded_checked:checked_output_fold_decoded_mapping output_fold_decoded_base output_fold_prepared_site
    (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ output_fold_next_contract)));
  output_fold_caller_identities_checked:let description:=serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ output_fold_decoded_checked) in
    rectangular_parameter_identities_check output_fold_decoded_base (rectangular_row_induction description)
      (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))=true;
  output_fold_source_bounds_checked:output_fold_source_bounds (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) _ _ _ _ output_fold_decoded_checked output_fold_prepared_grid output_fold_prepared_block;
  output_fold_thread_execution:checked_contextual_mapped_value_tree (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ output_fold_next_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ output_fold_next_contract)))
    (rectangular_launch output_fold_prepared_grid output_fold_prepared_block);
  output_fold_prepared_access_plan:rectangular_access_plan;
  output_fold_access_plan_checked:let description:=serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ output_fold_decoded_checked) in
    check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
      (output_fold_mapping_ids output_fold_decoded_base description) (output_fold_mapping_prefix output_fold_decoded_base description)
      (rectangular_setup (rectangular_row description)) (RegionEnd YieldExit [])=Some output_fold_prepared_access_plan;
  output_fold_capacity_checked:let description:=serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ output_fold_decoded_checked) in
    rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ output_fold_thread_execution)
      (rectangular_rows description) output_fold_prepared_access_plan=true;
  output_fold_prepared_writes:list affine_access_footprint;
  output_fold_writes_checked:let description:=serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ output_fold_decoded_checked) in
    check_output_fold_writes (checked_parameters _ _ _ _ (SerialSourceStage checked))
      (nested_column_seed (output_fold_mapping_ids output_fold_decoded_base description) (output_fold_mapping_prefix output_fold_decoded_base description)
        (rectangular_setup (rectangular_row description)))
      (rectangular_plan_pitch output_fold_prepared_access_plan) (rectangular_body (rectangular_row description))=Some output_fold_prepared_writes;
  output_fold_prepared_footprints:list iteration_footprint;
  output_fold_footprints_checked:caller_region_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ output_fold_next_contract)))=Some output_fold_prepared_footprints;
  output_fold_access_pairs_checked:let description:=serial_output_fold_data _ _
    (output_fold_original_form _ _ _ _ output_fold_decoded_checked) in
    let row:=rectangular_row description in
    fold_access_pairs_check (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema
      (rectangular_setup row)
      (nested_column_seed (output_fold_mapping_ids output_fold_decoded_base description)
        (output_fold_mapping_prefix output_fold_decoded_base description) (rectangular_setup row))
      (rectangular_body row) output_fold_prepared_writes output_fold_prepared_footprints=true;
  output_fold_kernel_checked:launch_kernel_check target (rectangular_launch output_fold_prepared_grid output_fold_prepared_block)
    (contract_decoded_kernel _ _ _ _ output_fold_next_contract)=true;
  output_fold_initialization:checked_launch_initialization
    (baseline_settings target (rectangular_launch output_fold_prepared_grid output_fold_prepared_block)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ output_fold_next_contract)))
    (materialize_participants (rectangular_launch output_fold_prepared_grid output_fold_prepared_block) CompleteLaunchParticipants);
}.
Definition prepare_output_fold_source target source selector schema (checked:checked_serial_source target source selector schema) parameters
  : option (output_fold_preparation target source selector schema checked parameters).
Proof.
  destruct (output_fold_parameter_schema parameters) as [[[site grid] block]|] eqn:Eschema;[|exact None].
  destruct (check_launch (baseline_launch (selected_contract target)) (rectangular_launch grid block)) as [[]|r| |r|r] eqn:Elaunch;
    [|exact None|exact None|exact None|exact None].
  destruct (output_fold_rewrite_source parameters source) as [next|] eqn:Erewrite;[|exact None].
  destruct (output_fold_source_fresh_base source) as [base|] eqn:Ebase;[|exact None].
  destruct (transport_source_input_contract target source next selector schema
    (plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked))) as [contract|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) eqn:Eparameters;[|exact None].
  destruct (certify_output_fold_decoded_mapping base site (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [mapping|];[|exact None].
  pose (description:=serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ mapping)).
  destruct (rectangular_parameter_identities_check base (rectangular_row_induction description)
    (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))) eqn:Eidentities;[|exact None].
  destruct (certify_rectangular_bounds default_admission_rules (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) (rectangular_prefix description) (rectangular_rows description)
    (rectangular_columns (rectangular_row description)) grid block) as [bounds|];[|exact None].
  destruct (certify_contextual_mapped_value_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) (rectangular_launch grid block)) as [tree|];[|exact None].
  destruct (check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (output_fold_mapping_ids base description) (output_fold_mapping_prefix base description)
    (rectangular_setup (rectangular_row description)) (RegionEnd YieldExit [])) as [plan|] eqn:Eplan;[|exact None].
  destruct (rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ tree)
    (rectangular_rows description) plan) eqn:Ecapacity;[|exact None].
  destruct (check_output_fold_writes (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (nested_column_seed (output_fold_mapping_ids base description) (output_fold_mapping_prefix base description)
      (rectangular_setup (rectangular_row description))) (rectangular_plan_pitch plan) (rectangular_body (rectangular_row description)))
    as [writes|] eqn:Ewrites;[|exact None].
  destruct (caller_region_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [footprints|] eqn:Efootprints;[|exact None].
  destruct (fold_access_pairs_check (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema
    (rectangular_setup (rectangular_row description))
    (nested_column_seed (output_fold_mapping_ids base description)
      (output_fold_mapping_prefix base description) (rectangular_setup (rectangular_row description)))
    (rectangular_body (rectangular_row description)) writes footprints) eqn:Eaccesspairs;[|exact None].
  destruct (launch_kernel_check target (rectangular_launch grid block) (contract_decoded_kernel _ _ _ _ contract)) eqn:Ekernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target (rectangular_launch grid block)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [initialization|];[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  exact (Some {|output_fold_next_source:=next;output_fold_next_contract:=contract;output_fold_prepared_site:=site;
    output_fold_prepared_grid:=grid;output_fold_prepared_block:=block;output_fold_schema_checked:=Eschema;output_fold_rewrite_checked:=Erewrite;
    output_fold_launch_checked:=Elaunch;output_fold_parameters_equal:=Eparameters;output_fold_decoded_base:=base;output_fold_fresh_source_checked:=Ebase;
    output_fold_decoded_checked:=mapping;output_fold_caller_identities_checked:=Eidentities;output_fold_source_bounds_checked:=bounds;
    output_fold_thread_execution:=tree;output_fold_prepared_access_plan:=plan;output_fold_access_plan_checked:=Eplan;
    output_fold_capacity_checked:=Ecapacity;output_fold_prepared_writes:=writes;output_fold_writes_checked:=Ewrites;
    output_fold_prepared_footprints:=footprints;output_fold_footprints_checked:=Efootprints;
    output_fold_access_pairs_checked:=Eaccesspairs;output_fold_kernel_checked:=Ekernel;
    output_fold_initialization:=initialization|}).
Defined.
Definition prepared_output_fold_shape target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  rectangular_launch (output_fold_prepared_grid _ _ _ _ _ _ prepared) (output_fold_prepared_block _ _ _ _ _ _ prepared).
Definition prepared_output_fold_launch_plan target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) : source_launch_plan :=
  {|source_plan_shape:=prepared_output_fold_shape _ _ _ _ _ _ prepared;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}.
Theorem prepared_output_fold_adapter_preserves_caller target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) : forall input,
  input_values (source_launch_input (prepared_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_values input /\
  input_caller (source_launch_input (prepared_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_caller input /\
  input_instances (source_launch_input (prepared_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_instances input.
Proof. intros;repeat split;reflexivity. Qed.
