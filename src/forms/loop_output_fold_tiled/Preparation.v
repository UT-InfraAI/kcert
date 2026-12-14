(** * Source-bound preparation for rectangular mapping.
    Each field is obtained by a shared checker. The record retains the actual
    normalized rewrite, decoded bodies, caller facts, access plan, and launch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants NormalizedInvocation SourceInitialization Invocation
  KernelArguments Interleaving Barrier.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import admission.AdmissionCertificate mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularCallerIdentities mapping.RectangularBounds mapping.RectangularLaunchGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch TiledOutputFoldPrefix TiledOutputFoldLaunchPrefix.
From Kcert.Analyses Require Import contextual.ContextualPurePrefixFacts contextual.ContextualAdmission mapping.NestedOwnership mapping.RectangularAccessPlan mapping.RectangularIndependence contextual.ContextualSourceAdmission contextual.ContextualValueSourceAdmission execution.StructuredFootprints mapping.OutputFoldAccess mapping.OutputFoldStridedAccess execution.FoldStridedAccessIndependence mapping.NestedIndexOwnership affine.AffineAccessFootprints execution.IterationFootprints base.LaunchInitialization base.CompleteLaunchInitialization execution.StructuredEquality rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport MappedSourceInitialization.
From Kcert.Forms.loop_output_fold_tiled Require Import Rewrite Decoded Refinement.
Import ListNotations.
Open Scope Z_scope.
Definition tiled_output_fold_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.
Definition tiled_output_fold_mapping_ids base description : nested_loop_ids :=
  {|nested_row_lower:=base; nested_row_upper:=rectangular_rows description; nested_row_step:=(base+1)%nat;
    nested_row_induction:=rectangular_row_induction description; nested_column_lower:=(base+2)%nat;
    nested_column_upper:=rectangular_columns (rectangular_row description); nested_column_step:=(base+3)%nat;
    nested_column_induction:=rectangular_column_induction (rectangular_row description)|}.
Definition tiled_output_fold_mapping_prefix base grid block tiles static description := rectangular_prefix description++tiled_output_fold_launch_prefix base grid block tiles static.
Theorem tiled_output_fold_mapping_nested_shape : forall base grid block tiles static description,
  tiled_output_fold_decoded_mapping base grid block tiles static description=nested_top_region (tiled_output_fold_mapping_ids base description)
    (tiled_output_fold_mapping_prefix base grid block tiles static description) (rectangular_setup (rectangular_row description)) (rectangular_body (rectangular_row description)).
Proof. intros;reflexivity. Qed.

Definition tiled_output_fold_geometry iw grid block tiles :=
  0<grid /\ 0<block /\ 0<tiles /\ grid*tiles<scalar_half iw Index /\ block*tiles<scalar_half iw Index.
Definition certify_tiled_output_fold_geometry iw grid block tiles : option (tiled_output_fold_geometry iw grid block tiles).
Proof.
  destruct ((0<?grid) && (0<?block) && (0<?tiles) && (grid*tiles<?scalar_half iw Index) && (block*tiles<?scalar_half iw Index)) eqn:E;[|exact None].
  repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[Hg Hb] Ht] Hpg] Hpc].
  apply Z.ltb_lt in Hg,Hb,Ht,Hpg,Hpc;exact (Some (conj Hg (conj Hb (conj Ht (conj Hpg Hpc))))).
Defined.
Record tiled_output_fold_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  tiled_output_fold_next_source:normalized_module;
  tiled_output_fold_next_contract:checked_source_input_contract target tiled_output_fold_next_source selector schema;
  tiled_output_fold_prepared_site:nat;
  tiled_output_fold_prepared_grid:Z;
  tiled_output_fold_prepared_block:Z;
  tiled_output_fold_prepared_tiles:Z;
  tiled_output_fold_prepared_static:(bool*bool)%type;
  tiled_output_fold_geometry_checked:tiled_output_fold_geometry (source_contract_index target)
    tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles;
  tiled_output_fold_schema_checked:tiled_output_fold_parameter_schema parameters=Some (tiled_output_fold_prepared_site,tiled_output_fold_prepared_grid,tiled_output_fold_prepared_block,tiled_output_fold_prepared_tiles,tiled_output_fold_prepared_static);
  tiled_output_fold_rewrite_checked:tiled_output_fold_rewrite_source parameters source=Some tiled_output_fold_next_source;
  tiled_output_fold_launch_checked:check_launch (baseline_launch (selected_contract target))
    (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles)=Returned tt;
  tiled_output_fold_parameters_equal:checked_parameters _ _ _ _ (SerialSourceStage checked)=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract);
  tiled_output_fold_decoded_base:nat;
  tiled_output_fold_fresh_source_checked:tiled_output_fold_source_fresh_base source=Some tiled_output_fold_decoded_base;
  tiled_output_fold_decoded_checked:checked_tiled_output_fold_decoded_mapping tiled_output_fold_decoded_base tiled_output_fold_prepared_site tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles tiled_output_fold_prepared_static
    (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract)));
  tiled_output_fold_caller_identities_checked:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    rectangular_parameter_identities_check tiled_output_fold_decoded_base (rectangular_row_induction description)
      (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))=true;
  tiled_output_fold_source_bounds_checked:tiled_output_fold_source_bounds (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked;
  tiled_output_fold_thread_execution:checked_contextual_mapped_value_tree (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract)))
    (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles);
  tiled_output_fold_prefix_execution:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    checked_contextual_pure_prefix_facts (source_contract_index target)
      (launch_context_scope (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles))
      (contextual_value_initial_facts _ _ _ _ _ _ tiled_output_fold_thread_execution)
      (tiled_output_fold_mapping_prefix tiled_output_fold_decoded_base tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles tiled_output_fold_prepared_static description);
  tiled_output_fold_prepared_access_plan:rectangular_access_plan;
  tiled_output_fold_access_plan_checked:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
      (tiled_output_fold_mapping_ids tiled_output_fold_decoded_base description) (tiled_output_fold_mapping_prefix tiled_output_fold_decoded_base tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles tiled_output_fold_prepared_static description)
      (rectangular_setup (rectangular_row description)) (RegionEnd YieldExit [])=Some tiled_output_fold_prepared_access_plan;
  tiled_output_fold_capacity_checked:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ tiled_output_fold_thread_execution)
      (rectangular_rows description) tiled_output_fold_prepared_access_plan=true;
  tiled_output_fold_prepared_stride:Z;
  tiled_output_fold_prepared_writes:list affine_access_footprint;
  tiled_output_fold_writes_checked:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    check_output_fold_strided_writes (checked_parameters _ _ _ _ (SerialSourceStage checked))
      (nested_column_seed (tiled_output_fold_mapping_ids tiled_output_fold_decoded_base description) (tiled_output_fold_mapping_prefix tiled_output_fold_decoded_base tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles tiled_output_fold_prepared_static description)
        (rectangular_setup (rectangular_row description)))
      (rectangular_plan_pitch tiled_output_fold_prepared_access_plan) (rectangular_body (rectangular_row description))=
      Some (tiled_output_fold_prepared_stride,tiled_output_fold_prepared_writes);
  tiled_output_fold_strided_capacity_checked:let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ tiled_output_fold_thread_execution)
      (rectangular_rows description) (strided_output_capacity_plan tiled_output_fold_prepared_access_plan tiled_output_fold_prepared_stride)=true;
  tiled_output_fold_prepared_footprints:list iteration_footprint;
  tiled_output_fold_footprints_checked:caller_region_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract)))=Some tiled_output_fold_prepared_footprints;
  tiled_output_fold_access_pairs_checked:let description:=serial_output_fold_data _ _
    (tiled_output_fold_original_form _ _ _ _ _ _ _ _ tiled_output_fold_decoded_checked) in
    let row:=rectangular_row description in
    fold_access_pairs_check (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema
      (rectangular_setup row)
      (nested_column_seed (tiled_output_fold_mapping_ids tiled_output_fold_decoded_base description)
        (tiled_output_fold_mapping_prefix tiled_output_fold_decoded_base tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles tiled_output_fold_prepared_static description) (rectangular_setup row))
      (rectangular_body row) tiled_output_fold_prepared_writes tiled_output_fold_prepared_footprints=true;
  tiled_output_fold_kernel_checked:launch_kernel_check target (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles)
    (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract)=true;
  tiled_output_fold_initialization:checked_launch_initialization
    (baseline_settings target (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ tiled_output_fold_next_contract)))
    (materialize_participants (tiled_output_fold_launch tiled_output_fold_prepared_grid tiled_output_fold_prepared_block tiled_output_fold_prepared_tiles) CompleteLaunchParticipants);
}.
Definition prepare_tiled_output_fold_source target source selector schema (checked:checked_serial_source target source selector schema) parameters
  : option (tiled_output_fold_preparation target source selector schema checked parameters).
Proof.
  destruct (tiled_output_fold_parameter_schema parameters) as [[[[[site grid] block] tiles] static]|] eqn:Eschema;[|exact None].
  destruct (certify_tiled_output_fold_geometry (source_contract_index target) grid block tiles) as [geometry|];[|exact None].
  destruct (check_launch (baseline_launch (selected_contract target)) (tiled_output_fold_launch grid block tiles)) as [[]|r| |r|r] eqn:Elaunch;
    [|exact None|exact None|exact None|exact None].
  destruct (tiled_output_fold_rewrite_source parameters source) as [next|] eqn:Erewrite;[|exact None].
  destruct (tiled_output_fold_source_fresh_base source) as [base|] eqn:Ebase;[|exact None].
  destruct (transport_source_input_contract target source next selector schema
    (plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked))) as [contract|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) eqn:Eparameters;[|exact None].
  destruct (certify_tiled_output_fold_decoded_mapping base site grid block tiles static (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [mapping|];[|exact None].
  pose (description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ mapping)).
  destruct (rectangular_parameter_identities_check base (rectangular_row_induction description)
    (rectangular_column_induction (rectangular_row description)) (checked_parameters _ _ _ _ (SerialSourceStage checked))) eqn:Eidentities;[|exact None].
  destruct (certify_rectangular_bounds default_admission_rules (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) (rectangular_prefix description) (rectangular_rows description)
    (rectangular_columns (rectangular_row description)) grid (block*tiles)) as [bounds|];[|exact None].
  destruct (certify_contextual_mapped_value_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) (tiled_output_fold_launch grid block tiles)) as [tree|];[|exact None].
  destruct (certify_launch_pure_prefix (source_contract_index target) (tiled_output_fold_launch grid block tiles)
    (contextual_value_initial_facts _ _ _ _ _ _ tree) (tiled_output_fold_mapping_prefix base grid block tiles static description)) as [prefix_execution|];[|exact None].
  destruct (check_rectangular_access_plan (source_contract_index target) (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (tiled_output_fold_mapping_ids base description) (tiled_output_fold_mapping_prefix base grid block tiles static description)
    (rectangular_setup (rectangular_row description)) (RegionEnd YieldExit [])) as [plan|] eqn:Eplan;[|exact None].
  destruct (rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ tree)
    (rectangular_rows description) plan) eqn:Ecapacity;[|exact None].
  destruct (check_output_fold_strided_writes (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (nested_column_seed (tiled_output_fold_mapping_ids base description) (tiled_output_fold_mapping_prefix base grid block tiles static description)
      (rectangular_setup (rectangular_row description))) (rectangular_plan_pitch plan) (rectangular_body (rectangular_row description)))
    as [[stride writes]|] eqn:Ewrites;[|exact None].
  destruct (rectangular_index_capacity_check (source_contract_index target) (contextual_value_initial_facts _ _ _ _ _ _ tree)
    (rectangular_rows description) (strided_output_capacity_plan plan stride)) eqn:Estridedcapacity;[|exact None].
  destruct (caller_region_footprints (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [footprints|] eqn:Efootprints;[|exact None].
  destruct (fold_access_pairs_check (checked_parameters _ _ _ _ (SerialSourceStage checked)) schema
    (rectangular_setup (rectangular_row description))
    (nested_column_seed (tiled_output_fold_mapping_ids base description)
      (tiled_output_fold_mapping_prefix base grid block tiles static description) (rectangular_setup (rectangular_row description)))
    (rectangular_body (rectangular_row description)) writes footprints) eqn:Eaccesspairs;[|exact None].
  destruct (launch_kernel_check target (tiled_output_fold_launch grid block tiles) (contract_decoded_kernel _ _ _ _ contract)) eqn:Ekernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target (tiled_output_fold_launch grid block tiles)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [initialization|];[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  exact (Some {|tiled_output_fold_next_source:=next;tiled_output_fold_next_contract:=contract;tiled_output_fold_prepared_site:=site;
    tiled_output_fold_prepared_grid:=grid;tiled_output_fold_prepared_block:=block;tiled_output_fold_prepared_tiles:=tiles;tiled_output_fold_prepared_static:=static;tiled_output_fold_geometry_checked:=geometry;tiled_output_fold_schema_checked:=Eschema;tiled_output_fold_rewrite_checked:=Erewrite;
    tiled_output_fold_launch_checked:=Elaunch;tiled_output_fold_parameters_equal:=Eparameters;tiled_output_fold_decoded_base:=base;tiled_output_fold_fresh_source_checked:=Ebase;
    tiled_output_fold_decoded_checked:=mapping;tiled_output_fold_caller_identities_checked:=Eidentities;tiled_output_fold_source_bounds_checked:=bounds;
    tiled_output_fold_thread_execution:=tree;tiled_output_fold_prefix_execution:=prefix_execution;tiled_output_fold_prepared_access_plan:=plan;tiled_output_fold_access_plan_checked:=Eplan;
    tiled_output_fold_capacity_checked:=Ecapacity;tiled_output_fold_prepared_stride:=stride;tiled_output_fold_prepared_writes:=writes;tiled_output_fold_writes_checked:=Ewrites;
    tiled_output_fold_strided_capacity_checked:=Estridedcapacity;
    tiled_output_fold_prepared_footprints:=footprints;tiled_output_fold_footprints_checked:=Efootprints;
    tiled_output_fold_access_pairs_checked:=Eaccesspairs;tiled_output_fold_kernel_checked:=Ekernel;
    tiled_output_fold_initialization:=initialization|}).
Defined.
Definition prepared_tiled_output_fold_shape target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) :=
  tiled_output_fold_launch (tiled_output_fold_prepared_grid _ _ _ _ _ _ prepared) (tiled_output_fold_prepared_block _ _ _ _ _ _ prepared) (tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared).
Definition prepared_tiled_output_fold_launch_plan target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) : source_launch_plan :=
  {|source_plan_shape:=prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}.
Theorem prepared_tiled_output_fold_adapter_preserves_caller target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) : forall input,
  input_values (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_values input /\
  input_caller (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_caller input /\
  input_instances (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) input)=input_instances input.
Proof. intros;repeat split;reflexivity. Qed.
