(** * Source-bound checked data for lane output mapping.
    No witness-specific answer or handwritten native candidate enters here. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import CompactParticipants NormalizedInvocation SourceInitialization Invocation KernelArguments Interleaving Barrier.
From Kcert.Analyses Require Import admission.AdmissionCertificate execution.StructuredEquality mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularCallerIdentities
 mapping.RectangularBounds mapping.NestedOwnership mapping.NestedIndexOwnership mapping.RectangularAccessPlan mapping.OutputFoldAccess
 affine.AffineAccessFootprints execution.StructuredFootprints execution.IterationFootprints execution.FoldAccessIndependence
 base.LaunchInitialization base.CompleteLaunchInitialization contextual.ContextualValueSourceAdmission contextual.ContextualPurePrefixFacts
 contextual.ContextualAdmission rewrite.NormalizedSourceRewrite mapping.RectangularLaneGroups mapping.LaneGroupPrefix.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport.
From Kcert.Forms.loop_output_fold_lanes Require Import Rewrite Decoded.
From Kcert.Analyses.mapping Require Import LaneGroupMapping.
Import ListNotations.
Open Scope Z_scope.
Definition lane_mapping_ids base description : nested_loop_ids:=
 {|nested_row_lower:=base;nested_row_upper:=rectangular_rows description;nested_row_step:=(base+1)%nat;
 nested_row_induction:=rectangular_row_induction description;nested_column_lower:=(base+2)%nat;
 nested_column_upper:=rectangular_columns(rectangular_row description);nested_column_step:=(base+3)%nat;
 nested_column_induction:=rectangular_column_induction(rectangular_row description)|}.
Definition lane_mapping_prefix base groups tiles rows columns description:=
 rectangular_prefix description++lane_generated_prefix base groups tiles rows columns.
Lemma lane_mapping_nested_shape : forall base groups tiles rows columns description,
 lane_decoded_mapping base groups tiles rows columns description=
 nested_top_region(lane_mapping_ids base description)(lane_mapping_prefix base groups tiles rows columns description)
  (rectangular_setup(rectangular_row description))(rectangular_body(rectangular_row description)).
Proof. intros;reflexivity. Qed.
Definition lane_geometry iw groups tiles rows columns:=
 0<groups /\0<tiles /\0<rows /\0<columns /\
 groups*tiles<scalar_half iw Index /\rows*columns<scalar_half iw Index /\
 groups*rows<scalar_half iw Index /\tiles*columns<scalar_half iw Index.
Definition certify_lane_geometry iw groups tiles rows columns:option(lane_geometry iw groups tiles rows columns).
Proof.
 destruct((0<?groups)&&(0<?tiles)&&(0<?rows)&&(0<?columns)&&
 (groups*tiles<?scalar_half iw Index)&&(rows*columns<?scalar_half iw Index)&&
 (groups*rows<?scalar_half iw Index)&&(tiles*columns<?scalar_half iw Index))eqn:Checked;[|exact None].
 repeat rewrite Bool.andb_true_iff in Checked;repeat rewrite Z.ltb_lt in Checked;refine(Some _). unfold lane_geometry;tauto.
Defined.
Record lane_output_preparation target source selector schema(checked:checked_serial_source target source selector schema)parameters:={
 lane_next_source:normalized_module;
 lane_next_contract:checked_source_input_contract target lane_next_source selector schema;
 lane_site:nat;lane_groups_count:Z;lane_tiles_count:Z;lane_rows_count:Z;lane_columns_count:Z;
 lane_geometry_checked:lane_geometry(source_contract_index target)lane_groups_count lane_tiles_count lane_rows_count lane_columns_count;
 lane_schema_checked:lane_parameter_schema parameters=Some(lane_site,lane_groups_count,lane_tiles_count,lane_rows_count,lane_columns_count);
 lane_rewrite_checked:lane_rewrite_source parameters source=Some lane_next_source;
 lane_launch_checked:check_launch(baseline_launch(selected_contract target))
  (lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count)=Returned tt;
 lane_parameters_equal:checked_parameters _ _ _ _(SerialSourceStage checked)=
  decoded_function_parameters(contract_decoded_kernel _ _ _ _ lane_next_contract);
 lane_base:nat;
 lane_decoded_checked:checked_lane_decoded_mapping lane_base lane_site lane_groups_count lane_tiles_count lane_rows_count lane_columns_count
  (checked_body _ _ _ _(SerialSourceStage checked))(decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ lane_next_contract)));
 lane_caller_identities_checked:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  rectangular_parameter_identities_check lane_base(rectangular_row_induction description)(rectangular_column_induction(rectangular_row description))
   (checked_parameters _ _ _ _(SerialSourceStage checked))=true;
 lane_source_bounds_checked:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  checked_rectangular_bounds(source_contract_index target)(source_contract_memory target)schema
   (checked_parameters _ _ _ _(SerialSourceStage checked))(rectangular_prefix description)(rectangular_rows description)
   (rectangular_columns(rectangular_row description))(lane_groups_count*lane_rows_count)(lane_tiles_count*lane_columns_count);
 lane_thread_execution:checked_contextual_mapped_value_tree(source_contract_index target)(source_contract_memory target)schema
  (decoded_function_parameters(contract_decoded_kernel _ _ _ _ lane_next_contract))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ lane_next_contract)))
  (lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count);
 lane_prefix_execution:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  checked_contextual_pure_prefix_facts(source_contract_index target)
   (launch_context_scope(lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count))
   (contextual_value_initial_facts _ _ _ _ _ _ lane_thread_execution)
   (lane_mapping_prefix lane_base lane_groups_count lane_tiles_count lane_rows_count lane_columns_count description);
 lane_access_plan:rectangular_access_plan;
 lane_access_checked:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  check_rectangular_access_plan(source_contract_index target)(checked_parameters _ _ _ _(SerialSourceStage checked))
   (lane_mapping_ids lane_base description)(lane_mapping_prefix lane_base lane_groups_count lane_tiles_count lane_rows_count lane_columns_count description)
   (rectangular_setup(rectangular_row description))(RegionEnd YieldExit[])=Some lane_access_plan;
 lane_capacity_checked:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  rectangular_index_capacity_check(source_contract_index target)(contextual_value_initial_facts _ _ _ _ _ _ lane_thread_execution)
   (rectangular_rows description)lane_access_plan=true;
 lane_writes:list affine_access_footprint;
 lane_writes_checked:let description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ lane_decoded_checked)in
  check_output_fold_writes(checked_parameters _ _ _ _(SerialSourceStage checked))
   (nested_column_seed(lane_mapping_ids lane_base description)
    (lane_mapping_prefix lane_base lane_groups_count lane_tiles_count lane_rows_count lane_columns_count description)
    (rectangular_setup(rectangular_row description)))(rectangular_plan_pitch lane_access_plan)(rectangular_body(rectangular_row description))=Some lane_writes;
 lane_footprints:list iteration_footprint;
 lane_footprints_checked:caller_region_footprints(checked_parameters _ _ _ _(SerialSourceStage checked))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ lane_next_contract)))=Some lane_footprints;
 lane_read_pairs_checked:fold_caller_pairs_check schema lane_footprints=true;
 lane_write_pairs_checked:fold_write_pairs_check schema lane_writes=true;
 lane_kernel_checked:launch_kernel_check target(lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count)
  (contract_decoded_kernel _ _ _ _ lane_next_contract)=true;
 lane_initialization:checked_launch_initialization
  (baseline_settings target(lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count))(baseline_barriers(selected_contract target))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ lane_next_contract)))
  (materialize_participants(lane_group_launch lane_groups_count lane_tiles_count lane_rows_count lane_columns_count)CompleteLaunchParticipants)
}.
Definition prepare_lane_output_source target source selector schema(checked:checked_serial_source target source selector schema)parameters:
 option(lane_output_preparation target source selector schema checked parameters).
Proof.
 destruct(lane_parameter_schema parameters)as[[[[[site groups]tiles]rows]columns]|]eqn:Schema;[|exact None].
 destruct(certify_lane_geometry(source_contract_index target)groups tiles rows columns)as[geometry|];[|exact None].
 destruct(check_launch(baseline_launch(selected_contract target))(lane_group_launch groups tiles rows columns))as[[]|r| |r|r]eqn:Launch;
  [|exact None|exact None|exact None|exact None].
 destruct(lane_rewrite_source parameters source)as[next|]eqn:Rewrite;[|exact None].
 destruct(Kcert.Forms.loop_output_fold_tiled.Rewrite.tiled_output_fold_source_fresh_base source)as[base|];[|exact None].
 destruct(transport_source_input_contract target source next selector schema(plan_contract _ _ _ _(serial_source_plan _ _ _ _ checked)))as[contract|];[|exact None].
 destruct(list_equalb parameter_pair_eqb(checked_parameters _ _ _ _(SerialSourceStage checked))
  (decoded_function_parameters(contract_decoded_kernel _ _ _ _ contract)))eqn:Parameters;[|exact None].
 destruct(certify_lane_decoded_mapping base site groups tiles rows columns(checked_body _ _ _ _(SerialSourceStage checked))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract))))as[mapping|];[|exact None].
 pose(description:=serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _ mapping)).
 destruct(rectangular_parameter_identities_check base(rectangular_row_induction description)
  (rectangular_column_induction(rectangular_row description))(checked_parameters _ _ _ _(SerialSourceStage checked)))eqn:Identities;[|exact None].
 destruct(certify_rectangular_bounds default_admission_rules(source_contract_index target)(source_contract_memory target)schema
  (checked_parameters _ _ _ _(SerialSourceStage checked))(rectangular_prefix description)(rectangular_rows description)
  (rectangular_columns(rectangular_row description))(groups*rows)(tiles*columns))as[bounds|];[|exact None].
 destruct(certify_contextual_mapped_value_execution(source_contract_index target)(source_contract_memory target)schema
  (decoded_function_parameters(contract_decoded_kernel _ _ _ _ contract))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract)))(lane_group_launch groups tiles rows columns))as[tree|];[|exact None].
 destruct(certify_launch_pure_prefix(source_contract_index target)(lane_group_launch groups tiles rows columns)
  (contextual_value_initial_facts _ _ _ _ _ _ tree)(lane_mapping_prefix base groups tiles rows columns description))as[prefix|];[|exact None].
 destruct(check_rectangular_access_plan(source_contract_index target)(checked_parameters _ _ _ _(SerialSourceStage checked))
  (lane_mapping_ids base description)(lane_mapping_prefix base groups tiles rows columns description)
  (rectangular_setup(rectangular_row description))(RegionEnd YieldExit[]))as[plan|]eqn:Plan;[|exact None].
 destruct(rectangular_index_capacity_check(source_contract_index target)(contextual_value_initial_facts _ _ _ _ _ _ tree)
  (rectangular_rows description)plan)eqn:Capacity;[|exact None].
 destruct(check_output_fold_writes(checked_parameters _ _ _ _(SerialSourceStage checked))
  (nested_column_seed(lane_mapping_ids base description)(lane_mapping_prefix base groups tiles rows columns description)
   (rectangular_setup(rectangular_row description)))(rectangular_plan_pitch plan)(rectangular_body(rectangular_row description)))as[writes|]eqn:Writes;[|exact None].
 destruct(caller_region_footprints(checked_parameters _ _ _ _(SerialSourceStage checked))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract))))as[footprints|]eqn:Footprints;[|exact None].
 destruct(fold_caller_pairs_check schema footprints)eqn:ReadPairs;[|exact None].
 destruct(fold_write_pairs_check schema writes)eqn:WritePairs;[|exact None].
 destruct(launch_kernel_check target(lane_group_launch groups tiles rows columns)(contract_decoded_kernel _ _ _ _ contract))eqn:Kernel;[|exact None].
 destruct(check_complete_launch_initialization(baseline_settings target(lane_group_launch groups tiles rows columns))(baseline_barriers(selected_contract target))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract))))as[initialization|];[|exact None].
 apply(list_equalb_spec _ _ parameter_pair_eqb_spec)in Parameters.
 exact(Some{|lane_next_source:=next;lane_next_contract:=contract;lane_site:=site;lane_groups_count:=groups;lane_tiles_count:=tiles;
 lane_rows_count:=rows;lane_columns_count:=columns;lane_geometry_checked:=geometry;lane_schema_checked:=Schema;lane_rewrite_checked:=Rewrite;
 lane_launch_checked:=Launch;lane_parameters_equal:=Parameters;lane_base:=base;lane_decoded_checked:=mapping;
 lane_caller_identities_checked:=Identities;lane_source_bounds_checked:=bounds;lane_thread_execution:=tree;lane_prefix_execution:=prefix;
 lane_access_plan:=plan;lane_access_checked:=Plan;lane_capacity_checked:=Capacity;lane_writes:=writes;lane_writes_checked:=Writes;
 lane_footprints:=footprints;lane_footprints_checked:=Footprints;lane_read_pairs_checked:=ReadPairs;lane_write_pairs_checked:=WritePairs;
 lane_kernel_checked:=Kernel;lane_initialization:=initialization|}).
Defined.
Definition prepared_lane_shape target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 lane_group_launch(lane_groups_count _ _ _ _ _ _ prepared)(lane_tiles_count _ _ _ _ _ _ prepared)
 (lane_rows_count _ _ _ _ _ _ prepared)(lane_columns_count _ _ _ _ _ _ prepared).
Definition prepared_lane_launch_plan target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):source_launch_plan:=
 {|source_plan_shape:=prepared_lane_shape _ _ _ _ _ _ prepared;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}.
