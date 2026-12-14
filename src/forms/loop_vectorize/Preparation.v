(** * Checked data for generic width-four and width-eight source grouping.
    Preparation recomputes structure from the current source and contract.
    Collective admission and complete refinement are constructed separately. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes StaticTypes ExecutionOutcome StructuredIR StaticStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants NormalizedInvocation AddressBinding.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import base.AnalysisInterface execution.IterationIndependence admission.MappedSourceAdmission base.LaunchInitialization base.CompleteLaunchInitialization execution.StructuredEquality vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorTemplateForward.
From Kcert.Analyses Require Import mapping.SerialElementwiseForm.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport.
From Kcert.Forms.loop_parallelize Require Import Decoded.
From Kcert.Forms.loop_vectorize Require Import Rewrite Description Decoded Reference.
Import ListNotations.
Open Scope Z_scope.

Definition vector_one_dimensional_shape shape:=
  (dim_y (launch_grid shape)=?1) && (dim_z (launch_grid shape)=?1) &&
  (dim_y (launch_block shape)=?1) && (dim_z (launch_block shape)=?1) &&
  (0<?dim_x (launch_grid shape)) && (0<?dim_x (launch_block shape)).
Definition vector_stride_check target shape:=
  (0<?dim_x (launch_grid shape)*dim_x (launch_block shape)) &&
  (dim_x (launch_grid shape)*dim_x (launch_block shape)<?scalar_half (source_contract_index target) Index).
Definition vector_static_scope_check (parameters:list (nat*runtime_type)) fresh description:=
  Nat.ltb (vector_mapping_base description+6)%nat fresh &&
  forallb (fun parameter=>Nat.ltb (fst parameter) (vector_mapping_base description)) parameters &&
  mapping_ids_distinctb (map fst parameters++flat_map instruction_result_ids (vector_common_prefix description)++
    vector_decoded_local_ids description).
Definition vector_selected_emission target source:=print_normalized_module_checked_with_transport
  (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end)
  (baseline_vector_transport (selected_contract target)) source.
Record vector_preparation target source selector schema
    (checked:checked_source_stage target source selector schema) parameters := {
  vector_next_source:normalized_module;
  vector_next_contract:checked_source_input_contract target vector_next_source selector schema;
  vector_prepared_site:nat;
  vector_prepared_width:nat;
  vector_schema_checked:vector_parameter_schema parameters=Some (vector_prepared_site,vector_prepared_width);
  vector_rewrite_checked:vector_rewrite_source parameters source=Some vector_next_source;
  vector_prepared_plan:source_launch_plan;
  vector_plan_equal:source_stage_launch _ _ _ _ checked=vector_prepared_plan;
  vector_plan_complete:source_plan_participants vector_prepared_plan=CompleteLaunchParticipants;
  vector_shape_checked:vector_one_dimensional_shape (source_plan_shape vector_prepared_plan)=true;
  vector_stride_checked:vector_stride_check target (source_plan_shape vector_prepared_plan)=true;
  vector_fresh:nat;
  vector_fresh_checked:parallel_source_fresh_base source=Some vector_fresh;
  vector_original_form:checked_vector_mapped_form (checked_body _ _ _ _ checked);
  vector_site_checked:vector_prepared_site=(List.length (vector_common_prefix (vector_mapped_data _ vector_original_form))+7)%nat;
  vector_scope_checked:vector_static_scope_check (checked_parameters _ _ _ _ checked) vector_fresh
    (vector_mapped_data _ vector_original_form)=true;
  vector_parameters_equal:checked_parameters _ _ _ _ checked=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ vector_next_contract);
  vector_independence_checked:iteration_independence_check
    {|iteration_parameters:=checked_parameters _ _ _ _ checked;iteration_schema:=schema;
      iteration_instruction:=ForInstruction (vector_mapping_base (vector_mapped_data _ vector_original_form)+5)%nat
        (vector_original_upper (vector_mapped_data _ vector_original_form))
        (vector_mapping_base (vector_mapped_data _ vector_original_form)+6)%nat
        (vector_original_induction (vector_mapped_data _ vector_original_form)) [] [] [] []
        (vector_original_body (vector_mapped_data _ vector_original_form))|} tt tt=WitnessProved;
  vector_template:vector_template_result;
  vector_decoded_checked:vector_decoded_candidate_check vector_prepared_width vector_fresh (vector_mapped_data _ vector_original_form)
    (vector_normalized_source_transports vector_next_source)
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ vector_next_contract)))=Some vector_template;
  vector_macro_order_checked:vector_macro_orderb (vector_fresh+vector_prepared_width+6+vector_prepared_width*vector_fresh)%nat
    (vector_normalized_source_transports vector_next_source)=true;
  vector_original_execution:checked_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ checked) (checked_body _ _ _ _ checked) (source_plan_shape vector_prepared_plan);
  vector_original_kernel_checked:launch_kernel_check target (source_plan_shape vector_prepared_plan)
    (checked_kernel _ _ _ _ checked)=true;
  vector_original_initialization:checked_launch_initialization (baseline_settings target (source_plan_shape vector_prepared_plan))
    (baseline_barriers (selected_contract target)) (checked_body _ _ _ _ checked)
    (materialize_participants (source_plan_shape vector_prepared_plan) CompleteLaunchParticipants);
  vector_reference:checked_vector_reference (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ checked) (vector_mapped_data _ vector_original_form);
  vector_next_execution:checked_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ vector_next_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ vector_next_contract))) (source_plan_shape vector_prepared_plan);
  vector_kernel_checked:launch_kernel_check target (source_plan_shape vector_prepared_plan)
    (contract_decoded_kernel _ _ _ _ vector_next_contract)=true;
  vector_initialization:checked_launch_initialization (baseline_settings target (source_plan_shape vector_prepared_plan))
    (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ vector_next_contract)))
    (materialize_participants (source_plan_shape vector_prepared_plan) CompleteLaunchParticipants);
  vector_emitted_text:Strings.String.string;
  vector_emission_checked:vector_selected_emission target vector_next_source=Some vector_emitted_text
}.

Definition prepare_vector_source target source selector schema
  (checked:checked_source_stage target source selector schema) parameters
  : option (vector_preparation target source selector schema checked parameters).
Proof.
  destruct checked as [serial|launched];[exact None|].
  pose (checked:=LaunchedSourceStage launched).
  destruct (vector_parameter_schema parameters) as [[site width]|] eqn:Eschema;[|exact None].
  pose (plan:=source_stage_launch _ _ _ _ checked).
  destruct (source_plan_participants plan) eqn:Eparticipants;[exact None|].
  destruct (vector_one_dimensional_shape (source_plan_shape plan)) eqn:Eshape;[|exact None].
  destruct (vector_stride_check target (source_plan_shape plan)) eqn:Estride;[|exact None].
  destruct (parallel_source_fresh_base source) as [fresh|] eqn:Efresh;[|exact None].
  destruct (certify_vector_mapped_form (checked_body _ _ _ _ checked)) as [form|];[|exact None].
  destruct (Nat.eqb site (List.length (vector_common_prefix (vector_mapped_data _ form))+7)%nat) eqn:Esite;[|exact None].
  apply Nat.eqb_eq in Esite.
  destruct (vector_static_scope_check (checked_parameters _ _ _ _ checked) fresh (vector_mapped_data _ form)) eqn:Escope;[|exact None].
  pose (description:=vector_mapped_data _ form).
  destruct (iteration_independence_check {|iteration_parameters:=checked_parameters _ _ _ _ checked;iteration_schema:=schema;
    iteration_instruction:=ForInstruction (vector_mapping_base description+5)%nat (vector_original_upper description)
      (vector_mapping_base description+6)%nat (vector_original_induction description) [] [] [] [] (vector_original_body description)|} tt tt)
    eqn:Eindependence;[|exact None|exact None].
  destruct (vector_rewrite_source parameters source) as [next|] eqn:Erewrite;[|exact None].
  destruct (transport_source_input_contract target source next selector schema (source_stage_contract_record _ _ _ _ checked))
    as [contract|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ checked)
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) eqn:Eparameters;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  destruct (vector_decoded_candidate_check width fresh description (vector_normalized_source_transports next)
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [template|] eqn:Edecoded;[|exact None].
  destruct (vector_macro_orderb (fresh+width+6+width*fresh)%nat (vector_normalized_source_transports next)) eqn:Eorder;[|exact None].
  destruct (certify_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ checked) (checked_body _ _ _ _ checked) (source_plan_shape plan)) as [original|];[|exact None].
  destruct (launch_kernel_check target (source_plan_shape plan) (checked_kernel _ _ _ _ checked)) eqn:Eoriginal_kernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target (source_plan_shape plan)) (baseline_barriers (selected_contract target))
    (checked_body _ _ _ _ checked)) as [original_initialization|];[|exact None].
  destruct (certify_vector_reference (source_contract_index target) (source_contract_memory target) schema
    (checked_parameters _ _ _ _ checked) description) as [reference|];[|exact None].
  destruct (certify_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) (source_plan_shape plan)) as [execution|];[|exact None].
  destruct (launch_kernel_check target (source_plan_shape plan) (contract_decoded_kernel _ _ _ _ contract)) eqn:Ekernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target (source_plan_shape plan)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [initialization|];[|exact None].
  destruct (vector_selected_emission target next) as [emitted|] eqn:Eemission;[|exact None].
  refine (Some {|vector_next_source:=next;vector_next_contract:=contract;vector_prepared_site:=site;vector_prepared_width:=width;
    vector_schema_checked:=Eschema;vector_rewrite_checked:=Erewrite;vector_prepared_plan:=plan;vector_plan_equal:=eq_refl;
    vector_plan_complete:=Eparticipants;vector_shape_checked:=Eshape;vector_stride_checked:=Estride;vector_fresh:=fresh;vector_fresh_checked:=Efresh;
    vector_original_form:=form;vector_site_checked:=Esite;vector_scope_checked:=Escope;vector_parameters_equal:=Eparameters;
    vector_independence_checked:=Eindependence;vector_template:=template;vector_decoded_checked:=Edecoded;vector_macro_order_checked:=Eorder;
    vector_original_execution:=original;vector_original_kernel_checked:=Eoriginal_kernel;vector_original_initialization:=original_initialization;
    vector_reference:=reference;vector_next_execution:=execution;vector_kernel_checked:=Ekernel;
    vector_initialization:=initialization;vector_emitted_text:=emitted;vector_emission_checked:=Eemission|}).
Defined.
