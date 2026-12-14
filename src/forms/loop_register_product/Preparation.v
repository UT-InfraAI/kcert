(** Source-bound reconstruction and admission for the exact register product.
    Only an already admitted complete launch is accepted. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory CompactParticipants NormalizedInvocation SourceInitialization Invocation Interleaving Barrier.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import execution.StructuredEquality base.LaunchInitialization base.CompleteLaunchInitialization
 staging.RegisterProductRegion staging.DenseOutputSource.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded.
From Kcert.Forms.loop_register_product Require Import Rewrite.
From Kcert.Analyses.staging Require Import ProductExactAdmission.
Import ListNotations.
Definition register_product_selected_emission target source:=print_normalized_module_checked_with_transport
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end)
 (baseline_vector_transport(selected_contract target))source.
Record register_product_preparation target source selector schema
 (checked:checked_source_stage target source selector schema)parameters:={
 rp_next_source:normalized_module;
 rp_next_contract:checked_source_input_contract target rp_next_source selector schema;
 rp_site:nat;rp_geometry:register_product_geometry;
 rp_schema_checked:register_product_parameter_schema parameters=Some(rp_site,rp_geometry);
 rp_rewrite_checked:register_product_rewrite_source parameters source=Some rp_next_source;
 rp_plan:source_launch_plan;rp_plan_equal:source_stage_launch _ _ _ _ checked=rp_plan;
 rp_plan_complete:source_plan_participants rp_plan=CompleteLaunchParticipants;
 rp_fresh:nat;rp_fresh_checked:parallel_source_fresh_base source=Some rp_fresh;
 rp_parameters_equal:checked_parameters _ _ _ _ checked=decoded_function_parameters(contract_decoded_kernel _ _ _ _ rp_next_contract);
 rp_region:checked_register_product_region(map fst(checked_parameters _ _ _ _ checked))rp_fresh rp_geometry
  (checked_body _ _ _ _ checked)(decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ rp_next_contract)));
 rp_exact:checked_product_exact_source(source_contract_index target)(source_contract_memory target)(source_plan_shape rp_plan)
  schema(checked_parameters _ _ _ _ checked)rp_fresh rp_geometry(product_source_description _ _ _ _ _ rp_region);
 rp_original_kernel:launch_kernel_check target(source_plan_shape rp_plan)(checked_kernel _ _ _ _ checked)=true;
 rp_original_initialization:checked_launch_initialization(baseline_settings target(source_plan_shape rp_plan))(baseline_barriers(selected_contract target))
  (checked_body _ _ _ _ checked)(materialize_participants(source_plan_shape rp_plan)CompleteLaunchParticipants);
 rp_candidate_kernel:launch_kernel_check target(source_plan_shape rp_plan)(contract_decoded_kernel _ _ _ _ rp_next_contract)=true;
 rp_candidate_initialization:checked_launch_initialization(baseline_settings target(source_plan_shape rp_plan))(baseline_barriers(selected_contract target))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ rp_next_contract)))
  (materialize_participants(source_plan_shape rp_plan)CompleteLaunchParticipants);
 rp_emitted_text:string;rp_emission_checked:register_product_selected_emission target rp_next_source=Some rp_emitted_text
}.
Definition prepare_register_product_source target source selector schema
 (checked:checked_source_stage target source selector schema)parameters:
 option(register_product_preparation target source selector schema checked parameters).
Proof.
 destruct checked as[serial|launched];[exact None|].
 pose(checked:=LaunchedSourceStage launched).
 destruct(register_product_parameter_schema parameters)as[[site geometry]|]eqn:Schema;[|exact None].
 pose(plan:=source_stage_launch _ _ _ _ checked).
 destruct(source_plan_participants plan)eqn:Participants;[exact None|].
 destruct(parallel_source_fresh_base source)as[fresh|]eqn:Fresh;[|exact None].
 destruct(register_product_rewrite_source parameters source)as[next|]eqn:Rewrite;[|exact None].
 destruct(transport_source_input_contract target source next selector schema(source_stage_contract_record _ _ _ _ checked))as[contract|];[|exact None].
 destruct(list_equalb parameter_pair_eqb(checked_parameters _ _ _ _ checked)(decoded_function_parameters(contract_decoded_kernel _ _ _ _ contract)))eqn:Parameters;[|exact None].
 apply(list_equalb_spec _ _ parameter_pair_eqb_spec)in Parameters.
 destruct(certify_register_product_region(map fst(checked_parameters _ _ _ _ checked))fresh geometry(checked_body _ _ _ _ checked)
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract))))as[region|];[|exact None].
 destruct(certify_product_exact_source(source_contract_index target)(source_contract_memory target)(source_plan_shape plan)schema
  (checked_parameters _ _ _ _ checked)fresh geometry(product_source_description _ _ _ _ _ region))as[exact_checked|];[|exact None].
 destruct(launch_kernel_check target(source_plan_shape plan)(checked_kernel _ _ _ _ checked))eqn:OriginalKernel;[|exact None].
 destruct(check_complete_launch_initialization(baseline_settings target(source_plan_shape plan))(baseline_barriers(selected_contract target))(checked_body _ _ _ _ checked))
  as[original_initialization|];[|exact None].
 destruct(launch_kernel_check target(source_plan_shape plan)(contract_decoded_kernel _ _ _ _ contract))eqn:CandidateKernel;[|exact None].
 destruct(check_complete_launch_initialization(baseline_settings target(source_plan_shape plan))(baseline_barriers(selected_contract target))
  (decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _ contract))))as[candidate_initialization|];[|exact None].
 destruct(register_product_selected_emission target next)as[emitted|]eqn:Emission;[|exact None].
 exact(Some{|rp_next_source:=next;rp_next_contract:=contract;rp_site:=site;rp_geometry:=geometry;rp_schema_checked:=Schema;rp_rewrite_checked:=Rewrite;
  rp_plan:=plan;rp_plan_equal:=eq_refl;rp_plan_complete:=Participants;rp_fresh:=fresh;rp_fresh_checked:=Fresh;rp_parameters_equal:=Parameters;
  rp_region:=region;rp_exact:=exact_checked;rp_original_kernel:=OriginalKernel;rp_original_initialization:=original_initialization;
  rp_candidate_kernel:=CandidateKernel;rp_candidate_initialization:=candidate_initialization;rp_emitted_text:=emitted;rp_emission_checked:=Emission|}).
Defined.
