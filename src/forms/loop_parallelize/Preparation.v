(** * Checked structural, caller, and launch premises for elementwise mapping.
    loop.parallelize and loop.output-group share this rewrite and launch; each
    adds its own independence evidence. MappedRefinement proves the source
    refinement once for both. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StaticTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.machine Require Import CompactParticipants NormalizedInvocation SourceInitialization Invocation
  FiniteMemory KernelArguments MemoryTotality FixedViews Progress CollectiveRank PhaseAdmission.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import base.AnalysisInterface base.OperationQueries execution.IterationIndependence admission.MappedSourceAdmission admission.ArgumentAdmission base.ContractInitialization base.LaunchInitialization base.CompleteLaunchInitialization admission.MappedCollectiveAdmission mapping.SerialElementwiseForm execution.StructuredEquality execution.IterationControl.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStepCheck SourceContractTransport MappedSourceInitialization.
From Kcert.Forms.loop_parallelize Require Import Rewrite Decoded.
Import ListNotations.
Open Scope Z_scope.

Definition parallel_form_mapping base description := iteration_prefix_region
  (elementwise_prefix description++parallel_decoded_generated base) (base+5)%nat (elementwise_upper description)
  (base+6)%nat (elementwise_induction description) (elementwise_body description).

Record mapped_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  mapped_next_source:normalized_module;
  mapped_next_contract:checked_source_input_contract target mapped_next_source selector schema;
  mapped_prepared_shape:launch_shape;
  mapped_prepared_site:nat;
  mapped_schema_checked:parallel_parameter_schema parameters=Some (mapped_prepared_site,mapped_prepared_shape);
  mapped_rewrite_checked:parallel_rewrite_source parameters source=Some mapped_next_source;
  mapped_stride_checked:(0 <? dim_x (launch_grid mapped_prepared_shape)*dim_x (launch_block mapped_prepared_shape)) &&
    (dim_x (launch_grid mapped_prepared_shape)*dim_x (launch_block mapped_prepared_shape) <? scalar_half (source_contract_index target) Index)=true;
  mapped_launch_checked:check_launch (baseline_launch (selected_contract target)) mapped_prepared_shape=Returned tt;
  mapped_parameters_equal:
    checked_parameters _ _ _ _ (SerialSourceStage checked)=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ mapped_next_contract);
  mapped_original_instruction:Kcert.Spec.ir.StructuredIR.structured_instruction;
  mapped_site_checked:instruction_at_path [mapped_prepared_site] (checked_body _ _ _ _ (SerialSourceStage checked))=
    Some mapped_original_instruction;
  mapped_decoded_base:nat;
  mapped_fresh_source_checked:parallel_source_fresh_base source=Some mapped_decoded_base;
  mapped_original_form:checked_serial_elementwise_form mapped_decoded_base (checked_body _ _ _ _ (SerialSourceStage checked));
  mapped_form_mapping_checked:decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ mapped_next_contract))=
    parallel_form_mapping mapped_decoded_base (serial_elementwise_data _ _ mapped_original_form);
  mapped_decoded_checked:parallel_decoded_rewrite mapped_decoded_base mapped_prepared_site []
    (checked_body _ _ _ _ (SerialSourceStage checked))=
    Some (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ mapped_next_contract)));
  mapped_thread_execution:checked_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ mapped_next_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ mapped_next_contract))) mapped_prepared_shape;
  mapped_kernel_checked:launch_kernel_check target mapped_prepared_shape
    (contract_decoded_kernel _ _ _ _ mapped_next_contract)=true;
  mapped_initialization:checked_launch_initialization (baseline_settings target mapped_prepared_shape)
    (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ mapped_next_contract)))
    (materialize_participants mapped_prepared_shape CompleteLaunchParticipants);
}.

Definition prepare_mapped_source target source selector schema
  (checked:checked_serial_source target source selector schema) parameters
  : option (mapped_preparation target source selector schema checked parameters).
Proof.
  destruct (parallel_parameter_schema parameters) as [[site shape]|] eqn:Eschema;[|exact None].
  destruct (check_launch (baseline_launch (selected_contract target)) shape) as [[]|r| |r|r] eqn:Elaunch;
    [|exact None|exact None|exact None|exact None].
  destruct ((0 <? dim_x (launch_grid shape)*dim_x (launch_block shape)) &&
    (dim_x (launch_grid shape)*dim_x (launch_block shape) <? scalar_half (source_contract_index target) Index)) eqn:Estride;[|exact None].
  destruct (instruction_at_path [site] (checked_body _ _ _ _ (SerialSourceStage checked))) as [instruction|] eqn:Esite;
    [|exact None].
  destruct (parallel_rewrite_source parameters source) as [next|] eqn:Erewrite;[|exact None].
  destruct (parallel_source_fresh_base source) as [base|] eqn:Ebase;[|exact None].
  destruct (certify_serial_elementwise_form base (checked_body _ _ _ _ (SerialSourceStage checked))) as [original_form|];[|exact None].
  destruct (transport_source_input_contract target source next selector schema
    (plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked))) as [contract|] eqn:Econtract;[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) eqn:Eparameters;[|exact None].
  destruct (parallel_decoded_correspondence base site (checked_body _ _ _ _ (SerialSourceStage checked))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) eqn:Edecoded;[|exact None].
  destruct (structured_region_equalb (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))
    (parallel_form_mapping base (serial_elementwise_data _ _ original_form))) eqn:Eform_mapping;[|exact None].
  destruct (certify_mapped_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) shape) as [mapped|];[|exact None].
  destruct (launch_kernel_check target shape (contract_decoded_kernel _ _ _ _ contract)) eqn:Ekernel;[|exact None].
  destruct (check_complete_launch_initialization (baseline_settings target shape) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [initialization|];[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  exact (Some {|mapped_next_source:=next;mapped_next_contract:=contract;mapped_prepared_shape:=shape;
    mapped_prepared_site:=site;mapped_schema_checked:=Eschema;mapped_rewrite_checked:=Erewrite;
    mapped_stride_checked:=Estride;mapped_launch_checked:=Elaunch;mapped_parameters_equal:=Eparameters;
    mapped_original_instruction:=instruction;mapped_site_checked:=Esite;
    mapped_thread_execution:=mapped;
    mapped_decoded_base:=base;mapped_fresh_source_checked:=Ebase;
    mapped_original_form:=original_form;mapped_form_mapping_checked:=proj1 (structured_region_equalb_spec _ _) Eform_mapping;
    mapped_decoded_checked:=parallel_decoded_correspondence_sound _ _ _ _ Edecoded;
    mapped_kernel_checked:=Ekernel;mapped_initialization:=initialization|}).
Defined.

Definition mapped_launch_plan target source selector schema checked parameters
  (prepared:mapped_preparation target source selector schema checked parameters) : source_launch_plan :=
  {|source_plan_shape:=mapped_prepared_shape _ _ _ _ _ _ prepared;
    source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0%Z|}.
Theorem mapped_adapter_preserves_caller target source selector schema checked parameters
  (prepared:mapped_preparation target source selector schema checked parameters) : forall input,
  input_values (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) input)=input_values input /\
  input_caller (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) input)=input_caller input /\
  input_instances (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) input)=input_instances input.
Proof. intros;repeat split;reflexivity. Qed.

Theorem mapped_thread_complete : forall target source selector schema checked parameters
    (prepared:mapped_preparation target source selector schema checked parameters) limits context values entries arguments,
  Kcert.Spec.problem.InputContract.input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  Kcert.Spec.machine.KernelArguments.attach_arguments
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))
    values=Returned arguments ->
  check_execution_context (source_contract_index target) (PhysicalContext limits context)=Returned tt ->
  context_launch context=mapped_prepared_shape _ _ _ _ _ _ prepared ->
  exists final,Kcert.Spec.ir.StructuredIR.eval_region_in_context
    (N.to_nat (mapped_execution_budget _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ prepared)))
    (source_contract_index target) (source_contract_memory target) (PhysicalContext limits context)
    Kcert.Spec.ir.StructuredIR.ReturnExit []
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared))))
    (Kcert.Spec.machine.KernelArguments.argument_environment arguments) (Kcert.Spec.machine.FiniteMemory.listed_memory entries)=Returned ([],final).
Proof.
  intros target source selector schema checked parameters prepared limits context values entries arguments Hi Ha Hcontext Hshape.
  rewrite (mapped_parameters_equal _ _ _ _ _ _ prepared) in Hi.
  destruct (mapped_source_execution_total _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ prepared)
    limits context values entries arguments Hi Ha Hcontext Hshape) as [final [Efinal Hrest]].
  exists final;exact Efinal.
Qed.

Theorem mapped_initialized : forall target source selector schema checked parameters
  (prepared:mapped_preparation target source selector schema checked parameters) values entries,
  Kcert.Spec.problem.InputContract.input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true -> exists invocation arguments,
    prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ prepared) selector
      (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation /\
    attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))
      values=Returned arguments /\
    prepared_initial invocation=initial_launch_state (baseline_settings target (mapped_prepared_shape _ _ _ _ _ _ prepared))
      (baseline_barriers (selected_contract target))
      (materialize_participants (mapped_prepared_shape _ _ _ _ _ _ prepared) CompleteLaunchParticipants)
      (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared))))
      (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  rewrite (mapped_parameters_equal _ _ _ _ _ _ prepared) in Hi.
  exact (mapped_source_prepared _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared) _ _
    (mapped_kernel_checked _ _ _ _ _ _ prepared) (mapped_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals).
Qed.

Theorem mapped_collective_invariant : forall target source selector schema checked parameters
  (prepared:mapped_preparation target source selector schema checked parameters) values entries invocation,
  Kcert.Spec.problem.InputContract.input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (mapped_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (mapped_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  forall state,reachable_collective (prepared_initial invocation) state -> mapped_collective_admitted (listed_memory entries) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Einvocation state Hreachable.
  destruct (mapped_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [initial [arguments [Einitial [Earguments Estate]]]].
  rewrite Einvocation in Einitial;inversion Einitial;subst initial.
  apply (mapped_collective_reachable (listed_memory entries) (prepared_initial invocation) state);[|exact Hreachable].
  rewrite Estate;apply (mapped_initial_launch_admitted
    (baseline_settings target (mapped_prepared_shape _ _ _ _ _ _ prepared))
    (baseline_barriers (selected_contract target))
    (materialize_participants (mapped_prepared_shape _ _ _ _ _ _ prepared) CompleteLaunchParticipants)
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared))))
    (argument_environment arguments) (listed_memory entries) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))
    (mapped_thread_execution _ _ _ _ _ _ prepared)).
  - exact (initialization_contexts_checked _ _ _ _ (mapped_initialization _ _ _ _ _ _ prepared)).
  - destruct (launch_kernel_check_sound _ _ _ (mapped_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hfixed _]]]]]]]]]];exact Hfixed.
  - destruct (launch_kernel_check_sound _ _ _ (mapped_kernel_checked _ _ _ _ _ _ prepared))
      as [_ [_ [_ [Hidentity Hrest]]]].
    eapply contract_argument_environment_injective;[|exact Hidentity|exact Earguments].
    rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros context Hcontext;eapply (generated_argument_environment _ _ _
      (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (mapped_next_contract _ _ _ _ _ _ prepared)))
      schema values entries arguments _).
    + rewrite <-(mapped_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
    + exact Earguments.
    + exact (mapped_facts_generated _ _ _ _ _ _ (mapped_thread_execution _ _ _ _ _ _ prepared)).
Qed.

(** loop.parallelize adds iteration independence of the mapped loop. *)
Record parallel_preparation target source selector schema
    (checked:checked_serial_source target source selector schema) parameters := {
  parallel_mapped:mapped_preparation target source selector schema checked parameters;
  parallel_independence_checked:iteration_independence_predicate
    {|iteration_parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked);iteration_schema:=schema;
      iteration_instruction:=mapped_original_instruction _ _ _ _ _ _ parallel_mapped|} tt tt;
}.

Definition prepare_parallel_source target source selector schema
  (checked:checked_serial_source target source selector schema) parameters
  : option (parallel_preparation target source selector schema checked parameters).
Proof.
  destruct (prepare_mapped_source target source selector schema checked parameters) as [mapped|];[|exact None].
  destruct (iteration_independence_check {|iteration_parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked);
    iteration_schema:=schema;iteration_instruction:=mapped_original_instruction _ _ _ _ _ _ mapped|} tt tt) eqn:Eindependence;
    [|exact None|exact None].
  refine (Some {|parallel_mapped:=mapped;parallel_independence_checked:=_|}).
  apply (analysis_check_sound _ iteration_independence_analysis);exact Eindependence.
Defined.
