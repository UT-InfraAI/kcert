(** Actual completed source/candidate participants from checked whole programs,
    including every initialized-memory extension reached between participants. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree
 contextual.ContextualValueSourceAdmission admission.ArgumentAdmission admission.MappedCollectiveAdmission
 staging.DenseOutputSource staging.RegisterProductRegion staging.ProductPhaseAdmission mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import ProductExactAdmission CompleteProductThreadMemory.
Import ListNotations.
Theorem checked_contextual_value_caller_runs_in_extension : forall iw cfg schema parameters body shape
 (checked:checked_contextual_mapped_value_tree iw cfg schema parameters body shape)context values entries arguments memory,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->memory_initialized_extension(listed_memory entries)memory->
 exists fuel final,eval_region_in_context fuel iw cfg context ReturnExit[]body(argument_environment arguments)memory=Returned([],final)/\
 memory_initialized_extension(listed_memory entries)final.
Proof.
 intros iw cfg schema parameters body shape checked context values entries arguments memory Caller Arguments Scope Context Extension.
 set(admitted:=contextual_value_tree_admission _ _ _ _ _ _(contextual_value_body _ _ _ _ _ _ checked)).
 set(fuel:=N.to_nat(contextual_value_region_admission_budget _ _ _ _ _ _ admitted)).
 destruct(contextual_value_region_admission_total _ _ _ _ _ _ admitted cfg context(listed_memory entries)(argument_environment arguments)memory fuel
  Scope Context ltac:(eapply generated_argument_environment;[exact Caller|exact Arguments|exact(contextual_value_facts_generated _ _ _ _ _ _ checked)])
  Extension(Nat.le_refl _))as[outputs[final[Run[Typed Final]]]].
 inversion Typed;subst outputs;exists fuel,final;split;assumption.
Qed.

Theorem checked_exact_product_constructs_paired_participant : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_exact_source iw cfg shape schema parameters base geometry description)
 limits physical values entries arguments memory,
 iw=launch_index_width limits->check_bound_launch_context limits shape physical=Returned tt->
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 rectangular_body(rectangular_row(dense_output_grid description))=described_dense_output_reduction(dense_output_inner description)->
 memory_initialized_extension(listed_memory entries)memory->
 exists first_fuel second_fuel final,
 eval_region_in_context first_fuel iw cfg(PhysicalContext limits physical)ReturnExit[]
  (described_rectangular_region(dense_output_grid description))(argument_environment arguments)memory=Returned([],final)/\
 eval_region_in_context second_fuel iw cfg(PhysicalContext limits physical)ReturnExit[]
  (register_product_source_region base geometry description)(argument_environment arguments)memory=Returned([],final)/\
 memory_initialized_extension(listed_memory entries)final.
Proof.
 intros iw cfg shape schema parameters base geometry description checked limits physical values entries arguments memory
 Width Launch Caller Arguments Body Extension.
 assert(Context:check_execution_context iw(PhysicalContext limits physical)=Returned tt)
  by(subst iw;eapply bound_context_execution;exact Launch).
 assert(Scope:launch_context_scope shape(PhysicalContext limits physical)).
 { exists limits,physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Launch))]. }
 destruct(checked_contextual_value_caller_runs_in_extension _ _ _ _ _ _(exact_original_admission _ _ _ _ _ _ _ _ checked)
  _ _ _ _ memory Caller Arguments Scope Context Extension)as[first_fuel[first[First FirstExtension]]].
 destruct(checked_contextual_value_caller_runs_in_extension _ _ _ _ _ _(phase_candidate_admission _ _ _ _ _ _ _ _(exact_phase _ _ _ _ _ _ _ _ checked))
  _ _ _ _ memory Caller Arguments Scope Context Extension)as[second_fuel[second[Second SecondExtension]]].
 pose proof(checked_product_complete_thread_memory _ _ _ _ _ _ _ _(exact_values _ _ _ _ _ _ _ _ checked)
  limits physical values entries arguments memory first_fuel second_fuel first second Width Launch
  (phase_parameter_ids _ _ _ _ _ _ _ _(exact_phase _ _ _ _ _ _ _ _ checked))Caller Arguments Extension Body First Second)as Equal.
 subst second;exists first_fuel,second_fuel,first;split;[exact First|];split;[exact Second|exact FirstExtension].
Qed.
