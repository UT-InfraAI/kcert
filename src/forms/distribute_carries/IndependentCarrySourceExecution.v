(** Universal execution facts for the current admitted serial source. This
    boundary uses the source admission proof directly, without a dot-product
    numerical specification or an assumed source-result function. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext SerialInvocation NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.admission Require Import SourceAdmission ArgumentAdmission.
From Kcert.Analyses.base Require Import ContractArguments ContractInitialization.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceApi.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition carry_serial_context target:=PhysicalContext(baseline_launch(selected_contract target))serial_launch_context.
Definition carry_serial_fuel target(session:source_session target):=
 source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))).
Theorem admitted_carry_source_complete:forall target(session:source_session target)input,
 serial_source_contract _ _ _ _(session_admission _ session)input->exists arguments final,
 attach_arguments(decoded_function_parameters(carry_current_kernel target session))(input_values input)=Returned arguments/\
 eval_region_in_context(carry_serial_fuel target session)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)ReturnExit[](carry_current_region target session)(argument_environment arguments)
   (listed_memory(input_caller input))=Returned([],final)/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(carry_serial_context target))(listed_memory(input_caller input))
   (carry_current_initial_facts target session)(argument_environment arguments)/\
 check_entry_environment(source_contract_index target)(map fst(decoded_function_parameters(carry_current_kernel target session)))
   (map snd(decoded_function_parameters(carry_current_kernel target session)))(argument_environment arguments)=true.
Proof.
 intros target session input[values[entries[Input[Contract Globals]]]];subst input;cbn[input_values input_caller].
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)
   (map snd(decoded_function_parameters(carry_current_kernel target session)))(session_schema _ session)values entries)in Contract.
 assert(Length:List.length(decoded_function_parameters(carry_current_kernel target session))=List.length values).
 { destruct Contract as[Types Rest];pose proof(Forall2_length Types)as Length;rewrite length_map in Length;exact Length. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _(session_admission _ session)))
   as[Attributes[Unique[Serial[Identity[Ids[Types[Target[Function[Launch Rest]]]]]]]]].
 pose proof(serial_execution_context_checked _ Launch)as Context.
 destruct(source_execution_total _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session)))
   _ _ _ _ Contract Attached Context)as[final[Execution Initialized]].
 exists arguments,final;split;[exact Attached|];split;[exact Execution|];split.
 - eapply generated_argument_environment;[exact Contract|exact Attached|apply source_facts_generated].
 - eapply contract_entry_environment_checked;[exact Contract|exact Unique|exact Attached].
Qed.

End OutputProfile.
