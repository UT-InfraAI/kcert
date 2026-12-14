(** * Exact normalized source intake with generic execution evidence.
    Source signature, contract satisfiability, argument facts, and loop fuel
    are checked before launch and binary resources are bound. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation
  LaunchContext ThreadStep ThreadCorrespondence MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.InitializationEvidence.
From Kcert.Framework Require Import SourceInputContract.

Record checked_source_plan target source selector schema := {
  plan_contract:checked_source_input_contract target source selector schema;
  plan_execution:checked_source_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ plan_contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ plan_contract)));
}.
Definition certify_source_plan target source selector schema
    (contract:checked_source_input_contract target source selector schema)
    : option (checked_source_plan target source selector schema).
Proof.
  destruct (certify_source_execution (source_contract_index target) (source_contract_memory target) schema
    (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))) as [execution|];[|exact None].
  exact (Some {|plan_contract:=contract;plan_execution:=execution|}).
Defined.
Definition intake_source_plan target source selector schema (values:list runtime_binding) (entries:list allocation_entry)
  : option (checked_source_plan target source selector schema).
Proof.
  destruct (intake_source_input_contract target source selector schema values entries) as [contract|];[|exact None].
  exact (certify_source_plan target source selector schema contract).
Defined.

Definition intake_source_plan_evidence target source selector schema (values:list runtime_binding) (entries:list allocation_entry) (evidence:initialization_evidence entries)
  : option (checked_source_plan target source selector schema).
Proof.
  destruct (intake_source_input_contract_evidence target source selector schema values entries evidence) as [contract|];[|exact None].
  exact (certify_source_plan target source selector schema contract).
Defined.

Theorem source_plan_nonempty : forall target source selector schema (plan:checked_source_plan target source selector schema),
  exists values entries,input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan))))
    schema values entries.
Proof.
  intros;apply checked_contract_nonempty;apply plan_contract.
Qed.

Theorem source_plan_complete_execution : forall target source selector schema
  (plan:checked_source_plan target source selector schema) context input arguments,
  decoded_input_contract target (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan)) schema input ->
  attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan)))
    (input_values input)=Returned arguments ->
  check_execution_context (source_contract_index target) context=Returned tt ->
  exists final,thread_execution (source_contract_index target) (source_contract_memory target) context
    (initial_thread_control (decoded_body (decoded_function_region
      (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan)))) (argument_environment arguments))
    (listed_memory (input_caller input)) ThreadFinished final /\
    memory_initialized_extension (listed_memory (input_caller input)) final.
Proof.
  intros target source selector schema plan context input arguments Hi Earguments Hcontext.
  exact (source_execution_thread_complete _ _ _ _ _ (plan_execution _ _ _ _ plan) _ _ _ _ Hi Earguments Hcontext).
Qed.
