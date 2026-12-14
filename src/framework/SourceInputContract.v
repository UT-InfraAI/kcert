(** * Bind data-only caller conditions to an exact decoded source signature.
    This is input-contract intake, not source admission or an executable
    candidate. Launch, source safety, progress, and observations remain separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation.
From Kcert.Spec.target Require Import Launch Baseline MemoryLayout.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InitializationEvidence.
From Kcert.Spec.contract Require Export SourceGuarantee.
Import ListNotations.

Record checked_source_input_contract target source selector schema := {
  contract_decoded_module:decoded_module;
  contract_decoded_kernel:decoded_function;
  contract_module_decoded:decode_normalized_module (source_contract_index target) source=Some contract_decoded_module;
  contract_kernel_selected:select_decoded_kernel contract_decoded_module selector=Some contract_decoded_kernel;
  contract_inhabited:inhabited_input_contract (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters contract_decoded_kernel)) schema;
}.
Definition intake_source_input_contract target source selector schema (values:list runtime_binding) (entries:list allocation_entry)
  : option (checked_source_input_contract target source selector schema).
Proof.
  destruct (decode_normalized_module (source_contract_index target) source) as [module|] eqn:Em;[|exact None].
  destruct (select_decoded_kernel module selector) as [kernel|] eqn:Ek;[|exact None].
  destruct (validate_input_contract (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters kernel)) schema values entries) as [inhabited|];[|exact None].
  exact (Some {|contract_decoded_module:=module;contract_decoded_kernel:=kernel;
    contract_module_decoded:=Em;contract_kernel_selected:=Ek;contract_inhabited:=inhabited|}).
Defined.
Definition intake_source_input_contract_evidence target source selector schema (values:list runtime_binding) (entries:list allocation_entry) (evidence:initialization_evidence entries)
  : option (checked_source_input_contract target source selector schema).
Proof.
  destruct (decode_normalized_module (source_contract_index target) source) as [module|] eqn:Em;[|exact None].
  destruct (select_decoded_kernel module selector) as [kernel|] eqn:Ek;[|exact None].
  destruct (validate_input_contract_evidence (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters kernel)) schema values entries evidence) as [inhabited|];[|exact None].
  exact (Some {|contract_decoded_module:=module;contract_decoded_kernel:=kernel;
    contract_module_decoded:=Em;contract_kernel_selected:=Ek;contract_inhabited:=inhabited|}).
Defined.
Theorem checked_contract_source_correspondence : forall target source selector schema
  (checked:checked_source_input_contract target source selector schema),
  selected_kernel_corresponds (source_contract_index target) source
    (contract_decoded_module _ _ _ _ checked) selector (contract_decoded_kernel _ _ _ _ checked).
Proof.
  intros;eapply select_decoded_kernel_sound.
  - apply decode_normalized_module_sound;apply contract_module_decoded.
  - apply contract_kernel_selected.
Qed.
Theorem checked_contract_nonempty : forall target source selector schema
  (checked:checked_source_input_contract target source selector schema),
  exists values entries,input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters (contract_decoded_kernel _ _ _ _ checked))) schema values entries.
Proof. intros;apply validated_input_contract_nonempty;apply contract_inhabited. Qed.
