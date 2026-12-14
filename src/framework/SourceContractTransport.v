(** * Preserve checked caller satisfiability across an unchanged decoded signature.
    Rechecking bytes is unnecessary after exact signature equality. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.RegionComparison.
From Kcert.Framework Require Import SourceInputContract SourceSignature.

Definition transport_contract_witness index memory parameters next_parameters schema
    (witness:inhabited_input_contract index memory parameters schema)
    (same:parameters=next_parameters)
    : inhabited_input_contract index memory next_parameters schema.
Proof.
  refine {|contract_witness_values:=contract_witness_values _ _ _ _ witness;
    contract_witness_entries:=contract_witness_entries _ _ _ _ witness;contract_witness_valid:=_|}.
  rewrite <-same;exact (contract_witness_valid _ _ _ _ witness).
Defined.
Theorem transport_contract_witness_preserves : forall index memory parameters next_parameters schema witness same,
  contract_witness_values _ _ _ _ (transport_contract_witness index memory parameters next_parameters schema witness same)=
    contract_witness_values _ _ _ _ witness /\
  contract_witness_entries _ _ _ _ (transport_contract_witness index memory parameters next_parameters schema witness same)=
    contract_witness_entries _ _ _ _ witness.
Proof. intros;split;reflexivity. Qed.
Definition transport_source_input_contract target source next selector schema
    (checked:checked_source_input_contract target source selector schema)
    : option (checked_source_input_contract target next selector schema).
Proof.
  destruct (decode_normalized_module (source_contract_index target) next) as [module|] eqn:Em;[|exact None].
  destruct (select_decoded_kernel module selector) as [kernel|] eqn:Ek;[|exact None].
  destruct (list_equalb parameter_pair_eqb (decoded_function_parameters (contract_decoded_kernel _ _ _ _ checked))
    (decoded_function_parameters kernel)) eqn:Ep;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Ep.
  pose (witness:=contract_inhabited _ _ _ _ checked).
  refine (Some {|contract_decoded_module:=module;contract_decoded_kernel:=kernel;
    contract_module_decoded:=Em;contract_kernel_selected:=Ek;contract_inhabited:=_|}).
  exact (transport_contract_witness _ _ _ _ _ witness (f_equal (map snd) Ep)).
Defined.
