(** The finite owned-entry factory accepts the real decoded AWQ proposal and
    rejects malformed entry descriptions before any semantic proof is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteEncoding StaticAttributions Interleaving.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import base.ContractInitialization admission.ArgumentAdmission admission.OwnedAttributionAdmission contextual.ContextualAdmission contextual.ContextualValuePrefix.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression AWQPostEntry CheckedBooleanBlockProtocolRegression NestedHalfDotContextInitializationRegression.
Import ListNotations.
Definition actual_owned_parameters:=match awq_parallel_decoded with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_function_parameters function|_=>[]end.
Definition actual_owned_declarations:=match awq_parallel_decoded with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_function_attributions function|_=>[]end.
Definition actual_owned_facts:=match derive_parameter_facts Index64 a100_byte_memory_config NestedHalfDotContextInitializationRegression.awq_schema 0 actual_owned_parameters with
 |Some facts=>match derive_owned_attribution_facts a100_byte_memory_config actual_owned_declarations facts with Some final=>final|None=>[]end|None=>[]end.
Definition actual_owned_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=awq_parallel_shape;settings_memory:=a100_byte_memory_config|}.
Definition actual_owned_factory declarations parameters facts extent:=
 certify_owned_boolean_entry actual_owned_settings declarations parameters NestedHalfDotContextInitializationRegression.awq_schema facts actual_awq_boolean_syntax extent.
Definition actual_owned_accepted{A}(certificate:option A):=match certificate with Some _=>true|None=>false end.
Example actual_awq_owned_entry_accepts:
 actual_owned_accepted(actual_owned_factory actual_owned_declarations actual_owned_parameters actual_owned_facts 32)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_declarations_remain_two_dense_words:
 map attribution_identity actual_owned_declarations=[60%nat;61%nat].
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_stale_facts:
 actual_owned_accepted(actual_owned_factory actual_owned_declarations actual_owned_parameters []32)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_capacity_mismatch:
 actual_owned_accepted(actual_owned_factory actual_owned_declarations actual_owned_parameters actual_owned_facts 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_missing_scratch:
 actual_owned_accepted(actual_owned_factory []actual_owned_parameters actual_owned_facts 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_missing_flag:
 actual_owned_accepted(actual_owned_factory(firstn 1 actual_owned_declarations)actual_owned_parameters actual_owned_facts 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_duplicate_parameter:
 actual_owned_accepted(actual_owned_factory actual_owned_declarations(actual_owned_parameters++firstn 1 actual_owned_parameters)actual_owned_facts 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_owned_entry_rejects_missing_upper:
 actual_owned_accepted(actual_owned_factory actual_owned_declarations(firstn 5 actual_owned_parameters)actual_owned_facts 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example physical_tid_is_fresh_in_actual_entry:
 boolean_owned_tid_freshb actual_owned_parameters actual_owned_declarations 62=true.
Proof. vm_compute;reflexivity. Qed.
Example physical_tid_cannot_reuse_input_parameter:
 boolean_owned_tid_freshb actual_owned_parameters actual_owned_declarations 0=false.
Proof. vm_compute;reflexivity. Qed.
Example physical_tid_cannot_reuse_owned_attribution:
 boolean_owned_tid_freshb actual_owned_parameters actual_owned_declarations 60=false.
Proof. vm_compute;reflexivity. Qed.
Example partial_transport_has_required_fp32_format:
 match actual_owned_declarations with partial::_=>boolean_owned_layoutb partial 32(Some Binary32)|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example fp16_partial_transport_is_rejected:
 match actual_owned_declarations with partial::_=>boolean_owned_layoutb partial 32(Some Binary16)|_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example integer_validity_transport_is_exactly_unformatted:
 match actual_owned_declarations with _::flag::_=>boolean_owned_layoutb flag 32 None|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example actual_derived_entry_facts_admit_the_same_pre_protocol:
 match certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)(certify_contextual_value_instruction Index64 awq_parallel_shape)actual_owned_facts awq_parallel_body original_awq_operand_prefix actual_awq_boolean_syntax with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
