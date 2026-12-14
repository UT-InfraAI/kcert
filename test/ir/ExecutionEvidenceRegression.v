From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding CompactMemory KernelArguments FiniteMemory.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import base.InitializationEvidence.
From Kcert.Framework Require Import SourceApi SourcePass SourceNumericalPolicy.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import NumericalExecutionHandle.
From Kcert.Core Require Import NumericalExecutionApi.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Numerics.registry Require Import NestedExecutionGateway.
From Kcert.Core Require Import ExecutionEvidenceApi.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Definition evidence_compact_entry (entry:allocation_entry):compact_allocation_entry :=
 {|compact_identity:=entry_identity entry;compact_virtual_base:=entry_virtual_base entry;
 compact_header:=entry_allocation entry;
 compact_source:=if allocation_readable(entry_allocation entry)
 then TotalBytes(allocation_size(entry_allocation entry))(fun _=>0)
 else HoleBytes(allocation_size(entry_allocation entry))|}.
Definition evidence_compact_entries:=map evidence_compact_entry awq_entries.
Definition evidence_entries:=compact_entries evidence_compact_entries.
Definition evidence_caller:=compact_initialization_evidence evidence_compact_entries.
Definition evidence_active_values:=firstn 6 awq_values++[ScalarBinding(Bits Index 1)].
Example compact_awq_check_keeps_original_contract :
 match awq_intake with Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 numerical_execution_api_input_check_evidence context
 (initialized_exact_execution_handle _ _ _ initialized current) evidence_active_values evidence_entries evidence_caller
 |None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example compact_awq_output_can_start_uninitialized :
 floating_slot_value LittleEndian(listed_memory evidence_entries)
 {|output_format:=Binary16;output_allocation:=4;output_offset:=0|}=None.
Proof. vm_compute;reflexivity. Qed.
Definition evidence_zero_dot_outputs:=match awq_intake with Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 match numerical_execution_api_execute_bounded context
 (initialized_exact_execution_handle _ _ _ initialized current) evidence_active_values evidence_entries evidence_caller 1000 with
 |Returned([],final)=>Some(map(fun column=>floating_slot_value LittleEndian final
 {|output_format:=Binary16;output_allocation:=4;output_offset:=2*Z.of_nat column|})(seq 0 16))
 |_=>None end|None=>None end|None=>None end.
Example compact_awq_zero_reduction_writes_all_active_slots :
 evidence_zero_dot_outputs=Some(repeat(Some 0)16).
Proof. vm_compute;reflexivity. Qed.
Definition evidence_missing_input_compact:=match evidence_compact_entries with
 |first::rest=>{|compact_identity:=compact_identity first;compact_virtual_base:=compact_virtual_base first;
 compact_header:=compact_header first;compact_source:=HoleBytes 2048|}::rest|[]=>[]end.
Example compact_awq_missing_input_initialization_is_refused :
 match awq_intake with Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 numerical_execution_api_input_check_evidence context
 (initialized_exact_execution_handle _ _ _ initialized current) evidence_active_values
 (compact_entries evidence_missing_input_compact)(compact_initialization_evidence evidence_missing_input_compact)
 |None=>true end|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example compact_awq_outside_scalar_domain_is_refused :
 match awq_intake with Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 numerical_execution_api_input_check_evidence context
 (initialized_exact_execution_handle _ _ _ initialized current)
 (firstn 5 awq_values++[ScalarBinding(Bits Index 257);ScalarBinding(Bits Index 1)]) evidence_entries evidence_caller
 |None=>true end|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example compact_awq_zero_fuel_has_no_completed_reference :
 match awq_intake with Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 match numerical_execution_api_execute_bounded context
 (initialized_exact_execution_handle _ _ _ initialized current) evidence_active_values evidence_entries evidence_caller 0 with
 |Returned _=>false|_=>true end|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
