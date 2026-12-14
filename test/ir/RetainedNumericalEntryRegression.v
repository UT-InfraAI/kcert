(** Actual numerical entry checks and refusal of changed setup literals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelNumericalChecks CheckedParallelOutputBindings.
From Kcert.Analyses Require Import memory.ModeledExactReadset.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression AWQLocalPublicationEntry CanonicalOutputRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation certify_original_parallel_numerical_entry := (certify_original_parallel_numerical_entry (product_cap:=ProductCap128)).
Local Notation prepare_original_parallel_entry := (prepare_original_parallel_entry (product_cap:=ProductCap128)).
Definition actual_numerical_entry_acceptsb lanes:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_entry awq_target session 64 initialized lanes with
 |Some(existT _ source entry)=>match certify_original_parallel_numerical_entry awq_target session 64 initialized lanes source entry with Some _=>true|None=>false end
 |None=>false end|None=>false end|None=>false end.
Example actual_awq_numerical_entry_refuses_zero_lanes:actual_numerical_entry_acceptsb 0=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_numerical_entry_refuses_thread_overrun:actual_numerical_entry_acceptsb 2048=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_literal_setup_checks:
 match certify_parallel_output_bindings Index64 awq_local_setup_prefix output_actual_ids 32 with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_literal_setup_refuses_changed_extent:
 match certify_parallel_output_bindings Index64 awq_local_setup_prefix output_actual_ids 64 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_readset_refuses_consumed_absent_source_name:
 admission_absence_closedb [32%nat] [] [(32%nat,AdmissionIndex 0 1)]=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_readset_allows_fresh_generated_names:
 admission_absence_closedb [32%nat;1%nat] [(1%nat,AdmissionIndex 0 257)] [(1%nat,AdmissionIndex 0 257);(74%nat,AdmissionScalar(Integer W1))]=true.
Proof. vm_compute;reflexivity. Qed.
