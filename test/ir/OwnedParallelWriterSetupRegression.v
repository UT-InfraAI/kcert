(** Actual canonical AWQ source-parent checks, plus malformed setup and output
    index rejection cases. No semantic callback can alter the finite result. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredFootprints execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup OwnedCanonicalPostEventRoles.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockControl.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry CheckedBooleanBlockProtocolRegression OwnedBooleanEntryRegression.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Test.ir Require Import OutputWriterSetupRegression.
Import ListNotations.
Definition actual_writer_setup_factory declarations parameters setup index left right pitch:=
 certify_owned_parallel_writer_setup declarations parameters setup actual_after_extra_setup output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix actual_extra_setup index left right pitch.
Definition actual_writer_accepted{A}(certificate:option A):=match certificate with Some _=>true|None=>false end.
Example actual_owned_awq_source_writer_setup_accepts:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 59 22 23 16)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_source_setup_is_parent_and_seven_extra_operations:
 awq_local_setup_prefix=output_actual_parent_prefix++actual_extra_setup.
Proof. vm_compute;reflexivity. Qed.
Example actual_following_is_shared_local_publication_protocol:
 actual_after_extra_setup=boolean_protocol_following actual_awq_boolean_syntax.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_wrong_pitch:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 59 22 23 32)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_stale_prefix:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters(firstn 31 awq_local_setup_prefix)59 22 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_parameter_index_reuse:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 4 22 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_attribution_index_reuse:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 60 22 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_setup_result_index_reuse:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 31 22 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_same_affine_operand:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 59 23 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_owned_writer_setup_rejects_wrong_row_operand:
 actual_writer_accepted(actual_writer_setup_factory actual_owned_declarations actual_owned_parameters awq_local_setup_prefix 59 21 23 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_output_single_index_checker_accepts_full_publication_and_fallback:
 forallb(output_store_indexb 4 59)(structured_instructions output_actual_remaining)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_output_single_index_checker_rejects_wrong_index:
 forallb(output_store_indexb 4 58)(structured_instructions output_actual_remaining)=false.
Proof. vm_compute;reflexivity. Qed.
Example output_transport_rejects_two_indices:
 output_store_indexb 4 59(StoreInstruction 4 58[59%nat;23%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_publication_uses_its_independent_index_checker:
 output_store_indexb 4 59(StoreInstruction 60 73[62%nat])=true.
Proof. vm_compute;reflexivity. Qed.
