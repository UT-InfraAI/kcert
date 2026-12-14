(** Actual source intake and rectangular pass preparation use shared checks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Analyses Require Import mapping.SerialRectangularForm.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_rectangular Require Import Preparation Initialization.
From Kcert.Tests Require Import ContextualAdmissionRegression RectangularRewriteRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition preparation_test_selector : kernel_selector := {|selector_module:="device";selector_function:="row_kernel"|}.
Definition preparation_test_target (floating:bool) := if floating then a100_floating_default_target "nested-test-device"
  else a100_default_target "nested-test-device".
Definition preparation_test_values (floating:bool) := if floating then
  [FloatingMemrefBinding Binary32 (contextual_test_view 0 4);FloatingMemrefBinding Binary32 (contextual_test_view 1 16);
    FloatingMemrefBinding Binary32 (contextual_test_view 2 16);ScalarBinding (Bits Index 3)] else contextual_test_values 3.
Definition preparation_test_intake floating schema := intake_serial_source (preparation_test_target floating)
  (rewrite_test_module floating) preparation_test_selector schema (preparation_test_values floating) contextual_test_entries.
Definition preparation_test_source_admitted floating schema := match preparation_test_intake floating schema with Some _=>true | None=>false end.
Definition preparation_test_accepts floating schema request := match preparation_test_intake floating schema with
  | Some source=>match prepare_rectangular_source _ _ _ _ source request with Some _=>true | None=>false end
  | None=>false end.
Example normalized_integer_source_is_admitted : preparation_test_source_admitted false contextual_test_schema=true.
Proof. vm_compute;reflexivity. Qed.
Example normalized_fp32_source_is_admitted : preparation_test_source_admitted true contextual_test_schema=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_mapping_has_source_bound_preparation : preparation_test_accepts false contextual_test_schema (rewrite_test_request 3 2 2)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp32_mapping_has_source_bound_preparation : preparation_test_accepts true contextual_test_schema (rewrite_test_request 3 2 2)=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_can_repeat_in_the_prepared_launch : preparation_test_accepts true contextual_test_schema (rewrite_test_request 3 1 2)=true.
Proof. vm_compute;reflexivity. Qed.
Example columns_can_be_inactive_in_the_prepared_launch : preparation_test_accepts true contextual_test_schema (rewrite_test_request 3 2 8)=true.
Proof. vm_compute;reflexivity. Qed.
Example preparation_checks_a_realistic_complete_launch : preparation_test_accepts true contextual_test_schema (rewrite_test_request 3 108 256)=true.
Proof. vm_compute;reflexivity. Qed.
Example preparation_checks_the_target_block_limit : preparation_test_accepts false contextual_test_schema (rewrite_test_request 3 1 2048)=false.
Proof. vm_compute;reflexivity. Qed.
Example preparation_checks_the_selected_outer_loop_site : preparation_test_accepts false contextual_test_schema (rewrite_test_request 2 2 2)=false.
Proof. vm_compute;reflexivity. Qed.
Example preparation_rejects_a_zero_grid : preparation_test_accepts false contextual_test_schema (rewrite_test_request 3 0 2)=false.
Proof. vm_compute;reflexivity. Qed.
Example preparation_rejects_extra_request_integers : preparation_test_accepts false contextual_test_schema
  {|parameter_sites:=[3%nat];parameter_integers:=[2;2;8];parameter_strings:=[]|}=false.
Proof. vm_compute;reflexivity. Qed.
Definition preparation_test_no_separation := {|contract_scalars:=contract_scalars contextual_test_schema;
  contract_buffers:=contract_buffers contextual_test_schema;contract_separations:=[]|}.
Example sequential_intake_accepts_a_contract_without_separation : preparation_test_source_admitted false preparation_test_no_separation=true.
Proof. vm_compute;reflexivity. Qed.
Example mapping_requires_the_checked_write_separation : preparation_test_accepts false preparation_test_no_separation (rewrite_test_request 3 2 2)=false.
Proof. vm_compute;reflexivity. Qed.
Example preparation_retains_the_source_caller_signature : match preparation_test_intake true contextual_test_schema with
  | Some source=>match prepare_rectangular_source _ _ _ _ source (rewrite_test_request 3 2 2) with
    | Some prepared=>checked_parameters _ _ _ _ (SerialSourceStage source)=
        decoded_function_parameters (contract_decoded_kernel _ _ _ _ (rectangular_next_contract _ _ _ _ _ _ prepared))
    | None=>False end
  | None=>False end.
Proof.
  destruct (preparation_test_intake true contextual_test_schema) as [source|] eqn:Esource.
  - destruct (prepare_rectangular_source _ _ _ _ source (rewrite_test_request 3 2 2)) as [prepared|] eqn:Eprepared.
    + exact (rectangular_parameters_equal _ _ _ _ _ _ prepared).
    + pose proof fp32_mapping_has_source_bound_preparation as H;unfold preparation_test_accepts in H;rewrite Esource,Eprepared in H;discriminate.
  - pose proof normalized_fp32_source_is_admitted as H;unfold preparation_test_source_admitted in H;rewrite Esource in H;discriminate.
Qed.
Print Assumptions rectangular_mapping_nested_shape.
Print Assumptions prepare_rectangular_source.
Print Assumptions prepared_rectangular_adapter_preserves_caller.
Print Assumptions prepared_rectangular_initialized.
Print Assumptions prepared_rectangular_initial_admitted.
Print Assumptions prepared_rectangular_collective_invariant.
Print Assumptions prepared_rectangular_collective_complete.
Print Assumptions prepared_rectangular_canonical_refinement.
Print Assumptions preparation_retains_the_source_caller_signature.
