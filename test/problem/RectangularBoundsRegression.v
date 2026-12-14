(** Source constants and caller ranges supply mapped loop bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Progress FixedViews Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.AdmissionCertificate prefix.PurePrefix prefix.PurePrefixFacts mapping.RectangularBounds mapping.SerialRectangularForm mapping.RectangularLaunchGroups execution.IterationControl memory.GlobalMemoryContext.
From Kcert.Forms.loop_rectangular Require Import Decoded Refinement.
From Kcert.Tests Require Import ContextualAdmissionRegression RectangularRewriteRegression.
Import ListNotations.
Open Scope Z_scope.
Definition bounds_fixture_accepts grid block := match certify_rectangular_bounds default_admission_rules Index64 contextual_test_cfg
  contextual_test_schema contextual_test_parameters nested_complete_source_prefix 3 4 grid block with Some _=>true | None=>false end.
Example source_constants_and_caller_ranges_are_accepted : bounds_fixture_accepts 2 2=true.
Proof. vm_compute;reflexivity. Qed.
Example inactive_columns_preserve_checked_bounds : bounds_fixture_accepts 2 8=true.
Proof. vm_compute;reflexivity. Qed.
Example repeated_rows_preserve_checked_bounds : bounds_fixture_accepts 1 2=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_grid_is_rejected_by_the_numeric_checker : bounds_fixture_accepts 0 2=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_block_is_rejected_by_the_numeric_checker : bounds_fixture_accepts 2 0=false.
Proof. vm_compute;reflexivity. Qed.
Example a_negative_caller_lower_bound_is_rejected : mapped_axis_bound_check Index64 [(3%nat,AdmissionIndex (-1) 5)] 3 2=false.
Proof. vm_compute;reflexivity. Qed.
Example an_unbounded_scalar_fact_is_rejected : mapped_axis_bound_check Index64 [(3%nat,AdmissionScalar Index)] 3 2=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_signed_step_capacity_is_accepted : mapped_axis_bound_check Index32
  [(3%nat,AdmissionIndex 0 (scalar_half Index32 Index-1))] 3 2=true.
Proof. vm_compute;reflexivity. Qed.
Example an_extra_step_past_the_signed_limit_is_rejected : mapped_axis_bound_check Index32
  [(3%nat,AdmissionIndex 0 (scalar_half Index32 Index))] 3 2=false.
Proof. vm_compute;reflexivity. Qed.
Example the_signed_limit_cannot_be_a_stride : mapped_axis_bound_check Index32
  [(3%nat,AdmissionIndex 0 1)] 3 (scalar_half Index32 Index)=false.
Proof. vm_compute;reflexivity. Qed.
Example an_empty_source_domain_has_a_zero_bound : mapped_axis_bound_check Index32 [(3%nat,AdmissionIndex 0 1)] 3 2=true.
Proof. vm_compute;reflexivity. Qed.
Example a_memory_load_cannot_enter_a_pure_prefix : match certify_pure_prefix_facts default_admission_rules Index64 admission_int_facts
  [LoadInstruction 11 0 [3%nat]] with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_reused_ssa_result_is_rejected : match certify_pure_prefix_facts default_admission_rules Index64 admission_int_facts
  [nested_complete_constant 3 4] with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example registered_index_addition_derives_a_source_bound : match certify_pure_prefix_facts default_admission_rules Index64 admission_int_facts
  (nested_complete_source_prefix++[admission_index 21 Add [3%nat;4%nat]]) with
  | Some checked=>admission_lookup (pure_prefix_next_facts _ _ _ checked) 21=Some (AdmissionIndex 4 9)
  | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example an_empty_rule_registry_rejects_the_source_prefix : match certify_pure_prefix_facts [] Index64 admission_int_facts
  nested_complete_source_prefix with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Definition bounds_fixture_checked : rectangular_source_bounds Index64 contextual_test_cfg contextual_test_schema contextual_test_parameters
  17 3 nested_complete_source rewrite_test_expected rewrite_test_checked_integer 2 2.
Proof.
  destruct (certify_rectangular_bounds default_admission_rules Index64 contextual_test_cfg contextual_test_schema contextual_test_parameters
    nested_complete_source_prefix 3 4 2 2) as [checked|] eqn:E.
  - exact checked.
  - pose proof source_constants_and_caller_ranges_are_accepted as H.
    unfold bounds_fixture_accepts in H;rewrite E in H;discriminate.
Defined.
Example caller_contract_supplies_complete_mapping_refinement : exists schedule events next,
  run_trace schedule rewrite_test_initial=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  eapply checked_rectangular_caller_mapping_complete with (checked:=rewrite_test_checked_integer)
    (settings:=contextual_test_settings (rectangular_launch 2 2)) (P:=fun _=>True) (parameters:=contextual_test_parameters)
    (schema:=contextual_test_schema) (values:=contextual_test_values 3) (entries:=contextual_test_entries)
    (arguments:=contextual_test_arguments 3) (source_context:=canonical_setup_serial_context) (fuel:=64%nat) (grid:=2) (block:=2).
  - exact bounds_fixture_checked.
  - reflexivity.
  - vm_compute;reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
  - apply check_input_contract_spec;vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - vm_compute;repeat split;intros;try exact I;
      match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
Qed.
Print Assumptions empty_pure_prefix_facts.
Print Assumptions compose_pure_prefix_facts.
Print Assumptions certify_pure_prefix_facts.
Print Assumptions pure_prefix_checked_facts_after_execution.
Print Assumptions mapped_axis_bound_from_facts.
Print Assumptions certify_rectangular_bounds.
Print Assumptions rectangular_bounds_from_caller.
Print Assumptions checked_rectangular_caller_mapping_complete.
Print Assumptions caller_contract_supplies_complete_mapping_refinement.
