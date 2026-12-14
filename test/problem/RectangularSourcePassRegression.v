(** Registered source steps instantiate generic rectangular pass proofs. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith.
From Kcert.Framework Require Import SourceLaunch SourcePass.
From Kcert.Analyses Require Import affine.AffineDimensionFrame mapping.RectangularLaunchFacts.
From Kcert.Forms.loop_rectangular Require Import Structure Admission SourceRefinement Extension.
From Kcert.Tests Require Import ContextualAdmissionRegression RectangularRewriteRegression RectangularPreparationRegression.
Open Scope Z_scope.
Definition rectangular_step_test_accepts floating grid block := match preparation_test_intake floating contextual_test_schema with
  | Some checked=>match checked_rectangular_extension _ _ _ _ (SerialSourceStage checked) (rewrite_test_request 3 grid block) with
    | Some _=>true | None=>false end
  | None=>false end.
Example integer_source_step_has_complete_evidence : rectangular_step_test_accepts false 2 2=true.
Proof. vm_compute;reflexivity. Qed.
Example fp32_source_step_has_complete_evidence : rectangular_step_test_accepts true 2 2=true.
Proof. vm_compute;reflexivity. Qed.
Example source_step_supports_repeated_rows : rectangular_step_test_accepts true 1 2=true.
Proof. vm_compute;reflexivity. Qed.
Example source_step_supports_inactive_columns : rectangular_step_test_accepts true 2 8=true.
Proof. vm_compute;reflexivity. Qed.
Example source_step_keeps_realistic_launch_symbolic : rectangular_step_test_accepts true 108 256=true.
Proof. vm_compute;reflexivity. Qed.
Example source_step_rejects_invalid_target_geometry : rectangular_step_test_accepts true 1 2048=false.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions affine_column_free_lookup.
Print Assumptions derive_affine_binary_column_free.
Print Assumptions derive_affine_scalar_column_free.
Print Assumptions affine_instruction_column_free.
Print Assumptions affine_prefix_column_free.
Print Assumptions nested_row_affine_column_free.
Print Assumptions rectangular_launch_strides.
Print Assumptions rectangular_checked_context_shape.
Print Assumptions rectangular_launch_owner_injective.
Print Assumptions readonly_setup_leaf.
Print Assumptions bounded_elementwise_leaf.
Print Assumptions bounded_elementwise_region_leaf.
Print Assumptions prepared_rectangular_candidate_shape.
Print Assumptions prepared_rectangular_invariant_structure.
Print Assumptions prepared_rectangular_invariants.
Print Assumptions prepared_rectangular_phase_certificate.
Print Assumptions prepared_rectangular_admitted.
Print Assumptions prepared_rectangular_refines.
Print Assumptions checked_rectangular_extension.
Print Assumptions rectangular_extension.
