(** Checked setup identities apply to actual source-derived fusion plans. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import execution.BoundedStructured fusion.FusedSourceDecode fusion.FusedPhaseProgram.
From Kcert.Test.ir Require Import FusedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedSetupLayout.
Example generated_equal_control_setup_has_all_execution_identity_facts:
 fusion_setup_layout_checkb 128 program_test_phase=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_fallback_setup_has_all_execution_identity_facts:
 fusion_setup_layout_checkb 128 program_test_unequal=true.
Proof. vm_compute;reflexivity. Qed.
Example source_identifiers_cannot_overlap_the_fresh_setup:
 fusion_setup_layout_checkb 100 program_test_phase=false.
Proof. vm_compute;reflexivity. Qed.
