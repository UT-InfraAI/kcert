(** The generated flat scope is checked and keeps both fusion guard outcomes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionJoint.
From Kcert.Analyses Require Import fusion.FusedReplaceableJoint.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionAdmittedPrefix.
From Kcert.Analyses Require Import fusion.FusedPhaseProgram readonly.ReadonlyRegion.
From Kcert.Test.ir Require Import FusedPhaseProgramRegression.
Import ListNotations.
Definition flat_test_plan:checked_flat_fusion_joint 128 program_test_phase.
Proof.
 let candidate:=eval vm_compute in(certify_flat_fusion_joint 128 program_test_phase)in
 lazymatch candidate with Some ?plan=>exact plan end.
Defined.
Definition flat_test_unequal:checked_flat_fusion_joint 128 program_test_unequal.
Proof.
 let candidate:=eval vm_compute in(certify_flat_fusion_joint 128 program_test_unequal)in
 lazymatch candidate with Some ?plan=>exact plan end.
Defined.
Example the_actual_flat_joint_is_readonly:
 readonly_instructionb(flat_fusion_joint _ _ flat_test_plan)=true.
Proof. apply flat_fusion_joint_readonly. Qed.
Example the_actual_flat_prefix_has_the_source_outputs:
 program_test_run(fusion_prefix_with_joint 128 program_test_phase(flat_fusion_joint _ _ flat_test_plan))=
 program_test_run(fusion_phase_private_prefix 128 program_test_phase).
Proof. vm_compute;reflexivity. Qed.
Example the_false_control_guard_retains_the_original_members:
 program_test_run(fusion_prefix_with_joint 128 program_test_unequal(flat_fusion_joint _ _ flat_test_unequal))=
 program_test_run(fusion_phase_private_prefix 128 program_test_unequal).
Proof. vm_compute;reflexivity. Qed.
