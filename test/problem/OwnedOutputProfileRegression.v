(** Both output storage profiles use the same checked source parameter rule. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Forms.distribute_carries Require Import IndependentCarryCandidateCoordinates.
Import ListNotations.
Example default_output_storage_is_half:owned_output_storage=Store16.
Proof. reflexivity. Qed.
Example fp32_output_storage:@owned_output_storage single_output_profile=Store32.
Proof. reflexivity. Qed.
Example fp32_output_parameter:
 @independent_output_parameter single_output_profile
 [(7%nat,FloatingMemrefType Binary32(rank_one_constraints Store32 8))]7 8 0=Some 0%nat.
Proof. reflexivity. Qed.
Example fp16_output_parameter:
 @independent_output_parameter half_output_profile
 [(7%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 8))]7 8 0=Some 0%nat.
Proof. reflexivity. Qed.
Example fp32_refuses_half_output:
 @independent_output_parameter single_output_profile
 [(7%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 8))]7 8 0=None.
Proof. reflexivity. Qed.
Example fp32_refuses_wrong_extent:
 @independent_output_parameter single_output_profile
 [(7%nat,FloatingMemrefType Binary32(rank_one_constraints Store32 7))]7 8 0=None.
Proof. reflexivity. Qed.
Print Assumptions owned_output_bytes_positive.
Print Assumptions owned_output_storage_bytes.
Print Assumptions resolved_owned_output_slot.
