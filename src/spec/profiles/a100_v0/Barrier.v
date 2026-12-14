(** * A100 modeled full-block barrier capability
    CUDA 12.3.2 section 7.6 supplies the backend documentation reference.
    This data consistency result is not a physical conformance or compiler proof. *)

From Kcert.Spec.target Require Import Barrier.

Definition a100_barrier_capabilities : barrier_capabilities :=
  {| block_barrier_supported := true; barrier_workgroup_visibility := true; barrier_global_visibility := true |}.
Theorem a100_barrier_capabilities_consistent : barrier_capabilities_satisfy a100_barrier_capabilities.
Proof. repeat split; reflexivity. Qed.
