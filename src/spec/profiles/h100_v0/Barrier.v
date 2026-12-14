(** * H100 modeled full-block barrier capability (#577)
    The same modeled laws as the A100 instance; the CUDA C++ Programming Guide
    documents [__syncthreads] identically for compute capability 9.0.
    This data consistency result is not a physical conformance or compiler proof. *)
From Kcert.Spec.target Require Import Barrier.

Definition h100_barrier_capabilities : barrier_capabilities :=
  {| block_barrier_supported := true; barrier_workgroup_visibility := true; barrier_global_visibility := true |}.
Theorem h100_barrier_capabilities_consistent : barrier_capabilities_satisfy h100_barrier_capabilities.
Proof. repeat split; reflexivity. Qed.
