(** * tpu_v6e (Trillium) launch-geometry instance.
    SPMD grid of up to 8 TensorCores (1D) with 1 logical program thread per
    core (Pallas / Mosaic TPU single-program-per-core model). *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits.
Open Scope Z_scope.

Definition tpu_v6e_launch_limits : launch_limits :=
  {| launch_index_width := Index64;
     maximum_grid := {| dim_x := tpu_v6e_max_cores; dim_y := 1; dim_z := 1 |};
     maximum_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
     maximum_block_threads := 1 |}.

Theorem tpu_v6e_launch_limits_well_formed : launch_limits_well_formed tpu_v6e_launch_limits.
Proof. apply launch_limits_check_spec. vm_compute. reflexivity. Qed.

Theorem tpu_v6e_single_core_launch_admitted :
  check_launch tpu_v6e_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Theorem tpu_v6e_full_host_launch_admitted :
  check_launch tpu_v6e_launch_limits
    {| launch_grid := {| dim_x := 8; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.
