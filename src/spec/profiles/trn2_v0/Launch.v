(** * trn2 (NeuronCore-v3) launch-geometry instance.
    SPMD grid of up to 64 NeuronCore-v3 physical cores (32 LNC=2 logical cores)
    with 1 logical thread per core (NKI single-program-per-core execution model). *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
Open Scope Z_scope.

Definition trn2_launch_limits : launch_limits :=
  {| launch_index_width := Index64;
     maximum_grid := {| dim_x := trn2_max_cores; dim_y := 1; dim_z := 1 |};
     maximum_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
     maximum_block_threads := 1 |}.

Theorem trn2_launch_limits_well_formed : launch_limits_well_formed trn2_launch_limits.
Proof. apply launch_limits_check_spec. vm_compute. reflexivity. Qed.

Theorem trn2_single_core_launch_admitted :
  check_launch trn2_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Theorem trn2_lnc2_launch_admitted :
  check_launch trn2_launch_limits
    {| launch_grid := {| dim_x := 2; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Theorem trn2_full_node_launch_admitted :
  check_launch trn2_launch_limits
    {| launch_grid := {| dim_x := 64; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.
