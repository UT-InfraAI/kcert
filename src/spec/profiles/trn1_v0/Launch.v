(** * trn1 (NeuronCore-v2) launch-geometry instance.
    SPMD grid of up to 32 NeuronCores (1D) with 1 logical thread per core
    (NKI single-program-per-core execution model). *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
Open Scope Z_scope.

Definition trn1_launch_limits : launch_limits :=
  {| launch_index_width := Index64;
     maximum_grid := {| dim_x := trn1_max_cores; dim_y := 1; dim_z := 1 |};
     maximum_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
     maximum_block_threads := 1 |}.

Theorem trn1_launch_limits_well_formed : launch_limits_well_formed trn1_launch_limits.
Proof. apply launch_limits_check_spec. vm_compute. reflexivity. Qed.

Theorem trn1_single_core_launch_admitted :
  check_launch trn1_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.

Theorem trn1_full_node_launch_admitted :
  check_launch trn1_launch_limits
    {| launch_grid := {| dim_x := 32; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.
