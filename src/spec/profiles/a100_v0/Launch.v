(** * A100 launch-geometry instance
    Grid ceilings follow CUDA 12.3.2, Table 18, compute capability 8.0.
    Index64 is the selected model/backend configuration, not a native register-width claim. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Limits.
Open Scope Z_scope.

Definition max_grid_dim_x : Z := 2147483647.
Definition max_grid_dim_y : Z := 65535.
Definition max_grid_dim_z : Z := 65535.
Definition a100_launch_limits : launch_limits :=
  {| launch_index_width := Index64;
     maximum_grid := {| dim_x := max_grid_dim_x; dim_y := max_grid_dim_y; dim_z := max_grid_dim_z |};
     maximum_block := {| dim_x := max_block_dim_x; dim_y := max_block_dim_y; dim_z := max_block_dim_z |};
     maximum_block_threads := max_threads_per_block |}.

Theorem a100_launch_limits_well_formed : launch_limits_well_formed a100_launch_limits.
Proof. apply launch_limits_check_spec. vm_compute. reflexivity. Qed.

Theorem a100_unit_grid_block_compatibility : forall x y z,
  launch_validb a100_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := x; dim_y := y; dim_z := z |} |} = true <-> valid_block_dims x y z = true.
Proof.
  intros. unfold launch_validb, a100_launch_limits, dimensions_positiveb, dimensions_boundedb,
    dimensions_volume, valid_block_dims. cbn.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.gtb_lt, !Z.leb_le. tauto.
Qed.

Theorem a100_integer_launch_admitted :
  check_launch a100_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1024; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.
