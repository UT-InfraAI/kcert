(** * H100 launch-geometry instance (#577)
    Grid ceilings follow the CUDA C++ Programming Guide, table "Device and
    Streaming Multiprocessor (SM) Information per Compute Capability", compute
    capability 9.0 (https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html):
    2^31-1 in x and 65535 in y and z, as on compute capability 8.0.
    Index64 is the selected model/backend configuration, not a native register-width claim. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.h100_v0 Require Import Limits.
Open Scope Z_scope.

Definition max_grid_dim_x : Z := 2147483647.
Definition max_grid_dim_y : Z := 65535.
Definition max_grid_dim_z : Z := 65535.
Definition h100_launch_limits : launch_limits :=
  {| launch_index_width := Index64;
     maximum_grid := {| dim_x := max_grid_dim_x; dim_y := max_grid_dim_y; dim_z := max_grid_dim_z |};
     maximum_block := {| dim_x := max_block_dim_x; dim_y := max_block_dim_y; dim_z := max_block_dim_z |};
     maximum_block_threads := max_threads_per_block |}.

Theorem h100_launch_limits_well_formed : launch_limits_well_formed h100_launch_limits.
Proof. apply launch_limits_check_spec. vm_compute. reflexivity. Qed.

Theorem h100_unit_grid_block_compatibility : forall x y z,
  launch_validb h100_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := x; dim_y := y; dim_z := z |} |} = true <-> valid_block_dims x y z = true.
Proof.
  intros. unfold launch_validb, h100_launch_limits, dimensions_positiveb, dimensions_boundedb,
    dimensions_volume, valid_block_dims. cbn.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.gtb_lt, !Z.leb_le. tauto.
Qed.

Theorem h100_integer_launch_admitted :
  check_launch h100_launch_limits
    {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
       launch_block := {| dim_x := 1024; dim_y := 1; dim_z := 1 |} |} = Returned tt.
Proof. vm_compute. reflexivity. Qed.
