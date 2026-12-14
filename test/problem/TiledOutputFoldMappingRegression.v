(** Checked physical column tiling, exact owner values, and generic prefix admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants.
From Kcert.Analyses Require Import prefix.PurePrefix contextual.ContextualPurePrefixFacts.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch TiledOutputFoldPrefix.
From Kcert.Analyses Require Import mapping.RectangularLaunchGroups.
Import ListNotations.
Open Scope Z_scope.
Definition tiled_test_context := tiled_output_fold_context 2 2 3 1 5.
Example physical_group_has_exact_virtual_owners :
  tiled_output_fold_row_owner 3 tiled_test_context=1 /\
  tiled_output_fold_column_owner 2 3 tiled_test_context=5.
Proof. vm_compute;auto. Qed.
Example grouped_columns_keep_the_physical_participant_order :
  map (fun ordinal=>let c:=launch_participant_context (tiled_output_fold_launch 2 2 3) ordinal in
    (tiled_output_fold_row_owner 3 c,tiled_output_fold_column_owner 2 3 c)) (map Z.of_nat (seq 0 12))=
    [(0,0);(0,1);(0,2);(0,3);(0,4);(0,5);(1,0);(1,1);(1,2);(1,3);(1,4);(1,5)].
Proof. vm_compute;reflexivity. Qed.
Definition tiled_test_bindings := match eval_pure_prefix Index64 (PhysicalContext a100_launch_limits tiled_test_context)
  (tiled_output_fold_generated_prefix 40 3) (fun _=>None) with
  | Returned env=>map env [40%nat;41%nat;42%nat;43%nat] | _=>[] end.
Example generated_prefix_matches_the_virtual_launch : tiled_test_bindings=
  [Some (ScalarBinding (Bits Index 1));Some (ScalarBinding (Bits Index 2));
   Some (ScalarBinding (Bits Index 5));Some (ScalarBinding (Bits Index 6))].
Proof. vm_compute;reflexivity. Qed.
Definition tiled_test_prefix_admitted grid block tiles := match certify_launch_pure_prefix Index64
  (tiled_output_fold_launch grid block tiles) [] (tiled_output_fold_generated_prefix 40 tiles) with
  | Some _=>true | None=>false end.
Example generated_prefix_has_checked_totality : tiled_test_prefix_admitted 2 2 3=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_tile_divisor_is_rejected : tiled_test_prefix_admitted 2 2 0=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_tile_divisor_is_rejected : tiled_test_prefix_admitted 2 2 (-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example full_shape_tail_has_unique_owner :
  tiled_output_fold_row_owner 16 (tiled_output_fold_context 128 256 16 127 4094)=127 /\
  tiled_output_fold_column_owner 256 16 (tiled_output_fold_context 128 256 16 127 4094)=4094.
Proof. vm_compute;auto. Qed.

From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunchPrefix.
Definition tiled_test_static_bindings := match eval_pure_prefix Index64 (PhysicalContext a100_launch_limits tiled_test_context)
  (tiled_output_fold_launch_prefix 40 2 2 3 (true,true)) (fun _=>None) with
  | Returned env=>map env [40%nat;41%nat;42%nat;43%nat] | _=>[] end.
Example static_dimensions_keep_exact_owners_and_strides : tiled_test_static_bindings=tiled_test_bindings.
Proof. vm_compute;reflexivity. Qed.
Example static_prefix_has_checked_totality : match certify_launch_pure_prefix Index64
  (tiled_output_fold_launch 2 2 3) [] (tiled_output_fold_launch_prefix 40 2 2 3 (true,true)) with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example all_dimension_modes_have_the_same_bindings : forall grid_fixed block_fixed,
  match eval_pure_prefix Index64 (PhysicalContext a100_launch_limits tiled_test_context)
    (tiled_output_fold_launch_prefix 40 2 2 3 (grid_fixed,block_fixed)) (fun _=>None) with
  | Returned env=>map env [40%nat;41%nat;42%nat;43%nat] | _=>[] end=tiled_test_bindings.
Proof. intros [] [];vm_compute;reflexivity. Qed.
