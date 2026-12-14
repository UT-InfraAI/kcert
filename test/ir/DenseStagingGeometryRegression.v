From Stdlib Require Import ZArith.ZArith.
From Kcert.Analyses Require Import staging.DenseStagingGeometry staging.DenseTileCoordinates staging.RegisterTileOwnership.
Open Scope Z_scope.
Definition measured_register_geometry:={|staging_rows:=128;staging_columns:=128;staging_k:=32;
 staging_lane_rows:=16;staging_lane_columns:=16;staging_member_rows:=8;staging_member_columns:=8|}.
Example measured_geometry_admitted:dense_staging_geometry_check 1024 49152 measured_register_geometry=true.
Proof. vm_compute;reflexivity. Qed.
Example exact_shared_bytes:4*staging_scratch_words measured_register_geometry=33280.
Proof. reflexivity. Qed.
Example insufficient_shared_refuses:dense_staging_geometry_check 1024 32768 measured_register_geometry=false.
Proof. vm_compute;reflexivity. Qed.
Example insufficient_threads_refuses:dense_staging_geometry_check 128 49152 measured_register_geometry=false.
Proof. vm_compute;reflexivity. Qed.
Example inconsistent_output_shape_refuses:dense_staging_geometry_check 1024 49152
 {|staging_rows:=128;staging_columns:=127;staging_k:=32;staging_lane_rows:=16;staging_lane_columns:=16;
 staging_member_rows:=8;staging_member_columns:=8|}=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_k_width_refuses:dense_staging_geometry_check 1024 49152
 {|staging_rows:=128;staging_columns:=128;staging_k:=0;staging_lane_rows:=16;staging_lane_columns:=16;
 staging_member_rows:=8;staging_member_columns:=8|}=false.
Proof. vm_compute;reflexivity. Qed.
Example measured_output_has_unique_owner:forall first_thread first_row first_column second_thread second_row second_column,
 0<=first_thread<256->0<=second_thread<256->
 register_tile_row 16 16 first_thread first_row=register_tile_row 16 16 second_thread second_row->
 register_tile_column 16 first_thread first_column=register_tile_column 16 second_thread second_column->
 first_thread=second_thread /\first_row=second_row /\first_column=second_column.
Proof. intros;eapply(register_tile_output_injective 16 16);try eassumption;reflexivity. Qed.
Example tail_excludes_padding:ordered_tile_inner_limit 32 37 32=5.
Proof. reflexivity. Qed.
Example empty_k_excludes_all_arithmetic:ordered_tile_inner_limit 32 0 0=0.
Proof. reflexivity. Qed.
