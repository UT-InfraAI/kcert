(** Shared workgroup scratch admission keeps complete three-dimensional coverage. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory StaticAttributions LaunchContext Interleaving.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout Launch.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction.
Import ListNotations.
Open Scope Z_scope.
Definition rep_dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition rep_shape:launch_shape:={|launch_grid:=rep_dims 2 3 2;launch_block:=rep_dims 4 2 2|}.
Definition rep_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=rep_shape;settings_memory:=a100_byte_memory_config|}.
Definition rep_decl id kind:static_attribution:={|attribution_identity:=id;attribution_kind_id:=kind;
 attribution_element:=Store32;attribution_format:=None;attribution_offset:=0;attribution_extents:=[16];attribution_strides:=[1]|}.
Definition rep_declarations:=[rep_decl 1000 WorkgroupAttribution;rep_decl 1001 WorkgroupAttribution].
Definition rep_accepted declarations:=match certify_owned_workgroup_plan rep_settings declarations with Some _=>true|None=>false end.
Example representative_count_depends_on_blocks:List.length(owned_workgroup_representatives rep_shape)=12%nat.
Proof. vm_compute;reflexivity. Qed.
Example complete_owner_count_keeps_every_thread:List.length(owned_workgroup_owners rep_shape)=192%nat.
Proof. vm_compute;reflexivity. Qed.
Example block_numbering_is_dense_in_three_dimensions:owned_workgroup_blocks rep_shape=map N.of_nat(seq 0 12).
Proof. vm_compute;reflexivity. Qed.
Example checked_representatives_supply_complete_coverage:
 check_attribution_coverage Index64 a100_byte_memory_config rep_declarations
 (owned_workgroup_prototypes a100_byte_memory_config rep_shape rep_declarations)(owned_workgroup_owners rep_shape)=true.
Proof. apply(owned_representative_coverage_sound rep_settings rep_declarations);vm_compute;reflexivity. Qed.
Example representative_plan_is_accepted:rep_accepted rep_declarations=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_ids_are_still_refused:rep_accepted[rep_decl 1000 WorkgroupAttribution;rep_decl 1000 WorkgroupAttribution]=false.
Proof. vm_compute;reflexivity. Qed.
Example private_storage_is_still_refused:rep_accepted[rep_decl 1000 PrivateAttribution]=false.
Proof. vm_compute;reflexivity. Qed.
