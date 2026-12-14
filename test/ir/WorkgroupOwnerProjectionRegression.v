(** Ordering and allocation checks across a changed participant count. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering StaticAttributions StaticScratch.
From Kcert.Analyses Require Import scheduling.WorkgroupEventTransport scheduling.WorkgroupOwnerProjection correspondence.OwnedScratchConstruction scheduling.WorkgroupEntryTransport.
Import ListNotations.
Open Scope Z_scope.
Definition projected_owner block thread:access_context:={|context_block:=block;context_thread:=thread|}.
Definition projected_access owner mode offset:byte_access_event:=
 {|event_owner:=owner;event_mode:=mode;event_allocation:=0;event_domain:=GlobalDomain;event_base:=4096;
 event_offset:=offset;event_width:=Store32;event_value:=Bits(Integer W32)42;event_bytes:=[42;0;0;0]|}.
Definition projected_publication:barrier_publication:=
 {|publication_block:=0;publication_occurrence:={|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|};
 publication_participants:=[projected_owner 0 0;projected_owner 0 1]|}.
Definition projected_source_trace:=
 [MemoryEvent(projected_access(projected_owner 0 0)WriteAccess 0);
 MemoryEvent(projected_access(projected_owner 0 1)WriteAccess 4);
 PublicationEvent projected_publication;
 MemoryEvent(projected_access(projected_owner 0 0)ReadAccess 4)].
Example source_publication_orders_conflicting_cross_thread_accesses:
 check_no_unordered_conflict projected_source_trace=true.
Proof. vm_compute;reflexivity. Qed.
Example grouped_owners_retain_ordered_accesses:
 check_no_unordered_conflict(map(project_workgroup_event(coarsened_access_owner 2))projected_source_trace)=true.
Proof. vm_compute;reflexivity. Qed.
Example projection_retains_publication_identity_and_member_coverage:
 project_workgroup_publication(coarsened_access_owner 2)projected_publication=
 {|publication_block:=0;publication_occurrence:={|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|};
 publication_participants:=[projected_owner 0 0;projected_owner 0 0]|}.
Proof. vm_compute;reflexivity. Qed.
Example grouping_keeps_unordered_conflicts_between_blocks_visible:
 check_no_unordered_conflict(map(project_workgroup_event(coarsened_access_owner 2))
 [MemoryEvent(projected_access(projected_owner 0 0)WriteAccess 0);
 MemoryEvent(projected_access(projected_owner 1 0)ReadAccess 0)])=false.
Proof. vm_compute;reflexivity. Qed.
Definition projected_config:byte_memory_config:=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition projected_shape threads:launch_shape:=
 {|launch_grid:={|dim_x:=3;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=threads;dim_y:=1;dim_z:=1|}|}.
Definition projected_declaration:static_attribution:=
 {|attribution_identity:=9;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
 attribution_format:=None;attribution_offset:=0;attribution_extents:=[4];attribution_strides:=[1]|}.
Example participant_count_changes_retain_complete_workgroup_reservations:
 owned_workgroup_instances projected_config(projected_shape 256)[projected_declaration][]=
 owned_workgroup_instances projected_config(projected_shape 128)[projected_declaration][].
Proof. apply workgroup_instances_same_grid;reflexivity. Qed.
Example one_reservation_is_retained_for_each_of_three_blocks:
 map(fun instance=>scratch_owner_id(instance_reservation instance))
 (owned_workgroup_instances projected_config(projected_shape 128)[projected_declaration][])=
 [BlockScratch 0;BlockScratch 1;BlockScratch 2].
Proof. vm_compute;reflexivity. Qed.
