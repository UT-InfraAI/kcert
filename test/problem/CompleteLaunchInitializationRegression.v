(** Complete-launch construction, rejection boundaries, and compact admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory CompactParticipants Interleaving Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import base.LaunchInitialization base.CompleteLaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Definition xyz x y z : dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition cfg:byte_memory_config:={|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition settings limits shape:interleaving_settings:=
  {|settings_limits:=limits;settings_shape:=shape;settings_memory:=cfg|}.
Definition returns:=RegionEnd ReturnExit [].
Definition accepted {A} (result:option A):=match result with Some _=>true | None=>false end.
Definition accepts limits capabilities shape body:=
  accepted (check_complete_launch_initialization (settings limits shape) capabilities body).
Definition cube:launch_shape:={|launch_grid:=xyz 3 2 2;launch_block:=xyz 4 2 2|}.
Example all_axes_are_admitted_by_construction : accepts a100_launch_limits a100_barrier_capabilities cube returns=true.
Proof. vm_compute;reflexivity. Qed.
Example three_dimensional_acceptance_matches_the_list_checker :
  accepts a100_launch_limits a100_barrier_capabilities cube returns=
  accepted (check_launch_initialization (settings a100_launch_limits cube) a100_barrier_capabilities returns
    (materialize_participants cube CompleteLaunchParticipants)).
Proof. vm_compute;reflexivity. Qed.
Example a_huge_launch_needs_no_participant_enumeration : accepts a100_launch_limits a100_barrier_capabilities
  {|launch_grid:=xyz 2147483647 1 1;launch_block:=xyz 1024 1 1|} returns=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_grid_is_rejected : accepts a100_launch_limits a100_barrier_capabilities
  {|launch_grid:=xyz 1 0 1;launch_block:=xyz 4 2 2|} returns=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_block_is_rejected : accepts a100_launch_limits a100_barrier_capabilities
  {|launch_grid:=xyz 3 2 2;launch_block:=xyz 4 2 (-1)|} returns=false.
Proof. vm_compute;reflexivity. Qed.
Example excessive_block_volume_is_rejected : accepts a100_launch_limits a100_barrier_capabilities
  {|launch_grid:=xyz 3 2 2;launch_block:=xyz 1024 2 1|} returns=false.
Proof. vm_compute;reflexivity. Qed.
Example excessive_grid_axis_is_rejected : accepts a100_launch_limits a100_barrier_capabilities
  {|launch_grid:=xyz 3 65536 2;launch_block:=xyz 4 2 2|} returns=false.
Proof. vm_compute;reflexivity. Qed.
Definition malformed_limits:launch_limits:={|launch_index_width:=Index64;
  maximum_grid:=xyz 0 1 1;maximum_block:=xyz 4 4 4;maximum_block_threads:=64|}.
Example malformed_target_contract_is_rejected : accepts malformed_limits a100_barrier_capabilities cube returns=false.
Proof. vm_compute;reflexivity. Qed.
Definition portable_limits:launch_limits:={|launch_index_width:=Index32;
  maximum_grid:=xyz 16 16 16;maximum_block:=xyz 8 8 8;maximum_block_threads:=64|}.
Example construction_uses_the_supplied_target_contract : accepts portable_limits a100_barrier_capabilities cube returns=true.
Proof. vm_compute;reflexivity. Qed.
Definition unavailable:barrier_capabilities:=
  {|block_barrier_supported:=false;barrier_workgroup_visibility:=true;barrier_global_visibility:=true|}.
Example unavailable_capability_is_rejected : accepts a100_launch_limits unavailable cube returns=false.
Proof. vm_compute;reflexivity. Qed.
Definition barrier site next:=RegionDo (BarrierInstruction
  {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} []) next.
Example duplicate_barrier_sites_are_rejected : accepts a100_launch_limits a100_barrier_capabilities cube
  (barrier 7%N (barrier 7%N returns))=false.
Proof. vm_compute;reflexivity. Qed.
