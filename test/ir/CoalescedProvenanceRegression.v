(** Caller aliases remain usable; owned roots cannot escape as carried values. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite.
From Kcert.Analyses Require Import memory.RootViewProvenance coalesce.CoalescedObservationBindings.
Import ListNotations.
Open Scope Z_scope.
Definition provenance_global_type:memref_constraints:=
 {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
 constraint_extents:=[Some 8];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition provenance_carry(initial yield:nat):=RegionDo
 (ForInstruction 1%nat 2%nat 3%nat 4%nat[20%nat][initial][21%nat][MemrefType provenance_global_type](RegionEnd YieldExit[yield]))
 (RegionEnd ReturnExit[]).
Definition provenance_shape:launch_shape:=
 {|launch_grid:={|dim_x:=8;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Example coalesced_ordinary_caller_memref_carry_allowed:
 root_fixed_views_region[60%nat](provenance_carry 10 20)=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_ordinary_caller_memref_carry_rewrites:
 match coalesced_rewrite_region 8 provenance_shape[60%nat]100 103(provenance_carry 10 20)with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_owned_root_carry_refused:
 coalesced_rewrite_region 8 provenance_shape[60%nat]100 103(provenance_carry 60 20)=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_owned_root_yield_refused:
 coalesced_rewrite_region 8 provenance_shape[60%nat]100 103(provenance_carry 10 60)=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_owned_root_return_refused:
 coalesced_rewrite_region 8 provenance_shape[60%nat]100 103(RegionEnd ReturnExit[60%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_observations_retain_absent_scalar_ids:
 coalesced_observation_ids[2%nat]5%nat=[0%nat;1%nat;3%nat;4%nat].
Proof. vm_compute;reflexivity. Qed.
