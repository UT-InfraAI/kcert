(** Actual rewritten queries retain values at the last thread of a merged block. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix coalesce.CoalescedLaunch coalesce.CoalescedSetup coalesce.CoalescedIRRewrite coalesce.CoalescedEnvironmentRelation coalesce.CoalescedSetupRelation mapping.RectangularPrefixBindings.
From Kcert.Analyses Require Import coalesce.CoalescedQueryRelation.
Import ListNotations.
Open Scope Z_scope.
Definition query_dimensions x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition query_shape:launch_shape:={|launch_grid:=query_dimensions 4096 2 1;launch_block:=query_dimensions 32 1 1|}.
Definition query_physical:launch_context:={|context_launch:=coalesced_launch 8 query_shape;
 context_block_coordinates:=query_dimensions 511 1 0;context_thread_coordinates:=query_dimensions 255 0 0|}.
Definition empty_query_environment:runtime_environment:=fun _=>None.
Definition query_setup:=match eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)
 (coalesced_setup_prefix 8 100)empty_query_environment with Returned environment=>environment|_=>empty_query_environment end.
Definition query_result kind:=match coalesced_rewrite_instruction 8 query_shape[]100 103(generated_identity_instruction kind 7)with
 |Some(items,_)=>match eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)items query_setup with
 |Returned environment=>environment 7%nat|_=>None end|None=>None end.
Example coalesced_actual_x_queries_keep_logical_values:
 map query_result[GpuThreadId;GpuBlockId;GpuBlockDim;GpuGridDim]=
 map(fun value=>Some(ScalarBinding(Bits Index value)))[31;4095;32;4096].
Proof. vm_compute;reflexivity. Qed.
Definition query_axis_result kind axis:=match coalesced_rewrite_instruction 8 query_shape[]100 103
 (GpuIdentityInstruction 7{|identity_kind:=kind;identity_axis:=axis;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[])with
 |Some(items,_)=>match eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)items query_setup with
 |Returned environment=>environment 7%nat|_=>None end|None=>None end.
Example coalesced_actual_y_queries_keep_other_dimensions:
 map(fun kind=>query_axis_result kind AxisY)[GpuThreadId;GpuBlockId;GpuBlockDim;GpuGridDim]=
 map(fun value=>Some(ScalarBinding(Bits Index value)))[0;1;1;2].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_actual_z_queries_keep_other_dimensions:
 map(fun kind=>query_axis_result kind AxisZ)[GpuThreadId;GpuBlockId;GpuBlockDim;GpuGridDim]=
 map(fun value=>Some(ScalarBinding(Bits Index value)))[0;0;1;1].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_query_checked_launch:checked_coalesced_launch a100_launch_limits 8 query_shape.
Proof. constructor;vm_compute;reflexivity. Qed.
Example coalesced_query_context_checked:
 check_execution_context Index64(PhysicalContext a100_launch_limits query_physical)=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_setup_has_strong_relation:
 coalesced_environment_relation 8 query_physical 100[]empty_query_environment empty_query_environment 103 empty_query_environment query_setup.
Proof.
 destruct(coalesced_setup_environment_relation a100_launch_limits 8 query_shape query_physical 100[]empty_query_environment empty_query_environment
 coalesced_query_checked_launch eq_refl coalesced_query_context_checked ltac:(constructor)ltac:(intros id Member;reflexivity)ltac:(intros id Member;reflexivity))
 as[after[Execute Related]].
 change(eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)(coalesced_setup_prefix 8 100)empty_query_environment=Returned after)in Execute.
 unfold query_setup;rewrite Execute;exact Related.
Qed.
Example coalesced_block_query_preserves_scoped_state:
 exists local after,eval_pure_instruction Index64(PhysicalContext a100_launch_limits(coalesced_virtual_context 8 query_shape query_physical))
 (generated_identity_instruction GpuBlockId 7)empty_query_environment=Returned local /\
 eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)
 [generated_identity_instruction GpuBlockId 103;
 ScalarInstruction 104(BoundedIndexArithmetic.unsigned_index_binary_operation ScalarOps.Mul)[103%nat;100%nat];
 ScalarInstruction 7(BoundedIndexArithmetic.unsigned_index_binary_operation ScalarOps.Add)[104%nat;102%nat]]query_setup=Returned after /\
 coalesced_environment_relation 8 query_physical 100[]empty_query_environment empty_query_environment 105 local after.
Proof.
 assert(Source:exists local,eval_pure_instruction Index64(PhysicalContext a100_launch_limits(coalesced_virtual_context 8 query_shape query_physical))
 (generated_identity_instruction GpuBlockId 7)empty_query_environment=Returned local).
 { eexists;vm_compute;reflexivity. }
 destruct Source as[local Source].
 destruct(coalesced_block_query_environment a100_launch_limits 8 query_shape query_physical 100[]empty_query_environment empty_query_environment
 coalesced_query_checked_launch eq_refl coalesced_query_context_checked ltac:(constructor)103 empty_query_environment query_setup 7 local
 coalesced_setup_has_strong_relation ltac:(apply CoalescedObservationBindings.coalesced_observation_ids_spec;split;[lia|cbn;tauto])Source)
 as[after[Execute Related]].
 exists local,after;auto.
Qed.
Example coalesced_query_binding_collision_refuses:
 match eval_pure_prefix Index64(PhysicalContext a100_launch_limits query_physical)
 (coalesced_setup_prefix 8 100)query_setup with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.
