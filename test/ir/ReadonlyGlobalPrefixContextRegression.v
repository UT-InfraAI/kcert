From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeMemory RuntimeStructured FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext MemoryEquivalence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution memory.GlobalMemoryContext readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import admission.PairedPurePrefixAdmission.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression PairedOutputFramingRegression.
Import ListNotations.
Open Scope Z_scope.

Definition transport_shape:launch_shape:=
 {|launch_grid:={|dim_x:=2;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition transport_physical:launch_context:=
 {|context_launch:=transport_shape;context_block_coordinates:={|dim_x:=1;dim_y:=0;dim_z:=0|};
 context_thread_coordinates:={|dim_x:=17;dim_y:=0;dim_z:=0|}|}.
Definition transport_context:=PhysicalContext a100_launch_limits transport_physical.
Definition transport_scratch:byte_allocation:=
 {|allocation_domain:=WorkgroupDomain 1;allocation_base:=0;allocation_size:=8;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition transport_memory bytes:=replace_allocation(context_memory bytes)99 transport_scratch.

Example physical_target_context_is_checked:check_execution_context Index64 transport_context=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Example owned_scratch_precludes_the_old_whole_memory_global_premise:
 ~memory_global_domains(transport_memory[0;60;0;192;1;0]).
Proof.
 intros Global;pose proof(Global 99%nat transport_scratch(replace_allocation_same _ _ _))as Domain;discriminate.
Qed.
Example global_half_load_values_ignore_physical_owner:
 eval_runtime_memref_load Index64 context_cfg(execution_access_context context_thread)(transport_memory[0;60;0;192;1;0])
 (FloatingMemrefBinding Binary16 context_view)[Bits Index 1]=
 eval_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)(transport_memory[0;60;0;192;1;0])
 (FloatingMemrefBinding Binary16 context_view)[Bits Index 1].
Proof. apply global_view_runtime_load_context;intros view Layout;inversion Layout;reflexivity. Qed.
Example arithmetic_nan_bits_are_preserved_by_context_transport:
 eval_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)(transport_memory[1;124;0;192;1;0])
 (FloatingMemrefBinding Binary16 context_view)[Bits Index 0]=Returned(FloatingBinding(FloatBits Binary16 31745)).
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_infinity_bits_are_preserved_by_context_transport:
 eval_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)(transport_memory[0;124;0;192;1;0])
 (FloatingMemrefBinding Binary16 context_view)[Bits Index 0]=Returned(FloatingBinding(FloatBits Binary16 31744)).
Proof. vm_compute;reflexivity. Qed.

Definition transport_prefix_parent:runtime_environment:=fun id=>if Nat.eqb id 12 then Some(ScalarBinding(Bits Index 1))else context_parent id.
Definition transport_prefix_local:=match eval_instruction_prefix 8 Index64 context_cfg context_thread(half_dot_prefix context_form)
 transport_prefix_parent(transport_memory[0;60;0;192;1;0])with Returned(_, (env,_))=>env|_=>transport_prefix_parent end.
Example actual_original_prefix_replays_with_shared_scratch:
 eval_instruction_prefix 8 Index64 context_cfg transport_context(half_dot_prefix context_form)transport_prefix_parent
 (transport_memory[0;60;0;192;1;0])=Returned(6%nat,(transport_prefix_local,transport_memory[0;60;0;192;1;0])).
Proof.
 eapply checked_readonly_prefix_context_transport with(first_context:=context_thread).
 - reflexivity.
 - reflexivity.
 - exact physical_target_context_is_checked.
 - intros id binding view Member Known Layout;vm_compute in Member;destruct Member as[<-|[]].
   change(Some(FloatingMemrefBinding Binary16 context_view)=Some binding)in Known;inversion Known;subst binding.
   inversion Layout;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example existing_contract_derives_original_global_load_views:
 readonly_prefix_global_views paired_prefix paired_env.
Proof.
 exact(checked_direct_parameter_global_views Index64 paired_cfg(map snd paired_parameters)paired_schema paired_values paired_entries paired_parameters paired_env paired_prefix checked_contract_with_undefined_outputs paired_parameter_environment eq_refl).
Qed.
Example unknown_view_has_no_compiled_global_provenance:
 direct_parameter_loadsb paired_parameters[LoadInstruction 12 99[13%nat]]=false.
Proof. reflexivity. Qed.
Example gpu_identity_cannot_enter_the_cloned_operand_prefix:
 readonly_prefix_checkb[GpuIdentityInstruction 12
 {|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[]]=false.
Proof. reflexivity. Qed.

Definition transport_private:byte_allocation:=
 {|allocation_domain:=PrivateDomain 0 0;allocation_base:=0;allocation_size:=6;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=true;allocation_cells:=context_cells[0;60;0;192;1;0]|}.
Definition transport_private_memory:=replace_allocation(fun _=>None)99 transport_private.
Definition transport_private_view:memref_descriptor:=
 {|view_allocation:=99;view_element:=Store16;view_space:=PrivateSpace;view_offset:=0;view_extents:=[3];view_strides:=[1]|}.
Example private_owner_load_does_not_have_global_context_transport:
 eval_runtime_memref_load Index64 context_cfg(execution_access_context context_thread)transport_private_memory
 (FloatingMemrefBinding Binary16 transport_private_view)[Bits Index 0]<>
 eval_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)transport_private_memory
 (FloatingMemrefBinding Binary16 transport_private_view)[Bits Index 0].
Proof. vm_compute;discriminate. Qed.
Example private_load_view_fails_the_original_global_view_condition:
 ~readonly_prefix_global_views[LoadInstruction 12 20[13%nat]]
 (fun id=>if Nat.eqb id 20 then Some(FloatingMemrefBinding Binary16 transport_private_view)else None).
Proof.
 intro Global;pose proof(Global 20%nat(FloatingMemrefBinding Binary16 transport_private_view)transport_private_view
 ltac:(cbn;auto)eq_refl eq_refl)as Space;discriminate.
Qed.
