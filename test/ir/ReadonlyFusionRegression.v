(** Exact nested carried fusion and an aliasing counterexample. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import readonly.ReadonlyCarriedTransport readonly.ReadonlyFixedViews.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
Definition fusion_config:byte_memory_config:={|config_byte_order:=LittleEndian;
 config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition fusion_owner:access_context:={|context_block:=0;context_thread:=0|}.
Definition fusion_context:=LogicalContext fusion_owner.
Definition fusion_view id space:memref_descriptor:={|view_allocation:=id;view_element:=Store32;view_space:=space;
 view_offset:=0;view_extents:=[2];view_strides:=[1]|}.
Definition fusion_allocation domain value:byte_allocation:={|allocation_domain:=domain;allocation_base:=0;allocation_size:=8;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=fun offset=>Some(if Z.eqb(offset mod 4)0 then value else 0)|}.
Definition fusion_memory:byte_memory:=fun id=>match id with
 |0%nat=>Some(fusion_allocation GlobalDomain 7)|1%nat=>Some(fusion_allocation(WorkgroupDomain 0)1)|_=>None end.
Definition fusion_environment(alias:bool):runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding(if alias then fusion_view 1 WorkgroupSpace else fusion_view 0 GlobalSpace))
 |1%nat=>Some(MemrefBinding(fusion_view 1 WorkgroupSpace))
 |2%nat=>Some(ScalarBinding(Bits Index 0))|3%nat=>Some(ScalarBinding(Bits Index 2))
 |4%nat=>Some(ScalarBinding(Bits Index 1))|5%nat=>Some(ScalarBinding(Bits(Integer W1)1))|_=>None end.
Definition fusion_add:scalar_operation:={|scalar_instruction:=Binary Add;
 scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition fusion_inner:=RegionDo(LoadInstruction 40 0[2]%nat)
 (RegionDo(ScalarInstruction 41 fusion_add[31;40]%nat)(RegionEnd YieldExit[41]%nat)).
Definition fusion_body:=RegionDo(IfInstruction 5[50]%nat[ScalarType(Integer W32)]
 (RegionDo(ForInstruction 2 3 4 30[31]%nat[11]%nat[32]%nat[ScalarType(Integer W32)]fusion_inner)
 (RegionEnd YieldExit[32]%nat))(RegionEnd YieldExit[11]%nat))(RegionEnd YieldExit[50]%nat).
Definition fusion_runner alias:=fixed_views_carried_body 30 Index64 fusion_config fusion_context
 (fusion_environment alias)10[11]%nat[ScalarType(Integer W32)]fusion_body.
Definition fusion_check:=runtime_arguments_check Index64[ScalarType(Integer W32)].
Definition fusion_seed value:=[ScalarBinding(Bits(Integer W32)value)].
Definition fusion_publish offset values memory:=match values with
 |[value]=>eval_runtime_memref_store Index64 fusion_config fusion_owner memory
 (MemrefBinding(fusion_view 1 WorkgroupSpace))[Bits Index offset]value
 |_=>Unsupported "test publication arity"end.
Definition fusion_source alias:=sequential_carried_publications 4 Index64 fusion_check fusion_check
 (fusion_runner alias)(fusion_runner alias)(fusion_publish 0)(fusion_publish 1)
 0 2 1(fusion_seed 0)(fusion_seed 3)fusion_memory.
Definition fusion_candidate alias:=fused_carried_publications 4 Index64 1 fusion_check fusion_check
 (fusion_runner alias)(fusion_runner alias)(fusion_publish 0)(fusion_publish 1)
 0 2 1(fusion_seed 0)(fusion_seed 3)fusion_memory.
Definition fusion_observe(outcome:execution_outcome runtime_region_result):=bind_execution outcome(fun '(values,memory)=>
 bind_execution(eval_memref_load Index64 fusion_config fusion_owner memory(fusion_view 1 WorkgroupSpace)[Bits Index 0])
 (fun first=>bind_execution(eval_memref_load Index64 fusion_config fusion_owner memory(fusion_view 1 WorkgroupSpace)[Bits Index 1])
 (fun second=>Returned(values,[first;second])))).

Example nested_readonly_checker_accepts_loop_and_branch:fixed_views_regionb[0]%nat fusion_body=true.
Proof. vm_compute;reflexivity. Qed.
Example nested_readonly_checker_rejects_a_store:
 fixed_views_regionb[0]%nat(RegionDo(StoreInstruction 1 11[2]%nat)(RegionEnd YieldExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_readonly_checker_rejects_view_shadowing:
 fixed_views_regionb[0]%nat(RegionDo(ForInstruction 2 3 4 0[][][][ScalarType(Integer W32)]fusion_inner)(RegionEnd YieldExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Example separate_global_read_and_workgroup_store_pass:
 fixed_views_store_separateb[0]%nat(fusion_environment false)(MemrefBinding(fusion_view 1 WorkgroupSpace))=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_aliased_views_fail_the_publication_check:
 fixed_views_store_separateb[0]%nat(fusion_environment true)(MemrefBinding(fusion_view 1 WorkgroupSpace))=false.
Proof. vm_compute;reflexivity. Qed.
Example source_nested_loops_publish_exact_values:
 fusion_observe(fusion_source false)=Returned(fusion_seed 28++fusion_seed 31,[Bits(Integer W32)28;Bits(Integer W32)31]).
Proof. vm_compute;reflexivity. Qed.
Example fused_nested_loops_publish_the_same_exact_values:
 fusion_observe(fusion_candidate false)=Returned(fusion_seed 28++fusion_seed 31,[Bits(Integer W32)28;Bits(Integer W32)31]).
Proof. vm_compute;reflexivity. Qed.
Example readonly_aliasing_source_reads_the_first_publication:
 fusion_observe(fusion_source true)=Returned(fusion_seed 4++fusion_seed 19,[Bits(Integer W32)4;Bits(Integer W32)19]).
Proof. vm_compute;reflexivity. Qed.
Example unchecked_fusion_would_change_the_aliasing_result:
 fusion_observe(fusion_candidate true)=Returned(fusion_seed 4++fusion_seed 7,[Bits(Integer W32)4;Bits(Integer W32)7]).
Proof. vm_compute;reflexivity. Qed.

Example complete_fusion_law_applies_to_actual_nested_memref_bodies:forall values final,
 fusion_source false=Returned(values,final)->fusion_candidate false=Returned(values,final).
Proof.
 intros values final Source;unfold fusion_source,fusion_candidate.
 eapply readonly_fusion_delays_publication with(frame:=fixed_views_memory_agree[0]%nat(fusion_environment false)).
 - reflexivity.
 - intros carried Checked;unfold fusion_check in Checked;exact(eq_sym(runtime_arguments_length _ _ _ Checked)).
 - eapply checked_fixed_views_carried_readonly with(views:=[0]%nat);vm_compute;reflexivity.
 - eapply checked_fixed_views_carried_readonly with(views:=[0]%nat);vm_compute;reflexivity.
 - eapply checked_fixed_views_carried_transport;vm_compute;reflexivity.
 - intros carried before after Publish;unfold fusion_publish in Publish.
   destruct carried as[|value rest];[discriminate|];destruct rest;[|discriminate].
   eapply checked_store_preserves_fixed_views with(stored:=MemrefBinding(fusion_view 1 WorkgroupSpace));[vm_compute;reflexivity|exact Publish].
 - exact Source.
Qed.
