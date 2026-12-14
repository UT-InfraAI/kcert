(** Executing source folds and physical launches, including inactive outputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive RuntimeBinding
 RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup I32SubgroupLaunch.
From Kcert.Analyses.integer Require Import SourceI32Fold SourceI32Form SourceI32Load I32SubgroupRefinement I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_fixture_prefix count:=flat_map(fun lane=>
 repeat(SubgroupLocal lane)(List.length(subgroup_source_indices count lane)+2))subgroup_members.
Definition subgroup_fixture_middle:=SubgroupRendezvous::flat_map(fun lane=>[SubgroupLocal lane;SubgroupLocal lane])subgroup_members.
Definition subgroup_fixture_end:=SubgroupRendezvous::SubgroupLocal 0::SubgroupPublish::map SubgroupLocal(seq 1 31).
Definition subgroup_fixture_schedule count:=subgroup_fixture_prefix count++
 concat(repeat subgroup_fixture_middle 4)++subgroup_fixture_end.
Definition subgroup_fixture_term index:Z:=if Nat.even index then 2147483647 else -2147483648.

Definition launch_fixture_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;
 config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition launch_fixture_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Definition launch_fixture_view count:memref_descriptor:={|view_allocation:=0;view_element:=Store32;
 view_space:=GlobalSpace;view_offset:=0;view_extents:=[Z.of_nat count];view_strides:=[1]|}.
Definition launch_fixture_parent count:runtime_environment:=fun id=>if Nat.eqb id 0 then Some(MemrefBinding(launch_fixture_view count))else None.
Definition launch_fixture_memory count:byte_memory:=fun id=>if Nat.eqb id 0 then
 Some{|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=4*Z.of_nat count;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
  allocation_cells:=fun address=>nth_error(flat_map(fun index=>encode_little 4(subgroup_fixture_term index))(seq 0 count))(Z.to_nat address)|}
 else None.
Definition launch_load_form:source_i32_form:={|source_i32_prefix:=[LoadInstruction 3 0[1%nat]];
 source_i32_carry:=2;source_i32_term:=3;source_i32_next:=4|}.
Definition launch_offset_form:source_i32_form:={|source_i32_prefix:=[
 ScalarInstruction 5(scalar_declaration(Constant 0)[]Index[])[];
 ScalarInstruction 6(scalar_declaration(Binary Add)[Index;Index]Index[])[1%nat;5%nat];
 LoadInstruction 3 0[6%nat]];source_i32_carry:=2;source_i32_term:=3;source_i32_next:=4|}.
Definition launch_source_check form count:=match
 run_runtime_for(S count)Index64[ScalarType(Integer W32)]
  (source_i32_loop_body form 8 launch_fixture_cfg launch_fixture_context(launch_fixture_parent count)1)
  0(Z.of_nat count)1[source_i32_binding 13](launch_fixture_memory count)with
 |Returned([ScalarBinding(Bits(Integer W32)actual)],_)=>
  Z.eqb actual(subgroup_i32_fold(map subgroup_fixture_term(seq 0 count))13)
 |_=>false end.
Example launch_source_forms_recognized:
 describe_source_i32_form 2(source_i32_form_region launch_load_form)=Some launch_load_form /\
 describe_source_i32_form 2(source_i32_form_region launch_offset_form)=Some launch_offset_form.
Proof. vm_compute;split;reflexivity. Qed.
Example launch_source_load_counts:forallb(launch_source_check launch_load_form)[0%nat;1%nat;31%nat;32%nat;33%nat;65%nat]=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_source_offset_counts:forallb(launch_source_check launch_offset_form)[0%nat;1%nat;31%nat;32%nat;33%nat;65%nat]=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_source_load_summary:forall count,
 source_i32_iteration_summary count
  (source_i32_loop_body launch_load_form 8 launch_fixture_cfg launch_fixture_context(launch_fixture_parent count)1)
  (source_i32_observed_value launch_load_form 8 launch_fixture_cfg launch_fixture_context(launch_fixture_parent count)1(launch_fixture_memory count))
  (launch_fixture_memory count).
Proof.
 intros;apply source_i32_load_summary with(prefix:=[])(view:=0%nat)(indices:=[1%nat])(descriptor:=launch_fixture_view count);
  try reflexivity;vm_compute;reflexivity.
Qed.
Example launch_source_offset_summary:forall count,
 source_i32_iteration_summary count
  (source_i32_loop_body launch_offset_form 8 launch_fixture_cfg launch_fixture_context(launch_fixture_parent count)1)
  (source_i32_observed_value launch_offset_form 8 launch_fixture_cfg launch_fixture_context(launch_fixture_parent count)1(launch_fixture_memory count))
  (launch_fixture_memory count).
Proof.
 intros;apply source_i32_load_summary with(prefix:=[
 ScalarInstruction 5(scalar_declaration(Constant 0)[]Index[])[];
 ScalarInstruction 6(scalar_declaration(Binary Add)[Index;Index]Index[])[1%nat;5%nat]])
 (view:=0%nat)(indices:=[6%nat])(descriptor:=launch_fixture_view count);try reflexivity;vm_compute;reflexivity.
Qed.
Example launch_carry_dependent_address_refused:
 describe_source_i32_form 2(RegionDo(LoadInstruction 3 0[2%nat])(source_i32_tail launch_load_form))=None.
Proof. vm_compute;reflexivity. Qed.
Example launch_floating_reduction_refused:
 describe_source_i32_form 2(RegionDo(ScalarInstruction 4(scalar_declaration(Binary Mul)
 [Integer W32;Integer W32](Integer W32)[])[2%nat;3%nat])(RegionEnd YieldExit[4%nat]))=None.
Proof. vm_compute;reflexivity. Qed.
Example launch_overflow_flags_refused:
 describe_source_i32_form 2(RegionDo(ScalarInstruction 4(scalar_declaration(Binary Add)
 [Integer W32;Integer W32](Integer W32)[OverflowFlags true false])[2%nat;3%nat])(RegionEnd YieldExit[4%nat]))=None.
Proof. vm_compute;reflexivity. Qed.
Example launch_memory_write_refused:
 describe_source_i32_form 2(RegionDo(StoreInstruction 0 3[1%nat])(source_i32_tail launch_load_form))=None.
Proof. vm_compute;reflexivity. Qed.

Definition launch_fixture_action output action:=match action with
 |SubgroupLocal lane=>SubgroupPhysicalLocal(output/4)(32*(output mod 4)+lane)
 |SubgroupRendezvous=>SubgroupPhysicalExchange(output/4)(output mod 4)
 |SubgroupPublish=>SubgroupPhysicalPublish(output/4)(output mod 4)end.
Definition launch_fixture_schedule active count:=flat_map(fun output=>
 map(launch_fixture_action output)(subgroup_fixture_schedule count))(rev(seq 0 active)).
Definition launch_fixture_initial output:=13+Z.of_nat output.
Definition launch_fixture_epilogue (_:nat) value:=encode_little 4 value.
Definition launch_fixture_expected count output:=launch_fixture_epilogue output
 (subgroup_i32_fold(map subgroup_fixture_term(seq 0 count))(launch_fixture_initial output)).
Definition launch_fixture_byte_equal first second:=match first,second with
 |Some first,Some second=>Z.eqb first second|None,None=>true|_,_=>false end.
Definition launch_fixture_check active count:=match
 subgroup_physical_run active((active+3)/4)(fun _=>subgroup_fixture_term)(launch_fixture_schedule active count)
  (subgroup_launch_initial(fun _=>subgroup_source_indices count))with
 |Some final=>subgroup_launch_finishedb active final&&
  forallb(fun index=>let address:=Z.of_nat index-8 in
   launch_fixture_byte_equal
    (subgroup_log_cells launch_fixture_initial launch_fixture_epilogue(subgroup_write_log final)(fun _=>Some 173)address)
    (subgroup_reference_cells(launch_fixture_expected count)(seq 0 active)(fun _=>Some 173)address))
   (seq 0(4*active+16))
 |None=>false end.
Example launch_empty_outputs:launch_fixture_check 0 33=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_one_active_warp:launch_fixture_check 1 1=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_three_active_warps:launch_fixture_check 3 31=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_four_active_warps:launch_fixture_check 4 32=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_partial_second_block:launch_fixture_check 5 33=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_zero_k_nonzero_initial:launch_fixture_check 5 0=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_two_rounds_remainder:launch_fixture_check 5 65=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_outside_grid_refused:
 subgroup_physical_step 5 1(fun _=>subgroup_fixture_term)(SubgroupPhysicalLocal 1 0)
  (subgroup_launch_initial(fun _=>subgroup_source_indices 33))=None.
Proof. vm_compute;reflexivity. Qed.
Example launch_inactive_output_refused:
 subgroup_physical_step 5 2(fun _=>subgroup_fixture_term)(SubgroupPhysicalLocal 1 32)
  (subgroup_launch_initial(fun _=>subgroup_source_indices 33))=None.
Proof. vm_compute;reflexivity. Qed.
