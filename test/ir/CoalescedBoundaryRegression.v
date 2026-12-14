(** Concrete scratch and release boundaries through actual runtime operations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix coalesce.CoalescedSetup coalesce.CoalescedIRRewrite coalesce.CoalescedRuntimeMemory coalesce.CoalescedLaunch.
From Kcert.Analyses Require Import coalesce.CoalescedBarrierBlocks coalesce.CoalescedBarrierPool.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition boundary_dimensions x y z:Launch.dimensions:={|Launch.dim_x:=x;Launch.dim_y:=y;Launch.dim_z:=z|}.
Definition boundary_shape:Launch.launch_shape:={|Launch.launch_grid:=boundary_dimensions 4096 2 1;Launch.launch_block:=boundary_dimensions 32 1 1|}.
Definition boundary_physical:launch_context:={|context_launch:=coalesced_launch 8 boundary_shape;
 context_block_coordinates:=boundary_dimensions 511 1 0;context_thread_coordinates:=boundary_dimensions 255 0 0|}.
Definition boundary_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition boundary_view id extent:memref_descriptor:={|view_allocation:=id;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition boundary_memory id block extent position raw:byte_memory:=fun key=>if Nat.eqb key id then Some
 {|allocation_domain:=WorkgroupDomain block;allocation_base:=0;allocation_size:=4*extent;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(fun _=>None)(4*position)(encode_integer LittleEndian Store32 raw)|}else None.
Definition boundary_parent raw:=boundary_memory 23 1023 256 255 raw.
Definition boundary_environment format:runtime_environment:=fun id=>if Nat.eqb id 60 then Some(coalesced_word_binding format(boundary_view 23 256))
 else if Nat.eqb id 2 then Some(ScalarBinding(Bits Index 31))else None.
Definition boundary_macro_load format raw:=match eval_pure_prefix Index64(PhysicalContext a100_launch_limits boundary_physical)
 (coalesced_setup_prefix 8 100++coalesced_index_instructions 100 103 2)(boundary_environment format)with
 |Returned env=>match eval_instruction_in_context Index64 boundary_cfg(PhysicalContext a100_launch_limits boundary_physical)0 no_nested_runner
 (LoadInstruction 7 60[104%nat])env(boundary_parent raw)with Returned(after,_)=>after 7%nat|_=>None end|_=>None end.
Example actual_coalesced_integer_word_load:boundary_macro_load None 4294967295=Some(ScalarBinding(Bits(Integer W32)4294967295)).
Proof. vm_compute;reflexivity. Qed.
Example actual_coalesced_fp32_nan_bits_kept:boundary_macro_load(Some Binary32)2143289345=Some(FloatingBinding(FloatBits Binary32 2143289345)).
Proof. vm_compute;reflexivity. Qed.
Example actual_coalesced_fp32_negative_zero_kept:boundary_macro_load(Some Binary32)2147483648=Some(FloatingBinding(FloatBits Binary32 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Example actual_coalesced_sibling_stays_uninitialized:
 eval_runtime_memref_load Index64 boundary_cfg(execution_access_context(PhysicalContext a100_launch_limits boundary_physical))
 (boundary_parent 42)(MemrefBinding(boundary_view 23 256))[Bits Index 254]=Undefined "uninitialized byte read".
Proof. vm_compute;reflexivity. Qed.
Example coalesced_non_power_two_child_blocks:coalesced_child_blocks 3 5=[15%N;16%N;17%N].
Proof. vm_compute;reflexivity. Qed.
Example coalesced_y_dimension_child_blocks:
 existsb(N.eqb 8191)(coalesced_child_blocks 8 1023)=true /\existsb(N.eqb 8191)(coalesced_child_blocks 8 1022)=false.
Proof. vm_compute;auto. Qed.
Definition boundary_waiting:barrier_thread:=
 {|collective_thread:={|thread_context:=coalesced_virtual_context 8 boundary_shape boundary_physical;thread_state:=ThreadFinished|};
 collective_generation:=3;collective_wait:=Some{|wait_occurrence:={|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=3|};wait_resume:=ThreadFinished|}|}.
Example coalesced_release_duplicates_do_not_increment_twice:
 collective_generation(coalesced_release_sequence[8191%N;8191%N]boundary_waiting)=4%N.
Proof. vm_compute;reflexivity. Qed.
Example coalesced_other_parent_release_keeps_waiting:
 collective_generation(coalesced_release_sequence(coalesced_child_blocks 8 1022)boundary_waiting)=3%N /\
 collective_wait(coalesced_release_sequence(coalesced_child_blocks 8 1022)boundary_waiting)=collective_wait boundary_waiting.
Proof. vm_compute;auto. Qed.
