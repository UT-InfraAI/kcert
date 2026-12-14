(** Actual prefix advances, memory interference, and completion at the core boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix coalesce.CoalescedSetup coalesce.CoalescedIRRewrite coalesce.CoalescedRuntimeMemory coalesce.CoalescedMacroProgress.
From Kcert.Analyses Require Import coalesce.CoalescedExpansionProgress.
Import ListNotations.
Open Scope Z_scope.
Definition expansion_dim x y z:Launch.dimensions:={|Launch.dim_x:=x;Launch.dim_y:=y;Launch.dim_z:=z|}.
Definition expansion_shape:Launch.launch_shape:={|Launch.launch_grid:=expansion_dim 1 1 1;Launch.launch_block:=expansion_dim 8 1 1|}.
Definition expansion_context:thread_execution_context:=PhysicalContext a100_launch_limits
 {|context_launch:=expansion_shape;context_block_coordinates:=expansion_dim 0 0 0;context_thread_coordinates:=expansion_dim 7 0 0|}.
Definition expansion_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition expansion_view:memref_descriptor:={|view_allocation:=23;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[256];view_strides:=[1]|}.
Definition expansion_environment:runtime_environment:=fun id=>if Nat.eqb id 60 then Some(coalesced_word_binding(Some Binary32)expansion_view)
 else if Nat.eqb id 2 then Some(ScalarBinding(Bits Index 31))else None.
Definition expansion_memory raw:byte_memory:=fun key=>if Nat.eqb key 23 then Some
 {|allocation_domain:=WorkgroupDomain 0;allocation_base:=0;allocation_size:=1024;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(fun _=>None)1020(encode_integer LittleEndian Store32 raw)|}else None.
Definition expansion_env:=match eval_pure_prefix Index64 expansion_context(coalesced_setup_prefix 8 100)expansion_environment with Returned env=>env|_=>expansion_environment end.
Definition expansion_prefix:=coalesced_index_instructions 100 103 2.
Definition expansion_core:=LoadInstruction 7 60[104%nat].
Definition expansion_tail:=RegionEnd ReturnExit[].
Definition expansion_initial:=ThreadRunning ReturnExit[](coalesced_ir_instructions expansion_prefix(RegionDo expansion_core expansion_tail))expansion_env FinishThread.
Definition expansion_next memory control:=match step_thread Index64 expansion_cfg expansion_context control memory with Returned(next,_)=>next|_=>ThreadFinished end.
Definition expansion_one:=expansion_next(expansion_memory 2143289345)expansion_initial.
Definition expansion_two:=expansion_next(expansion_memory 2143289345)expansion_one.
Definition expansion_three:=expansion_next(expansion_memory 2143289345)expansion_two.
Definition expansion_four:=expansion_next(expansion_memory 2143289345)expansion_three.
Definition expansion_result control id:=match control with ThreadRunning _ _ _ env _=>env id|_=>None end.
Example pending_prefix_keeps_result_unbound:
 expansion_result expansion_one 7=None /\expansion_result expansion_two 7=None.
Proof. vm_compute;auto. Qed.
Example pending_prefix_computes_exact_address:expansion_result expansion_two 104=Some(ScalarBinding(Bits Index 255)).
Proof. vm_compute;reflexivity. Qed.
Example pending_core_preserves_nan_encoding:expansion_result expansion_three 7=Some(FloatingBinding(FloatBits Binary32 2143289345)).
Proof. vm_compute;reflexivity. Qed.
Example pending_core_finishes:expansion_four=ThreadFinished.
Proof. vm_compute;reflexivity. Qed.
Example pending_prefix_is_memory_silent:
 Trace.thread_access Index64 expansion_cfg expansion_context expansion_one(expansion_memory 2143289345)=Returned None.
Proof. vm_compute;reflexivity. Qed.
Definition expansion_changed:byte_memory:=fun key=>if Nat.eqb key 23 then Some
 {|allocation_domain:=WorkgroupDomain 0;allocation_base:=0;allocation_size:=1024;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=write_bytes(write_bytes(fun _=>None)1020(encode_integer LittleEndian Store32 2143289345))0(encode_integer LittleEndian Store32 99)|}else None.
Example pending_load_after_sibling_write:
 expansion_result(expansion_next expansion_changed expansion_two)7=Some(FloatingBinding(FloatBits Binary32 2143289345)).
Proof. vm_compute;reflexivity. Qed.
Example pending_prefix_context_check:
 check_execution_context Index64 expansion_context=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Example pending_prefix_history:
 coalesced_macro_history Index64 expansion_context expansion_prefix(RegionDo expansion_core expansion_tail)expansion_env ReturnExit[]FinishThread expansion_initial.
Proof. apply coalesced_macro_history_initial;reflexivity. Qed.
Example pending_expansion_shared_progress_rule:
 forall final memory,coalesced_expansion_execution Index64 expansion_cfg expansion_context expansion_prefix expansion_core expansion_env
 (expansion_memory 2143289345)final memory->exists next after,
 step_thread Index64 expansion_cfg expansion_context expansion_initial(expansion_memory 2143289345)=Returned(next,after) /\
 coalesced_expansion_next Index64 expansion_context expansion_prefix expansion_core expansion_tail expansion_env ReturnExit[]FinishThread final memory next after.
Proof.
 intros final memory Execute.
 destruct(coalesced_expansion_progress Index64 expansion_cfg expansion_context expansion_prefix expansion_core expansion_tail expansion_env
 ReturnExit[]FinishThread expansion_initial(expansion_memory 2143289345)final memory
 pending_prefix_context_check eq_refl pending_prefix_history Execute)as[next[after[Step[Related Frame]]]].
 exists next,after;auto.
Qed.
