From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace FixedViews.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
Import ListNotations.
Open Scope Z_scope.
Definition replay_xyz x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition replay_shape:launch_shape:={|launch_grid:=replay_xyz 1 1 1;launch_block:=replay_xyz 2 1 1|}.
Definition replay_context tid:launch_context:={|context_launch:=replay_shape;
 context_block_coordinates:=replay_xyz 0 0 0;context_thread_coordinates:=replay_xyz tid 0 0|}.
Definition replay_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun w=>Z.of_nat(storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition replay_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=replay_shape;settings_memory:=replay_config|}.
Definition replay_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=8;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition replay_memory:byte_memory:=fun id=>if Nat.eqb id 7 then Some replay_allocation else None.
Definition replay_view:memref_descriptor:={|view_allocation:=7;view_element:=Store32;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[2];view_strides:=[1]|}.
Definition replay_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index 0))|1%nat=>Some(ScalarBinding(Bits(Integer W32)42))
 |2%nat=>Some(MemrefBinding replay_view)|_=>None end.
Definition replay_body:=RegionDo(StoreInstruction 2 1[0%nat])(RegionEnd ReturnExit[]).
Definition replay_control:=initial_thread_control replay_body replay_env.
Definition replay_final:=match run_thread_steps 2 Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))
 replay_control replay_memory with Returned(_,memory)=>memory|_=>replay_memory end.
Definition replay_wait:barrier_wait:={|wait_occurrence:={|occurrence_site:=3;occurrence_loops:=[];occurrence_generation:=11|};
 wait_resume:=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])replay_env FinishThread|}.
Definition replay_waiting:barrier_thread:={|collective_thread:={|thread_context:=replay_context 1;thread_state:=replay_control|};
 collective_generation:=11;collective_wait:=Some replay_wait|}.
Definition replay_pool generation:barrier_state:={|collective_settings:=replay_settings;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(replay_context 0)generation replay_control;replay_waiting];
 collective_memory:=replay_memory;collective_publications:=[]|}.

Example actual_local_post_stores_and_completes:
 run_thread_steps 2 Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))replay_control replay_memory=
 Returned(ThreadFinished,replay_final).
Proof. vm_compute;reflexivity. Qed.
Example actual_replay_observes_the_stored_word:
 eval_memref_load Index64 replay_config(physical_access_context(replay_context 0))replay_final replay_view[Bits Index 0]=Returned(Bits(Integer W32)42).
Proof. vm_compute;reflexivity. Qed.
Example actual_post_replay_keeps_the_generation_and_waiting_neighbor:forall generation,
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](replay_pool generation))
 (fun '(state,_)=>Returned(collective_threads state))=
 Returned[nonwaiting_thread(replay_context 0)generation ThreadFinished;replay_waiting].
Proof. intros;vm_compute;reflexivity. Qed.
Example the_shared_embedding_accepts_every_generation:forall generation,
 exists schedule events,run_trace schedule(replay_pool generation)=Returned
 (with_collective(replay_pool generation)
  [nonwaiting_thread(replay_context 0)generation ThreadFinished;replay_waiting]replay_final[],events).
Proof.
 intros generation.
 assert(Run:thread_execution Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))
  replay_control replay_memory ThreadFinished replay_final).
 { apply(run_thread_steps_execution 2);exact actual_local_post_stores_and_completes. }
 assert(Context:check_bound_launch_context a100_launch_limits replay_shape(replay_context 0)=Returned tt).
 { vm_compute;reflexivity. }
 assert(Views:control_views(fun _=>True)replay_control).
 { split;[reflexivity|];split;[|exact I];intros id binding Known;destruct binding;exact I. }
 exact(nonwaiting_thread_execution_collective_embed replay_settings a100_barrier_capabilities
 (replay_context 0)generation replay_control replay_memory ThreadFinished replay_final
 Run (fun _=>True) Context Views(replay_pool generation)0%nat eq_refl eq_refl eq_refl eq_refl).
Qed.
