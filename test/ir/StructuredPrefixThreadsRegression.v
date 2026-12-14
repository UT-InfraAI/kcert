(** Generated structured prefixes reach the actual barrier control. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.StructuredPrefixThreads.
Import ListNotations.
Open Scope Z_scope.
Definition prefix_shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1;dim_y:=1;dim_z:=1|}|}.
Definition prefix_context:=PhysicalContext a100_launch_limits
 {|context_launch:=prefix_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|}|}.
Definition prefix_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition prefix_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some (ScalarBinding (Bits Index 0))|1%nat=>Some (ScalarBinding (Bits Index 4))
 |2%nat=>Some (ScalarBinding (Bits Index 1))|3%nat=>Some (ScalarBinding (Bits (Integer W32) 7))
 |5%nat=>Some (ScalarBinding (Bits (Integer W32) 1))|_=>None end.
Definition prefix_memory:byte_memory:=fun _=>None.
Definition prefix_loop:=ForInstruction 0 1 2 10 [11]%nat [3]%nat [4]%nat [ScalarType (Integer W32)]
 (RegionDo (ScalarInstruction 12 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
 scalar_result:=Integer W32;scalar_properties:=[]|} [11;5]%nat) (RegionEnd YieldExit [12]%nat)).
Definition prefix_barrier:barrier_operation:={|barrier_site:=1;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition prefix_boundary:=RegionDo (BarrierInstruction prefix_barrier []) (RegionEnd ReturnExit []).
Definition prefix_result_env:runtime_environment:=fun id=>if Nat.eqb id 4 then Some (ScalarBinding (Bits (Integer W32) 11)) else prefix_env id.
Example nested_loop_prefix_completes_with_its_carried_result :
 eval_instruction_prefix 64 Index64 prefix_cfg prefix_context [prefix_loop] prefix_env prefix_memory=
 Returned (63%nat,(prefix_result_env,prefix_memory)).
Proof. vm_compute;reflexivity. Qed.
Example actual_resumable_steps_reach_the_retained_barrier :
 thread_execution Index64 prefix_cfg prefix_context
 (ThreadRunning ReturnExit [] (RegionDo prefix_loop prefix_boundary) prefix_env FinishThread) prefix_memory
 (ThreadRunning ReturnExit [] prefix_boundary prefix_result_env FinishThread) prefix_memory.
Proof. eapply actual_prefix_thread_execution with (instructions:=[prefix_loop]) (fuel:=64%nat);exact nested_loop_prefix_completes_with_its_carried_result. Qed.
Example a_loop_is_entered_before_its_carried_result_is_published :
 match run_thread_steps 1 Index64 prefix_cfg prefix_context
 (ThreadRunning ReturnExit [] (RegionDo prefix_loop prefix_boundary) prefix_env FinishThread) prefix_memory with
 |Returned (ThreadRunning _ _ _ local _,_)=>[local 4%nat;local 10%nat;local 11%nat]|_=>[]end=
 [None;Some (ScalarBinding (Bits Index 0));Some (ScalarBinding (Bits (Integer W32) 7))].
Proof. vm_compute;reflexivity. Qed.
Example ordinary_steps_cannot_pass_the_barrier : forall memory next final,
 step_thread Index64 prefix_cfg prefix_context
 (ThreadRunning ReturnExit [] prefix_boundary prefix_result_env FinishThread) memory<>Returned (next,final).
Proof. intros;eapply barrier_control_ordinary_terminal. Qed.

Example an_interrupted_prefix_can_resume_to_the_retained_barrier : forall next next_memory,
 thread_execution Index64 prefix_cfg prefix_context
 (ThreadRunning ReturnExit [] (RegionDo prefix_loop prefix_boundary) prefix_env FinishThread) prefix_memory next next_memory ->
 thread_execution Index64 prefix_cfg prefix_context next next_memory
 (ThreadRunning ReturnExit [] prefix_boundary prefix_result_env FinishThread) prefix_memory.
Proof.
 intros next next_memory Prefix;eapply terminal_thread_execution_prefix_complete;
 [intros;eapply barrier_control_ordinary_terminal|exact actual_resumable_steps_reach_the_retained_barrier|exact Prefix].
Qed.
