(** An actual AWQ zero-term prefix publishes bits, then arrives separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FiniteMemory.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import collective.CollectivePostReplay publication.BlockWordPublication publication.WaitingPublishedWords.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanArrivalClaims.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
From Kcert.Test.ir Require Import AWQPostEntry CheckedBooleanBlockProtocolRegression OrdinaryBooleanPublicationRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
Import ListNotations.
Definition canonical_zero_control:=ThreadRunning ReturnExit[]awq_parallel_body(publication_initial 0)FinishThread.
Definition canonical_zero_run:=run_thread_steps 36 Index64 a100_byte_memory_config operand_context canonical_zero_control(publication_memory operand_x_raw).
Definition canonical_zero_env:=match canonical_zero_run with Returned(ThreadRunning _ _ _ env _,_)=>env|_=>publication_initial 0 end.
Definition canonical_zero_memory:=match canonical_zero_run with Returned(_,memory)=>memory|_=>publication_memory operand_x_raw end.
Example actual_awq_zero_pre_prefix_stops_at_barrier:canonical_zero_run=Returned(publication_barrier_control(protocol_barrier actual_awq_boolean_syntax)(protocol_post actual_awq_boolean_syntax)canonical_zero_env,canonical_zero_memory).
Proof. vm_compute;reflexivity. Qed.
Definition canonical_zero_state:barrier_state:={|collective_settings:={|settings_limits:=a100_launch_limits;settings_shape:=context_launch operand_physical;settings_memory:=a100_byte_memory_config|};
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=[nonwaiting_thread operand_physical 0 canonical_zero_control];collective_memory:=publication_memory operand_x_raw;collective_publications:=[]|}.
Example actual_awq_zero_partial_then_arrival_keeps_bits:match bind_execution(run_trace(repeat(AdvanceThread 0)37)canonical_zero_state)(fun '(state,_)=>eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)(collective_memory state)(FloatingMemrefBinding Binary32 publication_partial)[Bits Index 7])with Returned value=>value=FloatingBinding(FloatBits Binary32 0)|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_zero_flag_then_arrival_keeps_true:match bind_execution(run_trace(repeat(AdvanceThread 0)37)canonical_zero_state)(fun '(state,_)=>eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)(collective_memory state)(MemrefBinding publication_flag)[Bits Index 7])with Returned value=>value=ScalarBinding(Bits(Integer W32)1)|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_zero_arrival_records_wait:match run_trace(repeat(AdvanceThread 0)37)canonical_zero_state with Returned(state,_)=>match nth_error(collective_threads state)0 with Some thread=>match collective_wait thread with Some _=>true|None=>false end|None=>false end|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_incomplete_capacity_cannot_release:match run_trace(repeat(AdvanceThread 0)37++[ReleaseBlock 0])canonical_zero_state with Unsupported _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_partial_dense:dense_owned_word_access Index64 a100_byte_memory_config(physical_access_context operand_physical)(publication_memory operand_x_raw)publication_partial 32.
Proof.
 constructor;try(vm_compute;reflexivity).
 exists(entry_allocation(publication_holes 100 24576));repeat split;vm_compute;reflexivity.
Qed.
Lemma canonical_flag_dense:dense_owned_word_access Index64 a100_byte_memory_config(physical_access_context operand_physical)(publication_memory operand_x_raw)publication_flag 32.
Proof.
 constructor;try(vm_compute;reflexivity).
 exists(entry_allocation(publication_holes 101 24704));repeat split;vm_compute;reflexivity.
Qed.
Definition canonical_zero_partial_allocation:=match canonical_zero_memory 100%nat with Some allocation=>allocation|None=>entry_allocation(publication_holes 100 24576)end.
Definition canonical_zero_flag_allocation:=match canonical_zero_memory 101%nat with Some allocation=>allocation|None=>entry_allocation(publication_holes 101 24704)end.
Lemma canonical_zero_partial_word:initialized_word a100_byte_memory_config canonical_zero_memory 100 28 0.
Proof. exists canonical_zero_partial_allocation;split;vm_compute;reflexivity. Qed.
Lemma canonical_zero_flag_word:initialized_word a100_byte_memory_config canonical_zero_memory 101 28 1.
Proof. exists canonical_zero_flag_allocation;split;vm_compute;reflexivity. Qed.
Theorem actual_awq_prefix_uses_shared_arrival_claim_factory:exists prefix events,
 let waiting:=with_collective canonical_zero_state
 (replace_collective 0(arrived_ordinary_thread operand_physical 0 ReturnExit[](protocol_barrier actual_awq_boolean_syntax)(protocol_post actual_awq_boolean_syntax)canonical_zero_env FinishThread)(collective_threads canonical_zero_state))canonical_zero_memory[]in
 run_trace(prefix++[AdvanceThread 0])canonical_zero_state=Returned(waiting,events) /\
 exact_waiting_word_pool a100_byte_memory_config(canonical_boolean_word_claims(physical_access_context operand_physical)publication_partial publication_flag 0 1)waiting /\
 (forall other,other<>0%nat->nth_error(collective_threads waiting)other=nth_error(collective_threads canonical_zero_state)other).
Proof.
 eapply actual_boolean_prefix_arrives_with_exact_claims with(settings:=collective_settings canonical_zero_state)(capabilities:=a100_barrier_capabilities)
 (physical:=operand_physical)(generation:=0%N)(control:=canonical_zero_control)(memory:=publication_memory operand_x_raw)
 (syntax_barrier:=protocol_barrier actual_awq_boolean_syntax)(post:=protocol_post actual_awq_boolean_syntax)(env:=canonical_zero_env)
 (final_memory:=canonical_zero_memory)(state:=canonical_zero_state)(index:=0%nat)(partial:=publication_partial)(flag:=publication_flag)(extent:=32)(raw:=0)(valid:=1);try reflexivity;
 [exact canonical_partial_dense|exact canonical_flag_dense| |exact canonical_zero_partial_word|exact canonical_zero_flag_word].
 eapply run_thread_steps_execution;exact actual_awq_zero_pre_prefix_stops_at_barrier.
Qed.
