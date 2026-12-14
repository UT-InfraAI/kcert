From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep Interleaving Trace AccessEvents.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import collective.BlockPoolConflicts correspondence.ActualOutputEventValues.
From Kcert.Test.ir Require Import CollectivePostReplayRegression.
From Kcert.Test.ir Require Import FinishedOwnerOutputRegression.
From Kcert.Analyses Require Import correspondence.ActualOrdinaryHalfCompletion.
Import ListNotations.
Open Scope Z_scope.
Definition half_completion_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index 0))
 |1%nat=>Some(FloatingBinding(FloatBits Binary16 32002))
 |2%nat=>Some(FloatingMemrefBinding Binary16 half_output_view)
 |_=>None end.
Definition half_completion_control:=ThreadRunning ReturnExit[](RegionDo(StoreInstruction 2 1[0%nat])(RegionEnd ReturnExit[]))half_completion_env FinishThread.
Definition actual_half_completion_step:=step_thread Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))half_completion_control output_frame_memory.
Example actual_nan_payload_store_step_succeeds:match actual_half_completion_step with Returned _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_store_preserves_the_raw_nan_payload:
 match actual_half_completion_step with Returned(_,memory)=>floating_slot_value LittleEndian memory output_frame_slot|_=>None end=Some 32002.
Proof. vm_compute;reflexivity. Qed.
Example successful_half_step_has_the_constructed_memory_event:forall next final,actual_half_completion_step=Returned(next,final)->
 exists event,thread_access Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))half_completion_control output_frame_memory=Returned(Some event).
Proof. intros;eapply actual_successful_store_has_memory_event;exact H. Qed.
Example actual_event_retains_width_and_nan_payload:forall next final,actual_half_completion_step=Returned(next,final)->
 exists event,thread_access Index64 a100_byte_memory_config(PhysicalContext a100_launch_limits(replay_context 0))half_completion_control output_frame_memory=Returned(Some event)/\
 event_width event=Store16/\event_value event=Bits(Integer W16)32002/\floating_raw_valid Binary16 32002.
Proof.
 intros next final Step;destruct(successful_half_step_has_the_constructed_memory_event next final Step)as[event Access].
 exists event;split;[exact Access|].
 exact(actual_store16_thread_event_has_exact_half_bits Index64 a100_byte_memory_config
 (PhysicalContext a100_launch_limits(replay_context 0))ReturnExit[](RegionEnd ReturnExit[])half_completion_env FinishThread
 output_frame_memory event 2%nat 1%nat[0%nat]half_output_view 32002 eq_refl eq_refl eq_refl Access).
Qed.
