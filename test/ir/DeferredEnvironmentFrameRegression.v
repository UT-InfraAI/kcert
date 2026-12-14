(** Persistent source controls before and after an actual barrier boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame.
From Kcert.Analyses Require Import execution.StructuredControlFrame.
Import ListNotations.
Definition frame_env:runtime_environment:=fun id=>if Nat.eqb id 0 then Some(ScalarBinding(Bits Index 8))else None.
Definition original_control(env:runtime_environment):Prop:=env 0%nat=Some(ScalarBinding(Bits Index 8)).
Definition frame_barrier:= {|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition frame_body:=RegionDo(BarrierInstruction frame_barrier[])(RegionEnd YieldExit[]).
Definition frame_root:=RegionDo(ForInstruction 2 3 4 5[][][][]frame_body)(RegionEnd ReturnExit[]).
Definition frame_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Example source_control_is_stable:environment_frame_property original_control.
Proof. intros before after Frame Known;apply Frame;exact Known. Qed.
Example initial_empty_setup_has_history:
 deferred_environment_frame Index64 frame_context[]frame_root frame_env original_control(initial_thread_control frame_root frame_env).
Proof. apply deferred_environment_frame_initial;reflexivity. Qed.
Example reached_barrier_retains_source_control:
 deferred_environment_frame Index64 frame_context[]frame_root frame_env original_control
 (ThreadRunning ReturnExit[]frame_body frame_env FinishThread).
Proof. right;split;[apply StructuredPartLoop;constructor|];split;reflexivity. Qed.
Example barrier_exposes_the_actual_original_value:original_control frame_env.
Proof.
 eapply deferred_environment_frame_at_barrier with(following:=frame_root);
 [intros operation operands after;discriminate|exact reached_barrier_retains_source_control].
Qed.
Example release_retains_source_control:
 deferred_environment_frame Index64 frame_context[]frame_root frame_env original_control
 (ThreadRunning ReturnExit[](RegionEnd YieldExit[])frame_env FinishThread).
Proof.
 eapply deferred_environment_frame_barrier_release;
 [intros operation operands after;discriminate|exact reached_barrier_retains_source_control].
Qed.
Example changed_source_control_is_rejected:
 ~original_control(fun id=>if Nat.eqb id 0 then Some(ScalarBinding(Bits Index 9))else None).
Proof. intros Different;discriminate. Qed.
