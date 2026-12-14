(** A successful thread execution inside a checked no-memory source frame
    preserves the complete memory, including every uninitialized byte. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses.execution Require Import StructuredControlFrame StructuredFootprints PostBranchControl.
Import ListNotations.
Theorem no_memory_region_part:forall child root,
 structured_region_part child root->no_memory_regionb root=true->no_memory_regionb child=true.
Proof.
 intros child root Part NoMemory;unfold no_memory_regionb in *;apply forallb_forall;intros instruction Member.
 apply forallb_forall with(x:=instruction)in NoMemory;[exact NoMemory|].
 eapply structured_region_part_instructions;[exact Part|exact Member].
Qed.
Theorem actual_no_memory_frame_execution:forall iw cfg context control memory next final,
 check_execution_context iw context=Returned tt->
 thread_execution iw cfg context control memory next final->
 forall root,no_memory_regionb root=true->structured_control_frame root(fun _=>True)control->final=memory.
Proof.
 intros iw cfg context control memory next final Context Run;induction Run;intros root NoMemory Frame;[reflexivity|].
 assert(Memory:next_memory=memory).
 { eapply thread_silent_memory;[exact H|eapply source_frame_no_memory_access;[exact NoMemory|exact Frame]]. }
 rewrite(IHRun root NoMemory);[exact Memory|].
 eapply structured_control_step_frame;[intros before after Existing TrueBefore;exact I|exact Context|exact Frame|exact H].
Qed.
Theorem actual_no_memory_void_region_execution:forall fuel iw cfg context expected root env memory final,
 no_memory_regionb root=true->
 eval_region_in_context fuel iw cfg context expected[]root env memory=Returned([],final)->final=memory.
Proof.
 intros fuel iw cfg context expected root env memory final NoMemory Run.
 assert(Context:check_execution_context iw context=Returned tt).
 { destruct fuel;cbn[eval_region_in_context]in Run;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Checked;
   cbn[bind_execution]in Run;try discriminate;reflexivity. }
 eapply(actual_no_memory_frame_execution iw cfg context(ThreadRunning expected[]root env FinishThread)memory ThreadFinished final Context).
 - eapply eval_region_thread_execution;[exact Run|reflexivity].
 - exact NoMemory.
 - split;[constructor|split;exact I].
Qed.
