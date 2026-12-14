(** Deterministic ordinary prefixes end before an ordinary terminal control. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import collective.OrdinaryCollectiveReplay.
Theorem thread_execution_terminal_suffix : forall iw cfg context control memory middle next_memory final final_memory,
 thread_execution iw cfg context control memory middle next_memory->
 thread_execution iw cfg context control memory final final_memory->
 (forall next written,step_thread iw cfg context final final_memory<>Returned(next,written))->
 thread_execution iw cfg context middle next_memory final final_memory.
Proof.
 intros iw cfg context control memory middle next_memory final final_memory Prefix.
 revert final final_memory;induction Prefix;intros terminal terminal_memory Full Stuck;[exact Full|].
 inversion Full;subst.
 - exfalso;eapply Stuck;exact H.
 - rewrite H in H0;injection H0 as SameControl SameMemory;subst.
   eapply IHPrefix;eassumption.
Qed.
Theorem thread_execution_barrier_suffix : forall iw cfg context control memory middle next_memory expected types operation operands following env continuation final_memory,
 thread_execution iw cfg context control memory middle next_memory->
 thread_execution iw cfg context control memory
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env continuation)final_memory->
 thread_execution iw cfg context middle next_memory
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env continuation)final_memory.
Proof.
 intros;eapply thread_execution_terminal_suffix;[exact H|exact H0|].
 intros next written Step;pose proof(successful_thread_step_has_ordinary_head _ _ _ _ _ _ _ Step)as Head;discriminate.
Qed.
