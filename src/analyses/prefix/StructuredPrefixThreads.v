(** Complete structured prefixes execute as resumable machine steps.
    Branches and loops are followed by the actual small-step executor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.GroupedExecutionFold.
Import ListNotations.

Theorem actual_instruction_thread_execution : forall fuel iw cfg context expected types instruction following env memory continuation local final,
 check_execution_context iw context=Returned tt ->
 eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
 instruction env memory=Returned (local,final) ->
 thread_execution iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory
 (ThreadRunning expected types following local continuation) final.
Proof.
 intros fuel iw cfg context expected types instruction following env memory continuation local final Context Execute.
 eapply instruction_thread_execution;[exact Context| |exact Execute].
 unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption.
Qed.

Theorem actual_prefix_thread_execution : forall instructions fuel iw cfg context expected types following env memory continuation remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 thread_execution iw cfg context (ThreadRunning expected types (fold_right RegionDo following instructions) env continuation) memory
 (ThreadRunning expected types following local continuation) final.
Proof.
 induction instructions as [|instruction instructions IH];intros fuel iw cfg context expected types following env memory continuation remaining local final Execute.
 - cbn[eval_instruction_prefix] in Execute;injection Execute as Fuel Env Memory;subst;constructor.
 - cbn[eval_instruction_prefix] in Execute.
   destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;cbn[bind_execution] in Execute;try discriminate.
   destruct fuel as [|fuel];[discriminate|].
   destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
   as [[middle next_memory]|reason| |reason|reason] eqn:Step;cbn[bind_execution] in Execute;try discriminate.
   cbn[fold_right];eapply thread_execution_trans.
   + eapply actual_instruction_thread_execution;[exact Context|exact Step].
   + eapply IH;exact Execute.
Qed.

Theorem mapped_participant_calls_thread_execution : forall count first iw cfg context generate
 (source_step:nat->byte_memory->execution_outcome byte_memory) (invariant:byte_memory->Prop)
 expected types following continuation env memory final,
 check_execution_context iw context=Returned tt -> invariant memory ->
 (forall index before after,In index (seq first count) -> invariant before -> source_step index before=Returned after ->
 exists fuel,eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
 (generate index) env before=Returned (env,after) /\ invariant after) ->
 execute_participant_range source_step count first memory=Returned final ->
 thread_execution iw cfg context
 (ThreadRunning expected types (fold_right RegionDo following (map generate (seq first count))) env continuation) memory
 (ThreadRunning expected types following env continuation) final /\ invariant final.
Proof.
 induction count as [|count IH];intros first iw cfg context generate source_step invariant expected types following continuation env memory final
 Context Initial Transport Execute.
 - cbn[execute_participant_range] in Execute;injection Execute as <-;split;[constructor|exact Initial].
 - cbn[execute_participant_range] in Execute.
   destruct (source_step first memory) as [middle|reason| |reason|reason] eqn:Head;
   cbn[bind_execution] in Execute;try discriminate.
   destruct (Transport first memory middle ltac:(cbn[seq];left;reflexivity) Initial Head) as [fuel [Call Middle]].
   destruct (IH (S first) iw cfg context generate source_step invariant expected types following continuation env middle final
   Context Middle ltac:(intros index before after Member Inv Run;apply Transport with (index:=index);
   [cbn[seq];right;exact Member|exact Inv|exact Run]) Execute) as [Rest Final].
   split;[|exact Final];cbn[seq map fold_right];eapply thread_execution_trans;
   [eapply actual_instruction_thread_execution;[exact Context|exact Call]|exact Rest].
Qed.

(** A boundary that cannot take an ordinary thread step cannot be passed by
    a successful ordinary prefix.  This includes the retained block barrier. *)
Theorem terminal_thread_steps_prefix_complete : forall prefix_steps total_steps iw cfg context control memory next next_memory final final_memory,
 (forall state active active_memory,step_thread iw cfg context final state<>Returned (active,active_memory)) ->
 run_thread_steps total_steps iw cfg context control memory=Returned (final,final_memory) ->
 run_thread_steps prefix_steps iw cfg context control memory=Returned (next,next_memory) ->
 exists remaining,run_thread_steps remaining iw cfg context next next_memory=Returned (final,final_memory) /\
 (prefix_steps+remaining=total_steps)%nat.
Proof.
 induction prefix_steps as [|prefix IH];intros total_steps iw cfg context control memory next next_memory final final_memory Terminal Total Prefix;
 cbn in Prefix.
 - inversion Prefix;subst;exists total_steps;split;[exact Total|reflexivity].
 - destruct (step_thread iw cfg context control memory) as [[middle middle_memory]|reason| |reason|reason] eqn:Step;
   cbn in Prefix;try discriminate.
   destruct total_steps as [|total];cbn in Total.
   + inversion Total;subst;exfalso;eapply Terminal;exact Step.
   + rewrite Step in Total;cbn in Total.
     destruct (IH total iw cfg context middle middle_memory next next_memory final final_memory Terminal Total Prefix)
     as [remaining [Run Length]].
     exists remaining;split;[exact Run|cbn;rewrite Length;reflexivity].
Qed.

Theorem terminal_thread_execution_prefix_complete : forall iw cfg context control memory next next_memory final final_memory,
 (forall state active active_memory,step_thread iw cfg context final state<>Returned (active,active_memory)) ->
 thread_execution iw cfg context control memory final final_memory ->
 thread_execution iw cfg context control memory next next_memory ->
 thread_execution iw cfg context next next_memory final final_memory.
Proof.
 intros iw cfg context control memory next next_memory final final_memory Terminal Total Prefix.
 apply thread_execution_finite_steps in Total as [total Total].
 apply thread_execution_finite_steps in Prefix as [prefix Prefix].
 destruct (terminal_thread_steps_prefix_complete prefix total iw cfg context control memory next next_memory final final_memory
 Terminal Total Prefix) as [remaining [Run Length]].
 eapply run_thread_steps_execution;exact Run.
Qed.

Theorem terminal_thread_execution_prefix_enabled : forall iw cfg context control memory next next_memory final final_memory,
 (forall state active active_memory,step_thread iw cfg context final state<>Returned (active,active_memory)) ->
 thread_execution iw cfg context control memory final final_memory ->
 thread_execution iw cfg context control memory next next_memory -> next<>final ->
 exists active active_memory,step_thread iw cfg context next next_memory=Returned (active,active_memory).
Proof.
 intros iw cfg context control memory next next_memory final final_memory Terminal Total Prefix Different.
 pose proof (terminal_thread_execution_prefix_complete _ _ _ _ _ _ _ _ _ Terminal Total Prefix) as Tail.
 inversion Tail;subst;[contradiction|eauto].
Qed.

Theorem barrier_control_ordinary_terminal : forall iw cfg context expected types operation operands following env continuation memory next final,
 step_thread iw cfg context
 (ThreadRunning expected types (RegionDo (BarrierInstruction operation operands) following) env continuation) memory<>
 Returned (next,final).
Proof.
 intros iw cfg context expected types operation operands following env continuation memory next final.
 unfold step_thread.
 destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;
 cbn[bind_execution];try discriminate.
 unfold eval_instruction_in_context;rewrite Context;discriminate.
Qed.
