(** Complete source admission supplies both steps of every scheduling window. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
 OperationalFork OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlyScheduling memory.LoadScheduling scheduling.ScheduledControl scheduling.ScheduledThread collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Lemma scheduled_nonwaiting_eta:forall thread,collective_wait thread=None->
 thread=nonwaiting_thread(thread_context(collective_thread thread))(collective_generation thread)(thread_state(collective_thread thread)).
Proof. intros[[context control]generation wait]Wait;cbn in Wait;subst wait;reflexivity. Qed.
Lemma scheduled_collective_bound:forall settings capabilities thread memory next final,
 step_collective_thread settings capabilities thread memory=Returned(next,final)->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread thread))=Returned tt.
Proof.
 intros;unfold step_collective_thread in H;destruct(check_bound_launch_context _ _ _)as[[]|r| |r|r]eqn:Bound;try discriminate;reflexivity.
Qed.
Lemma scheduled_ordinary_origin:forall settings capabilities thread memory next final,
 collective_wait thread=None->ordinary_control_headb(thread_state(collective_thread thread))=true->
 step_collective_thread settings capabilities thread memory=Returned(next,final)->
 exists control,step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)(thread_context(collective_thread thread)))(thread_state(collective_thread thread))memory=Returned(control,final)/\
 next=nonwaiting_thread(thread_context(collective_thread thread))(collective_generation thread)control.
Proof.
 intros settings capabilities thread memory next final Wait Head Step.
 pose proof(scheduled_collective_bound _ _ _ _ _ _ Step)as Bound.
 rewrite(scheduled_nonwaiting_eta _ Wait)in Step.
 rewrite(ordinary_nonwaiting_collective_step _ _ _ _ _ _ Bound Head)in Step.
 destruct(step_thread _ _ _ _ _)as[[control stored]|r| |r|r]eqn:Actual;cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
 exists control;split;reflexivity.
Qed.
Lemma scheduled_pure_ordinary:forall expected types instruction following env rest,
 pure_prefix_instruction instruction=true->ordinary_control_headb(ThreadRunning expected types(RegionDo instruction following)env rest)=true.
Proof. intros;destruct instruction;cbn[pure_prefix_instruction]in H;try discriminate;reflexivity. Qed.
Lemma scheduled_readonly_ordinary:forall expected types instruction following env rest,
 (exists id operands,readonly_signature instruction=Some(id,operands))->
 ordinary_control_headb(ThreadRunning expected types(RegionDo instruction following)env rest)=true.
Proof. intros expected types instruction following env rest[id[operands Signature]];destruct instruction;cbn[readonly_signature]in Signature;try discriminate;reflexivity. Qed.
Theorem scheduled_admitted_window_enabled:forall initial(certificate:operational_source_certificate initial)state index thread,
 reachable_collective initial state->nth_error(collective_threads state)index=Some thread->collective_wait thread=None->
 scheduled_window_enabled(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
 (PhysicalContext(settings_limits(collective_settings state))(thread_context(collective_thread thread)))
 (thread_state(collective_thread thread))(collective_memory state).
Proof.
 intros initial certificate state index[[context control]generation wait]Reach Selected Wait;cbn[collective_wait]in Wait;subst wait.
 destruct control as[expected types[kind ids|first following]env rest|];try exact I.
 destruct following as[kind ids|second following];[exact I|].
 intros Check;pose proof(proj1(andb_true_iff _ _)Check)as[Pure Independent].
 pose proof(readonly_independence_primitives _ _ Independent)as[FirstPrimitive SecondPrimitive].
 pose proof(source_local_safety _ certificate _ Reach index _ Selected eq_refl ltac:(discriminate))as[advanced[stored Advance]].
 pose proof(scheduled_collective_bound _ _ _ _ _ _ Advance)as Bound.
 destruct(scheduled_ordinary_origin(collective_settings state)(collective_capabilities state)
 (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo first(RegionDo second following))env rest))
 (collective_memory state)advanced stored eq_refl(scheduled_pure_ordinary expected types first(RegionDo second following)env rest Pure)Advance)
 as[after[FirstStep AfterThread]].
 cbn[nonwaiting_thread collective_thread thread_context thread_state collective_generation]in FirstStep,AfterThread,Bound.
 assert(Context:check_execution_context(launch_index_width(settings_limits(collective_settings state)))
  (PhysicalContext(settings_limits(collective_settings state))context)=Returned tt).
 { unfold step_thread in FirstStep;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Checked;try discriminate;reflexivity. }
 rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner FirstPrimitive Context)in FirstStep.
 destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[middle first_memory]|r| |r|r]eqn:FirstEval;
 cbn[bind_execution]in FirstStep;try discriminate;inversion FirstStep;subst after first_memory.
 pose proof(readonly_instruction_memory _ _ _ _ _ first _ _ _ _ ltac:(destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity)FirstEval)as Memory.
 subst stored;subst advanced.
 assert(FirstEvent:collective_access(collective_settings state)
  (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo first(RegionDo second following))env rest))(collective_memory state)=Returned None).
 { unfold collective_access;cbn[nonwaiting_thread collective_thread thread_state thread_context];destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity. }
 pose proof(traced_advance_construct index state _ _ _ _ Selected Advance FirstEvent)as FirstTrace.
 set(next_state:=nonwaiting_update state index context generation(ThreadRunning expected types(RegionDo second following)middle rest)(collective_memory state))in *.
 assert(NextReach:reachable_collective initial next_state)by(econstructor;[exact Reach|exact FirstTrace]).
 assert(NextSelected:nth_error(collective_threads next_state)index=Some(nonwaiting_thread context generation(ThreadRunning expected types(RegionDo second following)middle rest))).
 { unfold next_state,nonwaiting_update;cbn[collective_threads with_collective];eapply replace_collective_lookup;exact Selected. }
 destruct(source_local_safety _ certificate _ NextReach index _ NextSelected eq_refl ltac:(discriminate))as[finished[final SecondAdvance]].
 assert(SecondOrdinary:ordinary_control_headb(ThreadRunning expected types(RegionDo second following)middle rest)=true).
 { apply scheduled_readonly_ordinary;unfold readonly_independence_check in Independent;destruct(readonly_signature first);[destruct p|discriminate].
   destruct(readonly_signature second)as[[id operands]|]eqn:Signature;[exists id,operands;reflexivity|discriminate]. }
 destruct(scheduled_ordinary_origin(collective_settings next_state)(collective_capabilities next_state)
 (nonwaiting_thread context generation(ThreadRunning expected types(RegionDo second following)middle rest))
 (collective_memory next_state)finished final eq_refl SecondOrdinary SecondAdvance)as[complete[SecondStep CompleteThread]].
 cbn[nonwaiting_thread collective_thread thread_context thread_state]in SecondStep.
 change(step_thread(launch_index_width(settings_limits(collective_settings state)))(settings_memory(collective_settings state))
  (PhysicalContext(settings_limits(collective_settings state))context)
  (ThreadRunning expected types(RegionDo second following)middle rest)(collective_memory state)=Returned(complete,final))in SecondStep.
 rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner SecondPrimitive Context)in SecondStep.
 destruct(eval_instruction_in_context(launch_index_width(settings_limits(collective_settings state)))
  (settings_memory(collective_settings state))(PhysicalContext(settings_limits(collective_settings state))context)
  0 no_nested_runner second middle(collective_memory state))as[[local second_memory]|r| |r|r]eqn:SecondEval;
 cbn[bind_execution]in SecondStep;try discriminate;inversion SecondStep;subst complete second_memory.
 assert(Readonly:readonly_instruction second=true).
 { unfold readonly_independence_check in Independent;destruct(readonly_signature first)as[[id operands]|];[|discriminate].
   destruct second;cbn[readonly_signature]in Independent;try discriminate;reflexivity. }
 pose proof(readonly_instruction_memory _ _ _ _ _ _ _ _ _ _ Readonly SecondEval)as Memory;subst final.
 exists middle,local;split;[reflexivity|exact SecondEval].
Qed.
