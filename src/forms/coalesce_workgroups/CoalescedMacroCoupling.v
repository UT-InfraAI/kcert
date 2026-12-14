(** Generic pending-prefix coupling for every interleaving of pure address macros. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import prefix.PurePrefix coalesce.CoalescedIRRewrite coalesce.CoalescedMacroProgress coalesce.CoalescedMacroFrame coalesce.CoalescedEnvironmentRelation coalesce.CoalescedObservationBindings coalesce.CoalescedFreshness readonly.ReadonlyPrefixReadSetTransport execution.StructuredControlFrame base.BoundedEnvironment.
Import ListNotations.
Section Coupling.
Variable groups:BinNums.Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Definition coalesced_pending_macro iw context fresh instructions following first second expected types rest control:=
 environments fresh first second /\coalesced_macro_history iw context instructions following second expected types rest control.
Theorem coalesced_pending_macro_initial:forall iw context fresh instructions following first second expected types rest,
 environments fresh first second->forallb pure_prefix_instruction instructions=true->
 coalesced_pending_macro iw context fresh instructions following first second expected types rest
 (ThreadRunning expected types(coalesced_ir_instructions instructions following)second rest).
Proof. intros;split;[assumption|apply coalesced_macro_history_initial;assumption]. Qed.
Theorem coalesced_pending_macro_step:forall iw cfg context fresh instructions following first second expected types rest control memory active final,
 check_execution_context iw context=Returned tt->
 coalesced_pending_macro iw context fresh instructions following first second expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->
 step_thread iw cfg context control memory=Returned(active,final)->final=memory /\
 coalesced_pending_macro iw context fresh instructions following first second expected types rest active.
Proof.
 intros iw cfg context fresh instructions following first second expected types rest control memory active final Context[Related History]Inside Step.
 destruct(coalesced_macro_history_step _ _ _ _ _ _ _ _ _ _ _ _ _ Context History Inside Step)as[Memory Next];split;[exact Memory|split;assumption].
Qed.
Theorem coalesced_pending_macro_progress:forall iw cfg context fresh instructions following first second expected types rest control memory final,
 check_execution_context iw context=Returned tt->eval_pure_prefix iw context instructions second=Returned final->
 coalesced_pending_macro iw context fresh instructions following first second expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->exists active,
 step_thread iw cfg context control memory=Returned(active,memory) /\
 coalesced_pending_macro iw context fresh instructions following first second expected types rest active.
Proof.
 intros iw cfg context fresh instructions following first second expected types rest control memory final Context Complete[Related History]Inside.
 destruct(coalesced_macro_history_progress iw cfg context instructions following second expected types rest control memory final Context Complete History Inside)as[active[Step Next]];
 exists active;split;[exact Step|split;assumption].
Qed.
Theorem coalesced_pending_macro_boundary:forall iw context fresh next instructions following first second expected types rest env,
 coalesced_pending_macro iw context fresh instructions following first second expected types rest(ThreadRunning expected types following env rest)->
 (fresh<=next)%nat->BoundedEnvironment.identities_below setup roots->
 forallb pure_prefix_instruction instructions=true->forallb(PurePrefixCorrespondence.fresh_pure_instructionb fresh)instructions=true->
 BoundedBindingDomain.environment_absent_above next env->environments next first env.
Proof.
 intros iw context fresh next instructions following first second expected types rest env[Related History]Later Roots Pure Fresh Scope.
 eapply coalesced_environment_pure_prefix;[exact Related|exact Later|exact Roots|exact Pure|exact Fresh| |exact Scope].
 eapply coalesced_macro_history_boundary;exact History.
Qed.
Theorem coalesced_pending_macro_observations:forall iw context fresh instructions following first second expected types rest region env,
 coalesced_pending_macro iw context fresh instructions following first second expected types rest(ThreadRunning expected types region env rest)->
 forallb(PurePrefixCorrespondence.fresh_pure_instructionb fresh)instructions=true->
 environments_agree_on(coalesced_observation_ids roots setup)first env.
Proof.
 intros iw context fresh instructions following first second expected types rest region env[Related History]Fresh id Member.
 rewrite(cer_observations _ _ _ _ _ _ _ _ _ Related id Member).
 eapply coalesced_macro_original_observations;[exact Fresh| |exact History|exact Member].
 intros other Present;apply coalesced_observation_ids_spec in Present;pose proof(cer_setup_below _ _ _ _ _ _ _ _ _ Related);lia.
Qed.
Theorem coalesced_pending_macro_silent:forall iw cfg context fresh instructions following first second expected types rest control memory,
 coalesced_pending_macro iw context fresh instructions following first second expected types rest control->
 (forall env,control<>ThreadRunning expected types following env rest)->thread_access iw cfg context control memory=Returned None.
Proof. intros;destruct H as[Related History];eapply coalesced_macro_history_silent;eassumption. Qed.
Theorem coalesced_pending_macro_exact_boundary:forall iw context fresh instructions following first second expected types rest env after,
 coalesced_pending_macro iw context fresh instructions following first second expected types rest(ThreadRunning expected types following env rest)->
 eval_pure_prefix iw context instructions second=Returned after->env=after.
Proof.
 intros iw context fresh instructions following first second expected types rest env after[Related History]Execute.
 pose proof(coalesced_macro_history_boundary _ _ _ _ _ _ _ _ _ History)as Exact;congruence.
Qed.
Theorem coalesced_pending_macro_below_frame:forall iw context fresh instructions following first second expected types rest region env id,
 coalesced_pending_macro iw context fresh instructions following first second expected types rest(ThreadRunning expected types region env rest)->
 forallb(PurePrefixCorrespondence.fresh_pure_instructionb fresh)instructions=true->(id<fresh)%nat->second id=env id.
Proof.
 intros iw context fresh instructions following first second expected types rest region env id[Related History]Fresh Below.
 eapply coalesced_macro_original_observations with(observations:=[id]);[exact Fresh| |exact History|now left].
 intros other[Same|Absent];[now subst other|contradiction].
Qed.
End Coupling.
