(** Closed exact rewrite laws transport complete phase admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep ThreadRank Interleaving Barrier Trace Progress CollectiveRank
 OperationalFork OperationalConfluence PhaseAdmission.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax rewrite.PureRewriteThread rewrite.PureRewriteCollective.
Import ListNotations.
Section Admission.
Variable rule:pure_rewrite.
Theorem pure_reachable:forall initial state,reachable_collective(pure_state rule initial)state->
 exists original,reachable_collective initial original /\state=pure_state rule original.
Proof.
 intros initial state Reach;induction Reach as[|state next action events Reach[original[Old Equal]]Step].
 - exists initial;split;[constructor|reflexivity].
 - subst state;rewrite pure_traced_action in Step.
   destruct(traced_action action original)as[[after recorded]|r| |r|r]eqn:Original;cbn[pure_outcome bind_execution]in Step;try discriminate.
   inversion Step;subst;exists after;split;[econstructor;eassumption|reflexivity].
Qed.
Theorem pure_trace_original:forall schedule initial final events,
 run_trace schedule(pure_state rule initial)=Returned(final,events)->
 exists original,run_trace schedule initial=Returned(original,events)/\final=pure_state rule original.
Proof.
 intros;rewrite pure_run_trace in H;destruct(run_trace schedule initial)as[[original recorded]|r| |r|r]eqn:Run;
 cbn[pure_outcome bind_execution]in H;try discriminate;inversion H;subst;exists original;auto.
Qed.
Lemma pure_collective_finished:forall state,collective_finished(pure_state rule state)<->collective_finished state.
Proof.
 intros;unfold collective_finished;cbn[collective_threads pure_state];rewrite Forall_map,!Forall_forall;split;intros All thread Member.
 - specialize(All thread Member);destruct All as[Finished Wait];split.
   + apply(pure_finished rule);exact Finished.
   + change(option_map(pure_wait rule)(collective_wait thread)=None)in Wait;destruct(collective_wait thread);cbn in Wait;congruence.
 - specialize(All thread Member);destruct All as[Finished Wait];split.
   + change(pure_control rule(thread_state(collective_thread thread))=ThreadFinished);rewrite Finished;reflexivity.
   + change(option_map(pure_wait rule)(collective_wait thread)=None);rewrite Wait;reflexivity.
Qed.
Lemma pure_collective_positive:forall state,collective_positive state->collective_positive(pure_state rule state).
Proof.
 intros state Positive;unfold collective_positive in *;cbn[collective_threads pure_state];apply Forall_map.
 eapply Forall_impl;[|exact Positive];intros thread Thread;unfold barrier_thread_positive in *;
 change(match option_map(pure_wait rule)(collective_wait thread)with
 |Some wait=>control_positive(wait_resume wait)|None=>control_positive(pure_control rule(thread_state(collective_thread thread)))end).
 destruct(collective_wait thread);cbn in *;apply(pure_control_positive rule);exact Thread.
Qed.
Lemma pure_collective_valid:forall state,collective_valid state->collective_valid(pure_state rule state).
Proof.
 intros;apply(collective_contexts_preserve_valid state(pure_state rule state)H);try reflexivity.
 cbn[collective_threads pure_state];rewrite map_map;reflexivity.
Qed.
Lemma pure_collective_local_safety:forall state,collective_local_safety state->collective_local_safety(pure_state rule state).
Proof.
 intros state Safe index thread Member Wait Active.
 cbn[collective_threads pure_state]in Member;rewrite nth_error_map in Member.
 destruct(nth_error(collective_threads state)index)as[original|]eqn:Old;[|discriminate];inversion Member;subst thread.
 assert(NotWaiting:collective_wait original=None).
 { change(option_map(pure_wait rule)(collective_wait original)=None)in Wait;destruct(collective_wait original);cbn in Wait;congruence. }
 assert(NotFinished:thread_state(collective_thread original)<>ThreadFinished).
 { intros Finished;apply Active;change(pure_control rule(thread_state(collective_thread original))=ThreadFinished);rewrite Finished;reflexivity. }
 destruct(Safe _ _ Old NotWaiting NotFinished)as[next[memory Step]].
 exists(pure_thread rule next),memory;cbn[collective_settings collective_capabilities collective_memory pure_state];rewrite pure_step_collective_thread,Step;reflexivity.
Qed.
Lemma pure_collective_uniform:forall state,collective_uniform state->collective_uniform(pure_state rule state).
Proof.
 intros state Uniform thread wait Member Wait peer Peer.
 cbn[collective_threads pure_state]in Member;apply in_map_iff in Member as[original[Equal Member]];subst thread.
 change(option_map(pure_wait rule)(collective_wait original)=Some wait)in Wait.
 destruct(collective_wait original)as[old_wait|]eqn:Waiting;[|discriminate];inversion Wait;subst wait.
 cbn[collective_threads pure_state]in Peer;rewrite pure_block,pure_block_participants in Peer.
 apply in_map_iff in Peer as[old_peer[Equal Peer]];subst peer.
 destruct(Uniform _ _ Member Waiting _ Peer)as[Matches|[NotWaiting NotFinished]].
 - left;change(waiting_matches(wait_occurrence old_wait)(pure_thread rule old_peer)=true);rewrite pure_waiting_matches;exact Matches.
 - right;split.
   + change(option_map(pure_wait rule)(collective_wait old_peer)=None);rewrite NotWaiting;reflexivity.
   + change(pure_control rule(thread_state(collective_thread old_peer))<>ThreadFinished);rewrite pure_finished;exact NotFinished.
Qed.
Lemma pure_frontier:forall state,frontier_nonconflicting state->frontier_nonconflicting(pure_state rule state).
Proof.
 intros state Frontier first second left right first_events second_events Different First Second.
 rewrite pure_traced_action in First,Second.
 destruct(traced_action(AdvanceThread first)state)as[[old_left left_events]|r| |r|r]eqn:Left;
 cbn[pure_outcome bind_execution]in First;try discriminate;inversion First;subst.
 destruct(traced_action(AdvanceThread second)state)as[[old_right right_events]|r| |r|r]eqn:Right;
 cbn[pure_outcome bind_execution]in Second;try discriminate;inversion Second;subst.
 eapply Frontier;eassumption.
Qed.
Lemma pure_state_layouts:forall state,state_layouts_valid state->state_layouts_valid(pure_state rule state).
Proof.
 intros state Layouts;unfold state_layouts_valid in *;cbn[collective_threads pure_state];apply Forall_map.
 eapply Forall_impl;[|exact Layouts];intros thread Layout;unfold thread_layouts_valid in *;
 change(match pure_control rule(thread_state(collective_thread thread))with
 |ThreadRunning _ _ _ env _=>forall id descriptor,env id=Some(RuntimeBinding.MemrefBinding descriptor)->descriptor_injective descriptor
 |ThreadFinished=>True end);destruct(thread_state(collective_thread thread));exact Layout.
Qed.
Definition pure_operational_certificate initial(certificate:operational_source_certificate initial):
 operational_source_certificate(pure_state rule initial).
Proof.
 refine{|source_positive:=pure_collective_positive initial(source_positive _ certificate);
 source_valid:=pure_collective_valid initial(source_valid _ certificate);
 source_local_safety:=_;source_uniform:=_;source_independent_frontier:=_|}.
 - intros state Reach;destruct(pure_reachable _ _ Reach)as[original[Old Equal]];subst state;apply pure_collective_local_safety;exact(source_local_safety _ certificate _ Old).
 - intros state Reach;destruct(pure_reachable _ _ Reach)as[original[Old Equal]];subst state;apply pure_collective_uniform;exact(source_uniform _ certificate _ Old).
 - intros state Reach;destruct(pure_reachable _ _ Reach)as[original[Old Equal]];subst state;apply pure_frontier;exact(source_independent_frontier _ certificate _ Old).
Defined.
Definition pure_phase_certificate initial(certificate:phase_source_certificate initial):
 phase_source_certificate(pure_state rule initial).
Proof.
 refine{|phase_operational:=pure_operational_certificate initial(phase_operational _ certificate);
 phase_source_layouts:=_;phase_source_order:=_|}.
 - intros state Reach;destruct(pure_reachable _ _ Reach)as[original[Old Equal]];subst state;apply pure_state_layouts;exact(phase_source_layouts _ certificate _ Old).
 - intros schedule final events Run;destruct(pure_trace_original _ _ _ _ Run)as[original[Old Equal]];exact(phase_source_order _ certificate _ _ _ Old).
Defined.
End Admission.
