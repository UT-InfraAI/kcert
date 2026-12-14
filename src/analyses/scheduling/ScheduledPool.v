(** Scheduling correspondence preserves physical owners and barrier observations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ThreadStep ThreadRank LaunchContext Interleaving Barrier Trace Progress CollectiveRank PhaseAdmission OperationalFork.
From Kcert.Analyses Require Import scheduling.ScheduledControl scheduling.ScheduledThread.
Import ListNotations.
Record scheduled_thread settings(first second:barrier_thread):Prop:={
 scheduled_context:thread_context(collective_thread first)=thread_context(collective_thread second);
 scheduled_generation:collective_generation first=collective_generation second;
 scheduled_active:scheduled_controls(launch_index_width(settings_limits settings))
  (PhysicalContext(settings_limits settings)(thread_context(collective_thread first)))
  (thread_state(collective_thread first))(thread_state(collective_thread second));
 scheduled_wait:match collective_wait first,collective_wait second with
 |None,None=>True|Some old,Some changed=>wait_occurrence old=wait_occurrence changed/\
  scheduled_controls(launch_index_width(settings_limits settings))
   (PhysicalContext(settings_limits settings)(thread_context(collective_thread first)))(wait_resume old)(wait_resume changed)
 |_,_=>False end}.
Definition scheduled_pool settings:=Forall2(scheduled_thread settings).
Record scheduled_state(first second:barrier_state):Prop:={
 scheduled_settings:collective_settings first=collective_settings second;
 scheduled_capabilities:collective_capabilities first=collective_capabilities second;
 scheduled_memory:collective_memory first=collective_memory second;
 scheduled_publications:collective_publications first=collective_publications second;
 scheduled_threads:scheduled_pool(collective_settings first)(collective_threads first)(collective_threads second)}.
Lemma scheduled_pool_nth_right:forall settings first second index changed,
 scheduled_pool settings first second->nth_error second index=Some changed->
 exists original,nth_error first index=Some original/\scheduled_thread settings original changed.
Proof.
 intros settings first second index changed Pool;revert index changed;induction Pool;intros[|index]changed Member;cbn in Member;try discriminate.
 - inversion Member;subst;exists x;auto.
 - destruct(IHPool _ _ Member)as[original[Old Related]];exists original;auto.
Qed.
Lemma scheduled_pool_member_right:forall settings first second changed,
 scheduled_pool settings first second->In changed second->exists original,In original first/\scheduled_thread settings original changed.
Proof.
 intros settings first second changed Pool Member;apply In_nth_error in Member as[index Member].
 destruct(scheduled_pool_nth_right _ _ _ _ _ Pool Member)as[original[Old Related]];exists original;split;[eapply nth_error_In;exact Old|exact Related].
Qed.
Lemma scheduled_pool_replace:forall settings first second index old changed,
 scheduled_pool settings first second->scheduled_thread settings old changed->
 scheduled_pool settings(replace_collective index old first)(replace_collective index changed second).
Proof.
 intros settings first second index old changed Pool;revert index;induction Pool;intros[|index]Next;cbn.
 - constructor.
 - constructor.
 - constructor;[exact Next|exact Pool].
 - constructor;[exact H|apply IHPool;exact Next].
Qed.
Lemma scheduled_thread_nonwaiting:forall settings first second,
 scheduled_thread settings first second->(collective_wait first=None<->collective_wait second=None).
Proof. intros settings first second[Context Generation Active Wait];destruct(collective_wait first), (collective_wait second);cbn in Wait;try contradiction;split;congruence. Qed.
Lemma scheduled_thread_block:forall settings first second,
 scheduled_thread settings first second->block_of_thread first=block_of_thread second.
Proof. intros settings first second Related;unfold block_of_thread;rewrite(scheduled_context _ _ _ Related);reflexivity. Qed.
Lemma scheduled_pool_owners:forall settings first second,
 scheduled_pool settings first second->collective_owners first=collective_owners second.
Proof.
 intros settings first second Pool;induction Pool;[reflexivity|].
 cbn[collective_owners pool_owners map];rewrite(scheduled_context _ _ _ H);f_equal;exact IHPool.
Qed.
Lemma scheduled_pool_contexts:forall settings first second,
 scheduled_pool settings first second->map(fun thread=>thread_context(collective_thread thread))first=
 map(fun thread=>thread_context(collective_thread thread))second.
Proof. intros settings first second Pool;induction Pool;cbn;[reflexivity|rewrite(scheduled_context _ _ _ H),IHPool;reflexivity]. Qed.
Lemma scheduled_pool_filter:forall settings block first second,
 scheduled_pool settings first second->scheduled_pool settings(block_participants block first)(block_participants block second).
Proof.
 intros settings block first second Pool;induction Pool;[constructor|].
 unfold block_participants in *;cbn[filter];rewrite(scheduled_thread_block _ _ _ H);destruct(N.eqb _ _);[constructor;assumption|exact IHPool].
Qed.
Lemma scheduled_waiting_matches:forall settings first second occurrence,
 scheduled_thread settings first second->waiting_matches occurrence first=waiting_matches occurrence second.
Proof.
 intros settings first second occurrence[Context Generation Active Wait];unfold waiting_matches.
 destruct(collective_wait first)as[old|],(collective_wait second)as[changed|];cbn in Wait;try contradiction;[|reflexivity].
 destruct Wait as[Occurrence _];rewrite Occurrence,Generation;reflexivity.
Qed.
Lemma scheduled_collective_finished:forall first second,
 scheduled_state first second->(collective_finished first<->collective_finished second).
Proof.
 intros first second Related;destruct Related as[Settings Capabilities Memory Publications Pool].
 unfold collective_finished;revert Pool;generalize(collective_threads first)(collective_threads second);intros originals changed Pool.
 induction Pool;[split;constructor|];rewrite !Forall_cons_iff;split;intros[[Finished Wait]Rest];split.
 - split;[apply(proj1(scheduled_controls_finished _ _ _ _(scheduled_active _ _ _ H)));exact Finished|apply(scheduled_thread_nonwaiting _ _ _ H);exact Wait].
 - apply IHPool;exact Rest.
 - split;[apply(proj2(scheduled_controls_finished _ _ _ _(scheduled_active _ _ _ H)));exact Finished|apply(scheduled_thread_nonwaiting _ _ _ H);exact Wait].
 - apply IHPool;exact Rest.
Qed.
Lemma scheduled_collective_positive:forall first second,
 scheduled_state first second->collective_positive first->collective_positive second.
Proof.
 intros first second Related Positive;destruct Related as[Settings Capabilities Memory Publications Pool].
 unfold collective_positive in *;revert Positive;induction Pool;intros Positive;[constructor|inversion Positive;subst;constructor;[|auto]].
 destruct H as[Context Generation Active Wait];unfold barrier_thread_positive in *.
 destruct(collective_wait x)as[old|],(collective_wait y)as[changed|];cbn in Wait;try contradiction.
 - destruct Wait as[Occurrence Resumes];eapply scheduled_controls_positive;[exact Resumes|eassumption].
 - eapply scheduled_controls_positive;[exact Active|eassumption].
Qed.
Lemma scheduled_collective_valid:forall first second,
 scheduled_state first second->collective_valid first->collective_valid second.
Proof.
 intros first second Related Valid;apply(collective_contexts_preserve_valid first second Valid).
 - symmetry;exact(scheduled_settings _ _ Related).
 - symmetry;exact(scheduled_capabilities _ _ Related).
 - symmetry;exact(scheduled_pool_contexts _ _ _(scheduled_threads _ _ Related)).
Qed.
Lemma scheduled_state_layouts:forall first second,
 scheduled_state first second->state_layouts_valid first->state_layouts_valid second.
Proof.
 intros first second Related Layouts;destruct Related as[Settings Capabilities Memory Publications Pool].
 unfold state_layouts_valid in *;revert Layouts;induction Pool;intros Layouts;[constructor|inversion Layouts;subst;constructor;[|auto]].
 eapply scheduled_controls_layouts;[exact(scheduled_active _ _ _ H)|eassumption].
Qed.
Lemma scheduled_collective_uniform:forall first second,
 scheduled_state first second->collective_uniform first->collective_uniform second.
Proof.
 intros first second Related Uniform thread wait Member Waiting peer Peer.
 destruct Related as[Settings Capabilities Memory Publications Pool].
 destruct(scheduled_pool_member_right _ _ _ _ Pool Member)as[original[Original Thread]].
 pose proof(scheduled_wait _ _ _ Thread)as Wait;rewrite Waiting in Wait.
 destruct(collective_wait original)as[old|]eqn:Old;[|contradiction];destruct Wait as[Occurrence Resumes].
 rewrite <-(scheduled_thread_block _ _ _ Thread)in Peer.
 destruct(scheduled_pool_member_right _ _ _ _(scheduled_pool_filter _ _ _ _ Pool)Peer)as[old_peer[OldPeer PeerRelated]].
 destruct(Uniform _ _ Original Old _ OldPeer)as[Matches|[NotWaiting NotFinished]].
 - left;rewrite <-(scheduled_waiting_matches _ _ _ _ PeerRelated),<-Occurrence;exact Matches.
 - right;split;[apply(scheduled_thread_nonwaiting _ _ _ PeerRelated);exact NotWaiting|].
   intros Finished;apply NotFinished;apply(proj2(scheduled_controls_finished _ _ _ _(scheduled_active _ _ _ PeerRelated)));exact Finished.
Qed.
Lemma scheduled_release_thread:forall settings block first second,
 scheduled_thread settings first second->scheduled_thread settings(release_thread block first)(release_thread block second).
Proof.
 intros settings block first second Related;unfold release_thread;rewrite(scheduled_thread_block _ _ _ Related).
 destruct(N.eqb _ _);[|exact Related].
 destruct Related as[Context Generation Active Wait];destruct(collective_wait first)as[old|]eqn:FirstWait;destruct(collective_wait second)as[changed|]eqn:SecondWait;cbn in Wait;try contradiction.
 - destruct Wait as[Occurrence Resumes];constructor;cbn;try assumption;[rewrite Generation;reflexivity|exact I].
 - constructor;try assumption;rewrite FirstWait,SecondWait;exact I.
Qed.
