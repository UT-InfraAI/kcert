(** Exact scoped execution keeps actual publication events.
    Generated controller edges have no memory observations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail prefix.InferredPrefixCursor scheduling.ThreadFragmentContext collective.FragmentInternalProgress scheduling.SilentThreadPath scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedThread.
Import ListNotations.

Theorem observed_path_append:forall iw cfg context first memory middle state before,
 observed_thread_path iw cfg context first memory middle state before->forall final last after,
 observed_thread_path iw cfg context middle state final last after->
 observed_thread_path iw cfg context first memory final last(before++after).
Proof.
 intros iw cfg context first memory middle state before Path;induction Path;intros terminal finish_memory suffix_events Tail;[exact Tail|].
 destruct observation as[event|];cbn[app].
 - eapply ObservedThreadStep with(observation:=Some event)(events:=events++suffix_events);[exact H|exact H0|apply IHPath;exact Tail].
 - eapply ObservedThreadStep with(observation:=None)(events:=events++suffix_events);[exact H|exact H0|apply IHPath;exact Tail].
Qed.
Theorem silent_path_observed:forall iw cfg context first count final,
 silent_thread_path iw cfg context first count final->forall memory,
 observed_thread_path iw cfg context first memory final memory[].
Proof.
 intros iw cfg context first count final Path;induction Path;intro memory;[constructor|].
 eapply ObservedThreadStep with(observation:=None)(events:=[]);
 [exact(proj1(H memory))|exact(proj2(H memory))|apply IHPath].
Qed.
Theorem observed_path_fragment:forall iw cfg context first memory final last events,
 observed_thread_path iw cfg context first memory final last events->final<>ThreadFinished->forall frame,
 observed_thread_path iw cfg context(fragment_control frame first)memory(fragment_control frame final)last events.
Proof.
 intros iw cfg context first memory final last events Path;induction Path;intros Unfinished frame;[constructor|].
 assert(Internal:fragment_internalb control=true).
 { destruct(fragment_internalb control)eqn:Internal;[reflexivity|].
   pose proof(noninternal_step_finishes _ _ _ _ _ _ _ Internal H)as Finished;subst next.
   destruct(observed_finished_path _ _ _ _ _ _ _ Path)as[Empty[Equal Same]];contradiction. }
 eapply ObservedThreadStep with(observation:=observation)(events:=events).
 - rewrite(fragment_step _ _ _ _ _ _ Internal),H;reflexivity.
 - rewrite(fragment_access _ _ _ _ _ _ Internal);exact H0.
 - apply IHPath;exact Unfinished.
Qed.
Lemma event_with_recorded_owner:forall event,event_with_owner(event_owner event)event=event.
Proof. intros[];reflexivity. Qed.
Lemma current_owner_observation:forall iw cfg context control memory observation,
 thread_access iw cfg context control memory=Returned observation->
 option_map(event_with_owner(execution_access_context context))observation=observation.
Proof.
 intros iw cfg context control memory[event|]Access;[|reflexivity].
 pose proof(proj2(thread_access_valid _ _ _ _ _ _ Access))as Owner.
 cbn[option_map];rewrite<-Owner,event_with_recorded_owner;reflexivity.
Qed.
Theorem scoped_observed_path_transport:forall bound observations iw cfg context first memory final last events,
 observed_thread_path iw cfg context first memory final last events->check_execution_context iw context=Returned tt->
 forall second,memory_nonprivate_domains memory->workgroup_scoped_controls bound observations first second->
 exists after,observed_thread_path iw cfg context second memory after last events/\
 workgroup_scoped_controls bound observations final after/\memory_nonprivate_domains last.
Proof.
 intros bound observations iw cfg context first memory final last events Path Context;induction Path;intros second Domains Related.
 - exists second;split;[constructor|split;assumption].
 - destruct(workgroup_scoped_step bound observations iw cfg context context control second memory next after
    Context Context eq_refl Domains Related H)as[mapped[Step[Next Safe]]].
   pose proof(workgroup_scoped_access bound observations iw cfg context context control second memory observation
    Domains eq_refl Related H0)as Access.
   rewrite(current_owner_observation _ _ _ _ _ _ H0)in Access.
   destruct(IHPath mapped Safe Next)as[terminal[Run[Last Final]]].
   exists terminal;split;[eapply ObservedThreadStep with(observation:=observation)(events:=events);[exact Step|exact Access|exact Run]|split;assumption].
Qed.

From Kcert.Analyses Require Import execution.RootControlProperty.
Definition scoped_void_root_property kind expected(types:list runtime_type)body:Prop:=
 expected=kind/\types=[]/\fragment_void_rootb kind body=true.
Lemma scoped_void_root_closed:forall kind,root_property_tail_closed(scoped_void_root_property kind).
Proof. intros kind expected types instruction following[Exit[Types Void]];split;[exact Exit|split;assumption]. Qed.
Lemma scoped_void_root_boundary:forall kind control,
 root_control_property(scoped_void_root_property kind)control->control<>ThreadFinished->fragment_internalb control=false->
 exists env,control=ThreadRunning kind[](RegionEnd kind[])env FinishThread.
Proof.
 intros kind[expected types body env rest|]Root Live Boundary;[|contradiction].
 destruct rest;destruct body as[actual ids|instruction following];cbn[fragment_internalb]in Boundary;try discriminate.
 destruct Root as[Exit[Types Void]];subst expected types;destruct ids;[|discriminate].
 destruct actual,kind;cbn[fragment_void_rootb exit_eqb]in Void;discriminate||exists env;reflexivity.
Qed.
Theorem observed_void_completion_cut:forall kind iw cfg context control memory final events,
 observed_thread_path iw cfg context control memory ThreadFinished final events->
 root_control_property(scoped_void_root_property kind)control->control<>ThreadFinished->
 exists local,observed_thread_path iw cfg context control memory(ThreadRunning kind[](RegionEnd kind[])local FinishThread)final events.
Proof.
 intros kind iw cfg context control memory final events Path;remember ThreadFinished as terminal eqn:End.
 induction Path;intros Root Live.
 - subst control;contradiction.
 - assert(CurrentLive:control<>ThreadFinished)by(rewrite<-End;exact Live).
   destruct next as[expected types body env rest|].
   + destruct(IHPath End ltac:(eapply root_control_property_step;[apply scoped_void_root_closed|exact Root|exact H])ltac:(rewrite End;discriminate))as[local Tail].
     exists local;eapply ObservedThreadStep with(observation:=observation)(events:=events);[exact H|exact H0|exact Tail].
   + destruct(observed_finished_path _ _ _ _ _ _ _ Path)as[Empty[Finished Same]];subst events last.
     assert(Boundary:fragment_internalb control=false).
     { destruct(fragment_internalb control)eqn:Internal;[|reflexivity].
       exfalso;eapply fragment_internal_step_unfinished;[exact Internal|exact H|reflexivity]. }
     destruct(scoped_void_root_boundary _ _ Root CurrentLive Boundary)as[local Equal];subst control.
     cbn[thread_access]in H0;injection H0 as <-.
     pose proof(thread_step_checked_context _ _ _ _ _ _ _ H)as Context.
     assert(Return:step_thread iw cfg context(ThreadRunning kind[](RegionEnd kind[])local FinishThread)memory=Returned(ThreadFinished,memory)).
     { destruct kind;unfold step_thread;rewrite Context;reflexivity. }
     rewrite Return in H;injection H as <-;exists local;constructor.
Qed.
