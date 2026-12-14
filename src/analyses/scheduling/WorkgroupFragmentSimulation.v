(** Scoped exact body transport inside different source and candidate callers.
    The enclosing scopes can have different continuations and phase boundaries. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedThread scheduling.WorkgroupScopedSymmetry scheduling.ThreadFragmentContext execution.StructuredBodyCorrespondence collective.OrdinaryCollectiveReplay.
Import ListNotations.

Theorem fragment_step_complete : forall frame iw cfg context control memory next final,
 fragment_internalb control=true ->step_thread iw cfg context control memory=Returned(next,final) ->
 step_thread iw cfg context(fragment_control frame control)memory=Returned(fragment_control frame next,final).
Proof. intros frame iw cfg context control memory next final Internal Step;rewrite(fragment_step _ _ _ _ _ _ Internal),Step;reflexivity. Qed.

Theorem fragment_step_inverse : forall frame iw cfg context control memory active final,
 fragment_internalb control=true ->step_thread iw cfg context(fragment_control frame control)memory=Returned(active,final) ->
 exists next,step_thread iw cfg context control memory=Returned(next,final) /\active=fragment_control frame next.
Proof.
 intros frame iw cfg context control memory active final Internal Step.
 rewrite(fragment_step _ _ _ _ _ _ Internal)in Step.
 destruct(step_thread iw cfg context control memory)as[[next written]|reason| |reason|reason]eqn:Local;
 cbn[bind_execution]in Step;try discriminate;injection Step as <- <-;exists next;auto.
Qed.

Theorem workgroup_fragment_ordinary : forall bound observations first second frame,
 workgroup_scoped_controls bound observations first second ->fragment_internalb first=true ->
 ordinary_control_headb(fragment_control frame first)=true.
Proof.
 intros bound observations first second frame Related Internal;destruct Related;[discriminate|].
 destruct H as[Equal[Bounded Scoped]].
 destruct first as[kind ids|instruction following];destruct rest;cbn[fragment_internalb]in Internal;try discriminate;
 cbn[fragment_control fragment_replace_end ordinary_control_headb];try reflexivity.
 all:destruct instruction;try reflexivity;
 apply bounded_structured_region_head in Bounded as[Impossible Tail];discriminate.
Qed.

Theorem workgroup_scoped_fragment_internal : forall bound observations first second,
 workgroup_scoped_controls bound observations first second ->fragment_internalb first=fragment_internalb second.
Proof.
 intros bound observations first second Related;destruct Related;[reflexivity|].
 destruct H as[<- Facts];destruct H1;destruct first;reflexivity.
Qed.

Theorem workgroup_fragment_step : forall bound observations iw cfg first_context second_context first_frame second_frame
 first second memory active final,
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 fragment_internalb first=true ->
 step_thread iw cfg first_context(fragment_control first_frame first)memory=Returned(active,final) ->
 exists next mapped,active=fragment_control first_frame next /\
 step_thread iw cfg first_context first memory=Returned(next,final) /\
 step_thread iw cfg second_context(fragment_control second_frame second)memory=Returned(fragment_control second_frame mapped,final) /\
 workgroup_scoped_controls bound observations next mapped /\memory_nonprivate_domains final.
Proof.
 intros bound observations iw cfg first_context second_context first_frame second_frame first second memory active final
 First Second Block Domains Related Internal Step.
 destruct(fragment_step_inverse _ _ _ _ _ _ _ _ Internal Step)as[next[Local Active]].
 destruct(workgroup_scoped_step _ _ _ _ _ _ _ _ _ _ _ First Second Block Domains Related Local)as[mapped[Mapped[Coupled Safe]]].
 exists next,mapped;split;[exact Active|];split;[exact Local|];split;[|auto].
 eapply fragment_step_complete;[rewrite<-(workgroup_scoped_fragment_internal _ _ _ _ Related);exact Internal|exact Mapped].
Qed.

Theorem workgroup_fragment_access : forall bound observations iw cfg first_context second_context first_frame second_frame
 first second memory observation,
 memory_nonprivate_domains memory ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 workgroup_scoped_controls bound observations first second ->fragment_internalb first=true ->
 thread_access iw cfg first_context(fragment_control first_frame first)memory=Returned observation ->
 thread_access iw cfg second_context(fragment_control second_frame second)memory=
 Returned(option_map(event_with_owner(execution_access_context second_context))observation).
Proof.
 intros bound observations iw cfg first_context second_context first_frame second_frame first second memory observation
 Domains Block Related Internal Access.
 rewrite(fragment_access _ _ _ _ _ _ Internal)in Access.
 rewrite(fragment_access second_frame iw cfg second_context second memory
 ltac:(rewrite<-(workgroup_scoped_fragment_internal _ _ _ _ Related);exact Internal)).
 eapply workgroup_scoped_access;[exact Domains|exact Block|exact Related|exact Access].
Qed.
