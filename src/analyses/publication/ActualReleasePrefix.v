(** A newly released block has a concrete actual ReleaseBlock trace prefix.
    This witness can initialize an isolated leader suffix before confluence
    transports its final observations to any complete candidate outcome. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import collective.SingleBarrierCollective collective.BlockPoolOrdering.
Import ListNotations.
Inductive actual_release_prefix block schedule initial:Prop:=
| ActualReleasePrefix:forall prefix suffix release_index before after prefix_events publication,
 schedule=prefix++ReleaseBlock release_index::suffix->
 run_trace prefix initial=Returned(before,prefix_events)->
 traced_action(ReleaseBlock release_index)before=Returned(after,[PublicationEvent publication])->
 publication_block publication=block->single_barrier_released block(collective_publications before)=false->
 single_barrier_released block(collective_publications after)=true->actual_release_prefix block schedule initial.
Theorem actual_release_prefix_from_changed_block:forall schedule initial final events block,
 run_trace schedule initial=Returned(final,events)->
 single_barrier_released block(collective_publications initial)=false->single_barrier_released block(collective_publications final)=true->
 actual_release_prefix block schedule initial.
Proof.
 induction schedule as[|action rest IH];intros initial final events block Run Before After.
 - cbn[run_trace]in Run;inversion Run;subst;congruence.
 - cbn[run_trace]in Run.
   destruct(traced_action action initial)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[finished later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst final events.
   destruct action as[index|index].
   + assert(Middle:single_barrier_released block(collective_publications middle)=false).
     { destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
       rewrite Next;exact Before. }
     destruct(IH middle finished later block Tail Middle After)as[prefix suffix selected before after prefix_events publication Split Prefix Release Block Unreleased Released].
     eapply ActualReleasePrefix with(prefix:=AdvanceThread index::prefix)(suffix:=suffix)(release_index:=selected)
     (before:=before)(after:=after)(prefix_events:=first++prefix_events)(publication:=publication);
     [| |exact Release|exact Block|exact Unreleased|exact Released].
     * cbn;rewrite Split;reflexivity.
     * cbn[run_trace];rewrite Step;cbn[bind_execution];rewrite Prefix;reflexivity.
   + destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
     set(publication:=release_publication thread wait(collective_threads initial)).
     assert(Seen:collective_publications middle=publication::collective_publications initial)by(rewrite Next;reflexivity).
     assert(Event:first=[PublicationEvent publication])by(exact Events).
     destruct(N.eqb(publication_block publication)block)eqn:Same.
     * apply N.eqb_eq in Same.
       eapply ActualReleasePrefix with(prefix:=[])(suffix:=rest)(release_index:=index)(before:=initial)(after:=middle)
       (prefix_events:=[])(publication:=publication);[reflexivity|reflexivity| |exact Same|exact Before|].
       -- rewrite <-Event;exact Step.
       -- rewrite Seen,single_barrier_released_cons,Same,N.eqb_refl;reflexivity.
     * assert(Middle:single_barrier_released block(collective_publications middle)=false)
       by(rewrite Seen,single_barrier_released_cons,Same,Before;reflexivity).
       destruct(IH middle finished later block Tail Middle After)as[prefix suffix selected before after prefix_events actual Split Prefix Release Block Unreleased Released].
       eapply ActualReleasePrefix with(prefix:=ReleaseBlock index::prefix)(suffix:=suffix)(release_index:=selected)
       (before:=before)(after:=after)(prefix_events:=first++prefix_events)(publication:=actual);
       [| |exact Release|exact Block|exact Unreleased|exact Released].
       -- cbn;rewrite Split;reflexivity.
       -- cbn[run_trace];rewrite Step;cbn[bind_execution];rewrite Prefix;reflexivity.
Qed.
Theorem actual_release_prefix_is_reachable:forall block schedule initial,
 actual_release_prefix block schedule initial->exists before after release_index publication,
 reachable_collective initial before /\reachable_collective initial after /\
 traced_action(ReleaseBlock release_index)before=Returned(after,[PublicationEvent publication]) /\
 publication_block publication=block /\single_barrier_released block(collective_publications before)=false /\
 single_barrier_released block(collective_publications after)=true.
Proof.
 intros block schedule initial[prefix suffix release_index before after prefix_events publication Split Prefix Release Block Unreleased Released].
 assert(Before:reachable_collective initial before)by(eapply run_trace_reachable;[constructor|exact Prefix]).
 exists before,after,release_index,publication;split;[exact Before|];split.
 - eapply ReachAction;[exact Before|exact Release].
 - repeat split;assumption.
Qed.
