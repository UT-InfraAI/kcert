(** Exact barrier publications survive adjacent instruction scheduling. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep LaunchContext Interleaving Barrier Trace BlockCommutation.
From Kcert.Analyses Require Import scheduling.ScheduledPool scheduling.ScheduledBarrier.
Import ListNotations.
Theorem scheduled_release_action:forall source target index next events,
 scheduled_state source target->traced_action(ReleaseBlock index)target=Returned(next,events)->
 exists after,traced_action(ReleaseBlock index)source=Returned(after,events)/\scheduled_state after next.
Proof.
 intros source target index next events Related Step.
 destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[Selected[Waiting[Guards[All[Next Events]]]]]]];subst next events.
 destruct(scheduled_pool_nth_right _ _ _ _ _(scheduled_threads _ _ Related)Selected)as[original[Original Thread]].
 pose proof(scheduled_wait _ _ _ Thread)as Wait;rewrite Waiting in Wait.
 destruct(collective_wait original)as[old|]eqn:Old;[|contradiction];destruct Wait as[Occurrence Resumes].
 pose proof(scheduled_thread_block _ _ _ Thread)as Block.
 pose proof(scheduled_pool_owners _ _ _(scheduled_threads _ _ Related))as Owners.
 assert(SourceGuards:(Kcert.Spec.target.Barrier.barrier_capabilities_check(collective_capabilities source)&&
  block_completeb(settings_shape(collective_settings source))(block_of_thread original)(collective_owners(collective_threads source)))=true).
 { rewrite(scheduled_capabilities _ _ Related),(scheduled_settings _ _ Related),Block,Owners;exact Guards. }
 assert(SourceAll:forallb(waiting_matches(wait_occurrence old))(block_participants(block_of_thread original)(collective_threads source))=true).
 { rewrite Occurrence,Block.
   rewrite(scheduled_forallb _ _ _ _ _(scheduled_pool_filter _ _ _ _(scheduled_threads _ _ Related))
    (fun a b related=>scheduled_waiting_matches _ _ _ _ related));exact All. }
 assert(Publication:release_publication original old(collective_threads source)=release_publication thread wait(collective_threads target)).
 { unfold release_publication;rewrite Block,Occurrence.
   rewrite(scheduled_pool_owners _ _ _(scheduled_pool_filter _ _ _ _(scheduled_threads _ _ Related)));reflexivity. }
 assert(Release:release_block index source=Returned(released_state source(block_of_thread original)(release_publication original old(collective_threads source)))).
 { unfold release_block;rewrite Original,Old,SourceGuards,SourceAll;reflexivity. }
 exists(released_state source(block_of_thread original)(release_publication original old(collective_threads source)));split.
 - rewrite <-Publication;apply traced_release_construct;exact Release.
 - constructor;cbn[released_state with_collective collective_settings collective_capabilities collective_memory collective_publications collective_threads].
   + exact(scheduled_settings _ _ Related).
   + exact(scheduled_capabilities _ _ Related).
   + exact(scheduled_memory _ _ Related).
   + rewrite Publication,(scheduled_publications _ _ Related);reflexivity.
   + rewrite <-Block;apply scheduled_release_pool;exact(scheduled_threads _ _ Related).
Qed.
