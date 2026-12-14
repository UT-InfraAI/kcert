(** Completed local prefix pools embed at their actual retained continuations. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization scheduling.ThreadFragmentContext scheduling.ScopedObservedPaths.
From Kcert.Analyses Require Import collective.ObservedPrefixCollective fusion.FusedLaunchInitialization.
Import ListNotations.
Definition embedded_prefix_entry frame entry:prefix_initialization_entry:={|
 prefix_execution_context:=prefix_execution_context entry;
 prefix_initial_control:=fragment_control frame(prefix_initial_control entry);
 prefix_terminal_control:=fragment_control frame(prefix_terminal_control entry)|}.
Theorem completed_prefix_pool_embeds:forall iw cfg plans memory final trails,
 observed_prefix_initialization iw cfg plans memory final trails->
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)plans->forall frame,
 observed_prefix_initialization iw cfg(map(embedded_prefix_entry frame)plans)memory final trails.
Proof.
 intros iw cfg plans memory final trails Paths;induction Paths;intros Live frame;[constructor|].
 inversion Live as[|entry0 entries0 Head Tail];subst entry0 entries0;cbn[map];econstructor;[|apply IHPaths;exact Tail].
 eapply observed_path_fragment;[exact H|exact Head].
Qed.
Lemma embedded_prefix_initial_thread:forall frame fallback generation entry,
 prefix_initial_thread fallback generation(embedded_prefix_entry frame entry)=prefix_scope_thread frame(prefix_initial_thread fallback generation entry).
Proof. intros;unfold prefix_initial_thread,embedded_prefix_entry;cbn[prefix_execution_context prefix_initial_control];destruct(prefix_execution_context entry);reflexivity. Qed.
Lemma embedded_prefix_final_thread:forall frame fallback generation entry,
 prefix_final_thread fallback generation(embedded_prefix_entry frame entry)=prefix_scope_thread frame(prefix_final_thread fallback generation entry).
Proof. intros;unfold prefix_final_thread,embedded_prefix_entry;cbn[prefix_execution_context prefix_terminal_control];destruct(prefix_execution_context entry);reflexivity. Qed.
Theorem embedded_prefix_pool_collective:forall fallback settings capabilities generation plans memory final trails frame,
 observed_prefix_initialization(Launch.launch_index_width(settings_limits settings))(settings_memory settings)plans memory final trails->
 Forall(physical_prefix_entry settings)plans->Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)plans->
 forall state,collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 collective_threads state=map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)plans)->
 exists schedule,run_trace schedule state=ExecutionOutcome.Returned
 (with_collective state(map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)plans))final(collective_publications state),
 map MemoryEvent(concat trails)).
Proof.
 intros fallback settings capabilities generation plans memory final trails frame Paths Physical Live state Settings Capabilities Memory Threads.
 assert(Embedded:observed_prefix_initialization(Launch.launch_index_width(settings_limits settings))(settings_memory settings)
  (map(embedded_prefix_entry frame)plans)memory final trails)by(eapply completed_prefix_pool_embeds;[exact Paths|exact Live]).
 assert(PhysicalEmbedded:Forall(physical_prefix_entry settings)(map(embedded_prefix_entry frame)plans)).
 { apply Forall_forall;intros entry Member;apply in_map_iff in Member as[original[<- Member]].
   exact(proj1(Forall_forall _ _)Physical original Member). }
 assert(Initial:collective_threads state=map(prefix_initial_thread fallback generation)(map(embedded_prefix_entry frame)plans)).
 { rewrite Threads,!map_map;apply map_ext;intro entry;symmetry;apply embedded_prefix_initial_thread. }
 destruct(observed_prefix_pool_collective fallback settings capabilities generation(map(embedded_prefix_entry frame)plans)memory final trails
  Embedded PhysicalEmbedded state[]Settings Capabilities Memory Initial)as[schedule Run].
 exists schedule.
 assert(Final:map(prefix_final_thread fallback generation)(map(embedded_prefix_entry frame)plans)=
  map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)plans)).
 { rewrite!map_map;apply map_ext;intro entry;apply embedded_prefix_final_thread. }
 rewrite Final in Run;exact Run.
Qed.
