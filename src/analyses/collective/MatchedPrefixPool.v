(** Connect complete local prefix plans to the actual initial launch pools. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization scheduling.ThreadFragmentContext collective.ObservedPrefixCollective fusion.FusedLaunchInitialization execution.StructuredControlFrame collective.CollectiveStructuredFrame collective.CollectivePostReplay collective.CollectiveGenerationFrame.
From Kcert.Analyses Require Import prefix.MatchedPrefixInitialization prefix.MatchedPrefixFacts.
Import ListNotations.
Definition same_initial_prefix_threads first second operation following left right:=exists context env,
 left=source_prefix_thread first operation following context env /\
 right=source_prefix_thread second operation following context env.
Lemma matched_prefix_candidate_initial_pool : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall operation following fallback threads,
 Forall2(same_initial_prefix_threads first second operation following)
 (map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread fallback 0)source))threads->
 threads=map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread fallback 0)candidate).
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;intros operation following fallback threads Related.
 - inversion Related;reflexivity.
 - inversion Related as[|left right before after One Tail];subst.
   destruct H as[context[env[local[-> [-> [Bound Env]]]]]].
   destruct One as[other[parent[Old New]]].
   unfold prefix_scope_thread,prefix_initial_thread,local_prefix_plan,complete_prefix_frame in Old;cbn in Old.
   rewrite fragment_replace_end_prefix in Old.
   change(source_prefix_thread first operation following context env=source_prefix_thread first operation following other parent)in Old.
   unfold source_prefix_thread,nonwaiting_thread in Old;injection Old as Context Environment;subst other parent.
   cbn[map];f_equal;[|apply IHPairs;exact Tail].
   rewrite New;unfold source_prefix_thread,local_prefix_plan,prefix_scope_thread,prefix_initial_thread,complete_prefix_frame;cbn.
   rewrite fragment_replace_end_prefix;reflexivity.
Qed.
Lemma matched_prefix_complete_frames : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall Q operation following fallback,
 (forall env,P env->Q env)->
 Forall(structured_barrier_thread_frame(fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)second)Q)
 (map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread fallback 0)candidate)).
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;intros Q operation following fallback Frame;[constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]].
 constructor;[|apply IHPairs;exact Frame].
 unfold prefix_scope_thread,prefix_initial_thread,local_prefix_plan,complete_prefix_frame;cbn.
 rewrite fragment_replace_end_prefix;split;[|exact I].
 split;[constructor|split;[apply Frame;exact Env|exact I]].
Qed.
Lemma matched_prefix_distinct_candidate_owners : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall operation following fallback initial,
 collective_valid initial->collective_threads initial=
 map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_initial_thread fallback 0)source)->
 NoDup(map prefix_entry_owner candidate).
Proof.
 intros settings first second P source candidate Pairs operation following fallback initial Valid Threads.
 destruct Valid as[[_[_[_ Unique]]]_].
 change(NoDup(collective_owners(collective_threads initial)))in Unique.
 rewrite Threads,(matched_prefix_scoped_owners _ _ _ _ _ _ Pairs),
 (matched_prefix_owners _ _ _ _ _ _ Pairs)in Unique;exact Unique.
Qed.
Lemma matched_prefix_cut_generations : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall fallback operation following,
 block_generations_uniform(map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_final_thread fallback 0)source)) /\
 Forall zero_generation_barrier(map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_final_thread fallback 0)source)).
Proof.
 intros settings first second P source candidate Pairs fallback operation following.
 pose proof(matched_prefix_terminal_heads _ _ _ _ _ _ Pairs fallback operation following)as Heads.
 split.
 - intros a b A B Same.
   pose proof(proj1(Forall_forall _ _)Heads a A)as[FirstGeneration _].
   pose proof(proj1(Forall_forall _ _)Heads b B)as[SecondGeneration _].
   congruence.
 - apply Forall_forall;intros thread Member;apply Forall_forall with(x:=thread)in Heads;[|exact Member].
   destruct Heads as[Generation[Wait[context[env Equal]]]];subst thread;intros Equal;reflexivity.
Qed.
