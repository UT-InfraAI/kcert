(** Matching local plans have the same physical owners and terminal controls. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization scheduling.ThreadFragmentContext collective.ObservedPrefixCollective fusion.FusedLaunchInitialization execution.StructuredControlFrame collective.CollectivePostReplay.
From Kcert.Analyses Require Import prefix.MatchedPrefixInitialization.
Import ListNotations.
Lemma matched_prefix_physical : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->
 Forall(physical_prefix_entry settings)source /\ Forall(physical_prefix_entry settings)candidate.
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;[split;constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];destruct IHPairs as[Source Candidate].
 split;constructor;try assumption;exists context;split;[reflexivity|exact Bound|reflexivity|exact Bound].
Qed.
Lemma matched_prefix_live : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)source /\
 Forall(fun entry=>prefix_terminal_control entry<>ThreadFinished)candidate.
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;[split;constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];destruct IHPairs as[Source Candidate].
 split;constructor;assumption||discriminate.
Qed.
Lemma matched_prefix_boundaries : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->
 Forall(fun entry=>fragment_internalb(prefix_terminal_control entry)=false)candidate.
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;[constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];constructor;[reflexivity|exact IHPairs].
Qed.
Lemma matched_prefix_terminals : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall frame fallback generation,
 map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)source)=
 map(prefix_scope_thread frame)(map(prefix_final_thread fallback generation)candidate).
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;intros frame fallback generation;[reflexivity|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];cbn[map];rewrite IHPairs;reflexivity.
Qed.
Lemma matched_prefix_owners : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->
 map prefix_entry_owner source=map prefix_entry_owner candidate.
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;[reflexivity|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];cbn[map];rewrite IHPairs;reflexivity.
Qed.
Lemma matched_prefix_frames : forall settings first second P source candidate Q,
 Forall2(matching_prefix_entries settings first second P)source candidate->
 (forall env,P env->Q env)->
 Forall(fun entry=>structured_control_frame(fold_right RegionDo(RegionEnd YieldExit[])second)Q(prefix_initial_control entry))candidate.
Proof.
 intros settings first second P source candidate Q Pairs Frame;induction Pairs;[constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];constructor;[|exact IHPairs].
 split;[constructor|split;[apply Frame;exact Env|exact I]].
Qed.
Lemma matched_prefix_scoped_owners : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall frame fallback generation,
 collective_owners(map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)source))=
 map prefix_entry_owner source.
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;intros frame fallback generation;[reflexivity|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];change(physical_access_context context::collective_owners(map(prefix_scope_thread frame)(map(prefix_initial_thread fallback generation)l))=
 physical_access_context context::map prefix_entry_owner l).
 f_equal;apply IHPairs.
Qed.
Lemma matched_prefix_terminal_heads : forall settings first second P source candidate,
 Forall2(matching_prefix_entries settings first second P)source candidate->forall fallback operation following,
 Forall(fun thread=>collective_generation thread=0%N /\ collective_wait thread=None /\
 exists context env,thread=nonwaiting_thread context 0(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread))
 (map(prefix_scope_thread(complete_prefix_frame operation following))(map(prefix_final_thread fallback 0)source)).
Proof.
 intros settings first second P source candidate Pairs;induction Pairs;intros fallback operation following;[constructor|].
 destruct H as[context[env[local[-> [-> [Bound Env]]]]]];constructor;[|apply IHPairs].
 split;[reflexivity|split;[reflexivity|exists context,local;reflexivity]].
Qed.
