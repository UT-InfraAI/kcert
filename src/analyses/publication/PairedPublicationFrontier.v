(** Ordinary publication can retire corresponding participants into one shared pool. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier.
From Kcert.Analyses Require Import collective.CollectiveThreadExecution.
Import ListNotations.
Record paired_publication_frontier pending initial_second (first second:barrier_state):Prop:={
 frontier_settings:collective_settings first=collective_settings second;
 frontier_capabilities:collective_capabilities first=collective_capabilities second;
 frontier_memory:collective_memory first=collective_memory second;
 frontier_publications:collective_publications first=collective_publications second;
 frontier_pending:forall index,In index pending->nth_error(collective_threads second)index=nth_error initial_second index;
 frontier_shared:forall index,~In index pending->nth_error(collective_threads second)index=nth_error(collective_threads first)index
}.
Theorem paired_publication_frontier_initial : forall first second,
 collective_settings first=collective_settings second->collective_capabilities first=collective_capabilities second->
 collective_memory first=collective_memory second->collective_publications first=collective_publications second->
 length(collective_threads first)=length(collective_threads second)->
 paired_publication_frontier(seq 0(length(collective_threads first)))(collective_threads second)first second.
Proof.
 intros first second Settings Capabilities Memory Publications Length;constructor;try assumption;[intros;reflexivity|].
 intros index Outside.
 assert(Bound:(length(collective_threads first)<=index)%nat).
 { destruct(Nat.lt_ge_cases index(length(collective_threads first)));[exfalso;apply Outside;apply in_seq;lia|assumption]. }
 rewrite(proj2(nth_error_None(collective_threads first)index)Bound),
 (proj2(nth_error_None(collective_threads second)index)ltac:(lia));reflexivity.
Qed.
Theorem paired_publication_frontier_retire : forall pending initial_second first second index old changed waiting memory,
 paired_publication_frontier(index::pending)initial_second first second->~In index pending->
 nth_error(collective_threads first)index=Some old->nth_error(collective_threads second)index=Some changed->
 paired_publication_frontier pending initial_second
 (with_collective first(replace_collective index waiting(collective_threads first))memory(collective_publications first))
 (with_collective second(replace_collective index waiting(collective_threads second))memory(collective_publications second)).
Proof.
 intros pending initial_second first second index old changed waiting memory Pair Fresh FirstAt SecondAt.
 destruct Pair as[Settings Capabilities Memory Publications Pending Shared].
 constructor;cbn[with_collective collective_settings collective_capabilities collective_memory collective_publications collective_threads];try assumption;try reflexivity.
 - intros other Member;rewrite replace_collective_frame;[apply Pending;right;exact Member|intro Same;subst other;contradiction].
 - intros other Outside;destruct(Nat.eq_dec other index)as[Same|Different].
   + subst other;rewrite(replace_collective_lookup _ _ _ _ FirstAt),(replace_collective_lookup _ _ _ _ SecondAt);reflexivity.
   + rewrite !replace_collective_frame by exact Different;apply Shared;intros[Same|Member];[congruence|contradiction].
Qed.
Lemma publication_pool_pointwise_equal : forall first second:list barrier_thread,
 (forall index,nth_error first index=nth_error second index)->first=second.
Proof.
 induction first as[|head tail IH];intros[|other rest]Equal;try reflexivity;
 try(pose proof(Equal 0);discriminate).
 assert(Head:head=other)by(pose proof(Equal 0);cbn in H;congruence);subst other.
 f_equal;apply IH;intro index;exact(Equal(S index)).
Qed.
Theorem paired_publication_frontier_finished : forall initial_second first second,
 paired_publication_frontier[]initial_second first second->first=second.
Proof.
 intros initial_second[first_settings first_capabilities first_threads first_memory first_publications]
 [second_settings second_capabilities second_threads second_memory second_publications]Pair.
 destruct Pair as[Settings Capabilities Memory Publications Pending Shared];cbn in *.
 assert(Threads:second_threads=first_threads)by(apply publication_pool_pointwise_equal;intro index;apply Shared;cbn;tauto).
 subst;reflexivity.
Qed.
