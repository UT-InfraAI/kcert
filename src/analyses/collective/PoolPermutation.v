(** * Physical participant list order does not change complete caller memory.
    Actions are renamed to the corresponding actual participant. Publication
    participant lists may be reordered; no equality of event logs is claimed. *)
From Stdlib Require Import Lists.List Sorting.Permutation Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier Trace Progress.
From Kcert.Analyses Require Import collective.CollectivePoolExecution.
Import ListNotations.

Lemma pool_permutation_forallb : forall A(f:A->bool)first second,
 Permutation first second->forallb f first=forallb f second.
Proof.
 intros A f first second Order;induction Order;cbn;try congruence.
 - rewrite !Bool.andb_assoc;rewrite(Bool.andb_comm(f y)(f x));reflexivity.
Qed.
Lemma pool_permutation_existsb : forall A(f:A->bool)first second,
 Permutation first second->existsb f first=existsb f second.
Proof.
 intros A f first second Order;induction Order;cbn;try congruence.
 rewrite !Bool.orb_assoc;rewrite(Bool.orb_comm(f y)(f x));reflexivity.
Qed.
Lemma pool_forallb_ext : forall A(f g:A->bool)values,
 (forall value,f value=g value)->forallb f values=forallb g values.
Proof. intros A f g values Equal;induction values;cbn;[reflexivity|rewrite Equal,IHvalues;reflexivity]. Qed.
Lemma pool_permutation_filter : forall A(f:A->bool)first second,
 Permutation first second->Permutation(filter f first)(filter f second).
Proof.
 intros A f first second Order;induction Order;cbn.
 - reflexivity.
 - destruct(f x);[apply perm_skip|];exact IHOrder.
 - destruct(f x), (f y);cbn;try reflexivity;apply perm_swap.
 - eapply Permutation_trans;eassumption.
Qed.
Lemma pool_move_selected_to_front : forall A(prefix:list A)selected suffix,
 Permutation(prefix++selected::suffix)(selected::prefix++suffix).
Proof.
 intros A prefix;induction prefix as[|head rest IH];intros;cbn;[reflexivity|].
 eapply Permutation_trans;[apply perm_skip;apply IH|apply perm_swap].
Qed.
Lemma pool_replace_permutation : forall first second index other selected next,
 Permutation first second->nth_error first index=Some selected->nth_error second other=Some selected->
 Permutation(replace_collective index next first)(replace_collective other next second).
Proof.
 intros first second index other selected next Order First Second.
 destruct(nth_error_split _ _ First)as[left[right[-> Length]]].
 destruct(nth_error_split _ _ Second)as[before[after[-> OtherLength]]].
 subst index other;rewrite !replace_collective_at_prefix.
 assert(Rest:Permutation(left++right)(before++after)).
 { apply(Permutation_cons_inv(a:=selected)).
   eapply Permutation_trans;[apply Permutation_sym;apply pool_move_selected_to_front|].
   eapply Permutation_trans;[exact Order|apply pool_move_selected_to_front]. }
 eapply Permutation_trans;[apply pool_move_selected_to_front|].
 eapply Permutation_trans;[apply perm_skip;exact Rest|apply Permutation_sym;apply pool_move_selected_to_front].
Qed.
Lemma pool_permutation_block_completeb : forall shape block first second,
 Permutation first second->block_completeb shape block first=block_completeb shape block second.
Proof.
 intros shape block first second Order;unfold block_completeb.
 assert(Locals:Permutation(local_owners block first)(local_owners block second)).
 { unfold local_owners;apply Permutation_map;apply pool_permutation_filter;exact Order. }
 rewrite(Permutation_length Locals).
 f_equal;apply pool_forallb_ext;intro n;apply pool_permutation_existsb;exact Locals.
Qed.
Definition collective_pool_permuted first second :=
 collective_settings first=collective_settings second /\
 collective_capabilities first=collective_capabilities second /\
 collective_memory first=collective_memory second /\
 Permutation(collective_threads first)(collective_threads second).
Lemma collective_pool_permuted_sym : forall first second,
 collective_pool_permuted first second->collective_pool_permuted second first.
Proof. intros first second[Settings[Capabilities[Memory Threads]]];repeat split;try congruence;apply Permutation_sym;exact Threads. Qed.
Lemma permuted_selected_exists : forall(first second:list barrier_thread)index selected,
 Permutation first second->nth_error first index=Some selected->
 exists other,nth_error second other=Some selected.
Proof.
 intros first second index selected Order First.
 apply In_nth_error;eapply Permutation_in;[exact Order|eapply nth_error_In;exact First].
Qed.
Theorem collective_action_pool_permutation : forall first second action next,
 collective_pool_permuted first second->collective_action action first=Returned next->
 exists following final,collective_action following second=Returned final /\collective_pool_permuted next final.
Proof.
 intros[settings capabilities first memory publications][other_settings other_capabilities second other_memory other_publications]
 action next[Settings[Capabilities[Memory Order]]]Run;cbn in Settings,Capabilities,Memory,Order;subst other_settings other_capabilities other_memory.
 destruct action as[index|index].
 - unfold collective_action,advance_collective in Run;cbn[collective_threads collective_settings collective_capabilities collective_memory]in Run.
   destruct(nth_error first index)as[selected|]eqn:Selected;[|discriminate].
   destruct(step_collective_thread settings capabilities selected memory)as[[updated written]|r| |r|r]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   injection Run as <-.
   destruct(permuted_selected_exists _ _ _ _ Order Selected)as[other Other].
   exists(AdvanceThread other),(with_collective
    {|collective_settings:=settings;collective_capabilities:=capabilities;collective_threads:=second;
      collective_memory:=memory;collective_publications:=other_publications|}(replace_collective other updated second)written other_publications).
   split;[unfold collective_action,advance_collective;cbn[collective_threads collective_settings collective_capabilities collective_memory];rewrite Other,Step;reflexivity|].
   repeat split;cbn[with_collective];try reflexivity;eapply pool_replace_permutation;eassumption.
 - unfold collective_action,release_block in Run;cbn[collective_threads collective_settings collective_capabilities collective_memory]in Run.
   destruct(nth_error first index)as[selected|]eqn:Selected;[|discriminate].
   destruct(collective_wait selected)as[wait|]eqn:Waiting;[|discriminate].
   destruct(barrier_capabilities_check capabilities&&block_completeb(settings_shape settings)(block_of_thread selected)(collective_owners first))eqn:Complete;[|discriminate].
   destruct(forallb(waiting_matches(wait_occurrence wait))(block_participants(block_of_thread selected)first))eqn:Ready;[|discriminate].
   injection Run as <-.
   destruct(permuted_selected_exists _ _ _ _ Order Selected)as[other Other].
   assert(Owners:Permutation(collective_owners first)(collective_owners second)).
   { unfold collective_owners,pool_owners;repeat apply Permutation_map;exact Order. }
   assert(Participants:Permutation(block_participants(block_of_thread selected)first)(block_participants(block_of_thread selected)second)).
   { unfold block_participants;apply pool_permutation_filter;exact Order. }
   assert(NextComplete:barrier_capabilities_check capabilities&&block_completeb(settings_shape settings)(block_of_thread selected)(collective_owners second)=true).
   { rewrite<-(pool_permutation_block_completeb _ _ _ _ Owners);exact Complete. }
   assert(NextReady:forallb(waiting_matches(wait_occurrence wait))(block_participants(block_of_thread selected)second)=true).
   { rewrite<-(pool_permutation_forallb _ _ _ _ Participants);exact Ready. }
   eexists(ReleaseBlock other);eexists;split.
   + unfold collective_action,release_block;cbn[collective_threads collective_settings collective_capabilities collective_memory];rewrite Other,Waiting,NextComplete,NextReady;reflexivity.
   + repeat split;cbn[with_collective];try reflexivity;apply Permutation_map;exact Order.
Qed.
Theorem barrier_schedule_pool_permutation : forall schedule first next,
 run_barrier_schedule schedule first=Returned next->forall second,
 collective_pool_permuted first second->exists following final,
 run_barrier_schedule following second=Returned final /\collective_pool_permuted next final.
Proof.
 induction schedule as[|action rest IH];intros first next Run second Order.
 - cbn in Run;injection Run as <-;exists[],second;auto.
 - cbn[run_barrier_schedule]in Run.
   destruct(collective_action action first)as[middle|r| |r|r]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(collective_action_pool_permutation _ _ _ _ Order Step)as[following[after[NextStep NextOrder]]].
   destruct(IH _ _ Run after NextOrder)as[later[final[Rest FinalOrder]]].
   exists(following::later),final;split;[cbn[run_barrier_schedule];rewrite NextStep;cbn[bind_execution];exact Rest|exact FinalOrder].
Qed.
Lemma completed_barrier_schedule_has_trace : forall schedule first final,
 run_barrier_schedule schedule first=Returned final->exists events,run_trace schedule first=Returned(final,events).
Proof.
 intros schedule first final Run;pose proof(run_trace_erasure schedule first)as Erase.
 rewrite Run in Erase.
 destruct(run_trace schedule first)as[[next events]|r| |r|r]eqn:Traced;cbn[erase_trace bind_execution]in Erase;try discriminate.
 injection Erase as <-;exists events;reflexivity.
Qed.
Theorem complete_trace_pool_permutation : forall schedule first next events second,
 run_trace schedule first=Returned(next,events)->collective_pool_permuted first second->
 exists following final later,run_trace following second=Returned(final,later) /\
 collective_pool_permuted next final /\(collective_finished next->collective_finished final).
Proof.
 intros schedule first next events second Run Order.
 pose proof(run_trace_erasure schedule first)as Erase;rewrite Run in Erase;cbn[erase_trace bind_execution]in Erase.
 destruct(barrier_schedule_pool_permutation _ _ _(eq_sym Erase)second Order)as[following[final[Schedule FinalOrder]]].
 destruct(completed_barrier_schedule_has_trace _ _ _ Schedule)as[later Later].
 exists following,final,later;split;[exact Later|split;[exact FinalOrder|]].
 intros Finished;unfold collective_finished in *.
 destruct FinalOrder as[_[_[_ Threads]]];eapply Permutation_Forall;[exact Threads|exact Finished].
Qed.
