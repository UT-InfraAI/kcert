(** * Byte ownership supplies independence for enabled thread accesses *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalCommutation BlockCommutation OperationalFork OperationalConfluence.
Import ListNotations.
Open Scope Z_scope.
Inductive byte_permission := SharedReadPermission | ExclusivePermission (owner:access_context).
Definition permission_allows permission event := match permission with
  | SharedReadPermission=>event_mode event=ReadAccess
  | ExclusivePermission owner=>event_owner event=owner end.
Definition permission_policy := memory_domain->Z->byte_permission.
Definition event_owned (policy:permission_policy) event := forall address,
  event_address event<=address<event_end event -> permission_allows (policy (event_domain event) address) event.
Definition frontier_owned state policy : Prop := forall index next events,
  traced_action (AdvanceThread index) state=Returned (next,events) -> forall access,
  In (MemoryEvent access) events -> event_owned policy access.
Lemma byte_event_nonempty : forall event,event_address event<event_end event.
Proof. intros. unfold event_end. destruct (event_width event);cbn;lia. Qed.
Lemma conflicting_events_share_byte : forall first second,byte_conflict first second ->
  exists address,event_address first<=address<event_end first /\ event_address second<=address<event_end second.
Proof.
  intros first second [Hd [[Hfirst Hsecond] Hwrite]]. pose proof (byte_event_nonempty first). pose proof (byte_event_nonempty second).
  destruct (Z_le_gt_dec (event_address first) (event_address second));[exists (event_address second)|exists (event_address first)];lia.
Qed.
Theorem owned_distinct_events_nonconflicting : forall policy first second,
  event_owned policy first -> event_owned policy second -> event_owner first<>event_owner second -> ~byte_conflict first second.
Proof.
  intros policy first second Hfirst Hsecond Howners Hconf.
  destruct (conflicting_events_share_byte first second Hconf) as [address [Ha Hb]].
  specialize (Hfirst address Ha);specialize (Hsecond address Hb).
  destruct Hconf as [Hdomain [Hinterval Hwrite]]. rewrite <- Hdomain in Hsecond.
  unfold permission_allows in Hfirst,Hsecond. destruct (policy (event_domain first) address).
  - destruct Hwrite;congruence.
  - congruence.
Qed.
Lemma nodup_index_owner_unique : forall (owners:list access_context) first second owner,
  NoDup owners -> nth_error owners first=Some owner -> nth_error owners second=Some owner -> first=second.
Proof.
  intros owners first second owner Hdup. revert first second owner. induction Hdup as [|head rest Hnot Hdup IH];intros [|first] [|second] owner Ea Eb;cbn in Ea,Eb;try discriminate;try reflexivity.
  - inversion Ea;subst owner. exfalso. apply Hnot. eapply nth_error_In;exact Eb.
  - inversion Eb;subst owner. exfalso. apply Hnot. eapply nth_error_In;exact Ea.
  - f_equal. eapply IH;eassumption.
Qed.
Lemma collective_index_owners_distinct : forall state first second a b,
  collective_valid state -> nth_error (collective_threads state) first=Some a -> nth_error (collective_threads state) second=Some b -> first<>second ->
  physical_access_context (thread_context (collective_thread a))<>physical_access_context (thread_context (collective_thread b)).
Proof.
  intros state first second a b [[Hl [Hs [Hb Howners]]] Hother] Ea Eb Hneq Eowner. apply Hneq.
  assert (Efirst:nth_error (collective_owners (collective_threads state)) first=Some (physical_access_context (thread_context (collective_thread a)))).
  { unfold collective_owners,pool_owners. rewrite map_map,nth_error_map,Ea. reflexivity. }
  assert (Esecond:nth_error (collective_owners (collective_threads state)) second=Some (physical_access_context (thread_context (collective_thread b)))).
  { unfold collective_owners,pool_owners. rewrite map_map,nth_error_map,Eb. reflexivity. }
  rewrite <- Eowner in Esecond. eapply nodup_index_owner_unique;[exact Howners|exact Efirst|exact Esecond].
Qed.
Lemma advance_event_owner : forall index state next events access,
  traced_action (AdvanceThread index) state=Returned (next,events) -> In (MemoryEvent access) events -> exists thread,
  nth_error (collective_threads state) index=Some thread /\ event_owner access=physical_access_context (thread_context (collective_thread thread)).
Proof.
  intros index state next events access H Hin.
  destruct (traced_advance_origin _ _ _ _ H) as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
  rewrite Ee in Hin. destruct observation as [recorded|];cbn in Hin;[|contradiction]. destruct Hin as [E|[]]. inversion E;subst recorded.
  exists thread. split;[exact Et|]. exact (proj2 (thread_access_valid _ _ _ _ _ _ Eaccess)).
Qed.
Theorem owned_frontier_independent : forall state policy,collective_valid state -> frontier_owned state policy -> frontier_nonconflicting state.
Proof.
  intros state policy Hv Howned first second left right first_events second_events Hneq Ef Es a b Ha Hb.
  destruct (advance_event_owner _ _ _ _ _ Ef Ha) as [first_thread [Et Ea]].
  destruct (advance_event_owner _ _ _ _ _ Es Hb) as [second_thread [Eu Eb]].
  apply (owned_distinct_events_nonconflicting policy a b (Howned _ _ _ Ef _ Ha) (Howned _ _ _ Es _ Hb)).
  rewrite Ea,Eb. eapply collective_index_owners_distinct;eassumption.
Qed.
Definition ownership_source_certificate initial (policy:barrier_state->permission_policy)
  (Hp:collective_positive initial) (Hv:collective_valid initial)
  (Hsafe:forall state,reachable_collective initial state -> collective_local_safety state)
  (Huniform:forall state,reachable_collective initial state -> collective_uniform state)
  (Howned:forall state,reachable_collective initial state -> frontier_owned state (policy state)) : operational_source_certificate initial :=
  {|source_positive:=Hp;source_valid:=Hv;source_local_safety:=Hsafe;source_uniform:=Huniform;
    source_independent_frontier:=fun state Hr=>owned_frontier_independent state (policy state) (reachable_collective_valid initial state Hv Hr) (Howned state Hr)|}.
