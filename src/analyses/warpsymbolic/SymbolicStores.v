(** * Output stores: owner change, replay, and the final cells
    A store into a global allocation does not depend on the thread that does it
    ([sy_store_rehome]). Stores into distinct cells of a unit-stride view write
    disjoint bytes. The memory after a set of such writes is fixed cell by cell
    ([sy_written_cell]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents MemoryEquivalence AddressBinding OperationalReplay OperationalMemory
  ReferenceVisibility.
From Kcert.Analyses Require Import phases.PhaseRun.
Import ListNotations.
Open Scope Z_scope.

Definition sy_rehome (owner:access_context) (event:byte_access_event) :=
  {|event_owner:=owner;event_mode:=event_mode event;event_allocation:=event_allocation event;event_domain:=event_domain event;
    event_base:=event_base event;event_offset:=event_offset event;event_width:=event_width event;event_value:=event_value event;
    event_bytes:=event_bytes event|}.

Lemma sy_event_valid_rehome : forall iw cfg memory event owner,event_valid iw cfg memory event -> event_domain event=GlobalDomain ->
  event_valid iw cfg memory (sy_rehome owner event).
Proof.
  intros iw cfg memory event owner [a [Found [Domain [Base [Valid [[Live [Visible Rest]] Others]]]]]] Global.
  exists a;cbn;split;[exact Found|split;[exact Domain|split;[exact Base|split;[exact Valid|split;[|exact Others]]]]].
  split;[exact Live|split;[rewrite <-Domain,Global;exact I|exact Rest]].
Qed.

(** A traced store, done by another thread on memory with the same headers. *)
Theorem sy_memref_store_rehome : forall iw cfg context other source after memory descriptor args value event,
  traced_memref_store iw cfg context source descriptor args value=Returned (after,event) -> memory_headers_equal source memory ->
  event_domain event=GlobalDomain ->
  traced_memref_store iw cfg other memory descriptor args value=Returned (apply_event_write memory (sy_rehome other event),sy_rehome other event).
Proof.
  intros iw cfg context other source after memory descriptor args value event H Hheaders Global.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ H) as [Hvalid [Hwrite [Howner [Hid [Hwidth [Hvalue Hresolve]]]]]].
  assert (Hvalid_new:event_valid iw cfg memory (sy_rehome other event))
    by (apply sy_event_valid_rehome;[eapply event_valid_headers_equal;eassumption|exact Global]).
  pose proof (traced_memref_store_result _ _ _ _ _ _ _ _ _ H) as Hstore.
  unfold eval_memref_store in Hstore. destruct (admit_descriptor iw cfg source descriptor) as [[]|r| |r|r] eqn:Hadmit;cbn in Hstore;try discriminate.
  assert (Hadmit_new:admit_descriptor iw cfg memory descriptor=Returned tt).
  { rewrite <-(admit_descriptor_headers iw cfg source memory descriptor Hheaders). exact Hadmit. }
  unfold traced_memref_store,eval_memref_store. rewrite Hadmit_new,Hresolve. cbn.
  pose proof (eval_byte_store_from_event iw cfg source after memory (sy_rehome other event) Hwrite Hvalid_new) as Estore.
  pose proof (record_store_from_event iw cfg source after memory (sy_rehome other event) Hwrite Hvalid_new) as Erecord.
  cbn [sy_rehome event_owner event_allocation event_offset event_width event_value] in Estore,Erecord.
  rewrite Hid,Hwidth,Hvalue in Estore,Erecord. rewrite Estore. cbn. rewrite Erecord. reflexivity.
Qed.
Theorem sy_store_rehome : forall iw cfg context other source after memory binding args value event,
  traced_runtime_memref_store iw cfg context source binding args value=Returned (after,event) -> memory_headers_equal source memory ->
  event_domain event=GlobalDomain ->
  traced_runtime_memref_store iw cfg other memory binding args value=Returned (apply_event_write memory (sy_rehome other event),sy_rehome other event).
Proof.
  intros;unfold traced_runtime_memref_store in H|-*.
  destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_view_layout binding) as [view|];[|discriminate].
  destruct (runtime_store_value _ _) as [container|r| |r|r] eqn:E;cbn [bind_execution] in H|-*;try discriminate.
  eapply sy_memref_store_rehome;eassumption.
Qed.

(** The event of a traced store: a write of its view's allocation, at the view's byte offset. *)
Lemma sy_store_event : forall iw cfg context memory binding args value after event,
  traced_runtime_memref_store iw cfg context memory binding args value=Returned (after,event) ->
  exists view,runtime_view_layout binding=Some view /\ event_valid iw cfg memory event /\ event_mode event=WriteAccess /\
    event_allocation event=view_allocation view /\ event_width event=view_element view /\ event_owner event=context /\
    resolve_memref_access iw view args=Returned (event_offset event) /\ after=apply_event_write memory event.
Proof.
  intros iw cfg context memory binding args value after event Store.
  pose proof (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Store (fun id=>eq_refl)) as Replay;rewrite Store in Replay;injection Replay as Same.
  unfold traced_runtime_memref_store in Store;destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_view_layout binding) as [view|];[|discriminate].
  destruct (runtime_store_value _ _) as [container|r| |r|r];cbn [bind_execution] in Store;try discriminate.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Store) as [Valid [[Mode _] [Owner [Id [Width [_ Resolve]]]]]].
  exists view;auto 9.
Qed.

(** ** Cells *)
Lemma sy_written_cell : forall id offset value events memory,memory id<>None ->
  (forall event,In event events -> writes_cell event id offset=true -> nth_error (event_bytes event) (Z.to_nat (offset-event_offset event))=value) ->
  phase_cell (apply_writes memory events) id offset=if existsb (fun event=>writes_cell event id offset) events then value else phase_cell memory id offset.
Proof.
  intros id offset value;induction events as [|event events IH];intros memory Present Same;[reflexivity|].
  change (apply_writes memory (event::events)) with (apply_writes (write_event memory event) events);cbn [existsb].
  rewrite IH;[|intros Bad;apply Present,write_event_presence with (event:=event);exact Bad|intros other Member;apply Same;right;exact Member].
  rewrite write_event_cell;destruct (writes_cell event id offset) eqn:Writes;[|reflexivity].
  rewrite (Same _ (or_introl eq_refl) Writes);destruct (memory id);[destruct (existsb _ events);reflexivity|contradiction].
Qed.
Lemma sy_written_cell_other : forall id offset events memory,(forall event,In event events -> writes_cell event id offset=false) ->
  phase_cell (apply_writes memory events) id offset=phase_cell memory id offset.
Proof.
  intros id offset;induction events as [|event events IH];intros memory None_;[reflexivity|].
  change (apply_writes memory (event::events)) with (apply_writes (write_event memory event) events).
  rewrite IH by (intros other Member;apply None_;right;exact Member);rewrite write_event_cell,(None_ _ (or_introl eq_refl));reflexivity.
Qed.
