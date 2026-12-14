(** * Shared consequences of caller contracts.
    Allocation identities alone do not establish physical separation.
    The finite-memory check supplies the required allocation-range condition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory AccessEvents Ordering.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

Theorem input_contract_scalar_fact : forall iw cfg signature schema values entries requirement,
  input_contract_valid iw cfg signature schema values entries -> In requirement (contract_scalars schema) ->
  scalar_requirement_valid iw values requirement.
Proof. intros iw cfg signature schema values entries requirement [_ [_ [_ [_ [H _]]]]] Hin;apply Forall_forall with (x:=requirement) in H;assumption. Qed.
Theorem input_contract_buffer_fact : forall iw cfg signature schema values entries requirement,
  input_contract_valid iw cfg signature schema values entries -> In requirement (contract_buffers schema) ->
  buffer_requirement_valid iw values (listed_memory entries) (listed_bindings entries) requirement.
Proof. intros iw cfg signature schema values entries requirement [_ [_ [_ [_ [_ [H _]]]]]] Hin;apply Forall_forall with (x:=requirement) in H;assumption. Qed.
Theorem input_contract_separation_fact : forall iw cfg signature schema values entries pair,
  input_contract_valid iw cfg signature schema values entries -> In pair (contract_separations schema) ->
  argument_separation values pair.
Proof. intros iw cfg signature schema values entries pair [_ [_ [_ [_ [_ [_ H]]]]]] Hin;apply Forall_forall with (x:=pair) in H;assumption. Qed.

Theorem initialized_bytes_readable : forall count allocation start length offset,
  initialized_bytes allocation start length -> start<=offset -> offset+Z.of_nat count<=start+length ->
  exists bytes,read_bytes (allocation_cells allocation) offset count=Returned bytes.
Proof.
  induction count as [|count IH];intros allocation start length offset Hi Hlo Hhi.
  - exists [];reflexivity.
  - destruct (Hi (offset-start) ltac:(lia)) as [byte [E Hb]].
    replace (start+(offset-start)) with offset in E by ring.
    destruct (IH allocation start length (offset+1) Hi ltac:(lia) ltac:(lia)) as [bytes Er].
    exists (byte::bytes);cbn [read_bytes];rewrite E,(proj2 (byte_validb_spec _) Hb),Er;reflexivity.
Qed.

Definition event_within_memory (memory:byte_memory) event : Prop :=
  exists allocation,memory (event_allocation event)=Some allocation /\ allocation_live allocation=true /\
    event_domain event=allocation_domain allocation /\ event_base event=allocation_base allocation /\
    0<=event_offset event /\ event_offset event+Z.of_nat (storage_bytes (event_width event))<=allocation_size allocation.
Theorem separated_allocation_events_do_not_conflict : forall memory first second,
  allocations_disjoint memory -> event_allocation first<>event_allocation second ->
  event_within_memory memory first -> event_within_memory memory second -> ~byte_conflict first second.
Proof.
  intros memory first second Hdisjoint Hids [a [Ha [Hlivea [Hda [Hba [Hloa Hhia]]]]]]
    [b [Hb [Hliveb [Hdb [Hbb [Hlob Hhib]]]]]] [Hdomain [[Hbefore Hafter] _]].
  assert (Hallocdomain:allocation_domain a=allocation_domain b) by congruence.
  destruct (Hdisjoint _ _ _ _ Hids Ha Hb Hlivea Hliveb Hallocdomain).
  all:unfold event_end,event_address in Hbefore,Hafter;rewrite ?Hba,?Hbb in Hbefore,Hafter;lia.
Qed.
Theorem input_contract_events_do_not_conflict : forall iw cfg signature schema values entries pair first second,
  input_contract_valid iw cfg signature schema values entries -> In pair (contract_separations schema) ->
  (exists view,argument_view values (fst pair)=Some view /\ event_allocation first=view_allocation view) ->
  (exists view,argument_view values (snd pair)=Some view /\ event_allocation second=view_allocation view) ->
  event_within_memory (listed_memory entries) first -> event_within_memory (listed_memory entries) second ->
  ~byte_conflict first second.
Proof.
  intros iw cfg signature schema values entries pair first second Hi Hin [a [Ha Ea]] [b [Hb Eb]] Hfirst Hsecond.
  destruct (input_contract_separation_fact _ _ _ _ _ _ _ Hi Hin) as [a' [b' [Ha' [Hb' Hids]]]].
  rewrite Ha in Ha';inversion Ha';subst a';rewrite Hb in Hb';inversion Hb';subst b'.
  eapply separated_allocation_events_do_not_conflict;[eapply input_contract_memory_disjoint;exact Hi|congruence|exact Hfirst|exact Hsecond].
Qed.
