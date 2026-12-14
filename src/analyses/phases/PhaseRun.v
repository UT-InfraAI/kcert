(** * Barrier-free thread runs with recorded observations and cell-wise write semantics.
    A phase run is a finite sequence of actual thread steps, each paired with its
    actual access observation. Applying the recorded writes in order gives the run's
    final memory. Cell values depend only on the writes that cover the cell, so two
    event lists with the same covering writes agree on that cell. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding OperationalReplay ReferenceVisibility.
Import ListNotations.
Open Scope Z_scope.

Inductive phase_run iw cfg context : thread_control -> byte_memory -> list (option byte_access_event) ->
    thread_control -> byte_memory -> Prop :=
| PhaseRunNil : forall control memory, phase_run iw cfg context control memory [] control memory
| PhaseRunCons : forall control memory next next_memory observation rest final final_memory,
    step_thread iw cfg context control memory = Returned (next,next_memory) ->
    thread_access iw cfg context control memory = Returned observation ->
    phase_run iw cfg context next next_memory rest final final_memory ->
    phase_run iw cfg context control memory (observation::rest) final final_memory.

Definition observation_list (observation:option byte_access_event) :=
  match observation with Some event=>[event] | None=>[] end.
Definition run_events (steps:list (option byte_access_event)) := flat_map observation_list steps.

Definition write_event (memory:byte_memory) (event:byte_access_event) :=
  match event_mode event with ReadAccess=>memory | WriteAccess=>apply_event_write memory event end.
Definition apply_writes (memory:byte_memory) (events:list byte_access_event) := fold_left write_event events memory.

Lemma apply_writes_app : forall events others memory,
  apply_writes memory (events++others)=apply_writes (apply_writes memory events) others.
Proof. intros;unfold apply_writes;apply fold_left_app. Qed.
Lemma run_events_app : forall first second, run_events (first++second)=run_events first++run_events second.
Proof. intros;unfold run_events;apply flat_map_app. Qed.

(** ** Run structure *)
Lemma phase_run_nil_inv : forall iw cfg context control memory final final_memory,
  phase_run iw cfg context control memory [] final final_memory -> final=control /\ final_memory=memory.
Proof. intros;inversion H;subst;auto. Qed.
Lemma phase_run_cons_inv : forall iw cfg context control memory observation rest final final_memory,
  phase_run iw cfg context control memory (observation::rest) final final_memory -> exists next next_memory,
  step_thread iw cfg context control memory=Returned (next,next_memory) /\
  thread_access iw cfg context control memory=Returned observation /\
  phase_run iw cfg context next next_memory rest final final_memory.
Proof. intros;inversion H;subst;eauto. Qed.
Theorem phase_run_app : forall iw cfg context first second control memory final final_memory,
  phase_run iw cfg context control memory (first++second) final final_memory <->
  exists middle middle_memory,phase_run iw cfg context control memory first middle middle_memory /\
    phase_run iw cfg context middle middle_memory second final final_memory.
Proof.
  intros iw cfg context first;induction first as [|observation first IH];intros second control memory final final_memory;cbn [app];split.
  - intros Run;exists control,memory;split;[constructor|exact Run].
  - intros [middle [middle_memory [Run Rest]]];destruct (phase_run_nil_inv _ _ _ _ _ _ _ Run);subst;exact Rest.
  - intros Run;destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Run) as [next [next_memory [Step [Access Tail]]]].
    destruct (proj1 (IH second next next_memory final final_memory) Tail) as [middle [middle_memory [Left Right]]].
    exists middle,middle_memory;split;[econstructor;eassumption|exact Right].
  - intros [middle [middle_memory [Run Rest]]];destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Run) as [next [next_memory [Step [Access Tail]]]].
    econstructor;[exact Step|exact Access|apply (proj2 (IH second next next_memory final final_memory));eauto].
Qed.

Theorem phase_run_deterministic : forall iw cfg context control memory steps final final_memory other other_memory,
  phase_run iw cfg context control memory steps final final_memory ->
  phase_run iw cfg context control memory steps other other_memory -> final=other /\ final_memory=other_memory.
Proof.
  intros iw cfg context control memory steps final final_memory other other_memory Run;revert other other_memory.
  induction Run;intros other other_memory Other.
  - destruct (phase_run_nil_inv _ _ _ _ _ _ _ Other);subst;auto.
  - destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Other) as [n [nm [Step [_ Tail]]]].
    rewrite H in Step;injection Step as <- <-;apply IHRun;exact Tail.
Qed.

Lemma step_memory_writes : forall iw cfg context control memory next next_memory observation,
  step_thread iw cfg context control memory=Returned (next,next_memory) ->
  thread_access iw cfg context control memory=Returned observation ->
  next_memory=apply_writes memory (observation_list observation).
Proof.
  intros iw cfg context control memory next next_memory [event|] Step Access;cbn [observation_list apply_writes fold_left].
  - destruct (thread_access_effect _ _ _ _ _ _ _ _ Step Access) as [[Equal [Mode _]]|Write].
    + unfold write_event;rewrite Mode;exact Equal.
    + unfold write_event;rewrite (proj1 Write);symmetry;exact (write_event_effect_exact _ _ _ _ Write).
  - exact (thread_silent_memory _ _ _ _ _ _ _ Step Access).
Qed.
Theorem phase_run_memory : forall iw cfg context control memory steps final final_memory,
  phase_run iw cfg context control memory steps final final_memory -> final_memory=apply_writes memory (run_events steps).
Proof.
  intros iw cfg context control memory steps final final_memory Run;induction Run;[reflexivity|].
  cbn [run_events flat_map];fold (run_events rest);rewrite apply_writes_app.
  rewrite <-(step_memory_writes _ _ _ _ _ _ _ _ H H0);exact IHRun.
Qed.

Theorem phase_run_owner : forall iw cfg context control memory steps final final_memory event,
  phase_run iw cfg context control memory steps final final_memory -> In event (run_events steps) ->
  event_owner event=execution_access_context context.
Proof.
  intros iw cfg context control memory steps final final_memory event Run;induction Run;intros Member;[contradiction|].
  cbn [run_events flat_map] in Member;apply in_app_or in Member as [Here|Later];[|apply IHRun;exact Later].
  destruct observation as [access|];cbn in Here;[destruct Here as [<-|[]]|contradiction].
  exact (proj2 (thread_access_valid _ _ _ _ _ _ H0)).
Qed.

(** ** Headers are fixed by writes *)
Lemma write_event_headers : forall memory event,memory_headers_equal memory (write_event memory event).
Proof.
  intros memory event id;unfold write_event;destruct (event_mode event);[reflexivity|].
  unfold apply_event_write;destruct (memory (event_allocation event)) as [a|] eqn:Found;[|reflexivity].
  unfold replace_allocation;destruct (Nat.eqb id (event_allocation event)) eqn:Same;[|reflexivity].
  apply Nat.eqb_eq in Same;subst id;rewrite Found;reflexivity.
Qed.
Lemma memory_headers_equal_trans' : forall first second third,
  memory_headers_equal first second -> memory_headers_equal second third -> memory_headers_equal first third.
Proof. intros first second third A B id;rewrite A;exact (B id). Qed.
Theorem apply_writes_headers : forall events memory,memory_headers_equal memory (apply_writes memory events).
Proof.
  induction events as [|event events IH];intros memory;[intros id;reflexivity|].
  cbn [apply_writes fold_left];eapply memory_headers_equal_trans';[apply write_event_headers|apply IH].
Qed.

Theorem phase_run_events_valid : forall iw cfg context control memory steps final final_memory event,
  phase_run iw cfg context control memory steps final final_memory -> In event (run_events steps) ->
  event_valid iw cfg memory event.
Proof.
  intros iw cfg context control memory steps final final_memory event Run;induction Run;intros Member;[contradiction|].
  cbn [run_events flat_map] in Member;apply in_app_or in Member as [Here|Later].
  - destruct observation as [access|];cbn in Here;[destruct Here as [<-|[]]|contradiction].
    exact (proj1 (thread_access_valid _ _ _ _ _ _ H0)).
  - eapply event_valid_headers_equal;[|exact (IHRun Later)].
    rewrite (step_memory_writes _ _ _ _ _ _ _ _ H H0);intros id;symmetry;apply apply_writes_headers.
Qed.

(** ** Cell-wise semantics *)
Definition phase_cell (memory:byte_memory) id offset :=
  match memory id with Some a=>allocation_cells a offset | None=>None end.
Definition covers_cell (event:byte_access_event) id offset :=
  Nat.eqb (event_allocation event) id && (event_offset event <=? offset) &&
  (offset <? event_offset event+Z.of_nat (length (event_bytes event))).
Definition writes_cell (event:byte_access_event) id offset := access_writes event && covers_cell event id offset.
Definition cell_writes id offset events := filter (fun event=>writes_cell event id offset) events.

Lemma write_event_cell : forall memory event id offset,
  phase_cell (write_event memory event) id offset=
  if writes_cell event id offset then
    match memory id with Some _=>nth_error (event_bytes event) (Z.to_nat (offset-event_offset event)) | None=>None end
  else phase_cell memory id offset.
Proof.
  intros memory event id offset;unfold write_event,writes_cell,access_writes.
  destruct (event_mode event);cbn [andb];[reflexivity|].
  unfold covers_cell,apply_event_write,phase_cell.
  destruct (Nat.eqb (event_allocation event) id) eqn:Same;cbn [andb].
  - apply Nat.eqb_eq in Same;subst id.
    destruct (memory (event_allocation event)) as [a|] eqn:Found;[|rewrite Found;destruct (_&&_);reflexivity].
    rewrite replace_allocation_same;cbn [with_cells allocation_cells];unfold write_bytes;reflexivity.
  - destruct (memory (event_allocation event)) as [a|] eqn:Found;[|reflexivity].
    rewrite replace_allocation_other;[reflexivity|].
    intros Equal;subst id;rewrite Nat.eqb_refl in Same;discriminate.
Qed.
Lemma write_event_presence : forall memory event id,
  (memory id=None <-> write_event memory event id=None).
Proof.
  intros memory event id;pose proof (write_event_headers memory event id) as Header.
  destruct (memory id),(write_event memory event id);cbn in Header;split;intros;try discriminate;try reflexivity.
Qed.

Theorem apply_writes_cell_filter : forall events first second id offset,
  (first id=None <-> second id=None) -> phase_cell first id offset=phase_cell second id offset ->
  phase_cell (apply_writes first events) id offset=phase_cell (apply_writes second (cell_writes id offset events)) id offset.
Proof.
  induction events as [|event events IH];intros first second id offset Presence Cell;[exact Cell|].
  cbn [apply_writes fold_left cell_writes filter];fold (cell_writes id offset events).
  destruct (writes_cell event id offset) eqn:Writes;cbn [fold_left];fold (apply_writes (write_event first event) events).
  - fold (apply_writes (write_event second event) (cell_writes id offset events));apply IH.
    + rewrite <-!write_event_presence;exact Presence.
    + rewrite !write_event_cell,Writes.
      destruct (first id) eqn:F,(second id) eqn:S;try reflexivity;
        destruct Presence as [P Q];first [discriminate (Q eq_refl)|discriminate (P eq_refl)].
  - fold (apply_writes second (cell_writes id offset events));apply IH.
    + rewrite <-write_event_presence;exact Presence.
    + rewrite write_event_cell,Writes;exact Cell.
Qed.
Theorem apply_writes_same_cell_writes : forall first second memory id offset,
  cell_writes id offset first=cell_writes id offset second ->
  phase_cell (apply_writes memory first) id offset=phase_cell (apply_writes memory second) id offset.
Proof.
  intros first second memory id offset Same.
  rewrite (apply_writes_cell_filter first memory memory id offset (conj (fun x=>x) (fun x=>x)) eq_refl).
  rewrite (apply_writes_cell_filter second memory memory id offset (conj (fun x=>x) (fun x=>x)) eq_refl).
  rewrite Same;reflexivity.
Qed.
Lemma cell_writes_app : forall id offset first second,
  cell_writes id offset (first++second)=cell_writes id offset first++cell_writes id offset second.
Proof. intros;unfold cell_writes;apply filter_app. Qed.

(** Memory equivalence from fixed headers and equal cells. *)
Theorem cells_byte_memory_equiv : forall first second,
  memory_headers_equal first second -> (forall id offset,phase_cell first id offset=phase_cell second id offset) ->
  byte_memory_equiv first second.
Proof.
  intros first second Headers Cells id;specialize (Headers id);unfold phase_cell in Cells.
  destruct (first id) as [a|] eqn:A,(second id) as [b|] eqn:B;cbn [option_map] in Headers;try discriminate;[|exact I].
  split;[unfold allocation_header in *;injection Headers;intros;congruence|intros offset;specialize (Cells id offset);rewrite A,B in Cells;exact Cells].
Qed.
Theorem byte_memory_equiv_cells : forall first second id offset,
  byte_memory_equiv first second -> phase_cell first id offset=phase_cell second id offset.
Proof.
  intros first second id offset Equal;specialize (Equal id);unfold phase_cell.
  destruct (first id),(second id);try contradiction;[apply (proj2 Equal)|reflexivity].
Qed.
Theorem byte_memory_equiv_headers : forall first second,byte_memory_equiv first second -> memory_headers_equal first second.
Proof.
  intros first second Equal id;specialize (Equal id);destruct (first id),(second id);try contradiction;[|reflexivity].
  cbn;f_equal;exact (proj1 Equal).
Qed.

(** ** Reads depend only on the cells they cover *)
Lemma read_bytes_cells : forall count cells others offset,
  (forall address,offset<=address<offset+Z.of_nat count -> cells address=others address) ->
  read_bytes cells offset count=read_bytes others offset count.
Proof.
  induction count as [|count IH];intros cells others offset Same;[reflexivity|].
  cbn [read_bytes];rewrite (Same offset) by lia.
  destruct (others offset) as [byte|];[|reflexivity].
  destruct (byte_validb byte);[|reflexivity].
  rewrite (IH cells others (offset+1));[reflexivity|intros address Range;apply Same;lia].
Qed.
Theorem read_event_cells : forall iw cfg first second event,
  memory_headers_equal first second ->
  (forall offset,event_offset event<=offset<event_offset event+Z.of_nat (storage_bytes (event_width event)) ->
    phase_cell first (event_allocation event) offset=phase_cell second (event_allocation event) offset) ->
  read_event_effect iw cfg first event -> read_event_effect iw cfg second event.
Proof.
  intros iw cfg first second event Headers Cells [Mode [a [Found [Read Value]]]].
  split;[exact Mode|];specialize (Headers (event_allocation event));rewrite Found in Headers.
  destruct (second (event_allocation event)) as [b|] eqn:Other;[|discriminate].
  exists b;split;[reflexivity|];split;[|exact Value].
  rewrite <-Read;symmetry;apply read_bytes_cells;intros address Range.
  specialize (Cells address Range);unfold phase_cell in Cells;rewrite Found,Other in Cells;exact Cells.
Qed.

(** ** Covering writes conflict with valid accesses of the same cell *)
Theorem covering_events_conflict : forall iw cfg memory first second id offset,
  event_valid iw cfg memory first -> event_valid iw cfg memory second ->
  covers_cell first id offset=true -> covers_cell second id offset=true ->
  (event_mode first=WriteAccess \/ event_mode second=WriteAccess) -> byte_conflict first second.
Proof.
  intros iw cfg memory first second id offset [a [A [Ad [Ab [_ [_ [_ [_ [Al _]]]]]]]]] [b [B [Bd [Bb [_ [_ [_ [_ [Bl _]]]]]]]]] F S Mode.
  unfold covers_cell in F,S;rewrite !Bool.andb_true_iff,Nat.eqb_eq,Z.leb_le,Z.ltb_lt in F,S.
  destruct F as [[Fid Flo] Fhi],S as [[Sid Slo] Shi];subst id.
  rewrite Sid,A in B;injection B as <-.
  split;[congruence|split;[|exact Mode]].
  unfold intervals_overlap,event_end,event_address;rewrite Ab,Bb;rewrite <-Al;rewrite <-Bl;lia.
Qed.
