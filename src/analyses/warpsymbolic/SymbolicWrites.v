(** * Source and native writes as events
    The source stores are traced stores on memory with the snapshot's headers,
    so each is the event of the same store on the snapshot ([sy_stores_events]).
    A native store of the same place and value is that event under the native
    owner ([sy_nwrites_rehome]). [sy_match_spec]: the native writes of a group use
    every stored cell once. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext AccessEvents MemoryEquivalence AddressBinding OperationalReplay.
From Kcert.Analyses Require Import phases.PhaseRun warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning
  warpsymbolic.SymbolicCells warpsymbolic.SymbolicThread warpsymbolic.SymbolicStores.
Import ListNotations.
Open Scope Z_scope.

Lemma sy_rehome_self : forall event,sy_rehome (event_owner event) event=event.
Proof. intros [];reflexivity. Qed.
Lemma sy_eval_traced : forall iw cfg ctx memory binding args value next,
  eval_runtime_memref_store iw cfg ctx memory binding args value=Returned next ->
  exists event,traced_runtime_memref_store iw cfg ctx memory binding args value=Returned (next,event).
Proof.
  intros iw cfg ctx memory binding args value next Store;unfold eval_runtime_memref_store in Store.
  destruct (traced_runtime_memref_store iw cfg ctx memory binding args value) as [[m e]|r| |r|r];cbn in Store;try discriminate.
  injection Store as ->;exists e;reflexivity.
Qed.
Lemma sy_headers_sym : forall first second,memory_headers_equal first second -> memory_headers_equal second first.
Proof. intros first second Same id;symmetry;exact (Same id). Qed.
Lemma sy_store_headers : forall iw cfg ctx memory binding args value after event,
  traced_runtime_memref_store iw cfg ctx memory binding args value=Returned (after,event) -> memory_headers_equal memory after.
Proof.
  intros iw cfg ctx memory binding args value after event Store;destruct (sy_store_event _ _ _ _ _ _ _ _ _ Store) as [_ [_ [_ [Mode [_ [_ [_ [_ ->]]]]]]]].
  pose proof (write_event_headers memory event) as Headers;unfold write_event in Headers;rewrite Mode in Headers;exact Headers.
Qed.

(** ** Source stores *)
Definition sy_src_event cfg owner snapshot target (write:scalar_value*runtime_binding) event :=
  exists after,traced_runtime_memref_store Index64 cfg owner snapshot target [fst write] (snd write)=Returned (after,event).
Lemma sy_stores_events : forall cfg context target memory writes final snapshot,
  sy_stores cfg context target memory writes final -> memory_headers_equal snapshot memory ->
  exists events,Forall2 (sy_src_event cfg (execution_access_context context) snapshot target) writes events /\
    final=apply_writes memory events /\ memory_headers_equal snapshot final.
Proof.
  intros cfg context target memory writes final snapshot Stores;induction Stores as [memory|memory place stored middle writes final Store Rest IH];intros Headers.
  - exists [];split;[constructor|split;[reflexivity|exact Headers]].
  - destruct (sy_eval_traced _ _ _ _ _ _ _ _ Store) as [event Traced].
    pose proof (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Traced (fun id=>eq_refl)) as Self;rewrite Traced in Self;injection Self as Middle.
    destruct (sy_store_event _ _ _ _ _ _ _ _ _ Traced) as [_ [_ [_ [Mode _]]]].
    assert (HM:memory_headers_equal snapshot middle) by (eapply memory_headers_equal_trans';[exact Headers|exact (sy_store_headers _ _ _ _ _ _ _ _ _ Traced)]).
    destruct (IH HM) as [events [All [Final Last]]].
    exists (event::events);split;[constructor;[|exact All]|split;[|exact Last]].
    + exists (apply_event_write snapshot event);cbn [fst snd].
      exact (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Traced (sy_headers_sym _ _ Headers)).
    + change (apply_writes memory (event::events)) with (apply_writes (write_event memory event) events).
      unfold write_event;rewrite Mode,<-Middle;exact Final.
Qed.

(** ** Native stores of source values *)
Lemma sy_nwrites_rehome : forall cfg context target memory cw events final snapshot owner,
  sy_nwrites cfg context target memory cw events final -> memory_headers_equal snapshot memory ->
  (forall id allocation,snapshot id=Some allocation -> allocation_domain allocation=GlobalDomain) ->
  (forall write,In write cw -> exists after e,traced_runtime_memref_store Index64 cfg owner snapshot target [Bits Index (fst write)] (snd write)=Returned (after,e)) ->
  Forall2 (fun write event=>exists after e,traced_runtime_memref_store Index64 cfg owner snapshot target [Bits Index (fst write)] (snd write)=Returned (after,e) /\
    event=sy_rehome (execution_access_context context) e) cw events /\ memory_headers_equal snapshot final.
Proof.
  intros cfg context target memory cw events final snapshot owner Writes;
    induction Writes as [memory|memory place stored middle event writes events final Store Rest IH];intros Headers Global Source.
  - split;[constructor|exact Headers].
  - destruct (Source (place,stored) (or_introl eq_refl)) as [after [e Traced]];cbn [fst snd] in Traced.
    destruct (sy_store_event _ _ _ _ _ _ _ _ _ Traced) as [view [_ [[a [Found [Domain _]]] _]]].
    pose proof (sy_store_rehome _ _ _ (execution_access_context context) _ _ memory _ _ _ _ Traced Headers ltac:(rewrite Domain;exact (Global _ _ Found)))
      as Native;rewrite Store in Native;injection Native as Middle Same.
    assert (HM:memory_headers_equal snapshot middle) by (eapply memory_headers_equal_trans';[exact Headers|exact (sy_store_headers _ _ _ _ _ _ _ _ _ Store)]).
    destruct (IH HM Global (fun write Member=>Source write (or_intror Member))) as [All Last].
    split;[constructor;[exists after,e;split;[exact Traced|exact Same]|exact All]|exact Last].
Qed.

(** ** Matching writes and cells *)
Definition sy_key_of base (write:sy_value*sy_value) := match sy_offset base (fst write) with Some offset=>Some (Z.to_pos (offset+1)) | None=>None end.
Lemma sy_match_spec : forall base writes cells unused,sy_match base writes cells=Some unused ->
  (forall write,In write writes -> exists key,sy_key_of base write=Some key /\ PositiveMap.find key cells=Some write) /\
  NoDup (map (sy_key_of base) writes) /\
  (forall key cell,PositiveMap.find key cells=Some cell -> PositiveMap.find key unused=Some cell \/ exists write,In write writes /\ sy_key_of base write=Some key).
Proof.
  intros base;induction writes as [|[index value] writes IH];intros cells unused Match;cbn [sy_match] in Match.
  - injection Match as <-;split;[intros _ []|split;[constructor|intros key cell Found;left;exact Found]].
  - destruct (sy_offset base index) as [offset|] eqn:Offset;[|discriminate].
    set (key:=Z.to_pos (offset+1)) in *.
    destruct (PositiveMap.find key cells) as [[expected stored]|] eqn:Found;[|discriminate].
    destruct (sy_value_eqb index expected && sy_value_eqb value stored) eqn:Same;[|discriminate].
    apply Bool.andb_true_iff in Same as [Index Value];apply sy_value_eqb_spec in Index,Value;subst expected stored.
    destruct (IH _ _ Match) as [Members [Distinct Used]].
    assert (Key:sy_key_of base (index,value)=Some key) by (unfold sy_key_of;cbn [fst];rewrite Offset;reflexivity).
    split;[|split].
    + intros write [<-|Member];[exists key;split;[exact Key|exact Found]|].
      destruct (Members _ Member) as [other [Other Here]];exists other;split;[exact Other|].
      destruct (Pos.eq_dec other key) as [->|Different];[rewrite PositiveMap.grs in Here;discriminate|rewrite PositiveMap.gro in Here by exact Different;exact Here].
    + cbn [map];constructor;[|exact Distinct];rewrite Key;intros Bad;apply in_map_iff in Bad as [write [Same Member]].
      destruct (Members _ Member) as [other [Other Here]];rewrite Same in Other;injection Other as <-;rewrite PositiveMap.grs in Here;discriminate.
    + intros other cell Cell;destruct (Pos.eq_dec other key) as [->|Different];[right;exists (index,value);split;[left;reflexivity|exact Key]|].
      assert (Cell':PositiveMap.find other (PositiveMap.remove key cells)=Some cell) by (rewrite PositiveMap.gro by exact Different;exact Cell).
      destruct (Used _ _ Cell') as [Left|[write [Member Write]]];[left;exact Left|right;exists write;split;[right;exact Member|exact Write]].
Qed.
Lemma sy_match_all : forall base writes cells unused,sy_match base writes cells=Some unused -> PositiveMap.is_empty unused=true ->
  forall key cell,PositiveMap.find key cells=Some cell -> exists write,In write writes /\ sy_key_of base write=Some key.
Proof.
  intros base writes cells unused Match Empty key cell Found;destruct (proj2 (proj2 (sy_match_spec _ _ _ _ Match)) _ _ Found) as [Left|Right];[|exact Right].
  exfalso;pose proof (PositiveMap.is_empty_2 Empty) as Void;apply (Void key cell);apply PositiveMap.find_2;exact Left.
Qed.
Lemma sy_nodup_apart : forall A (first second:list A) x,NoDup (first++second) -> In x first -> In x second -> False.
Proof.
  intros A first;induction first as [|y first IH];intros second x Distinct One Two;[destruct One|].
  inversion Distinct as [|? ? Out Rest];subst;destruct One as [->|One];[apply Out,in_or_app;right;exact Two|exact (IH _ _ Rest One Two)].
Qed.
(** Two lanes that write cells of the same key are one lane. *)
Lemma sy_lanes_keys : forall A B (key:A->B) (lanes:list (sy_environment*list A)) first second a b left right,
  NoDup (map key (flat_map snd lanes)) -> nth_error lanes first=Some left -> nth_error lanes second=Some right ->
  In a (snd left) -> In b (snd right) -> key a=key b -> first=second.
Proof.
  intros A B key lanes;induction lanes as [|lane lanes IH];intros [|first] [|second] a b left right Distinct Left Right A' B' Same;
    try discriminate;cbn [flat_map nth_error] in *;rewrite map_app in Distinct.
  - reflexivity.
  - injection Left as <-;exfalso;apply (sy_nodup_apart _ _ _ (key a) Distinct);[apply in_map;exact A'|rewrite Same;apply in_map,in_flat_map;exists right;split;[exact (nth_error_In _ _ Right)|exact B']].
  - injection Right as <-;exfalso;apply (sy_nodup_apart _ _ _ (key b) Distinct);[apply in_map;exact B'|rewrite <-Same;apply in_map,in_flat_map;exists left;split;[exact (nth_error_In _ _ Left)|exact A']].
  - f_equal;apply (IH _ _ a b left right);[apply NoDup_app_remove_l in Distinct;exact Distinct|exact Left|exact Right|exact A'|exact B'|exact Same].
Qed.

(** ** Plain values mean the same at every block and group *)
Lemma sy_raw_plain : forall cfg owner snapshot entry atoms block group width groups block' group' width' groups' table value,sy_plainb value=true ->
  sy_raw cfg owner snapshot entry atoms block group width groups table value=sy_raw cfg owner snapshot entry atoms block' group' width' groups' table value.
Proof. intros;destruct value;try discriminate;reflexivity. Qed.
Lemma sy_means_plain : forall cfg owner snapshot entry atoms block group width groups block' group' width' groups' table value binding,sy_plainb value=true ->
  sy_means cfg owner snapshot entry atoms block group width groups table value binding ->
  sy_means cfg owner snapshot entry atoms block' group' width' groups' table value binding.
Proof. intros;destruct value;try discriminate;exact H0. Qed.
Lemma sy_cells_plain : forall cells key index value,sy_cells_plainb cells=true -> PositiveMap.find key cells=Some (index,value) ->
  sy_plainb index=true /\ sy_plainb value=true.
Proof.
  intros cells key index value Plain Found;unfold sy_cells_plainb in Plain;rewrite forallb_forall in Plain.
  pose proof (Plain _ (PositiveMap.elements_correct _ _ Found)) as Both;cbn [fst snd] in Both;apply Bool.andb_true_iff in Both;exact Both.
Qed.
