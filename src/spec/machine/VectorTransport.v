(** * Four-lane typed storage and scalar byte expansion.
    Lane order is memory order. A transport expands into scalar byte events;
    no indivisible sixteen-byte memory transition is asserted. *)
From Stdlib Require Import Lists.List Sorting.Permutation Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage TypedMemory MemoryEquivalence
  AccessEvents Trace Ordering ReferenceVisibility LaneReordering.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Record lane_four (A:Type) := {
  lane_zero:A;lane_one:A;lane_two:A;lane_three:A
}.
Arguments lane_zero {A} _.
Arguments lane_one {A} _.
Arguments lane_two {A} _.
Arguments lane_three {A} _.
Definition four_lanes {A} (lanes:lane_four A) :=
  [lane_zero lanes;lane_one lanes;lane_two lanes;lane_three lanes].
Definition map_four {A B} (f:A->B) (lanes:lane_four A) : lane_four B :=
  {|lane_zero:=f (lane_zero lanes);lane_one:=f (lane_one lanes);
    lane_two:=f (lane_two lanes);lane_three:=f (lane_three lanes)|}.

Theorem four_lanes_length : forall A (lanes:lane_four A),List.length (four_lanes lanes)=4%nat.
Proof. intros;reflexivity. Qed.
Theorem map_four_lanes : forall A B (f:A->B) lanes,four_lanes (map_four f lanes)=map f (four_lanes lanes).
Proof. intros;reflexivity. Qed.

Definition vector_four_kindb kind := storage_kind_eqb kind (IntegerStorage Store32) || storage_kind_eqb kind (FloatingStorage Binary32).
Theorem vector_four_kind_exact : forall kind,
  vector_four_kindb kind=true <-> kind=IntegerStorage Store32 \/ kind=FloatingStorage Binary32.
Proof. intros;unfold vector_four_kindb;rewrite Bool.orb_true_iff,!storage_kind_eqb_spec;tauto. Qed.

Record vector_four_value := {
  vector_four_kind:storage_kind;
  vector_four_bits:lane_four Z
}.
Definition vector_four_storage value := map_four
  (fun bits=>{|typed_storage_kind:=vector_four_kind value;typed_storage_bits:=bits|}) (vector_four_bits value).
Definition vector_four_valid value := vector_four_kindb (vector_four_kind value)=true /\
  Forall typed_storage_valid (four_lanes (vector_four_storage value)).
Definition vector_four_encode order value := List.concat
  (map (typed_storage_encode order) (four_lanes (vector_four_storage value))).

Theorem vector_four_storage_kind : forall value lane,
  In lane (four_lanes (vector_four_storage value)) -> typed_storage_kind lane=vector_four_kind value.
Proof.
  intros value lane H;unfold four_lanes,vector_four_storage,map_four in H;
    cbn in H;destruct H as [H|[H|[H|[H|H]]]];try contradiction;subst;reflexivity.
Qed.

Theorem vector_four_encode_length : forall order value,
  vector_four_valid value -> List.length (vector_four_encode order value)=16%nat.
Proof.
  intros order [kind [a b c d]] [Hkind Hvalid];cbn [vector_four_kind] in Hkind;apply vector_four_kind_exact in Hkind.
  unfold vector_four_encode,vector_four_storage,map_four,four_lanes;cbn [vector_four_kind vector_four_bits lane_zero lane_one lane_two lane_three map List.concat].
  rewrite !length_app,!typed_storage_encode_length;destruct Hkind as [->| ->];reflexivity.
Qed.

Theorem vector_four_encode_valid : forall order value,
  Forall byte_valid (vector_four_encode order value).
Proof.
  intros order [kind [a b c d]];unfold vector_four_encode,vector_four_storage,map_four,four_lanes;
    cbn [vector_four_kind vector_four_bits lane_zero lane_one lane_two lane_three map List.concat].
  rewrite !Forall_app;repeat split;try apply typed_storage_encode_valid;constructor.
Qed.

Theorem read_bytes_consecutive_expansion : forall first second cells offset,
  read_bytes cells offset (first+second)=
    bind_execution (read_bytes cells offset first) (fun prefix=>
      bind_execution (read_bytes cells (offset+Z.of_nat first) second)
        (fun suffix=>Returned (prefix++suffix))).
Proof.
  induction first as [|first IH];intros second cells offset.
  - cbn;replace (offset+0) with offset by ring;destruct (read_bytes cells offset second);reflexivity.
  - cbn [Nat.add read_bytes].
    destruct (cells offset) as [byte|];[|reflexivity].
    destruct (byte_validb byte);[|reflexivity].
    rewrite IH.
    replace (offset+1+Z.of_nat first) with (offset+Z.of_nat (S first)) by lia.
    destruct (read_bytes cells (offset+1) first) as [prefix|r| |r|r];cbn [bind_execution];try reflexivity.
    destruct (read_bytes cells (offset+Z.of_nat (S first)) second);reflexivity.
Qed.

Theorem write_bytes_consecutive_expansion : forall cells offset first second address,
  write_bytes (write_bytes cells offset first) (offset+Z.of_nat (List.length first)) second address=
  write_bytes cells offset (first++second) address.
Proof.
  intros cells offset first second address.
  destruct (Z_lt_ge_dec address offset) as [Hbefore|Hstart].
  - rewrite !write_bytes_frame;try (left;lia);reflexivity.
  - destruct (Z_lt_ge_dec address (offset+Z.of_nat (List.length first))) as [Hinfirst|Hsecond].
    + rewrite write_bytes_frame by (left;lia).
      assert (Estart:(offset <=? address)=true) by (apply Z.leb_le;lia).
      assert (Efirst:(address <? offset+Z.of_nat (List.length first))=true) by (apply Z.ltb_lt;exact Hinfirst).
      assert (Ewhole:(address <? offset+Z.of_nat (List.length (first++second)))=true).
      { apply Z.ltb_lt;rewrite length_app,Nat2Z.inj_add;lia. }
      unfold write_bytes;rewrite Estart,Efirst,Ewhole;cbn [andb].
      rewrite nth_error_app1;[reflexivity|apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia].
    + destruct (Z_lt_ge_dec address (offset+Z.of_nat (List.length first)+Z.of_nat (List.length second))) as [Hinsecond|Hafter].
      * assert (Estart:(offset <=? address)=true) by (apply Z.leb_le;lia).
        assert (Esecond:(offset+Z.of_nat (List.length first) <=? address)=true) by (apply Z.leb_le;lia).
        assert (Esecondend:(address <? offset+Z.of_nat (List.length first)+Z.of_nat (List.length second))=true)
          by (apply Z.ltb_lt;exact Hinsecond).
        assert (Ewhole:(address <? offset+Z.of_nat (List.length (first++second)))=true).
        { apply Z.ltb_lt;rewrite length_app,Nat2Z.inj_add;lia. }
        unfold write_bytes;rewrite Estart,Esecond,Esecondend,Ewhole;cbn [andb].
        rewrite nth_error_app2.
        -- f_equal;apply Nat2Z.inj;rewrite Nat2Z.inj_sub;try (apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;lia).
           rewrite !Z2Nat.id by lia;lia.
        -- apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;lia.
      * rewrite !write_bytes_frame;try (right;try rewrite length_app,Nat2Z.inj_add;lia);reflexivity.
Qed.

Theorem write_bytes_four_consecutive_expansion : forall cells offset a b c d address,
  write_bytes
    (write_bytes
      (write_bytes (write_bytes cells offset a) (offset+Z.of_nat (List.length a)) b)
      (offset+Z.of_nat (List.length (a++b))) c)
    (offset+Z.of_nat (List.length ((a++b)++c))) d address=
  write_bytes cells offset (((a++b)++c)++d) address.
Proof.
  intros cells offset a b c d address.
  transitivity (write_bytes
    (write_bytes (write_bytes cells offset (a++b))
      (offset+Z.of_nat (List.length (a++b))) c)
    (offset+Z.of_nat (List.length ((a++b)++c))) d address).
  - apply write_bytes_equiv;intro next;apply write_bytes_equiv;intro next'.
    apply write_bytes_consecutive_expansion.
  - transitivity (write_bytes (write_bytes cells offset ((a++b)++c))
      (offset+Z.of_nat (List.length ((a++b)++c))) d address).
    + apply write_bytes_equiv;intro next;apply write_bytes_consecutive_expansion.
    + apply write_bytes_consecutive_expansion.
Qed.

Definition vector_four_write_cells order cells offset value :=
  let lanes:=vector_four_storage value in
  write_bytes (write_bytes (write_bytes (write_bytes cells offset
    (typed_storage_encode order (lane_zero lanes))) (offset+4)
    (typed_storage_encode order (lane_one lanes))) (offset+8)
    (typed_storage_encode order (lane_two lanes))) (offset+12)
    (typed_storage_encode order (lane_three lanes)).

Theorem vector_four_store_byte_expansion : forall order cells offset value address,
  vector_four_valid value ->
  vector_four_write_cells order cells offset value address=
    write_bytes cells offset (vector_four_encode order value) address.
Proof.
  intros order cells offset [kind [a b c d]] address [Hkind Hvalid];cbn [vector_four_kind] in Hkind.
  apply vector_four_kind_exact in Hkind;destruct Hkind as [->| ->].
  all:unfold vector_four_write_cells,vector_four_encode,vector_four_storage,map_four,four_lanes;
    cbn [vector_four_kind vector_four_bits lane_zero lane_one lane_two lane_three map List.concat].
  all:repeat rewrite app_nil_r.
  all:match goal with |- write_bytes (write_bytes (write_bytes (write_bytes ?cells ?offset ?a) _ ?b) _ ?c) _ ?d ?address=_=>
    replace (offset+4) with (offset+Z.of_nat (List.length a)) by (rewrite typed_storage_encode_length;reflexivity);
    replace (offset+8) with (offset+Z.of_nat (List.length (a++b))) by (rewrite length_app,!typed_storage_encode_length;reflexivity);
    replace (offset+12) with (offset+Z.of_nat (List.length ((a++b)++c))) by (rewrite !length_app,!typed_storage_encode_length;reflexivity);
    rewrite write_bytes_four_consecutive_expansion
  end.
  all:rewrite !app_assoc;reflexivity.
Qed.

Theorem vector_four_store_frame : forall order cells offset value address,
  vector_four_valid value -> address<offset \/ offset+16<=address ->
  vector_four_write_cells order cells offset value address=cells address.
Proof.
  intros;rewrite vector_four_store_byte_expansion by exact H;apply write_bytes_frame;
    rewrite vector_four_encode_length by exact H;exact H0.
Qed.

Definition vector_four_load_scalar_expansion iw cfg ctx memory id offset kind :=
  bind_execution (eval_typed_byte_load iw cfg ctx memory id offset kind) (fun a=>
  bind_execution (eval_typed_byte_load iw cfg ctx memory id (offset+4) kind) (fun b=>
  bind_execution (eval_typed_byte_load iw cfg ctx memory id (offset+8) kind) (fun c=>
  bind_execution (eval_typed_byte_load iw cfg ctx memory id (offset+12) kind) (fun d=>
    Returned {|vector_four_kind:=kind;vector_four_bits:=
      {|lane_zero:=typed_storage_bits a;lane_one:=typed_storage_bits b;
        lane_two:=typed_storage_bits c;lane_three:=typed_storage_bits d|}|})))) .

Theorem vector_four_load_lane_correspondence : forall iw cfg ctx memory id offset kind value,
  vector_four_kindb kind=true ->
  vector_four_load_scalar_expansion iw cfg ctx memory id offset kind=Returned value ->
  vector_four_valid value /\
  forall lane,In lane (four_lanes (vector_four_storage value)) ->
    exists lane_offset,In lane_offset [0;4;8;12] /\
      eval_typed_byte_load iw cfg ctx memory id (offset+lane_offset) kind=Returned lane.
Proof.
  intros iw cfg ctx memory id offset kind value Hkind E.
  unfold vector_four_load_scalar_expansion in E.
  destruct (eval_typed_byte_load iw cfg ctx memory id offset kind) as [a|r| |r|r] eqn:Ea;cbn [bind_execution] in E;try discriminate.
  destruct (eval_typed_byte_load iw cfg ctx memory id (offset+4) kind) as [b|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
  destruct (eval_typed_byte_load iw cfg ctx memory id (offset+8) kind) as [c|r| |r|r] eqn:Ec;cbn [bind_execution] in E;try discriminate.
  destruct (eval_typed_byte_load iw cfg ctx memory id (offset+12) kind) as [d|r| |r|r] eqn:Ed;cbn [bind_execution] in E;try discriminate.
  pose proof (typed_byte_load_valid _ _ _ _ _ _ _ _ Ea) as Ha.
  pose proof (typed_byte_load_valid _ _ _ _ _ _ _ _ Eb) as Hb.
  pose proof (typed_byte_load_valid _ _ _ _ _ _ _ _ Ec) as Hc.
  pose proof (typed_byte_load_valid _ _ _ _ _ _ _ _ Ed) as Hd.
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ea) as [Hka _].
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Eb) as [Hkb _].
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ec) as [Hkc _].
  pose proof (proj1 (typed_byte_load_spec _ _ _ _ _ _ _ _) Ed) as [Hkd _].
  destruct a as [ka ra],b as [kb rb],c as [kc rc],d as [kd rd];cbn in Hka,Hkb,Hkc,Hkd;subst ka kb kc kd.
  inversion E;subst value;clear E;split.
  - split;[exact Hkind|];unfold four_lanes,vector_four_storage,map_four;cbn.
    constructor;[exact Ha|];constructor;[exact Hb|];constructor;[exact Hc|];constructor;[exact Hd|constructor].
  - intros lane Hin;cbn [four_lanes vector_four_storage map_four vector_four_kind vector_four_bits
      lane_zero lane_one lane_two lane_three] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|Hin]]]];try contradiction;subst lane.
    + exists 0;split;[left;reflexivity|replace (offset+0) with offset by ring;exact Ea].
    + exists 4;split;[right;left;reflexivity|exact Eb].
    + exists 8;split;[right;right;left;reflexivity|exact Ec].
    + exists 12;split;[right;right;right;left;reflexivity|exact Ed].
Qed.

Theorem vector_four_floating_lane_bits : forall value,
  vector_four_kind value=FloatingStorage Binary32 ->
  map (fun lane=>FloatBits Binary32 (typed_storage_bits lane))
    (four_lanes (vector_four_storage value))=
  map (FloatBits Binary32) (four_lanes (vector_four_bits value)).
Proof. intros;destruct value as [kind [a b c d]];reflexivity. Qed.

Theorem vector_four_lane_access_bounds : forall cfg ctx mode allocation offset kind,
  vector_four_kindb kind=true ->
  byte_access_valid cfg ctx mode allocation offset (storage_representation kind) ->
  byte_access_valid cfg ctx mode allocation (offset+12) (storage_representation kind) ->
  0<=offset /\ offset+16<=allocation_size allocation.
Proof.
  intros cfg ctx mode allocation offset kind Hkind Hfirst Hlast.
  apply vector_four_kind_exact in Hkind;destruct Hkind as [->| ->];
    unfold byte_access_valid in Hfirst,Hlast;cbn in Hfirst,Hlast;tauto || lia.
Qed.

(** A hardware element order can be any permutation. Independence preserves
    each source lane's event order and reference memory observation. *)
Definition vector_four_element_indices : list Z := [0;1;2;3].
Definition vector_four_permitted_element_order order := Permutation vector_four_element_indices order.
Definition vector_four_independent_elements (element:Z->lane_access) :=
  forall first second,In first vector_four_element_indices -> In second vector_four_element_indices -> first<>second ->
    access_lane (element first)<>access_lane (element second) /\
    ~byte_conflict (lane_event (element first)) (lane_event (element second)).

Theorem indexed_lane_permutation : forall (element:Z->lane_access) indices order,
  Permutation indices order ->
  (forall first second,In first indices -> In second indices -> first<>second ->
    access_lane (element first)<>access_lane (element second) /\
    ~byte_conflict (lane_event (element first)) (lane_event (element second))) ->
  lane_reordering (map element indices) (map element order).
Proof.
  intros element indices order Hperm;induction Hperm;intro Hind.
  - constructor.
  - cbn;change (lane_reordering ([element x]++map element l) ([element x]++map element l')).
    apply lane_reordering_prefix;apply IHHperm;intros first second Hfirst Hsecond Hneq.
    apply Hind;[right;exact Hfirst|right;exact Hsecond|exact Hneq].
  - destruct (Z.eq_dec x y) as [E|E];[subst;constructor|].
    destruct (Hind y x (or_introl eq_refl) (or_intror (or_introl eq_refl)) ltac:(congruence)) as [Hlane Hconf].
    exact (LaneSwap [] (map element l) (element y) (element x) Hlane Hconf).
  - eapply LaneTrans.
    + apply IHHperm1;exact Hind.
    + apply IHHperm2;intros first second Hfirst Hsecond Hneq.
      apply Hind;[eapply Permutation_in;[apply Permutation_sym;exact Hperm1|exact Hfirst]| |exact Hneq].
      eapply Permutation_in;[apply Permutation_sym;exact Hperm1|exact Hsecond].
Qed.

Theorem vector_four_element_order_correspondence : forall element order,
  vector_four_independent_elements element -> vector_four_permitted_element_order order ->
  lane_reordering (map element vector_four_element_indices) (map element order).
Proof. intros;eapply indexed_lane_permutation;[exact H0|exact H]. Qed.

Theorem vector_four_element_order_preserves_lanes : forall element order source_lane,
  vector_four_independent_elements element -> vector_four_permitted_element_order order ->
  logical_lane_projection source_lane (map element vector_four_element_indices)=
    logical_lane_projection source_lane (map element order).
Proof. intros;apply lane_reordering_projection;apply vector_four_element_order_correspondence;assumption. Qed.

Theorem vector_four_element_order_reference : forall iw cfg element order memory next,
  vector_four_independent_elements element -> vector_four_permitted_element_order order ->
  reference_trace iw cfg memory (erase_lane_events (map element vector_four_element_indices)) next ->
  exists final,reference_trace iw cfg memory (erase_lane_events (map element order)) final /\ byte_memory_equiv next final.
Proof. intros;eapply lane_reordering_reference;[apply vector_four_element_order_correspondence;assumption|exact H1]. Qed.
