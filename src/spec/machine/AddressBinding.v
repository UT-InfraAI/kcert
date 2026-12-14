(** * One checked canonical virtual mapping for each referenced allocation
    Ordinary descriptor aliases share this mapping. Device translation remains
    an explicit conformance premise; alias-proxy operations are excluded. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Ordering Trace MemoryEquivalence.
Import ListNotations.
Open Scope Z_scope.

Record allocation_mapping := { mapping_allocation : nat; mapping_virtual_base : Z }.
Definition mapping_ids (mappings : list allocation_mapping) := map mapping_allocation mappings.
Fixpoint mapping_ids_distinctb (ids : list nat) := match ids with
  | [] => true | id::rest => negb (existsb (Nat.eqb id) rest) && mapping_ids_distinctb rest end.
Lemma mapping_ids_distinctb_spec : forall ids, mapping_ids_distinctb ids = true <-> NoDup ids.
Proof.
  induction ids as [|id ids IH]; cbn.
  - split; intros; constructor.
  - rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
    assert (E : existsb (Nat.eqb id) ids = false <-> ~ In id ids).
    { split.
      - intros H Hin. assert (existsb (Nat.eqb id) ids = true).
        { apply existsb_exists. exists id. split; [exact Hin|apply Nat.eqb_refl]. } congruence.
      - intros H. destruct (existsb (Nat.eqb id) ids) eqn:Eb; [|reflexivity].
        apply existsb_exists in Eb as [x [Hin He]]. apply Nat.eqb_eq in He. subst. contradiction. }
    rewrite E. split; [intros [Hn Hd]; constructor; assumption|intros H; inversion H; auto].
Qed.
Definition mapping_alignmentb cfg a binding := forallb (fun width =>
  (0 <? config_alignment cfg width) &&
  ((mapping_virtual_base binding-allocation_base a) mod config_alignment cfg width =? 0)) [Store8;Store16;Store32;Store64].
Definition mapping_alignment cfg a binding : Prop := forall width,
  0 < config_alignment cfg width /\ (mapping_virtual_base binding-allocation_base a) mod config_alignment cfg width = 0.
Lemma mapping_alignmentb_spec : forall cfg a binding,
  mapping_alignmentb cfg a binding = true <-> mapping_alignment cfg a binding.
Proof.
  intros. unfold mapping_alignmentb,mapping_alignment. rewrite forallb_forall.
  split.
  - intros H width. specialize (H width). rewrite Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq in H.
    apply H. destruct width; cbn; auto.
  - intros H width _. rewrite Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq. apply H.
Qed.
Definition mapping_valid cfg (m : byte_memory) binding : Prop := exists a,
  m (mapping_allocation binding) = Some a /\ allocation_valid cfg a /\ allocation_live a = true /\
  0 <= mapping_virtual_base binding < address_capacity cfg (allocation_domain a) /\
  mapping_virtual_base binding + allocation_size a <= address_capacity cfg (allocation_domain a) /\ mapping_alignment cfg a binding.
Definition mapping_validb cfg (m : byte_memory) binding := match m (mapping_allocation binding) with
  | None => false | Some a => allocation_validb cfg a && allocation_live a &&
    (0 <=? mapping_virtual_base binding) && (mapping_virtual_base binding <? address_capacity cfg (allocation_domain a)) &&
    (mapping_virtual_base binding + allocation_size a <=? address_capacity cfg (allocation_domain a)) && mapping_alignmentb cfg a binding end.
Lemma mapping_validb_spec : forall cfg m binding, mapping_validb cfg m binding = true <-> mapping_valid cfg m binding.
Proof.
  intros. unfold mapping_validb,mapping_valid. destruct (m (mapping_allocation binding)) as [a|] eqn:E.
  - rewrite !Bool.andb_true_iff,allocation_validb_spec,!Z.leb_le,Z.ltb_lt,mapping_alignmentb_spec.
    split; [intros; exists a; split; [reflexivity|tauto]|intros [b [Hb Hrest]]; inversion Hb; subst; tauto].
  - split; [discriminate|intros [a [Ha _]]; discriminate].
Qed.
Definition mapping_pair_disjoint (m : byte_memory) p q : Prop := exists a b,
  m (mapping_allocation p) = Some a /\ m (mapping_allocation q) = Some b /\
  (allocation_domain a <> allocation_domain b \/
    ((allocation_base a+allocation_size a <= allocation_base b \/ allocation_base b+allocation_size b <= allocation_base a) /\
     (mapping_virtual_base p+allocation_size a <= mapping_virtual_base q \/ mapping_virtual_base q+allocation_size b <= mapping_virtual_base p))).
Definition mapping_pair_disjointb (m : byte_memory) p q :=
  match m (mapping_allocation p),m (mapping_allocation q) with
  | Some a,Some b => negb (domain_eqb (allocation_domain a) (allocation_domain b)) ||
    (((allocation_base a+allocation_size a <=? allocation_base b) || (allocation_base b+allocation_size b <=? allocation_base a)) &&
     ((mapping_virtual_base p+allocation_size a <=? mapping_virtual_base q) || (mapping_virtual_base q+allocation_size b <=? mapping_virtual_base p)))
  | _,_ => false end.
Lemma mapping_pair_disjointb_spec : forall m p q, mapping_pair_disjointb m p q = true <-> mapping_pair_disjoint m p q.
Proof.
  intros. unfold mapping_pair_disjointb,mapping_pair_disjoint.
  destruct (m (mapping_allocation p)) as [a|] eqn:Ep; destruct (m (mapping_allocation q)) as [b|] eqn:Eq.
  - assert (Ed : negb (domain_eqb (allocation_domain a) (allocation_domain b)) = true <-> allocation_domain a <> allocation_domain b).
    { rewrite Bool.negb_true_iff. split.
      - intros H E. pose proof (proj2 (domain_eqb_spec _ _) E). congruence.
      - intros H. destruct (domain_eqb (allocation_domain a) (allocation_domain b)) eqn:E; [|reflexivity]. apply domain_eqb_spec in E. contradiction. }
    rewrite Bool.orb_true_iff,Ed,Bool.andb_true_iff,!Bool.orb_true_iff,!Z.leb_le.
    split; [intros; exists a,b; auto|intros [x [y [Ex [Ey Hr]]]]; inversion Ex; inversion Ey; subst; exact Hr].
  - split; [discriminate|intros [x [y [_ [H _]]]]; discriminate].
  - split; [discriminate|intros [x [y [H _]]]; discriminate].
  - split; [discriminate|intros [x [y [H _]]]; discriminate].
Qed.
Lemma mapping_pair_disjoint_sym : forall m p q, mapping_pair_disjoint m p q -> mapping_pair_disjoint m q p.
Proof. intros m p q [a [b [Ha [Hb Hrest]]]]. exists b,a. split; [exact Hb|]. split; [exact Ha|]. intuition congruence. Qed.
Fixpoint mappings_pairwiseb m mappings := match mappings with
  | [] => true | p::rest => forallb (mapping_pair_disjointb m p) rest && mappings_pairwiseb m rest end.
Fixpoint mappings_pairwise m (mappings : list allocation_mapping) : Prop := match mappings with
  | [] => True | p::rest => Forall (mapping_pair_disjoint m p) rest /\ mappings_pairwise m rest end.
Lemma mappings_pairwiseb_spec : forall m mappings, mappings_pairwiseb m mappings = true <-> mappings_pairwise m mappings.
Proof.
  intros m mappings. induction mappings as [|p rest IH]; cbn; [tauto|].
  rewrite Bool.andb_true_iff,IH,forallb_forall,Forall_forall.
  setoid_rewrite mapping_pair_disjointb_spec. tauto.
Qed.
Lemma mappings_pairwise_separate : forall m mappings,
  mappings_pairwise m mappings -> forall p q, In p mappings -> In q mappings ->
  mapping_allocation p <> mapping_allocation q -> mapping_pair_disjoint m p q.
Proof.
  intros m mappings. induction mappings as [|head rest IH]; cbn; intros H p q Hp Hq Hneq; [contradiction|].
  destruct H as [Hhead Hrest]. rewrite Forall_forall in Hhead. destruct Hp as [Hp|Hp],Hq as [Hq|Hq]; subst; try contradiction.
  - apply Hhead. exact Hq.
  - apply mapping_pair_disjoint_sym. apply Hhead. exact Hp.
  - eapply IH; eauto.
Qed.
Definition canonical_bindings_valid cfg m mappings : Prop :=
  NoDup (mapping_ids mappings) /\ Forall (mapping_valid cfg m) mappings /\ mappings_pairwise m mappings.
Definition check_canonical_bindings cfg m mappings :=
  mapping_ids_distinctb (mapping_ids mappings) && forallb (mapping_validb cfg m) mappings && mappings_pairwiseb m mappings.
Theorem check_canonical_bindings_spec : forall cfg m mappings,
  check_canonical_bindings cfg m mappings = true <-> canonical_bindings_valid cfg m mappings.
Proof.
  intros. unfold check_canonical_bindings,canonical_bindings_valid.
  rewrite !Bool.andb_true_iff,mapping_ids_distinctb_spec,mappings_pairwiseb_spec,forallb_forall,Forall_forall.
  setoid_rewrite mapping_validb_spec. tauto.
Qed.
Definition bindings_cover (m : byte_memory) mappings : Prop := forall id a,
  m id = Some a -> allocation_live a = true -> exists binding, In binding mappings /\ mapping_allocation binding = id.
Theorem canonical_bindings_allocations_disjoint : forall cfg m mappings,
  canonical_bindings_valid cfg m mappings -> bindings_cover m mappings -> allocations_disjoint m.
Proof.
  intros cfg m mappings [_ [_ Hpairs]] Hcover i j a b Hneq Ha Hb Hal Hbl Hdomain.
  destruct (Hcover _ _ Ha Hal) as [p [Hp Hpi]]. destruct (Hcover _ _ Hb Hbl) as [q [Hq Hqj]].
  destruct (mappings_pairwise_separate _ _ Hpairs p q Hp Hq) as [x [y [Hx [Hy Hr]]]]; [congruence|].
  rewrite Hpi,Ha in Hx. rewrite Hqj,Hb in Hy. inversion Hx; inversion Hy; subst x y.
  destruct Hr as [Hdiff|[Hphysical _]]; [contradiction|exact Hphysical].
Qed.
Fixpoint lookup_mapping id mappings := match mappings with
  | [] => None | binding::rest => if Nat.eqb id (mapping_allocation binding) then Some binding else lookup_mapping id rest end.
Lemma lookup_mapping_in : forall mappings id binding,
  lookup_mapping id mappings = Some binding -> In binding mappings /\ mapping_allocation binding = id.
Proof.
  induction mappings as [|head rest IH]; intros id binding H; cbn in H; [discriminate|].
  destruct (Nat.eqb id (mapping_allocation head)) eqn:E.
  - inversion H; subst. apply Nat.eqb_eq in E. split; [left; reflexivity|symmetry; exact E].
  - destruct (IH _ _ H) as [Hin Hid]. split; [right; exact Hin|exact Hid].
Qed.
Lemma mapping_ids_unique : forall mappings p q,
  NoDup (mapping_ids mappings) -> In p mappings -> In q mappings ->
  mapping_allocation p = mapping_allocation q -> p=q.
Proof.
  induction mappings as [|head rest IH]; intros p q Hids Hp Hq E; cbn in Hp,Hq; [contradiction|].
  inversion Hids as [|id ids Hnot Htail]; subst. destruct Hp as [Hp|Hp],Hq as [Hq|Hq]; subst.
  - reflexivity.
  - exfalso. apply Hnot. unfold mapping_ids. rewrite E. apply in_map. exact Hq.
  - exfalso. apply Hnot. unfold mapping_ids. rewrite <- E. apply in_map. exact Hp.
  - eapply IH; eauto.
Qed.
Theorem canonical_mapping_unique : forall cfg m mappings p q,
  canonical_bindings_valid cfg m mappings -> In p mappings -> In q mappings ->
  mapping_allocation p = mapping_allocation q -> p=q.
Proof. intros cfg m mappings p q [Hids _] Hp Hq E. eapply mapping_ids_unique; eauto. Qed.
Definition native_event_address mappings e : option Z :=
  match lookup_mapping (event_allocation e) mappings with
  | None => None | Some binding => Some (mapping_virtual_base binding+event_offset e) end.
Lemma native_event_mapping : forall mappings e address,
  native_event_address mappings e = Some address -> exists binding,
  lookup_mapping (event_allocation e) mappings = Some binding /\
  In binding mappings /\ mapping_allocation binding = event_allocation e /\
  address = mapping_virtual_base binding+event_offset e.
Proof.
  intros mappings e address H. unfold native_event_address in H.
  destruct (lookup_mapping _ _) as [binding|] eqn:E; [|discriminate]. inversion H; subst address.
  destruct (lookup_mapping_in _ _ _ E) as [Hin Hid]. exists binding. auto.
Qed.
Theorem native_event_address_safe : forall iw cfg m mappings e address,
  canonical_bindings_valid cfg m mappings -> event_valid iw cfg m e -> native_event_address mappings e = Some address ->
  0 <= address < address_capacity cfg (event_domain e) /\
  address+Z.of_nat (storage_bytes (event_width e)) <= address_capacity cfg (event_domain e) /\
  address mod config_alignment cfg (event_width e) = 0.
Proof.
  intros iw cfg m mappings e address [_ [Hbindings _]] [a [Ha [Ed [Eb [_ [Haccess _]]]]]] Hnative.
  destruct (native_event_mapping _ _ _ Hnative) as [binding [Hlookup [Hin [Hid Eaddress]]]].
  rewrite Forall_forall in Hbindings. specialize (Hbindings binding Hin).
  destruct Hbindings as [before [Hbefore [_ [_ [Hrange [Hend Halign]]]]]].
  rewrite Hid,Ha in Hbefore. inversion Hbefore; subst before.
  destruct Haccess as [_ [_ [_ [Hoffset [Hbounds [Hpositive Hphysical]]]]]].
  specialize (Halign (event_width e)) as [_ Hshift].
  rewrite Ed,Eaddress. split.
  - destruct (event_width e); cbn in *; lia.
  - split; [lia|].
    replace (mapping_virtual_base binding+event_offset e) with
      ((allocation_base a+event_offset e)+(mapping_virtual_base binding-allocation_base a)) by ring.
    rewrite Z.add_mod by lia. rewrite Hphysical,Hshift. reflexivity.
Qed.
Definition canonical_translation_conforms (m : byte_memory) mappings
    (translate : memory_domain -> Z -> option Z) : Prop :=
  forall binding a offset, In binding mappings -> m (mapping_allocation binding) = Some a ->
  0 <= offset < allocation_size a ->
  translate (allocation_domain a) (mapping_virtual_base binding+offset) = Some (allocation_base a+offset).
Theorem canonical_event_byte_translation : forall iw cfg m mappings translate e address byte,
  canonical_translation_conforms m mappings translate -> event_valid iw cfg m e ->
  native_event_address mappings e = Some address ->
  0 <= byte < Z.of_nat (storage_bytes (event_width e)) ->
  translate (event_domain e) (address+byte) = Some (event_address e+byte).
Proof.
  intros iw cfg m mappings translate e address byte Htranslate [a [Ha [Ed [Eb [_ [Haccess _]]]]]] Hnative Hbyte.
  destruct (native_event_mapping _ _ _ Hnative) as [binding [Hlookup [Hin [Hid Eaddress]]]].
  destruct Haccess as [_ [_ [_ [Hoffset [Hbound _]]]]].
  unfold event_address. rewrite Ed,Eb,Eaddress.
  replace (mapping_virtual_base binding+event_offset e+byte) with
    (mapping_virtual_base binding+(event_offset e+byte)) by ring.
  replace (allocation_base a+event_offset e+byte) with (allocation_base a+(event_offset e+byte)) by ring.
  eapply Htranslate; [exact Hin|rewrite Hid; exact Ha|lia].
Qed.
Theorem canonical_alias_byte_address : forall iw cfg m mappings e f ea fa i j,
  event_valid iw cfg m e -> event_valid iw cfg m f -> event_allocation e = event_allocation f ->
  native_event_address mappings e = Some ea -> native_event_address mappings f = Some fa ->
  event_address e+i = event_address f+j -> ea+i=fa+j.
Proof.
  intros iw cfg m mappings e f ea fa i j [a [Ha [_ [Ebase _]]]] [b [Hb [_ [Fbase _]]]] Hid He Hf Hphysical.
  destruct (native_event_mapping _ _ _ He) as [p [Hp [_ [_ Ep]]]].
  destruct (native_event_mapping _ _ _ Hf) as [q [Hq [_ [_ Eq]]]].
  rewrite Hid in Ha,Hp. rewrite Hb in Ha. inversion Ha; subst b.
  rewrite Hq in Hp. inversion Hp; subst q.
  unfold event_address in Hphysical. rewrite Ebase,Fbase in Hphysical. rewrite Ep,Eq. lia.
Qed.

Definition memory_headers_equal (m n : byte_memory) : Prop := forall id,
  option_map allocation_header (m id) = option_map allocation_header (n id).
Lemma forallb_pointwise : forall (A : Type) (f g : A -> bool) values,
  (forall value, f value = g value) -> forallb f values = forallb g values.
Proof. intros A f g values H. induction values; cbn; [reflexivity|rewrite H,IHvalues; reflexivity]. Qed.
Theorem write_event_headers_equal : forall cfg m next e,
  write_event_effect cfg m next e -> memory_headers_equal m next.
Proof.
  intros cfg m next e [_ [a [z [Ha [_ [_ Em]]]]]] id. rewrite Em.
  unfold replace_allocation. destruct (Nat.eqb id (event_allocation e)) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. subst id. rewrite Ha. reflexivity.
Qed.
Lemma mapping_validb_headers_equal : forall cfg m n binding,
  memory_headers_equal m n -> mapping_validb cfg m binding = mapping_validb cfg n binding.
Proof.
  intros cfg m n binding H. specialize (H (mapping_allocation binding)). unfold mapping_validb.
  destruct (m (mapping_allocation binding)) as [a|],(n (mapping_allocation binding)) as [b|];
    try discriminate; [|reflexivity].
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc].
  cbn in H. inversion H; subst. reflexivity.
Qed.
Lemma mapping_pair_disjointb_headers_equal : forall m n p q,
  memory_headers_equal m n -> mapping_pair_disjointb m p q = mapping_pair_disjointb n p q.
Proof.
  intros m n p q H. pose proof (H (mapping_allocation p)) as Hp. pose proof (H (mapping_allocation q)) as Hq.
  unfold mapping_pair_disjointb.
  destruct (m (mapping_allocation p)) as [a|],(n (mapping_allocation p)) as [c|]; try discriminate; [|reflexivity].
  destruct (m (mapping_allocation q)) as [b|],(n (mapping_allocation q)) as [d|]; try discriminate; [|reflexivity].
  destruct a as [ad ab asz al ar aw ac],c as [cd cb csz cl cr cw cc],
    b as [bd bb bsz bl br bw bc],d as [dd db dsz dl dr dw dc].
  cbn in Hp,Hq. inversion Hp; inversion Hq; subst. reflexivity.
Qed.
Lemma mappings_pairwiseb_headers_equal : forall mappings m n,
  memory_headers_equal m n -> mappings_pairwiseb m mappings = mappings_pairwiseb n mappings.
Proof.
  induction mappings as [|p rest IH]; intros m n H; cbn; [reflexivity|].
  rewrite (IH m n H). f_equal. apply forallb_pointwise. intros q. apply mapping_pair_disjointb_headers_equal. exact H.
Qed.
Theorem check_canonical_bindings_headers_equal : forall cfg m n mappings,
  memory_headers_equal m n -> check_canonical_bindings cfg m mappings = check_canonical_bindings cfg n mappings.
Proof.
  intros cfg m n mappings H. unfold check_canonical_bindings.
  rewrite (mappings_pairwiseb_headers_equal mappings m n H). f_equal. f_equal.
  apply forallb_pointwise. intros binding. apply mapping_validb_headers_equal. exact H.
Qed.
Theorem reference_trace_headers_equal : forall iw cfg m events next,
  reference_trace iw cfg m events next -> memory_headers_equal m next.
Proof.
  intros iw cfg m events next H. induction H.
  - intros id. reflexivity.
  - intros id. assert (E : memory_headers_equal memory middle).
    { destruct H; try (intros id'; reflexivity). eapply write_event_headers_equal; eauto. }
    rewrite E. apply IHreference_trace.
Qed.
Theorem reference_trace_bindings_preserved : forall iw cfg m events next mappings,
  reference_trace iw cfg m events next -> canonical_bindings_valid cfg m mappings -> canonical_bindings_valid cfg next mappings.
Proof.
  intros iw cfg m events next mappings Htrace Hbindings. apply check_canonical_bindings_spec.
  rewrite <- (check_canonical_bindings_headers_equal cfg m next mappings (reference_trace_headers_equal _ _ _ _ _ Htrace)).
  apply check_canonical_bindings_spec. exact Hbindings.
Qed.
