(** * Logical order and byte conflicts over faithful reference traces
    A publication is synchronization evidence only when supplied by a legal
    collective execution. Hardware visibility requires a target law contract. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Interleaving Barrier ThreadStep AccessEvents Trace.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition domain_eqb (a b : memory_domain) : bool :=
  match a,b with
  | GlobalDomain,GlobalDomain => true
  | WorkgroupDomain x,WorkgroupDomain y => N.eqb x y
  | PrivateDomain x t,PrivateDomain y u => N.eqb x y && N.eqb t u
  | _,_ => false end.
Lemma domain_eqb_spec : forall a b, domain_eqb a b = true <-> a = b.
Proof.
  intros [|a|a t] [|b|b u]; cbn; try (split; intros; congruence).
  - rewrite N.eqb_eq. split; intros; congruence.
  - rewrite Bool.andb_true_iff, !N.eqb_eq. split; [intros [E F]; subst; reflexivity|intros E; inversion E; auto].
Qed.
Definition access_writes (e : byte_access_event) : bool :=
  match event_mode e with ReadAccess => false | WriteAccess => true end.
Lemma access_writes_spec : forall e, access_writes e = true <-> event_mode e = WriteAccess.
Proof. intros. unfold access_writes. destruct (event_mode e); split; intros; congruence. Qed.
Definition intervals_overlap (a b : byte_access_event) : Prop :=
  event_address a < event_end b /\ event_address b < event_end a.
Definition intervals_overlapb (a b : byte_access_event) :=
  (event_address a <? event_end b) && (event_address b <? event_end a).
Lemma intervals_overlapb_spec : forall a b, intervals_overlapb a b = true <-> intervals_overlap a b.
Proof. intros. unfold intervals_overlapb,intervals_overlap. rewrite Bool.andb_true_iff,!Z.ltb_lt. tauto. Qed.
Definition byte_conflict (a b : byte_access_event) : Prop :=
  event_domain a = event_domain b /\ intervals_overlap a b /\
  (event_mode a = WriteAccess \/ event_mode b = WriteAccess).
Definition byte_conflictb (a b : byte_access_event) :=
  domain_eqb (event_domain a) (event_domain b) && intervals_overlapb a b &&
  (access_writes a || access_writes b).
Theorem byte_conflictb_spec : forall a b, byte_conflictb a b = true <-> byte_conflict a b.
Proof.
  intros. unfold byte_conflictb,byte_conflict.
  rewrite !Bool.andb_true_iff,domain_eqb_spec,intervals_overlapb_spec,Bool.orb_true_iff,!access_writes_spec. tauto.
Qed.
Lemma byte_conflict_symmetric : forall a b, byte_conflict a b -> byte_conflict b a.
Proof. unfold byte_conflict,intervals_overlap. intros. intuition congruence. Qed.
Lemma reads_do_not_conflict : forall a b,
  event_mode a = ReadAccess -> event_mode b = ReadAccess -> ~ byte_conflict a b.
Proof. unfold byte_conflict. intros a b Ha Hb [_ [_ H]]. destruct H; congruence. Qed.
Lemma no_conflict_separates_write : forall a b,
  event_mode a = WriteAccess -> event_domain a = event_domain b -> ~ byte_conflict a b ->
  event_end a <= event_address b \/ event_end b <= event_address a.
Proof.
  intros a b Hwrite Hdomain Hno.
  destruct (Z_le_dec (event_end a) (event_address b)); [left; assumption|].
  destruct (Z_le_dec (event_end b) (event_address a)); [right; assumption|].
  exfalso. apply Hno. unfold byte_conflict,intervals_overlap. repeat split; auto; lia.
Qed.

Definition publication_orders (p : barrier_publication) (a b : byte_access_event) : Prop :=
  context_block (event_owner a) = publication_block p /\
  context_block (event_owner b) = publication_block p /\
  In (event_owner a) (publication_participants p) /\ In (event_owner b) (publication_participants p).
Definition publication_ordersb p a b :=
  N.eqb (context_block (event_owner a)) (publication_block p) &&
  N.eqb (context_block (event_owner b)) (publication_block p) &&
  existsb (owner_eqb (event_owner a)) (publication_participants p) &&
  existsb (owner_eqb (event_owner b)) (publication_participants p).
Lemma owner_memberb_spec : forall owner owners,
  existsb (owner_eqb owner) owners = true <-> In owner owners.
Proof.
  intros. rewrite existsb_exists. split.
  - intros [x [Hin He]]. apply owner_eqb_spec in He. subst. exact Hin.
  - intros Hin. exists owner. split; [exact Hin|apply owner_eqb_spec; reflexivity].
Qed.
Lemma publication_ordersb_spec : forall p a b,
  publication_ordersb p a b = true <-> publication_orders p a b.
Proof. intros. unfold publication_ordersb,publication_orders. rewrite !Bool.andb_true_iff,!N.eqb_eq,!owner_memberb_spec. tauto. Qed.

Inductive order_edge (trace : list machine_event) : nat -> nat -> Prop :=
  | ProgramOrder : forall i j a b,
      (i < j)%nat -> nth_error trace i = Some (MemoryEvent a) -> nth_error trace j = Some (MemoryEvent b) ->
      event_owner a = event_owner b -> order_edge trace i j
  | BlockPublicationOrder : forall i k j a p b,
      (i < k < j)%nat -> nth_error trace i = Some (MemoryEvent a) ->
      nth_error trace k = Some (PublicationEvent p) -> nth_error trace j = Some (MemoryEvent b) ->
      publication_orders p a b -> order_edge trace i j.
Inductive happens_before (trace : list machine_event) : nat -> nat -> Prop :=
  | OrderedEdge : forall i j, order_edge trace i j -> happens_before trace i j
  | OrderedTransitively : forall i k j,
      happens_before trace i k -> happens_before trace k j -> happens_before trace i j.
Theorem happens_before_strict : forall trace i j, happens_before trace i j -> (i < j)%nat.
Proof. intros trace i j H. induction H; [inversion H; lia|lia]. Qed.
Theorem happens_before_irreflexive : forall trace i, ~ happens_before trace i i.
Proof. intros trace i H. apply happens_before_strict in H. lia. Qed.
Lemma order_edge_owners : forall trace i j, order_edge trace i j -> exists a b,
  nth_error trace i = Some (MemoryEvent a) /\ nth_error trace j = Some (MemoryEvent b) /\
  context_block (event_owner a) = context_block (event_owner b).
Proof.
  intros trace i j H. destruct H.
  - exists a,b. repeat split; congruence.
  - exists a,b. destruct H3 as [Ha [Hb _]]. repeat split; congruence.
Qed.
Theorem happens_before_same_block : forall trace i j,
  happens_before trace i j -> exists a b,
    nth_error trace i = Some (MemoryEvent a) /\ nth_error trace j = Some (MemoryEvent b) /\
    context_block (event_owner a) = context_block (event_owner b).
Proof.
  intros trace i j H. induction H.
  - apply order_edge_owners. exact H.
  - destruct IHhappens_before1 as [a [b [Ha [Hb Hab]]]].
    destruct IHhappens_before2 as [c [d [Hc [Hd Hcd]]]].
    assert (b=c) by congruence. subst c. exists a,d. repeat split; congruence.
Qed.
Theorem different_blocks_not_ordered : forall trace i j a b,
  nth_error trace i = Some (MemoryEvent a) -> nth_error trace j = Some (MemoryEvent b) ->
  context_block (event_owner a) <> context_block (event_owner b) -> ~ happens_before trace i j.
Proof.
  intros trace i j a b Ha Hb Hblock Horder.
  destruct (happens_before_same_block _ _ _ Horder) as [x [y [Hx [Hy Hsame]]]].
  assert (x=a) by congruence. assert (y=b) by congruence. subst. contradiction.
Qed.
Lemma happens_before_cons : forall trace i j e,
  happens_before trace i j -> happens_before (e::trace) (S i) (S j).
Proof.
  intros trace i j e H. induction H.
  - apply OrderedEdge. destruct H.
    + eapply ProgramOrder; cbn; eauto; lia.
    + eapply BlockPublicationOrder with (k:=S k); cbn; eauto; lia.
  - eapply OrderedTransitively; eauto.
Qed.
Lemma order_edge_cons : forall trace i j e,
  order_edge trace i j -> order_edge (e::trace) (S i) (S j).
Proof.
  intros trace i j e H. destruct H.
  - eapply ProgramOrder; cbn; eauto; lia.
  - eapply BlockPublicationOrder with (k:=S k); cbn; eauto; lia.
Qed.

Fixpoint publications (trace : list machine_event) : list barrier_publication :=
  match trace with [] => [] | MemoryEvent _::rest => publications rest
  | PublicationEvent p::rest => p::publications rest end.
Definition witnessed_order (seen : list barrier_publication) (a b : byte_access_event) : Prop :=
  event_owner a = event_owner b \/ exists p, In p seen /\ publication_orders p a b.
Definition ordered_pairb (seen : list barrier_publication) (a b : byte_access_event) :=
  negb (byte_conflictb a b) || owner_eqb (event_owner a) (event_owner b) || existsb (fun p => publication_ordersb p a b) seen.
Lemma ordered_pairb_sound : forall seen a b,
  ordered_pairb seen a b = true -> byte_conflict a b -> witnessed_order seen a b.
Proof.
  intros seen a b H Hconflict. unfold ordered_pairb in H.
  rewrite !Bool.orb_true_iff in H. destruct H as [[H|H]|H].
  - apply Bool.negb_true_iff in H. pose proof (proj2 (byte_conflictb_spec _ _) Hconflict). congruence.
  - left. apply owner_eqb_spec. exact H.
  - right. apply existsb_exists in H as [p [Hp Ho]]. exists p. split; [exact Hp|apply publication_ordersb_spec; exact Ho].
Qed.
Fixpoint check_after (a : byte_access_event) (seen : list barrier_publication) (rest : list machine_event) : bool :=
  match rest with
  | [] => true
  | MemoryEvent b::tail => ordered_pairb seen a b && check_after a seen tail
  | PublicationEvent p::tail => check_after a (seen++[p]) tail end.
Fixpoint check_no_unordered_conflict (trace : list machine_event) : bool :=
  match trace with [] => true
  | MemoryEvent a::rest => check_after a [] rest && check_no_unordered_conflict rest
  | PublicationEvent _::rest => check_no_unordered_conflict rest end.
Lemma check_after_sound : forall rest a seen,
  check_after a seen rest = true -> forall j b,
  nth_error rest j = Some (MemoryEvent b) -> byte_conflict a b ->
  witnessed_order (seen++publications (firstn j rest)) a b.
Proof.
  induction rest as [|[head|p] rest IH]; intros a seen H j b Hb Hconf; destruct j; cbn in Hb; try discriminate.
  - cbn in H. apply Bool.andb_true_iff in H as [Hp _]. inversion Hb; subst b.
    cbn. rewrite app_nil_r. eapply ordered_pairb_sound; eauto.
  - cbn in H. apply Bool.andb_true_iff in H as [_ Hr]. cbn. eapply IH; eauto.
  - cbn in H. cbn. specialize (IH a (seen++[p]) H j b Hb Hconf).
    rewrite <- app_assoc in IH. exact IH.
Qed.
Lemma publications_firstn_witness : forall n trace p,
  In p (publications (firstn n trace)) -> exists k,
    (k < n)%nat /\ nth_error trace k = Some (PublicationEvent p).
Proof.
  induction n as [|n IH]; intros [|[a|pub] trace] p H; cbn in H; try contradiction.
  - destruct (IH trace p H) as [k [Hk He]]. exists (S k). split; [lia|exact He].
  - destruct H as [E|H].
    + subst pub. exists O. split; [lia|reflexivity].
    + destruct (IH trace p H) as [k [Hk He]]. exists (S k). split; [lia|exact He].
Qed.
Definition no_unordered_conflict (trace : list machine_event) : Prop :=
  forall i j a b, (i < j)%nat -> nth_error trace i = Some (MemoryEvent a) ->
    nth_error trace j = Some (MemoryEvent b) -> byte_conflict a b -> happens_before trace i j.
Theorem check_no_unordered_conflict_direct : forall trace,
  check_no_unordered_conflict trace = true -> forall i j a b,
  (i < j)%nat -> nth_error trace i = Some (MemoryEvent a) ->
  nth_error trace j = Some (MemoryEvent b) -> byte_conflict a b -> order_edge trace i j.
Proof.
  induction trace as [|[head|p] rest IH]; intros H i j a b Hij Ha Hb Hconf;
    destruct i, j; cbn in Ha,Hb; try discriminate; try lia.
  - inversion Ha; subst a. cbn in H. apply Bool.andb_true_iff in H as [Hafter _].
    destruct (check_after_sound _ _ _ Hafter j b Hb Hconf) as [Howner|[pub [Hin Hpub]]].
    + eapply ProgramOrder; cbn; eauto; lia.
    + cbn in Hin. destruct (publications_firstn_witness _ _ _ Hin) as [k [Hk He]].
      eapply BlockPublicationOrder with (k:=S k); cbn; eauto; lia.
  - cbn in H. apply Bool.andb_true_iff in H as [_ Hrest]. apply order_edge_cons. eapply IH; eauto; lia.
  - cbn in H. apply order_edge_cons. eapply IH; eauto; lia.
Qed.
Theorem check_no_unordered_conflict_sound : forall trace,
  check_no_unordered_conflict trace = true -> no_unordered_conflict trace.
Proof. intros trace H i j a b Hij Ha Hb Hconf. apply OrderedEdge. eapply check_no_unordered_conflict_direct; eauto. Qed.
Theorem checked_phase_ownership : forall trace i j a b,
  check_no_unordered_conflict trace = true -> (i < j)%nat ->
  nth_error trace i = Some (MemoryEvent a) -> nth_error trace j = Some (MemoryEvent b) ->
  event_owner a <> event_owner b ->
  (forall k p, (i < k < j)%nat -> nth_error trace k <> Some (PublicationEvent p)) -> ~ byte_conflict a b.
Proof.
  intros trace i j a b Hcheck Hij Ha Hb Howner Hphase Hconf.
  pose proof (check_no_unordered_conflict_direct _ Hcheck _ _ _ _ Hij Ha Hb Hconf) as Horder.
  destruct Horder.
  - assert (a=a0) by congruence. assert (b=b0) by congruence. subst. contradiction.
  - eapply Hphase; eauto.
Qed.
Theorem no_unordered_conflict_block_independence : forall trace,
  no_unordered_conflict trace -> forall i j a b,
  (i < j)%nat -> nth_error trace i = Some (MemoryEvent a) -> nth_error trace j = Some (MemoryEvent b) ->
  context_block (event_owner a) <> context_block (event_owner b) -> ~ byte_conflict a b.
Proof.
  intros trace Hsafe i j a b Hij Ha Hb Hblock Hconf.
  eapply different_blocks_not_ordered; [exact Ha|exact Hb|exact Hblock|]. eapply Hsafe; eauto.
Qed.

Definition execute_ordered_trace (schedule : list barrier_action) (s : barrier_state) :=
  bind_execution (execute_trace schedule s) (fun '(next,events) =>
    if check_no_unordered_conflict events then Returned (next,events)
    else Unsupported "unordered byte conflict").
Theorem execute_ordered_trace_sound : forall schedule s next events,
  execute_ordered_trace schedule s = Returned (next,events) ->
  execute_trace schedule s = Returned (next,events) /\ no_unordered_conflict events.
Proof.
  intros. unfold execute_ordered_trace in H.
  destruct (execute_trace _ _) as [[after trace]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (check_no_unordered_conflict trace) eqn:C; [|discriminate].
  inversion H; subst. split; [reflexivity|apply check_no_unordered_conflict_sound; exact C].
Qed.
Theorem execute_ordered_trace_complete : forall schedule s next events,
  collective_valid s -> execute_ordered_trace schedule s = Returned (next,events) ->
  collective_valid next /\ no_unordered_conflict events /\
  Forall (fun t => thread_state (collective_thread t) = ThreadFinished /\ collective_wait t = None) (collective_threads next).
Proof.
  intros schedule s next events Hv Hexec.
  destruct (execute_ordered_trace_sound _ _ _ _ Hexec) as [He Horder].
  destruct (execute_trace_valid_complete _ _ _ _ Hv He) as [Hnext Hdone]. auto.
Qed.
