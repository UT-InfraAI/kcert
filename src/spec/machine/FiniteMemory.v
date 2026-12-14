(** * Finite allocation tables supply complete caller-memory binding coverage *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding Trace Ordering TraceAdmission.
Import ListNotations.
Record allocation_entry := { entry_identity : nat; entry_allocation : byte_allocation; entry_virtual_base : Z }.
Fixpoint lookup_allocation (entries : list allocation_entry) (id : nat) : option byte_allocation :=
  match entries with [] => None | entry::rest => if Nat.eqb id (entry_identity entry)
    then Some (entry_allocation entry) else lookup_allocation rest id end.
Definition listed_memory entries : byte_memory := lookup_allocation entries.
Definition entry_binding entry : allocation_mapping :=
  {|mapping_allocation:=entry_identity entry;mapping_virtual_base:=entry_virtual_base entry|}.
Definition listed_bindings entries := map entry_binding (filter (fun entry => allocation_live (entry_allocation entry)) entries).
Fixpoint entry_ids_distinctb entries := match entries with [] => true | entry::rest =>
  negb (existsb (fun other => Nat.eqb (entry_identity entry) (entry_identity other)) rest) && entry_ids_distinctb rest end.
Lemma entry_ids_distinctb_spec : forall entries,
  entry_ids_distinctb entries=true <-> NoDup (map entry_identity entries).
Proof.
  induction entries as [|entry entries IH]; cbn.
  - split; intros; constructor.
  - rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
    assert (E : existsb (fun other => Nat.eqb (entry_identity entry) (entry_identity other)) entries=false <->
      ~ In (entry_identity entry) (map entry_identity entries)).
    { split.
      - intros H Hin. apply in_map_iff in Hin as [other [Hid Hin]].
        assert (Htrue : existsb (fun other => Nat.eqb (entry_identity entry) (entry_identity other)) entries=true).
        { apply existsb_exists. exists other. split; [exact Hin|apply Nat.eqb_eq;congruence]. } congruence.
      - intros H. destruct (existsb _ entries) eqn:E; [|reflexivity].
        apply existsb_exists in E as [other [Hin Hid]]. apply Nat.eqb_eq in Hid.
        exfalso. apply H. apply in_map_iff. exists other. split; [congruence|exact Hin]. }
    rewrite E. split; [intros [Hnot Hdup];constructor;assumption|intros H;inversion H;auto].
Qed.
Lemma lookup_allocation_member : forall entries entry,
  NoDup (map entry_identity entries) -> In entry entries ->
  lookup_allocation entries (entry_identity entry)=Some (entry_allocation entry).
Proof.
  induction entries as [|head rest IH]; intros entry Hids Hin; [contradiction|].
  inversion Hids as [|id ids Hnot Htail]; subst. destruct Hin as [E|Hin].
  - subst entry. cbn. rewrite Nat.eqb_refl. reflexivity.
  - cbn. destruct (Nat.eqb (entry_identity entry) (entry_identity head)) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply Hnot. rewrite <- E. apply in_map. exact Hin.
    + apply IH; assumption.
Qed.
Lemma lookup_allocation_absent : forall entries id,
  ~ In id (map entry_identity entries) -> lookup_allocation entries id=None.
Proof.
  induction entries as [|head rest IH]; intros id H; [reflexivity|]. cbn.
  destruct (Nat.eqb id (entry_identity head)) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply H. cbn. left. congruence.
  - apply IH. intros Hin. apply H. cbn. right. exact Hin.
Qed.
Lemma lookup_allocation_entry : forall entries id allocation,
  lookup_allocation entries id=Some allocation -> exists entry,
    In entry entries /\ entry_identity entry=id /\ entry_allocation entry=allocation.
Proof.
  induction entries as [|entry entries IH]; intros id allocation H; [discriminate|]. cbn in H.
  destruct (Nat.eqb id (entry_identity entry)) eqn:E.
  - inversion H; subst allocation. apply Nat.eqb_eq in E. exists entry. split; [left;reflexivity|]. split; [congruence|reflexivity].
  - destruct (IH _ _ H) as [found [Hin Hrest]]. exists found. split; [right;exact Hin|exact Hrest].
Qed.
Lemma listed_memory_bindings_cover : forall entries,
  bindings_cover (listed_memory entries) (listed_bindings entries).
Proof.
  intros entries id allocation Hlookup Hlive.
  destruct (lookup_allocation_entry _ _ _ Hlookup) as [entry [Hin [Hid Hallocation]]].
  exists (entry_binding entry). split; [|exact Hid]. unfold listed_bindings.
  apply in_map. apply filter_In. split; [exact Hin|]. rewrite Hallocation. exact Hlive.
Qed.
Definition check_finite_memory cfg entries :=
  entry_ids_distinctb entries && check_canonical_bindings cfg (listed_memory entries) (listed_bindings entries).
Theorem check_finite_memory_sound : forall cfg entries,
  check_finite_memory cfg entries=true -> NoDup (map entry_identity entries) /\
  canonical_bindings_valid cfg (listed_memory entries) (listed_bindings entries) /\
  bindings_cover (listed_memory entries) (listed_bindings entries) /\ allocations_disjoint (listed_memory entries).
Proof.
  intros cfg entries H. unfold check_finite_memory in H. apply Bool.andb_true_iff in H as [Hids Hbindings].
  apply check_canonical_bindings_spec in Hbindings.
  split; [apply entry_ids_distinctb_spec;exact Hids|]. split; [exact Hbindings|].
  split; [apply listed_memory_bindings_cover|]. eapply canonical_bindings_allocations_disjoint; [exact Hbindings|apply listed_memory_bindings_cover].
Qed.
Definition check_finite_trace iw cfg entries trace :=
  check_finite_memory cfg entries &&
  check_admissible_trace iw cfg (listed_memory entries) (listed_bindings entries) trace.
Theorem check_finite_trace_sound : forall iw cfg entries trace,
  check_finite_trace iw cfg entries trace=true ->
  NoDup (map entry_identity entries) /\
  bindings_cover (listed_memory entries) (listed_bindings entries) /\
  allocations_disjoint (listed_memory entries) /\
  admissible_trace iw cfg (listed_memory entries) (listed_bindings entries) trace.
Proof.
  intros iw cfg entries trace H. unfold check_finite_trace in H.
  apply Bool.andb_true_iff in H as [Hm Ht].
  destruct (check_finite_memory_sound _ _ Hm) as [Hids [_ [Hcover Hseparate]]].
  split; [exact Hids|]. split; [exact Hcover|]. split; [exact Hseparate|].
  apply check_admissible_trace_sound. exact Ht.
Qed.
Theorem finite_reference_trace_admission : forall iw cfg entries trace next,
  check_finite_memory cfg entries=true ->
  reference_trace iw cfg (listed_memory entries) trace next ->
  check_no_unordered_conflict trace=true -> check_finite_trace iw cfg entries trace=true.
Proof.
  intros iw cfg entries trace next Hmemory Htrace Hordered.
  unfold check_finite_trace. rewrite Hmemory; cbn.
  unfold check_finite_memory in Hmemory. apply Bool.andb_true_iff in Hmemory as [_ Hbindings].
  eapply reference_trace_admission; [exact Htrace|exact Hbindings|apply listed_memory_bindings_cover|exact Hordered].
Qed.
