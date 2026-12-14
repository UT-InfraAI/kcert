(** * Actual executions under logical lane schedule exchanges.
    A lane is a position in a proof-only pool of existing thread controls.
    Different positions can have the same physical execution context. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Barrier AccessEvents Trace Ordering OperationalMemory OperationalCommutation.
Import ListNotations.

Definition vector_lane_actions lanes := map AdvanceThread lanes.
Inductive vector_lane_schedule_reordering : list nat -> list nat -> Prop :=
| VectorScheduleRefl : forall lanes,vector_lane_schedule_reordering lanes lanes
| VectorScheduleSwap : forall prefix suffix first second,
    first<>second -> vector_lane_schedule_reordering
      (prefix++first::second::suffix) (prefix++second::first::suffix)
| VectorScheduleTrans : forall first middle last,
    vector_lane_schedule_reordering first middle -> vector_lane_schedule_reordering middle last ->
    vector_lane_schedule_reordering first last.

Definition vector_lane_schedule_nonconflicting initial :=
  forall prefix first second state middle next prefix_events first_events second_events,
    run_trace prefix initial=Returned (state,prefix_events) -> first<>second ->
    traced_action (AdvanceThread first) state=Returned (middle,first_events) ->
    traced_action (AdvanceThread second) middle=Returned (next,second_events) ->
    forall a b,In (MemoryEvent a) first_events -> In (MemoryEvent b) second_events -> ~byte_conflict a b.

Theorem vector_lane_schedule_actual_reordering : forall first last,
  vector_lane_schedule_reordering first last -> forall initial final events,
  vector_lane_schedule_nonconflicting initial ->
  run_trace (vector_lane_actions first) initial=Returned (final,events) ->
  exists after observations,run_trace (vector_lane_actions last) initial=Returned (after,observations) /\
    collective_state_equiv final after.
Proof.
  intros first last Horder;induction Horder;intros initial final events Hconflict Erun.
  - exists final,events;split;[exact Erun|apply collective_state_equiv_refl].
  - unfold vector_lane_actions in Erun|-*;rewrite !map_app in Erun|-*;cbn in Erun|-*.
    destruct (contextual_advance_swap (map AdvanceThread prefix) (map AdvanceThread suffix)
      first second initial final events Erun H
      (fun state middle next pe fe Ep Ef se Es=>
        Hconflict (map AdvanceThread prefix) first second state middle next pe fe se Ep H Ef Es))
      as [after [fe [se [pe [te [Eevents [Eafter Hequiv]]]]]]].
    exists after,(pe++se++fe++te);auto.
  - destruct (IHHorder1 initial final events Hconflict Erun) as [middle_state [middle_events [Emiddle Hmiddle]]].
    destruct (IHHorder2 initial middle_state middle_events Hconflict Emiddle) as [after [observations [Eafter Hafter]]].
    exists after,observations;split;[exact Eafter|eapply collective_state_equiv_trans;eassumption].
Qed.

Theorem vector_lane_schedule_projection : forall first last lane,
  vector_lane_schedule_reordering first last ->
  filter (Nat.eqb lane) first=filter (Nat.eqb lane) last.
Proof.
  intros first last lane H;induction H;[reflexivity| |congruence].
  rewrite !filter_app;cbn.
  destruct (Nat.eqb lane first) eqn:Efirst,(Nat.eqb lane second) eqn:Esecond;cbn;try reflexivity.
  apply Nat.eqb_eq in Efirst,Esecond;congruence.
Qed.

Theorem vector_lane_schedule_prefix : forall first last prefix,
  vector_lane_schedule_reordering first last ->
  vector_lane_schedule_reordering (prefix++first) (prefix++last).
Proof.
  intros first last prefix H;induction H.
  - constructor.
  - rewrite !app_assoc;apply VectorScheduleSwap;exact H.
  - eapply VectorScheduleTrans;eassumption.
Qed.

Theorem vector_lane_schedule_suffix : forall first last suffix,
  vector_lane_schedule_reordering first last ->
  vector_lane_schedule_reordering (first++suffix) (last++suffix).
Proof.
  intros first last suffix H;induction H.
  - constructor.
  - rewrite <- !app_assoc;cbn;apply VectorScheduleSwap;exact H.
  - eapply VectorScheduleTrans;eassumption.
Qed.

Theorem vector_lane_schedule_move_left : forall prefix lane suffix,
  ~In lane prefix -> vector_lane_schedule_reordering (prefix++lane::suffix) (lane::prefix++suffix).
Proof.
  induction prefix as [|head rest IH];intros lane suffix H;[constructor|].
  cbn;eapply VectorScheduleTrans with (middle:=head::lane::rest++suffix).
  - change (vector_lane_schedule_reordering ([head]++rest++lane::suffix) ([head]++lane::rest++suffix)).
    apply vector_lane_schedule_prefix;apply IH;intros Hin;apply H;right;exact Hin.
  - apply (VectorScheduleSwap [] (rest++suffix));intros E;subst;apply H;left;reflexivity.
Qed.

Theorem vector_lane_schedule_blocks_exchange : forall first second,
  (forall a b,In a first -> In b second -> a<>b) ->
  vector_lane_schedule_reordering (first++second) (second++first).
Proof.
  intros first second;revert first;induction second as [|head rest IH];intros first H.
  - rewrite app_nil_r;constructor.
  - eapply VectorScheduleTrans with (middle:=head::first++rest).
    + apply vector_lane_schedule_move_left;intros Hin;apply (H head head Hin (or_introl eq_refl));reflexivity.
    + change (vector_lane_schedule_reordering ([head]++first++rest) ([head]++rest++first)).
      apply vector_lane_schedule_prefix;apply IH;intros a b Ha Hb;apply H;[exact Ha|right;exact Hb].
Qed.

(** Partitioning is stable: no source lane changes its operation order. *)
Theorem vector_lane_schedule_partition : forall lane schedule,
  vector_lane_schedule_reordering schedule
    (filter (Nat.eqb lane) schedule ++ filter (fun other=>negb (Nat.eqb lane other)) schedule).
Proof.
  intros lane schedule;induction schedule as [|head rest IH];[constructor|].
  cbn;destruct (Nat.eqb lane head) eqn:Ehead;cbn.
  - change (vector_lane_schedule_reordering ([head]++rest)
      ([head]++filter (Nat.eqb lane) rest++filter (fun other=>negb (Nat.eqb lane other)) rest)).
    apply vector_lane_schedule_prefix;exact IH.
  - eapply VectorScheduleTrans with (middle:=head::filter (Nat.eqb lane) rest++filter (fun other=>negb (Nat.eqb lane other)) rest).
    + change (vector_lane_schedule_reordering ([head]++rest)
        ([head]++filter (Nat.eqb lane) rest++filter (fun other=>negb (Nat.eqb lane other)) rest)).
      apply vector_lane_schedule_prefix;exact IH.
    + pose proof (vector_lane_schedule_blocks_exchange [head] (filter (Nat.eqb lane) rest)) as Hexchange.
      assert (Hseparate:forall a b,In a [head] -> In b (filter (Nat.eqb lane) rest) -> a<>b).
      { intros a b [Ea|Hbad] Hb;[subst a|contradiction].
        apply filter_In in Hb as [_ Hb];apply Nat.eqb_eq in Hb;subst b.
        apply Nat.eqb_neq in Ehead;congruence. }
      specialize (Hexchange Hseparate).
      pose proof (vector_lane_schedule_suffix _ _ (filter (fun other=>negb (Nat.eqb lane other)) rest) Hexchange) as Hsuffix.
      rewrite <- !app_assoc in Hsuffix;exact Hsuffix.
Qed.

Fixpoint vector_lane_sorted labels schedule := match labels with
  | []=>schedule
  | lane::rest=>filter (Nat.eqb lane) schedule ++
      vector_lane_sorted rest (filter (fun other=>negb (Nat.eqb lane other)) schedule)
  end.

Theorem vector_lane_sorted_reordering : forall labels schedule,
  vector_lane_schedule_reordering schedule (vector_lane_sorted labels schedule).
Proof.
  induction labels as [|lane rest IH];intros schedule;[constructor|].
  cbn [vector_lane_sorted];eapply VectorScheduleTrans;[apply vector_lane_schedule_partition|].
  apply vector_lane_schedule_prefix;apply IH.
Qed.

Fixpoint vector_lane_rounds (labels:list nat) count := match count with
  | O=>[] | S remaining=>labels++vector_lane_rounds labels remaining end.
Definition vector_operation_major width count := vector_lane_rounds (seq 0 width) count.
Definition vector_iteration_major width count := flat_map (fun lane=>repeat lane count) (seq 0 width).

Lemma vector_lane_filter_rounds : forall predicate labels count,
  filter predicate (vector_lane_rounds labels count)=vector_lane_rounds (filter predicate labels) count.
Proof. intros predicate labels count;induction count;cbn [vector_lane_rounds];[reflexivity|rewrite filter_app,IHcount;reflexivity]. Qed.
Lemma vector_lane_singleton_rounds : forall lane count,
  vector_lane_rounds [lane] count=repeat lane count.
Proof. intros lane count;induction count;cbn [vector_lane_rounds repeat];[reflexivity|rewrite IHcount;reflexivity]. Qed.
Lemma vector_lane_empty_rounds : forall count,vector_lane_rounds [] count=[].
Proof. induction count;cbn [vector_lane_rounds];assumption || reflexivity. Qed.

Lemma vector_lane_filter_remove : forall lane labels,
  ~In lane labels -> filter (fun other=>negb (Nat.eqb lane other)) labels=labels.
Proof.
  intros lane labels;induction labels as [|head rest IH];intros H;cbn;[reflexivity|].
  destruct (Nat.eqb lane head) eqn:E;cbn.
  - apply Nat.eqb_eq in E;subst head;exfalso;apply H;left;reflexivity.
  - f_equal;apply IH;intros Hin;apply H;right;exact Hin.
Qed.
Lemma vector_lane_sorted_rounds : forall labels count,
  NoDup labels ->
  vector_lane_sorted labels (vector_lane_rounds labels count)=flat_map (fun lane=>repeat lane count) labels.
Proof.
  induction labels as [|lane rest IH];intros count Hunique;cbn [vector_lane_sorted flat_map].
  - apply vector_lane_empty_rounds.
  - inversion Hunique as [|lane' rest' Hmissing Hrest];subst lane' rest'.
    rewrite !vector_lane_filter_rounds;cbn [filter];rewrite Nat.eqb_refl;cbn [negb].
    assert (Elane:filter (Nat.eqb lane) rest=[]).
    { clear -Hmissing;induction rest as [|head tail IHrest];cbn;[reflexivity|].
      destruct (Nat.eqb lane head) eqn:E;[apply Nat.eqb_eq in E;subst head;exfalso;apply Hmissing;left;reflexivity|].
      apply IHrest;intros Hin;apply Hmissing;right;exact Hin. }
    rewrite Elane,(vector_lane_filter_remove lane rest Hmissing),vector_lane_singleton_rounds.
    f_equal;apply IH;exact Hrest.
Qed.

Theorem vector_operation_iteration_reordering : forall width count,
  vector_lane_schedule_reordering (vector_operation_major width count) (vector_iteration_major width count).
Proof.
  intros width count;pose proof (vector_lane_sorted_reordering (seq 0 width) (vector_operation_major width count)) as H.
  unfold vector_operation_major in H|-*;rewrite (vector_lane_sorted_rounds _ _ (seq_NoDup _ _)) in H;exact H.
Qed.
