(** * Independent source-lane event order.
    Lane tags identify logical iterations. Physical owners can be equal.
    Each lane retains its operation order across permitted exchanges. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents Trace Ordering ReferenceVisibility
  MemoryEquivalence EventCommutation.
Import ListNotations.

Record lane_access := {
  access_lane:Z;
  lane_event:byte_access_event
}.
Definition erase_lane_events events := map (fun tagged=>MemoryEvent (lane_event tagged)) events.
Definition logical_lane_projection lane events := filter (fun tagged=>Z.eqb lane (access_lane tagged)) events.

Inductive lane_reordering : list lane_access -> list lane_access -> Prop :=
| LaneRefl : forall events,lane_reordering events events
| LaneSwap : forall prefix suffix first second,
    access_lane first<>access_lane second -> ~byte_conflict (lane_event first) (lane_event second) ->
    lane_reordering (prefix++first::second::suffix) (prefix++second::first::suffix)
| LaneTrans : forall first middle last,
    lane_reordering first middle -> lane_reordering middle last -> lane_reordering first last.

Theorem lane_reordering_symmetry : forall first last,lane_reordering first last -> lane_reordering last first.
Proof.
  intros first last H;induction H;[constructor| |eapply LaneTrans;[exact IHlane_reordering2|exact IHlane_reordering1]].
  apply LaneSwap;[congruence|intros Hconf;apply H0;apply byte_conflict_symmetric;exact Hconf].
Qed.

Theorem lane_reordering_permutation : forall first last,lane_reordering first last -> Permutation first last.
Proof.
  intros first last H;induction H;[reflexivity| |eapply Permutation_trans;eassumption].
  apply Permutation_app_head;apply perm_swap.
Qed.

Theorem lane_reordering_projection : forall first last lane,
  lane_reordering first last -> logical_lane_projection lane first=logical_lane_projection lane last.
Proof.
  intros first last lane H;induction H;[reflexivity| |congruence].
  unfold logical_lane_projection;rewrite !filter_app;cbn.
  destruct (Z.eqb lane (access_lane first)) eqn:Efirst;
  destruct (Z.eqb lane (access_lane second)) eqn:Esecond;cbn;try reflexivity.
  apply Z.eqb_eq in Efirst,Esecond;congruence.
Qed.

Theorem lane_reordering_reference : forall iw cfg first last memory next,
  lane_reordering first last -> reference_trace iw cfg memory (erase_lane_events first) next ->
  exists final,reference_trace iw cfg memory (erase_lane_events last) final /\ byte_memory_equiv next final.
Proof.
  intros iw cfg first last memory next Horder;revert memory next.
  induction Horder;intros memory next Htrace.
  - exists next;split;[exact Htrace|apply byte_memory_equiv_refl].
  - unfold erase_lane_events in Htrace|-*;rewrite !map_app in Htrace|-*;cbn in Htrace|-*.
    eapply reference_trace_contextual_memory_swap;[exact Htrace|exact H0].
  - destruct (IHHorder1 _ _ Htrace) as [after [Hafter Eafter]].
    destruct (IHHorder2 _ _ Hafter) as [final [Hfinal Efinal]].
    exists final;split;[exact Hfinal|eapply byte_memory_equiv_trans;eassumption].
Qed.

Theorem lane_reordering_prefix : forall first last prefix,
  lane_reordering first last -> lane_reordering (prefix++first) (prefix++last).
Proof.
  intros first last prefix H;induction H.
  - constructor.
  - rewrite !app_assoc;apply LaneSwap;assumption.
  - eapply LaneTrans;eassumption.
Qed.

Theorem lane_reordering_suffix : forall first last suffix,
  lane_reordering first last -> lane_reordering (first++suffix) (last++suffix).
Proof.
  intros first last suffix H;induction H.
  - constructor.
  - rewrite <- !app_assoc;cbn;apply LaneSwap;assumption.
  - eapply LaneTrans;eassumption.
Qed.

Definition lane_cross_independent first second :=
  forall a b,In a first -> In b second ->
    access_lane a<>access_lane b /\ ~byte_conflict (lane_event a) (lane_event b).

Theorem lane_cross_independent_symmetry : forall first second,
  lane_cross_independent first second -> lane_cross_independent second first.
Proof.
  intros first second H a b Ha Hb;destruct (H b a Hb Ha) as [Hlane Hconf];split;[congruence|].
  intros Hbad;apply Hconf;apply byte_conflict_symmetric;exact Hbad.
Qed.

Theorem lane_event_move_left : forall prefix event suffix,
  (forall other,In other prefix -> access_lane other<>access_lane event /\
    ~byte_conflict (lane_event other) (lane_event event)) ->
  lane_reordering (prefix++event::suffix) (event::prefix++suffix).
Proof.
  induction prefix as [|head rest IH];intros event suffix H;[constructor|].
  cbn.
  eapply LaneTrans with (middle:=head::event::rest++suffix).
  - change (lane_reordering ([head]++rest++event::suffix) ([head]++event::rest++suffix)).
    apply lane_reordering_prefix;apply IH;intros other Hin;apply H;right;exact Hin.
  - destruct (H head (or_introl eq_refl)) as [Hlane Hconf].
    exact (LaneSwap [] (rest++suffix) head event Hlane Hconf).
Qed.

Theorem lane_blocks_exchange : forall first second,
  lane_cross_independent first second -> lane_reordering (first++second) (second++first).
Proof.
  intros first second;revert first;induction second as [|head rest IH];intros first H.
  - rewrite app_nil_r;constructor.
  - eapply LaneTrans with (middle:=head::first++rest).
    + apply lane_event_move_left;intros other Hin;apply H;[exact Hin|left;reflexivity].
    + change (lane_reordering ([head]++first++rest) ([head]++rest++first)).
      apply lane_reordering_prefix;apply IH;intros a b Ha Hb;apply H;[exact Ha|right;exact Hb].
Qed.

Theorem lane_blocks_exchange_reference : forall iw cfg first second memory next,
  lane_cross_independent first second ->
  reference_trace iw cfg memory (erase_lane_events (first++second)) next ->
  exists final,reference_trace iw cfg memory (erase_lane_events (second++first)) final /\ byte_memory_equiv next final.
Proof. intros;eapply lane_reordering_reference;[apply lane_blocks_exchange;exact H|exact H0]. Qed.

(** Hardware vector operations may choose any order of independent elements. *)
Theorem independent_lane_permutation : forall
  (decide_lane:forall x y:lane_access,{x=y}+{x<>y}) first last,
  (forall a b,In a first -> In b first -> a<>b ->
    access_lane a<>access_lane b /\ ~byte_conflict (lane_event a) (lane_event b)) ->
  Permutation first last -> lane_reordering first last.
Proof.
  intros decide_lane first last Hind Hperm;revert Hind;induction Hperm;intros Hind.
  - constructor.
  - change (lane_reordering ([x]++l) ([x]++l')).
    apply lane_reordering_prefix;apply IHHperm;intros a b Ha Hb Hneq.
    apply Hind;[right;exact Ha|right;exact Hb|exact Hneq].
  - destruct (decide_lane x y) as [E|E].
    + subst;constructor.
    + destruct (Hind y x (or_introl eq_refl) (or_intror (or_introl eq_refl)) ltac:(congruence)) as [Hlane Hconf].
      exact (LaneSwap [] l y x Hlane Hconf).
  - eapply LaneTrans.
    + apply IHHperm1;exact Hind.
    + apply IHHperm2;intros a b Ha Hb Hneq.
      apply Hind;[eapply Permutation_in;[apply Permutation_sym;exact Hperm1|exact Ha]| |exact Hneq].
      eapply Permutation_in;[apply Permutation_sym;exact Hperm1|exact Hb].
Qed.
