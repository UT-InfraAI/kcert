(** * Scoped Acquire/Release Synchronization and DRF-RA Theory (Phase 4B)

    Derived scope-lattice properties, scope monotonicity, DRF-RA message-passing
    and ownership-chain soundness theorems, non-vacuity witnesses, and
    scope-mismatch / fence-soundness counterexamples over the minimal machine
    specification in [Kcert.Spec.machine.ScopedAcquireRelease].

    All theorems are closed under the global context (zero custom axioms). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ReadFrom ScopedAcquireRelease.
Import ListNotations.
Open Scope Z_scope.

(** ** Scope lattice and hierarchy lemmas *)

Lemma sync_scope_eqb_spec : forall a b, sync_scope_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; try discriminate.
Qed.

Lemma scope_leb_spec : forall a b, scope_leb a b = true <-> scope_le a b.
Proof.
  intros a b. unfold scope_leb, scope_le. apply Nat.leb_le.
Qed.

Theorem scope_le_refl : forall sc, scope_le sc sc.
Proof. intro sc. unfold scope_le. lia. Qed.

Theorem scope_le_trans : forall a b c, scope_le a b -> scope_le b c -> scope_le a c.
Proof. intros a b c Hab Hbc. unfold scope_le in *. lia. Qed.

Theorem scope_le_antisym : forall a b, scope_le a b -> scope_le b a -> a = b.
Proof.
  intros [] [] Hab Hba; unfold scope_le in *; cbn in *; try reflexivity; lia.
Qed.

Theorem scope_le_total : forall a b, scope_le a b \/ scope_le b a.
Proof.
  intros [] []; unfold scope_le; cbn; lia.
Qed.

Lemma scoped_thread_eqb_spec : forall a b, scoped_thread_eqb a b = true <-> a = b.
Proof.
  intros [ga ca ba ta] [gb cb bb tb]; unfold scoped_thread_eqb; cbn.
  rewrite !Bool.andb_true_iff, !N.eqb_eq.
  split; [intros [[[-> ->] ->] ->]; reflexivity|intro H; inversion H; repeat split].
Qed.

Lemma threads_in_scopeb_spec : forall sc t1 t2,
  threads_in_scopeb sc t1 t2 = true <-> threads_in_scope sc t1 t2.
Proof.
  intros [] t1 t2; cbn.
  - rewrite !Bool.andb_true_iff, !N.eqb_eq. tauto.
  - rewrite Bool.andb_true_iff, !N.eqb_eq. tauto.
  - apply N.eqb_eq.
  - split; intro; trivial.
Qed.

Lemma threads_in_scope_refl : forall sc t, threads_in_scope sc t t.
Proof. intros [] t; cbn; repeat split. Qed.

Lemma threads_in_scope_sym : forall sc t1 t2,
  threads_in_scope sc t1 t2 -> threads_in_scope sc t2 t1.
Proof.
  intros [] t1 t2 H; cbn in *; intuition congruence.
Qed.

Lemma threads_in_scope_trans : forall sc t1 t2 t3,
  threads_in_scope sc t1 t2 -> threads_in_scope sc t2 t3 -> threads_in_scope sc t1 t3.
Proof.
  intros [] t1 t2 t3 H1 H2; cbn in *; intuition congruence.
Qed.

Theorem threads_in_scope_monotone : forall sc1 sc2 t1 t2,
  scope_le sc1 sc2 -> threads_in_scope sc1 t1 t2 -> threads_in_scope sc2 t1 t2.
Proof.
  intros [] [] t1 t2 Hle Hin; unfold scope_le in Hle; cbn in *; try lia; tauto.
Qed.

(** ** Interval, conflict, and happens-before properties *)

Lemma scoped_disjoint_not_overlap : forall a b,
  scoped_intervals_disjoint a b -> ~ scoped_intervals_overlap a b.
Proof.
  intros a b [H|H] [H1 H2]; lia.
Qed.

Lemma scoped_byte_conflict_sym : forall a b,
  scoped_byte_conflict a b -> scoped_byte_conflict b a.
Proof.
  intros a b (Ha & Hb & Hd & [H1 H2] & Hw).
  repeat split; try assumption; try congruence; tauto.
Qed.

Lemma scoped_po_strict : forall trace i j, scoped_po trace i j -> (i < j)%nat.
Proof. intros trace i j [H _]. exact H. Qed.

Lemma scoped_sw_strict : forall trace rf i j, scoped_sw trace rf i j -> (i < j)%nat.
Proof.
  intros trace rf i j H; destruct H.
  - destruct H3 as [Hlt _]. exact Hlt.
  - destruct H1 as [Ha _]. destruct H4 as [Hb _]. destruct H8 as [Hc _]. lia.
  - destruct H1 as [Ha _]. destruct H4 as [Hb _]. lia.
  - destruct H1 as [Ha _]. destruct H5 as [Hb _]. lia.
Qed.

Theorem scoped_hb_strict : forall trace rf i j, scoped_hb trace rf i j -> (i < j)%nat.
Proof.
  intros trace rf i j H; induction H.
  - apply scoped_po_strict in H. exact H.
  - apply scoped_sw_strict in H. exact H.
  - lia.
Qed.

Theorem scoped_hb_irreflexive : forall trace rf i, ~ scoped_hb trace rf i i.
Proof.
  intros trace rf i H. apply scoped_hb_strict in H. lia.
Qed.

Theorem scoped_hb_asymmetric : forall trace rf i j,
  scoped_hb trace rf i j -> ~ scoped_hb trace rf j i.
Proof.
  intros trace rf i j H1 H2.
  apply scoped_hb_strict in H1. apply scoped_hb_strict in H2. lia.
Qed.

(** ** Scope monotonicity *)

Lemma op_scope_le_strong_write : forall op1 op2 sc1,
  op_scope_le op1 op2 -> op_is_strong_write op1 sc1 ->
  exists sc2, op_is_strong_write op2 sc2 /\ scope_le sc1 sc2.
Proof.
  intros [] [] sc1 Hle [H|H]; cbn in *; try discriminate; try contradiction;
    inversion H; subst; eexists; split; try exact Hle; [left|right]; reflexivity.
Qed.

Lemma op_scope_le_strong_read : forall op1 op2 sc1,
  op_scope_le op1 op2 -> op_is_strong_read op1 sc1 ->
  exists sc2, op_is_strong_read op2 sc2 /\ scope_le sc1 sc2.
Proof.
  intros [] [] sc1 Hle [H|H]; cbn in *; try discriminate; try contradiction;
    inversion H; subst; eexists; split; try exact Hle; [left|right]; reflexivity.
Qed.

Definition event_scope_le (e1 e2 : scoped_event) : Prop :=
  se_thread e1 = se_thread e2 /\
  op_scope_le (se_op e1) (se_op e2) /\
  se_domain e1 = se_domain e2 /\
  se_allocation e1 = se_allocation e2 /\
  se_base e1 = se_base e2 /\
  se_offset e1 = se_offset e2 /\
  se_width e1 = se_width e2 /\
  se_bytes e1 = se_bytes e2.

Definition trace_scope_le (tr1 tr2 : list scoped_event) : Prop :=
  Forall2 event_scope_le tr1 tr2.

Lemma op_scope_le_is_write : forall op1 op2,
  op_scope_le op1 op2 -> op_is_write op1 = op_is_write op2.
Proof. intros [] [] H; cbn in *; try contradiction; reflexivity. Qed.

Lemma op_scope_le_is_read : forall op1 op2,
  op_scope_le op1 op2 -> op_is_read op1 = op_is_read op2.
Proof. intros [] [] H; cbn in *; try contradiction; reflexivity. Qed.

Lemma Forall2_nth_error_left : forall A B (R : A -> B -> Prop) l1 l2 i a,
  Forall2 R l1 l2 -> nth_error l1 i = Some a ->
  exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  intros A B R l1 l2 i a H; revert i a.
  induction H as [|x y xs ys Hxy Hrest IH]; intros [|i] a Hn; cbn in Hn; try discriminate.
  - inversion Hn; subst. exists y. split; [reflexivity|exact Hxy].
  - apply IH; exact Hn.
Qed.

Lemma scope_le_preserves_po : forall tr1 tr2 i j,
  trace_scope_le tr1 tr2 -> scoped_po tr1 i j -> scoped_po tr2 i j.
Proof.
  intros tr1 tr2 i j Hle [Hlt [ei [ej [Hi [Hj Hth]]]]].
  destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hi) as [ei' [Hi' [Hthi _]]].
  destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hj) as [ej' [Hj' [Hthj _]]].
  split; [exact Hlt|]. exists ei', ej'. repeat split; try assumption; congruence.
Qed.

Lemma scope_le_preserves_rf_observes : forall tr1 tr2 rf iw ir,
  trace_scope_le tr1 tr2 -> rf_observes tr1 rf iw ir -> rf_observes tr2 rf iw ir.
Proof.
  intros tr1 tr2 rf iw ir Hle (Hlt & Hrf & ew & er & Hw & Hr & Hisw & Hisr & (Hd & Ha & Hwi) & Hbs).
  destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hw) as [ew' [Hw' (_ & Hopw & Hdw & _ & Hbw & How & Hww & Hbsw)]].
  destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hr) as [er' [Hr' (_ & Hopr & Hdr & _ & Hbr & Hor & Hwr & Hbsr)]].
  split; [exact Hlt|]. split; [exact Hrf|]. exists ew', er'.
  repeat split; try assumption.
  - rewrite <- (op_scope_le_is_write _ _ Hopw). exact Hisw.
  - rewrite <- (op_scope_le_is_read _ _ Hopr). exact Hisr.
  - congruence.
  - unfold se_address in *. congruence.
  - congruence.
  - congruence.
Qed.

Theorem scope_le_preserves_sw : forall tr1 tr2 rf i j,
  trace_scope_le tr1 tr2 -> scoped_sw tr1 rf i j -> scoped_sw tr2 rf i j.
Proof.
  intros tr1 tr2 rf i j Hle Hsw.
  destruct Hsw as
    [i j er ea sc_r sc_a Hni Hnj Hopi Hopj Hrf Hms
    |i_f i_w j_l j_f e_fr e_w e_l e_fa sc_r sc_w sc_l sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnjl Hopjl Hms_wl Hpo2 Hnjf Hopjf Hms
    |i_f i_w j_a e_fr e_w ea sc_r sc_w sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnja Hopja Hms_wa Hms
    |i_r j_l j_f er e_l e_fa sc_r sc_l sc_a
       Hnir Hopir Hrf Hnjl Hopjl Hms_rl Hpo2 Hnjf Hopjf Hms].
  - destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hni) as [er' [Her' [Hthr [Hopr _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnj) as [ea' [Hea' [Htha [Hopa _]]]].
    rewrite Hopi in Hopr. destruct (se_op er') as [| | | |sc_r'| | ] eqn:Eopr; try contradiction.
    rewrite Hopj in Hopa. destruct (se_op ea') as [| | | | |sc_a'| ] eqn:Eopa; try contradiction.
    eapply SwRelAcq; [exact Her'|exact Hea'|exact Eopr|exact Eopa|
      eapply scope_le_preserves_rf_observes; eauto|].
    destruct Hms as [Hr Ha]. rewrite <- Hthr, <- Htha.
    split; eapply threads_in_scope_monotone; eauto.
  - destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnif) as [efr' [Hefr' [Hthr [Hopr _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hniw) as [ew' [Hew' [Hthw [Hopw _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnjl) as [el' [Hel' [Hthl [Hopl _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnjf) as [efa' [Hefa' [Htha [Hopa _]]]].
    rewrite Hopif in Hopr. destruct (se_op efr') as [| | | | | |sc_r'] eqn:Eopr; try contradiction.
    rewrite Hopjf in Hopa. destruct (se_op efa') as [| | | | | |sc_a'] eqn:Eopa; try contradiction.
    destruct (op_scope_le_strong_write _ _ _ Hopw Hopiw) as [sc_w' [Hsw' Hlew]].
    destruct (op_scope_le_strong_read _ _ _ Hopl Hopjl) as [sc_l' [Hsl' Hlel]].
    eapply SwFenceFence;
      [exact Hefr'|exact Eopr|eapply scope_le_preserves_po; eauto|exact Hew'|exact Hsw'|
       eapply scope_le_preserves_rf_observes; eauto|exact Hel'|exact Hsl'| |
       eapply scope_le_preserves_po; eauto|exact Hefa'|exact Eopa|].
    + destruct Hms_wl as [Hw Hl]. rewrite <- Hthw, <- Hthl.
      split; eapply threads_in_scope_monotone; eauto.
    + destruct Hms as [Hr Ha]. rewrite <- Hthr, <- Htha.
      split; eapply threads_in_scope_monotone; eauto.
  - destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnif) as [efr' [Hefr' [Hthr [Hopr _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hniw) as [ew' [Hew' [Hthw [Hopw _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnja) as [ea' [Hea' [Htha [Hopa _]]]].
    rewrite Hopif in Hopr. destruct (se_op efr') as [| | | | | |sc_r'] eqn:Eopr; try contradiction.
    rewrite Hopja in Hopa. destruct (se_op ea') as [| | | | |sc_a'| ] eqn:Eopa; try contradiction.
    destruct (op_scope_le_strong_write _ _ _ Hopw Hopiw) as [sc_w' [Hsw' Hlew]].
    eapply SwFenceAcq;
      [exact Hefr'|exact Eopr|eapply scope_le_preserves_po; eauto|exact Hew'|exact Hsw'|
       eapply scope_le_preserves_rf_observes; eauto|exact Hea'|exact Eopa| |].
    + destruct Hms_wa as [Hw Ha]. rewrite <- Hthw, <- Htha.
      split; eapply threads_in_scope_monotone; eauto.
    + destruct Hms as [Hr Ha]. rewrite <- Hthr, <- Htha.
      split; eapply threads_in_scope_monotone; eauto.
  - destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnir) as [er' [Her' [Hthr [Hopr _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnjl) as [el' [Hel' [Hthl [Hopl _]]]].
    destruct (Forall2_nth_error_left _ _ _ _ _ _ _ Hle Hnjf) as [efa' [Hefa' [Htha [Hopa _]]]].
    rewrite Hopir in Hopr. destruct (se_op er') as [| | | |sc_r'| | ] eqn:Eopr; try contradiction.
    rewrite Hopjf in Hopa. destruct (se_op efa') as [| | | | | |sc_a'] eqn:Eopa; try contradiction.
    destruct (op_scope_le_strong_read _ _ _ Hopl Hopjl) as [sc_l' [Hsl' Hlel]].
    eapply SwRelFence;
      [exact Her'|exact Eopr|eapply scope_le_preserves_rf_observes; eauto|exact Hel'|exact Hsl'| |
       eapply scope_le_preserves_po; eauto|exact Hefa'|exact Eopa|].
    + destruct Hms_rl as [Hr Hl]. rewrite <- Hthr, <- Hthl.
      split; eapply threads_in_scope_monotone; eauto.
    + destruct Hms as [Hr Ha]. rewrite <- Hthr, <- Htha.
      split; eapply threads_in_scope_monotone; eauto.
Qed.

Theorem scope_le_preserves_hb : forall tr1 tr2 rf i j,
  trace_scope_le tr1 tr2 -> scoped_hb tr1 rf i j -> scoped_hb tr2 rf i j.
Proof.
  intros tr1 tr2 rf i j Hle Hhb. induction Hhb.
  - apply HbPo. eapply scope_le_preserves_po; eauto.
  - apply HbSw. eapply scope_le_preserves_sw; eauto.
  - eapply HbTrans; eauto.
Qed.

(** ** DRF-RA Payload Visibility Helpers *)

Lemma hb_eliminates_data_race : forall trace rf i j,
  scoped_hb trace rf i j -> ~ data_race trace rf i j /\ ~ data_race trace rf j i.
Proof.
  intros trace rf i j Hhb. split.
  - intros [_ (? & ? & _ & _ & _ & _ & Hno & _)]. exact (Hno Hhb).
  - intros [_ (? & ? & _ & _ & _ & _ & _ & Hno)]. exact (Hno Hhb).
Qed.

Lemma list_eq_from_nth_error : forall (A : Type) (l1 l2 : list A),
  length l1 = length l2 ->
  (forall n, (n < length l1)%nat -> nth_error l1 n = nth_error l2 n) ->
  l1 = l2.
Proof.
  intros A l1. induction l1 as [|x xs IH]; intros [|y ys] Hlen Hnth; cbn in *; try discriminate; try reflexivity.
  pose proof (Hnth 0%nat ltac:(lia)) as H0. cbn in H0. inversion H0; subst.
  f_equal. apply IH; [lia|].
  intros n Hn. exact (Hnth (S n) ltac:(lia)).
Qed.

Lemma scoped_writes_byte_conflict : forall trace pos r byte val,
  op_is_mem (se_op r) = true ->
  (byte < storage_bytes (se_width r))%nat ->
  scoped_writes_byte trace pos r byte val ->
  exists w, nth_error trace pos = Some w /\ scoped_byte_conflict w r.
Proof.
  intros trace pos r byte val Hmem Hbyte (w & Hpos & Hisw & Hdom & Hrng & _).
  exists w. split; [exact Hpos|].
  repeat split.
  - unfold op_is_mem. rewrite Hisw. reflexivity.
  - exact Hmem.
  - exact Hdom.
  - unfold se_end in *. lia.
  - unfold se_end in *. lia.
  - left. exact Hisw.
Qed.

Lemma scoped_writes_byte_same_write_conflict : forall trace j k r byte vj vk,
  scoped_writes_byte trace j r byte vj ->
  scoped_writes_byte trace k r byte vk ->
  exists wj wk,
    nth_error trace j = Some wj /\
    nth_error trace k = Some wk /\
    scoped_byte_conflict wj wk.
Proof.
  intros trace j k r byte vj vk
    (wj & Hj & Hiswj & Hdomj & Hrngj & _)
    (wk & Hk & Hiswk & Hdomk & Hrngk & _).
  exists wj, wk. repeat split; try assumption.
  - unfold op_is_mem. rewrite Hiswj. reflexivity.
  - unfold op_is_mem. rewrite Hiswk. reflexivity.
  - congruence.
  - lia.
  - lia.
  - left. exact Hiswj.
Qed.

(** No write other than [i_w] occurs strictly between [i_w] and [i_r] on the
    payload bytes of [e_r] (exclusive ownership of the payload across the
    release/acquire handoff). *)
Definition no_intervening_payload_write (trace : list scoped_event)
    (i_w i_r : nat) (e_r : scoped_event) : Prop :=
  forall k byte val,
    (i_w < k < i_r)%nat ->
    (byte < storage_bytes (se_width e_r))%nat ->
    ~ scoped_writes_byte trace k e_r byte val.

Lemma drf_ra_hb_exact_bytes : forall initial trace rf sources i_w i_r ew er,
  scoped_causal_visibility initial trace rf sources ->
  drf_ra_race_free trace rf ->
  nth_error trace i_w = Some ew ->
  nth_error trace i_r = Some er ->
  se_op ew = OpPlainStore ->
  se_op er = OpPlainLoad ->
  scoped_same_location ew er ->
  length (se_bytes ew) = storage_bytes (se_width ew) ->
  length (se_bytes er) = storage_bytes (se_width er) ->
  scoped_hb trace rf i_w i_r ->
  no_intervening_payload_write trace i_w i_r er ->
  se_bytes er = se_bytes ew.
Proof.
  intros initial trace rf sources i_w i_r ew er
    Hvis Hdrf Hw Hr Hopw Hopr (Hdom & Haddr & Hwid) Hlenw Hlenr Hhb Hnointerv.
  apply list_eq_from_nth_error; [congruence|].
  intros byte Hbyte.
  rewrite Hlenr in Hbyte.
  destruct (nth_error (se_bytes er) byte) as [vr|] eqn:Evr;
    [|exfalso; apply nth_error_None in Evr; lia].
  destruct (nth_error (se_bytes ew) byte) as [vw|] eqn:Evw;
    [|exfalso; apply nth_error_None in Evw; rewrite Hwid in Hlenw; lia].
  assert (Hisw : op_is_write (se_op ew) = true) by (rewrite Hopw; reflexivity).
  assert (Hisr : op_is_read (se_op er) = true) by (rewrite Hopr; reflexivity).
  assert (Hwb_w : scoped_writes_byte trace i_w er byte vw).
  { exists ew. repeat split; try assumption.
    - rewrite Haddr. lia.
    - unfold se_end. rewrite Haddr, Hwid. lia.
    - rewrite Haddr. replace (se_address er + Z.of_nat byte - se_address er) with (Z.of_nat byte) by lia.
      rewrite Nat2Z.id. exact Evw. }
  destruct (Hvis i_r er byte vr Hr Hisr Hbyte Evr) as [[|src] [_ Hsrc]]; cbn in Hsrc.
  - exfalso. destruct Hsrc as [_ Hno]. exact (Hno i_w vw Hwb_w Hhb).
  - destruct Hsrc as (Hwb_src & Hnot_future & Hlatest).
    destruct (Nat.eq_dec src i_w) as [->|Hneq].
    + destruct Hwb_src as (w' & Hw' & _ & _ & _ & Hval').
      rewrite Hw in Hw'. inversion Hw'; subst w'.
      rewrite Haddr in Hval'.
      replace (se_address er + Z.of_nat byte - se_address er) with (Z.of_nat byte) in Hval' by lia.
      rewrite Nat2Z.id in Hval'. congruence.
    + exfalso.
      destruct (Nat.lt_trichotomy src i_w) as [Hlt|[Heq|Hgt]].
      * destruct (scoped_writes_byte_same_write_conflict _ _ _ _ _ _ _ Hwb_src Hwb_w)
          as (ws & ww & Hws & Hww & Hconf).
        rewrite Hw in Hww. inversion Hww; subst ww.
        apply (Hdrf src i_w).
        split; [exact Hneq|]. exists ws, ew.
        split; [exact Hws|split; [exact Hw|split; [exact Hconf|split]]].
        -- right. rewrite Hopw. reflexivity.
        -- split.
           ++ intro Hhb_siw. exact (Hlatest i_w vw Hwb_w Hhb Hhb_siw).
           ++ intro Hhb_iws. apply scoped_hb_strict in Hhb_iws. lia.
      * contradiction.
      * destruct (Nat.lt_trichotomy src i_r) as [Hmid|[Heq2|Hafter]].
        -- exact (Hnointerv src byte vr (conj Hgt Hmid) Hbyte Hwb_src).
        -- subst src. destruct Hwb_src as (w' & Hw' & Hisw' & _).
           rewrite Hr in Hw'. inversion Hw'; subst w'. rewrite Hopr in Hisw'. discriminate.
        -- destruct (scoped_writes_byte_conflict _ _ _ _ _ ltac:(unfold op_is_mem; rewrite Hisr; apply Bool.orb_true_r) Hbyte Hwb_src)
             as (ws & Hws & Hconf).
           apply (Hdrf src i_r).
           split; [lia|]. exists ws, er.
           split; [exact Hws|split; [exact Hr|split; [exact Hconf|split]]].
           ++ right. rewrite Hopr. reflexivity.
           ++ split; [intro Hhb_sir; apply scoped_hb_strict in Hhb_sir; lia|exact Hnot_future].
Qed.

(** ** Theorem 1: Direct Release-Acquire Message-Passing Soundness *)

Theorem drf_ra_message_passing_sound :
  forall initial trace rf sources sc prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er,
    scoped_causal_visibility initial trace rf sources ->
    drf_ra_race_free trace rf ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_rel = Some erel ->
    se_thread ew = prod ->
    se_thread erel = prod ->
    se_op ew = OpPlainStore ->
    se_op erel = OpReleaseStore sc ->
    (i_pw < i_rel)%nat ->
    nth_error trace i_acq = Some eacq ->
    nth_error trace i_pr = Some er ->
    se_thread eacq = cons ->
    se_thread er = cons ->
    se_op eacq = OpAcquireLoad sc ->
    se_op er = OpPlainLoad ->
    (i_acq < i_pr)%nat ->
    rf_observes trace rf i_rel i_acq ->
    threads_in_scope sc prod cons ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros initial trace rf sources sc prod cons
         i_pw i_rel i_acq i_pr ew erel eacq er
         Hvis Hdrf Hw Hrel Htw Htrel Hopw Hoprel Hpo_p
         Hacq Hr Htacq Htr Hopacq Hopr Hpo_c
         Hrf Hsc Hloc Hlenw Hlenr Hnointerv.
  assert (Hhb_p : scoped_hb trace rf i_pw i_rel).
  { apply HbPo. split; [exact Hpo_p|]. exists ew, erel. repeat split; congruence. }
  assert (Hsw : scoped_hb trace rf i_rel i_acq).
  { apply HbSw. eapply SwRelAcq; eauto.
    rewrite Htrel, Htacq. split; exact Hsc. }
  assert (Hhb_c : scoped_hb trace rf i_acq i_pr).
  { apply HbPo. split; [exact Hpo_c|]. exists eacq, er. repeat split; congruence. }
  assert (Hhb : scoped_hb trace rf i_pw i_pr).
  { eapply HbTrans; [exact Hhb_p|eapply HbTrans; [exact Hsw|exact Hhb_c]]. }
  destruct (hb_eliminates_data_race _ _ _ _ Hhb) as [Hnr1 Hnr2].
  repeat split; try assumption.
  eapply drf_ra_hb_exact_bytes; eauto.
Qed.

(** ** Theorem 2: Fence-Based Release-Acquire Message-Passing Soundness *)

Theorem drf_ra_fence_message_passing_sound :
  forall initial trace rf sources sc sc_w sc_l prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er,
    scoped_causal_visibility initial trace rf sources ->
    drf_ra_race_free trace rf ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_fr = Some efr ->
    nth_error trace i_fw = Some efw ->
    se_thread ew = prod ->
    se_thread efr = prod ->
    se_thread efw = prod ->
    se_op ew = OpPlainStore ->
    se_op efr = OpFenceAcqRel sc ->
    op_is_strong_write (se_op efw) sc_w ->
    (i_pw < i_fr)%nat ->
    (i_fr < i_fw)%nat ->
    nth_error trace i_fl = Some efl ->
    nth_error trace i_fa = Some efa ->
    nth_error trace i_pr = Some er ->
    se_thread efl = cons ->
    se_thread efa = cons ->
    se_thread er = cons ->
    op_is_strong_read (se_op efl) sc_l ->
    se_op efa = OpFenceAcqRel sc ->
    se_op er = OpPlainLoad ->
    (i_fl < i_fa)%nat ->
    (i_fa < i_pr)%nat ->
    rf_observes trace rf i_fw i_fl ->
    threads_in_scope sc prod cons ->
    morally_strong sc_w sc_l prod cons ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros initial trace rf sources sc sc_w sc_l prod cons
         i_pw i_fr i_fw i_fl i_fa i_pr ew efr efw efl efa er
         Hvis Hdrf Hw Hfr Hfw Htw Htfr Htfw Hopw Hopfr Hopfw Hlt1 Hlt2
         Hfl Hfa Hr Htfl Htfa Htr Hopfl Hopfa Hopr Hlt3 Hlt4
         Hrf Hsc Hms_wl Hloc Hlenw Hlenr Hnointerv.
  assert (Hhb_p : scoped_hb trace rf i_pw i_fr).
  { apply HbPo. split; [exact Hlt1|]. exists ew, efr. repeat split; congruence. }
  assert (Hpo_rel : scoped_po trace i_fr i_fw).
  { split; [exact Hlt2|]. exists efr, efw. repeat split; congruence. }
  assert (Hpo_acq : scoped_po trace i_fl i_fa).
  { split; [exact Hlt3|]. exists efl, efa. repeat split; congruence. }
  assert (Hsw : scoped_hb trace rf i_fr i_fa).
  { apply HbSw.
    eapply SwFenceFence with
      (i_w := i_fw) (j_l := i_fl)
      (e_fr := efr) (e_w := efw) (e_l := efl) (e_fa := efa)
      (sc_r := sc) (sc_w := sc_w) (sc_l := sc_l) (sc_a := sc);
      try assumption.
    - rewrite Htfw, Htfl. exact Hms_wl.
    - rewrite Htfr, Htfa. split; exact Hsc. }
  assert (Hhb_c : scoped_hb trace rf i_fa i_pr).
  { apply HbPo. split; [exact Hlt4|]. exists efa, er. repeat split; congruence. }
  assert (Hhb : scoped_hb trace rf i_pw i_pr).
  { eapply HbTrans; [exact Hhb_p|eapply HbTrans; [exact Hsw|exact Hhb_c]]. }
  destruct (hb_eliminates_data_race _ _ _ _ Hhb) as [Hnr1 Hnr2].
  repeat split; try assumption.
  eapply drf_ra_hb_exact_bytes; eauto.
Qed.

(** ** Theorem 3: Multi-Hop Ownership Transfer (Stream-K / Persistent CTA Chains) *)

Record handoff_hop := {
  hop_entry : nat;
  hop_rel : nat;
  hop_acq : nat;
  hop_exit : nat;
}.

Definition valid_handoff_hop (trace : list scoped_event) (rf : nat -> nat -> Prop)
    (h : handoff_hop) : Prop :=
  scoped_po trace (hop_entry h) (hop_rel h) /\
  scoped_sw trace rf (hop_rel h) (hop_acq h) /\
  scoped_po trace (hop_acq h) (hop_exit h).

Inductive ownership_chain (trace : list scoped_event) (rf : nat -> nat -> Prop)
    : nat -> nat -> list handoff_hop -> Prop :=
  | ChainSingle : forall h,
      valid_handoff_hop trace rf h ->
      ownership_chain trace rf (hop_entry h) (hop_exit h) [h]
  | ChainCons : forall h rest final_idx,
      valid_handoff_hop trace rf h ->
      (match rest with
       | [] => False
       | h_next :: _ =>
           hop_exit h = hop_entry h_next \/
           scoped_po trace (hop_exit h) (hop_entry h_next)
       end) ->
      ownership_chain trace rf
        (match rest with [] => 0%nat | h_next :: _ => hop_entry h_next end)
        final_idx rest ->
      ownership_chain trace rf (hop_entry h) final_idx (h :: rest).

Lemma valid_handoff_hop_hb : forall trace rf h,
  valid_handoff_hop trace rf h ->
  scoped_hb trace rf (hop_entry h) (hop_exit h).
Proof.
  intros trace rf h (Hpo1 & Hsw & Hpo2).
  eapply HbTrans; [apply HbPo; exact Hpo1|eapply HbTrans; [apply HbSw; exact Hsw|apply HbPo; exact Hpo2]].
Qed.

Lemma ownership_chain_hb : forall trace rf start_idx end_idx hops,
  ownership_chain trace rf start_idx end_idx hops ->
  scoped_hb trace rf start_idx end_idx.
Proof.
  intros trace rf start_idx end_idx hops H.
  induction H as [h Hh | h rest final_idx Hh Hlink Hrest IH].
  - apply valid_handoff_hop_hb; exact Hh.
  - destruct rest as [|h_next tail]; [contradiction|].
    pose proof (valid_handoff_hop_hb _ _ _ Hh) as Hhb1.
    destruct Hlink as [Heq | Hpo].
    + rewrite Heq in Hhb1. eapply HbTrans; [exact Hhb1|exact IH].
    + eapply HbTrans; [exact Hhb1|eapply HbTrans; [apply HbPo; exact Hpo|exact IH]].
Qed.

Theorem drf_ra_ownership_chain_sound :
  forall initial trace rf sources hops i_pw i_pr ew er,
    scoped_causal_visibility initial trace rf sources ->
    drf_ra_race_free trace rf ->
    ownership_chain trace rf i_pw i_pr hops ->
    nth_error trace i_pw = Some ew ->
    nth_error trace i_pr = Some er ->
    se_op ew = OpPlainStore ->
    se_op er = OpPlainLoad ->
    scoped_same_location ew er ->
    length (se_bytes ew) = storage_bytes (se_width ew) ->
    length (se_bytes er) = storage_bytes (se_width er) ->
    no_intervening_payload_write trace i_pw i_pr er ->
    scoped_hb trace rf i_pw i_pr /\
    ~ data_race trace rf i_pw i_pr /\
    ~ data_race trace rf i_pr i_pw /\
    se_bytes er = se_bytes ew.
Proof.
  intros initial trace rf sources hops i_pw i_pr ew er
         Hvis Hdrf Hchain Hw Hr Hopw Hopr Hloc Hlenw Hlenr Hnointerv.
  pose proof (ownership_chain_hb _ _ _ _ _ Hchain) as Hhb.
  destruct (hb_eliminates_data_race _ _ _ _ Hhb) as [Hnr1 Hnr2].
  repeat split; try assumption.
  eapply drf_ra_hb_exact_bytes; eauto.
Qed.

(** ** Theorem 4: Scope-Mismatch Counterexamples & Non-Vacuity *)

Lemma scoped_sw_endpoints : forall trace rf i j,
  scoped_sw trace rf i j ->
  exists ei ej sc_r sc_a,
    nth_error trace i = Some ei /\
    nth_error trace j = Some ej /\
    op_scope (se_op ei) = Some sc_r /\
    op_scope (se_op ej) = Some sc_a /\
    morally_strong sc_r sc_a (se_thread ei) (se_thread ej).
Proof.
  intros trace rf i j Hsw; destruct Hsw as
    [i j er ea sc_r sc_a Hni Hnj Hopi Hopj Hrf Hms
    |i_f i_w j_l j_f e_fr e_w e_l e_fa sc_r sc_w sc_l sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnjl Hopjl Hms_wl Hpo2 Hnjf Hopjf Hms
    |i_f i_w j_a e_fr e_w ea sc_r sc_w sc_a
       Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnja Hopja Hms_wa Hms
    |i_r j_l j_f er e_l e_fa sc_r sc_l sc_a
       Hnir Hopir Hrf Hnjl Hopjl Hms_rl Hpo2 Hnjf Hopjf Hms].
  - exists er, ea, sc_r, sc_a. rewrite Hopi, Hopj. destruct Hms. repeat split; auto.
  - exists e_fr, e_fa, sc_r, sc_a. rewrite Hopif, Hopjf. destruct Hms. repeat split; auto.
  - exists e_fr, ea, sc_r, sc_a. rewrite Hopif, Hopja. destruct Hms. repeat split; auto.
  - exists er, e_fa, sc_r, sc_a. rewrite Hopir, Hopjf. destruct Hms. repeat split; auto.
Qed.

Definition trace_max_scope (sc_max : sync_scope) (trace : list scoped_event) : Prop :=
  Forall (fun e => match op_scope (se_op e) with
                   | None => True
                   | Some sc => scope_le sc sc_max
                   end) trace.

Lemma trace_max_scope_nth : forall sc_max trace i e sc,
  trace_max_scope sc_max trace ->
  nth_error trace i = Some e ->
  op_scope (se_op e) = Some sc ->
  scope_le sc sc_max.
Proof.
  intros sc_max trace i e sc Hmax Hnth Hop.
  unfold trace_max_scope in Hmax.
  rewrite Forall_forall in Hmax.
  pose proof (nth_error_In _ _ Hnth) as Hin.
  specialize (Hmax e Hin). rewrite Hop in Hmax. exact Hmax.
Qed.

Lemma scoped_hb_within_max_scope : forall sc_max trace rf i j,
  trace_max_scope sc_max trace ->
  scoped_hb trace rf i j ->
  exists ei ej,
    nth_error trace i = Some ei /\
    nth_error trace j = Some ej /\
    threads_in_scope sc_max (se_thread ei) (se_thread ej).
Proof.
  intros sc_max trace rf i j Hmax Hhb. induction Hhb.
  - destruct H as [_ [ei [ej [Hi [Hj Hth]]]]].
    exists ei, ej. split; [exact Hi|split; [exact Hj|]].
    rewrite Hth. apply threads_in_scope_refl.
  - destruct (scoped_sw_endpoints _ _ _ _ H) as (ei & ej & sc_r & sc_a & Hi & Hj & Hopi & _ & [Hmr _]).
    exists ei, ej. split; [exact Hi|split; [exact Hj|]].
    eapply threads_in_scope_monotone; [eapply trace_max_scope_nth; [exact Hmax|exact Hi|exact Hopi]|exact Hmr].
  - destruct IHHhb1 as (ei & ek1 & Hi & Hk1 & H1).
    destruct IHHhb2 as (ek2 & ej & Hk2 & Hj & H2).
    rewrite Hk1 in Hk2. inversion Hk2; subst ek2.
    exists ei, ej. split; [exact Hi|split; [exact Hj|]].
    eapply threads_in_scope_trans; eauto.
Qed.

Theorem scope_cta_no_cross_cta_sync :
  forall trace rf i j ei ej,
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    st_cta (se_thread ei) <> st_cta (se_thread ej) ->
    (op_scope (se_op ei) = Some ScopeCta \/ op_scope (se_op ej) = Some ScopeCta) ->
    ~ scoped_sw trace rf i j.
Proof.
  intros trace rf i j ei ej Hi Hj Hcta Hsc Hsw.
  destruct (scoped_sw_endpoints _ _ _ _ Hsw) as (ei' & ej' & sc_r & sc_a & Hi' & Hj' & Hopi & Hopj & [Hr Ha]).
  rewrite Hi in Hi'. inversion Hi'; subst ei'.
  rewrite Hj in Hj'. inversion Hj'; subst ej'.
  destruct Hsc as [Hsc|Hsc].
  - rewrite Hsc in Hopi. inversion Hopi; subst sc_r.
    destruct Hr as (_ & _ & Hsame). contradiction.
  - rewrite Hsc in Hopj. inversion Hopj; subst sc_a.
    destruct Ha as (_ & _ & Hsame). contradiction.
Qed.

Theorem scope_cta_trace_no_cross_cta_hb :
  forall trace rf i j ei ej,
    trace_max_scope ScopeCta trace ->
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    st_cta (se_thread ei) <> st_cta (se_thread ej) ->
    ~ scoped_hb trace rf i j.
Proof.
  intros trace rf i j ei ej Hmax Hi Hj Hcta Hhb.
  destruct (scoped_hb_within_max_scope _ _ _ _ _ Hmax Hhb) as (ei' & ej' & Hi' & Hj' & (_ & _ & Hsame)).
  rewrite Hi in Hi'. inversion Hi'; subst ei'.
  rewrite Hj in Hj'. inversion Hj'; subst ej'.
  contradiction.
Qed.

Theorem scope_cluster_no_cross_cluster_sync :
  forall trace rf i j ei ej,
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    st_cluster (se_thread ei) <> st_cluster (se_thread ej) ->
    (op_scope (se_op ei) = Some ScopeCluster \/ op_scope (se_op ej) = Some ScopeCluster) ->
    ~ scoped_sw trace rf i j.
Proof.
  intros trace rf i j ei ej Hi Hj Hcl Hsc Hsw.
  destruct (scoped_sw_endpoints _ _ _ _ Hsw) as (ei' & ej' & sc_r & sc_a & Hi' & Hj' & Hopi & Hopj & [Hr Ha]).
  rewrite Hi in Hi'. inversion Hi'; subst ei'.
  rewrite Hj in Hj'. inversion Hj'; subst ej'.
  destruct Hsc as [Hsc|Hsc].
  - rewrite Hsc in Hopi. inversion Hopi; subst sc_r.
    destruct Hr as (_ & Hsame). contradiction.
  - rewrite Hsc in Hopj. inversion Hopj; subst sc_a.
    destruct Ha as (_ & Hsame). contradiction.
Qed.

Theorem scope_gpu_no_cross_gpu_sync :
  forall trace rf i j ei ej,
    nth_error trace i = Some ei ->
    nth_error trace j = Some ej ->
    st_gpu (se_thread ei) <> st_gpu (se_thread ej) ->
    (op_scope (se_op ei) = Some ScopeGpu \/ op_scope (se_op ej) = Some ScopeGpu) ->
    ~ scoped_sw trace rf i j.
Proof.
  intros trace rf i j ei ej Hi Hj Hgpu Hsc Hsw.
  destruct (scoped_sw_endpoints _ _ _ _ Hsw) as (ei' & ej' & sc_r & sc_a & Hi' & Hj' & Hopi & Hopj & [Hr Ha]).
  rewrite Hi in Hi'. inversion Hi'; subst ei'.
  rewrite Hj in Hj'. inversion Hj'; subst ej'.
  destruct Hsc as [Hsc|Hsc].
  - rewrite Hsc in Hopi. inversion Hopi; subst sc_r. cbn in Hr. contradiction.
  - rewrite Hsc in Hopj. inversion Hopj; subst sc_a. cbn in Ha. contradiction.
Qed.

(** Concrete 4-event message-passing trace witnessing separation of all four
    scopes: [cta < cluster < gpu < sys]. *)
Section ScopeSeparationWitness.

  Definition mp_payload_bytes : list Z := [42; 0; 0; 0].
  Definition mp_flag_bytes : list Z := [1; 0; 0; 0].

  Definition mp_trace (sc : sync_scope) (prod cons : scoped_thread) : list scoped_event :=
    [ {| se_thread := prod; se_op := OpPlainStore; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := mp_payload_bytes |};
      {| se_thread := prod; se_op := OpReleaseStore sc; se_domain := GlobalDomain;
         se_allocation := 1%nat; se_base := 128; se_offset := 0;
         se_width := Store32; se_bytes := mp_flag_bytes |};
      {| se_thread := cons; se_op := OpAcquireLoad sc; se_domain := GlobalDomain;
         se_allocation := 1%nat; se_base := 128; se_offset := 0;
         se_width := Store32; se_bytes := mp_flag_bytes |};
      {| se_thread := cons; se_op := OpPlainLoad; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := mp_payload_bytes |} ].

  Definition mp_rf (iw ir : nat) : Prop := iw = 1%nat /\ ir = 2%nat.

  Definition cta0_gpu0 : scoped_thread := {| st_gpu := 0; st_cluster := 0; st_cta := 0; st_tid := 0 |}.
  Definition cta1_same_cluster : scoped_thread := {| st_gpu := 0; st_cluster := 0; st_cta := 1; st_tid := 0 |}.
  Definition cta1_other_cluster : scoped_thread := {| st_gpu := 0; st_cluster := 1; st_cta := 1; st_tid := 0 |}.
  Definition cta0_gpu1 : scoped_thread := {| st_gpu := 1; st_cluster := 0; st_cta := 0; st_tid := 0 |}.

  Theorem scope_cta_cross_cta_counterexample :
    ~ scoped_sw (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster) mp_rf 1%nat 2%nat /\
    ~ scoped_hb (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster) mp_rf 0%nat 3%nat /\
    data_race (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster) mp_rf 0%nat 3%nat.
  Proof.
    assert (Hmax : trace_max_scope ScopeCta (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster)).
    { unfold trace_max_scope, mp_trace. repeat constructor; cbn; apply scope_le_refl. }
    assert (Hnosw : ~ scoped_sw (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster) mp_rf 1%nat 2%nat).
    { eapply scope_cta_no_cross_cta_sync; cbn; try reflexivity; discriminate || (left; reflexivity). }
    assert (Hnohb : ~ scoped_hb (mp_trace ScopeCta cta0_gpu0 cta1_same_cluster) mp_rf 0%nat 3%nat).
    { eapply scope_cta_trace_no_cross_cta_hb; [exact Hmax|reflexivity|reflexivity|cbn; discriminate]. }
    split; [exact Hnosw|split; [exact Hnohb|]].
    split; [discriminate|].
    eexists _, _.
    split; [reflexivity|split; [reflexivity|]].
    split.
    - unfold scoped_byte_conflict, scoped_intervals_overlap, se_address, se_end; cbn.
      repeat split; try reflexivity; try lia.
    - split; [left; reflexivity|].
      split; [exact Hnohb|intro Hrev; apply scoped_hb_strict in Hrev; lia].
  Qed.

  Theorem scope_cluster_same_cluster_sync :
    scoped_sw (mp_trace ScopeCluster cta0_gpu0 cta1_same_cluster) mp_rf 1%nat 2%nat /\
    scoped_hb (mp_trace ScopeCluster cta0_gpu0 cta1_same_cluster) mp_rf 0%nat 3%nat.
  Proof.
    assert (Hsw : scoped_sw (mp_trace ScopeCluster cta0_gpu0 cta1_same_cluster) mp_rf 1%nat 2%nat).
    { eapply SwRelAcq; try reflexivity.
      - split; [lia|]. split; [split; reflexivity|].
        eexists _, _. repeat split; reflexivity.
      - split; cbn; auto. }
    split; [exact Hsw|].
    eapply HbTrans with (k := 1%nat).
    - apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
    - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
      apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
  Qed.

  Theorem scope_gpu_cross_cta_sync :
    scoped_sw (mp_trace ScopeGpu cta0_gpu0 cta1_other_cluster) mp_rf 1%nat 2%nat /\
    scoped_hb (mp_trace ScopeGpu cta0_gpu0 cta1_other_cluster) mp_rf 0%nat 3%nat.
  Proof.
    assert (Hsw : scoped_sw (mp_trace ScopeGpu cta0_gpu0 cta1_other_cluster) mp_rf 1%nat 2%nat).
    { eapply SwRelAcq; try reflexivity.
      - split; [lia|]. split; [split; reflexivity|].
        eexists _, _. repeat split; reflexivity.
      - split; cbn; auto. }
    split; [exact Hsw|].
    eapply HbTrans with (k := 1%nat).
    - apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
    - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
      apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
  Qed.

  Theorem scope_sys_cross_gpu_sync :
    scoped_sw (mp_trace ScopeSys cta0_gpu0 cta0_gpu1) mp_rf 1%nat 2%nat /\
    scoped_hb (mp_trace ScopeSys cta0_gpu0 cta0_gpu1) mp_rf 0%nat 3%nat.
  Proof.
    assert (Hsw : scoped_sw (mp_trace ScopeSys cta0_gpu0 cta0_gpu1) mp_rf 1%nat 2%nat).
    { eapply SwRelAcq; try reflexivity.
      - split; [lia|]. split; [split; reflexivity|].
        eexists _, _. repeat split; reflexivity.
      - split; cbn; trivial. }
    split; [exact Hsw|].
    eapply HbTrans with (k := 1%nat).
    - apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
    - eapply HbTrans with (k := 2%nat); [apply HbSw; exact Hsw|].
      apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
  Qed.

  (** ** Non-vacuity and PTX MCM Fence Soundness Witnesses *)

  Definition fence_mp_trace_with (op_w op_l : scoped_op)
      (prod cons : scoped_thread) : list scoped_event :=
    [ {| se_thread := prod; se_op := OpPlainStore; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := mp_payload_bytes |};
      {| se_thread := prod; se_op := OpFenceAcqRel ScopeGpu; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := [] |};
      {| se_thread := prod; se_op := op_w; se_domain := GlobalDomain;
         se_allocation := 1%nat; se_base := 128; se_offset := 0;
         se_width := Store32; se_bytes := mp_flag_bytes |};
      {| se_thread := cons; se_op := op_l; se_domain := GlobalDomain;
         se_allocation := 1%nat; se_base := 128; se_offset := 0;
         se_width := Store32; se_bytes := mp_flag_bytes |};
      {| se_thread := cons; se_op := OpFenceAcqRel ScopeGpu; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := [] |};
      {| se_thread := cons; se_op := OpPlainLoad; se_domain := GlobalDomain;
         se_allocation := 0%nat; se_base := 0; se_offset := 0;
         se_width := Store32; se_bytes := mp_payload_bytes |} ].

  Definition fence_mp_trace : list scoped_event :=
    fence_mp_trace_with (OpRelaxedStore ScopeGpu) (OpRelaxedLoad ScopeGpu)
      cta0_gpu0 cta1_other_cluster.

  Definition fence_mp_rf (iw ir : nat) : Prop := iw = 2%nat /\ ir = 3%nat.

  Definition fence_mp_sources : read_sources :=
    fun i _ =>
      if Nat.eqb i 3%nat then Some (WriteSource 2%nat)
      else if Nat.eqb i 5%nat then Some (WriteSource 0%nat)
      else None.

  Definition fence_mp_ev0 : scoped_event :=
    {| se_thread := cta0_gpu0; se_op := OpPlainStore; se_domain := GlobalDomain;
       se_allocation := 0%nat; se_base := 0; se_offset := 0;
       se_width := Store32; se_bytes := mp_payload_bytes |}.

  Definition fence_mp_ev5 : scoped_event :=
    {| se_thread := cta1_other_cluster; se_op := OpPlainLoad; se_domain := GlobalDomain;
       se_allocation := 0%nat; se_base := 0; se_offset := 0;
       se_width := Store32; se_bytes := mp_payload_bytes |}.

  Lemma fence_mp_hb_0_5 : scoped_hb fence_mp_trace fence_mp_rf 0%nat 5%nat.
  Proof.
    assert (Hsw : scoped_sw fence_mp_trace fence_mp_rf 1%nat 4%nat).
    { eapply SwFenceFence with (i_w := 2%nat) (j_l := 3%nat)
        (sc_r := ScopeGpu) (sc_w := ScopeGpu) (sc_l := ScopeGpu) (sc_a := ScopeGpu);
        try reflexivity.
      - split; [lia|]. eexists _, _. repeat split; reflexivity.
      - left; reflexivity.
      - split; [lia|]. split; [split; reflexivity|].
        eexists _, _. repeat split; reflexivity.
      - left; reflexivity.
      - split; cbn; reflexivity.
      - split; [lia|]. eexists _, _. repeat split; reflexivity.
      - split; cbn; reflexivity. }
    eapply HbTrans with (k := 1%nat).
    - apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
    - eapply HbTrans with (k := 4%nat); [apply HbSw; exact Hsw|].
      apply HbPo. split; [lia|]. eexists _, _. repeat split; reflexivity.
  Qed.

  Theorem fence_mp_nonvacuous_witness :
    forall initial,
      drf_ra_race_free fence_mp_trace fence_mp_rf /\
      scoped_causal_visibility initial fence_mp_trace fence_mp_rf fence_mp_sources /\
      scoped_hb fence_mp_trace fence_mp_rf 0%nat 5%nat /\
      ~ data_race fence_mp_trace fence_mp_rf 0%nat 5%nat /\
      ~ data_race fence_mp_trace fence_mp_rf 5%nat 0%nat /\
      se_bytes fence_mp_ev5 = se_bytes fence_mp_ev0.
  Proof.
    intro initial.
    assert (Hdrf : drf_ra_race_free fence_mp_trace fence_mp_rf).
    { intros i j (Hneq & a & b & Hi & Hj & Hconf & Hplain & Hnoij & Hnoji).
      unfold fence_mp_trace, fence_mp_trace_with in Hi, Hj.
      destruct i as [|[|[|[|[|[|i']]]]]]; cbn in Hi; try (rewrite nth_error_nil in Hi; discriminate);
        injection Hi as <-;
      destruct j as [|[|[|[|[|[|j']]]]]]; cbn in Hj; try (rewrite nth_error_nil in Hj; discriminate);
        injection Hj as <-;
      try contradiction;
      destruct Hconf as (Hm1 & Hm2 & _ & [Hov1 Hov2] & Hw);
        unfold se_address, se_end in Hov1, Hov2; cbn in Hm1, Hm2, Hov1, Hov2, Hw, Hplain;
        try discriminate; try lia;
        try (destruct Hplain as [Hp|Hp]; discriminate Hp).
      - exact (Hnoij fence_mp_hb_0_5).
      - exact (Hnoji fence_mp_hb_0_5). }
    assert (Hvis : scoped_causal_visibility initial fence_mp_trace fence_mp_rf fence_mp_sources).
    { intros i r byte value Hi Hread Hbyte Hval.
      unfold fence_mp_trace, fence_mp_trace_with in Hi.
      destruct i as [|[|[|[|[|[|i']]]]]]; cbn in Hi; try (rewrite nth_error_nil in Hi; discriminate);
        injection Hi as <-; cbn in Hread; try discriminate.
      - exists (WriteSource 2%nat). split; [reflexivity|].
        cbn [scoped_source_constraints]. repeat split.
        + eexists. repeat split; try reflexivity.
          * unfold se_address; cbn [se_base se_offset]. lia.
          * unfold se_end, se_address; cbn [se_base se_offset se_width storage_bytes] in *. lia.
          * unfold se_address; cbn [se_base se_offset se_bytes] in *.
            replace (Z.to_nat (128 + 0 + Z.of_nat byte - (128 + 0))) with byte by lia.
            exact Hval.
        + intro Hhb. apply scoped_hb_strict in Hhb. lia.
        + intros k other (w & Hk & Hisw & _ & Hrng & _) Hhb_k3 Hhb_2k.
          apply scoped_hb_strict in Hhb_k3. apply scoped_hb_strict in Hhb_2k. lia.
      - exists (WriteSource 0%nat). split; [reflexivity|].
        cbn [scoped_source_constraints]. repeat split.
        + eexists. repeat split; try reflexivity.
          * unfold se_address; cbn [se_base se_offset]. lia.
          * unfold se_end, se_address; cbn [se_base se_offset se_width storage_bytes] in *. lia.
          * unfold se_address; cbn [se_base se_offset se_bytes] in *.
            replace (Z.to_nat (0 + 0 + Z.of_nat byte - (0 + 0))) with byte by lia.
            exact Hval.
        + intro Hhb. apply scoped_hb_strict in Hhb. lia.
        + intros k other (w & Hk & Hisw & _ & Hrng & _) Hhb_k5 Hhb_0k.
          unfold fence_mp_trace, fence_mp_trace_with in Hk.
          destruct k as [|[|[|[|[|[|k']]]]]]; cbn in Hk; try (rewrite nth_error_nil in Hk; discriminate);
            injection Hk as <-; cbn in Hisw; try discriminate.
          * apply scoped_hb_strict in Hhb_0k. lia.
          * unfold se_end, se_address in Hrng; cbn [se_base se_offset se_width storage_bytes] in *; lia. }
    assert (Hmp :
      scoped_hb fence_mp_trace fence_mp_rf 0%nat 5%nat /\
      ~ data_race fence_mp_trace fence_mp_rf 0%nat 5%nat /\
      ~ data_race fence_mp_trace fence_mp_rf 5%nat 0%nat /\
      se_bytes fence_mp_ev5 = se_bytes fence_mp_ev0).
    { eapply drf_ra_fence_message_passing_sound
        with (initial := initial) (sources := fence_mp_sources)
             (sc := ScopeGpu) (sc_w := ScopeGpu) (sc_l := ScopeGpu)
             (prod := cta0_gpu0) (cons := cta1_other_cluster)
             (i_pw := 0%nat) (i_fr := 1%nat) (i_fw := 2%nat)
             (i_fl := 3%nat) (i_fa := 4%nat) (i_pr := 5%nat);
        try exact Hvis; try exact Hdrf; try reflexivity; try lia.
      - left; reflexivity.
      - left; reflexivity.
      - split; [lia|]. split; [split; reflexivity|].
        eexists _, _. repeat split; reflexivity.
      - split; reflexivity.
      - repeat split; reflexivity.
      - intros k byte val [Hk1 Hk2] Hbyte (w & Hk & Hisw & _ & Hrng & _).
        unfold fence_mp_trace, fence_mp_trace_with in Hk.
        destruct k as [|[|[|[|[|[|k']]]]]]; cbn in Hk; try (rewrite nth_error_nil in Hk; discriminate); try lia;
          injection Hk as <-; cbn in Hisw; try discriminate.
        unfold fence_mp_ev5, se_end, se_address in Hrng, Hbyte; cbn [se_base se_offset se_width storage_bytes] in Hrng, Hbyte; lia. }
    split; [exact Hdrf|split; [exact Hvis|exact Hmp]].
  Qed.

  Theorem fence_plain_flag_no_sw_counterexample :
    ~ scoped_sw (fence_mp_trace_with OpPlainStore OpPlainLoad cta0_gpu0 cta1_other_cluster)
                fence_mp_rf 1%nat 4%nat /\
    ~ scoped_sw (fence_mp_trace_with (OpRelaxedStore ScopeCta) (OpRelaxedLoad ScopeCta)
                                     cta0_gpu0 cta1_same_cluster)
                fence_mp_rf 1%nat 4%nat.
  Proof.
    split; intro Hsw;
      inversion Hsw as
        [i j er ea sc_r sc_a Hni Hnj Hopi Hopj Hrf Hms
        |i_f i_w j_l j_f e_fr e_w e_l e_fa sc_r sc_w sc_l sc_a
           Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnjl Hopjl Hms_wl Hpo2 Hnjf Hopjf Hms
        |i_f i_w j_a e_fr e_w ea sc_r sc_w sc_a
           Hnif Hopif Hpo1 Hniw Hopiw Hrf Hnja Hopja Hms_wa Hms
        |i_r j_l j_f er e_l e_fa sc_r sc_l sc_a
           Hnir Hopir Hrf Hnjl Hopjl Hms_rl Hpo2 Hnjf Hopjf Hms];
      subst;
      try (cbn in Hni; injection Hni as <-; discriminate);
      try (cbn in Hnja; injection Hnja as <-; discriminate);
      try (cbn in Hnir; injection Hnir as <-; discriminate).
    - destruct Hrf as (_ & [Hiw _] & _). subst i_w.
      cbn in Hniw. injection Hniw as <-.
      destruct Hopiw as [Hopiw|Hopiw]; discriminate Hopiw.
    - destruct Hrf as (_ & [Hiw Hjl] & _). subst i_w j_l.
      cbn in Hniw, Hnjl. injection Hniw as <-. injection Hnjl as <-.
      destruct Hopiw as [Hopiw|Hopiw]; inversion Hopiw; subst sc_w.
      destruct Hms_wl as [(_ & _ & Hcta) _]. cbn in Hcta. discriminate Hcta.
  Qed.

End ScopeSeparationWitness.
