(** * The cluster discipline [cluster_wf] of a 2-CTA cluster launch (KCert #1702 Part 2; moved from analyses/staged/ClusterWf.v so that the cluster premises can name it)

    A decidable check on the role lists of a 2-CTA cluster in the doubled-id encoding (D1).  Roles [0 .. n) are CTA 0,
    [n .. 2n) CTA 1; slot [s] belongs to CTA [s / S], mbarrier [m] to CTA [m / M], [bar.sync] id [b] to CTA [b / B].
    The five checks (fable-plan section 1.1, 1.3; user review Q3):
    - [cluster_local]: every slot, mbarrier, barrier id and barrier participant an action names is in the role's own
      CTA, except the two cross-CTA forms: the peer leg of a multicast ([ActMbarTmaIssue] whose mbarrier and slots are
      all in the peer CTA) and a warp-lead remote arrive ([ActMbarArriveWarps] on a peer mbarrier).  A lane-0 remote
      arrive without [bar.warp.sync] lowers to an elected [ActMbarArrive] on the peer mbarrier and is refused here.
    - [cluster_bracketed]: every list is [init ++ csync :: body ++ [csync]], [csync] the cluster barrier over all
      roles; [init] has no cross action, [body] no mbarrier init; no other cluster barrier.  So every cross action is
      after the barrier that follows the inits, and before the closing barrier.
    - [mc_paired]: a peer leg directly follows its own leg: same issuing role, the own-CTA mbarrier and slots with
      the same local ids.
    - [ro_release]: before a remote arrive, every write (generic or vote store, cp.async, bulk or TMA issue) of the
      role is followed by a local release (role-wide local arrive, local warp arrive, [bar.sync], cluster barrier)
      that is still before the remote arrive.  The [.release.cta] remote edge then carries only reads (D3, H5).
    - [tma_only_writer]: no role writes a multicast target slot with a generic store, [cp.async] or a vote store.

    The layout sizes [cl_n], [cl_S], [cl_M] and [cl_B] must be positive: [x / 0] and [x mod 0] are [0] in Rocq, so a
    zero size would put every id in CTA 0 and collapse the halves (user review 008).

    [cluster_wfb] is the boolean check, [cluster_wf_reflect] its specification.  Definitions and proofs only; no
    hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
Import ListNotations.

Record clayout := mk_clayout {
  cl_n : nat;   (* roles per CTA *)
  cl_S : nat;   (* slots per CTA *)
  cl_M : nat;   (* mbarriers per CTA *)
  cl_B : nat;   (* bar.sync ids per CTA *)
  cl_T : nat    (* threads of the cluster: the cluster barrier's count *)
}.
Definition all_roles (L : clayout) : list role_id := seq 0 (2 * cl_n L).
Definition csync (L : clayout) : epoch_action := ActClusterSync (all_roles L) (cl_T L).

(** ** What an action names *)
Definition act_slots (a : epoch_action) : list slot_id :=
  match a with
  | ActGenericWrite _ s | ActGenericRead _ s | ActCpAsyncIssue _ s | ActVoteStore _ s _ _ _ | ActVoteRead _ s _ _ => [s]
  | ActWgmmaIssue _ ss _ | ActBulkStoreIssue _ ss | ActMbarTmaIssue _ _ ss => ss
  | _ => []
  end.
Definition act_mbars (a : epoch_action) : list mbar_id :=
  match a with
  | ActMbarInit _ m _ | ActMbarExpectTx _ m _ _ | ActMbarTmaIssue _ m _ | ActMbarTmaComplete m
  | ActMbarArrive _ m _ _ | ActMbarTryWait _ m _ _ | ActMbarArriveWarps _ m => [m]
  | _ => []
  end.
Definition act_bar_roles (a : epoch_action) : list role_id := match a with ActBarSync _ ps _ => ps | _ => [] end.
Definition act_bars (a : epoch_action) : list bar_id := match a with ActBarSync b _ _ => [b] | _ => [] end.
(** The slots an action writes through the generic proxy (or as a vote bank), or by [cp.async]. *)
Definition gw_slots (a : epoch_action) : list slot_id :=
  match a with ActGenericWrite _ s | ActCpAsyncIssue _ s | ActVoteStore _ s _ _ _ => [s] | _ => [] end.

(** ** Per-action predicates and their booleans *)
Definition local_act (L : clayout) (k : nat) (a : epoch_action) : Prop :=
  Forall (fun s => s / cl_S L = k) (act_slots a) /\ Forall (fun m => m / cl_M L = k) (act_mbars a) /\
  Forall (fun r => r / cl_n L = k) (act_bar_roles a) /\ Forall (fun b => b / cl_B L = k) (act_bars a).
Definition local_actb (L : clayout) (k : nat) (a : epoch_action) : bool :=
  forallb (fun s => s / cl_S L =? k) (act_slots a) && forallb (fun m => m / cl_M L =? k) (act_mbars a) &&
  forallb (fun r => r / cl_n L =? k) (act_bar_roles a) && forallb (fun b => b / cl_B L =? k) (act_bars a).

Definition peer_leg (L : clayout) (k : nat) (a : epoch_action) : Prop :=
  match a with
  | ActMbarTmaIssue _ m ss => ss <> [] /\ m / cl_M L = 1 - k /\ Forall (fun s => s / cl_S L = 1 - k) ss
  | _ => False
  end.
Definition peer_legb (L : clayout) (k : nat) (a : epoch_action) : bool :=
  match a with
  | ActMbarTmaIssue _ m ss =>
      negb (match ss with [] => true | _ => false end) && (m / cl_M L =? 1 - k) && forallb (fun s => s / cl_S L =? 1 - k) ss
  | _ => false
  end.
Definition remote_arrive (L : clayout) (k : nat) (a : epoch_action) : Prop :=
  match a with ActMbarArriveWarps _ m => m / cl_M L = 1 - k | _ => False end.
Definition remote_arriveb (L : clayout) (k : nat) (a : epoch_action) : bool :=
  match a with ActMbarArriveWarps _ m => m / cl_M L =? 1 - k | _ => false end.
Definition cross (L : clayout) (k : nat) (a : epoch_action) : Prop := peer_leg L k a \/ remote_arrive L k a.
Definition crossb (L : clayout) (k : nat) (a : epoch_action) : bool := peer_legb L k a || remote_arriveb L k a.

Definition is_cs (a : epoch_action) : bool := match a with ActClusterSync _ _ => true | _ => false end.
Definition is_init (a : epoch_action) : bool := match a with ActMbarInit _ _ _ | ActFenceMbarInit _ => true | _ => false end.
Definition is_csync (L : clayout) (a : epoch_action) : bool :=
  match a with
  | ActClusterSync ps n => (if list_eq_dec Nat.eq_dec ps (all_roles L) then true else false) && (n =? cl_T L)
  | _ => false
  end.
Definition writes (a : epoch_action) : bool :=
  match a with
  | ActGenericWrite _ _ | ActVoteStore _ _ _ _ _ | ActCpAsyncIssue _ _ | ActBulkStoreIssue _ _ | ActMbarTmaIssue _ _ _ => true
  | _ => false
  end.
Definition local_release (L : clayout) (k : nat) (a : epoch_action) : bool :=
  match a with
  | ActMbarArrive _ m _ false | ActMbarArriveWarps _ m => m / cl_M L =? k
  | ActBarSync _ _ _ | ActClusterSync _ _ => true
  | _ => false
  end.

Lemma forallb_Forall : forall A (f : A -> bool) (P : A -> Prop) l, (forall x, f x = true <-> P x) ->
  (forallb f l = true <-> Forall P l).
Proof.
  intros A f P l H. rewrite forallb_forall, Forall_forall. split; intros G x I; apply H; auto.
Qed.
Lemma eqb_iff : forall a b, (a =? b) = true <-> a = b.
Proof. intros. apply Nat.eqb_eq. Qed.

Lemma local_actb_spec : forall L k a, local_actb L k a = true <-> local_act L k a.
Proof.
  intros L k a. unfold local_actb, local_act. rewrite !andb_true_iff.
  rewrite !(forallb_Forall _ _ _ _ (fun x => eqb_iff _ _)). tauto.
Qed.
Lemma peer_legb_spec : forall L k a, peer_legb L k a = true <-> peer_leg L k a.
Proof.
  intros L k a. destruct a; cbn; try (split; [discriminate|tauto]).
  rewrite !andb_true_iff, (forallb_Forall _ _ _ _ (fun x => eqb_iff _ _)), eqb_iff.
  destruct slots as [|s ss]; cbn [negb].
  - split; [intros [[F _] _]; discriminate|intros [N _]; congruence].
  - split; [intros [[_ A] B]; split; [discriminate|tauto]|intros [_ [A B]]; tauto].
Qed.
Lemma remote_arriveb_spec : forall L k a, remote_arriveb L k a = true <-> remote_arrive L k a.
Proof. intros L k a. destruct a; cbn; try (split; [discriminate|tauto]). apply eqb_iff. Qed.
Lemma crossb_spec : forall L k a, crossb L k a = true <-> cross L k a.
Proof. intros L k a. unfold crossb, cross. rewrite orb_true_iff, peer_legb_spec, remote_arriveb_spec. tauto. Qed.

(** ** The five checks, over the lists [ls] (role [r]'s list is [nth r ls []]) *)
Definition k_of (L : clayout) (r : role_id) : nat := r / cl_n L.

Definition cluster_local (L : clayout) (ls : list (list epoch_action)) : Prop :=
  forall r, r < 2 * cl_n L -> forall a, In a (nth r ls []) -> local_act L (k_of L r) a \/ cross L (k_of L r) a.
Definition cluster_localb (L : clayout) (ls : list (list epoch_action)) : bool :=
  forallb (fun r => forallb (fun a => local_actb L (k_of L r) a || crossb L (k_of L r) a) (nth r ls [])) (all_roles L).

Definition list_bracketed (L : clayout) (k : nat) (l : list epoch_action) : Prop :=
  exists init body, l = init ++ csync L :: body ++ [csync L] /\
    (forall a, In a init -> is_cs a = false /\ ~ cross L k a) /\
    (forall a, In a body -> is_cs a = false /\ is_init a = false).
Definition cluster_bracketed (L : clayout) (ls : list (list epoch_action)) : Prop :=
  forall r, r < 2 * cl_n L -> list_bracketed L (k_of L r) (nth r ls []).

(** The boolean: split at the first cluster barrier. *)
Fixpoint split_cs (l : list epoch_action) : option (list epoch_action * epoch_action * list epoch_action) :=
  match l with
  | [] => None
  | a :: l' => if is_cs a then Some ([], a, l') else
               match split_cs l' with Some (i, c, b) => Some (a :: i, c, b) | None => None end
  end.
Definition list_bracketedb (L : clayout) (k : nat) (l : list epoch_action) : bool :=
  match split_cs l with
  | Some (init, c, rest) =>
      is_csync L c && forallb (fun a => negb (is_cs a) && negb (crossb L k a)) init &&
      match rev rest with
      | c' :: rbody => is_csync L c' && forallb (fun a => negb (is_cs a) && negb (is_init a)) rbody
      | [] => false
      end
  | None => false
  end.
Definition cluster_bracketedb (L : clayout) (ls : list (list epoch_action)) : bool :=
  forallb (fun r => list_bracketedb L (k_of L r) (nth r ls [])) (all_roles L).

Definition mc_paired (L : clayout) (ls : list (list epoch_action)) : Prop :=
  forall r, r < 2 * cl_n L -> forall i a, nth_error (nth r ls []) i = Some a -> peer_leg L (k_of L r) a ->
  exists j q m ss q' m' ss', i = S j /\ a = ActMbarTmaIssue q' m' ss' /\
    nth_error (nth r ls []) j = Some (ActMbarTmaIssue q m ss) /\ q = q' /\
    m / cl_M L = k_of L r /\ m mod cl_M L = m' mod cl_M L /\ Forall (fun s => s / cl_S L = k_of L r) ss /\
    map (fun s => s mod cl_S L) ss = map (fun s => s mod cl_S L) ss'.
Definition own_leg_ok (L : clayout) (k : nat) (prev a : epoch_action) : bool :=
  match prev, a with
  | ActMbarTmaIssue q m ss, ActMbarTmaIssue q' m' ss' =>
      (q =? q') && (m / cl_M L =? k) && (m mod cl_M L =? m' mod cl_M L) && forallb (fun s => s / cl_S L =? k) ss &&
      (if list_eq_dec Nat.eq_dec (map (fun s => s mod cl_S L) ss) (map (fun s => s mod cl_S L) ss') then true else false)
  | _, _ => false
  end.
Definition mc_pairedb (L : clayout) (ls : list (list epoch_action)) : bool :=
  forallb (fun r => let l := nth r ls [] in
    forallb (fun i => match nth_error l i with
                      | Some a => negb (peer_legb L (k_of L r) a) ||
                                  match i with
                                  | 0 => false
                                  | S j => match nth_error l j with Some p => own_leg_ok L (k_of L r) p a | None => false end
                                  end
                      | None => true
                      end) (seq 0 (length l))) (all_roles L).

Definition ro_release (L : clayout) (ls : list (list epoch_action)) : Prop :=
  forall r, r < 2 * cl_n L -> forall i a, nth_error (nth r ls []) i = Some a -> remote_arrive L (k_of L r) a ->
  forall j w, j < i -> nth_error (nth r ls []) j = Some w -> writes w = true ->
  exists j' x, j < j' /\ j' < i /\ nth_error (nth r ls []) j' = Some x /\ local_release L (k_of L r) x = true.
Definition released_between (L : clayout) (k : nat) (l : list epoch_action) (j i : nat) : bool :=
  existsb (fun j' => match nth_error l j' with Some x => local_release L k x | None => false end) (seq (S j) (i - S j)).
Definition ro_releaseb (L : clayout) (ls : list (list epoch_action)) : bool :=
  forallb (fun r => let l := nth r ls [] in
    forallb (fun i => match nth_error l i with
                      | Some a => negb (remote_arriveb L (k_of L r) a) ||
                                  forallb (fun j => match nth_error l j with
                                                    | Some w => negb (writes w) || released_between L (k_of L r) l j i
                                                    | None => true
                                                    end) (seq 0 i)
                      | None => true
                      end) (seq 0 (length l))) (all_roles L).

Definition tma_only_writer (L : clayout) (ls : list (list epoch_action)) : Prop :=
  forall r, r < 2 * cl_n L -> forall a s, In a (nth r ls []) -> peer_leg L (k_of L r) a -> In s (act_slots a) ->
  forall q, q < 2 * cl_n L -> forall b, In b (nth q ls []) -> ~ In s (gw_slots b).
Definition tma_only_writerb (L : clayout) (ls : list (list epoch_action)) : bool :=
  forallb (fun r => forallb (fun a => negb (peer_legb L (k_of L r) a) ||
    forallb (fun s => forallb (fun q => forallb (fun b => negb (nat_in_list s (gw_slots b))) (nth q ls [])) (all_roles L))
      (act_slots a)) (nth r ls [])) (all_roles L).

Definition cluster_wf (L : clayout) (ls : list (list epoch_action)) : Prop :=
  0 < cl_n L /\ 0 < cl_S L /\ 0 < cl_M L /\ 0 < cl_B L /\ length ls = 2 * cl_n L /\ cluster_local L ls /\ cluster_bracketed L ls /\ mc_paired L ls /\
  ro_release L ls /\ tma_only_writer L ls.
Definition cluster_wfb (L : clayout) (ls : list (list epoch_action)) : bool :=
  negb (cl_n L =? 0) && negb (cl_S L =? 0) && negb (cl_M L =? 0) && negb (cl_B L =? 0) && (length ls =? 2 * cl_n L) && cluster_localb L ls && cluster_bracketedb L ls &&
  mc_pairedb L ls && ro_releaseb L ls && tma_only_writerb L ls.

(** ** Reflection *)
Lemma in_all_roles : forall L r, In r (all_roles L) <-> r < 2 * cl_n L.
Proof. intros L r. unfold all_roles. rewrite in_seq. lia. Qed.

Lemma cluster_localb_spec : forall L ls, cluster_localb L ls = true <-> cluster_local L ls.
Proof.
  intros L ls. unfold cluster_localb, cluster_local. rewrite forallb_forall. split.
  - intros H r R a I. specialize (H r (proj2 (in_all_roles L r) R)). rewrite forallb_forall in H.
    specialize (H a I). apply orb_true_iff in H as [H|H]; [left; apply local_actb_spec|right; apply crossb_spec]; exact H.
  - intros H r R. apply in_all_roles in R. apply forallb_forall. intros a I. apply orb_true_iff.
    destruct (H r R a I) as [G|G]; [left; apply local_actb_spec|right; apply crossb_spec]; exact G.
Qed.

Lemma split_cs_spec : forall l i c b, split_cs l = Some (i, c, b) <->
  l = i ++ c :: b /\ forallb (fun a => negb (is_cs a)) i = true /\ is_cs c = true.
Proof.
  induction l as [|x l IH]; intros i c b; cbn [split_cs].
  - split; [discriminate|]. intros [E _]. destruct i; discriminate.
  - destruct (is_cs x) eqn:X.
    + split.
      * intros H. injection H as <- <- <-. cbn. auto.
      * intros [E [F C]]. destruct i as [|y i]; cbn in E.
        -- injection E as -> ->. reflexivity.
        -- injection E as -> E. cbn in F. rewrite X in F. discriminate.
    + destruct (split_cs l) as [[[i0 c0] b0]|] eqn:S.
      * split.
        -- intros H. injection H as <- <- <-. destruct (proj1 (IH i0 c0 b0) eq_refl) as [E [F C]].
           subst l. cbn. rewrite X, F. auto.
        -- intros [E [F C]]. destruct i as [|y i]; cbn in E.
           ++ injection E as -> ->. congruence.
           ++ injection E as -> E. cbn in F. apply andb_prop in F as [_ F].
              pose proof (proj2 (IH i c b) (conj E (conj F C))) as G. injection G as -> -> ->. reflexivity.
      * split; [discriminate|]. intros [E [F C]]. destruct i as [|y i]; cbn in E.
        -- injection E as -> ->. congruence.
        -- injection E as -> E. cbn in F. apply andb_prop in F as [_ F].
           pose proof (proj2 (IH i c b) (conj E (conj F C))) as G. discriminate G.
Qed.

Lemma is_csync_spec : forall L c, is_csync L c = true <-> c = csync L.
Proof.
  intros L c. unfold csync. destruct c; try (cbn; split; [discriminate|congruence]).
  unfold is_csync. destruct (list_eq_dec Nat.eq_dec participants (all_roles L)) as [->|N]; cbn [andb].
  - rewrite Nat.eqb_eq. split; [intros ->; reflexivity|intros H; injection H as ->; reflexivity].
  - split; [discriminate|congruence].
Qed.

Lemma forallb_negb_cs_in : forall l, forallb (fun a => negb (is_cs a)) l = true <-> forall a, In a l -> is_cs a = false.
Proof.
  intros l. rewrite forallb_forall. split; intros H a I; specialize (H a I);
    [apply negb_true_iff; exact H|apply negb_true_iff; exact H].
Qed.

Lemma list_bracketedb_spec : forall L k l, list_bracketedb L k l = true <-> list_bracketed L k l.
Proof.
  intros L k l. unfold list_bracketedb, list_bracketed. split.
  - destruct (split_cs l) as [[[init c] rest]|] eqn:S; [|discriminate].
    apply split_cs_spec in S as [E [F C]]. intros H.
    apply andb_prop in H as [H R]. apply andb_prop in H as [Cs I]. apply is_csync_spec in Cs. subst c.
    destruct (rev rest) as [|c' rbody] eqn:Rv; [discriminate|]. apply andb_prop in R as [Cs' B].
    apply is_csync_spec in Cs'. subst c'.
    assert (Er : rest = rev rbody ++ [csync L]) by (rewrite <- (rev_involutive rest), Rv; reflexivity).
    exists init, (rev rbody). split; [subst; reflexivity|]. rewrite forallb_forall in I, B. split.
    + intros a Ia. specialize (I a Ia). apply andb_prop in I as [I1 I2]. apply negb_true_iff in I1, I2.
      split; [exact I1|]. rewrite <- crossb_spec. congruence.
    + intros a Ia. apply in_rev in Ia. specialize (B a Ia). apply andb_prop in B as [B1 B2].
      apply negb_true_iff in B1, B2. auto.
  - intros (init & body & E & I & B).
    assert (S : split_cs l = Some (init, csync L, body ++ [csync L])).
    { apply split_cs_spec. split; [exact E|]. split; [|reflexivity]. apply forallb_negb_cs_in. intros a Ia. apply I, Ia. }
    rewrite S, rev_app_distr. cbn [rev app]. rewrite (proj2 (is_csync_spec L _) eq_refl). cbn [andb].
    apply andb_true_iff. split.
    + apply forallb_forall. intros a Ia. destruct (I a Ia) as [I1 I2]. rewrite I1. cbn.
      apply negb_true_iff. destruct (crossb L k a) eqn:Cr; [|reflexivity]. exfalso. apply I2, crossb_spec, Cr.
    + apply forallb_forall. intros a Ia. apply in_rev in Ia. destruct (B a Ia) as [B1 B2]. rewrite B1, B2. reflexivity.
Qed.

Lemma cluster_bracketedb_spec : forall L ls, cluster_bracketedb L ls = true <-> cluster_bracketed L ls.
Proof.
  intros L ls. unfold cluster_bracketedb, cluster_bracketed. rewrite forallb_forall. split.
  - intros H r R. apply list_bracketedb_spec, H, in_all_roles, R.
  - intros H r R. apply list_bracketedb_spec, H, in_all_roles, R.
Qed.

(** Per-index loops over a list. *)
Lemma forall_index : forall (l : list epoch_action) (f : nat -> epoch_action -> bool),
  forallb (fun i => match nth_error l i with Some a => f i a | None => true end) (seq 0 (length l)) = true <->
  forall i a, nth_error l i = Some a -> f i a = true.
Proof.
  intros l f. rewrite forallb_forall. split.
  - intros H i a E. assert (Li : i < length l) by (apply nth_error_Some; congruence).
    specialize (H i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l i) Li))). rewrite E in H. exact H.
  - intros H i _. destruct (nth_error l i) eqn:E; [eapply H; eauto|reflexivity].
Qed.

Lemma own_leg_ok_spec : forall L k p a, own_leg_ok L k p a = true <->
  exists q m ss q' m' ss', p = ActMbarTmaIssue q m ss /\ a = ActMbarTmaIssue q' m' ss' /\ q = q' /\
    m / cl_M L = k /\ m mod cl_M L = m' mod cl_M L /\ Forall (fun s => s / cl_S L = k) ss /\
    map (fun s => s mod cl_S L) ss = map (fun s => s mod cl_S L) ss'.
Proof.
  intros L k p a. split.
  - destruct p; try discriminate. destruct a; try discriminate. unfold own_leg_ok.
    intros H. repeat (apply andb_prop in H as [H ?]).
    match goal with Hd : (if list_eq_dec _ ?x ?y then true else false) = true |- _ =>
      destruct (list_eq_dec Nat.eq_dec x y) as [Q|]; [|discriminate] end.
    do 6 eexists. split; [reflexivity|]. split; [reflexivity|].
    repeat match goal with Hb : (_ =? _) = true |- _ => apply Nat.eqb_eq in Hb end.
    repeat split; try assumption. apply (forallb_Forall _ _ _ _ (fun x => eqb_iff _ _)). assumption.
  - intros (q & m & ss & q' & m' & ss' & -> & -> & <- & M1 & M2 & F & Q). unfold own_leg_ok.
    rewrite Nat.eqb_refl, M1, M2, !Nat.eqb_refl, (proj2 (forallb_Forall _ _ _ _ (fun x => eqb_iff _ _)) F).
    destruct (list_eq_dec Nat.eq_dec _ _); [reflexivity|contradiction].
Qed.

Lemma mc_pairedb_spec : forall L ls, mc_pairedb L ls = true <-> mc_paired L ls.
Proof.
  intros L ls. unfold mc_pairedb, mc_paired. rewrite forallb_forall. split.
  - intros H r R i a E P. specialize (H r (proj2 (in_all_roles L r) R)). cbv zeta in H.
    rewrite (forall_index _ (fun i a => negb (peer_legb L (k_of L r) a) || _)) in H.
    specialize (H i a E). cbv beta in H. rewrite (proj2 (peer_legb_spec L _ a) P) in H. cbn [negb orb] in H.
    destruct i as [|j]; [discriminate|]. destruct (nth_error (nth r ls []) j) as [p|] eqn:Ej; [|discriminate].
    apply own_leg_ok_spec in H as (q & m & ss & q' & m' & ss' & -> & -> & Hq & M1 & M2 & F & Q).
    exists j, q, m, ss, q', m', ss'. auto 10.
  - intros H r R. apply in_all_roles in R. cbv zeta.
    apply (forall_index _ (fun i a => negb (peer_legb L (k_of L r) a) || _)). intros i a E. cbv beta.
    destruct (peer_legb L (k_of L r) a) eqn:P; [|reflexivity]. cbn [negb orb]. apply peer_legb_spec in P.
    destruct (H r R i a E P) as (j & q & m & ss & q' & m' & ss' & -> & -> & Ej & Hq & M1 & M2 & F & Q).
    rewrite Ej. apply own_leg_ok_spec. exists q, m, ss, q', m', ss'. auto 10.
Qed.

Lemma released_between_spec : forall L k l j i, j < i ->
  released_between L k l j i = true <->
  exists j' x, j < j' /\ j' < i /\ nth_error l j' = Some x /\ local_release L k x = true.
Proof.
  intros L k l j i Lt. unfold released_between. rewrite existsb_exists. split.
  - intros (j' & I & H). apply in_seq in I. destruct (nth_error l j') as [x|] eqn:E; [|discriminate].
    exists j', x. repeat split; try lia; assumption.
  - intros (j' & x & A & B & E & H). exists j'. split; [apply in_seq; lia|]. rewrite E. exact H.
Qed.

Lemma ro_releaseb_spec : forall L ls, ro_releaseb L ls = true <-> ro_release L ls.
Proof.
  intros L ls. unfold ro_releaseb, ro_release. rewrite forallb_forall. split.
  - intros H r R i a E P j w Lj Ew W. specialize (H r (proj2 (in_all_roles L r) R)). cbv zeta in H.
    rewrite (forall_index _ (fun i a => negb (remote_arriveb L (k_of L r) a) || _)) in H.
    specialize (H i a E). cbv beta in H. rewrite (proj2 (remote_arriveb_spec L _ a) P) in H. cbn [negb orb] in H.
    rewrite forallb_forall in H. specialize (H j (proj2 (in_seq _ _ _) (conj (Nat.le_0_l j) Lj))).
    rewrite Ew, W in H. cbn [negb orb] in H. apply released_between_spec in H; [exact H|exact Lj].
  - intros H r R. apply in_all_roles in R. cbv zeta.
    apply (forall_index _ (fun i a => negb (remote_arriveb L (k_of L r) a) || _)). intros i a E. cbv beta.
    destruct (remote_arriveb L (k_of L r) a) eqn:P; [|reflexivity]. cbn [negb orb]. apply remote_arriveb_spec in P.
    apply forallb_forall. intros j Ij. apply in_seq in Ij. destruct (nth_error (nth r ls []) j) as [w|] eqn:Ew; [|reflexivity].
    destruct (writes w) eqn:W; [|reflexivity]. cbn [negb orb]. apply released_between_spec; [lia|].
    apply (H r R i a E P j w); [lia|exact Ew|exact W].
Qed.

Lemma tma_only_writerb_spec : forall L ls, tma_only_writerb L ls = true <-> tma_only_writer L ls.
Proof.
  intros L ls. unfold tma_only_writerb, tma_only_writer. split.
  - intros H r R a s Ia P Is q Q b Ib G. rewrite forallb_forall in H. specialize (H r (proj2 (in_all_roles L r) R)).
    rewrite forallb_forall in H. specialize (H a Ia). rewrite (proj2 (peer_legb_spec L _ a) P) in H. cbn [negb orb] in H.
    rewrite forallb_forall in H. specialize (H s Is). rewrite forallb_forall in H. specialize (H q (proj2 (in_all_roles L q) Q)).
    rewrite forallb_forall in H. specialize (H b Ib). apply negb_true_iff in H.
    rewrite (proj2 (nat_in_list_true_iff s _) G) in H. discriminate.
  - intros H. apply forallb_forall. intros r R. apply in_all_roles in R. apply forallb_forall. intros a Ia.
    destruct (peer_legb L (k_of L r) a) eqn:P; [|reflexivity]. cbn [negb orb]. apply peer_legb_spec in P.
    apply forallb_forall. intros s Is. apply forallb_forall. intros q Q. apply in_all_roles in Q.
    apply forallb_forall. intros b Ib. apply negb_true_iff. destruct (nat_in_list s (gw_slots b)) eqn:G; [|reflexivity].
    exfalso. apply (H r R a s Ia P Is q Q b Ib). apply nat_in_list_true_iff, G.
Qed.

Theorem cluster_wf_reflect : forall L ls, cluster_wfb L ls = true <-> cluster_wf L ls.
Proof.
  intros L ls. unfold cluster_wfb, cluster_wf.
  rewrite !andb_true_iff, !negb_true_iff, !Nat.eqb_neq, Nat.eqb_eq, cluster_localb_spec, cluster_bracketedb_spec,
    mc_pairedb_spec, ro_releaseb_spec, tma_only_writerb_spec.
  split; intros H; repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end; repeat split; try assumption; lia.
Qed.
