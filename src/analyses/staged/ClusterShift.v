(** * #1702 Part 2: the doubled-id state simulates each CTA's one-CTA machine (KCert #1702)

    D1 puts a 2-CTA cluster in ONE [epoch_state]: CTA [k]'s role [r] is [k*n + r], slot [s] is [k*NS + s], mbarrier
    [m] is [k*NM + m], [bar.sync] id [b] is [k*NB + b]; the environment role is [2n] (it is [n] in the one-CTA state).
    [Rk phi c1 st1 st2] relates a one-CTA state [st1] to CTA [k]'s half of a doubled state [st2]:
    - every role, slot, mbarrier and barrier of [st1] is the one of [st2] at the shifted id, with role ids shifted;
    - TMA-completion epochs (the environment role's) are renamed by a strictly increasing [phi]: the doubled state's
      environment also counts the other CTA's completions, so its epochs are larger, in the same order.  [c1] is
      [st1]'s environment counter.
    [shift_step]: an action of CTA [k] ([local_act]: ids in range, no vote, no cluster barrier) steps [st1] and its
    shift steps [st2] alike (both fail, or both succeed and the results are related again).
    [frame_step]: the same action keeps the relation of the OTHER CTA's half ([Rk] for [1 - k]).
    [one_cta_instance]: hence a doubled-id run with no cross action and no cluster barrier is two one-CTA runs.
    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
Import ListNotations.

Section Shift.
Variables n NS NM NB : nat.

(** ** Strictly increasing renamings of epochs, up to a bound *)
Definition mono (phi : nat -> nat) (c : nat) : Prop := forall x y, x <= c -> y <= c -> x < y -> phi x < phi y.
Lemma mono_le : forall phi c x y, mono phi c -> x <= c -> y <= c -> (phi x <= phi y <-> x <= y).
Proof.
  intros phi c x y Mo X Y. split; intros H.
  - destruct (Nat.le_gt_cases x y) as [|L]; [assumption|]. specialize (Mo y x Y X L). lia.
  - destruct (Nat.eq_dec x y) as [->|Ne]; [lia|]. specialize (Mo x y X Y ltac:(lia)). lia.
Qed.
Lemma mono_max : forall phi c x y, mono phi c -> x <= c -> y <= c -> phi (Nat.max x y) = Nat.max (phi x) (phi y).
Proof.
  intros phi c x y Mo X Y. destruct (Nat.le_ge_cases x y) as [L|L].
  - rewrite Nat.max_r by exact L. rewrite Nat.max_r; [reflexivity|]. apply (mono_le phi c); auto.
  - rewrite Nat.max_l by exact L. rewrite Nat.max_l; [reflexivity|]. apply (mono_le phi c); auto.
Qed.
(** The renaming after a new completion: [c1 + 1] goes to [c2 + 1]. *)
Definition ext (phi : nat -> nat) (c1 c2 : nat) : nat -> nat := fun x => if x <=? c1 then phi x else S c2.
Lemma ext_mono : forall phi c1 c2, mono phi c1 -> phi c1 <= c2 -> mono (ext phi c1 c2) (S c1).
Proof.
  intros phi c1 c2 Mo Le x y X Y L. unfold ext.
  destruct (Nat.leb_spec x c1) as [Hx|Hx]; destruct (Nat.leb_spec y c1) as [Hy|Hy].
  - apply Mo; lia.
  - assert (phi x <= phi c1) by (apply (mono_le phi c1 x c1 Mo); lia). lia.
  - lia.
  - lia.
Qed.
Lemma ext_agree : forall phi c1 c2 x, x <= c1 -> ext phi c1 c2 x = phi x.
Proof. intros. unfold ext. destruct (Nat.leb_spec x c1); [reflexivity|lia]. Qed.

Section CTA.
Variable k : nat.
Definition sr (r : role_id) : role_id := k * n + r.
Definition ss (s : slot_id) : slot_id := k * NS + s.
Definition sm (m : mbar_id) : mbar_id := k * NM + m.
Definition sb (b : bar_id) : bar_id := k * NB + b.

(** ** Relations between the components *)
Definition vrel (phi : nat -> nat) (c1 : nat) (v1 v2 : vclock) : Prop :=
  (forall i, i < n -> v1 i = v2 (sr i)) /\ v1 n <= c1 /\ v2 (2 * n) = phi (v1 n).
Definition pair_rel (phi : nat -> nat) (c1 : nat) (p1 p2 : role_id * nat) : Prop :=
  (fst p1 < n /\ p2 = (sr (fst p1), snd p1)) \/ (fst p1 = n /\ snd p1 <= c1 /\ p2 = (2 * n, phi (snd p1))).
Definition wrel (p1 p2 : role_id * nat) : Prop := fst p1 < n /\ p2 = (sr (fst p1), snd p1).
Definition owner_rel (o1 o2 : async_owner) : Prop :=
  match o1, o2 with
  | OwnerNone, OwnerNone => True
  | OwnerCpAsync r, OwnerCpAsync r' => r < n /\ r' = sr r
  | OwnerTma m p, OwnerTma m' p' => m < NM /\ m' = sm m /\ p' = p
  | OwnerWgmma rds, OwnerWgmma rds' => Forall2 wrel rds rds'
  | OwnerBulkStore r, OwnerBulkStore r' => r < n /\ r' = sr r
  | _, _ => False
  end.
Definition opt_rel {A NB} (R : A -> NB -> Prop) (x : option A) (y : option NB) : Prop :=
  match x, y with None, None => True | Some a, Some b => R a b | _, _ => False end.
Definition slot_rel (phi : nat -> nat) (c1 : nat) (sl1 sl2 : slot_record) : Prop :=
  opt_rel (pair_rel phi c1) (sl_writer sl1) (sl_writer sl2) /\ Forall2 (pair_rel phi c1) (sl_readers sl1) (sl_readers sl2) /\
  sl_proxy sl2 = sl_proxy sl1 /\ owner_rel (sl_owner sl1) (sl_owner sl2).
Definition sls (l : list slot_id) : list slot_id := map ss l.
Definition in_S (l : list slot_id) : Prop := Forall (fun s => s < NS) l.
Definition grp (g : wgmma_group) : wgmma_group := mk_wgmma_group (sls (wg_smem_slots g)) (wg_regs g).
Definition rs_rel (phi : nat -> nat) (c1 : nat) (rs1 rs2 : role_state) : Prop :=
  vrel phi c1 (rs_vc rs1) (rs_vc rs2) /\
  rs_cp_queue rs2 = map sls (rs_cp_queue rs1) /\ Forall in_S (rs_cp_queue rs1) /\
  rs_cp_pending rs2 = sls (rs_cp_pending rs1) /\ in_S (rs_cp_pending rs1) /\
  rs_wgmma_queue rs2 = map grp (rs_wgmma_queue rs1) /\ Forall (fun g => in_S (wg_smem_slots g)) (rs_wgmma_queue rs1) /\
  rs_wgmma_pending_smem rs2 = sls (rs_wgmma_pending_smem rs1) /\ in_S (rs_wgmma_pending_smem rs1) /\
  rs_wgmma_pending_regs rs2 = rs_wgmma_pending_regs rs1 /\ rs_wgmma_touched_regs rs2 = rs_wgmma_touched_regs rs1 /\
  rs_bulk_queue rs2 = map sls (rs_bulk_queue rs1) /\ Forall in_S (rs_bulk_queue rs1) /\
  rs_bulk_pending rs2 = sls (rs_bulk_pending rs1) /\ in_S (rs_bulk_pending rs1).
Definition mb_rel (phi : nat -> nat) (c1 : nat) (mb1 mb2 : mbar_record) : Prop :=
  mb_init_arrivals mb2 = mb_init_arrivals mb1 /\ mb_init_role mb1 < n /\ mb_init_role mb2 = sr (mb_init_role mb1) /\
  vrel phi c1 (mb_init_vc mb1) (mb_init_vc mb2) /\ mb_fenced_init mb2 = mb_fenced_init mb1 /\
  mb_phase mb2 = mb_phase mb1 /\ mb_arrived mb2 = mb_arrived mb1 /\ mb_pending_tx mb2 = mb_pending_tx mb1 /\
  mb_issued_tmas mb2 = mb_issued_tmas mb1 /\ mb_completed_tmas mb2 = mb_completed_tmas mb1 /\
  vrel phi c1 (mb_phase_vc mb1) (mb_phase_vc mb2) /\
  mb_phase_slots mb2 = sls (mb_phase_slots mb1) /\ in_S (mb_phase_slots mb1) /\
  (forall p, opt_rel (vrel phi c1) (mb_completed_vcs mb1 p) (mb_completed_vcs mb2 p)).
Definition bar_rel (b1 b2 : bar_record) : Prop :=
  Forall (fun r => r < n) (fst b1) /\ fst b2 = map sr (fst b1) /\ snd b2 = snd b1.

(** Unfenced generic reads (#1702 Part 2, Option A): [st1]'s are by its roles, and [st2]'s of CTA [k]'s slots are
    exactly [st1]'s, shifted. *)
Definition unf_rel (l1 l2 : list (role_id * slot_id)) : Prop :=
  (forall r s, In (r, s) l1 -> r < n) /\
  (forall r2 s, s < NS -> (In (r2, ss s) l2 <-> exists r, r2 = sr r /\ In (r, s) l1)).

(** The relation.  The other CTA's half of [st2] is unconstrained. *)
Record Rk (phi : nat -> nat) (c1 : nat) (st1 st2 : epoch_state) : Prop := {
  rk_k : k < 2;
  rk_n1 : es_n_roles st1 = n; rk_n2 : es_n_roles st2 = 2 * n;
  rk_s1 : es_n_slots st1 = NS; rk_s2 : es_n_slots st2 = 2 * NS;
  rk_th : forall r, r < n -> es_role_threads st2 (sr r) = es_role_threads st1 r;
  rk_wg : k = 0 \/ role_threads_sum st2 (seq 0 n) mod 128 = 0;
  rk_nb : 2 * NB <= 16;
  rk_lay : roles_layout_ok st2 = true;
  rk_mono : mono phi c1; rk_zero : phi 0 = 0;
  rk_c1 : c1 = rs_vc (es_roles st1 n) n;
  rk_c2 : phi c1 <= rs_vc (es_roles st2 (2 * n)) (2 * n);
  rk_roles : forall r, r < n -> rs_rel phi c1 (es_roles st1 r) (es_roles st2 (sr r));
  rk_slots : forall s, s < NS -> slot_rel phi c1 (es_slots st1 s) (es_slots st2 (ss s));
  rk_mbars : forall m, m < NM -> opt_rel (mb_rel phi c1) (es_mbars st1 m) (es_mbars st2 (sm m));
  rk_bars : forall b, b < NB -> opt_rel bar_rel (es_bars st1 b) (es_bars st2 (sb b));
  (* the unfenced generic reads (#1702 Part 2, Option A) of CTA [k]'s slots are CTA [k]'s, shifted *)
  rk_unf : unf_rel (es_unfenced st1) (es_unfenced st2) }.

(** ** The actions of CTA [k] and their shifts *)
Definition local_act (a : epoch_action) : Prop :=
  match a with
  | ActGenericWrite r s | ActGenericRead r s | ActCpAsyncIssue r s => r < n /\ s < NS
  | ActScalarRegRead r _ | ActScalarRegWrite r _ | ActCpAsyncCommit r | ActCpAsyncWait r _ | ActFenceProxyAsync r _
  | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _ | ActBulkCommit r | ActBulkWait r _ | ActFenceMbarInit r => r < n
  | ActWgmmaIssue r ss _ | ActBulkStoreIssue r ss => r < n /\ in_S ss
  | ActMbarTmaIssue r m ss => r < n /\ m < NM /\ in_S ss
  | ActBarSync b ps _ => b < NB /\ Forall (fun r => r < n) ps
  | ActMbarInit r m _ | ActMbarExpectTx r m _ _ | ActMbarArrive r m _ _ | ActMbarTryWait r m _ _
  | ActMbarArriveWarps r m => r < n /\ m < NM
  | ActMbarTmaComplete m => m < NM
  | ActVoteStore _ _ _ _ _ | ActVoteRead _ _ _ _ | ActClusterSync _ _ => False
  end.
Definition sh_act (a : epoch_action) : epoch_action :=
  match a with
  | ActGenericWrite r s => ActGenericWrite (sr r) (ss s)
  | ActGenericRead r s => ActGenericRead (sr r) (ss s)
  | ActScalarRegRead r g => ActScalarRegRead (sr r) g
  | ActScalarRegWrite r g => ActScalarRegWrite (sr r) g
  | ActCpAsyncIssue r s => ActCpAsyncIssue (sr r) (ss s)
  | ActCpAsyncCommit r => ActCpAsyncCommit (sr r)
  | ActCpAsyncWait r q => ActCpAsyncWait (sr r) q
  | ActFenceProxyAsync r e => ActFenceProxyAsync (sr r) e
  | ActBarSync b ps t => ActBarSync (sb b) (map sr ps) t
  | ActWgmmaFence r => ActWgmmaFence (sr r)
  | ActWgmmaIssue r l g => ActWgmmaIssue (sr r) (sls l) g
  | ActWgmmaCommit r => ActWgmmaCommit (sr r)
  | ActWgmmaWait r q => ActWgmmaWait (sr r) q
  | ActBulkStoreIssue r l => ActBulkStoreIssue (sr r) (sls l)
  | ActBulkCommit r => ActBulkCommit (sr r)
  | ActBulkWait r q => ActBulkWait (sr r) q
  | ActMbarInit r m c => ActMbarInit (sr r) (sm m) c
  | ActFenceMbarInit r => ActFenceMbarInit (sr r)
  | ActMbarExpectTx r m t e => ActMbarExpectTx (sr r) (sm m) t e
  | ActMbarTmaIssue r m l => ActMbarTmaIssue (sr r) (sm m) (sls l)
  | ActMbarTmaComplete m => ActMbarTmaComplete (sm m)
  | ActMbarArrive r m c e => ActMbarArrive (sr r) (sm m) c e
  | ActMbarTryWait r m q e => ActMbarTryWait (sr r) (sm m) q e
  | ActVoteStore r s w g e => ActVoteStore r s w g e
  | ActVoteRead r s w g => ActVoteRead r s w g
  | ActMbarArriveWarps r m => ActMbarArriveWarps (sr r) (sm m)
  | ActClusterSync ps t => ActClusterSync ps t
  end.


(** ** Basic facts *)
Hypothesis Hk : k < 2.
Lemma sr_lt : forall r, r < n -> sr r < 2 * n. Proof. intros r R. unfold sr. nia. Qed.
Lemma sr_inj : forall x y, sr x = sr y -> x = y. Proof. unfold sr. lia. Qed.
Lemma sr_env : forall r, r < n -> sr r <> 2 * n. Proof. intros r R. pose proof (sr_lt r R). lia. Qed.
Lemma ss_inj : forall x y, ss x = ss y -> x = y. Proof. unfold ss. lia. Qed.
Lemma sm_inj : forall x y, sm x = sm y -> x = y. Proof. unfold sm. lia. Qed.
Lemma sb_inj : forall x y, sb x = sb y -> x = y. Proof. unfold sb. lia. Qed.
Lemma eqb_shift : forall (f : nat -> nat), (forall x y, f x = f y -> x = y) -> forall x y, (f x =? f y) = (x =? y).
Proof.
  intros f I x y. destruct (Nat.eqb_spec x y) as [->|N]; [apply Nat.eqb_refl|].
  apply Nat.eqb_neq. intros E. apply N, I, E.
Qed.
Lemma in_list_shift : forall (f : nat -> nat), (forall x y, f x = f y -> x = y) -> forall x l,
  nat_in_list (f x) (map f l) = nat_in_list x l.
Proof.
  intros f I x l. unfold nat_in_list. induction l as [|y l IH]; [reflexivity|]. cbn [map existsb].
  rewrite (eqb_shift f I), IH. reflexivity.
Qed.

Lemma hb_rel : forall phi c1 v1 v2 p1 p2, mono phi c1 -> vrel phi c1 v1 v2 -> pair_rel phi c1 p1 p2 ->
  vc_happens_after v2 (fst p2) (snd p2) = vc_happens_after v1 (fst p1) (snd p1).
Proof.
  intros phi c1 v1 v2 [r e] p2 Mo [V1 [V2 V3]] [[R ->]|[R [E ->]]]; cbn in *; unfold vc_happens_after.
  - rewrite <- V1 by exact R. reflexivity.
  - subst r. rewrite V3. apply Bool.eq_iff_eq_true. rewrite !Nat.leb_le. apply (mono_le phi c1); assumption.
Qed.
Lemma forallb_rel : forall A B (R : A -> B -> Prop) (f : A -> bool) (g : B -> bool) l1 l2,
  Forall2 R l1 l2 -> (forall x y, R x y -> g y = f x) -> forallb g l2 = forallb f l1.
Proof. intros A B R f g l1 l2 F G. induction F; cbn; [reflexivity|]. rewrite (G _ _ H), IHF. reflexivity. Qed.
Lemma writer_hb_rel : forall phi c1 v1 v2 sl1 sl2, mono phi c1 -> vrel phi c1 v1 v2 -> slot_rel phi c1 sl1 sl2 ->
  slot_writer_happens_before v2 sl2 = slot_writer_happens_before v1 sl1 /\
  slot_has_visible_writer v2 sl2 = slot_has_visible_writer v1 sl1 /\
  slot_readers_happen_before v2 sl2 = slot_readers_happen_before v1 sl1.
Proof.
  intros phi c1 v1 v2 sl1 sl2 Mo V [W [Rd [P O]]]. unfold slot_writer_happens_before, slot_has_visible_writer,
    slot_readers_happen_before.
  destruct (sl_writer sl1) as [[wr we]|], (sl_writer sl2) as [[wr2 we2]|]; cbn in W; try contradiction.
  - pose proof (hb_rel _ _ _ _ (wr, we) (wr2, we2) Mo V W) as H. cbn [fst snd] in H. rewrite H. split; [reflexivity|split; [reflexivity|]].
    eapply forallb_rel; [exact Rd|]. intros [a b] [c d] Hp. exact (hb_rel _ _ _ _ (a, b) (c, d) Mo V Hp).
  - split; [reflexivity|split; [reflexivity|]].
    eapply forallb_rel; [exact Rd|]. intros [a b] [c d] Hp. exact (hb_rel _ _ _ _ (a, b) (c, d) Mo V Hp).
Qed.
Lemma owner_preds : forall o1 o2 r, owner_rel o1 o2 -> r < n ->
  slot_owner_is_none o2 = slot_owner_is_none o1 /\ slot_owner_allows_generic_read o2 = slot_owner_allows_generic_read o1 /\
  slot_owner_allows_wgmma o2 = slot_owner_allows_wgmma o1 /\
  slot_owner_allows_bulk_store (sr r) o2 = slot_owner_allows_bulk_store r o1.
Proof.
  intros o1 o2 r O R. destruct o1, o2; cbn in O; try contradiction; repeat split; try reflexivity.
  cbn. destruct O as [_ ->]. apply (eqb_shift sr sr_inj).
Qed.

Lemma vrel_inc : forall phi c1 v1 v2 r, r < n -> vrel phi c1 v1 v2 -> vrel phi c1 (vc_inc r v1) (vc_inc (sr r) v2).
Proof.
  intros phi c1 v1 v2 r R [V1 [V2 V3]]. unfold vrel, vc_inc. split; [|split].
  - intros i I. rewrite (eqb_shift sr sr_inj). destruct (i =? r); [f_equal|]; apply V1; auto.
  - destruct (Nat.eqb_spec n r); [lia|exact V2].
  - destruct (Nat.eqb_spec (2 * n) (sr r)) as [E|]; [exfalso; apply (sr_env r R); auto|].
    destruct (Nat.eqb_spec n r); [lia|exact V3].
Qed.
Lemma vrel_join : forall phi c1 a1 a2 b1 b2, mono phi c1 -> vrel phi c1 a1 a2 -> vrel phi c1 b1 b2 ->
  vrel phi c1 (vc_join a1 b1) (vc_join a2 b2).
Proof.
  intros phi c1 a1 a2 b1 b2 Mo [A1 [A2 A3]] [B1 [B2 B3]]. unfold vrel, vc_join. split; [|split].
  - intros i I. rewrite A1, B1 by exact I. reflexivity.
  - lia.
  - rewrite A3, B3. symmetry. apply (mono_max phi c1); assumption.
Qed.
Lemma vrel_empty : forall phi c1, phi 0 = 0 -> vrel phi c1 vc_empty vc_empty.
Proof. intros phi c1 Z. unfold vrel, vc_empty. split; [auto|split; [lia|auto]]. Qed.

(** Weakening to a renaming that agrees up to [c1]. *)
Definition agrees (phi phi' : nat -> nat) (c1 : nat) : Prop := forall x, x <= c1 -> phi' x = phi x.
Lemma vrel_weak : forall phi phi' c1 c1' v1 v2, agrees phi phi' c1 -> c1 <= c1' -> vrel phi c1 v1 v2 -> vrel phi' c1' v1 v2.
Proof. intros phi phi' c1 c1' v1 v2 A L [V1 [V2 V3]]. split; [exact V1|split; [lia|rewrite A by exact V2; exact V3]]. Qed.
Lemma pair_weak : forall phi phi' c1 c1' p1 p2, agrees phi phi' c1 -> c1 <= c1' -> pair_rel phi c1 p1 p2 -> pair_rel phi' c1' p1 p2.
Proof.
  intros phi phi' c1 c1' p1 p2 A L [H|[H1 [H2 H3]]]; [left; exact H|right]. split; [exact H1|split; [lia|]].
  rewrite A by exact H2. exact H3.
Qed.
Lemma Forall2_weak : forall A B (R R' : A -> B -> Prop) l1 l2, (forall x y, R x y -> R' x y) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof. intros A B R R' l1 l2 H F. induction F; constructor; auto. Qed.
Lemma opt_weak : forall A B (R R' : A -> B -> Prop) x y, (forall a b, R a b -> R' a b) -> opt_rel R x y -> opt_rel R' x y.
Proof. intros A B R R' [a|] [b|] H O; cbn in *; auto. Qed.
Lemma slot_weak : forall phi phi' c1 c1' a b, agrees phi phi' c1 -> c1 <= c1' -> slot_rel phi c1 a b -> slot_rel phi' c1' a b.
Proof.
  intros phi phi' c1 c1' a b A L [W [Rd [P O]]]. split; [|split; [|split; [exact P|exact O]]].
  - eapply opt_weak; [|exact W]. intros; eapply pair_weak; eauto.
  - eapply Forall2_weak; [|exact Rd]. intros; eapply pair_weak; eauto.
Qed.
Lemma rs_weak : forall phi phi' c1 c1' a b, agrees phi phi' c1 -> c1 <= c1' -> rs_rel phi c1 a b -> rs_rel phi' c1' a b.
Proof. intros phi phi' c1 c1' a b A L [V H]. split; [eapply vrel_weak; eauto|exact H]. Qed.
Lemma mb_weak : forall phi phi' c1 c1' a b, agrees phi phi' c1 -> c1 <= c1' -> mb_rel phi c1 a b -> mb_rel phi' c1' a b.
Proof.
  intros phi phi' c1 c1' a b A L (H1 & H2 & H3 & V1 & H5 & H6 & H7 & H8 & H9 & H10 & V2 & H12 & H13 & C).
  repeat (split; [eauto using vrel_weak|]). intros p. eapply opt_weak; [|apply C]. intros; eapply vrel_weak; eauto.
Qed.

(** ** The relation after an update *)
Lemma n_ne : forall r, r < n -> (n =? r) = false. Proof. intros. apply Nat.eqb_neq. lia. Qed.
Lemma env_ne : forall r, r < n -> (2 * n =? sr r) = false. Proof. intros r R. apply Nat.eqb_neq. intros E. apply (sr_env r R). auto. Qed.

Lemma Rk_upd_role : forall phi c1 st1 st2 r rs1 rs2, Rk phi c1 st1 st2 -> r < n -> rs_rel phi c1 rs1 rs2 ->
  Rk phi c1 (upd_role st1 r rs1) (upd_role st2 (sr r) rs2).
Proof.
  intros phi c1 st1 st2 r rs1 rs2 H R Rs. destruct H. constructor; cbn [upd_role es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  - rewrite n_ne by exact R. exact rk_c3.
  - rewrite env_ne by exact R. exact rk_c4.
  - intros r' R'. rewrite (eqb_shift sr sr_inj). destruct (r' =? r); auto.
Qed.
Lemma Rk_upd_slot : forall phi c1 st1 st2 s sl1 sl2, Rk phi c1 st1 st2 -> s < NS -> slot_rel phi c1 sl1 sl2 ->
  Rk phi c1 (upd_slot st1 s sl1) (upd_slot st2 (ss s) sl2).
Proof.
  intros phi c1 st1 st2 s sl1 sl2 H Sl Rs. destruct H. constructor; cbn [upd_slot es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros s' S'. rewrite (eqb_shift ss ss_inj). destruct (s' =? s); auto.
Qed.
Lemma Rk_upd_slot_far : forall phi c1 st1 st2 s2 sl2, Rk phi c1 st1 st2 -> (forall s, s < NS -> s2 <> ss s) ->
  Rk phi c1 st1 (upd_slot st2 s2 sl2).
Proof.
  intros phi c1 st1 st2 s2 sl2 H F. destruct H. constructor; cbn [upd_slot es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros s' S'. destruct (Nat.eqb_spec (ss s') s2) as [E|]; [exfalso; apply (F s' S'); auto|auto].
Qed.
Lemma Rk_upd_mbar : forall phi c1 st1 st2 m mb1 mb2, Rk phi c1 st1 st2 -> m < NM -> mb_rel phi c1 mb1 mb2 ->
  Rk phi c1 (upd_mbar st1 m mb1) (upd_mbar st2 (sm m) mb2).
Proof.
  intros phi c1 st1 st2 m mb1 mb2 H Mm Rs. destruct H. constructor; cbn [upd_mbar es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros m' M'. rewrite (eqb_shift sm sm_inj). destruct (m' =? m); cbn; auto.
Qed.
Lemma Rk_upd_bar : forall phi c1 st1 st2 b br1 br2, Rk phi c1 st1 st2 -> b < NB -> bar_rel br1 br2 ->
  Rk phi c1 (upd_bar st1 b br1) (upd_bar st2 (sb b) br2).
Proof.
  intros phi c1 st1 st2 b br1 br2 H Bb Rs. destruct H. constructor; cbn [upd_bar es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros b' B'. rewrite (eqb_shift sb sb_inj). destruct (b' =? b); cbn; auto.
Qed.
Lemma Rk_weak : forall phi phi' c1 c1' st1 st2, Rk phi c1 st1 st2 -> agrees phi phi' c1 -> c1 <= c1' -> mono phi' c1' ->
  c1' = rs_vc (es_roles st1 n) n -> phi' c1' <= rs_vc (es_roles st2 (2 * n)) (2 * n) -> Rk phi' c1' st1 st2.
Proof.
  intros phi phi' c1 c1' st1 st2 H A L Mo C1 C2. destruct H. constructor; auto.
  - rewrite (A 0) by lia. exact rk_zero0.
  - intros r R. eapply rs_weak; eauto.
  - intros s Sl. eapply slot_weak; eauto.
  - intros m Mm. eapply opt_weak; [|apply rk_mbars0, Mm]. intros; eapply mb_weak; eauto.
Qed.

(** ** Well-formedness is preserved by the shift *)
Lemma sum_shift : forall phi c1 st1 st2, Rk phi c1 st1 st2 -> forall r j, j + r <= n ->
  role_threads_sum st2 (seq (k * n + j) r) = role_threads_sum st1 (seq j r).
Proof.
  intros phi c1 st1 st2 H. induction r as [|r IH]; intros j L; [reflexivity|].
  cbn [seq]. unfold role_threads_sum in *. cbn [fold_right].
  rewrite <- Nat.add_succ_r. rewrite IH by lia. f_equal. apply (rk_th _ _ _ _ H). lia.
Qed.
Lemma sum_map_sr : forall phi c1 st1 st2 ps, Rk phi c1 st1 st2 -> Forall (fun r => r < n) ps ->
  role_threads_sum st2 (map sr ps) = role_threads_sum st1 ps.
Proof.
  intros phi c1 st1 st2 ps H F. induction F as [|r ps R F IH]; [reflexivity|].
  unfold role_threads_sum in *. cbn [map fold_right]. rewrite IH, (rk_th _ _ _ _ H r R). reflexivity.
Qed.
Lemma sum_app : forall st l1 l2, role_threads_sum st (l1 ++ l2) = role_threads_sum st l1 + role_threads_sum st l2.
Proof. intros st l1 l2. induction l1 as [|x l1 IH]; [reflexivity|]. unfold role_threads_sum in *. cbn. rewrite IH. lia. Qed.
Lemma start_shift : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  role_start st2 (sr r) mod 128 = role_start st1 r mod 128.
Proof.
  intros phi c1 st1 st2 r H R. unfold role_start, sr. rewrite seq_app, sum_app.
  replace (0 + k * n) with (k * n + 0) by lia. rewrite (sum_shift _ _ _ _ H r 0) by lia.
  destruct (Nat.eq_dec k 0) as [K0|K1].
  - rewrite K0. reflexivity.
  - assert (W : role_threads_sum st2 (seq 0 n) mod 128 = 0) by (destruct (rk_wg _ _ _ _ H); [lia|assumption]).
    assert (Hk1 : k = 1) by (pose proof (rk_k _ _ _ _ H); lia). rewrite Hk1.
    replace (1 * n) with n by lia. rewrite Nat.Div0.add_mod. rewrite W. cbn [Nat.add]. rewrite Nat.Div0.mod_mod. reflexivity.
Qed.
Lemma layout1 : forall phi c1 st1 st2, Rk phi c1 st1 st2 -> roles_layout_ok st1 = true.
Proof.
  intros phi c1 st1 st2 H. pose proof (rk_lay _ _ _ _ H) as L. unfold roles_layout_ok, layout_okb in *.
  rewrite (rk_n1 _ _ _ _ H). rewrite (rk_n2 _ _ _ _ H) in L. rewrite forallb_forall in *. intros r I.
  apply in_seq in I. rewrite <- (rk_th _ _ _ _ H r ltac:(lia)). apply L, in_seq. pose proof (sr_lt r ltac:(lia)). lia.
Qed.
Lemma nodupb_shift : forall ps, nodupb (map sr ps) = nodupb ps.
Proof. induction ps as [|x ps IH]; [reflexivity|]. cbn [map nodupb]. rewrite (in_list_shift sr sr_inj), IH. reflexivity. Qed.
Lemma role_ok_both : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n -> role_ok st1 r = true /\ role_ok st2 (sr r) = true.
Proof.
  intros phi c1 st1 st2 r H R. unfold role_ok. rewrite (rk_n1 _ _ _ _ H), (rk_n2 _ _ _ _ H).
  split; apply Nat.ltb_lt; [exact R|apply sr_lt, R].
Qed.
Lemma slot_ok_both : forall phi c1 st1 st2 s, Rk phi c1 st1 st2 -> s < NS -> slot_ok st1 s = true /\ slot_ok st2 (ss s) = true.
Proof.
  intros phi c1 st1 st2 s H Sl. unfold slot_ok. rewrite (rk_s1 _ _ _ _ H), (rk_s2 _ _ _ _ H).
  pose proof (rk_k _ _ _ _ H). split; apply Nat.ltb_lt; unfold ss; nia.
Qed.
Lemma slots_ok_both : forall phi c1 st1 st2 l, Rk phi c1 st1 st2 -> in_S l ->
  forallb (slot_ok st1) l = true /\ forallb (slot_ok st2) (sls l) = true.
Proof.
  intros phi c1 st1 st2 l H F. induction F as [|x l X F IH]; [split; reflexivity|].
  destruct (slot_ok_both _ _ _ _ x H X), IH. cbn. split; apply andb_true_iff; auto.
Qed.
Lemma wg_both : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n -> role_wg_okb st2 (sr r) = role_wg_okb st1 r.
Proof. intros phi c1 st1 st2 r H R. unfold role_wg_okb. rewrite (rk_th _ _ _ _ H r R), (start_shift _ _ _ _ r H R). reflexivity. Qed.
Lemma act_wf_shift : forall phi c1 st1 st2 a, Rk phi c1 st1 st2 -> local_act a -> act_wf st2 (sh_act a) = act_wf st1 a.
Proof.
  intros phi c1 st1 st2 a H La. unfold act_wf. rewrite (rk_lay _ _ _ _ H), (layout1 _ _ _ _ H). cbn [andb].
  destruct a; cbn [local_act] in La; try contradiction; cbn [sh_act act_shape_ok];
    repeat match goal with
    | Hc : _ /\ _ |- _ => destruct Hc
    | Hr : ?r < n |- _ => match goal with |- context [role_ok _ (sr r)] =>
          destruct (role_ok_both _ _ _ _ r H Hr) as [-> ->] end
    | Hs : ?s < NS |- _ => match goal with |- context [slot_ok _ (ss s)] =>
          destruct (slot_ok_both _ _ _ _ s H Hs) as [-> ->] end
    | Hl : in_S ?l |- _ => match goal with |- context [forallb (slot_ok _) (sls l)] =>
          destruct (slots_ok_both _ _ _ _ l H Hl) as [-> ->] end
    end; cbn [andb]; try reflexivity;
    try (match goal with Hr : ?r < n |- _ => rewrite (wg_both _ _ _ _ r H Hr) end; reflexivity).
  - (* bar.sync *)
    rename H1 into F. rename H0 into Bb.
    assert (Fr : forall st0, (forall r, r < n -> role_ok st0 r = true) -> forallb (role_ok st0) participants = true).
    { intros st0 G. apply forallb_forall. intros r I. rewrite Forall_forall in F. apply G, F, I. }
    assert (Fr2 : forallb (role_ok st2) (map sr participants) = true).
    { apply forallb_forall. intros r2 I. apply in_map_iff in I as (r & <- & I). rewrite Forall_forall in F.
      apply (role_ok_both _ _ _ _ r H (F r I)). }
    rewrite Fr2, (Fr st1 (fun r R => proj1 (role_ok_both _ _ _ _ r H R))), nodupb_shift, (sum_map_sr _ _ _ _ _ H F).
    assert (Lb : (sb b <? 16) = true /\ (b <? 16) = true).
    { pose proof (rk_nb _ _ _ _ H). pose proof (rk_k _ _ _ _ H). unfold sb. split; apply Nat.ltb_lt; nia. }
    destruct Lb as [-> ->]. destruct participants; reflexivity.
Qed.

(** ** Helper relations for the action cases *)
Lemma rs_set_vc : forall phi c1 rs1 rs2 v1 v2, rs_rel phi c1 rs1 rs2 -> vrel phi c1 v1 v2 ->
  rs_rel phi c1 (set_role_vc rs1 v1) (set_role_vc rs2 v2).
Proof. intros phi c1 rs1 rs2 v1 v2 [_ H] V. split; [exact V|exact H]. Qed.

Lemma epa_rel : forall phi c1 r e l1 l2, r < n -> Forall2 (pair_rel phi c1) l1 l2 ->
  Forall2 (pair_rel phi c1) (epoch_pair_add r e l1) (epoch_pair_add (sr r) e l2).
Proof.
  intros phi c1 r e l1 l2 R F. induction F as [|[r1 e1] [r2 e2] l1 l2 P F IH]; cbn.
  - constructor; [left; split; [exact R|reflexivity]|constructor].
  - destruct P as [[P1 P2]|[P1 [P2 P3]]]; cbn in *.
    + injection P2 as -> ->. rewrite (eqb_shift sr sr_inj). destruct (Nat.eqb_spec r1 r) as [->|].
      * constructor; [left; split; [exact R|reflexivity]|exact F].
      * constructor; [left; split; [exact P1|reflexivity]|exact IH].
    + injection P3 as -> ->. subst r1. rewrite (n_ne r R).
      match goal with |- context [if ?x =? sr r then _ else _] =>
        replace (x =? sr r) with false by (symmetry; apply Nat.eqb_neq; pose proof (sr_env r R); lia) end.
      constructor; [right; split; [reflexivity|split; [exact P2|reflexivity]]|exact IH].
Qed.

Lemma inc_rel : forall r l1 l2, r < n -> Forall2 wrel l1 l2 -> Forall2 wrel (inc_wgmma_reader r l1) (inc_wgmma_reader (sr r) l2).
Proof.
  intros r l1 l2 R F. induction F as [|[r1 c1] [r2 c2] l1 l2 [P1 P2] F IH]; cbn in *.
  - constructor; [split; [exact R|reflexivity]|constructor].
  - injection P2 as -> ->. rewrite (eqb_shift sr sr_inj). destruct (Nat.eqb_spec r1 r) as [->|].
    + constructor; [split; [exact R|reflexivity]|exact F].
    + constructor; [split; [exact P1|reflexivity]|exact IH].
Qed.
Lemma dec_rel : forall r l1 l2, r < n -> Forall2 wrel l1 l2 -> Forall2 wrel (dec_wgmma_reader r l1) (dec_wgmma_reader (sr r) l2).
Proof.
  intros r l1 l2 R F. induction F as [|[r1 c1] [r2 c2] l1 l2 [P1 P2] F IH]; cbn in *; [constructor|].
  injection P2 as -> ->. rewrite (eqb_shift sr sr_inj). destruct (Nat.eqb_spec r1 r) as [->|].
  - destruct c1 as [|[|c]]; [exact F|exact F|]. constructor; [split; [exact R|reflexivity]|exact F].
  - constructor; [split; [exact P1|reflexivity]|exact IH].
Qed.
Lemma add_owner_rel : forall r o1 o2, r < n -> owner_rel o1 o2 -> owner_rel (add_wgmma_owner r o1) (add_wgmma_owner (sr r) o2).
Proof.
  intros r o1 o2 R O. destruct o1, o2; cbn in O; try contradiction; cbn;
    try (constructor; [split; [exact R|reflexivity]|constructor]). apply inc_rel; assumption.
Qed.
Lemma release_owner_rel : forall r o1 o2, r < n -> owner_rel o1 o2 ->
  owner_rel (release_wgmma_owner r o1) (release_wgmma_owner (sr r) o2).
Proof.
  intros r o1 o2 R O. destruct o1, o2; cbn in O; try contradiction; cbn; auto.
  pose proof (dec_rel r _ _ R O) as D. destruct D; cbn; [exact I|]. constructor; assumption.
Qed.

Lemma queue_regs_grp : forall g q, reg_in_wgmma_queue g (map grp q) = reg_in_wgmma_queue g q.
Proof. intros g q. unfold reg_in_wgmma_queue. induction q as [|x q IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma reg_flight_eq : forall phi c1 rs1 rs2 g, rs_rel phi c1 rs1 rs2 -> reg_in_flight rs2 g = reg_in_flight rs1 g.
Proof.
  intros phi c1 rs1 rs2 g (_ & _ & _ & _ & _ & Q & _ & _ & _ & Pr & _). unfold reg_in_flight.
  rewrite Pr, Q, queue_regs_grp. reflexivity.
Qed.

(** Lists of slots. *)
Lemma sls_app : forall a b, sls (a ++ b) = sls a ++ sls b. Proof. intros. apply map_app. Qed.
Lemma sls_concat : forall l, concat (map sls l) = sls (concat l).
Proof. intros l. unfold sls. rewrite concat_map. reflexivity. Qed.
Lemma in_S_app : forall a b, in_S a -> in_S b -> in_S (a ++ b). Proof. intros. apply Forall_app; auto. Qed.
Lemma in_S_concat : forall l, Forall in_S l -> in_S (concat l).
Proof. intros l F. induction F; cbn; [constructor|]. apply in_S_app; auto. Qed.
Lemma sls_union : forall a b, nat_list_union (sls a) (sls b) = sls (nat_list_union a b).
Proof.
  intros a b. induction a as [|x a IH]; [reflexivity|]. cbn [sls map nat_list_union]. fold (sls a). rewrite IH.
  unfold nat_list_add. rewrite (in_list_shift ss ss_inj). destruct (nat_in_list x _); reflexivity.
Qed.
Lemma in_S_union : forall a b, in_S a -> in_S b -> in_S (nat_list_union a b).
Proof.
  intros a b A Bb. induction A as [|x a X A IH]; [exact Bb|]. cbn. unfold nat_list_add.
  destruct (nat_in_list x _); [exact IH|constructor; assumption].
Qed.

(** Folds over the shifted slots. *)
Lemma fold_slots : forall phi c1 (f1 f2 : epoch_state -> slot_id -> epoch_state) l st1 st2,
  Rk phi c1 st1 st2 -> in_S l ->
  (forall a1 a2 x, Rk phi c1 a1 a2 -> x < NS -> Rk phi c1 (f1 a1 x) (f2 a2 (ss x))) ->
  Rk phi c1 (fold_left f1 l st1) (fold_left f2 (sls l) st2).
Proof.
  intros phi c1 f1 f2 l. induction l as [|x l IH]; intros st1 st2 H F G; [exact H|].
  inversion F; subst. cbn. apply IH; auto.
Qed.
Lemma fold_far : forall phi c1 (f2 : epoch_state -> slot_id -> epoch_state) l st1 st2,
  Rk phi c1 st1 st2 -> (forall x, In x l -> forall s, s < NS -> x <> ss s) ->
  (forall a x, f2 a x = a \/ exists sl, f2 a x = upd_slot a x sl) ->
  Rk phi c1 st1 (fold_left f2 l st2).
Proof.
  intros phi c1 f2 l. induction l as [|x l IH]; intros st1 st2 H F G; [exact H|]. cbn. apply IH.
  - destruct (G st2 x) as [->|[sl ->]]; [exact H|]. apply Rk_upd_slot_far; [exact H|]. apply F; left; reflexivity.
  - intros y Y. apply F. right. exact Y.
  - exact G.
Qed.
Lemma fold_roles : forall phi c1 (f1 f2 : epoch_state -> role_id -> epoch_state) l st1 st2,
  Rk phi c1 st1 st2 -> Forall (fun r => r < n) l ->
  (forall a1 a2 x, Rk phi c1 a1 a2 -> x < n -> Rk phi c1 (f1 a1 x) (f2 a2 (sr x))) ->
  Rk phi c1 (fold_left f1 l st1) (fold_left f2 (map sr l) st2).
Proof.
  intros phi c1 f1 f2 l. induction l as [|x l IH]; intros st1 st2 H F G; [exact H|].
  inversion F; subst. cbn. apply IH; auto.
Qed.
Lemma Rk_log : forall phi c1 st1 st2 p1 p2, Rk phi c1 st1 st2 -> Rk phi c1 (log_sync st1 p1) (log_sync st2 p2).
Proof. intros phi c1 st1 st2 p1 p2 H. destruct H. constructor; auto. Qed.

(** ** The unfenced generic reads (#1702 Part 2, Option A) *)
Lemma Rk_set_unf : forall phi c1 st1 st2 l1 l2, Rk phi c1 st1 st2 -> unf_rel l1 l2 ->
  Rk phi c1 (set_unfenced st1 l1) (set_unfenced st2 l2).
Proof.
  intros phi c1 st1 st2 l1 l2 H U. destruct H. constructor; cbn [set_unfenced es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars es_unfenced]; auto.
Qed.
Lemma in_unf_add : forall r s x l, In x (unfenced_add r s l) <-> x = (r, s) \/ In x l.
Proof.
  intros r s x l. unfold unfenced_add. destruct (existsb (fun '(r', s') => (r' =? r) && (s' =? s)) l) eqn:E.
  - split; [intros Hx; right; exact Hx|]. intros [->|Hx]; [|exact Hx]. apply existsb_exists in E as [[r' s'] [I B]].
    apply andb_prop in B as [B1 B2]. apply Nat.eqb_eq in B1, B2. subst. exact I.
  - cbn [In]. split; intros [Hx|Hx]; auto.
Qed.
Lemma in_unf_clear : forall r x l, In x (unfenced_clear r l) <-> fst x <> r /\ In x l.
Proof.
  intros r [r' s'] l. unfold unfenced_clear. rewrite filter_In. cbn [fst].
  rewrite Bool.negb_true_iff, Nat.eqb_neq. tauto.
Qed.
Lemma unf_add_rel : forall phi c1 st1 st2 r s, Rk phi c1 st1 st2 -> r < n -> s < NS ->
  unf_rel (unfenced_add r s (es_unfenced st1)) (unfenced_add (sr r) (ss s) (es_unfenced st2)).
Proof.
  intros phi c1 st1 st2 r s H R Sl. destruct (rk_unf _ _ _ _ H) as [U1 U2]. split.
  - intros r0 s0 I. apply in_unf_add in I as [E|I]; [injection E as -> _; exact R|exact (U1 _ _ I)].
  - intros r2 s' S'. rewrite in_unf_add, (U2 r2 s' S'). split.
    + intros [E|(r0 & -> & I)].
      * injection E as -> E. apply ss_inj in E as ->. exists r. split; [reflexivity|]. apply in_unf_add. left. reflexivity.
      * exists r0. split; [reflexivity|]. apply in_unf_add. right. exact I.
    + intros (r0 & -> & I). apply in_unf_add in I as [E|I].
      * injection E as -> ->. left. reflexivity.
      * right. exists r0. auto.
Qed.
Lemma unf_clear_rel : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  unf_rel (unfenced_clear r (es_unfenced st1)) (unfenced_clear (sr r) (es_unfenced st2)).
Proof.
  intros phi c1 st1 st2 r H R. destruct (rk_unf _ _ _ _ H) as [U1 U2]. split.
  - intros r0 s0 I. apply in_unf_clear in I as [_ I]. exact (U1 _ _ I).
  - intros r2 s' S'. rewrite in_unf_clear, (U2 r2 s' S'). cbn [fst]. split.
    + intros [Ne (r0 & -> & I)]. exists r0. split; [reflexivity|]. apply in_unf_clear.
      split; [|exact I]. cbn [fst]. intros ->. apply Ne. reflexivity.
    + intros (r0 & -> & I). apply in_unf_clear in I as [Ne I]. cbn [fst] in Ne. split.
      * intros E. apply sr_inj in E. contradiction.
      * exists r0. auto.
Qed.
Lemma reads_fenced_eq : forall phi c1 st1 st2 s, Rk phi c1 st1 st2 -> s < NS ->
  slot_reads_fenced st2 (ss s) = slot_reads_fenced st1 s.
Proof.
  intros phi c1 st1 st2 s H Sl. destruct (rk_unf _ _ _ _ H) as [_ U2]. unfold slot_reads_fenced.
  apply Bool.eq_iff_eq_true. rewrite !forallb_forall. split.
  - intros F [r0 s0] I. apply Bool.negb_true_iff, Nat.eqb_neq. intros ->.
    assert (I2 : In (sr r0, ss s) (es_unfenced st2)) by (apply (U2 _ s Sl); exists r0; split; [reflexivity|exact I]).
    specialize (F _ I2). cbn in F. rewrite Nat.eqb_refl in F. discriminate.
  - intros F [r2 s2] I. apply Bool.negb_true_iff, Nat.eqb_neq. intros ->.
    apply (U2 r2 s Sl) in I as (r0 & _ & I0). specialize (F _ I0). cbn in F. rewrite Nat.eqb_refl in F. discriminate.
Qed.

(** The environment role after a completion. *)
Lemma Rk_env : forall phi phi' c1 c1' st1 st2 rs1 rs2, Rk phi c1 st1 st2 -> agrees phi phi' c1 -> c1 <= c1' ->
  mono phi' c1' -> c1' = rs_vc rs1 n -> phi' c1' <= rs_vc rs2 (2 * n) ->
  Rk phi' c1' (upd_role st1 n rs1) (upd_role st2 (2 * n) rs2).
Proof.
  intros phi phi' c1 c1' st1 st2 rs1 rs2 H A L Mo C1 C2.
  assert (H' : Rk phi c1 (upd_role st1 n rs1) (upd_role st2 (2 * n) rs2) \/ True) by (right; exact I). clear H'.
  destruct H. constructor; cbn [upd_role es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars]; auto.
  - rewrite (A 0) by lia. assumption.
  - rewrite Nat.eqb_refl. exact C1.
  - rewrite Nat.eqb_refl. exact C2.
  - intros r R. replace (r =? n) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (sr r =? 2 * n) with false by (symmetry; apply Nat.eqb_neq; apply sr_env, R).
    eapply rs_weak; eauto.
  - intros s Sl. eapply slot_weak; eauto.
  - intros m Mm. eapply opt_weak; [|eauto]. intros; eapply mb_weak; eauto.
Qed.

Lemma visible_eq : forall phi c1 v1 v2 r mb1 mb2, r < n -> vrel phi c1 v1 v2 -> mb_rel phi c1 mb1 mb2 ->
  mbar_visible_to v2 (sr r) mb2 = mbar_visible_to v1 r mb1.
Proof.
  intros phi c1 v1 v2 r mb1 mb2 R [V1 _] (_ & I1 & I2 & [J1 _] & F & _). unfold mbar_visible_to.
  rewrite I2, (eqb_shift sr sr_inj), F. destruct (r =? mb_init_role mb1); [reflexivity|]. f_equal.
  unfold vc_happens_after. rewrite <- V1, <- J1 by exact I1. reflexivity.
Qed.

(** The relation of a [mk_mbar_record] with related fields. *)
Lemma mb_rel_mk : forall phi c1 mb1 mb2 ar ph tx is cp v1 v2 sl cv1 cv2,
  mb_rel phi c1 mb1 mb2 -> vrel phi c1 v1 v2 -> in_S sl ->
  (forall p, opt_rel (vrel phi c1) (cv1 p) (cv2 p)) ->
  mb_rel phi c1 (mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1) ph ar tx is cp v1 sl cv1)
                (mk_mbar_record (mb_init_arrivals mb2) (mb_init_role mb2) (mb_init_vc mb2) (mb_fenced_init mb2) ph ar tx is cp v2 (sls sl) cv2).
Proof.
  intros phi c1 mb1 mb2 ar ph tx is cp v1 v2 sl cv1 cv2 (A & I1 & I2 & J & F & _) V Sl C.
  unfold mb_rel. cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx
    mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
  split; [exact A|]. split; [exact I1|]. split; [exact I2|]. split; [exact J|]. split; [exact F|].
  do 5 (split; [reflexivity|]). split; [exact V|]. split; [reflexivity|]. split; [exact Sl|exact C].
Qed.

Lemma maybe_complete_rel : forall phi c1 st1 st2 m mb1 mb2, Rk phi c1 st1 st2 -> m < NM -> mb_rel phi c1 mb1 mb2 ->
  exists phi' c1', Rk phi' c1' (mbar_maybe_complete st1 m mb1) (mbar_maybe_complete st2 (sm m) mb2).
Proof.
  intros phi c1 st1 st2 m mb1 mb2 H Mm Mr. pose proof Mr as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & V & Sl & SlS & C).
  unfold mbar_maybe_complete. rewrite A, Ar, Tx, Is, Cp.
  destruct ((mb_arrived mb1 =? mb_init_arrivals mb1) && (mb_pending_tx mb1 =? 0) && (mb_completed_tmas mb1 =? mb_issued_tmas mb1)).
  2: { exists phi, c1. apply Rk_upd_mbar; assumption. }
  unfold role_env. rewrite (rk_n1 _ _ _ _ H), (rk_n2 _ _ _ _ H).
  set (c2 := rs_vc (es_roles st2 (2 * n)) (2 * n)).
  assert (E1 : rs_vc (es_roles st1 n) n = c1) by (symmetry; apply (rk_c1 _ _ _ _ H)).
  rewrite E1. fold c2.
  set (phi' := ext phi c1 c2).
  assert (Ag : agrees phi phi' c1) by (intros x X; apply ext_agree, X).
  assert (Mo : mono phi' (S c1)) by (apply ext_mono; [apply (rk_mono _ _ _ _ H)|apply (rk_c2 _ _ _ _ H)]).
  assert (Pe : phi' (S c1) = S c2) by (unfold phi', ext; destruct (Nat.leb_spec (S c1) c1); [lia|reflexivity]).
  exists phi', (S c1).
  (* the completed clock *)
  assert (Cv : vrel phi' (S c1) (vc_set n (S c1) (mb_phase_vc mb1)) (vc_set (2 * n) (S c2) (mb_phase_vc mb2))).
  { destruct V as [V1 [V2 V3]]. unfold vrel, vc_set. split; [|split].
    - intros i Ii. replace (i =? n) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (sr i =? 2 * n) with false by (symmetry; apply Nat.eqb_neq; apply sr_env, Ii). apply V1, Ii.
    - rewrite Nat.eqb_refl. lia.
    - rewrite !Nat.eqb_refl. symmetry. exact Pe. }
  (* the environment role and the new mbarrier record *)
  assert (H1 : Rk phi' (S c1)
     (upd_mbar (upd_role st1 n (set_role_vc (es_roles st1 n) (vc_set n (S c1) (rs_vc (es_roles st1 n))))) m
        (mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1) (mb_fenced_init mb1) (S (mb_phase mb1))
           0 0 0 0 vc_empty [] (fun p' => if p' =? mb_phase mb1 then Some (vc_set n (S c1) (mb_phase_vc mb1)) else mb_completed_vcs mb1 p')))
     (upd_mbar (upd_role st2 (2 * n) (set_role_vc (es_roles st2 (2 * n)) (vc_set (2 * n) (S c2) (rs_vc (es_roles st2 (2 * n)))))) (sm m)
        (mk_mbar_record (mb_init_arrivals mb2) (mb_init_role mb2) (mb_init_vc mb2) (mb_fenced_init mb2) (S (mb_phase mb2))
           0 0 0 0 vc_empty [] (fun p' => if p' =? mb_phase mb2 then Some (vc_set (2 * n) (S c2) (mb_phase_vc mb2)) else mb_completed_vcs mb2 p')))).
  { apply Rk_upd_mbar; [| exact Mm |].
    - apply (Rk_env phi phi' c1 (S c1)); auto.
      + cbn. unfold vc_set. rewrite Nat.eqb_refl. reflexivity.
      + cbn. unfold vc_set. rewrite Nat.eqb_refl. lia.
    - rewrite Ph. apply (mb_rel_mk phi' (S c1)).
      + eapply mb_weak; [exact Ag| |exact Mr]. lia.
      + apply vrel_empty. unfold phi', ext. destruct (Nat.leb_spec 0 c1); [apply (rk_zero _ _ _ _ H)|lia].
      + constructor.
      + intros p. destruct (p =? mb_phase mb1); cbn; [exact Cv|]. eapply opt_weak; [|apply C]. intros; eapply vrel_weak; eauto. }
  rewrite Sl, Ph. rewrite Ph, A in H1. apply (fold_slots phi' (S c1)); [exact H1|exact SlS|].
  intros a1 a2 x Ha Hx. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W & Rd & P & O).
  destruct (sl_owner (es_slots a1 x)) eqn:O1, (sl_owner (es_slots a2 (ss x))) eqn:O2; cbn in O; try contradiction; try exact Ha.
  destruct O as (Om & -> & ->). rewrite (eqb_shift sm sm_inj).
  destruct ((m0 =? m) && (phase =? mb_phase mb1)); [|exact Ha].
  apply Rk_upd_slot; [exact Ha|exact Hx|]. split; [|split; [constructor|split; [reflexivity|exact I]]].
  unfold opt_rel, pair_rel. right. cbn [fst snd]. split; [reflexivity|]. split; [apply le_n|]. rewrite Pe. reflexivity.
Qed.

(** ** The action cases *)
Definition sim (o1 o2 : option epoch_state) : Prop :=
  match o1, o2 with Some a, Some b => exists phi' c1', Rk phi' c1' a b | None, None => True | _, _ => False end.
Lemma sim_some : forall phi c1 a b, Rk phi c1 a b -> sim (Some a) (Some b). Proof. intros. exists phi, c1. assumption. Qed.
Lemma sim_bool : forall (b1 b2 : bool) (x1 x2 : option epoch_state), b2 = b1 -> (b1 = true -> sim x1 x2) ->
  sim (if b1 then x1 else None) (if b2 then x2 else None).
Proof. intros b1 b2 x1 x2 -> H. destruct b1; [apply H; reflexivity|exact I]. Qed.

Lemma writable_eq : forall phi c1 st1 st2 r s, Rk phi c1 st1 st2 -> r < n -> s < NS ->
  slot_writable_by (rs_vc (es_roles st2 (sr r))) (es_slots st2 (ss s)) = slot_writable_by (rs_vc (es_roles st1 r)) (es_slots st1 s).
Proof.
  intros phi c1 st1 st2 r s H R Sl. pose proof (rk_roles _ _ _ _ H r R) as [V _]. pose proof (rk_slots _ _ _ _ H s Sl) as Hs.
  destruct (writer_hb_rel _ _ _ _ _ _ (rk_mono _ _ _ _ H) V Hs) as (W1 & _ & W3). unfold slot_writable_by.
  destruct Hs as (_ & _ & _ & O). destruct (owner_preds _ _ r O R) as [-> _]. rewrite W1, W3. reflexivity.
Qed.

Lemma store_fenced_eq : forall phi c1 st1 st2 s, Rk phi c1 st1 st2 -> s < NS ->
  slot_store_fenced st2 (ss s) = slot_store_fenced st1 s.
Proof.
  intros phi c1 st1 st2 s H Sl. pose proof (rk_slots _ _ _ _ H s Sl) as (W & _ & P & _). unfold slot_store_fenced, role_env.
  rewrite P, (rk_n1 _ _ _ _ H), (rk_n2 _ _ _ _ H).
  destruct (sl_writer (es_slots st1 s)) as [[q e]|], (sl_writer (es_slots st2 (ss s))) as [[q2 e2]|];
    cbn [opt_rel] in W; try contradiction; [|reflexivity].
  destruct (sl_proxy (es_slots st1 s)); try reflexivity.
  destruct W as [(Q & E)|(Q & _ & E)]; cbn [fst snd] in *; injection E as -> ->.
  - rewrite (proj2 (Nat.eqb_neq _ _) (sr_env q Q)). symmetry. apply Nat.eqb_neq. lia.
  - subst q. rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma case_write : forall phi c1 st1 st2 r s, Rk phi c1 st1 st2 -> r < n -> s < NS ->
  sim (epoch_step_core st1 (ActGenericWrite r s)) (epoch_step_core st2 (sh_act (ActGenericWrite r s))).
Proof.
  intros phi c1 st1 st2 r s H R Sl. cbn [epoch_step_core sh_act]. apply sim_bool; [apply (writable_eq _ _ _ _ _ _ H R Sl)|].
  intros _. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr.
  pose proof (vrel_inc _ _ _ _ r R (proj1 Hr)) as Vi.
  apply Rk_upd_slot; [apply Rk_upd_role; [exact H|exact R|apply rs_set_vc; assumption]|exact Sl|].
  split; [|split; [constructor|split; [reflexivity|exact I]]]. cbn. left. split; [exact R|].
  cbn [fst snd]. f_equal. symmetry. apply (proj1 Vi), R.
Qed.

Lemma case_read : forall phi c1 st1 st2 r s, Rk phi c1 st1 st2 -> r < n -> s < NS ->
  sim (epoch_step_core st1 (ActGenericRead r s)) (epoch_step_core st2 (sh_act (ActGenericRead r s))).
Proof.
  intros phi c1 st1 st2 r s H R Sl. cbn [epoch_step_core sh_act]. pose proof (rk_roles _ _ _ _ H r R) as Hr.
  pose proof (rk_slots _ _ _ _ H s Sl) as Hs.
  destruct (writer_hb_rel _ _ _ _ _ _ (rk_mono _ _ _ _ H) (proj1 Hr) Hs) as (_ & W2 & _).
  pose proof Hs as (Wr & Rd & P & O). destruct (owner_preds _ _ r O R) as (_ & G & _).
  apply sim_bool; [rewrite P, G, W2; reflexivity|]. intros _. apply (sim_some phi c1).
  pose proof (vrel_inc _ _ _ _ r R (proj1 Hr)) as Vi.
  apply Rk_upd_slot; [apply Rk_upd_role; [apply Rk_set_unf; [exact H|apply (unf_add_rel phi c1); assumption]|exact R|apply rs_set_vc; assumption]|exact Sl|].
  split; [exact Wr|split; [|split; [exact P|exact O]]]. cbn [sl_readers].
  rewrite <- (proj1 Vi r R). apply epa_rel; assumption.
Qed.

Lemma case_regread : forall phi c1 st1 st2 r g, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActScalarRegRead r g)) (epoch_step_core st2 (sh_act (ActScalarRegRead r g))).
Proof.
  intros phi c1 st1 st2 r g H R. cbn [epoch_step_core sh_act].
  rewrite (reg_flight_eq _ _ _ _ g (rk_roles _ _ _ _ H r R)). destruct (reg_in_flight _ g); [exact I|exact (sim_some _ _ _ _ H)].
Qed.

Lemma case_regwrite : forall phi c1 st1 st2 r g, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActScalarRegWrite r g)) (epoch_step_core st2 (sh_act (ActScalarRegWrite r g))).
Proof.
  intros phi c1 st1 st2 r g H R. cbn [epoch_step_core sh_act]. pose proof (rk_roles _ _ _ _ H r R) as Hr.
  rewrite (reg_flight_eq _ _ _ _ g Hr). destruct (reg_in_flight _ g); [exact I|]. apply (sim_some phi c1).
  apply Rk_upd_role; [exact H|exact R|]. destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. rewrite T. repeat split; try assumption; try reflexivity.
Qed.

Lemma case_cpissue : forall phi c1 st1 st2 r s, Rk phi c1 st1 st2 -> r < n -> s < NS ->
  sim (epoch_step_core st1 (ActCpAsyncIssue r s)) (epoch_step_core st2 (sh_act (ActCpAsyncIssue r s))).
Proof.
  intros phi c1 st1 st2 r s H R Sl. cbn [epoch_step_core sh_act]. apply sim_bool; [apply (writable_eq _ _ _ _ _ _ H R Sl)|].
  intros _. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof (rk_slots _ _ _ _ H s Sl) as Hs.
  apply Rk_upd_slot; [apply Rk_upd_role; [exact H|exact R|]|exact Sl|].
  - destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
    unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. rewrite Pn. repeat split; try assumption. constructor; assumption.
  - destruct Hs as (Wr & Rd & P & O). split; [exact Wr|split; [exact Rd|split; [reflexivity|]]]. cbn. split; [exact R|reflexivity].
Qed.

Lemma case_cpcommit : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActCpAsyncCommit r)) (epoch_step_core st2 (sh_act (ActCpAsyncCommit r))).
Proof.
  intros phi c1 st1 st2 r H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr.
  apply Rk_upd_role; [exact H|exact R|]. destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. rewrite Q, Pn, map_app. repeat split; try assumption; try reflexivity.
  - apply Forall_app. split; [exact QS|constructor; [exact PS|constructor]].
  - constructor.
Qed.

Lemma case_wgfence : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActWgmmaFence r)) (epoch_step_core st2 (sh_act (ActWgmmaFence r))).
Proof.
  intros phi c1 st1 st2 r H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr.
  apply Rk_upd_role; [exact H|exact R|]. destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. repeat split; try assumption; try reflexivity.
Qed.

Lemma case_wgcommit : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActWgmmaCommit r)) (epoch_step_core st2 (sh_act (ActWgmmaCommit r))).
Proof.
  intros phi c1 st1 st2 r H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr.
  apply Rk_upd_role; [exact H|exact R|]. destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. rewrite W, Ws, Wr, map_app. repeat split; try assumption; try reflexivity.
  - apply Forall_app. split; [exact WS|constructor; [exact WsS|constructor]].
  - constructor.
Qed.

Lemma case_bulkcommit : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActBulkCommit r)) (epoch_step_core st2 (sh_act (ActBulkCommit r))).
Proof.
  intros phi c1 st1 st2 r H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr.
  apply Rk_upd_role; [exact H|exact R|]. destruct Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  unfold rs_rel. cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending]. split; [exact V|]. rewrite Bq, Bp, map_app. repeat split; try assumption; try reflexivity.
  - apply Forall_app. split; [exact BS|constructor; [exact BpS|constructor]].
  - constructor.
Qed.
(** ** More helpers: lists, slot predicates, folds *)
Lemma Forall_firstn' : forall A (P : A -> Prop) j l, Forall P l -> Forall P (firstn j l).
Proof. intros A P j l F. revert j. induction F; intros [|j]; cbn; constructor; auto. Qed.
Lemma Forall_skipn' : forall A (P : A -> Prop) j l, Forall P l -> Forall P (skipn j l).
Proof. intros A P j l F. revert j. induction F; intros [|j]; cbn; auto; constructor; auto. Qed.
Lemma in_sls : forall x l, nat_in_list (ss x) (sls l) = nat_in_list x l.
Proof. intros. apply (in_list_shift ss ss_inj). Qed.
Lemma forallb_sls : forall (f g : slot_id -> bool) l, in_S l -> (forall x, x < NS -> g (ss x) = f x) ->
  forallb g (sls l) = forallb f l.
Proof. intros f g l F G. induction F; cbn; [reflexivity|]. fold (sls l). rewrite G, IHF by assumption. reflexivity. Qed.
Lemma wg_retired : forall l, concat (map wg_smem_slots (map grp l)) = sls (concat (map wg_smem_slots l)).
Proof. induction l as [|g l IH]; [reflexivity|]. cbn [map concat]. rewrite IH, sls_app. reflexivity. Qed.
Lemma in_S_wg : forall l, Forall (fun g => in_S (wg_smem_slots g)) l -> in_S (concat (map wg_smem_slots l)).
Proof. intros l F. apply in_S_concat. apply Forall_map. exact F. Qed.
Lemma eqb_pair : forall phi c1 r p1 p2, r < n -> pair_rel phi c1 p1 p2 -> (fst p2 =? sr r) = (fst p1 =? r).
Proof.
  intros phi c1 r p1 p2 R [[P1 ->]|[P1 [_ ->]]]; cbn [fst]; [apply (eqb_shift sr sr_inj)|].
  rewrite P1. replace (n =? r) with false by (symmetry; apply Nat.eqb_neq; lia).
  apply Nat.eqb_neq. intros E. apply (sr_env r R). auto.
Qed.
Lemma seq_ss : forall len j, seq (k * NS + j) len = sls (seq j len).
Proof.
  induction len as [|len IH]; intros j; [reflexivity|]. cbn [seq]. rewrite <- Nat.add_succ_r, IH. reflexivity.
Qed.
Lemma in_S_seq : in_S (seq 0 NS).
Proof. apply Forall_forall. intros x I. apply in_seq in I. lia. Qed.

(** ** The remaining action cases *)
Lemma case_cpwait : forall phi c1 st1 st2 r q, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActCpAsyncWait r q)) (epoch_step_core st2 (sh_act (ActCpAsyncWait r q))).
Proof.
  intros phi c1 st1 st2 r q H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1).
  pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  pose proof (vrel_inc _ _ _ _ r R V) as Vi.
  rewrite Q, Pn, length_map, firstn_map, skipn_map, sls_concat, sls_concat, <- sls_app.
  apply (fold_slots phi c1).
  - apply Rk_upd_role; [exact H|exact R|]. unfold rs_rel.
    cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending].
    split; [exact Vi|]. repeat split; try assumption; try reflexivity. apply Forall_skipn'. exact QS.
  - apply in_S_concat, Forall_firstn', QS.
  - intros a1 a2 x Ha Hx. rewrite in_sls. destruct (nat_in_list x _); [exact Ha|].
    pose proof (rk_slots _ _ _ _ Ha x Hx) as (Wr1 & Rd & P & O).
    destruct (sl_owner (es_slots a1 x)), (sl_owner (es_slots a2 (ss x))); cbn in O; try contradiction; try exact Ha.
    destruct O as [Or ->]. rewrite (eqb_shift sr sr_inj). destruct (_ =? r); [|exact Ha].
    apply Rk_upd_slot; [exact Ha|exact Hx|]. split; [|split; [constructor|split; [reflexivity|exact I]]].
    cbn. left. split; [exact R|]. cbn [fst snd]. f_equal. symmetry. apply (proj1 Vi r R).
Qed.

Lemma case_fence : forall phi c1 st1 st2 r e, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActFenceProxyAsync r e)) (epoch_step_core st2 (sh_act (ActFenceProxyAsync r e))).
Proof.
  intros phi c1 st1 st2 r e H R. cbn [epoch_step_core sh_act]. destruct e; [exact (sim_some _ _ _ _ H)|].
  apply (sim_some phi c1). apply Rk_set_unf; [|apply (unf_clear_rel phi c1); assumption].
  pose proof (rk_roles _ _ _ _ H r R) as [V _].
  rewrite (rk_s1 _ _ _ _ H), (rk_s2 _ _ _ _ H). pose proof (rk_k _ _ _ _ H) as K.
  replace (2 * NS) with (k * NS + (NS + (1 - k) * NS)) by nia. rewrite seq_app, seq_app, !fold_left_app.
  replace (seq (0 + k * NS) NS) with (sls (seq 0 NS)) by (rewrite <- seq_ss; f_equal; lia).
  assert (G : forall a x, (fun acc s => match sl_proxy (es_slots acc s), sl_writer (es_slots acc s) with
      | VisGeneric, Some (wr, we) => if (wr =? sr r) && vc_happens_after (rs_vc (es_roles st2 (sr r))) wr we then
          upd_slot acc s (mk_slot_record (sl_writer (es_slots acc s)) (sl_readers (es_slots acc s)) VisBoth (sl_owner (es_slots acc s))) else acc
      | _, _ => acc end) a x = a \/ exists sl, (fun acc s => match sl_proxy (es_slots acc s), sl_writer (es_slots acc s) with
      | VisGeneric, Some (wr, we) => if (wr =? sr r) && vc_happens_after (rs_vc (es_roles st2 (sr r))) wr we then
          upd_slot acc s (mk_slot_record (sl_writer (es_slots acc s)) (sl_readers (es_slots acc s)) VisBoth (sl_owner (es_slots acc s))) else acc
      | _, _ => acc end) a x = upd_slot a x sl).
  { intros a x. cbn beta. destruct (sl_proxy _); [left; reflexivity| |left; reflexivity|left; reflexivity];
      destruct (sl_writer _) as [[wr we]|]; try (left; reflexivity). destruct (_ && _); [right; eexists; reflexivity|left; reflexivity]. }
  apply (fold_far phi c1); [|intros x I s Sl; apply in_seq in I; unfold ss; lia|exact G].
  apply (fold_slots phi c1); [|exact in_S_seq|].
  - apply (fold_far phi c1); [exact H|intros x I s Sl; apply in_seq in I; unfold ss; lia|exact G].
  - intros a1 a2 x Ha Hx. cbn beta. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W & Rd & P & O). rewrite P.
    destruct (sl_proxy (es_slots a1 x)); try exact Ha.
    destruct (sl_writer (es_slots a1 x)) as [[wr we]|] eqn:E1, (sl_writer (es_slots a2 (ss x))) as [[wr2 we2]|] eqn:E2;
      cbn [opt_rel] in W; try contradiction; try exact Ha.
    pose proof (eqb_pair _ _ r (wr, we) (wr2, we2) R W) as Eq1. pose proof (hb_rel _ _ _ _ (wr, we) (wr2, we2) (rk_mono _ _ _ _ H) V W) as Eq2.
    cbn [fst snd] in Eq1, Eq2. rewrite Eq1, Eq2.
    destruct (_ && _); [|exact Ha]. apply Rk_upd_slot; [exact Ha|exact Hx|].
    split; [cbn [sl_writer opt_rel]; exact W|split; [exact Rd|split; [reflexivity|exact O]]].
Qed.

Lemma bar_ok_shift : forall phi c1 st1 st2 b ps t, Rk phi c1 st1 st2 -> b < NB ->
  bar_ok st2 (sb b) (map sr ps) t = bar_ok st1 b ps t.
Proof.
  intros phi c1 st1 st2 b ps t H Bb. unfold bar_ok. pose proof (rk_bars _ _ _ _ H b Bb) as O.
  destruct (es_bars st1 b) as [br1|], (es_bars st2 (sb b)) as [br2|]; cbn in O; try contradiction; [|reflexivity].
  destruct O as (_ & E1 & E2). unfold bar_rec_matches, role_set_eqb. rewrite E1, E2, !length_map.
  assert (Fa : forall l, forallb (fun x => nat_in_list x (map sr ps)) (map sr l) = forallb (fun x => nat_in_list x ps) l).
  { induction l as [|x l IH]; [reflexivity|]. cbn [map forallb]. rewrite (in_list_shift sr sr_inj), IH. reflexivity. }
  rewrite Fa. reflexivity.
Qed.
Lemma bar_bind_rel : forall phi c1 st1 st2 b ps t, Rk phi c1 st1 st2 -> b < NB -> Forall (fun r => r < n) ps ->
  Rk phi c1 (bar_bind st1 b ps t) (bar_bind st2 (sb b) (map sr ps) t).
Proof.
  intros phi c1 st1 st2 b ps t H Bb F. unfold bar_bind. pose proof (rk_bars _ _ _ _ H b Bb) as O.
  destruct (es_bars st1 b) as [br1|], (es_bars st2 (sb b)) as [br2|]; cbn in O; try contradiction; [exact H|].
  apply Rk_upd_bar; [exact H|exact Bb|]. split; [exact F|split; reflexivity].
Qed.
Lemma merge_rel : forall phi c1 a1 a2 ps v1 v2, Rk phi c1 a1 a2 -> Forall (fun r => r < n) ps -> vrel phi c1 v1 v2 ->
  vrel phi c1 (fold_left (fun acc r => vc_join acc (rs_vc (es_roles a1 r))) ps v1)
              (fold_left (fun acc r => vc_join acc (rs_vc (es_roles a2 r))) (map sr ps) v2).
Proof.
  intros phi c1 a1 a2 ps v1 v2 H F. revert v1 v2. induction F as [|x ps X F IH]; intros v1 v2 V; [exact V|].
  cbn. apply IH. apply vrel_join; [apply (rk_mono _ _ _ _ H)|exact V|exact (proj1 (rk_roles _ _ _ _ H x X))].
Qed.
Lemma bar_sync_rel : forall phi c1 st1 st2 ps, Rk phi c1 st1 st2 -> Forall (fun r => r < n) ps ->
  Rk phi c1 (bar_sync_apply st1 ps) (bar_sync_apply st2 (map sr ps)).
Proof.
  intros phi c1 st1 st2 ps H F. unfold bar_sync_apply. cbv beta zeta.
  match goal with |- Rk _ _ (fold_left _ _ ?A1) (fold_left _ _ ?A2) => assert (HA : Rk phi c1 A1 A2) end.
  { apply (fold_roles phi c1); [apply Rk_log, H|exact F|]. intros a1 a2 x Ha Hx.
    pose proof (rk_roles _ _ _ _ Ha x Hx) as Hr. apply Rk_upd_role; [exact Ha|exact Hx|].
    apply rs_set_vc; [exact Hr|]. apply vrel_inc; [exact Hx|exact (proj1 Hr)]. }
  apply (fold_roles phi c1); [exact HA|exact F|]. intros a1 a2 x Ha Hx.
  apply Rk_upd_role; [exact Ha|exact Hx|]. apply rs_set_vc; [apply (rk_roles _ _ _ _ Ha x Hx)|].
  apply merge_rel; [exact HA|exact F|apply vrel_empty, (rk_zero _ _ _ _ H)].
Qed.
Lemma case_barsync : forall phi c1 st1 st2 b ps t, Rk phi c1 st1 st2 -> b < NB -> Forall (fun r => r < n) ps ->
  sim (epoch_step_core st1 (ActBarSync b ps t)) (epoch_step_core st2 (sh_act (ActBarSync b ps t))).
Proof.
  intros phi c1 st1 st2 b ps t H Bb F. cbn [sh_act]. destruct ps as [|p0 ps']; [exact I|].
  cbn [epoch_step_core map]. apply sim_bool; [exact (bar_ok_shift _ _ _ _ b (p0 :: ps') t H Bb)|].
  intros _. apply (sim_some phi c1). apply (bar_sync_rel _ _ _ _ (p0 :: ps')); [|exact F].
  exact (bar_bind_rel _ _ _ _ b (p0 :: ps') t H Bb F).
Qed.

Lemma case_wgissue : forall phi c1 st1 st2 r l g, Rk phi c1 st1 st2 -> r < n -> in_S l ->
  sim (epoch_step_core st1 (ActWgmmaIssue r l g)) (epoch_step_core st2 (sh_act (ActWgmmaIssue r l g))).
Proof.
  intros phi c1 st1 st2 r l g H R L. cbn [epoch_step_core sh_act].
  pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  rewrite T. apply sim_bool.
  { f_equal. apply forallb_sls; [exact L|]. intros x Hx. pose proof (rk_slots _ _ _ _ H x Hx) as Hs.
    destruct (writer_hb_rel _ _ _ _ _ _ (rk_mono _ _ _ _ H) V Hs) as (_ & W2 & _). pose proof Hs as (_ & _ & P & O).
    destruct (owner_preds _ _ r O R) as (_ & _ & G & _). rewrite P, G, W2. reflexivity. }
  intros _. apply (sim_some phi c1). rewrite Ws, Wr. apply (fold_slots phi c1); [|exact L|].
  - apply Rk_upd_role; [exact H|exact R|]. unfold rs_rel.
    cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending].
    split; [exact V|]. repeat split; try assumption; try reflexivity.
    + symmetry. apply sls_app.
    + apply in_S_app; assumption.
  - intros a1 a2 x Ha Hx. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W1 & Rd & P & O). apply Rk_upd_slot; [exact Ha|exact Hx|].
    split; [exact W1|split; [exact Rd|split; [exact P|]]]. apply add_owner_rel; assumption.
Qed.

Lemma case_wgwait : forall phi c1 st1 st2 r q, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActWgmmaWait r q)) (epoch_step_core st2 (sh_act (ActWgmmaWait r q))).
Proof.
  intros phi c1 st1 st2 r q H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1).
  pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  pose proof (vrel_inc _ _ _ _ r R V) as Vi.
  rewrite W, length_map, firstn_map, skipn_map, wg_retired.
  apply (fold_slots phi c1).
  - apply Rk_upd_role; [exact H|exact R|]. unfold rs_rel.
    cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending].
    split; [exact Vi|]. repeat split; try assumption; try reflexivity. apply Forall_skipn'. exact WS.
  - apply in_S_wg, Forall_firstn', WS.
  - intros a1 a2 x Ha Hx. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W1 & Rd & P & O). apply Rk_upd_slot; [exact Ha|exact Hx|].
    split; [exact W1|split; [|split; [exact P|apply release_owner_rel; assumption]]]. cbn [sl_readers].
    rewrite <- (proj1 Vi r R). apply epa_rel; assumption.
Qed.

Lemma case_bulkissue : forall phi c1 st1 st2 r l, Rk phi c1 st1 st2 -> r < n -> in_S l ->
  sim (epoch_step_core st1 (ActBulkStoreIssue r l)) (epoch_step_core st2 (sh_act (ActBulkStoreIssue r l))).
Proof.
  intros phi c1 st1 st2 r l H R L. cbn [epoch_step_core sh_act].
  pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  apply sim_bool.
  { apply forallb_sls; [exact L|]. intros x Hx. pose proof (rk_slots _ _ _ _ H x Hx) as Hs.
    destruct (writer_hb_rel _ _ _ _ _ _ (rk_mono _ _ _ _ H) V Hs) as (_ & W2 & _). pose proof Hs as (_ & _ & P & O).
    destruct (owner_preds _ _ r O R) as (_ & _ & _ & G). rewrite P, G, W2. reflexivity. }
  intros _. apply (sim_some phi c1). rewrite Bp. apply (fold_slots phi c1); [|exact L|].
  - apply Rk_upd_role; [exact H|exact R|]. unfold rs_rel.
    cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending].
    split; [exact V|]. repeat split; try assumption; try reflexivity.
    + symmetry. apply sls_app.
    + apply in_S_app; assumption.
  - intros a1 a2 x Ha Hx. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W1 & Rd & P & O). apply Rk_upd_slot; [exact Ha|exact Hx|].
    split; [exact W1|split; [exact Rd|split; [exact P|]]]. cbn. split; [exact R|reflexivity].
Qed.

Lemma case_bulkwait : forall phi c1 st1 st2 r q, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActBulkWait r q)) (epoch_step_core st2 (sh_act (ActBulkWait r q))).
Proof.
  intros phi c1 st1 st2 r q H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1).
  pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof Hr as (V & Q & QS & Pn & PS & W & WS & Ws & WsS & Wr & T & Bq & BS & Bp & BpS).
  pose proof (vrel_inc _ _ _ _ r R V) as Vi.
  rewrite Bq, Bp, length_map, firstn_map, skipn_map, sls_concat, sls_concat, <- sls_app.
  apply (fold_slots phi c1).
  - apply Rk_upd_role; [exact H|exact R|]. unfold rs_rel.
    cbn [rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue rs_bulk_pending].
    split; [exact Vi|]. repeat split; try assumption; try reflexivity. apply Forall_skipn'. exact BS.
  - apply in_S_concat, Forall_firstn', BS.
  - intros a1 a2 x Ha Hx. rewrite in_sls. destruct (nat_in_list x _); [exact Ha|].
    pose proof (rk_slots _ _ _ _ Ha x Hx) as (Wr1 & Rd & P & O).
    destruct (sl_owner (es_slots a1 x)), (sl_owner (es_slots a2 (ss x))); cbn in O; try contradiction; try exact Ha.
    destruct O as [Or ->]. rewrite (eqb_shift sr sr_inj). destruct (_ =? r); [|exact Ha].
    apply Rk_upd_slot; [exact Ha|exact Hx|]. split; [exact Wr1|split; [|split; [exact P|exact I]]].
    cbn [sl_readers]. rewrite <- (proj1 Vi r R). apply epa_rel; assumption.
Qed.

Lemma case_mbinit : forall phi c1 st1 st2 r m a, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  sim (epoch_step_core st1 (ActMbarInit r m a)) (epoch_step_core st2 (sh_act (ActMbarInit r m a))).
Proof.
  intros phi c1 st1 st2 r m a H R Mm. cbn [epoch_step_core sh_act]. destruct (a =? 0); [exact I|].
  pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m), (es_mbars st2 (sm m)); cbn in O; try contradiction; [exact I|].
  apply (sim_some phi c1). pose proof (rk_roles _ _ _ _ H r R) as Hr. pose proof (vrel_inc _ _ _ _ r R (proj1 Hr)) as Vi.
  apply Rk_upd_mbar; [apply Rk_upd_role; [exact H|exact R|apply rs_set_vc; assumption]|exact Mm|].
  unfold mb_rel. cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx
    mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
  split; [reflexivity|]. split; [exact R|]. split; [reflexivity|]. split; [exact Vi|].
  do 6 (split; [reflexivity|]). split; [apply vrel_empty, (rk_zero _ _ _ _ H)|]. split; [reflexivity|]. split; [constructor|].
  intros; exact I.
Qed.

Lemma case_fenceinit : forall phi c1 st1 st2 r, Rk phi c1 st1 st2 -> r < n ->
  sim (epoch_step_core st1 (ActFenceMbarInit r)) (epoch_step_core st2 (sh_act (ActFenceMbarInit r))).
Proof.
  intros phi c1 st1 st2 r H R. cbn [epoch_step_core sh_act]. apply (sim_some phi c1).
  pose proof (proj1 (rk_roles _ _ _ _ H r R)) as V. destruct H. constructor; cbn [es_n_roles es_n_slots es_role_threads
    es_roles es_slots es_mbars es_bars]; auto.
  intros m Mm. specialize (rk_mbars0 m Mm).
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in rk_mbars0; try contradiction; cbn; [|exact I].
  pose proof rk_mbars0 as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite I2, (eqb_shift sr sr_inj). destruct (mb_init_role mb1 =? r); cbn; [|exact rk_mbars0].
  unfold mb_rel. cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx
    mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
  repeat (split; [first [assumption|reflexivity]|]). exact C.
Qed.

Lemma case_arrive_gen : forall phi c1 st1 st2 r m mb1 mb2 d tx2 tx1, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  mb_rel phi c1 mb1 mb2 -> tx2 = tx1 ->
  sim (if negb (d =? 0) && mbar_visible_to (rs_vc (es_roles st1 r)) r mb1 && (mb_arrived mb1 + d <=? mb_init_arrivals mb1)
       then Some (mbar_maybe_complete st1 m (mk_mbar_record (mb_init_arrivals mb1) (mb_init_role mb1) (mb_init_vc mb1)
         (mb_fenced_init mb1) (mb_phase mb1) (mb_arrived mb1 + d) tx1 (mb_issued_tmas mb1) (mb_completed_tmas mb1)
         (vc_join (mb_phase_vc mb1) (rs_vc (es_roles st1 r))) (mb_phase_slots mb1) (mb_completed_vcs mb1))) else None)
      (if negb (d =? 0) && mbar_visible_to (rs_vc (es_roles st2 (sr r))) (sr r) mb2 && (mb_arrived mb2 + d <=? mb_init_arrivals mb2)
       then Some (mbar_maybe_complete st2 (sm m) (mk_mbar_record (mb_init_arrivals mb2) (mb_init_role mb2) (mb_init_vc mb2)
         (mb_fenced_init mb2) (mb_phase mb2) (mb_arrived mb2 + d) tx2 (mb_issued_tmas mb2) (mb_completed_tmas mb2)
         (vc_join (mb_phase_vc mb2) (rs_vc (es_roles st2 (sr r)))) (mb_phase_slots mb2) (mb_completed_vcs mb2))) else None).
Proof.
  intros phi c1 st1 st2 r m mb1 mb2 d tx2 tx1 H R Mm Mr ->. pose proof (rk_roles _ _ _ _ H r R) as [V _].
  pose proof Mr as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite (visible_eq _ _ _ _ r mb1 mb2 R V Mr), Ph, Ar, Is, Cp, Sl. apply sim_bool; [rewrite A; reflexivity|intros _].
  unfold sim. apply (maybe_complete_rel phi c1 st1 st2 m); [exact H|exact Mm|].
  apply mb_rel_mk; [exact Mr|apply vrel_join; [apply (rk_mono _ _ _ _ H)|exact Vp|exact V]|exact SlS|exact C].
Qed.

Lemma case_expect : forall phi c1 st1 st2 r m t e, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  sim (epoch_step_core st1 (ActMbarExpectTx r m t e)) (epoch_step_core st2 (sh_act (ActMbarExpectTx r m t e))).
Proof.
  intros phi c1 st1 st2 r m t e H R Mm. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  rewrite (rk_th _ _ _ _ H r R). apply (case_arrive_gen phi c1); try assumption. pose proof O as (_ & _ & _ & _ & _ & _ & _ & Tx & _).
  rewrite Tx. reflexivity.
Qed.
Lemma case_arrive : forall phi c1 st1 st2 r m c e, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  sim (epoch_step_core st1 (ActMbarArrive r m c e)) (epoch_step_core st2 (sh_act (ActMbarArrive r m c e))).
Proof.
  intros phi c1 st1 st2 r m c e H R Mm. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  rewrite (rk_th _ _ _ _ H r R). apply (case_arrive_gen phi c1); try assumption. pose proof O as (_ & _ & _ & _ & _ & _ & _ & Tx & _).
  exact Tx.
Qed.
Lemma case_warps : forall phi c1 st1 st2 r m, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  sim (epoch_step_core st1 (ActMbarArriveWarps r m)) (epoch_step_core st2 (sh_act (ActMbarArriveWarps r m))).
Proof.
  intros phi c1 st1 st2 r m H R Mm. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  rewrite (rk_th _ _ _ _ H r R). apply (case_arrive_gen phi c1); try assumption. pose proof O as (_ & _ & _ & _ & _ & _ & _ & Tx & _).
  exact Tx.
Qed.

Lemma case_tmaissue : forall phi c1 st1 st2 r m l, Rk phi c1 st1 st2 -> r < n -> m < NM -> in_S l ->
  sim (epoch_step_core st1 (ActMbarTmaIssue r m l)) (epoch_step_core st2 (sh_act (ActMbarTmaIssue r m l))).
Proof.
  intros phi c1 st1 st2 r m l H R Mm L. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  pose proof (rk_roles _ _ _ _ H r R) as [V _].
  pose proof O as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite (visible_eq _ _ _ _ r mb1 mb2 R V O).
  assert (Ok : forall x, x < NS ->
    slot_writable_by (rs_vc (es_roles st2 (sr r))) (es_slots st2 (ss x)) && slot_reads_fenced st2 (ss x)
      && slot_store_fenced st2 (ss x) =
    slot_writable_by (rs_vc (es_roles st1 r)) (es_slots st1 x) && slot_reads_fenced st1 x && slot_store_fenced st1 x).
  { intros x Hx. rewrite (writable_eq _ _ _ _ r x H R Hx), (reads_fenced_eq phi c1 _ _ x H Hx),
      (store_fenced_eq phi c1 _ _ x H Hx). reflexivity. }
  rewrite (forallb_sls (fun s => slot_writable_by (rs_vc (es_roles st1 r)) (es_slots st1 s) && slot_reads_fenced st1 s
                                 && slot_store_fenced st1 s) _ l L Ok).
  apply sim_bool; [reflexivity|intros _]. apply (sim_some phi c1).
  rewrite Ph, Ar, Tx, Is, Cp, Sl, sls_union. apply (fold_slots phi c1); [|exact L|].
  - apply Rk_upd_mbar; [exact H|exact Mm|]. apply mb_rel_mk; [exact O|exact Vp|apply in_S_union; assumption|exact C].
  - intros a1 a2 x Ha Hx. pose proof (rk_slots _ _ _ _ Ha x Hx) as (W1 & Rd & P & _). apply Rk_upd_slot; [exact Ha|exact Hx|].
    split; [exact W1|split; [exact Rd|split; [reflexivity|]]]. cbn. split; [exact Mm|split; reflexivity].
Qed.

Lemma case_tmacomplete : forall phi c1 st1 st2 m, Rk phi c1 st1 st2 -> m < NM ->
  sim (epoch_step_core st1 (ActMbarTmaComplete m)) (epoch_step_core st2 (sh_act (ActMbarTmaComplete m))).
Proof.
  intros phi c1 st1 st2 m H Mm. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  pose proof O as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite Tx. destruct (mb_pending_tx mb1) as [|tx']; [exact I|]. rewrite Is, Cp.
  apply sim_bool; [reflexivity|intros _]. unfold sim. apply (maybe_complete_rel phi c1 st1 st2 m); [exact H|exact Mm|].
  rewrite Ph, Ar, Sl. apply mb_rel_mk; [exact O|exact Vp|exact SlS|exact C].
Qed.

Lemma case_trywait : forall phi c1 st1 st2 r m q e, Rk phi c1 st1 st2 -> r < n -> m < NM ->
  sim (epoch_step_core st1 (ActMbarTryWait r m q e)) (epoch_step_core st2 (sh_act (ActMbarTryWait r m q e))).
Proof.
  intros phi c1 st1 st2 r m q e H R Mm. cbn [epoch_step_core sh_act]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  pose proof (rk_roles _ _ _ _ H r R) as Hr.
  pose proof O as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite (visible_eq _ _ _ _ r mb1 mb2 R (proj1 Hr) O). destruct (mbar_visible_to _ r mb1); [|exact I].
  rewrite Ph. destruct (Bool.eqb _ q); [exact I|]. destruct (mb_phase mb1) as [|p]; [exact (sim_some _ _ _ _ H)|].
  specialize (C p). destruct (mb_completed_vcs mb1 p), (mb_completed_vcs mb2 p); cbn in C; try contradiction; [|exact I].
  apply (sim_some phi c1). apply Rk_upd_role; [exact H|exact R|]. apply rs_set_vc; [exact Hr|].
  apply vrel_join; [apply (rk_mono _ _ _ _ H)|exact (proj1 Hr)|exact C].
Qed.

(** ** The shift simulation *)
Theorem shift_core : forall phi c1 st1 st2 a, Rk phi c1 st1 st2 -> local_act a ->
  sim (epoch_step_core st1 a) (epoch_step_core st2 (sh_act a)).
Proof.
  intros phi c1 st1 st2 a H La. destruct a; cbn [local_act] in La; try contradiction;
    repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  - apply (case_write phi c1); assumption.
  - apply (case_read phi c1); assumption.
  - apply (case_regread phi c1); assumption.
  - apply (case_regwrite phi c1); assumption.
  - apply (case_cpissue phi c1); assumption.
  - apply (case_cpcommit phi c1); assumption.
  - apply (case_cpwait phi c1); assumption.
  - apply (case_fence phi c1); assumption.
  - apply (case_barsync phi c1); assumption.
  - apply (case_wgfence phi c1); assumption.
  - apply (case_wgissue phi c1); assumption.
  - apply (case_wgcommit phi c1); assumption.
  - apply (case_wgwait phi c1); assumption.
  - apply (case_bulkissue phi c1); assumption.
  - apply (case_bulkcommit phi c1); assumption.
  - apply (case_bulkwait phi c1); assumption.
  - apply (case_mbinit phi c1); assumption.
  - apply (case_fenceinit phi c1); assumption.
  - apply (case_expect phi c1); assumption.
  - apply (case_tmaissue phi c1); assumption.
  - apply (case_tmacomplete phi c1); assumption.
  - apply (case_arrive phi c1); assumption.
  - apply (case_trywait phi c1); assumption.
  - apply (case_warps phi c1); assumption.
Qed.

Theorem shift_step : forall phi c1 st1 st2 a, Rk phi c1 st1 st2 -> local_act a ->
  sim (epoch_step st1 a) (epoch_step st2 (sh_act a)).
Proof.
  intros phi c1 st1 st2 a H La. unfold epoch_step. rewrite (act_wf_shift _ _ _ _ _ H La).
  destruct (act_wf st1 a); [apply (shift_core phi c1); assumption|exact I].
Qed.

(** The outcome kinds agree too ([StepBlocked] exactly when [StepBlocked]). *)
Definition out_sim (o1 o2 : step_outcome) : Prop :=
  match o1, o2 with
  | StepOk a, StepOk b => exists phi' c1', Rk phi' c1' a b
  | StepBlocked, StepBlocked | StepErr, StepErr => True
  | _, _ => False
  end.
Lemma out_of_sim : forall o1 o2, sim o1 o2 ->
  out_sim (match o1 with Some s => StepOk s | None => StepErr end) (match o2 with Some s => StepOk s | None => StepErr end).
Proof. intros [a|] [b|] S; cbn in *; tauto. Qed.
Theorem shift_outcome : forall phi c1 st1 st2 a, Rk phi c1 st1 st2 -> local_act a ->
  out_sim (epoch_step_outcome st1 a) (epoch_step_outcome st2 (sh_act a)).
Proof.
  intros phi c1 st1 st2 a H La. unfold epoch_step_outcome. rewrite (act_wf_shift _ _ _ _ _ H La).
  destruct (act_wf st1 a); cbn [negb]; [|exact I]. pose proof (shift_core _ _ _ _ a H La) as Sc.
  destruct a; cbn [sh_act] in *; try (apply out_of_sim; exact Sc).
  (* try_wait *)
  destruct La as [R Mm]. pose proof (rk_mbars _ _ _ _ H m Mm) as O.
  destruct (es_mbars st1 m) as [mb1|], (es_mbars st2 (sm m)) as [mb2|]; cbn in O; try contradiction; [|exact I].
  pose proof (rk_roles _ _ _ _ H r R) as Hr.
  pose proof O as (A & I1 & I2 & J & F & Ph & Ar & Tx & Is & Cp & Vp & Sl & SlS & C).
  rewrite (visible_eq _ _ _ _ r mb1 mb2 R (proj1 Hr) O). destruct (mbar_visible_to _ r mb1); [|exact I].
  rewrite Ph. destruct (Bool.eqb _ parity); [exact I|]. destruct (mb_phase mb1) as [|p]; [exists phi, c1; exact H|].
  specialize (C p). destruct (mb_completed_vcs mb1 p), (mb_completed_vcs mb2 p); cbn in C; try contradiction; [|exact I].
  exists phi, c1. apply Rk_upd_role; [exact H|exact R|]. apply rs_set_vc; [exact Hr|].
  apply vrel_join; [apply (rk_mono _ _ _ _ H)|exact (proj1 Hr)|exact C].
Qed.
End CTA.
End Shift.
