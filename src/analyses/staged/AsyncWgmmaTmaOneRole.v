(** * The one-role TMA-staged [wgmma] ring: an abstract machine for the epoch monitor (KCert #1697, review 038 S2)

    The S1 kernel (AsyncWgmmaOneRole.v) with its global loads replaced by TMA staging (option S of review 046): two
    staging slots [sa] and [sb] are filled by TMA loads on mbarrier 0, issued by the role's elected thread; the role
    waits on the mbarrier with all its threads, reads the staging slots with generic loads, fences them to the async
    proxy, meets at the barrier, and the elected thread arrives once on the mbarrier (a phase with no copy) and issues
    the next window's loads.

    The monitor state of such a role is the S1 state (the [wgmma] queue, the operand slots, the vote bank) and the
    state of the mbarrier and the two staging slots, which TMA completions change at any point of the schedule.
    [wg2_ok] is the S1 invariant with the staging slots set apart and mbarrier 0 allowed; [wrel] (S1) relates the S1
    part to the abstract [wa]; [mrel] relates the mbarrier and the staging slots to an abstract [mstate]:
    no mbarrier yet, idle (an even phase, nothing in flight), a load with [k] of its two boxes issued (still in its
    even phase, or completed by its TMAs into an odd phase), and ready (the role passed the wait of the odd phase).
    [mrel] is closed under TMA completions ([sim_tma]); [wstep2] is the abstract machine and [wstep2_sim] proves each
    of its steps safe for the monitor, so [wrun2_solo_mbar_ok] gives the [solo_mbar_ok] of
    spec/target/PtxEpochBridge.v (every schedule of the role, wherever the TMA completions fall, is accepted).

    The TMA issue goes through the monitor's write-after-read check (Option A of #1702, [slot_reads_fenced] over
    [es_unfenced]): the abstract machine allows a TMA issue only when no generic read of a staging slot is left
    unfenced ([xu a = false]); a staging read sets the flag, the all-thread [fence.proxy.async] clears it. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncEpochBridge AsyncRingOneRole AsyncWgmmaOneRole.
Import ListNotations.

Section WgTmaOneRole.
Variable n : nat.
Variable vs : slot_id.
Variables sa sb : slot_id.
Hypothesis Hvs : vs < n.
Hypothesis Hsa : sa < n.
Hypothesis Hsb : sb < n.
Hypothesis Hsav : sa <> vs.
Hypothesis Hsbv : sb <> vs.
Hypothesis Hsab : sa <> sb.

Notation rs0 st := (es_roles st 0).
Definition stg (s : slot_id) : bool := Nat.eqb s sa || Nat.eqb s sb.

Lemma stg_sa : stg sa = true.
Proof. unfold stg. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma stg_sb : stg sb = true.
Proof. unfold stg. rewrite Nat.eqb_refl, orb_true_r. reflexivity. Qed.
Lemma stg_vs : stg vs = false.
Proof. unfold stg. apply orb_false_iff. split; apply Nat.eqb_neq; congruence. Qed.
Lemma stg_cases : forall s, stg s = true -> s = sa \/ s = sb.
Proof. intros s H. unfold stg in H. apply orb_true_iff in H as [H|H]; apply Nat.eqb_eq in H; auto. Qed.
Lemma stg_ne : forall s t, stg s = false -> stg t = true -> s <> t.
Proof. intros s t Hs Ht ->. congruence. Qed.

(** ** The invariant of the concrete state *)
Record wg2_ok (st : epoch_state) : Prop := {
  xo_nr : es_n_roles st = 1;
  xo_ns : es_n_slots st = n;
  xo_th : forall r, es_role_threads st r = 128;
  xo_mb : forall m, es_mbars st (S m) = None;
  xo_bar : forall b, es_bars st b = None \/ es_bars st b = Some ([0], 128);
  xo_nv : ~ In vs (wgq (rs0 st));
  xo_nq : forall s, In s (wgq (rs0 st)) -> stg s = false;
  xo_in : forall s, In s (wgq (rs0 st)) -> sl_owner (es_slots st s) = OwnerWgmma [(0, occ (wgq (rs0 st)) s)];
  xo_out : forall s, ~ In s (wgq (rs0 st)) -> s <> vs -> stg s = false -> sl_owner (es_slots st s) = OwnerNone;
  xo_px : forall s, s <> vs -> stg s = false -> sl_writer (es_slots st s) <> None ->
            proxy_generic_ok (sl_proxy (es_slots st s)) = true;
  xo_v : forall fb, sl_owner (es_slots st vs) = OwnerFlag fb ->
           fb_role fb = 0 /\ fb_stamp fb <= length (es_syncs st) /\
           (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st));
  xo_w : forall s r e, stg s = false -> sl_writer (es_slots st s) = Some (r, e) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  xo_r : forall s r e, In (r, e) (sl_readers (es_slots st s)) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  xo_hi : forall s, n <= s -> sl_writer (es_slots st s) = None;
  xo_sw : forall s, stg s = true -> sl_writer (es_slots st s) = None \/ exists e, sl_writer (es_slots st s) = Some (1, e);
  xo_uf : forall x, In x (es_unfenced st) -> fst x = 0
}.

Lemma wg2_ok_init : wg2_ok (wst0 n).
Proof.
  constructor; cbn.
  - reflexivity.
  - reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; left; reflexivity.
  - intros [].
  - intros s [].
  - intros s [].
  - intros s _ _ _. reflexivity.
  - intros s _ _ H. contradiction H. reflexivity.
  - intros fb H. discriminate.
  - intros s r e _ H. discriminate.
  - intros s r e [].
  - intros s _. reflexivity.
  - intros s _. left. reflexivity.
  - intros x [].
Qed.

(** What an action of the S1 part leaves of the mbarrier and the staging slots. *)
Record wfr (st st' : epoch_state) : Prop := {
  fr_mb : forall m, es_mbars st' m = es_mbars st m;
  fr_sa : es_slots st' sa = es_slots st sa;
  fr_sb : es_slots st' sb = es_slots st sb;
  fr_vc : rs_vc (rs0 st) 1 <= rs_vc (rs0 st') 1;
  fr_uf : forall x, In x (es_unfenced st') -> In x (es_unfenced st)
}.

(** *** Facts used by the simulation *)
Lemma wg2_wf : forall st x, wg2_ok st -> act_shape_ok st x = true -> act_wf st x = true.
Proof.
  intros st x H Hs. unfold act_wf, roles_layout_ok. rewrite Hs, andb_true_r.
  rewrite (xo_nr _ H). unfold layout_okb. cbn. rewrite (xo_th _ H 0). reflexivity.
Qed.

Lemma wg2_wgok : forall st, wg2_ok st -> role_wg_okb st 0 = true.
Proof. intros st H. unfold role_wg_okb, role_start, role_threads_sum. cbn. rewrite (xo_th _ H 0). reflexivity. Qed.

Lemma wg2_role0 : forall st, wg2_ok st -> role_ok st 0 = true.
Proof. intros st H. unfold role_ok. rewrite (xo_nr _ H). reflexivity. Qed.

Lemma wg2_slot : forall st s, wg2_ok st -> s < n -> slot_ok st s = true.
Proof. intros st s H Hs. unfold slot_ok. rewrite (xo_ns _ H). apply Nat.ltb_lt. exact Hs. Qed.

Lemma writable_free2 : forall st s, wg2_ok st -> ~ In s (wgq (rs0 st)) -> s <> vs -> stg s = false ->
  slot_writable_by (rs_vc (rs0 st)) (es_slots st s) = true.
Proof.
  intros st s H Hq Hv Hs. unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before.
  rewrite (xo_out _ H s Hq Hv Hs). cbn. apply andb_true_intro. split.
  - destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew; [|reflexivity].
    destruct (xo_w _ H _ _ _ Hs Ew) as [-> He]. apply Nat.leb_le. exact He.
  - apply forallb_forall. intros [r e] Hin. destruct (xo_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He.
Qed.

Lemma visible_written2 : forall st s, wg2_ok st -> stg s = false -> sl_writer (es_slots st s) <> None ->
  slot_has_visible_writer (rs_vc (rs0 st)) (es_slots st s) = true.
Proof.
  intros st s H Hs Hw. unfold slot_has_visible_writer. destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew.
  - destruct (xo_w _ H _ _ _ Hs Ew) as [-> He]. apply Nat.leb_le. exact He.
  - contradiction Hw. reflexivity.
Qed.

Lemma upd_slot_other : forall st s sl t, t <> s -> es_slots (upd_slot st s sl) t = es_slots st t.
Proof. intros st s sl t H. cbn. destruct (Nat.eqb_spec t s); [contradiction|reflexivity]. Qed.

Ltac wf2_rw H := unfold epoch_step;
  match goal with |- context [act_wf ?s ?x] =>
    replace (act_wf s x) with true by (symmetry; apply wg2_wf; [exact H|];
      unfold act_shape_ok; rewrite ?(wg2_role0 _ H), ?(wg2_wgok _ H); cbn [andb];
      repeat first [reflexivity | rewrite (wg2_slot _ _ H) by assumption | apply andb_true_intro; split])
  end.

(** ** The S1 part of the machine *)
(** *** Generic store of an operand slot *)
Lemma sim2_write : forall st a s, wg2_ok st -> wrel n vs st a -> slot_free n vs a s = true -> stg s = false ->
  exists st', epoch_step st (ActGenericWrite 0 s) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (set_av (waw a) s) (clr_av (waf a) s) (wv a)) /\ wfr st st'.
Proof.
  intros st a s H Ha Hf Hst. destruct (slot_free_spec n vs _ _ Hf) as (Hs & Hv & Hq). rewrite <- (wgq_rel n vs _ _ Ha) in Hq.
  pose proof (writable_free2 _ _ H Hq Hv Hst) as Hwr.
  eexists. split.
  { wf2_rw H. cbn [epoch_step_core]. rewrite Hwr. reflexivity. }
  assert (Hr0 : forall st0 sl, rs0 (upd_slot (upd_role st0 0 (set_role_vc (rs0 st0) (vc_inc 0 (rs_vc (rs0 st0))))) s sl) =
                  set_role_vc (rs0 st0) (vc_inc 0 (rs_vc (rs0 st0)))) by reflexivity.
  assert (Hsa' : sa <> s) by (apply not_eq_sym, (stg_ne _ _ Hst stg_sa)).
  assert (Hsb' : sb <> s) by (apply not_eq_sym, (stg_ne _ _ Hst stg_sb)).
  split; [|split].
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs es_unfenced upd_slot upd_role];
      rewrite ?Hr0; cbn [Nat.eqb rs_wgmma_queue rs_wgmma_pending_smem set_role_vc rs_vc].
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + exact (xo_nv _ H).
    + exact (xo_nq _ H).
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; contradiction|exact (xo_in _ H t Ht)].
    + intros t Ht Htv Hts. destruct (Nat.eqb_spec t s); [reflexivity|exact (xo_out _ H t Ht Htv Hts)].
    + intros t Htv Hts Hw. destruct (Nat.eqb_spec t s); [reflexivity|exact (xo_px _ H t Htv Hts Hw)].
    + intros fb Hfb. destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|exact (xo_v _ H fb Hfb)].
    + intros t r e Hts Hw. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s).
      * injection Hw as <- <-. split; [reflexivity|]. cbn. lia.
      * destruct (xo_w _ H _ _ _ Hts Hw) as [-> He]. split; [reflexivity|lia].
    + intros t r e Hr. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s); [destruct Hr|].
      destruct (xo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; lia|exact (xo_hi _ H t Ht)].
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; rewrite Hst in Ht; discriminate|exact (xo_sw _ H t Ht)].
    + exact (xo_uf _ H).
  - constructor; cbn [wq wps wpr wt waw waf wv es_slots upd_slot upd_role es_roles Nat.eqb]; rewrite ?Hr0; cbn [set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ _ _ Ha).
    + exact (wr_ps _ _ _ _ Ha).
    + exact (wr_pr _ _ _ _ Ha).
    + exact (wr_t _ _ _ _ Ha).
    + rewrite length_set_av'. exact (wr_lw _ _ _ _ Ha).
    + rewrite length_clr_av. exact (wr_lf _ _ _ _ Ha).
    + intros t Ht. destruct (Nat.eqb_spec t s); [discriminate|]. apply nth_set_av in Ht as [Ht|[E _]]; [|contradiction].
      exact (wr_w _ _ _ _ Ha t Ht).
    + destruct (nth vs (set_av (waw a) s) false) eqn:E; [|reflexivity].
      apply nth_set_av in E as [E|[E _]]; [rewrite (wr_wv _ _ _ _ Ha) in E; discriminate|exfalso; exact (Hv (eq_sym E))].
    + intros t Ht. apply nth_clr_av in Ht as [Ht Hts]. destruct (wr_f _ _ _ _ Ha t Ht) as [Hw Hp].
      split; [apply nth_set_av; left; exact Hw|]. destruct (Nat.eqb_spec t s); [contradiction|exact Hp].
    + apply (vrel_frame vs st); [cbn; destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|reflexivity]|reflexivity|exact (wr_v _ _ _ _ Ha)].
  - constructor; cbn [es_mbars es_slots es_unfenced upd_slot upd_role es_roles Nat.eqb set_role_vc rs_vc].
    + reflexivity.
    + apply upd_slot_other. exact Hsa'.
    + apply upd_slot_other. exact Hsb'.
    + unfold vc_inc. cbn. lia.
    + auto.
Qed.

(** *** Actions that change only the role's queues *)
Lemma wg2_role : forall st rs', wg2_ok st -> wgq rs' = wgq (rs0 st) -> rs_vc rs' = rs_vc (rs0 st) ->
  wg2_ok (upd_role st 0 rs') /\ wfr st (upd_role st 0 rs').
Proof.
  intros st rs' H Hg Hv. split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs es_unfenced upd_role Nat.eqb];
      rewrite ?Hg, ?Hv.
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + exact (xo_nv _ H).
    + exact (xo_nq _ H).
    + exact (xo_in _ H).
    + exact (xo_out _ H).
    + exact (xo_px _ H).
    + exact (xo_v _ H).
    + exact (xo_w _ H).
    + exact (xo_r _ H).
    + exact (xo_hi _ H).
    + exact (xo_sw _ H).
    + exact (xo_uf _ H).
  - constructor; cbn [es_mbars es_slots es_unfenced upd_role es_roles Nat.eqb]; rewrite ?Hv; auto.
Qed.

Ltac role_frame H tac :=
  match goal with |- context [wg2_ok (upd_role ?s 0 ?r)] =>
    assert (W : wg2_ok (upd_role s 0 r) /\ wfr s (upd_role s 0 r)) by (apply wg2_role; [exact H|tac|reflexivity]);
    destruct W as [H1 F1]
  end.

Lemma sim2_wgfence : forall st a, wg2_ok st -> wrel n vs st a ->
  exists st', epoch_step st (ActWgmmaFence 0) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) [] (waw a) (waf a) (wv a)) /\ wfr st st'.
Proof.
  intros st a H Ha. eexists. split; [wf2_rw H; reflexivity|].
  role_frame H reflexivity. split; [exact H1|split; [|exact F1]].
  constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
    cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
  + exact (wr_q _ _ _ _ Ha).
  + exact (wr_ps _ _ _ _ Ha).
  + exact (wr_pr _ _ _ _ Ha).
  + reflexivity.
  + exact (wr_lw _ _ _ _ Ha).
  + exact (wr_lf _ _ _ _ Ha).
  + exact (wr_w _ _ _ _ Ha).
  + exact (wr_wv _ _ _ _ Ha).
  + exact (wr_f _ _ _ _ Ha).
  + exact (vrel_frame vs st _ _ eq_refl eq_refl (wr_v _ _ _ _ Ha)).
Qed.

Lemma sim2_commit : forall st a, wg2_ok st -> wrel n vs st a ->
  exists st', epoch_step st (ActWgmmaCommit 0) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a ++ [mk_wgmma_group (wps a) (wpr a)]) [] [] (wt a) (waw a) (waf a) (wv a)) /\ wfr st st'.
Proof.
  intros st a H Ha. eexists. split; [wf2_rw H; reflexivity|].
  role_frame H ltac:(unfold wgq; cbn; rewrite map_app, concat_app; cbn; rewrite !app_nil_r; reflexivity).
  split; [exact H1|split; [|exact F1]].
  constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
    cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
  + rewrite (wr_q _ _ _ _ Ha), (wr_ps _ _ _ _ Ha), (wr_pr _ _ _ _ Ha). reflexivity.
  + reflexivity.
  + reflexivity.
  + exact (wr_t _ _ _ _ Ha).
  + exact (wr_lw _ _ _ _ Ha).
  + exact (wr_lf _ _ _ _ Ha).
  + exact (wr_w _ _ _ _ Ha).
  + exact (wr_wv _ _ _ _ Ha).
  + exact (wr_f _ _ _ _ Ha).
  + exact (vrel_frame vs st _ _ eq_refl eq_refl (wr_v _ _ _ _ Ha)).
Qed.

Lemma wfr_refl : forall st, wfr st st.
Proof. intros st. constructor; auto. Qed.

Lemma sim2_sread : forall st a r, wg2_ok st -> wrel n vs st a -> nat_in_list r (wregs a) = false ->
  exists st', epoch_step st (ActScalarRegRead 0 r) = Some st' /\ wg2_ok st' /\ wrel n vs st' a /\ wfr st st'.
Proof.
  intros st a r H Ha Hr. exists st. split; [|split; [assumption|split; [assumption|apply wfr_refl]]].
  wf2_rw H. cbn [epoch_step_core]. rewrite (reg_rel n vs _ _ _ Ha), Hr. reflexivity.
Qed.

Lemma sim2_swrite : forall st a r, wg2_ok st -> wrel n vs st a -> nat_in_list r (wregs a) = false ->
  exists st', epoch_step st (ActScalarRegWrite 0 r) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (nat_list_add r (wt a)) (waw a) (waf a) (wv a)) /\ wfr st st'.
Proof.
  intros st a r H Ha Hr. eexists. split.
  { wf2_rw H. cbn [epoch_step_core]. rewrite (reg_rel n vs _ _ _ Ha), Hr. reflexivity. }
  role_frame H reflexivity. split; [exact H1|split; [|exact F1]].
  constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
    cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
  + exact (wr_q _ _ _ _ Ha).
  + exact (wr_ps _ _ _ _ Ha).
  + exact (wr_pr _ _ _ _ Ha).
  + rewrite (wr_t _ _ _ _ Ha). reflexivity.
  + exact (wr_lw _ _ _ _ Ha).
  + exact (wr_lf _ _ _ _ Ha).
  + exact (wr_w _ _ _ _ Ha).
  + exact (wr_wv _ _ _ _ Ha).
  + exact (wr_f _ _ _ _ Ha).
  + exact (vrel_frame vs st _ _ eq_refl eq_refl (wr_v _ _ _ _ Ha)).
Qed.

(** *** The all-thread proxy fence: it clears the role's unfenced reads *)
Lemma fence_F_stg : forall st vc s, wg2_ok st -> stg s = true -> fence_F vc s (es_slots st s) = None.
Proof.
  intros st vc s H Hs. unfold fence_F. destruct (sl_proxy (es_slots st s)); try reflexivity.
  destruct (xo_sw _ H s Hs) as [E|[e E]]; rewrite E; reflexivity.
Qed.

Lemma clear_all0 : forall l, (forall x, In x l -> fst x = 0) -> unfenced_clear 0 l = [].
Proof.
  induction l as [|[r s] l IH]; intros U; [reflexivity|].
  assert (E : r = 0) by exact (U (r, s) (or_introl eq_refl)). subst r.
  unfold unfenced_clear in *. cbn. apply IH. intros x Hx. apply U. right. exact Hx.
Qed.

Lemma sim2_fence : forall st a, wg2_ok st -> wrel n vs st a -> (forall t, nth t (waw a) false = true -> stg t = false) ->
  exists st', epoch_step st (ActFenceProxyAsync 0 false) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waw a) (wv a)) /\ wfr st st' /\
              es_unfenced st' = [].
Proof.
  intros st a H Ha Hw0.
  eexists. split; [wf2_rw H; cbn [epoch_step_core]; reflexivity|].
  rewrite fence_fold_eq.
  set (vc := rs_vc (rs0 st)).
  pose proof (upd_fold (fence_F vc) (seq 0 (es_n_slots st)) st (seq_NoDup _ _)) as (Hs & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _).
  set (st1 := fold_left (upd_f (fence_F vc)) (seq 0 (es_n_slots st)) st) in *.
  assert (Hsl : forall t, es_slots st1 t = match fence_F vc t (es_slots st t) with Some sl => sl | None => es_slots st t end).
  { intros t. rewrite Hs. destruct (nat_in_list t (seq 0 (es_n_slots st))) eqn:E; [reflexivity|].
    destruct (Nat.lt_ge_cases t n) as [L|L].
    - exfalso. apply nat_in_list_false in E. apply E. apply in_seq. rewrite (xo_ns _ H). lia.
    - unfold fence_F. rewrite (xo_hi _ H t L). destruct (sl_proxy (es_slots st t)); reflexivity. }
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_readers (es_slots st1 t) = sl_readers (es_slots st t) /\
                          sl_owner (es_slots st1 t) = sl_owner (es_slots st t)).
  { intros t. rewrite Hsl. destruct (fence_F vc t (es_slots st t)) as [sl|] eqn:E; [|auto].
    destruct (fence_F_frame _ _ _ _ E) as (A & B & C & _). auto. }
  assert (Hst : forall t, stg t = true -> es_slots st1 t = es_slots st t).
  { intros t Ht. rewrite Hsl, (fence_F_stg _ _ _ H Ht). reflexivity. }
  assert (Hvs1 : es_slots st1 vs = es_slots st vs).
  { rewrite Hsl. unfold fence_F. destruct (wv a) as [[[g sy] rd]|] eqn:Ev; pose proof (wr_v _ _ _ _ Ha) as Hv; rewrite Ev in Hv; cbn in Hv.
    - destruct Hv as (fb & _ & _ & Hw & _). rewrite Hw. destruct (sl_proxy (es_slots st vs)); reflexivity.
    - destruct Hv as (_ & Hw & _). rewrite Hw. destruct (sl_proxy (es_slots st vs)); reflexivity. }
  cbn [set_unfenced es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs es_unfenced].
  assert (Hr1 : rs0 st1 = rs0 st) by (rewrite F4; reflexivity).
  assert (Huf : unfenced_clear 0 (es_unfenced st) = []).
  { apply clear_all0. exact (xo_uf _ H). }
  split; [|split; [|split]].
  - constructor; unfold set_unfenced; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs es_unfenced];
      rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7.
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + exact (xo_nv _ H).
    + exact (xo_nq _ H).
    + intros t Ht. rewrite (proj2 (proj2 (Hfr t))). exact (xo_in _ H t Ht).
    + intros t Ht Htv Hts. rewrite (proj2 (proj2 (Hfr t))). exact (xo_out _ H t Ht Htv Hts).
    + intros t Htv Hts Hw. rewrite Hsl in Hw |- *. destruct (fence_F vc t (es_slots st t)) as [sl|] eqn:E.
      * destruct (fence_F_frame _ _ _ _ E) as (_ & _ & _ & ->). reflexivity.
      * exact (xo_px _ H t Htv Hts Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (xo_v _ H fb Hfb).
    + intros t r e Hts Hw. rewrite (proj1 (Hfr t)) in Hw. exact (xo_w _ H _ _ _ Hts Hw).
    + intros t r e Hr. rewrite (proj1 (proj2 (Hfr t))) in Hr. exact (xo_r _ H _ _ _ Hr).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_hi _ H t Ht).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_sw _ H t Ht).
    + rewrite Huf. intros x [].
  - constructor; unfold set_unfenced; cbn [es_slots es_roles es_syncs wq wps wpr wt waw waf wv]; rewrite ?Hr1.
    + exact (wr_q _ _ _ _ Ha).
    + exact (wr_ps _ _ _ _ Ha).
    + exact (wr_pr _ _ _ _ Ha).
    + exact (wr_t _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ _ _ Ha t Ht).
    + exact (wr_wv _ _ _ _ Ha).
    + intros t Ht. split; [exact Ht|]. pose proof (wr_w _ _ _ _ Ha t Ht) as Hw. pose proof (Hw0 t Ht) as Hts.
      assert (Htv : t <> vs) by (intros ->; rewrite (wr_wv _ _ _ _ Ha) in Ht; discriminate).
      pose proof (xo_px _ H t Htv Hts Hw) as Hp.
      rewrite Hsl. unfold fence_F. destruct (sl_writer (es_slots st t)) as [[wr we]|] eqn:Ew; [|contradiction Hw; reflexivity].
      destruct (xo_w _ H _ _ _ Hts Ew) as [-> He].
      destruct (sl_proxy (es_slots st t)) eqn:Ep; try discriminate.
      * replace (Nat.eqb 0 0 && vc_happens_after vc 0 we) with true by (symmetry; apply Nat.leb_le; exact He). reflexivity.
      * rewrite Ep. reflexivity.
    + apply (vrel_frame vs st); [exact Hvs1|exact F7|exact (wr_v _ _ _ _ Ha)].
  - constructor; unfold set_unfenced; cbn [es_mbars es_slots es_unfenced es_roles]; rewrite ?Hr1, ?F5.
    + reflexivity.
    + exact (Hst sa stg_sa).
    + exact (Hst sb stg_sb).
    + lia.
    + rewrite Huf. intros x [].
  - unfold set_unfenced. cbn. exact Huf.
Qed.

(** *** Barrier *)
Lemma sim2_bar : forall st a, wg2_ok st -> wrel n vs st a ->
  exists st', epoch_step st (ActBarSync 0 [0] 128) = Some st' /\ wg2_ok st' /\
    wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a)
                (match wv a with Some (g, _, _) => Some (g, true, false) | None => None end)) /\ wfr st st'.
Proof.
  intros st a H Ha.
  assert (Hwf : act_wf st (ActBarSync 0 [0] 128) = true).
  { apply wg2_wf; [exact H|]. unfold act_shape_ok, role_ok, role_threads_sum. cbn.
    rewrite (xo_nr _ H), (xo_th _ H 0). reflexivity. }
  assert (Hb : bar_ok st 0 [0] 128 = true).
  { destruct (xo_bar _ H 0) as [E|E]; [apply bar_ok_fresh|apply bar_ok_bound_same]; exact E. }
  eexists. split.
  { unfold epoch_step. rewrite Hwf. cbn [epoch_step_core]. rewrite Hb. reflexivity. }
  assert (Hbb : forall b, es_bars (bar_bind st 0 [0] 128) b = None \/ es_bars (bar_bind st 0 [0] 128) b = Some ([0], 128)).
  { intros b. rewrite bar_bind_bars. destruct (Nat.eqb b 0) eqn:E; [|exact (xo_bar _ H b)].
    apply Nat.eqb_eq in E; subst. destruct (xo_bar _ H 0) as [E|E]; rewrite E; right; reflexivity. }
  assert (Hsl : es_slots (bar_bind st 0 [0] 128) = es_slots st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hro : es_roles (bar_bind st 0 [0] 128) = es_roles st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hsy : es_syncs (bar_bind st 0 [0] 128) = es_syncs st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Huf : es_unfenced (bar_bind st 0 [0] 128) = es_unfenced st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hfr : es_n_roles (bar_bind st 0 [0] 128) = es_n_roles st /\ es_n_slots (bar_bind st 0 [0] 128) = es_n_slots st /\
                es_role_threads (bar_bind st 0 [0] 128) = es_role_threads st /\ es_mbars (bar_bind st 0 [0] 128) = es_mbars st)
    by (unfold bar_bind; destruct (es_bars st 0); repeat split).
  destruct Hfr as (F1 & F2 & F3 & F4).
  set (sb' := bar_bind st 0 [0] 128) in *. clearbody sb'.
  cbn [bar_sync_apply fold_left log_sync upd_role es_roles es_slots es_n_roles es_n_slots es_role_threads es_mbars es_bars es_syncs es_unfenced Nat.eqb].
  rewrite Hro; rewrite ?Hsy, ?Huf.
  split; [|split].
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn.
    + rewrite F1. exact (xo_nr _ H).
    + rewrite F2. exact (xo_ns _ H).
    + rewrite F3. exact (xo_th _ H).
    + rewrite F4. exact (xo_mb _ H).
    + exact Hbb.
    + exact (xo_nv _ H).
    + exact (xo_nq _ H).
    + rewrite Hsl. exact (xo_in _ H).
    + rewrite Hsl. exact (xo_out _ H).
    + rewrite Hsl. exact (xo_px _ H).
    + rewrite Hsl, ?Hsy. intros fb Hfb. destruct (xo_v _ H fb Hfb) as (A & B & C). split; [exact A|]. split; [lia|].
      intros rr k Hin. destruct (C rr k Hin). split; [assumption|lia].
    + rewrite Hsl. intros t r e Hts Hw. destruct (xo_w _ H _ _ _ Hts Hw) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + rewrite Hsl. intros t r e Hr. destruct (xo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + rewrite Hsl. exact (xo_hi _ H).
    + rewrite Hsl. exact (xo_sw _ H).
    + rewrite Huf. exact (xo_uf _ H).
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn [es_slots es_roles es_syncs wq wps wpr wt waw waf wv Nat.eqb];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs]; rewrite ?Hsl.
    + exact (wr_q _ _ _ _ Ha).
    + exact (wr_ps _ _ _ _ Ha).
    + exact (wr_pr _ _ _ _ Ha).
    + exact (wr_t _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + exact (wr_lf _ _ _ _ Ha).
    + exact (wr_w _ _ _ _ Ha).
    + exact (wr_wv _ _ _ _ Ha).
    + exact (wr_f _ _ _ _ Ha).
    + pose proof (wr_v _ _ _ _ Ha) as Hv. destruct (wv a) as [[[g sy] rd]|]; cbn in Hv |- *; rewrite ?Hsl; [|exact Hv].
      destruct Hv as (fb & Ho & Hg & Hw & Hr & _ & _). exists fb.
      destruct (xo_v _ H fb Ho) as (_ & Hst & Hrd).
      repeat split; try assumption.
      * intros _. apply synced_head. rewrite Hsy. exact Hst.
      * intros _ rr k Hin. apply synced_head. rewrite Hsy. exact (proj2 (Hrd rr k Hin)).
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn; rewrite ?Hsl, ?F4, ?Huf; try solve [auto];
      unfold vc_join, vc_empty, vc_inc; cbn; lia.
Qed.

(** *** [wgmma.mma_async] issue *)
Lemma wg2_owner_ok : forall st s, wg2_ok st -> s <> vs -> stg s = false -> slot_owner_allows_wgmma (sl_owner (es_slots st s)) = true.
Proof.
  intros st s H Hv Hs. destruct (in_dec Nat.eq_dec s (wgq (rs0 st))) as [I|I].
  - rewrite (xo_in _ H s I). reflexivity.
  - rewrite (xo_out _ H s I Hv Hs). reflexivity.
Qed.

Lemma sim2_issue : forall st a smem regs, wg2_ok st -> wrel n vs st a -> forallb (fun s => negb (stg s)) smem = true ->
  forallb (fun s => slot_iss n vs s && nth s (waw a) false && nth s (waf a) false) smem && nodupb smem &&
  forallb (fun r => negb (nat_in_list r (wt a))) regs = true ->
  exists st', epoch_step st (ActWgmmaIssue 0 smem regs) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (smem ++ wps a) (regs ++ wpr a) (wt a) (waw a) (waf a) (wv a)) /\ wfr st st'.
Proof.
  intros st a smem regs H Ha Hng Hc. apply andb_prop in Hc as [Hc Hr]. apply andb_prop in Hc as [Hs Hnd].
  apply nodupb_NoDup' in Hnd.
  assert (Hsm : forall s, In s smem -> s < n /\ s <> vs /\ stg s = false /\ sl_writer (es_slots st s) <> None /\ sl_proxy (es_slots st s) = VisBoth).
  { intros s Hin. pose proof (proj1 (forallb_forall _ _) Hs s Hin) as E. cbn beta in E.
    apply andb_prop in E as [E Hf]. apply andb_prop in E as [Hi Hw]. unfold slot_iss in Hi.
    apply andb_prop in Hi as [Hi1 Hi2].
    split; [apply Nat.ltb_lt; exact Hi1|]. split.
    - intros E. subst. rewrite Nat.eqb_refl in Hi2. discriminate.
    - split; [apply negb_true_iff; exact (proj1 (forallb_forall _ _) Hng s Hin)|].
      split; [exact (wr_w _ _ _ _ Ha s Hw)|exact (proj2 (wr_f _ _ _ _ Ha s Hf))]. }
  set (rs := rs0 st).
  set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs)
                (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
  exists (fold_left (upd_f issue_F) smem (upd_role st 0 rs')). split.
  { unfold epoch_step.
    replace (act_wf st (ActWgmmaIssue 0 smem regs)) with true.
    2:{ symmetry. apply wg2_wf; [exact H|]. unfold act_shape_ok. rewrite (wg2_role0 _ H), (wg2_wgok _ H). cbn [andb].
        apply forallb_forall. intros s Hin. apply wg2_slot; [exact H|]. exact (proj1 (Hsm s Hin)). }
    cbn [epoch_step_core].
    match goal with |- context [if ?c then _ else _] => replace c with true end.
    - reflexivity.
    - symmetry. apply andb_true_intro. split.
      + rewrite (wr_t _ _ _ _ Ha). exact Hr.
      + apply forallb_forall. intros s Hin. destruct (Hsm s Hin) as (_ & Hv & Hst & Hw & Hp).
        rewrite Hp, (wg2_owner_ok _ _ H Hv Hst), (visible_written2 _ _ H Hst Hw). reflexivity. }
  pose proof (upd_fold issue_F smem (upd_role st 0 rs') Hnd) as (Hsl & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _).
  set (st1 := fold_left (upd_f issue_F) smem (upd_role st 0 rs')) in *.
  cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_slots es_unfenced upd_role] in F1, F2, F3, F4, F5, F6, F7, F8, Hsl.
  assert (Hr1 : rs0 st1 = rs') by (rewrite F4; reflexivity).
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_readers (es_slots st1 t) = sl_readers (es_slots st t) /\
                          sl_proxy (es_slots st1 t) = sl_proxy (es_slots st t) /\
                          sl_owner (es_slots st1 t) = if nat_in_list t smem then add_wgmma_owner 0 (sl_owner (es_slots st t)) else sl_owner (es_slots st t)).
  { intros t. rewrite Hsl. destruct (nat_in_list t smem); cbn; auto. }
  assert (Hnot : forall t, (t = vs \/ stg t = true) -> es_slots st1 t = es_slots st t).
  { intros t Ht. rewrite Hsl. destruct (nat_in_list t smem) eqn:E; [|reflexivity].
    apply nat_in_list_true_iff in E. exfalso. destruct (Hsm t E) as (_ & Hv & Hst & _).
    destruct Ht as [Ht|Ht]; [exact (Hv Ht)|congruence]. }
  assert (Hvs1 : es_slots st1 vs = es_slots st vs) by (apply Hnot; left; reflexivity).
  assert (Hg : wgq rs' = concat (map wg_smem_slots (rs_wgmma_queue rs)) ++ smem ++ rs_wgmma_pending_smem rs) by reflexivity.
  assert (Hin' : forall s, In s (wgq rs') <-> In s smem \/ In s (wgq rs)).
  { intros s. rewrite Hg. unfold wgq. rewrite !in_app_iff. tauto. }
  assert (Hocc : forall t, occ (wgq rs') t = occ smem t + occ (wgq rs) t).
  { intros t. rewrite Hg. unfold wgq. rewrite !occ_app. lia. }
  split; [|split].
  - constructor; rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7, ?F8.
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + intros E. apply Hin' in E as [E|E]; [exact (proj1 (proj2 (Hsm vs E)) eq_refl)|exact (xo_nv _ H E)].
    + intros s E. apply Hin' in E as [E|E]; [exact (proj1 (proj2 (proj2 (Hsm s E))))|exact (xo_nq _ H s E)].
    + intros s Hs1. rewrite (proj2 (proj2 (proj2 (Hfr s)))), Hocc. destruct (nat_in_list s smem) eqn:E.
      * apply nat_in_list_true_iff in E. rewrite (occ_nodup _ _ Hnd E). destruct (Hsm s E) as (_ & Hv & Hst & _).
        destruct (in_dec Nat.eq_dec s (wgq rs)) as [I|I].
        -- rewrite (xo_in _ H s I). cbn. reflexivity.
        -- rewrite (xo_out _ H s I Hv Hst), (occ_not_in _ _ I). reflexivity.
      * apply nat_in_list_false in E. rewrite (occ_not_in _ _ E). apply Hin' in Hs1 as [Hs1|Hs1]; [contradiction|exact (xo_in _ H s Hs1)].
    + intros s Hs1 Hv Hst. rewrite (proj2 (proj2 (proj2 (Hfr s)))). destruct (nat_in_list s smem) eqn:E.
      * apply nat_in_list_true_iff in E. exfalso. apply Hs1, Hin'. left. exact E.
      * apply (xo_out _ H s); [|exact Hv|exact Hst]. intros Hq. apply Hs1, Hin'. right. exact Hq.
    + intros s Hv Hst Hw. rewrite (proj1 (proj2 (proj2 (Hfr s)))). rewrite (proj1 (Hfr s)) in Hw. exact (xo_px _ H s Hv Hst Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (xo_v _ H fb Hfb).
    + intros t r e Hst Hw. rewrite (proj1 (Hfr t)) in Hw. exact (xo_w _ H _ _ _ Hst Hw).
    + intros t r e Hrd. rewrite (proj1 (proj2 (Hfr t))) in Hrd. exact (xo_r _ H _ _ _ Hrd).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_hi _ H t Ht).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_sw _ H t Ht).
    + exact (xo_uf _ H).
  - constructor; rewrite ?Hr1; cbn [rs' wq wps wpr wt waw waf wv rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ _ _ Ha).
    + unfold rs. rewrite (wr_ps _ _ _ _ Ha). reflexivity.
    + unfold rs. rewrite (wr_pr _ _ _ _ Ha). reflexivity.
    + exact (wr_t _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + exact (wr_lf _ _ _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ _ _ Ha t Ht).
    + exact (wr_wv _ _ _ _ Ha).
    + intros t Ht. rewrite (proj1 (proj2 (proj2 (Hfr t)))). exact (wr_f _ _ _ _ Ha t Ht).
    + exact (vrel_frame vs st _ _ Hvs1 F7 (wr_v _ _ _ _ Ha)).
  - constructor; rewrite ?Hr1, ?F5, ?F8; auto.
    + apply Hnot. right. exact stg_sa.
    + apply Hnot. right. exact stg_sb.
Qed.

(** *** [wgmma.wait_group] *)
Lemma fold_upd_unfenced : forall F l st, es_unfenced (fold_left (upd_f F) l st) = es_unfenced st.
Proof.
  intros F l. induction l as [|x l IH]; intros st; [reflexivity|]. cbn [fold_left]. rewrite IH.
  unfold upd_f. destruct (F x (es_slots st x)); reflexivity.
Qed.

Lemma sim2_wait : forall st a k, wg2_ok st -> wrel n vs st a ->
  exists st', epoch_step st (ActWgmmaWait 0 k) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (skipn (length (wq a) - k) (wq a)) (wps a) (wpr a) (wt a) (waw a) (waf a) (wv a)) /\ wfr st st'.
Proof.
  intros st a k H Ha.
  set (rs := rs0 st).
  set (q := rs_wgmma_queue rs).
  set (m := length q - k).
  set (R := concat (map wg_smem_slots (firstn m q))).
  set (vc' := vc_inc 0 (rs_vc rs)).
  set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs) (skipn m q) (rs_wgmma_pending_smem rs)
                (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
  assert (Hsplit : wgq rs = R ++ wgq rs').
  { unfold wgq, R. cbn [rs' rs_wgmma_queue rs_wgmma_pending_smem]. fold q.
    rewrite app_assoc, <- concat_app, <- map_app, firstn_skipn. reflexivity. }
  exists (fold_left (upd_f (fun s sl => Some (wait_G (vc' 0) s sl))) R (upd_role st 0 rs')). split.
  { wf2_rw H. cbn [epoch_step_core]. reflexivity. }
  pose proof (upd_fold_dup (wait_G (vc' 0)) R (upd_role st 0 rs')) as (Hsl & F1 & F2 & F3 & F4 & F5 & F6 & F7).
  pose proof (fold_upd_unfenced (fun s sl => Some (wait_G (vc' 0) s sl)) R (upd_role st 0 rs')) as F8.
  set (st1 := fold_left (upd_f (fun s sl => Some (wait_G (vc' 0) s sl))) R (upd_role st 0 rs')) in *.
  cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_slots es_unfenced upd_role] in F1, F2, F3, F4, F5, F6, F7, F8, Hsl.
  assert (Hr1 : rs0 st1 = rs') by (rewrite F4; reflexivity).
  assert (HR : forall s, In s R -> In s (wgq rs)) by (intros s Hs; rewrite Hsplit; apply in_or_app; left; exact Hs).
  assert (Hocc : forall t, occ (wgq rs) t = occ R t + occ (wgq rs') t) by (intros t; rewrite Hsplit; apply occ_app).
  assert (Hnot : forall t, (t = vs \/ stg t = true) -> es_slots st1 t = es_slots st t).
  { intros t Ht. rewrite Hsl. rewrite (occ_not_in R t); [reflexivity|]. intros E. pose proof (HR _ E) as E'.
    destruct Ht as [->|Ht]; [exact (xo_nv _ H E')|rewrite (xo_nq _ H _ E') in Ht; discriminate]. }
  assert (Hvs1 : es_slots st1 vs = es_slots st vs) by (apply Hnot; left; reflexivity).
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_proxy (es_slots st1 t) = sl_proxy (es_slots st t)).
  { intros t. rewrite Hsl. destruct (iter_wait (occ R t) (vc' 0) t (es_slots st t)) as (A & B & _). auto. }
  assert (Ho : forall t, sl_owner (es_slots st1 t) = Nat.iter (occ R t) (release_wgmma_owner 0) (sl_owner (es_slots st t))).
  { intros t. rewrite Hsl. exact (proj1 (proj2 (proj2 (iter_wait _ _ _ _)))). }
  assert (Hrd : forall t, sl_readers (es_slots st1 t) = Nat.iter (occ R t) (epoch_pair_add 0 (vc' 0)) (sl_readers (es_slots st t))).
  { intros t. rewrite Hsl. exact (proj2 (proj2 (proj2 (iter_wait _ _ _ _)))). }
  assert (Hvc : rs_vc rs' 0 = S (rs_vc rs 0)) by (cbn [rs' rs_vc]; unfold vc', vc_inc; cbn; lia).
  split; [|split].
  - constructor; rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7, ?F8.
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + intros E. apply (xo_nv _ H). fold rs. rewrite Hsplit. apply in_or_app. right. exact E.
    + intros s E. apply (xo_nq _ H). fold rs. rewrite Hsplit. apply in_or_app. right. exact E.
    + intros s Hs1. rewrite Ho.
      assert (I : In s (wgq rs)) by (rewrite Hsplit; apply in_or_app; right; exact Hs1).
      rewrite (xo_in _ H s I). fold rs. rewrite (Hocc s). pose proof (occ_pos _ _ Hs1).
      rewrite (iter_release n vs) by lia. replace (Nat.eqb (occ R s) (occ R s + occ (wgq rs') s)) with false by (symmetry; apply Nat.eqb_neq; lia).
      do 3 f_equal. lia.
    + intros s Hs1 Hv Hst. rewrite Ho. destruct (in_dec Nat.eq_dec s R) as [I|I].
      * rewrite (xo_in _ H s (HR s I)). fold rs. rewrite (Hocc s), (occ_not_in _ _ Hs1), Nat.add_0_r.
        pose proof (occ_pos _ _ I). rewrite (iter_release n vs) by lia. rewrite Nat.eqb_refl. reflexivity.
      * rewrite (occ_not_in _ _ I). cbn. apply (xo_out _ H s); [|exact Hv|exact Hst]. fold rs. rewrite Hsplit.
        intros Hq. apply in_app_or in Hq as [Hq|Hq]; contradiction.
    + intros s Hv Hst Hw. rewrite (proj2 (Hfr s)). rewrite (proj1 (Hfr s)) in Hw. exact (xo_px _ H s Hv Hst Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (xo_v _ H fb Hfb).
    + intros t r e Hst Hw. rewrite (proj1 (Hfr t)) in Hw. rewrite Hvc. destruct (xo_w _ H _ _ _ Hst Hw) as [-> He]. fold rs in He. split; [reflexivity|lia].
    + intros t r e Hr. rewrite Hvc. rewrite Hrd in Hr. revert r e Hr. apply iter_pair_bound.
      * intros x y Hin. destruct (xo_r _ H _ _ _ Hin) as [-> He]. fold rs in He. split; [reflexivity|lia].
      * unfold vc', vc_inc. rewrite Nat.eqb_refl. lia.
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_hi _ H t Ht).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (xo_sw _ H t Ht).
    + exact (xo_uf _ H).
  - constructor; rewrite ?Hr1; cbn [rs' wq wps wpr wt waw waf wv rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + unfold m, q, rs. rewrite (wr_q _ _ _ _ Ha). reflexivity.
    + exact (wr_ps _ _ _ _ Ha).
    + exact (wr_pr _ _ _ _ Ha).
    + exact (wr_t _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + exact (wr_lf _ _ _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ _ _ Ha t Ht).
    + exact (wr_wv _ _ _ _ Ha).
    + intros t Ht. rewrite (proj2 (Hfr t)). exact (wr_f _ _ _ _ Ha t Ht).
    + exact (vrel_frame vs st _ _ Hvs1 F7 (wr_v _ _ _ _ Ha)).
  - constructor; rewrite ?Hr1, ?F5, ?F8;
      solve [auto | apply Hnot; right; first [exact stg_sa|exact stg_sb] | cbn [rs' rs_vc]; unfold vc', vc_inc; cbn; lia].
Qed.

(** *** Vote bank *)
Lemma sim2_vflag : forall st a fb v', wg2_ok st -> wrel n vs st a ->
  fb_role fb = 0 -> fb_stamp fb <= length (es_syncs st) ->
  (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st)) ->
  vrel vs (upd_slot st vs (flag_slot fb)) v' ->
  wg2_ok (upd_slot st vs (flag_slot fb)) /\ wrel n vs (upd_slot st vs (flag_slot fb)) (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) v') /\
  wfr st (upd_slot st vs (flag_slot fb)).
Proof.
  intros st a fb v' H Ha Hr Hs Hrd Hv. split; [|split].
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs es_unfenced upd_slot].
    + exact (xo_nr _ H).
    + exact (xo_ns _ H).
    + exact (xo_th _ H).
    + exact (xo_mb _ H).
    + exact (xo_bar _ H).
    + exact (xo_nv _ H).
    + exact (xo_nq _ H).
    + intros t Ht. destruct (Nat.eqb_spec t vs); [subst; exfalso; exact (xo_nv _ H Ht)|exact (xo_in _ H t Ht)].
    + intros t Ht Htv Hst. destruct (Nat.eqb_spec t vs); [contradiction|exact (xo_out _ H t Ht Htv Hst)].
    + intros t Htv Hst Hw. destruct (Nat.eqb_spec t vs); [contradiction|exact (xo_px _ H t Htv Hst Hw)].
    + intros fb' Hfb. rewrite Nat.eqb_refl in Hfb. cbn in Hfb. injection Hfb as <-. auto.
    + intros t r e Hst Hw. destruct (Nat.eqb_spec t vs); [discriminate|exact (xo_w _ H _ _ _ Hst Hw)].
    + intros t r e Hrd'. destruct (Nat.eqb_spec t vs); [destruct Hrd'|exact (xo_r _ H _ _ _ Hrd')].
    + intros t Ht. destruct (Nat.eqb_spec t vs); [reflexivity|exact (xo_hi _ H t Ht)].
    + intros t Ht. destruct (Nat.eqb_spec t vs); [left; reflexivity|exact (xo_sw _ H t Ht)].
    + exact (xo_uf _ H).
  - constructor; cbn [es_slots es_roles upd_slot wq wps wpr wt waw waf wv].
    + exact (wr_q _ _ _ _ Ha).
    + exact (wr_ps _ _ _ _ Ha).
    + exact (wr_pr _ _ _ _ Ha).
    + exact (wr_t _ _ _ _ Ha).
    + exact (wr_lw _ _ _ _ Ha).
    + exact (wr_lf _ _ _ _ Ha).
    + intros t Ht. destruct (Nat.eqb_spec t vs); [subst; rewrite (wr_wv _ _ _ _ Ha) in Ht; discriminate|exact (wr_w _ _ _ _ Ha t Ht)].
    + exact (wr_wv _ _ _ _ Ha).
    + intros t Ht. destruct (wr_f _ _ _ _ Ha t Ht) as [Hw Hp]. split; [exact Hw|].
      destruct (Nat.eqb_spec t vs); [subst; rewrite (wr_wv _ _ _ _ Ha) in Hw; discriminate|exact Hp].
    + exact Hv.
  - constructor; cbn [es_mbars es_unfenced es_roles];
      solve [auto | apply upd_slot_other; first [exact Hsav|exact Hsbv]].
Qed.

Lemma sim2_vstore : forall st a gen, wg2_ok st -> wrel n vs st a ->
  match wv a with None => true | Some (g, _, rd) => (g <? gen) && negb rd end = true ->
  exists st', epoch_step st (ActVoteStore 0 vs 4 gen false) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (gen, false, false))) /\ wfr st st'.
Proof.
  intros st a gen H Ha Hc.
  assert (Hok : exists rds, vote_store_ok (es_syncs st) 0 gen (es_slots st vs) = Some rds /\
                  forall rr k, In (rr, k) rds -> rr = 0 /\ k <= length (es_syncs st) /\ synced_since (es_syncs st) k 0 0 = true).
  { pose proof (wr_v _ _ _ _ Ha) as Hv. destruct (wv a) as [[[g sy] rd]|]; cbn in Hv.
    - apply andb_prop in Hc as [Hg Hrd]. apply negb_true_iff in Hrd. subst rd.
      destruct Hv as (fb & Ho & Hfg & _ & _ & _ & Hsync).
      destruct (xo_v _ H fb Ho) as (Hr & _ & Hb).
      exists (fb_readers fb). split.
      + unfold vote_store_ok. rewrite Ho, Hr, Hfg, Hg, Nat.eqb_refl. cbn [andb].
        replace (forallb _ (fb_readers fb)) with true; [reflexivity|]. symmetry.
        apply forallb_forall. intros [rr k] Hin. destruct (Hb rr k Hin) as [-> _]. exact (Hsync eq_refl 0 k Hin).
      + intros rr k Hin. destruct (Hb rr k Hin) as [-> Hk]. repeat split; [exact Hk|exact (Hsync eq_refl 0 k Hin)].
    - destruct Hv as (Ho & Hw & Hr). exists []. split; [unfold vote_store_ok; rewrite Ho, Hw, Hr; reflexivity|intros rr k []]. }
  destruct Hok as (rds & Hst & Hrds).
  exists (upd_slot st vs (flag_slot (mk_flag_bank 0 gen (length (es_syncs st)) rds))). split.
  { unfold epoch_step. replace (act_wf st (ActVoteStore 0 vs 4 gen false)) with true.
    2:{ symmetry. apply wg2_wf; [exact H|]. cbn [act_shape_ok]. rewrite (wg2_role0 _ H), (wg2_slot _ _ H Hvs), (xo_th _ H 0). reflexivity. }
    cbn [epoch_step_core]. rewrite Hst. reflexivity. }
  apply sim2_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption; try reflexivity.
  - intros rr k Hin. destruct (Hrds rr k Hin) as (A & B & _). auto.
  - cbn. rewrite Nat.eqb_refl. exists (mk_flag_bank 0 gen (length (es_syncs st)) rds). cbn.
    repeat split; try discriminate. intros _ rr k Hin. exact (proj2 (proj2 (Hrds rr k Hin))).
Qed.

Lemma sim2_vread : forall st a g rd, wg2_ok st -> wrel n vs st a -> wv a = Some (g, true, rd) ->
  exists st', epoch_step st (ActVoteRead 0 vs 4 g) = Some st' /\ wg2_ok st' /\
              wrel n vs st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (g, true, true))) /\ wfr st st'.
Proof.
  intros st a g rd H Ha Ev. pose proof (wr_v _ _ _ _ Ha) as Hv. rewrite Ev in Hv. cbn in Hv.
  destruct Hv as (fb & Ho & Hg & _ & _ & Hsy & _). specialize (Hsy eq_refl).
  destruct (xo_v _ H fb Ho) as (Hr & Hs & Hb).
  exists (upd_slot st vs (flag_slot (mk_flag_bank (fb_role fb) (fb_gen fb) (fb_stamp fb) ((0, length (es_syncs st)) :: fb_readers fb)))).
  split.
  { unfold epoch_step. replace (act_wf st (ActVoteRead 0 vs 4 g)) with true.
    2:{ symmetry. apply wg2_wf; [exact H|]. cbn [act_shape_ok]. rewrite (wg2_role0 _ H), (wg2_slot _ _ H Hvs). reflexivity. }
    cbn [epoch_step_core]. rewrite Ho, Hr, (xo_th _ H 0), Hg, Hsy, !Nat.eqb_refl. reflexivity. }
  apply sim2_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption.
  - intros rr k [E|Hin]; [injection E as <- <-; split; [reflexivity|lia]|exact (Hb rr k Hin)].
  - cbn. rewrite Nat.eqb_refl. eexists. cbn. repeat split; try discriminate. exact Hg. intros _. exact Hsy.
Qed.

(** ** The mbarrier and the staging slots *)
(** [MNone]: no mbarrier yet. [MIdle q rd]: nothing in flight, the open phase has parity [q]; [rd]: the role passed the
    wait of the last load, so both staging slots hold its boxes, visible to the role. [MLoad q k]: the role armed the
    open phase (parity [q]) with [expect_tx] and issued the first [k] of the two boxes ([sa], then [sb]); the TMAs may
    have completed the phase. *)
Inductive mstate : Type := MNone | MIdle (q rd : bool) | MLoad (q : bool) (k : nat).

Definition stg_idle (st : epoch_state) (s : slot_id) : Prop :=
  sl_owner (es_slots st s) = OwnerNone /\
  (sl_writer (es_slots st s) = None \/ exists e, sl_writer (es_slots st s) = Some (1, e) /\ e <= rs_vc (rs0 st) 1).
Definition stg_vis (st : epoch_state) (s : slot_id) : Prop :=
  sl_owner (es_slots st s) = OwnerNone /\ sl_proxy (es_slots st s) = VisBoth /\
  exists e, sl_writer (es_slots st s) = Some (1, e) /\ e <= rs_vc (rs0 st) 1.
Definition mb_base (mb : mbar_record) : Prop := mb_init_arrivals mb = 1 /\ mb_init_role mb = 0.
Definition mb_quiet (mb : mbar_record) : Prop :=
  mb_arrived mb = 0 /\ mb_pending_tx mb = 0 /\ mb_issued_tmas mb = 0 /\ mb_completed_tmas mb = 0 /\ mb_phase_slots mb = [].
Definition issued (k : nat) : list slot_id := firstn k [sa; sb].

(** The open load, not complete: [cp] of its [k] TMAs completed. *)
Definition load_open (st : epoch_state) (mb : mbar_record) (q : bool) (k : nat) : Prop :=
  Nat.odd (mb_phase mb) = q /\ mb_arrived mb = 1 /\ mb_issued_tmas mb = k /\ mb_completed_tmas mb <= k /\
  mb_completed_tmas mb < 2 /\ mb_pending_tx mb + mb_completed_tmas mb = 2 /\ mb_phase_slots mb = issued k /\
  (forall s, In s (issued k) -> sl_owner (es_slots st s) = OwnerTma 0 (mb_phase mb)) /\
  (forall s, stg s = true -> ~ In s (issued k) -> stg_idle st s).
(** The load completed by its TMAs: both boxes landed at the completion's environment epoch. *)
Definition load_done (st : epoch_state) (mb : mbar_record) (q : bool) : Prop :=
  Nat.odd (mb_phase mb) = negb q /\ mb_quiet mb /\
  exists p cvc, mb_phase mb = S p /\ mb_completed_vcs mb p = Some cvc /\
    forall s, stg s = true -> sl_owner (es_slots st s) = OwnerNone /\ sl_proxy (es_slots st s) = VisBoth /\
                             sl_writer (es_slots st s) = Some (1, cvc 1).

Definition mrel (st : epoch_state) (m : mstate) (u : bool) : Prop :=
  (u = false -> forall x, In x (es_unfenced st) -> stg (snd x) = false) /\
  match m with
  | MNone => es_mbars st 0 = None /\ stg_idle st sa /\ stg_idle st sb
  | MIdle q rd => exists mb, es_mbars st 0 = Some mb /\ mb_base mb /\ Nat.odd (mb_phase mb) = q /\ mb_quiet mb /\
                    if rd then stg_vis st sa /\ stg_vis st sb else stg_idle st sa /\ stg_idle st sb
  | MLoad q k => k <= 2 /\ exists mb, es_mbars st 0 = Some mb /\ mb_base mb /\
                    (load_open st mb q k \/ (k = 2 /\ load_done st mb q))
  end.

Lemma stg_all : forall (P : slot_id -> Prop), P sa -> P sb -> forall s, stg s = true -> P s.
Proof. intros P A B s Hs. destruct (stg_cases s Hs) as [->| ->]; assumption. Qed.

Lemma stg_idle_frame : forall st st' s, es_slots st' s = es_slots st s -> rs_vc (rs0 st) 1 <= rs_vc (rs0 st') 1 ->
  stg_idle st s -> stg_idle st' s.
Proof.
  intros st st' s E V (Ho & Hw). unfold stg_idle. rewrite E. split; [exact Ho|].
  destruct Hw as [Hw|(e & Hw & He)]; [left; exact Hw|right; exists e; split; [exact Hw|lia]].
Qed.

Lemma stg_vis_frame : forall st st' s, es_slots st' s = es_slots st s -> rs_vc (rs0 st) 1 <= rs_vc (rs0 st') 1 ->
  stg_vis st s -> stg_vis st' s.
Proof.
  intros st st' s E V (Ho & Hp & e & Hw & He). unfold stg_vis. rewrite E. split; [exact Ho|]. split; [exact Hp|].
  exists e. split; [exact Hw|lia].
Qed.

Lemma stg_slots_eq : forall st st', es_slots st' sa = es_slots st sa -> es_slots st' sb = es_slots st sb ->
  forall s, stg s = true -> es_slots st' s = es_slots st s.
Proof. intros st st' A B. apply stg_all; assumption. Qed.

Lemma issued_stg : forall k s, In s (issued k) -> stg s = true.
Proof.
  intros k s H. unfold issued in H. destruct k as [|[|k]]; cbn in H;
    repeat (destruct H as [<-|H]; [first [exact stg_sa|exact stg_sb]|]); rewrite ?firstn_nil in H; contradiction.
Qed.

(** An action of the S1 part keeps [mrel]. *)
Lemma mrel_frame : forall st st' m u, wfr st st' -> mrel st m u -> mrel st' m u.
Proof.
  intros st st' m u F (Hu & Hm). pose proof (stg_slots_eq st st' (fr_sa _ _ F) (fr_sb _ _ F)) as Es.
  pose proof (fr_vc _ _ F) as V. split.
  - intros E x Hx. exact (Hu E x (fr_uf _ _ F x Hx)).
  - destruct m as [|q rd|q k].
    + destruct Hm as (H0 & A & B). rewrite (fr_mb _ _ F). split; [exact H0|].
      split; [exact (stg_idle_frame _ _ _ (Es _ stg_sa) V A)|exact (stg_idle_frame _ _ _ (Es _ stg_sb) V B)].
    + destruct Hm as (mb & E & Hb & Hq & Hz & Hs). exists mb. rewrite (fr_mb _ _ F). repeat (split; [assumption|]).
      destruct rd; destruct Hs as [A B]; split.
      * exact (stg_vis_frame _ _ _ (Es _ stg_sa) V A).
      * exact (stg_vis_frame _ _ _ (Es _ stg_sb) V B).
      * exact (stg_idle_frame _ _ _ (Es _ stg_sa) V A).
      * exact (stg_idle_frame _ _ _ (Es _ stg_sb) V B).
    + destruct Hm as (Hk & mb & E & Hb & Hl). split; [exact Hk|]. exists mb. rewrite (fr_mb _ _ F). split; [exact E|split; [exact Hb|]].
      destruct Hl as [(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9)|(Hk2 & B1 & B2 & p & cvc & B3 & B4 & B5)].
      * left. repeat (split; [assumption|]). split.
        -- intros s Hs. rewrite (Es s (issued_stg k s Hs)). exact (A8 s Hs).
        -- intros s St Hn. eapply stg_idle_frame; [exact (Es s St)|exact V|exact (A9 s St Hn)].
      * right. split; [exact Hk2|]. split; [exact B1|]. split; [exact B2|]. exists p, cvc. split; [exact B3|]. split; [exact B4|].
        intros s St. rewrite (Es s St). exact (B5 s St).
Qed.

(** *** Steps that change only the mbarrier, the staging slots and the role's clock *)
Lemma wg2_ext : forall st st', wg2_ok st ->
  es_n_roles st' = es_n_roles st -> es_n_slots st' = es_n_slots st -> (forall r, es_role_threads st' r = es_role_threads st r) ->
  (forall m, es_mbars st' (S m) = None) -> (forall b, es_bars st' b = es_bars st b) -> es_syncs st' = es_syncs st ->
  (forall x, In x (es_unfenced st') -> fst x = 0) -> wgq (rs0 st') = wgq (rs0 st) -> rs_vc (rs0 st) 0 <= rs_vc (rs0 st') 0 ->
  (forall s, stg s = false -> es_slots st' s = es_slots st s) ->
  (forall s, stg s = true -> (sl_writer (es_slots st' s) = None \/ exists e, sl_writer (es_slots st' s) = Some (1, e)) /\
                            forall r e, In (r, e) (sl_readers (es_slots st' s)) -> r = 0 /\ e <= rs_vc (rs0 st') 0) ->
  wg2_ok st'.
Proof.
  intros st st' H E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11.
  assert (Ev : es_slots st' vs = es_slots st vs) by (apply E10; exact stg_vs).
  constructor; rewrite ?E8.
  - rewrite E1. exact (xo_nr _ H).
  - rewrite E2. exact (xo_ns _ H).
  - intros r. rewrite E3. exact (xo_th _ H r).
  - exact E4.
  - intros b. rewrite E5. exact (xo_bar _ H b).
  - exact (xo_nv _ H).
  - exact (xo_nq _ H).
  - intros s Hs. rewrite (E10 s (xo_nq _ H s Hs)). exact (xo_in _ H s Hs).
  - intros s Hq Hv Hs. rewrite (E10 s Hs). exact (xo_out _ H s Hq Hv Hs).
  - intros s Hv Hs. rewrite (E10 s Hs). exact (xo_px _ H s Hv Hs).
  - rewrite Ev, E6. exact (xo_v _ H).
  - intros s r e Hs. rewrite (E10 s Hs). intros Hw. destruct (xo_w _ H _ _ _ Hs Hw) as [-> He]. split; [reflexivity|lia].
  - intros s r e Hr. destruct (stg s) eqn:Hs.
    + exact (proj2 (E11 s Hs) r e Hr).
    + rewrite (E10 s Hs) in Hr. destruct (xo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
  - intros s Hn. destruct (stg s) eqn:Hs.
    + destruct (stg_cases s Hs) as [->| ->]; lia.
    + rewrite (E10 s Hs). exact (xo_hi _ H s Hn).
  - intros s Hs. exact (proj1 (E11 s Hs)).
  - exact E7.
Qed.

Lemma wrel_ext : forall st st' a, wrel n vs st a ->
  rs_wgmma_queue (rs0 st') = rs_wgmma_queue (rs0 st) -> rs_wgmma_pending_smem (rs0 st') = rs_wgmma_pending_smem (rs0 st) ->
  rs_wgmma_pending_regs (rs0 st') = rs_wgmma_pending_regs (rs0 st) ->
  rs_wgmma_touched_regs (rs0 st') = rs_wgmma_touched_regs (rs0 st) ->
  (forall s, stg s = false -> es_slots st' s = es_slots st s) -> es_syncs st' = es_syncs st ->
  (forall t, nth t (waw a) false = true -> stg t = false) -> wrel n vs st' a.
Proof.
  intros st st' a Ha Q1 Q2 Q3 Q4 E10 E6 Hw0. constructor.
  - rewrite Q1. exact (wr_q _ _ _ _ Ha).
  - rewrite Q2. exact (wr_ps _ _ _ _ Ha).
  - rewrite Q3. exact (wr_pr _ _ _ _ Ha).
  - rewrite Q4. exact (wr_t _ _ _ _ Ha).
  - exact (wr_lw _ _ _ _ Ha).
  - exact (wr_lf _ _ _ _ Ha).
  - intros t Ht. rewrite (E10 t (Hw0 t Ht)). exact (wr_w _ _ _ _ Ha t Ht).
  - exact (wr_wv _ _ _ _ Ha).
  - intros t Ht. destruct (wr_f _ _ _ _ Ha t Ht) as [Hw Hp]. split; [exact Hw|]. rewrite (E10 t (Hw0 t Hw)). exact Hp.
  - apply (vrel_frame vs st); [apply E10; exact stg_vs|exact E6|exact (wr_v _ _ _ _ Ha)].
Qed.

(** ** The abstract machine *)
Record wa2 : Type := mk_wa2 { x1 : wa; xm : mstate; xu : bool }.

Record wr2 (st : epoch_state) (a : wa2) : Prop := {
  r2_w : wrel n vs st (x1 a);
  r2_aw : forall t, nth t (waw (x1 a)) false = true -> stg t = false;
  r2_m : mrel st (xm a) (xu a)
}.

Definition lift2 (a : wa2) (o : option wa) : option wa2 :=
  match o with Some w => Some (mk_wa2 w (xm a) (xu a)) | None => None end.

Definition wstep2 (a : wa2) (x : epoch_action) : option wa2 :=
  match x with
  | ActGenericRead 0 s =>
      match xm a with MIdle q true => if stg s then Some (mk_wa2 (x1 a) (xm a) true) else None | _ => None end
  | ActGenericWrite 0 s => if stg s then None else lift2 a (wstep n vs (x1 a) x)
  | ActFenceProxyAsync 0 false =>
      match wstep n vs (x1 a) x with Some w => Some (mk_wa2 w (xm a) false) | None => None end
  | ActWgmmaIssue 0 smem _ => if forallb (fun s => negb (stg s)) smem then lift2 a (wstep n vs (x1 a) x) else None
  | ActMbarInit 0 0 1 => match xm a with MNone => Some (mk_wa2 (x1 a) (MIdle false false) (xu a)) | _ => None end
  | ActFenceMbarInit 0 => match xm a with MIdle _ _ => Some a | _ => None end
  | ActMbarExpectTx 0 0 2 true => match xm a with MIdle q _ => Some (mk_wa2 (x1 a) (MLoad q 0) (xu a)) | _ => None end
  | ActMbarTmaIssue 0 0 [s] =>
      match xm a with
      | MLoad q k => if (k <? 2) && Nat.eqb s (nth k [sa; sb] 0) && negb (xu a)
                     then Some (mk_wa2 (x1 a) (MLoad q (S k)) (xu a)) else None
      | _ => None
      end
  | ActMbarTryWait 0 0 b false =>
      match xm a with MLoad q 2 => if Bool.eqb b q then Some (mk_wa2 (x1 a) (MIdle (negb q) true) (xu a)) else None | _ => None end
  | _ => lift2 a (wstep n vs (x1 a) x)
  end.

(** *** The mbarrier steps *)
Lemma step_not_err : forall st x st', epoch_step st x = Some st' -> epoch_step_outcome st x <> StepErr.
Proof.
  intros st x st' E. rewrite epoch_step_outcome_compat in E. destruct (epoch_step_outcome st x); congruence.
Qed.

Lemma vis_idle : forall st s, stg_vis st s -> stg_idle st s.
Proof. intros st s (Ho & _ & e & Hw & He). split; [exact Ho|right; exists e; split; assumption]. Qed.

Lemma stg_same : forall st st', wg2_ok st -> (forall s, es_slots st' s = es_slots st s) -> rs_vc (rs0 st) 0 <= rs_vc (rs0 st') 0 ->
  forall s, stg s = true -> (sl_writer (es_slots st' s) = None \/ exists e, sl_writer (es_slots st' s) = Some (1, e)) /\
                            forall r e, In (r, e) (sl_readers (es_slots st' s)) -> r = 0 /\ e <= rs_vc (rs0 st') 0.
Proof.
  intros st st' H Es V s Hs. rewrite Es. split; [exact (xo_sw _ H s Hs)|].
  intros r e Hr. destruct (xo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
Qed.

Ltac ext2 H :=
  apply (wg2_ext _ _ H);
  [ reflexivity | reflexivity | intros; reflexivity
  | let m := fresh in intros m; cbn [es_mbars upd_mbar upd_role upd_slot set_unfenced Nat.eqb]; exact (xo_mb _ H m)
  | intros; reflexivity | reflexivity | try exact (xo_uf _ H) | try reflexivity | try (cbn; lia) | try (intros; reflexivity)
  | try (apply (stg_same _ _ H); [intros; reflexivity|cbn; lia]) ].

Ltac wrel2 Hw Haw := apply (wrel_ext _ _ _ Hw); [reflexivity|reflexivity|reflexivity|reflexivity|try (intros; reflexivity)|reflexivity|exact Haw].

Lemma sim_minit : forall st a, wg2_ok st -> wr2 st a -> xm a = MNone ->
  exists st', epoch_step st (ActMbarInit 0 0 1) = Some st' /\ wg2_ok st' /\ wr2 st' (mk_wa2 (x1 a) (MIdle false false) (xu a)).
Proof.
  intros st a H [Hw Haw [Hu Hm]] Hx. rewrite Hx in Hm. destruct Hm as (E0 & Ia & Ib).
  set (vc' := vc_inc 0 (rs_vc (rs0 st))).
  set (mb := mk_mbar_record 1 0 vc' false 0 0 0 0 0 vc_empty [] (fun _ => None)).
  exists (upd_mbar (upd_role st 0 (set_role_vc (rs0 st) vc')) 0 mb). split.
  { wf2_rw H. cbn [epoch_step_core]. rewrite E0. reflexivity. }
  assert (V0 : rs_vc (rs0 st) 0 <= vc' 0) by (unfold vc', vc_inc; cbn; lia).
  assert (V1 : rs_vc (rs0 st) 1 <= vc' 1) by (unfold vc', vc_inc; cbn; lia).
  split; [ext2 H|split; cbn [x1 xm xu]].
  - wrel2 Hw Haw.
  - exact Haw.
  - split; [exact Hu|]. exists mb. split; [reflexivity|]. split; [split; reflexivity|]. split; [reflexivity|].
    split; [repeat split|]. split; (eapply stg_idle_frame; [reflexivity|exact V1|assumption]).
Qed.

Lemma sim_finit : forall st a q rd, wg2_ok st -> wr2 st a -> xm a = MIdle q rd ->
  exists st', epoch_step st (ActFenceMbarInit 0) = Some st' /\ wg2_ok st' /\ wr2 st' a.
Proof.
  intros st a q rd H [Hw Haw [Hu Hm]] Hx. rewrite Hx in Hm. destruct Hm as (mb & E0 & [Hia Hir] & Hq & Hz & Hs).
  eexists. split; [wf2_rw H; reflexivity|].
  split.
  - apply (wg2_ext _ _ H); try reflexivity; try (intros; reflexivity); try exact (xo_uf _ H).
    + intros m. cbn. rewrite (xo_mb _ H m). reflexivity.
    + apply (stg_same _ _ H); [intros; reflexivity|apply le_n].
  - constructor; [wrel2 Hw Haw|exact Haw|]. rewrite Hx. split; [exact Hu|].
    exists (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (rs0 st)) true (mb_phase mb) (mb_arrived mb)
              (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb) (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb)).
    cbn. rewrite E0, Hir. cbn. split; [reflexivity|]. split; [split; first [assumption|reflexivity]|]. split; [exact Hq|]. split; [exact Hz|].
    exact Hs.
Qed.

Lemma sim_expect : forall st a q rd, wg2_ok st -> wr2 st a -> xm a = MIdle q rd ->
  exists st', epoch_step st (ActMbarExpectTx 0 0 2 true) = Some st' /\ wg2_ok st' /\ wr2 st' (mk_wa2 (x1 a) (MLoad q 0) (xu a)).
Proof.
  intros st a q rd H [Hw Haw [Hu Hm]] Hx. rewrite Hx in Hm. destruct Hm as (mb & E0 & [Hia Hir] & Hq & (Har & Htx & His & Hcp & Hps) & Hs).
  destruct mb as [ia ir ivc fi ph ar tx is cp pvc ps cvs]. cbn in Hia, Hir, Hq, Har, Htx, His, Hcp, Hps. subst.
  set (mb1 := mk_mbar_record 1 0 ivc fi ph 1 2 0 0 (vc_join pvc (rs_vc (rs0 st))) [] cvs).
  exists (upd_mbar st 0 mb1). split.
  { wf2_rw H. cbn [epoch_step_core]. rewrite E0. reflexivity. }
  split; [ext2 H|split; cbn [x1 xm xu]].
  - wrel2 Hw Haw.
  - exact Haw.
  - split; [exact Hu|]. split; [lia|]. exists mb1. split; [reflexivity|]. split; [split; reflexivity|]. left.
    unfold load_open. cbn. refine (conj eq_refl (conj eq_refl (conj eq_refl (conj (le_n 0) (conj (Nat.lt_0_succ 1) (conj eq_refl (conj eq_refl (conj _ _)))))))).
    + intros s [].
    + intros s St _. destruct (stg_cases s St) as [->| ->]; destruct rd; destruct Hs as [A B];
        first [exact (vis_idle _ _ A)|exact (vis_idle _ _ B)|exact A|exact B].
Qed.

Lemma sim_sread : forall st a q s, wg2_ok st -> wr2 st a -> xm a = MIdle q true -> stg s = true ->
  exists st', epoch_step st (ActGenericRead 0 s) = Some st' /\ wg2_ok st' /\ wr2 st' (mk_wa2 (x1 a) (xm a) true).
Proof.
  intros st a q s H [Hw Haw [Hu Hm]] Hx Hs. rewrite Hx in Hm. destruct Hm as (mb & E0 & Hb & Hq & Hz & [Va Vb]).
  assert (Vs : stg_vis st s) by (destruct (stg_cases s Hs) as [->| ->]; assumption).
  destruct Vs as (Ho & Hp & e & Hwr & He).
  assert (Hsn : s < n) by (destruct (stg_cases s Hs) as [->| ->]; assumption).
  set (vc' := vc_inc 0 (rs_vc (rs0 st))).
  exists (upd_slot (upd_role (set_unfenced st (unfenced_add 0 s (es_unfenced st))) 0 (set_role_vc (rs0 st) vc')) s
            (mk_slot_record (sl_writer (es_slots st s)) (epoch_pair_add 0 (vc' 0) (sl_readers (es_slots st s)))
               (sl_proxy (es_slots st s)) (sl_owner (es_slots st s)))). split.
  { wf2_rw H. cbn [epoch_step_core]. unfold slot_has_visible_writer. rewrite Hp, Ho, Hwr.
    replace (vc_happens_after (rs_vc (rs0 st)) 1 e) with true by (symmetry; apply Nat.leb_le; exact He). reflexivity. }
  assert (Es : forall t, t <> s -> es_slots (upd_slot (upd_role (set_unfenced st (unfenced_add 0 s (es_unfenced st))) 0 (set_role_vc (rs0 st) vc')) s
            (mk_slot_record (sl_writer (es_slots st s)) (epoch_pair_add 0 (vc' 0) (sl_readers (es_slots st s)))
               (sl_proxy (es_slots st s)) (sl_owner (es_slots st s)))) t = es_slots st t) by (intros t Ht; cbn; destruct (Nat.eqb_spec t s); [contradiction|reflexivity]).
  assert (V1 : rs_vc (rs0 st) 1 <= vc' 1) by (unfold vc', vc_inc; cbn; lia).
  split; [|split; cbn [x1 xm xu]].
  - apply (wg2_ext _ _ H); try reflexivity; try (intros; reflexivity).
    + intros m. cbn. exact (xo_mb _ H m).
    + cbn. unfold unfenced_add. match goal with |- context [if ?c then _ else _] => destruct c end; [exact (xo_uf _ H)|].
      intros x [<-|Hx']; [reflexivity|exact (xo_uf _ H x Hx')].
    + cbn. unfold vc', vc_inc. cbn. lia.
    + intros t Ht. apply Es. intros ->. congruence.
    + intros t Ht. destruct (Nat.eqb_spec t s) as [->|Hne].
      * rewrite upd_slot_same. cbn [sl_writer sl_readers]. split; [right; exists e; exact Hwr|].
        apply pair_add_bound.
        -- intros x y Hin. destruct (xo_r _ H _ _ _ Hin) as [-> Hy]. split; [reflexivity|cbn; unfold vc', vc_inc; cbn; lia].
        -- cbn. lia.
      * rewrite (Es t Hne). split; [exact (xo_sw _ H t Ht)|]. intros r e' Hr. destruct (xo_r _ H _ _ _ Hr) as [-> He'].
        split; [reflexivity|cbn; unfold vc', vc_inc; cbn; lia].
  - apply (wrel_ext _ _ _ Hw); try reflexivity; [|exact Haw]. intros t Ht. apply Es. intros ->. congruence.
  - exact Haw.
  - rewrite Hx. split; [intros E; discriminate|]. exists mb. split; [exact E0|]. split; [exact Hb|]. split; [exact Hq|].
    split; [exact Hz|].
    assert (Vt : forall t, stg t = true -> stg_vis st t -> stg_vis (upd_slot (upd_role (set_unfenced st (unfenced_add 0 s (es_unfenced st))) 0 (set_role_vc (rs0 st) vc')) s
            (mk_slot_record (sl_writer (es_slots st s)) (epoch_pair_add 0 (vc' 0) (sl_readers (es_slots st s)))
               (sl_proxy (es_slots st s)) (sl_owner (es_slots st s)))) t).
    { intros t Ht (Ho' & Hp' & e' & Hw' & He'). destruct (Nat.eqb_spec t s) as [->|Hne].
      - unfold stg_vis. rewrite upd_slot_same. cbn [sl_owner sl_proxy sl_writer]. split; [exact Ho|]. split; [exact Hp|].
        exists e. split; [exact Hwr|]. cbn. unfold vc', vc_inc. cbn. lia.
      - unfold stg_vis. rewrite (Es t Hne). split; [exact Ho'|]. split; [exact Hp'|]. exists e'. split; [exact Hw'|].
        cbn. unfold vc', vc_inc. cbn. lia. }
    split; [exact (Vt sa stg_sa Va)|exact (Vt sb stg_sb Vb)].
Qed.

(** *** TMA issue: the write-after-read check of Option A *)
Lemma issued_S : forall k, k < 2 ->
  (forall t, In t (issued (S k)) <-> t = nth k [sa; sb] 0 \/ In t (issued k)) /\ ~ In (nth k [sa; sb] 0) (issued k) /\
  nat_list_union (issued k) [nth k [sa; sb] 0] = issued (S k) /\ stg (nth k [sa; sb] 0) = true /\ nth k [sa; sb] 0 < n.
Proof.
  intros [|[|k]] Hk; [| |lia]; unfold issued; cbn.
  - refine (conj _ (conj (fun H => H) (conj eq_refl (conj stg_sa Hsa)))). intros t. split; intros; intuition (subst; auto).
  - refine (conj _ (conj _ (conj _ (conj stg_sb Hsb)))).
    + intros t. split; intros; intuition (subst; auto).
    + intros [E|[]]. exact (Hsab E).
    + unfold nat_list_add, nat_in_list. cbn. replace (Nat.eqb sa sb) with false by (symmetry; apply Nat.eqb_neq; exact Hsab).
      reflexivity.
Qed.

Lemma sim_tissue : forall st a q k s, wg2_ok st -> wr2 st a -> xm a = MLoad q k -> k < 2 -> s = nth k [sa; sb] 0 ->
  xu a = false ->
  exists st', epoch_step st (ActMbarTmaIssue 0 0 [s]) = Some st' /\ wg2_ok st' /\ wr2 st' (mk_wa2 (x1 a) (MLoad q (S k)) (xu a)).
Proof.
  intros st a q k s H [Hw Haw [Hu Hm]] Hx Hk Es Hxu. rewrite Hx in Hm. destruct Hm as (Hk2 & mb & E0 & [Hia Hir] & Hl).
  destruct Hl as [(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9)|(Hk2' & _)]; [|lia].
  destruct (issued_S k Hk) as (Is & Ni & Un & Ss & Sn). rewrite <- Es in Is, Ni, Un, Ss, Sn.
  specialize (Hu Hxu).
  destruct mb as [ia ir ivc fi ph ar tx is cp pvc ps cvs].
  cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas
       mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs] in *. subst ia ir ar is ps.
  destruct (A9 s Ss Ni) as (Ho & Hwr).
  assert (Hok : slot_writable_by (rs_vc (rs0 st)) (es_slots st s) && slot_reads_fenced st s && slot_store_fenced st s = true).
  { unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before, slot_reads_fenced, slot_store_fenced.
    rewrite Ho. cbn [slot_owner_is_none andb]. repeat rewrite andb_true_iff. split; [split; [split|]|].
    - destruct Hwr as [->|(e & -> & He)]; [reflexivity|apply Nat.leb_le; exact He].
    - apply forallb_forall. intros [r e] Hin. destruct (xo_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He.
    - apply forallb_forall. intros [r s'] Hin. pose proof (Hu _ Hin) as Hs'. cbn in Hs'. apply negb_true_iff, Nat.eqb_neq.
      intros ->. congruence.
    - destruct Hwr as [->|(e & -> & He)]; [reflexivity|]. destruct (sl_proxy (es_slots st s)); try reflexivity.
      unfold role_env. rewrite (xo_nr _ H). reflexivity. }
  set (mb1 := mk_mbar_record 1 0 ivc fi ph 1 tx (S k) cp pvc (issued (S k)) cvs).
  set (R := mk_slot_record (sl_writer (es_slots st s)) (sl_readers (es_slots st s)) VisNone (OwnerTma 0 ph)).
  exists (upd_slot (upd_mbar st 0 mb1) s R). split.
  { wf2_rw H. cbn [epoch_step_core]. rewrite E0. cbn [forallb mb_init_role mbar_visible_to Nat.eqb andb]. rewrite Hok.
    cbn [andb]. unfold mb1. rewrite <- Un. reflexivity. }
  assert (Eo : forall t, t <> s -> es_slots (upd_slot (upd_mbar st 0 mb1) s R) t = es_slots st t)
    by (intros t Ht; cbn; destruct (Nat.eqb_spec t s); [contradiction|reflexivity]).
  split; [|split; cbn [x1 xm xu]].
  - apply (wg2_ext _ _ H); try reflexivity; try (intros; reflexivity); try exact (xo_uf _ H).
    + intros m. cbn. exact (xo_mb _ H m).
    + intros t Ht. apply Eo. intros ->. congruence.
    + intros t Ht. destruct (Nat.eqb_spec t s) as [->|Hne].
      * rewrite upd_slot_same. cbn [R sl_writer sl_readers]. split; [exact (xo_sw _ H s Ss)|exact (xo_r _ H s)].
      * rewrite (Eo t Hne). split; [exact (xo_sw _ H t Ht)|exact (xo_r _ H t)].
  - apply (wrel_ext _ _ _ Hw); try reflexivity; [|exact Haw]. intros t Ht. apply Eo. intros ->. congruence.
  - exact Haw.
  - split; [exact (fun _ => Hu)|]. split; [lia|]. exists mb1. split; [reflexivity|]. split; [split; reflexivity|]. left.
    unfold load_open. cbn [mb1 mb_phase mb_arrived mb_issued_tmas mb_completed_tmas mb_pending_tx mb_phase_slots].
    refine (conj A1 (conj eq_refl (conj eq_refl (conj (le_S _ _ A4) (conj A5 (conj A6 (conj eq_refl (conj _ _)))))))).
    + intros t Ht. apply Is in Ht as [->|Ht].
      * rewrite upd_slot_same. reflexivity.
      * assert (t <> s) by (intros ->; contradiction). rewrite (Eo t H0). exact (A8 t Ht).
    + intros t St Ht. assert (Hts : t <> s) by (intros ->; apply Ht, Is; left; reflexivity).
      assert (Hti : ~ In t (issued k)) by (intros I; apply Ht, Is; right; exact I).
      destruct (A9 t St Hti) as (Ho' & Hw'). unfold stg_idle. rewrite (Eo t Hts). split; [exact Ho'|]. exact Hw'.
Qed.

(** *** The wait: blocked while the load is open, passes once its TMAs completed it *)
Ltac mbcbn := cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas
                   mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs] in *.

Lemma sim_twait : forall st a q, wg2_ok st -> wr2 st a -> xm a = MLoad q 2 ->
  epoch_step_outcome st (ActMbarTryWait 0 0 q false) <> StepErr /\
  forall st', epoch_step st (ActMbarTryWait 0 0 q false) = Some st' -> wg2_ok st' /\ wr2 st' (mk_wa2 (x1 a) (MIdle (negb q) true) (xu a)).
Proof.
  intros st a q H [Hw Haw [Hu Hm]] Hx. rewrite Hx in Hm. destruct Hm as (_ & mb & E0 & [Hia Hir] & Hl).
  assert (Hwf : act_wf st (ActMbarTryWait 0 0 q false) = true) by (apply wg2_wf; [exact H|]; exact (wg2_role0 _ H)).
  destruct Hl as [(A1 & _)|(_ & B1 & B2 & p & cvc & B3 & B4 & B5)].
  - assert (Eo : epoch_step_outcome st (ActMbarTryWait 0 0 q false) = StepBlocked).
    { unfold epoch_step_outcome. rewrite Hwf. cbn [negb]. rewrite E0. unfold mbar_visible_to. rewrite Hir. cbn [Nat.eqb].
      rewrite A1. destruct q; reflexivity. }
    split; [rewrite Eo; discriminate|]. intros st' S. rewrite epoch_step_outcome_compat, Eo in S. discriminate.
  - set (st' := upd_role st 0 (set_role_vc (rs0 st) (vc_join (rs_vc (rs0 st)) cvc))).
    assert (Eo : epoch_step_outcome st (ActMbarTryWait 0 0 q false) = StepOk st').
    { unfold epoch_step_outcome. rewrite Hwf. cbn [negb]. rewrite E0. unfold mbar_visible_to. rewrite Hir. cbn [Nat.eqb].
      rewrite B1, B3. cbn [Nat.eqb]. replace (Bool.eqb (negb q) q) with false by (destruct q; reflexivity).
      rewrite B4. reflexivity. }
    split; [rewrite Eo; discriminate|]. intros st'' S. rewrite epoch_step_outcome_compat, Eo in S. injection S as <-.
    assert (V : forall r, rs_vc (rs0 st) r <= rs_vc (rs0 st') r) by (intros r; cbn; unfold vc_join; lia).
    split; [|split; cbn [x1 xm xu]].
    + apply (wg2_ext _ _ H); try reflexivity; try (intros; reflexivity); try exact (xo_uf _ H).
      * intros m. cbn. exact (xo_mb _ H m).
      * exact (V 0).
      * apply (stg_same _ _ H); [intros; reflexivity|exact (V 0)].
    + apply (wrel_ext _ _ _ Hw); try reflexivity; try (intros; reflexivity); exact Haw.
    + exact Haw.
    + split; [exact Hu|]. exists mb. split; [exact E0|]. split; [split; assumption|]. split; [exact B1|]. split; [exact B2|].
      assert (Vt : forall t, stg t = true -> stg_vis st' t).
      { intros t Ht. destruct (B5 t Ht) as (Ho & Hp & Hwr). split; [exact Ho|]. split; [exact Hp|]. exists (cvc 1).
        split; [exact Hwr|]. cbn. unfold vc_join. lia. }
      split; [exact (Vt sa stg_sa)|exact (Vt sb stg_sb)].
Qed.

(** *** TMA completions, at any point of the schedule *)
Definition tmeas (st : epoch_state) : nat :=
  match es_mbars st 0 with Some mb => mb_issued_tmas mb - mb_completed_tmas mb | None => 0 end.

Lemma sim_tma : forall st a mb, wg2_ok st -> wr2 st a -> es_mbars st 0 = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb ->
  epoch_step_outcome st (ActMbarTmaComplete 0) <> StepErr /\
  forall st', epoch_step st (ActMbarTmaComplete 0) = Some st' -> wg2_ok st' /\ wr2 st' a /\ tmeas st' < tmeas st.
Proof.
  intros st a mb0 H [Hw Haw [Hu Hm]] E0' Hlt.
  assert (Hwf : act_wf st (ActMbarTmaComplete 0) = true) by (apply wg2_wf; [exact H|reflexivity]).
  destruct (xm a) as [|q rd|q k] eqn:Hx.
  - destruct Hm as (E & _). congruence.
  - destruct Hm as (mb & E0 & _ & _ & (_ & _ & His & Hcp & _) & _). rewrite E0 in E0'. injection E0' as <-. lia.
  - destruct Hm as (Hk2 & mb & E0 & [Hia Hir] & Hl). rewrite E0 in E0'. injection E0' as <-.
    destruct Hl as [(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9)|(_ & _ & (_ & _ & His & Hcp & _) & _)]; [|lia].
    destruct mb as [ia ir ivc fi ph ar tx is cp pvc ps cvs]. mbcbn. subst ia ir ar is ps.
    assert (Etm : tmeas st = k - cp) by (unfold tmeas; rewrite E0; reflexivity).
    destruct cp as [|[|cp]]; [| |lia].
    + (* the first completion: the phase stays open *)
      replace tx with 2 in * by lia.
      set (mb1 := mk_mbar_record 1 0 ivc fi ph 1 1 k 1 pvc (issued k) cvs).
      assert (S1 : epoch_step st (ActMbarTmaComplete 0) = Some (upd_mbar st 0 mb1)).
      { unfold epoch_step. rewrite Hwf. cbn [epoch_step_core]. rewrite E0. cbn [mb_pending_tx mb_completed_tmas mb_issued_tmas].
        replace (0 <? k) with true by (symmetry; apply Nat.ltb_lt; exact Hlt). reflexivity. }
      split; [exact (step_not_err _ _ _ S1)|]. intros st' S. rewrite S1 in S. injection S as <-.
      split; [ext2 H|split; [constructor; [wrel2 Hw Haw|exact Haw|]|]].
      * rewrite Hx. split; [exact Hu|]. split; [exact Hk2|]. exists mb1. split; [reflexivity|]. split; [split; reflexivity|].
        left. unfold load_open. cbn [mb1 mb_phase mb_arrived mb_issued_tmas mb_completed_tmas mb_pending_tx mb_phase_slots].
        refine (conj A1 (conj eq_refl (conj eq_refl (conj Hlt (conj (Nat.lt_succ_diag_r 1) (conj eq_refl (conj eq_refl (conj A8 A9)))))))).
      * rewrite Etm. unfold tmeas. cbn. lia.
    + (* the second completion: the phase completes and both boxes land *)
      replace tx with 1 in * by lia. replace k with 2 in * by lia.
      set (env := es_n_roles st).
      set (ee := S (rs_vc (es_roles st env) env)).
      set (cvc := vc_set env ee pvc).
      set (mb' := mk_mbar_record 1 0 ivc fi (S ph) 0 0 0 0 vc_empty [] (fun p' => if Nat.eqb p' ph then Some cvc else cvs p')).
      set (st1 := upd_mbar (upd_role st env (set_role_vc (es_roles st env) (vc_set env ee (rs_vc (es_roles st env))))) 0 mb').
      set (R := mk_slot_record (Some (env, ee)) [] VisBoth OwnerNone).
      assert (Hoa : sl_owner (es_slots st sa) = OwnerTma 0 ph) by (apply A8; left; reflexivity).
      assert (Hob : sl_owner (es_slots st sb) = OwnerTma 0 ph) by (apply A8; right; left; reflexivity).
      assert (S1 : epoch_step st (ActMbarTmaComplete 0) = Some (upd_slot (upd_slot st1 sa R) sb R)).
      { unfold epoch_step. rewrite Hwf. cbn [epoch_step_core]. rewrite E0. cbn [mb_pending_tx mb_completed_tmas mb_issued_tmas].
        cbn [Nat.ltb Nat.leb]. unfold mbar_maybe_complete. cbn [mb_arrived mb_init_arrivals mb_pending_tx mb_completed_tmas
          mb_issued_tmas Nat.eqb andb mb_phase_slots issued firstn fold_left mb_phase].
        cbn [es_slots upd_mbar upd_role upd_slot]. rewrite Hoa. cbn [Nat.eqb andb]. rewrite Nat.eqb_refl. cbn [andb].
        cbn [es_slots upd_slot upd_mbar upd_role].
        replace (Nat.eqb sb sa) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite Hob. cbn [Nat.eqb andb].
        rewrite Nat.eqb_refl. reflexivity. }
      split; [exact (step_not_err _ _ _ S1)|]. intros st' S. rewrite S1 in S. injection S as <-.
      assert (Henv : env = 1) by exact (xo_nr _ H).
      assert (Hr0 : rs0 (upd_slot (upd_slot st1 sa R) sb R) = rs0 st) by (cbn; rewrite Henv; reflexivity).
      assert (Eo : forall t, stg t = false -> es_slots (upd_slot (upd_slot st1 sa R) sb R) t = es_slots st t).
      { intros t Ht. cbn. destruct (Nat.eqb_spec t sb) as [->|]; [rewrite stg_sb in Ht; discriminate|].
        destruct (Nat.eqb_spec t sa) as [->|]; [rewrite stg_sa in Ht; discriminate|reflexivity]. }
      assert (Es : forall t, stg t = true -> es_slots (upd_slot (upd_slot st1 sa R) sb R) t = R).
      { intros t Ht. cbn. destruct (stg_cases t Ht) as [->| ->]; [|rewrite Nat.eqb_refl; reflexivity].
        replace (Nat.eqb sa sb) with false by (symmetry; apply Nat.eqb_neq; exact Hsab). rewrite Nat.eqb_refl. reflexivity. }
      split; [|split].
      * apply (wg2_ext _ _ H); try reflexivity; try (intros; reflexivity); try exact (xo_uf _ H); rewrite ?Hr0.
        -- intros m. cbn. exact (xo_mb _ H m).
        -- reflexivity.
        -- apply le_n.
        -- exact Eo.
        -- intros t Ht. rewrite (Es t Ht). cbn [R sl_writer sl_readers]. split; [right; exists ee; rewrite Henv; reflexivity|].
           intros r e [].
      * constructor; [|exact Haw|].
        -- apply (wrel_ext _ _ _ Hw); rewrite ?Hr0; try reflexivity; [exact Eo|exact Haw].
        -- rewrite Hx. split; [exact Hu|]. split; [exact Hk2|]. exists mb'. split; [reflexivity|]. split; [split; reflexivity|].
           right. split; [reflexivity|]. unfold load_done. cbn [mb' mb_phase]. split.
           ++ rewrite Nat.odd_succ, <- Nat.negb_odd, A1. reflexivity.
           ++ split; [repeat split|]. exists ph, cvc. split; [reflexivity|]. split; [cbn; rewrite Nat.eqb_refl; reflexivity|].
              intros t Ht. rewrite (Es t Ht). cbn [R sl_owner sl_proxy sl_writer]. split; [reflexivity|]. split; [reflexivity|].
              unfold cvc, vc_set. rewrite Henv. reflexivity.
      * rewrite Etm. unfold tmeas. cbn. lia.
Qed.

(** ** Every abstract step is safe for the monitor *)
Lemma det_ok : forall st x (P : epoch_state -> Prop), (exists st', epoch_step st x = Some st' /\ P st') ->
  epoch_step_outcome st x <> StepErr /\ forall st', epoch_step st x = Some st' -> P st'.
Proof.
  intros st x P (st1 & S1 & P1). split; [exact (step_not_err _ _ _ S1)|]. intros st' S. rewrite S1 in S. injection S as <-.
  exact P1.
Qed.

Lemma lift_ok : forall st st' a w', wr2 st a -> wrel n vs st' w' -> wfr st st' ->
  (forall t, nth t (waw w') false = true -> stg t = false) -> wr2 st' (mk_wa2 w' (xm a) (xu a)).
Proof. intros st st' a w' [Hw Haw Hm] Hw' F Haw'. constructor; [exact Hw'|exact Haw'|exact (mrel_frame _ _ _ _ F Hm)]. Qed.

Lemma wstep2_sim : forall st a x a', wg2_ok st -> wr2 st a -> wstep2 a x = Some a' ->
  epoch_step_outcome st x <> StepErr /\ forall st', epoch_step st x = Some st' -> wg2_ok st' /\ wr2 st' a'.
Proof.
  intros st a x a' H Ha Hs.
  destruct x; cbn [wstep2] in Hs;
    try (destruct r as [|r]; [|cbn [wstep lift2] in Hs; discriminate]).
  - (* generic store *)
    destruct (stg s) eqn:Hst; [discriminate|]. cbn [wstep lift2] in Hs.
    destruct (slot_free n vs (x1 a) s) eqn:Ef; [|discriminate]. injection Hs as <-.
    apply det_ok. destruct (sim2_write _ _ _ H (r2_w _ _ Ha) Ef Hst) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1).
    intros t Ht. cbn [waw] in Ht. apply nth_set_av in Ht as [Ht|[-> _]]; [exact (r2_aw _ _ Ha t Ht)|exact Hst].
  - (* staging read *)
    destruct (xm a) as [|q [|]|q k] eqn:Hx; try discriminate. destruct (stg s) eqn:Hst; [|discriminate]. injection Hs as <-.
    apply det_ok. destruct (sim_sread _ _ _ _ H Ha Hx Hst) as (st1 & S1 & H1 & Ha1). rewrite Hx in Ha1.
    exists st1. split; [exact S1|split; assumption].
  - cbn [wstep lift2] in Hs. destruct (nat_in_list reg (wregs (x1 a))) eqn:E; [discriminate|]. injection Hs as <-.
    apply det_ok. destruct (sim2_sread _ _ _ H (r2_w _ _ Ha) E) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. destruct a as [w m u]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. destruct (nat_in_list reg (wregs (x1 a))) eqn:E; [discriminate|]. injection Hs as <-.
    apply det_ok. destruct (sim2_swrite _ _ _ H (r2_w _ _ Ha) E) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
  - (* the all-thread fence *)
    destruct elected; cbn [wstep] in Hs; [cbn [lift2] in Hs; discriminate|]. injection Hs as <-.
    apply det_ok. destruct (sim2_fence _ _ H (r2_w _ _ Ha) (r2_aw _ _ Ha)) as (st1 & S1 & H1 & Hw1 & F1 & U1).
    exists st1. split; [exact S1|split; [exact H1|]]. destruct Ha as [Hw Haw [Hu Hm]].
    constructor; [exact Hw1|exact Haw|]. cbn [xm xu]. destruct (mrel_frame _ _ _ _ F1 (conj Hu Hm)) as [_ Hm1].
    split; [rewrite U1; intros _ x []|exact Hm1].
  - (* barrier *)
    cbn [wstep lift2] in Hs. destruct b as [|b]; [|cbn in Hs; discriminate].
    destruct participants as [|[|x] [|y l]]; cbn in Hs; try discriminate.
    destruct (Nat.eqb threads 128) eqn:E; [|discriminate]. apply Nat.eqb_eq in E; subst. injection Hs as <-.
    apply det_ok. destruct (sim2_bar _ _ H (r2_w _ _ Ha)) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. injection Hs as <-.
    apply det_ok. destruct (sim2_wgfence _ _ H (r2_w _ _ Ha)) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - destruct (forallb (fun s => negb (stg s)) smem) eqn:Hng; [|discriminate]. cbn [wstep lift2] in Hs.
    match type of Hs with context [if ?c then _ else _] => destruct c eqn:E; cbn [lift2] in Hs; [|discriminate] end.
    injection Hs as <-.
    apply det_ok. destruct (sim2_issue _ _ _ _ H (r2_w _ _ Ha) Hng E) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. injection Hs as <-.
    apply det_ok. destruct (sim2_commit _ _ H (r2_w _ _ Ha)) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. injection Hs as <-.
    apply det_ok. destruct (sim2_wait _ _ keep H (r2_w _ _ Ha)) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
  - (* mbarrier init *)
    destruct m as [|m]; [|cbn [wstep lift2] in Hs; discriminate].
    destruct arrivals as [|[|arrivals]]; try (cbn [wstep lift2] in Hs; discriminate).
    destruct (xm a) eqn:Hx; try discriminate. injection Hs as <-.
    apply det_ok. exact (sim_minit _ _ H Ha Hx).
  - destruct (xm a) eqn:Hx; try discriminate. injection Hs as <-.
    apply det_ok. exact (sim_finit _ _ _ _ H Ha Hx).
  - (* expect_tx *)
    destruct m as [|m]; [|cbn [wstep lift2] in Hs; discriminate].
    destruct tokens as [|[|[|tokens]]]; try (cbn [wstep lift2] in Hs; discriminate).
    destruct elected; [|cbn [wstep lift2] in Hs; discriminate].
    destruct (xm a) eqn:Hx; try discriminate. injection Hs as <-.
    apply det_ok. exact (sim_expect _ _ _ _ H Ha Hx).
  - (* TMA issue *)
    destruct m as [|m]; [|cbn [wstep lift2] in Hs; discriminate].
    destruct slots as [|s [|s' l]]; try (cbn [wstep lift2] in Hs; discriminate).
    destruct (xm a) as [| |q k] eqn:Hx; try discriminate.
    destruct ((k <? 2) && Nat.eqb s (nth k [sa; sb] 0) && negb (xu a)) eqn:E; [|discriminate]. injection Hs as <-.
    repeat rewrite andb_true_iff in E. destruct E as ((E1 & E2) & E3).
    apply Nat.ltb_lt in E1. apply Nat.eqb_eq in E2. apply negb_true_iff in E3.
    apply det_ok. exact (sim_tissue _ _ _ _ _ H Ha Hx E1 E2 E3).
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
  - (* the wait *)
    destruct m as [|m]; [|cbn [wstep lift2] in Hs; discriminate].
    destruct elected; [cbn [wstep lift2] in Hs; discriminate|].
    destruct (xm a) as [| |q [|[|[|k]]]] eqn:Hx; try discriminate.
    destruct (Bool.eqb parity q) eqn:E; [|discriminate]. apply Bool.eqb_prop in E. subst parity. injection Hs as <-.
    exact (sim_twait _ _ _ H Ha Hx).
  - (* vote store *)
    cbn [wstep lift2] in Hs. destruct elected; [discriminate|].
    match type of Hs with context [if ?c then _ else _] => destruct c eqn:E; cbn [lift2] in Hs; [|discriminate] end.
    apply andb_prop in E as [E Hc]. apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst.
    injection Hs as <-.
    apply det_ok. destruct (sim2_vstore _ _ _ H (r2_w _ _ Ha) Hc) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - (* vote read *)
    cbn [wstep lift2] in Hs. destruct (Nat.eqb s vs && Nat.eqb warps 4) eqn:E; [|discriminate].
    apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst.
    destruct (wv (x1 a)) as [[[g [|]] rd]|] eqn:Ev; try discriminate.
    destruct (Nat.eqb_spec g gen); [subst|discriminate]. injection Hs as <-.
    apply det_ok. destruct (sim2_vread _ _ _ rd H (r2_w _ _ Ha) Ev) as (st1 & S1 & H1 & Hw1 & F1).
    exists st1. split; [exact S1|split; [exact H1|]]. apply (lift_ok _ _ _ _ Ha Hw1 F1). exact (r2_aw _ _ Ha).
  - cbn [wstep lift2] in Hs. discriminate.
  - cbn [wstep lift2] in Hs. discriminate.
Qed.

Fixpoint wrun2 (a : wa2) (l : list epoch_action) : option wa2 :=
  match l with
  | [] => Some a
  | x :: rest => match wstep2 a x with Some a' => wrun2 a' rest | None => None end
  end.

Lemma wrun2_app : forall xs ys a, wrun2 a (xs ++ ys) = match wrun2 a xs with Some a' => wrun2 a' ys | None => None end.
Proof.
  induction xs as [|x xs IH]; intros ys a; cbn; [reflexivity|]. destruct (wstep2 a x); [apply IH|reflexivity].
Qed.

(** Every schedule of a list the abstract machine runs is accepted, wherever the TMA completions fall. *)
Theorem wrun2_solo_mbar_ok : forall l st a, wg2_ok st -> wr2 st a -> wrun2 a l <> None -> solo_mbar_ok st l.
Proof.
  induction l as [|x l IH]; intros st a H Ha Hr;
    remember (tmeas st) as k eqn:Ek; revert st H Ha Ek; induction k as [k IHk] using lt_wf_ind; intros st H Ha Ek;
    constructor; try exact (xo_mb _ H).
  - intros mb Hmb Hlt. destruct (sim_tma _ _ _ H Ha Hmb Hlt) as [E K]. split; [exact E|].
    intros st' S. destruct (K st' S) as (H' & Ha' & Hm). exact (IHk (tmeas st') ltac:(lia) st' H' Ha' eq_refl).
  - intros x' rest E. discriminate.
  - intros mb Hmb Hlt. destruct (sim_tma _ _ _ H Ha Hmb Hlt) as [E K]. split; [exact E|].
    intros st' S. destruct (K st' S) as (H' & Ha' & Hm). exact (IHk (tmeas st') ltac:(lia) st' H' Ha' eq_refl).
  - intros x' rest E. injection E as <- <-. cbn in Hr. destruct (wstep2 a x) as [a'|] eqn:Es; [|contradiction Hr; reflexivity].
    destruct (wstep2_sim _ _ _ _ H Ha Es) as [E K]. split; [exact E|].
    intros st' S. destruct (K st' S) as [H' Ha']. exact (IH st' a' H' Ha' Hr).
Qed.

Definition wa2_0 : wa2 := mk_wa2 (wa0 n) MNone false.

Lemma wr2_init : wr2 (wst0 n) wa2_0.
Proof.
  constructor; cbn [x1 xm xu wa2_0].
  - exact (wrel_init n vs).
  - intros t Ht. cbn in Ht. rewrite nth_repeat_false in Ht. discriminate.
  - split; [intros _ x []|]. cbn. split; [reflexivity|]. split; (split; [reflexivity|left; reflexivity]).
Qed.

Corollary wrun2_bridge_safe : forall l, wrun2 wa2_0 l <> None -> bridge_safe (wst0 n) (solo l).
Proof. intros l Hr. apply solo_mbar_safe. exact (wrun2_solo_mbar_ok l _ _ wg2_ok_init wr2_init Hr). Qed.

End WgTmaOneRole.
