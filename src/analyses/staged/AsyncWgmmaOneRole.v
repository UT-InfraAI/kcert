(** * The one-role [wgmma] ring: an abstract machine for the epoch monitor (KCert #1697, review 038 S1)

    A one-role kernel (one warpgroup of 128 threads, [n] slots) whose actions are generic stores and reads of its
    operand slots, the all-thread [fence.proxy.async], [gpu.barrier] ([ActBarSync 0 [0] 128]), [wgmma.fence],
    [wgmma.mma_async] issues, commits and waits, scalar register accesses, and the block vote through one flag bank
    [vs] (AsyncVoteFlag.v).  This is the [WgmmaTf32Gemm] kernel without TMA: the role rounds its operand words, stores
    them into a stage of the operand ring, fences them to the async proxy, meets at the barrier and issues the stage's
    [wgmma] group; [wgmma.wait_group 1] frees the stage the group before last read.

    As for the [cp.async] ring (AsyncRingOneRole.v) the monitor only needs finite per-slot data for such a role: the
    queue of committed [wgmma] groups and the pending one (exactly as the monitor holds them), the touched registers,
    and per slot whether it was ever stored and whether it is fenced since its last store; for the vote bank, the
    evaluation of its last store, whether a barrier followed that store, and whether a read is not yet followed by
    one.  [wstep] is that abstract machine, [wg_ok] the invariant of the concrete [epoch_state] and [wrel] relates the
    two.  [wstep_sim] proves that an abstract step is a concrete [epoch_step]; [wrun_solo_ok] lifts it to the
    [solo_ok] of spec/target/PtxEpochBridge.v (every schedule of the one-role program is accepted, [solo_safe]). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncEpochBridge AsyncRingOneRole.
Import ListNotations.

Section WgOneRole.
Variable n : nat.
Variable vs : slot_id.
Hypothesis Hvs : vs < n.

Definition wst0 : epoch_state := init_epoch_state 1 n (fun _ => 128).

Notation rs0 st := (es_roles st 0).
Definition wgq (rs : role_state) : list slot_id := concat (map wg_smem_slots (rs_wgmma_queue rs)) ++ rs_wgmma_pending_smem rs.

Definition occ (l : list slot_id) (s : slot_id) : nat := count_occ Nat.eq_dec l s.

Record wg_ok (st : epoch_state) : Prop := {
  wo_nr : es_n_roles st = 1;
  wo_ns : es_n_slots st = n;
  wo_th : forall r, es_role_threads st r = 128;
  wo_mb : forall m, es_mbars st m = None;
  wo_bar : forall b, es_bars st b = None \/ es_bars st b = Some ([0], 128);
  wo_nv : ~ In vs (wgq (rs0 st));
  wo_in : forall s, In s (wgq (rs0 st)) -> sl_owner (es_slots st s) = OwnerWgmma [(0, occ (wgq (rs0 st)) s)];
  wo_out : forall s, ~ In s (wgq (rs0 st)) -> s <> vs -> sl_owner (es_slots st s) = OwnerNone;
  wo_px : forall s, s <> vs -> sl_writer (es_slots st s) <> None -> proxy_generic_ok (sl_proxy (es_slots st s)) = true;
  wo_v : forall fb, sl_owner (es_slots st vs) = OwnerFlag fb ->
           fb_role fb = 0 /\ fb_stamp fb <= length (es_syncs st) /\
           (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st));
  wo_w : forall s r e, sl_writer (es_slots st s) = Some (r, e) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  wo_r : forall s r e, In (r, e) (sl_readers (es_slots st s)) -> r = 0 /\ e <= rs_vc (rs0 st) 0;
  wo_hi : forall s, n <= s -> sl_writer (es_slots st s) = None
}.

Lemma wg_ok_init : wg_ok wst0.
Proof.
  constructor; cbn.
  - reflexivity.
  - reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; left; reflexivity.
  - intros [].
  - intros s [].
  - intros s _ _. reflexivity.
  - intros s _ H. contradiction H. reflexivity.
  - intros fb H. discriminate.
  - intros s r e H. discriminate.
  - intros s r e [].
  - intros s _. reflexivity.
Qed.

(** ** The abstract machine *)
Record wa : Type := mk_wa {
  wq : list wgmma_group; wps : list slot_id; wpr : list reg_id; wt : list reg_id;
  waw : list bool;                      (* the slot was stored *)
  waf : list bool;                      (* the slot is fenced to the async proxy since its last store *)
  wv : option (nat * bool * bool)       (* vote bank: evaluation, a barrier since the store, a read since the last barrier *)
}.

Definition wgq_a (a : wa) : list slot_id := concat (map wg_smem_slots (wq a)) ++ wps a.
Definition wregs (a : wa) : list reg_id := wpr a ++ concat (map wg_regs (wq a)).

Fixpoint clr_av (l : list bool) (s : nat) : list bool :=
  match l, s with
  | [], _ => []
  | _ :: t, 0 => false :: t
  | b :: t, S s' => b :: clr_av t s'
  end.

Definition slot_iss (s : slot_id) : bool := (s <? n) && negb (Nat.eqb s vs).
Definition slot_free (a : wa) (s : slot_id) : bool := (s <? n) && negb (Nat.eqb s vs) && negb (nat_in_list s (wgq_a a)).

Definition wstep (a : wa) (act : epoch_action) : option wa :=
  match act with
  | ActGenericWrite 0 s =>
      if slot_free a s then Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (set_av (waw a) s) (clr_av (waf a) s) (wv a)) else None
  | ActGenericRead 0 s =>
      if slot_free a s && nth s (waw a) false then Some a else None
  | ActFenceProxyAsync 0 false => Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waw a) (wv a))
  | ActBarSync b ps t =>
      if Nat.eqb b 0 && (match ps with [0] => true | _ => false end) && Nat.eqb t 128
      then Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a)
                  (match wv a with Some (g, _, _) => Some (g, true, false) | None => None end))
      else None
  | ActWgmmaFence 0 => Some (mk_wa (wq a) (wps a) (wpr a) [] (waw a) (waf a) (wv a))
  | ActWgmmaIssue 0 smem regs =>
      if forallb (fun s => slot_iss s && nth s (waw a) false && nth s (waf a) false) smem && nodupb smem &&
         forallb (fun r => negb (nat_in_list r (wt a))) regs
      then Some (mk_wa (wq a) (smem ++ wps a) (regs ++ wpr a) (wt a) (waw a) (waf a) (wv a)) else None
  | ActWgmmaCommit 0 => Some (mk_wa (wq a ++ [mk_wgmma_group (wps a) (wpr a)]) [] [] (wt a) (waw a) (waf a) (wv a))
  | ActWgmmaWait 0 k => Some (mk_wa (skipn (length (wq a) - k) (wq a)) (wps a) (wpr a) (wt a) (waw a) (waf a) (wv a))
  | ActScalarRegRead 0 r => if nat_in_list r (wregs a) then None else Some a
  | ActScalarRegWrite 0 r =>
      if nat_in_list r (wregs a) then None
      else Some (mk_wa (wq a) (wps a) (wpr a) (nat_list_add r (wt a)) (waw a) (waf a) (wv a))
  | ActVoteStore 0 s warps gen false =>
      if Nat.eqb s vs && Nat.eqb warps 4 &&
         (match wv a with None => true | Some (g, _, rd) => (g <? gen) && negb rd end)
      then Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (gen, false, false))) else None
  | ActVoteRead 0 s warps gen =>
      if Nat.eqb s vs && Nat.eqb warps 4 then
        match wv a with
        | Some (g, true, _) => if Nat.eqb g gen then Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (g, true, true))) else None
        | _ => None
        end
      else None
  | _ => None
  end.

Definition wa0 : wa := mk_wa [] [] [] [] (repeat false n) (repeat false n) None.

Definition vrel (st : epoch_state) (v : option (nat * bool * bool)) : Prop :=
  match v with
  | None => sl_owner (es_slots st vs) = OwnerNone /\ sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = []
  | Some (g, sy, rd) =>
      exists fb, sl_owner (es_slots st vs) = OwnerFlag fb /\ fb_gen fb = g /\
        sl_writer (es_slots st vs) = None /\ sl_readers (es_slots st vs) = [] /\
        (sy = true -> synced_since (es_syncs st) (fb_stamp fb) 0 0 = true) /\
        (rd = false -> forall rr k, In (rr, k) (fb_readers fb) -> synced_since (es_syncs st) k 0 0 = true)
  end.

Record wrel (st : epoch_state) (a : wa) : Prop := {
  wr_q : rs_wgmma_queue (rs0 st) = wq a;
  wr_ps : rs_wgmma_pending_smem (rs0 st) = wps a;
  wr_pr : rs_wgmma_pending_regs (rs0 st) = wpr a;
  wr_t : rs_wgmma_touched_regs (rs0 st) = wt a;
  wr_lw : length (waw a) = n;
  wr_lf : length (waf a) = n;
  wr_w : forall s, nth s (waw a) false = true -> sl_writer (es_slots st s) <> None;
  wr_wv : nth vs (waw a) false = false;
  wr_f : forall s, nth s (waf a) false = true -> nth s (waw a) false = true /\ sl_proxy (es_slots st s) = VisBoth;
  wr_v : vrel st (wv a)
}.

Lemma nth_repeat_false : forall m s, nth s (repeat false m) false = false.
Proof. induction m as [|m IH]; intros [|s]; cbn; try reflexivity. apply IH. Qed.

Lemma wrel_init : wrel wst0 wa0.
Proof.
  constructor; cbn; try reflexivity.
  - apply repeat_length.
  - apply repeat_length.
  - intros s H. rewrite nth_repeat_false in H. discriminate.
  - apply nth_repeat_false.
  - intros s H. rewrite nth_repeat_false in H. discriminate.
  - repeat split.
Qed.

Lemma wgq_rel : forall st a, wrel st a -> wgq (rs0 st) = wgq_a a.
Proof. intros st a H. unfold wgq, wgq_a. rewrite (wr_q _ _ H), (wr_ps _ _ H). reflexivity. Qed.

Lemma nat_in_list_app : forall x l1 l2, nat_in_list x (l1 ++ l2) = nat_in_list x l1 || nat_in_list x l2.
Proof. intros x l1 l2. unfold nat_in_list. apply existsb_app. Qed.

Lemma reg_queue_concat : forall r q, reg_in_wgmma_queue r q = nat_in_list r (concat (map wg_regs q)).
Proof.
  intros r q. induction q as [|g q IH]; [reflexivity|]. cbn [reg_in_wgmma_queue existsb map concat].
  rewrite nat_in_list_app. unfold reg_in_wgmma_queue in IH. rewrite IH. reflexivity.
Qed.

Lemma reg_rel : forall st a r, wrel st a -> reg_in_flight (rs0 st) r = nat_in_list r (wregs a).
Proof.
  intros st a r H. unfold reg_in_flight, wregs. rewrite (wr_pr _ _ H), (wr_q _ _ H), nat_in_list_app, reg_queue_concat.
  reflexivity.
Qed.

Lemma nth_clr_av : forall l s t, nth t (clr_av l s) false = true <-> nth t l false = true /\ t <> s.
Proof.
  induction l as [|b l IH]; intros s t.
  - destruct t; cbn; split; [intros H; discriminate|intros [H _]; discriminate|intros H; discriminate|intros [H _]; discriminate].
  - destruct s as [|s]; destruct t as [|t]; cbn.
    + split; [intros H; discriminate|intros [_ H]; contradiction H; reflexivity].
    + split; [intros H; split; [exact H|discriminate]|intros [H _]; exact H].
    + split; [intros H; split; [exact H|discriminate]|intros [H _]; exact H].
    + rewrite IH. split; intros [H1 H2]; (split; [exact H1|]); intros E; apply H2; [injection E as E; exact E|subst; reflexivity].
Qed.

Lemma length_clr_av : forall l s, length (clr_av l s) = length l.
Proof. induction l as [|b l IH]; intros [|s]; cbn; try reflexivity; rewrite IH; reflexivity. Qed.

Lemma length_set_av' : forall l s, length (set_av l s) = length l.
Proof. induction l as [|b l IH]; intros [|s]; cbn; try reflexivity; rewrite IH; reflexivity. Qed.

Lemma vrel_frame : forall st st' v, es_slots st' vs = es_slots st vs -> es_syncs st' = es_syncs st -> vrel st v -> vrel st' v.
Proof.
  intros st st' [[[g sy] rd]|] Hs Hy H; cbn in H |- *; rewrite Hs, ?Hy; exact H.
Qed.

(** *** Facts used by the simulation *)
Lemma wg_wf : forall st x, wg_ok st -> act_shape_ok st x = true -> act_wf st x = true.
Proof.
  intros st x H Hs. unfold act_wf, roles_layout_ok. rewrite Hs, andb_true_r.
  rewrite (wo_nr _ H). unfold layout_okb. cbn. rewrite (wo_th _ H 0). reflexivity.
Qed.

Lemma wg_wgok : forall st, wg_ok st -> role_wg_okb st 0 = true.
Proof. intros st H. unfold role_wg_okb, role_start, role_threads_sum. cbn. rewrite (wo_th _ H 0). reflexivity. Qed.

Lemma wg_role0 : forall st, wg_ok st -> role_ok st 0 = true.
Proof. intros st H. unfold role_ok. rewrite (wo_nr _ H). reflexivity. Qed.

Lemma wg_slot : forall st s, wg_ok st -> s < n -> slot_ok st s = true.
Proof. intros st s H Hs. unfold slot_ok. rewrite (wo_ns _ H). apply Nat.ltb_lt. exact Hs. Qed.

Lemma slot_free_spec : forall a s, slot_free a s = true -> s < n /\ s <> vs /\ ~ In s (wgq_a a).
Proof.
  intros a s H. unfold slot_free in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  split; [apply Nat.ltb_lt; exact H1|]. split.
  - intros E. subst. rewrite Nat.eqb_refl in H2. discriminate.
  - apply nat_in_list_false. apply negb_true_iff. exact H3.
Qed.

Lemma writable_free : forall st s, wg_ok st -> ~ In s (wgq (rs0 st)) -> s <> vs ->
  slot_writable_by (rs_vc (rs0 st)) (es_slots st s) = true.
Proof.
  intros st s H Hq Hv. unfold slot_writable_by, slot_writer_happens_before, slot_readers_happen_before.
  rewrite (wo_out _ H s Hq Hv). cbn. apply andb_true_intro. split.
  - destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew; [|reflexivity].
    destruct (wo_w _ H _ _ _ Ew) as [-> He]. apply Nat.leb_le. exact He.
  - apply forallb_forall. intros [r e] Hin. destruct (wo_r _ H _ _ _ Hin) as [-> He]. apply Nat.leb_le. exact He.
Qed.

Lemma visible_written : forall st s, wg_ok st -> sl_writer (es_slots st s) <> None ->
  slot_has_visible_writer (rs_vc (rs0 st)) (es_slots st s) = true.
Proof.
  intros st s H Hw. unfold slot_has_visible_writer. destruct (sl_writer (es_slots st s)) as [[r e]|] eqn:Ew.
  - destruct (wo_w _ H _ _ _ Ew) as [-> He]. apply Nat.leb_le. exact He.
  - contradiction Hw. reflexivity.
Qed.

(** A fold that updates each slot of a duplicate-free list once, from the slot as the fold finds it. *)
Definition upd_f (F : slot_id -> slot_record -> option slot_record) (acc : epoch_state) (s : slot_id) : epoch_state :=
  match F s (es_slots acc s) with Some sl => upd_slot acc s sl | None => acc end.

Lemma upd_fold : forall F l st, NoDup l ->
  let st' := fold_left (upd_f F) l st in
  (forall t, es_slots st' t = if nat_in_list t l then match F t (es_slots st t) with Some sl => sl | None => es_slots st t end
                              else es_slots st t) /\
  es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
  es_roles st' = es_roles st /\ es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\
  es_syncs st' = es_syncs st /\ es_unfenced st' = es_unfenced st /\ es_mbar_ids st' = es_mbar_ids st.
Proof.
  intros F l. induction l as [|x l IH]; intros st Hnd; cbn [fold_left].
  - split; [intros t; reflexivity|]. repeat split.
  - inversion Hnd as [|? ? Hx Hnd']; subst.
    destruct (IH (upd_f F st x) Hnd') as (Hs & A & B & C & D & E & G & I & J & K).
    assert (Hxs : forall t, es_slots (upd_f F st x) t = if Nat.eqb t x then match F x (es_slots st x) with Some sl => sl | None => es_slots st x end else es_slots st t).
    { intros t. unfold upd_f. destruct (F x (es_slots st x)) as [sl|] eqn:EF; cbn; [reflexivity|].
      destruct (Nat.eqb_spec t x); [subst; reflexivity|reflexivity]. }
    assert (Hfr : es_n_roles (upd_f F st x) = es_n_roles st /\ es_n_slots (upd_f F st x) = es_n_slots st /\
                  es_role_threads (upd_f F st x) = es_role_threads st /\ es_roles (upd_f F st x) = es_roles st /\
                  es_mbars (upd_f F st x) = es_mbars st /\ es_bars (upd_f F st x) = es_bars st /\
                  es_syncs (upd_f F st x) = es_syncs st /\ es_unfenced (upd_f F st x) = es_unfenced st /\
                  es_mbar_ids (upd_f F st x) = es_mbar_ids st)
      by (unfold upd_f; destruct (F x (es_slots st x)); repeat split).
    destruct Hfr as (A' & B' & C' & D' & E' & G' & I' & J' & K').
    split; [|repeat split; congruence].
    intros t. rewrite Hs, Hxs. cbn [nat_in_list existsb].
    destruct (Nat.eqb_spec t x) as [->|Hne].
    + assert (Hn : nat_in_list x l = false) by (destruct (nat_in_list x l) eqn:E0; [apply nat_in_list_true_iff in E0; contradiction|reflexivity]).
      rewrite ?Hn, ?Nat.eqb_refl; cbn; rewrite ?Hn, ?Nat.eqb_refl; reflexivity.
    + assert (E1 : (x =? t) = false) by (apply Nat.eqb_neq; congruence).
      rewrite ?E1; cbn; rewrite ?E1; cbn. unfold nat_in_list in *. destruct (existsb (Nat.eqb t) l); reflexivity.
Qed.

Lemma fold_left_ext' : forall (A B : Type) (f g : A -> B -> A) l a, (forall x y, f x y = g x y) -> fold_left f l a = fold_left g l a.
Proof. intros A B f g l. induction l as [|y l IH]; intros a H; cbn; [reflexivity|]. rewrite H. apply IH. exact H. Qed.

Ltac wf_rw H := unfold epoch_step;
  match goal with |- context [act_wf ?s ?x] =>
    replace (act_wf s x) with true by (symmetry; apply wg_wf; [exact H|];
      unfold act_shape_ok; rewrite ?(wg_role0 _ H), ?(wg_wgok _ H); cbn [andb];
      repeat first [reflexivity | rewrite (wg_slot _ _ H) by assumption | apply andb_true_intro; split])
  end.

(** *** Generic store *)
Lemma sim_wwrite : forall st a s, wg_ok st -> wrel st a -> slot_free a s = true ->
  exists st', epoch_step st (ActGenericWrite 0 s) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (set_av (waw a) s) (clr_av (waf a) s) (wv a)).
Proof.
  intros st a s H Ha Hf. destruct (slot_free_spec _ _ Hf) as (Hs & Hv & Hq). rewrite <- (wgq_rel _ _ Ha) in Hq.
  pose proof (writable_free _ _ H Hq Hv) as Hwr.
  eexists. split.
  { wf_rw H. cbn [epoch_step_core]. rewrite Hwr. reflexivity. }
  assert (Hr0 : forall st0 sl, rs0 (upd_slot (upd_role st0 0 (set_role_vc (rs0 st0) (vc_inc 0 (rs_vc (rs0 st0))))) s sl) =
                  set_role_vc (rs0 st0) (vc_inc 0 (rs_vc (rs0 st0)))) by reflexivity.
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_slot upd_role];
      rewrite ?Hr0; cbn [Nat.eqb rs_wgmma_queue rs_wgmma_pending_smem set_role_vc rs_vc].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; contradiction|exact (wo_in _ H t Ht)].
    + intros t Ht Htv. destruct (Nat.eqb_spec t s); [reflexivity|exact (wo_out _ H t Ht Htv)].
    + intros t Htv Hw. destruct (Nat.eqb_spec t s); [reflexivity|exact (wo_px _ H t Htv Hw)].
    + intros fb Hfb. destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|exact (wo_v _ H fb Hfb)].
    + intros t r e Hw. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s).
      * injection Hw as <- <-. split; [reflexivity|]. cbn. lia.
      * destruct (wo_w _ H _ _ _ Hw) as [-> He]. split; [reflexivity|lia].
    + intros t r e Hr. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s); [destruct Hr|].
      destruct (wo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; lia|exact (wo_hi _ H t Ht)].
  - constructor; cbn [wq wps wpr wt waw waf wv es_slots upd_slot upd_role es_roles Nat.eqb]; rewrite ?Hr0; cbn [set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + rewrite length_set_av'. exact (wr_lw _ _ Ha).
    + rewrite length_clr_av. exact (wr_lf _ _ Ha).
    + intros t Ht. destruct (Nat.eqb_spec t s); [discriminate|]. apply nth_set_av in Ht as [Ht|[E _]]; [|contradiction].
      exact (wr_w _ _ Ha t Ht).
    + destruct (nth vs (set_av (waw a) s) false) eqn:E; [|reflexivity].
      apply nth_set_av in E as [E|[E _]]; [rewrite (wr_wv _ _ Ha) in E; discriminate|exfalso; exact (Hv (eq_sym E))].
    + intros t Ht. apply nth_clr_av in Ht as [Ht Hts]. destruct (wr_f _ _ Ha t Ht) as [Hw Hp].
      split; [apply nth_set_av; left; exact Hw|]. destruct (Nat.eqb_spec t s); [contradiction|exact Hp].
    + apply (vrel_frame st); [cbn; destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|reflexivity]|reflexivity|exact (wr_v _ _ Ha)].
Qed.

(** *** Generic read *)
Lemma sim_wread : forall st a s, wg_ok st -> wrel st a -> slot_free a s = true -> nth s (waw a) false = true ->
  exists st', epoch_step st (ActGenericRead 0 s) = Some st' /\ wg_ok st' /\ wrel st' a.
Proof.
  intros st a s H Ha Hf Hwa. destruct (slot_free_spec _ _ Hf) as (Hs & Hv & Hq). rewrite <- (wgq_rel _ _ Ha) in Hq.
  pose proof (wr_w _ _ Ha s Hwa) as Hw.
  assert (Hok : proxy_generic_ok (sl_proxy (es_slots st s)) && slot_owner_allows_generic_read (sl_owner (es_slots st s)) &&
                slot_has_visible_writer (rs_vc (rs0 st)) (es_slots st s) = true).
  { rewrite (wo_px _ H s Hv Hw), (wo_out _ H s Hq Hv), (visible_written _ _ H Hw). reflexivity. }
  eexists. split.
  { wf_rw H. cbn [epoch_step_core]. rewrite Hok. reflexivity. }
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_slot upd_role set_unfenced Nat.eqb];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem set_role_vc rs_vc].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; contradiction|exact (wo_in _ H t Ht)].
    + intros t Ht Htv. destruct (Nat.eqb_spec t s); [subst; exact (wo_out _ H _ Hq Hv)|exact (wo_out _ H t Ht Htv)].
    + intros t Htv Hw'. destruct (Nat.eqb_spec t s); [subst; exact (wo_px _ H _ Hv Hw)|exact (wo_px _ H t Htv Hw')].
    + intros fb Hfb. destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|exact (wo_v _ H fb Hfb)].
    + intros t r e Hw'. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s); [subst|];
        destruct (wo_w _ H _ _ _ Hw') as [-> He]; split; [reflexivity|lia|reflexivity|lia].
    + intros t r e Hr. unfold vc_inc. cbn. destruct (Nat.eqb_spec t s).
      * subst. revert r e Hr. apply pair_add_bound; [|unfold vc_inc; cbn; lia].
        intros x y Hin. destruct (wo_r _ H _ _ _ Hin) as [-> He]. split; [reflexivity|lia].
      * destruct (wo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|lia].
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; lia|exact (wo_hi _ H t Ht)].
  - constructor; cbn [es_slots upd_slot upd_role set_unfenced es_roles Nat.eqb]; cbn [set_role_vc rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + intros t Ht. destruct (Nat.eqb_spec t s); [subst; exact Hw|exact (wr_w _ _ Ha t Ht)].
    + exact (wr_wv _ _ Ha).
    + intros t Ht. destruct (wr_f _ _ Ha t Ht) as [Hw' Hp]. split; [exact Hw'|].
      destruct (Nat.eqb_spec t s); [subst; exact Hp|exact Hp].
    + apply (vrel_frame st); [cbn; destruct (Nat.eqb_spec vs s); [subst; contradiction Hv; reflexivity|reflexivity]|reflexivity|exact (wr_v _ _ Ha)].
Qed.

(** *** [wgmma.fence], commit, scalar registers *)
Lemma sim_wgfence : forall st a, wg_ok st -> wrel st a ->
  exists st', epoch_step st (ActWgmmaFence 0) = Some st' /\ wg_ok st' /\ wrel st' (mk_wa (wq a) (wps a) (wpr a) [] (waw a) (waf a) (wv a)).
Proof.
  intros st a H Ha. eexists. split; [wf_rw H; reflexivity|].
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_role Nat.eqb];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_vc].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + exact (wo_in _ H).
    + exact (wo_out _ H).
    + exact (wo_px _ H).
    + exact (wo_v _ H).
    + exact (wo_w _ H).
    + exact (wo_r _ H).
    + exact (wo_hi _ H).
  - constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + reflexivity.
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + exact (wr_w _ _ Ha).
    + exact (wr_wv _ _ Ha).
    + exact (wr_f _ _ Ha).
    + exact (vrel_frame st _ _ eq_refl eq_refl (wr_v _ _ Ha)).
Qed.

Lemma sim_wcommit : forall st a, wg_ok st -> wrel st a ->
  exists st', epoch_step st (ActWgmmaCommit 0) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a ++ [mk_wgmma_group (wps a) (wpr a)]) [] [] (wt a) (waw a) (waf a) (wv a)).
Proof.
  intros st a H Ha. eexists. split; [wf_rw H; reflexivity|].
  assert (Hg : wgq (mk_role_state (rs_vc (rs0 st)) (rs_cp_queue (rs0 st)) (rs_cp_pending (rs0 st))
                 (rs_wgmma_queue (rs0 st) ++ [mk_wgmma_group (rs_wgmma_pending_smem (rs0 st)) (rs_wgmma_pending_regs (rs0 st))])
                 [] [] (rs_wgmma_touched_regs (rs0 st)) (rs_bulk_queue (rs0 st)) (rs_bulk_pending (rs0 st))) = wgq (rs0 st)).
  { unfold wgq. cbn. rewrite map_app, concat_app. cbn. rewrite !app_nil_r. reflexivity. }
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_role Nat.eqb];
      rewrite ?Hg; cbn [rs_vc].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + exact (wo_in _ H).
    + exact (wo_out _ H).
    + exact (wo_px _ H).
    + exact (wo_v _ H).
    + exact (wo_w _ H).
    + exact (wo_r _ H).
    + exact (wo_hi _ H).
  - constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + rewrite (wr_q _ _ Ha), (wr_ps _ _ Ha), (wr_pr _ _ Ha). reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + exact (wr_w _ _ Ha).
    + exact (wr_wv _ _ Ha).
    + exact (wr_f _ _ Ha).
    + exact (vrel_frame st _ _ eq_refl eq_refl (wr_v _ _ Ha)).
Qed.

Lemma sim_wsread : forall st a r, wg_ok st -> wrel st a -> nat_in_list r (wregs a) = false ->
  exists st', epoch_step st (ActScalarRegRead 0 r) = Some st' /\ wg_ok st' /\ wrel st' a.
Proof.
  intros st a r H Ha Hr. exists st. split; [|split; assumption].
  wf_rw H. cbn [epoch_step_core]. rewrite (reg_rel _ _ _ Ha), Hr. reflexivity.
Qed.

Lemma sim_wswrite : forall st a r, wg_ok st -> wrel st a -> nat_in_list r (wregs a) = false ->
  exists st', epoch_step st (ActScalarRegWrite 0 r) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (wps a) (wpr a) (nat_list_add r (wt a)) (waw a) (waf a) (wv a)).
Proof.
  intros st a r H Ha Hr. eexists. split.
  { wf_rw H. cbn [epoch_step_core]. rewrite (reg_rel _ _ _ Ha), Hr. reflexivity. }
  split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_role Nat.eqb];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_vc].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + exact (wo_in _ H).
    + exact (wo_out _ H).
    + exact (wo_px _ H).
    + exact (wo_v _ H).
    + exact (wo_w _ H).
    + exact (wo_r _ H).
    + exact (wo_hi _ H).
  - constructor; cbn [es_slots upd_role es_roles Nat.eqb wq wps wpr wt waw waf wv];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + rewrite (wr_t _ _ Ha). reflexivity.
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + exact (wr_w _ _ Ha).
    + exact (wr_wv _ _ Ha).
    + exact (wr_f _ _ Ha).
    + exact (vrel_frame st _ _ eq_refl eq_refl (wr_v _ _ Ha)).
Qed.


(** *** The all-thread proxy fence *)
Definition fence_F (vc : vclock) (s : slot_id) (sl : slot_record) : option slot_record :=
  match sl_proxy sl, sl_writer sl with
  | VisGeneric, Some (wr, we) =>
      if Nat.eqb wr 0 && vc_happens_after vc wr we
      then Some (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else None
  | _, _ => None
  end.

Lemma fence_fold_eq : forall vc l st,
  fold_left (fun acc s =>
    let sl := es_slots acc s in
    match sl_proxy sl, sl_writer sl with
    | VisGeneric, Some (wr, we) =>
        if Nat.eqb wr 0 && vc_happens_after vc wr we
        then upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl)) else acc
    | _, _ => acc
    end) l st = fold_left (upd_f (fence_F vc)) l st.
Proof.
  intros vc l st. apply fold_left_ext'. intros acc s. unfold upd_f, fence_F.
  destruct (sl_proxy (es_slots acc s)); try reflexivity.
  destruct (sl_writer (es_slots acc s)) as [[wr we]|]; [|reflexivity].
  destruct (Nat.eqb wr 0 && vc_happens_after vc wr we); reflexivity.
Qed.

Lemma fence_F_frame : forall vc s sl sl', fence_F vc s sl = Some sl' ->
  sl_writer sl' = sl_writer sl /\ sl_readers sl' = sl_readers sl /\ sl_owner sl' = sl_owner sl /\ sl_proxy sl' = VisBoth.
Proof.
  intros vc s sl sl' E. unfold fence_F in E. destruct (sl_proxy sl); try discriminate.
  destruct (sl_writer sl) as [[wr we]|] eqn:Ew; [|discriminate].
  destruct (Nat.eqb wr 0 && vc_happens_after vc wr we); [|discriminate]. injection E as <-. cbn. auto.
Qed.

Lemma sim_wfence : forall st a, wg_ok st -> wrel st a ->
  exists st', epoch_step st (ActFenceProxyAsync 0 false) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waw a) (wv a)).
Proof.
  intros st a H Ha.
  eexists. split; [wf_rw H; cbn [epoch_step_core]; reflexivity|].
  rewrite fence_fold_eq.
  set (vc := rs_vc (rs0 st)).
  pose proof (upd_fold (fence_F vc) (seq 0 (es_n_slots st)) st (seq_NoDup _ _)) as (Hs & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
  set (st1 := fold_left (upd_f (fence_F vc)) (seq 0 (es_n_slots st)) st) in *.
  assert (Hsl : forall t, es_slots st1 t = match fence_F vc t (es_slots st t) with Some sl => sl | None => es_slots st t end).
  { intros t. rewrite Hs. destruct (nat_in_list t (seq 0 (es_n_slots st))) eqn:E; [reflexivity|].
    destruct (Nat.lt_ge_cases t n) as [L|L].
    - exfalso. apply nat_in_list_false in E. apply E. apply in_seq. rewrite (wo_ns _ H). lia.
    - unfold fence_F. rewrite (wo_hi _ H t L). destruct (sl_proxy (es_slots st t)); reflexivity. }
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_readers (es_slots st1 t) = sl_readers (es_slots st t) /\
                          sl_owner (es_slots st1 t) = sl_owner (es_slots st t)).
  { intros t. rewrite Hsl. destruct (fence_F vc t (es_slots st t)) as [sl|] eqn:E; [|auto].
    destruct (fence_F_frame _ _ _ _ E) as (A & B & C & _). auto. }
  assert (Hvs1 : es_slots st1 vs = es_slots st vs).
  { rewrite Hsl. unfold fence_F. destruct (wv a) as [[[g sy] rd]|] eqn:Ev; pose proof (wr_v _ _ Ha) as Hv; rewrite Ev in Hv; cbn in Hv.
    - destruct Hv as (fb & _ & _ & Hw & _). rewrite Hw. destruct (sl_proxy (es_slots st vs)); reflexivity.
    - destruct Hv as (_ & Hw & _). rewrite Hw. destruct (sl_proxy (es_slots st vs)); reflexivity. }
  cbn [set_unfenced es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs].
  assert (Hr1 : rs0 st1 = rs0 st) by (rewrite F4; reflexivity).
  split.
  - constructor; unfold set_unfenced; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs]; rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7.
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + intros t Ht. rewrite (proj2 (proj2 (Hfr t))). exact (wo_in _ H t Ht).
    + intros t Ht Htv. rewrite (proj2 (proj2 (Hfr t))). exact (wo_out _ H t Ht Htv).
    + intros t Htv Hw. rewrite Hsl in Hw |- *. destruct (fence_F vc t (es_slots st t)) as [sl|] eqn:E.
      * destruct (fence_F_frame _ _ _ _ E) as (_ & _ & _ & ->). reflexivity.
      * exact (wo_px _ H t Htv Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (wo_v _ H fb Hfb).
    + intros t r e Hw. rewrite (proj1 (Hfr t)) in Hw. exact (wo_w _ H _ _ _ Hw).
    + intros t r e Hr. rewrite (proj1 (proj2 (Hfr t))) in Hr. exact (wo_r _ H _ _ _ Hr).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wo_hi _ H t Ht).
  - constructor; unfold set_unfenced; cbn [es_slots es_roles es_syncs wq wps wpr wt waw waf wv]; rewrite ?Hr1.
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ Ha t Ht).
    + exact (wr_wv _ _ Ha).
    + intros t Ht. split; [exact Ht|]. pose proof (wr_w _ _ Ha t Ht) as Hw.
      assert (Htv : t <> vs) by (intros ->; rewrite (wr_wv _ _ Ha) in Ht; discriminate).
      pose proof (wo_px _ H t Htv Hw) as Hp.
      rewrite Hsl. unfold fence_F. destruct (sl_writer (es_slots st t)) as [[wr we]|] eqn:Ew; [|contradiction Hw; reflexivity].
      destruct (wo_w _ H _ _ _ Ew) as [-> He].
      destruct (sl_proxy (es_slots st t)) eqn:Ep; try discriminate.
      * replace (Nat.eqb 0 0 && vc_happens_after vc 0 we) with true by (symmetry; apply Nat.leb_le; exact He). reflexivity.
      * rewrite Ep. reflexivity.
    + apply (vrel_frame st); [exact Hvs1|exact F7|exact (wr_v _ _ Ha)].
Qed.

(** *** Barrier *)
Lemma synced_head : forall log k, k <= length log -> synced_since ([0] :: log) k 0 0 = true.
Proof.
  intros log k Hk. unfold synced_since.
  change (length ([0] :: log)) with (S (length log)).
  rewrite (Nat.sub_succ_l k (length log) Hk). reflexivity.
Qed.

Lemma synced_cons : forall log k x, synced_since log k 0 0 = true -> synced_since (x :: log) k 0 0 = true.
Proof.
  intros log k x H. unfold synced_since in *. apply existsb_exists in H as (ps & Hin & Hp).
  apply existsb_exists. exists ps. split; [|exact Hp].
  destruct (Nat.le_gt_cases k (length log)) as [L|L].
  - change (length (x :: log)) with (S (length log)).
    rewrite (Nat.sub_succ_l k (length log) L). cbn [firstn]. right. exact Hin.
  - replace (length log - k) with 0 in Hin by lia. destruct Hin.
Qed.

Lemma sim_wbar : forall st a, wg_ok st -> wrel st a ->
  exists st', epoch_step st (ActBarSync 0 [0] 128) = Some st' /\ wg_ok st' /\
    wrel st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a)
                (match wv a with Some (g, _, _) => Some (g, true, false) | None => None end)).
Proof.
  intros st a H Ha.
  assert (Hwf : act_wf st (ActBarSync 0 [0] 128) = true).
  { apply wg_wf; [exact H|]. unfold act_shape_ok, role_ok, role_threads_sum. cbn.
    rewrite (wo_nr _ H), (wo_th _ H 0). reflexivity. }
  assert (Hb : bar_ok st 0 [0] 128 = true).
  { destruct (wo_bar _ H 0) as [E|E]; [apply bar_ok_fresh|apply bar_ok_bound_same]; exact E. }
  eexists. split.
  { unfold epoch_step. rewrite Hwf. cbn [epoch_step_core]. rewrite Hb. reflexivity. }
  assert (Hbb : forall b, es_bars (bar_bind st 0 [0] 128) b = None \/ es_bars (bar_bind st 0 [0] 128) b = Some ([0], 128)).
  { intros b. rewrite bar_bind_bars. destruct (Nat.eqb b 0) eqn:E; [|exact (wo_bar _ H b)].
    apply Nat.eqb_eq in E; subst. destruct (wo_bar _ H 0) as [E|E]; rewrite E; right; reflexivity. }
  assert (Hsl : es_slots (bar_bind st 0 [0] 128) = es_slots st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hro : es_roles (bar_bind st 0 [0] 128) = es_roles st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hsy : es_syncs (bar_bind st 0 [0] 128) = es_syncs st) by (unfold bar_bind; destruct (es_bars st 0); reflexivity).
  assert (Hfr : es_n_roles (bar_bind st 0 [0] 128) = es_n_roles st /\ es_n_slots (bar_bind st 0 [0] 128) = es_n_slots st /\
                es_role_threads (bar_bind st 0 [0] 128) = es_role_threads st /\ es_mbars (bar_bind st 0 [0] 128) = es_mbars st)
    by (unfold bar_bind; destruct (es_bars st 0); repeat split).
  destruct Hfr as (F1 & F2 & F3 & F4).
  set (sb := bar_bind st 0 [0] 128) in *. clearbody sb.
  cbn [bar_sync_apply fold_left log_sync upd_role es_roles es_slots es_n_roles es_n_slots es_role_threads es_mbars es_bars es_syncs Nat.eqb].
  rewrite Hro; rewrite ?Hsy.
  split.
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn.
    + rewrite F1. exact (wo_nr _ H).
    + rewrite F2. exact (wo_ns _ H).
    + rewrite F3. exact (wo_th _ H).
    + rewrite F4. exact (wo_mb _ H).
    + exact Hbb.
    + exact (wo_nv _ H).
    + rewrite Hsl. exact (wo_in _ H).
    + rewrite Hsl. exact (wo_out _ H).
    + rewrite Hsl. exact (wo_px _ H).
    + rewrite Hsl, ?Hsy. intros fb Hfb. destruct (wo_v _ H fb Hfb) as (A & B & C). split; [exact A|]. split; [lia|].
      intros rr k Hin. destruct (C rr k Hin). split; [assumption|lia].
    + rewrite Hsl. intros t r e Hw. destruct (wo_w _ H _ _ _ Hw) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + rewrite Hsl. intros t r e Hr. destruct (wo_r _ H _ _ _ Hr) as [-> He]. split; [reflexivity|].
      unfold vc_join, vc_empty, vc_inc. cbn. lia.
    + rewrite Hsl. exact (wo_hi _ H).
  - constructor; unfold upd_role, log_sync, set_role_vc; cbn [es_slots es_roles es_syncs wq wps wpr wt waw waf wv Nat.eqb];
      cbn [rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs]; rewrite ?Hsl.
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + exact (wr_w _ _ Ha).
    + exact (wr_wv _ _ Ha).
    + exact (wr_f _ _ Ha).
    + pose proof (wr_v _ _ Ha) as Hv. destruct (wv a) as [[[g sy] rd]|]; cbn in Hv |- *; rewrite ?Hsl; [|exact Hv].
      destruct Hv as (fb & Ho & Hg & Hw & Hr & _ & _). exists fb.
      destruct (wo_v _ H fb Ho) as (_ & Hst & Hrd).
      repeat split; try assumption.
      * intros _. apply synced_head. rewrite Hsy. exact Hst.
      * intros _ rr k Hin. apply synced_head. rewrite Hsy. exact (proj2 (Hrd rr k Hin)).
Qed.

(** *** [wgmma.mma_async] issue *)
Lemma nodupb_NoDup' : forall xs, nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intros H; [constructor|]. cbn in H. apply andb_prop in H as [H1 H2].
  constructor; [apply nat_in_list_false; apply negb_true_iff; exact H1|exact (IH H2)].
Qed.

Lemma occ_app : forall l1 l2 t, occ (l1 ++ l2) t = occ l1 t + occ l2 t.
Proof. intros. unfold occ. apply count_occ_app. Qed.

Lemma occ_not_in : forall l t, ~ In t l -> occ l t = 0.
Proof. intros l t H. unfold occ. apply count_occ_not_In. exact H. Qed.

Lemma occ_pos : forall l t, In t l -> 0 < occ l t.
Proof. intros l t H. unfold occ. apply count_occ_In. exact H. Qed.

Lemma occ_nodup : forall l t, NoDup l -> In t l -> occ l t = 1.
Proof. intros l t Hn H. unfold occ. apply (proj1 (NoDup_count_occ' Nat.eq_dec l) Hn). exact H. Qed.

Lemma wg_owner_ok : forall st s, wg_ok st -> s <> vs -> slot_owner_allows_wgmma (sl_owner (es_slots st s)) = true.
Proof.
  intros st s H Hv. destruct (in_dec Nat.eq_dec s (wgq (rs0 st))) as [I|I].
  - rewrite (wo_in _ H s I). reflexivity.
  - rewrite (wo_out _ H s I Hv). reflexivity.
Qed.

Definition issue_F (_ : slot_id) (sl : slot_record) : option slot_record :=
  Some (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner 0 (sl_owner sl))).

Lemma sim_wissue : forall st a smem regs, wg_ok st -> wrel st a ->
  forallb (fun s => slot_iss s && nth s (waw a) false && nth s (waf a) false) smem && nodupb smem &&
  forallb (fun r => negb (nat_in_list r (wt a))) regs = true ->
  exists st', epoch_step st (ActWgmmaIssue 0 smem regs) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (smem ++ wps a) (regs ++ wpr a) (wt a) (waw a) (waf a) (wv a)).
Proof.
  intros st a smem regs H Ha Hc. apply andb_prop in Hc as [Hc Hr]. apply andb_prop in Hc as [Hs Hnd].
  apply nodupb_NoDup' in Hnd.
  assert (Hsm : forall s, In s smem -> s < n /\ s <> vs /\ sl_writer (es_slots st s) <> None /\ sl_proxy (es_slots st s) = VisBoth).
  { intros s Hin. pose proof (proj1 (forallb_forall _ _) Hs s Hin) as E. cbn beta in E.
    apply andb_prop in E as [E Hf]. apply andb_prop in E as [Hi Hw]. unfold slot_iss in Hi.
    apply andb_prop in Hi as [Hi1 Hi2].
    split; [apply Nat.ltb_lt; exact Hi1|]. split.
    - intros E. subst. rewrite Nat.eqb_refl in Hi2. discriminate.
    - split; [exact (wr_w _ _ Ha s Hw)|exact (proj2 (wr_f _ _ Ha s Hf))]. }
  set (rs := rs0 st).
  set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs) (rs_wgmma_queue rs)
                (smem ++ rs_wgmma_pending_smem rs) (regs ++ rs_wgmma_pending_regs rs)
                (rs_wgmma_touched_regs rs) (rs_bulk_queue rs) (rs_bulk_pending rs)).
  exists (fold_left (upd_f issue_F) smem (upd_role st 0 rs')). split.
  { unfold epoch_step.
    replace (act_wf st (ActWgmmaIssue 0 smem regs)) with true.
    2:{ symmetry. apply wg_wf; [exact H|]. unfold act_shape_ok. rewrite (wg_role0 _ H), (wg_wgok _ H). cbn [andb].
        apply forallb_forall. intros s Hin. apply wg_slot; [exact H|]. exact (proj1 (Hsm s Hin)). }
    cbn [epoch_step_core].
    match goal with |- context [if ?c then _ else _] => replace c with true end.
    - reflexivity.
    - symmetry. apply andb_true_intro. split.
      + rewrite (wr_t _ _ Ha). exact Hr.
      + apply forallb_forall. intros s Hin. destruct (Hsm s Hin) as (_ & Hv & Hw & Hp).
        rewrite Hp, (wg_owner_ok _ _ H Hv), (visible_written _ _ H Hw). reflexivity. }
  pose proof (upd_fold issue_F smem (upd_role st 0 rs') Hnd) as (Hsl & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
  set (st1 := fold_left (upd_f issue_F) smem (upd_role st 0 rs')) in *.
  cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_slots upd_role] in F1, F2, F3, F4, F5, F6, F7, Hsl.
  assert (Hr1 : rs0 st1 = rs') by (rewrite F4; reflexivity).
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_readers (es_slots st1 t) = sl_readers (es_slots st t) /\
                          sl_proxy (es_slots st1 t) = sl_proxy (es_slots st t) /\
                          sl_owner (es_slots st1 t) = if nat_in_list t smem then add_wgmma_owner 0 (sl_owner (es_slots st t)) else sl_owner (es_slots st t)).
  { intros t. rewrite Hsl. destruct (nat_in_list t smem); cbn; auto. }
  assert (Hvs1 : es_slots st1 vs = es_slots st vs).
  { rewrite Hsl. destruct (nat_in_list vs smem) eqn:E; [|reflexivity].
    apply nat_in_list_true_iff in E. exfalso. exact (proj1 (proj2 (Hsm vs E)) eq_refl). }
  assert (Hg : wgq rs' = concat (map wg_smem_slots (rs_wgmma_queue rs)) ++ smem ++ rs_wgmma_pending_smem rs) by reflexivity.
  assert (Hin' : forall s, In s (wgq rs') <-> In s smem \/ In s (wgq rs)).
  { intros s. rewrite Hg. unfold wgq. rewrite !in_app_iff. tauto. }
  assert (Hocc : forall t, occ (wgq rs') t = occ smem t + occ (wgq rs) t).
  { intros t. rewrite Hg. unfold wgq. rewrite !occ_app. lia. }
  split.
  - constructor; rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7.
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + intros E. apply Hin' in E as [E|E]; [exact (proj1 (proj2 (Hsm vs E)) eq_refl)|exact (wo_nv _ H E)].
    + intros s Hs1. rewrite (proj2 (proj2 (proj2 (Hfr s)))), Hocc. destruct (nat_in_list s smem) eqn:E.
      * apply nat_in_list_true_iff in E. rewrite (occ_nodup _ _ Hnd E). destruct (Hsm s E) as (_ & Hv & _).
        destruct (in_dec Nat.eq_dec s (wgq rs)) as [I|I].
        -- rewrite (wo_in _ H s I). cbn. reflexivity.
        -- rewrite (wo_out _ H s I Hv), (occ_not_in _ _ I). reflexivity.
      * apply nat_in_list_false in E. rewrite (occ_not_in _ _ E). apply Hin' in Hs1 as [Hs1|Hs1]; [contradiction|exact (wo_in _ H s Hs1)].
    + intros s Hs1 Hv. rewrite (proj2 (proj2 (proj2 (Hfr s)))). destruct (nat_in_list s smem) eqn:E.
      * apply nat_in_list_true_iff in E. exfalso. apply Hs1, Hin'. left. exact E.
      * apply (wo_out _ H s); [|exact Hv]. intros Hq. apply Hs1, Hin'. right. exact Hq.
    + intros s Hv Hw. rewrite (proj1 (proj2 (proj2 (Hfr s)))). rewrite (proj1 (Hfr s)) in Hw. exact (wo_px _ H s Hv Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (wo_v _ H fb Hfb).
    + intros t r e Hw. rewrite (proj1 (Hfr t)) in Hw. exact (wo_w _ H _ _ _ Hw).
    + intros t r e Hrd. rewrite (proj1 (proj2 (Hfr t))) in Hrd. exact (wo_r _ H _ _ _ Hrd).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wo_hi _ H t Ht).
  - constructor; rewrite ?Hr1; cbn [rs' wq wps wpr wt waw waf wv rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + exact (wr_q _ _ Ha).
    + unfold rs. rewrite (wr_ps _ _ Ha). reflexivity.
    + unfold rs. rewrite (wr_pr _ _ Ha). reflexivity.
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ Ha t Ht).
    + exact (wr_wv _ _ Ha).
    + intros t Ht. rewrite (proj1 (proj2 (proj2 (Hfr t)))). exact (wr_f _ _ Ha t Ht).
    + exact (vrel_frame st _ _ Hvs1 F7 (wr_v _ _ Ha)).
Qed.

(** *** [wgmma.wait_group] *)
(** A fold that may update a slot several times: the slot is the update iterated once per occurrence. *)
Lemma upd_fold_dup : forall (G : slot_id -> slot_record -> slot_record) l st,
  let st' := fold_left (upd_f (fun s sl => Some (G s sl))) l st in
  (forall t, es_slots st' t = Nat.iter (occ l t) (G t) (es_slots st t)) /\
  es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\ es_role_threads st' = es_role_threads st /\
  es_roles st' = es_roles st /\ es_mbars st' = es_mbars st /\ es_bars st' = es_bars st /\
  es_syncs st' = es_syncs st.
Proof.
  intros G l. induction l as [|x l IH]; intros st; cbn [fold_left].
  - split; [intros t; reflexivity|]. repeat split.
  - destruct (IH (upd_f (fun s sl => Some (G s sl)) st x)) as (Hs & A & B & C & D & E & F & I).
    unfold upd_f in *. cbn in A, B, C, D, E, F, I. split; [|repeat split; assumption].
    intros t. rewrite Hs. cbn [es_slots upd_slot]. unfold occ. cbn [count_occ].
    destruct (Nat.eq_dec x t) as [->|Hne].
    + rewrite Nat.eqb_refl. rewrite Nat.iter_succ_r. reflexivity.
    + replace (Nat.eqb t x) with false by (symmetry; apply Nat.eqb_neq; congruence). reflexivity.
Qed.

Definition wait_G (e : nat) (_ : slot_id) (sl : slot_record) : slot_record :=
  mk_slot_record (sl_writer sl) (epoch_pair_add 0 e (sl_readers sl)) (sl_proxy sl) (release_wgmma_owner 0 (sl_owner sl)).

Lemma iter_wait : forall k e t sl,
  sl_writer (Nat.iter k (wait_G e t) sl) = sl_writer sl /\ sl_proxy (Nat.iter k (wait_G e t) sl) = sl_proxy sl /\
  sl_owner (Nat.iter k (wait_G e t) sl) = Nat.iter k (release_wgmma_owner 0) (sl_owner sl) /\
  sl_readers (Nat.iter k (wait_G e t) sl) = Nat.iter k (epoch_pair_add 0 e) (sl_readers sl).
Proof.
  induction k as [|k IH]; intros e t sl; [repeat split|].
  destruct (IH e t sl) as (A & B & C & D). rewrite !Nat.iter_succ. rewrite <- C, <- D. revert A B. generalize (Nat.iter k (wait_G e t) sl) as x. intros x A B. unfold wait_G. cbn [sl_writer sl_proxy sl_owner sl_readers]. rewrite A, B. repeat split.
Qed.

Lemma iter_release : forall k c, k <= c -> 0 < c ->
  Nat.iter k (release_wgmma_owner 0) (OwnerWgmma [(0, c)]) = if Nat.eqb k c then OwnerNone else OwnerWgmma [(0, c - k)].
Proof.
  induction k as [|k IH]; intros c Hk Hc.
  - destruct c as [|c]; [lia|]. reflexivity.
  - rewrite Nat.iter_succ, IH by lia. replace (Nat.eqb k c) with false by (symmetry; apply Nat.eqb_neq; lia).
    destruct (Nat.eqb_spec (S k) c) as [E2|E2].
    + replace (c - k) with 1 by lia. reflexivity.
    + replace (c - k) with (S (S (c - S (S k)))) by lia. replace (c - S k) with (S (c - S (S k))) by lia. reflexivity.
Qed.

Lemma iter_pair_bound : forall k e B ps, (forall x y, In (x, y) ps -> x = 0 /\ y <= B) -> e <= B ->
  forall x y, In (x, y) (Nat.iter k (epoch_pair_add 0 e) ps) -> x = 0 /\ y <= B.
Proof.
  induction k as [|k IH]; intros e B ps Hps He; [exact Hps|]. rewrite Nat.iter_succ.
  apply pair_add_bound; [apply IH; assumption|exact He].
Qed.

Lemma sim_wwait : forall st a k, wg_ok st -> wrel st a ->
  exists st', epoch_step st (ActWgmmaWait 0 k) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (skipn (length (wq a) - k) (wq a)) (wps a) (wpr a) (wt a) (waw a) (waf a) (wv a)).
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
  { wf_rw H. cbn [epoch_step_core]. reflexivity. }
  pose proof (upd_fold_dup (wait_G (vc' 0)) R (upd_role st 0 rs')) as (Hsl & F1 & F2 & F3 & F4 & F5 & F6 & F7).
  set (st1 := fold_left (upd_f (fun s sl => Some (wait_G (vc' 0) s sl))) R (upd_role st 0 rs')) in *.
  cbn [es_n_roles es_n_slots es_role_threads es_roles es_mbars es_bars es_syncs es_slots upd_role] in F1, F2, F3, F4, F5, F6, F7, Hsl.
  assert (Hr1 : rs0 st1 = rs') by (rewrite F4; reflexivity).
  assert (HR : forall s, In s R -> In s (wgq rs)) by (intros s Hs; rewrite Hsplit; apply in_or_app; left; exact Hs).
  assert (Hocc : forall t, occ (wgq rs) t = occ R t + occ (wgq rs') t) by (intros t; rewrite Hsplit; apply occ_app).
  assert (Hvs1 : es_slots st1 vs = es_slots st vs).
  { rewrite Hsl. rewrite (occ_not_in R vs); [reflexivity|]. intros E. exact (wo_nv _ H (HR _ E)). }
  assert (Hfr : forall t, sl_writer (es_slots st1 t) = sl_writer (es_slots st t) /\ sl_proxy (es_slots st1 t) = sl_proxy (es_slots st t)).
  { intros t. rewrite Hsl. destruct (iter_wait (occ R t) (vc' 0) t (es_slots st t)) as (A & B & _). auto. }
  assert (Ho : forall t, sl_owner (es_slots st1 t) = Nat.iter (occ R t) (release_wgmma_owner 0) (sl_owner (es_slots st t))).
  { intros t. rewrite Hsl. exact (proj1 (proj2 (proj2 (iter_wait _ _ _ _)))). }
  assert (Hrd : forall t, sl_readers (es_slots st1 t) = Nat.iter (occ R t) (epoch_pair_add 0 (vc' 0)) (sl_readers (es_slots st t))).
  { intros t. rewrite Hsl. exact (proj2 (proj2 (proj2 (iter_wait _ _ _ _)))). }
  assert (Hvc : rs_vc rs' 0 = S (rs_vc rs 0)) by (cbn [rs' rs_vc]; unfold vc', vc_inc; cbn; lia).
  split.
  - constructor; rewrite ?Hr1, ?F1, ?F2, ?F3, ?F5, ?F6, ?F7.
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + intros E. apply (wo_nv _ H). fold rs. rewrite Hsplit. apply in_or_app. right. exact E.
    + intros s Hs1. rewrite Ho.
      assert (I : In s (wgq rs)) by (rewrite Hsplit; apply in_or_app; right; exact Hs1).
      rewrite (wo_in _ H s I). fold rs. rewrite (Hocc s). pose proof (occ_pos _ _ Hs1).
      rewrite iter_release by lia. replace (Nat.eqb (occ R s) (occ R s + occ (wgq rs') s)) with false by (symmetry; apply Nat.eqb_neq; lia).
      do 3 f_equal. lia.
    + intros s Hs1 Hv. rewrite Ho. destruct (in_dec Nat.eq_dec s R) as [I|I].
      * rewrite (wo_in _ H s (HR s I)). fold rs. rewrite (Hocc s), (occ_not_in _ _ Hs1), Nat.add_0_r.
        pose proof (occ_pos _ _ I). rewrite iter_release by lia. rewrite Nat.eqb_refl. reflexivity.
      * rewrite (occ_not_in _ _ I). cbn. apply (wo_out _ H s); [|exact Hv]. fold rs. rewrite Hsplit.
        intros Hq. apply in_app_or in Hq as [Hq|Hq]; contradiction.
    + intros s Hv Hw. rewrite (proj2 (Hfr s)). rewrite (proj1 (Hfr s)) in Hw. exact (wo_px _ H s Hv Hw).
    + intros fb Hfb. rewrite Hvs1 in Hfb. exact (wo_v _ H fb Hfb).
    + intros t r e Hw. rewrite (proj1 (Hfr t)) in Hw. rewrite Hvc. destruct (wo_w _ H _ _ _ Hw) as [-> He]. fold rs in He. split; [reflexivity|lia].
    + intros t r e Hr. rewrite Hvc. rewrite Hrd in Hr. revert r e Hr. apply iter_pair_bound.
      * intros x y Hin. destruct (wo_r _ H _ _ _ Hin) as [-> He]. fold rs in He. split; [reflexivity|lia].
      * unfold vc', vc_inc. rewrite Nat.eqb_refl. lia.
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wo_hi _ H t Ht).
  - constructor; rewrite ?Hr1; cbn [rs' wq wps wpr wt waw waf wv rs_wgmma_queue rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs].
    + unfold m, q, rs. rewrite (wr_q _ _ Ha). reflexivity.
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + intros t Ht. rewrite (proj1 (Hfr t)). exact (wr_w _ _ Ha t Ht).
    + exact (wr_wv _ _ Ha).
    + intros t Ht. rewrite (proj2 (Hfr t)). exact (wr_f _ _ Ha t Ht).
    + exact (vrel_frame st _ _ Hvs1 F7 (wr_v _ _ Ha)).
Qed.

(** *** Vote bank *)
Lemma sim_vflag : forall st a fb v', wg_ok st -> wrel st a ->
  fb_role fb = 0 -> fb_stamp fb <= length (es_syncs st) ->
  (forall rr k, In (rr, k) (fb_readers fb) -> rr = 0 /\ k <= length (es_syncs st)) ->
  vrel (upd_slot st vs (flag_slot fb)) v' ->
  wg_ok (upd_slot st vs (flag_slot fb)) /\ wrel (upd_slot st vs (flag_slot fb)) (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) v').
Proof.
  intros st a fb v' H Ha Hr Hs Hrd Hv. split.
  - constructor; cbn [es_n_roles es_n_slots es_role_threads es_mbars es_bars es_roles es_slots es_syncs upd_slot].
    + exact (wo_nr _ H).
    + exact (wo_ns _ H).
    + exact (wo_th _ H).
    + exact (wo_mb _ H).
    + exact (wo_bar _ H).
    + exact (wo_nv _ H).
    + intros t Ht. destruct (Nat.eqb_spec t vs); [subst; exfalso; exact (wo_nv _ H Ht)|exact (wo_in _ H t Ht)].
    + intros t Ht Htv. destruct (Nat.eqb_spec t vs); [contradiction|exact (wo_out _ H t Ht Htv)].
    + intros t Htv Hw. destruct (Nat.eqb_spec t vs); [contradiction|exact (wo_px _ H t Htv Hw)].
    + intros fb' Hfb. rewrite Nat.eqb_refl in Hfb. cbn in Hfb. injection Hfb as <-. auto.
    + intros t r e Hw. destruct (Nat.eqb_spec t vs); [discriminate|exact (wo_w _ H _ _ _ Hw)].
    + intros t r e Hrd'. destruct (Nat.eqb_spec t vs); [destruct Hrd'|exact (wo_r _ H _ _ _ Hrd')].
    + intros t Ht. destruct (Nat.eqb_spec t vs); [reflexivity|exact (wo_hi _ H t Ht)].
  - constructor; cbn [es_slots es_roles upd_slot wq wps wpr wt waw waf wv].
    + exact (wr_q _ _ Ha).
    + exact (wr_ps _ _ Ha).
    + exact (wr_pr _ _ Ha).
    + exact (wr_t _ _ Ha).
    + exact (wr_lw _ _ Ha).
    + exact (wr_lf _ _ Ha).
    + intros t Ht. destruct (Nat.eqb_spec t vs); [subst; rewrite (wr_wv _ _ Ha) in Ht; discriminate|exact (wr_w _ _ Ha t Ht)].
    + exact (wr_wv _ _ Ha).
    + intros t Ht. destruct (wr_f _ _ Ha t Ht) as [Hw Hp]. split; [exact Hw|].
      destruct (Nat.eqb_spec t vs); [subst; rewrite (wr_wv _ _ Ha) in Hw; discriminate|exact Hp].
    + exact Hv.
Qed.

Lemma sim_vstore : forall st a gen, wg_ok st -> wrel st a ->
  match wv a with None => true | Some (g, _, rd) => (g <? gen) && negb rd end = true ->
  exists st', epoch_step st (ActVoteStore 0 vs 4 gen false) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (gen, false, false))).
Proof.
  intros st a gen H Ha Hc.
  assert (Hok : exists rds, vote_store_ok (es_syncs st) 0 gen (es_slots st vs) = Some rds /\
                  forall rr k, In (rr, k) rds -> rr = 0 /\ k <= length (es_syncs st) /\ synced_since (es_syncs st) k 0 0 = true).
  { pose proof (wr_v _ _ Ha) as Hv. destruct (wv a) as [[[g sy] rd]|]; cbn in Hv.
    - apply andb_prop in Hc as [Hg Hrd]. apply negb_true_iff in Hrd. subst rd.
      destruct Hv as (fb & Ho & Hfg & _ & _ & _ & Hsync).
      destruct (wo_v _ H fb Ho) as (Hr & _ & Hb).
      exists (fb_readers fb). split.
      + unfold vote_store_ok. rewrite Ho, Hr, Hfg, Hg, Nat.eqb_refl. cbn [andb].
        replace (forallb _ (fb_readers fb)) with true; [reflexivity|]. symmetry.
        apply forallb_forall. intros [rr k] Hin. destruct (Hb rr k Hin) as [-> _]. exact (Hsync eq_refl 0 k Hin).
      + intros rr k Hin. destruct (Hb rr k Hin) as [-> Hk]. repeat split; [exact Hk|exact (Hsync eq_refl 0 k Hin)].
    - destruct Hv as (Ho & Hw & Hr). exists []. split; [unfold vote_store_ok; rewrite Ho, Hw, Hr; reflexivity|intros rr k []]. }
  destruct Hok as (rds & Hst & Hrds).
  exists (upd_slot st vs (flag_slot (mk_flag_bank 0 gen (length (es_syncs st)) rds))). split.
  { unfold epoch_step. replace (act_wf st (ActVoteStore 0 vs 4 gen false)) with true.
    2:{ symmetry. apply wg_wf; [exact H|]. cbn [act_shape_ok]. rewrite (wg_role0 _ H), (wg_slot _ _ H Hvs), (wo_th _ H 0). reflexivity. }
    cbn [epoch_step_core]. rewrite Hst. reflexivity. }
  apply sim_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption; try reflexivity.
  - intros rr k Hin. destruct (Hrds rr k Hin) as (A & B & _). auto.
  - cbn. rewrite Nat.eqb_refl. exists (mk_flag_bank 0 gen (length (es_syncs st)) rds). cbn.
    repeat split; try discriminate. intros _ rr k Hin. exact (proj2 (proj2 (Hrds rr k Hin))).
Qed.

Lemma sim_vread : forall st a g rd, wg_ok st -> wrel st a -> wv a = Some (g, true, rd) ->
  exists st', epoch_step st (ActVoteRead 0 vs 4 g) = Some st' /\ wg_ok st' /\
              wrel st' (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (g, true, true))).
Proof.
  intros st a g rd H Ha Ev. pose proof (wr_v _ _ Ha) as Hv. rewrite Ev in Hv. cbn in Hv.
  destruct Hv as (fb & Ho & Hg & _ & _ & Hsy & _). specialize (Hsy eq_refl).
  destruct (wo_v _ H fb Ho) as (Hr & Hs & Hb).
  exists (upd_slot st vs (flag_slot (mk_flag_bank (fb_role fb) (fb_gen fb) (fb_stamp fb) ((0, length (es_syncs st)) :: fb_readers fb)))).
  split.
  { unfold epoch_step. replace (act_wf st (ActVoteRead 0 vs 4 g)) with true.
    2:{ symmetry. apply wg_wf; [exact H|]. cbn [act_shape_ok]. rewrite (wg_role0 _ H), (wg_slot _ _ H Hvs). reflexivity. }
    cbn [epoch_step_core]. rewrite Ho, Hr, (wo_th _ H 0), Hg, Hsy, !Nat.eqb_refl. reflexivity. }
  apply sim_vflag; cbn [fb_role fb_stamp fb_readers]; try assumption.
  - intros rr k [E|Hin]; [injection E as <- <-; split; [reflexivity|lia]|exact (Hb rr k Hin)].
  - cbn. rewrite Nat.eqb_refl. eexists. cbn. repeat split; try discriminate. exact Hg. intros _. exact Hsy.
Qed.

(** *** Every abstract step is a monitor step *)
Lemma wstep_sim : forall st a x a', wg_ok st -> wrel st a -> wstep a x = Some a' ->
  exists st', epoch_step st x = Some st' /\ wg_ok st' /\ wrel st' a'.
Proof.
  intros st a x a' H Ha Hs.
  destruct x; cbn [wstep] in Hs; try discriminate;
    try (destruct r as [|r]; [|discriminate]).
  - destruct (slot_free a s) eqn:E; [|discriminate]. injection Hs as <-. apply sim_wwrite; assumption.
  - destruct (slot_free a s && nth s (waw a) false) eqn:E; [|discriminate]. injection Hs as <-.
    apply andb_prop in E as [E1 E2]. apply sim_wread; assumption.
  - destruct (nat_in_list reg (wregs a)) eqn:E; [discriminate|]. injection Hs as <-. apply sim_wsread; assumption.
  - destruct (nat_in_list reg (wregs a)) eqn:E; [discriminate|]. injection Hs as <-. apply sim_wswrite; assumption.
  - destruct elected; [discriminate|]. injection Hs as <-. apply sim_wfence; assumption.
  - destruct b as [|b]; [|discriminate]. destruct participants as [|[|x] [|y l]]; cbn in Hs; try discriminate.
    destruct (Nat.eqb threads 128) eqn:E; [|discriminate]. apply Nat.eqb_eq in E; subst.
    injection Hs as <-. apply sim_wbar; assumption.
  - injection Hs as <-. apply sim_wgfence; assumption.
  - match type of Hs with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    injection Hs as <-. apply sim_wissue; assumption.
  - injection Hs as <-. apply sim_wcommit; assumption.
  - injection Hs as <-. apply sim_wwait; assumption.
  - destruct elected; [discriminate|].
    match type of Hs with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    apply andb_prop in E as [E Hc]. apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst.
    injection Hs as <-. apply sim_vstore; assumption.
  - destruct (Nat.eqb s vs && Nat.eqb warps 4) eqn:E; [|discriminate].
    apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst.
    destruct (wv a) as [[[g [|]] rd]|] eqn:Ev; try discriminate.
    destruct (Nat.eqb_spec g gen); [subst|discriminate]. injection Hs as <-. apply (sim_vread _ _ _ rd); assumption.
Qed.

Lemma wstep_role : forall a x a', wstep a x = Some a' -> act_role x = Some 0 \/ exists b t, x = ActBarSync b [0] t.
Proof.
  intros a x a' Hs. destruct x; cbn [wstep] in Hs; try discriminate;
    try (destruct r as [|r]; [left; reflexivity|discriminate]).
  destruct participants as [|[|x] [|y l]]; cbn in Hs; try (rewrite !andb_false_r in Hs); try discriminate.
  right. exists b, threads. reflexivity.
Qed.

Fixpoint wrun (a : wa) (l : list epoch_action) : option wa :=
  match l with
  | [] => Some a
  | x :: rest => match wstep a x with Some a' => wrun a' rest | None => None end
  end.

Theorem wrun_solo_ok : forall l st a, wg_ok st -> wrel st a -> wrun a l <> None -> solo_ok st l.
Proof.
  induction l as [|x l IH]; intros st a H Ha Hr; cbn.
  - split; [exact (wo_mb _ H)|exact I].
  - split; [exact (wo_mb _ H)|]. cbn in Hr. destruct (wstep a x) as [a'|] eqn:Es; [|contradiction Hr; reflexivity].
    split; [exact (wstep_role _ _ _ Es)|].
    destruct (wstep_sim _ _ _ _ H Ha Es) as (st' & S' & H' & Ha'). exists st'. split; [exact S'|].
    exact (IH _ _ H' Ha' Hr).
Qed.

Lemma wrun_sim : forall l st a a', wg_ok st -> wrel st a -> wrun a l = Some a' ->
  exists st', run_actions st l = Some st' /\ wg_ok st' /\ wrel st' a'.
Proof.
  induction l as [|x l IH]; intros st a a' H Ha Hr; cbn in Hr |- *.
  - injection Hr as <-. exists st. split; [reflexivity|split; assumption].
  - destruct (wstep a x) as [a1|] eqn:Es; [|discriminate].
    destruct (wstep_sim _ _ _ _ H Ha Es) as (st1 & S1 & H1 & Ha1). rewrite S1. exact (IH _ _ _ H1 Ha1 Hr).
Qed.

Corollary wrun_bridge_safe : forall l, wrun wa0 l <> None -> bridge_safe wst0 (solo l).
Proof. intros l Hr. apply solo_safe. exact (wrun_solo_ok l _ _ wg_ok_init wrel_init Hr). Qed.

Lemma wrun_app : forall xs ys a, wrun a (xs ++ ys) = match wrun a xs with Some a' => wrun a' ys | None => None end.
Proof.
  induction xs as [|x xs IH]; intros ys a; cbn; [reflexivity|]. destruct (wstep a x); [apply IH|reflexivity].
Qed.

(** ** The tile program

    A ring of [ns] stages; stage [j] is the slot list [stg j] and K window [w] uses stage [w mod ns].  A tile
    is register work [wk_pre], the prologue (the stores of the first [ns - 1] windows, the proxy fence, the
    barrier), its windows, and the end: [wgmma.wait_group 0], the vote of evaluation [g] (the tile ordinal) on
    bank [vs], a barrier, the vote read, and register work [wk_epi].  Window [w] is [wgmma.fence], its issues
    (on stage [w]'s slots, accumulators in [AR]), commit, register work, and, while a window [w + ns - 1]
    remains, [wgmma.wait_group 1], a barrier, the stores of window [w + ns - 1], the proxy fence and a barrier.
    Register work inside the windows avoids the accumulators [AR]. *)
Section WgProgram.
Variable ns : nat.
Hypothesis Hns : 2 <= ns.
Variable stg : nat -> list slot_id.
Variable AR : list reg_id.

Definition stage (w : nat) : list slot_id := stg (w mod ns).
Definition wbar : epoch_action := ActBarSync 0 [0] 128.
Definition wfen : epoch_action := ActFenceProxyAsync 0 false.

Definition is_sc0 (x : epoch_action) : bool :=
  match x with ActScalarRegRead 0 _ | ActScalarRegWrite 0 _ => true | _ => false end.
Definition is_scx (x : epoch_action) : bool :=
  match x with ActScalarRegRead 0 r | ActScalarRegWrite 0 r => negb (nat_in_list r AR) | _ => false end.
Definition iss_okb (w : nat) (x : epoch_action) : bool :=
  is_scx x ||
  match x with
  | ActWgmmaIssue 0 ss rs => nodupb ss && forallb (fun s => nat_in_list s (stage w)) ss && forallb (fun r => nat_in_list r AR) rs
  | _ => false
  end.
Definition ref_okb (w : nat) (x : epoch_action) : bool :=
  is_scx x || match x with ActGenericWrite 0 s => nat_in_list s (stage w) | _ => false end.
Definition written (l : list epoch_action) : list slot_id :=
  flat_map (fun x => match x with ActGenericWrite _ s => [s] | _ => [] end) l.

Record wtile : Type := mk_wtile {
  wk_pre : list epoch_action; wk_nw : nat; wk_iss : nat -> list epoch_action; wk_mid : nat -> list epoch_action;
  wk_ref : nat -> list epoch_action; wk_epi : list epoch_action }.

Definition win_acts (t : wtile) (w : nat) : list epoch_action :=
  [ActWgmmaFence 0] ++ wk_iss t w ++ [ActWgmmaCommit 0] ++ wk_mid t w ++
  (if w + ns - 1 <? wk_nw t then [ActWgmmaWait 0 1; wbar] ++ wk_ref t (w + ns - 1) ++ [wfen; wbar] else []).

Definition pro_acts (t : wtile) : list epoch_action :=
  wk_pre t ++ concat (map (wk_ref t) (seq 0 (Nat.min (ns - 1) (wk_nw t)))) ++ [wfen; wbar].

Definition fin_acts (t : wtile) (g : nat) : list epoch_action :=
  [ActWgmmaWait 0 0; ActVoteStore 0 vs 4 g false; wbar; ActVoteRead 0 vs 4 g] ++ wk_epi t.

Definition wtile_acts (t : wtile) (g : nat) : list epoch_action :=
  pro_acts t ++ concat (map (win_acts t) (seq 0 (wk_nw t))) ++ fin_acts t g.

Definition wtile_ok (t : wtile) : Prop :=
  forallb is_sc0 (wk_pre t) = true /\ forallb is_sc0 (wk_epi t) = true /\
  (forall w, forallb (iss_okb w) (wk_iss t w) = true) /\ (forall w, forallb is_scx (wk_mid t w) = true) /\
  (forall w, forallb (ref_okb w) (wk_ref t w) = true /\ NoDup (written (wk_ref t w)) /\ incl (stage w) (written (wk_ref t w))).

(** The persistent program: tile [i] votes evaluation [i]. *)
Definition wg_prog (ts : list wtile) : list epoch_action :=
  concat (map (fun p => wtile_acts (snd p) (fst p)) (combine (seq 0 (length ts)) ts)).

(** The stage slots: duplicate-free, in range, not the vote bank, and pairwise disjoint between stages. *)
Definition stg_ok : Prop :=
  (forall j, j < ns -> NoDup (stg j)) /\ (forall j s, j < ns -> In s (stg j) -> s < n /\ s <> vs) /\
  (forall i j s, i < ns -> j < ns -> i <> j -> In s (stg i) -> ~ In s (stg j)).

Hypothesis Hstg : stg_ok.

Lemma stage_props : forall w s, In s (stage w) -> s < n /\ s <> vs.
Proof.
  intros w s H. destruct Hstg as (_ & Hl & _). apply (Hl (w mod ns)); [apply Nat.mod_upper_bound; lia|exact H].
Qed.

Lemma mod_shift : forall w, (w + ns - 1) mod ns <> w mod ns.
Proof.
  intros w E. replace (w + ns - 1) with (w + (ns - 1)) in E by lia.
  rewrite Nat.Div0.add_mod in E. rewrite (Nat.mod_small (ns - 1)) in E by lia.
  assert (Ha : w mod ns < ns) by (apply Nat.mod_upper_bound; lia).
  set (x := w mod ns) in *. clearbody x.
  destruct (Nat.lt_ge_cases (x + (ns - 1)) ns) as [L|L].
  - rewrite Nat.mod_small in E by lia. lia.
  - replace (x + (ns - 1)) with ((x - 1) + 1 * ns) in E by lia. rewrite Nat.Div0.mod_add in E.
    rewrite Nat.mod_small in E by lia. lia.
Qed.

Lemma stage_dis : forall w s, In s (stage w) -> ~ In s (stage (w + ns - 1)).
Proof.
  intros w s H H'. destruct Hstg as (_ & _ & Hd). unfold stage in *.
  apply (Hd (w mod ns) ((w + ns - 1) mod ns) s); try (apply Nat.mod_upper_bound; lia); try assumption.
  intros E. apply (mod_shift w). symmetry. exact E.
Qed.

Definition wregs_ok (a : wa) : Prop := forall r, nat_in_list r (wregs a) = true -> In r AR.
Definition wt_ok (a : wa) : Prop := forall r, In r (wt a) -> ~ In r AR.
Definition vstab (g : nat) (v : option (nat * bool * bool)) : Prop := v = None \/ exists g', v = Some (g', true, false) /\ g' < g.
Definition wset (a : wa) (t : list reg_id) : wa := mk_wa (wq a) (wps a) (wpr a) t (waw a) (waf a) (wv a).

Lemma in_nat_list_add : forall x y l, In y (nat_list_add x l) -> y = x \/ In y l.
Proof. intros x y l H. unfold nat_list_add in H. destruct (nat_in_list x l); [right; exact H|destruct H as [<-|H]; auto]. Qed.

Lemma scx_run : forall l a, forallb is_scx l = true -> wregs_ok a ->
  exists t', wrun a l = Some (wset a t') /\ forall r, In r t' -> In r (wt a) \/ ~ In r AR.
Proof.
  induction l as [|x l IH]; intros a Hl Hr.
  - exists (wt a). split; [destruct a; reflexivity|intros r H; left; exact H].
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl].
    destruct x; cbn [is_scx] in Hx; try discriminate; destruct r as [|r]; try discriminate; apply negb_true_iff in Hx.
    + assert (E : nat_in_list reg (wregs a) = false).
      { destruct (nat_in_list reg (wregs a)) eqn:E; [|reflexivity]. apply Hr, nat_in_list_true_iff in E. rewrite E in Hx. discriminate. }
      cbn [wrun wstep]. rewrite E. exact (IH a Hl Hr).
    + assert (E : nat_in_list reg (wregs a) = false).
      { destruct (nat_in_list reg (wregs a)) eqn:E; [|reflexivity]. apply Hr, nat_in_list_true_iff in E. rewrite E in Hx. discriminate. }
      cbn [wrun wstep]. rewrite E.
      destruct (IH (mk_wa (wq a) (wps a) (wpr a) (nat_list_add reg (wt a)) (waw a) (waf a) (wv a)) Hl Hr) as (t' & Hrun & Ht').
      exists t'. split; [exact Hrun|]. intros y Hy. destruct (Ht' y Hy) as [H1|H1]; [|right; exact H1].
      cbn in H1. apply in_nat_list_add in H1 as [->|H1]; [right; apply nat_in_list_false; exact Hx|left; exact H1].
Qed.

Lemma scx_wt : forall a t', wt_ok a -> (forall r, In r t' -> In r (wt a) \/ ~ In r AR) -> wt_ok (wset a t').
Proof. intros a t' Ha Ht r Hr. destruct (Ht r Hr) as [H|H]; [exact (Ha r H)|exact H]. Qed.


Lemma sc0_run : forall l a, forallb is_sc0 l = true -> wregs a = [] -> exists t', wrun a l = Some (wset a t').
Proof.
  induction l as [|x l IH]; intros a Hl Hr.
  - exists (wt a). destruct a; reflexivity.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl].
    destruct x; cbn [is_sc0] in Hx; try discriminate; destruct r as [|r]; try discriminate;
      cbn [wrun wstep]; rewrite Hr; cbn [nat_in_list existsb].
    + exact (IH a Hl Hr).
    + destruct (IH (mk_wa (wq a) (wps a) (wpr a) (nat_list_add reg (wt a)) (waw a) (waf a) (wv a)) Hl Hr) as (t' & H).
      exists t'. exact H.
Qed.

Lemma ref_run : forall l a j, forallb (ref_okb j) l = true -> wregs_ok a ->
  length (waw a) = n -> length (waf a) = n -> (forall s, In s (stage j) -> ~ In s (wgq_a a)) ->
  exists a', wrun a l = Some a' /\ wq a' = wq a /\ wps a' = wps a /\ wpr a' = wpr a /\ wv a' = wv a /\
    length (waw a') = n /\ length (waf a') = n /\
    (forall s, nth s (waw a) false = true -> nth s (waw a') false = true) /\
    (forall s, In s (written l) -> nth s (waw a') false = true).
Proof.
  induction l as [|x l IH]; intros a j Hl Hr Hw Hf Hq.
  - exists a. repeat split; auto; intros s [].
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold ref_okb in Hx.
    destruct (is_scx x) eqn:Ex.
    + destruct (scx_run [x] a) as (t' & Hrun & Ht'); [cbn; rewrite Ex; reflexivity|exact Hr|].
      cbn [wrun] in Hrun. destruct (wstep a x) as [a1|] eqn:Es; [|discriminate]. injection Hrun as ->.
      destruct (IH (wset a t') j Hl Hr Hw Hf Hq) as (a' & R & A & B & C & D & F & G & I & J).
      exists a'. cbn [wrun]. rewrite Es. split; [exact R|].
      refine (conj A (conj B (conj C (conj D (conj F (conj G (conj I _))))))).
      intros s Hs. assert (Hn : written (x :: l) = written l) by (destruct x; cbn in Ex; try discriminate; reflexivity).
      rewrite Hn in Hs. exact (J s Hs).
    + cbn [orb] in Hx. destruct x; try discriminate. destruct r as [|r]; [|discriminate].
      apply nat_in_list_true_iff in Hx. destruct (stage_props _ _ Hx) as [Hsn Hsv].
      assert (Hfree : slot_free a s = true).
      { unfold slot_free. apply andb_true_intro. split; [apply andb_true_intro; split|].
        - apply Nat.ltb_lt. exact Hsn.
        - apply negb_true_iff. apply Nat.eqb_neq. exact Hsv.
        - apply negb_true_iff. destruct (nat_in_list s (wgq_a a)) eqn:E; [|reflexivity].
          apply nat_in_list_true_iff in E. exfalso. exact (Hq s Hx E). }
      set (a1 := mk_wa (wq a) (wps a) (wpr a) (wt a) (set_av (waw a) s) (clr_av (waf a) s) (wv a)).
      destruct (IH a1 j Hl Hr) as (a' & R & A & B & C & D & F & G & I & J).
      * cbn. rewrite length_set_av'. exact Hw.
      * cbn. rewrite length_clr_av. exact Hf.
      * exact Hq.
      * exists a'. cbn [wrun wstep]. rewrite Hfree. split; [exact R|].
        refine (conj A (conj B (conj C (conj D (conj F (conj G (conj _ _))))))).
        -- intros t Ht'. apply I. cbn. apply nth_set_av. left. exact Ht'.
        -- intros t Ht'. cbn [written flat_map app] in Ht'. destruct Ht' as [<-|Ht'].
           ++ apply I. cbn. apply nth_set_av. right. split; [reflexivity|lia].
           ++ exact (J t Ht').
Qed.

Lemma iss_run : forall l a w, forallb (iss_okb w) l = true -> wregs_ok a -> wt_ok a ->
  (forall s, In s (stage w) -> nth s (waw a) false = true /\ nth s (waf a) false = true) ->
  exists a', wrun a l = Some a' /\ wq a' = wq a /\ waw a' = waw a /\ waf a' = waf a /\ wv a' = wv a /\
    wregs_ok a' /\ wt_ok a' /\ (forall s, In s (wps a') -> In s (stage w) \/ In s (wps a)).
Proof.
  induction l as [|x l IH]; intros a w Hl Hr Ht Hs.
  - exists a. repeat split; auto.
  - cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold iss_okb in Hx.
    destruct (is_scx x) eqn:Ex.
    + destruct (scx_run [x] a) as (t' & Hrun & Ht'); [cbn; rewrite Ex; reflexivity|exact Hr|].
      cbn [wrun] in Hrun. destruct (wstep a x) as [a1|] eqn:Es; [|discriminate]. injection Hrun as ->.
      destruct (IH (wset a t') w Hl Hr (scx_wt _ _ Ht Ht') Hs) as (a' & R & A & B & C & D & E & F & G).
      exists a'. cbn [wrun]. rewrite Es. split; [exact R|]. repeat split; assumption.
    + cbn [orb] in Hx. destruct x; try discriminate. destruct r as [|r]; [|discriminate].
      apply andb_prop in Hx as [Hx Hrs]. apply andb_prop in Hx as [Hnd Hin].
      assert (Hc : forallb (fun s => slot_iss s && nth s (waw a) false && nth s (waf a) false) smem && nodupb smem &&
                   forallb (fun r => negb (nat_in_list r (wt a))) regs = true).
      { apply andb_true_intro. split; [apply andb_true_intro; split|].
        - apply forallb_forall. intros s Hs1. pose proof (proj1 (forallb_forall _ _) Hin s Hs1) as E.
          apply nat_in_list_true_iff in E. destruct (stage_props _ _ E) as [Hn Hv]. destruct (Hs s E) as [W F].
          rewrite W, F. unfold slot_iss. rewrite (proj2 (Nat.ltb_lt _ _) Hn), (proj2 (Nat.eqb_neq _ _) Hv). reflexivity.
        - exact Hnd.
        - apply forallb_forall. intros r Hr1. pose proof (proj1 (forallb_forall _ _) Hrs r Hr1) as E.
          apply nat_in_list_true_iff in E. apply negb_true_iff.
          destruct (nat_in_list r (wt a)) eqn:E2; [|reflexivity]. apply nat_in_list_true_iff in E2. exfalso. exact (Ht r E2 E). }
      set (a1 := mk_wa (wq a) (smem ++ wps a) (regs ++ wpr a) (wt a) (waw a) (waf a) (wv a)).
      destruct (IH a1 w Hl) as (a' & R & A & B & C & D & E & F & G).
      * intros r Hr1. unfold wregs, a1 in Hr1. cbn [wpr wq] in Hr1. rewrite !nat_in_list_app in Hr1.
        destruct (nat_in_list r regs) eqn:E1; cbn in Hr1.
        -- apply nat_in_list_true_iff in E1. apply nat_in_list_true_iff. exact (proj1 (forallb_forall _ _) Hrs r E1).
        -- apply Hr. unfold wregs. rewrite nat_in_list_app. exact Hr1.
      * exact Ht.
      * exact Hs.
      * exists a'. cbn [wrun wstep]. rewrite Hc. split; [exact R|]. repeat split; try assumption.
        intros s Hs1. destruct (G s Hs1) as [H1|H1]; [left; exact H1|]. cbn in H1. apply in_app_or in H1 as [H1|H1]; [|right; exact H1].
        left. apply nat_in_list_true_iff. exact (proj1 (forallb_forall _ _) Hin s H1).
Qed.

Lemma wregs_sub : forall a b, (forall r, In r (wregs a) -> In r (wregs b)) -> wregs_ok b -> wregs_ok a.
Proof. intros a b Hs Hb r Hr. apply Hb. apply nat_in_list_true_iff. apply Hs. apply nat_in_list_true_iff. exact Hr. Qed.

Definition winv (t : wtile) (g w : nat) (a : wa) : Prop :=
  wps a = [] /\ wpr a = [] /\ wregs_ok a /\ length (waw a) = n /\ length (waf a) = n /\ vstab g (wv a) /\
  (forall u s, w <= u -> u < wk_nw t -> u < w + ns - 1 -> In s (stage u) -> nth s (waw a) false = true /\ nth s (waf a) false = true).

Lemma skipn_last1 : forall (A : Type) (q : list A) x, skipn (length (q ++ [x]) - 1) (q ++ [x]) = [x].
Proof. intros A q x. rewrite length_app. cbn. replace (length q + 1 - 1) with (length q) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Lemma step_wait : forall a k, wstep a (ActWgmmaWait 0 k) =
  Some (mk_wa (skipn (length (wq a) - k) (wq a)) (wps a) (wpr a) (wt a) (waw a) (waf a) (wv a)).
Proof. reflexivity. Qed.
Lemma step_bar : forall a, wstep a wbar =
  Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waf a) (match wv a with Some (g, _, _) => Some (g, true, false) | None => None end)).
Proof. reflexivity. Qed.
Lemma step_fen : forall a, wstep a wfen = Some (mk_wa (wq a) (wps a) (wpr a) (wt a) (waw a) (waw a) (wv a)).
Proof. reflexivity. Qed.

Lemma vstab_bar : forall g v, vstab g v -> vstab g (match v with Some (g', _, _) => Some (g', true, false) | None => None end).
Proof. intros g v [->|(g' & -> & L)]; [left; reflexivity|right; exists g'; split; [reflexivity|exact L]]. Qed.

Lemma win_run : forall t g w a, wtile_ok t -> w < wk_nw t -> winv t g w a ->
  exists a', wrun a (win_acts t w) = Some a' /\ winv t g (S w) a'.
Proof.
  intros t g w a Ht Hw (Hps & Hpr & Hr & Hlw & Hlf & Hv & Hc).
  destruct Ht as (_ & _ & Hiss & Hmid & Href).
  unfold win_acts. rewrite wrun_app. cbn [wrun wstep].
  set (a0 := mk_wa (wq a) (wps a) (wpr a) [] (waw a) (waf a) (wv a)).
  destruct (iss_run (wk_iss t w) a0 w (Hiss w)) as (a1 & R1 & A1 & B1 & C1 & D1 & E1 & F1 & G1).
  { exact Hr. }
  { intros r []. }
  { intros s Hs. apply (Hc w s); try lia. exact Hs. }
  rewrite wrun_app, R1. cbn [wrun wstep app]. rewrite wrun_app.
  set (a2 := mk_wa (wq a1 ++ [mk_wgmma_group (wps a1) (wpr a1)]) [] [] (wt a1) (waw a1) (waf a1) (wv a1)).
  assert (Hr2 : wregs_ok a2).
  { intros r Hr1. apply E1. unfold wregs, a2 in *. cbn [wpr wq] in Hr1. apply nat_in_list_true_iff in Hr1.
    apply nat_in_list_true_iff. rewrite map_app, concat_app in Hr1. cbn [map concat wg_regs] in Hr1.
    repeat rewrite in_app_iff in Hr1. rewrite in_app_iff. cbn [In] in Hr1. tauto. }
  destruct (scx_run (wk_mid t w) a2 (Hmid w) Hr2) as (t3 & R3 & _).
  rewrite R3. cbn [wrun].
  assert (Hps2 : forall s, In s (wps a1) -> In s (stage w)).
  { intros s Hs. destruct (G1 s Hs) as [H1|H1]; [exact H1|]. cbn in H1. rewrite Hps in H1. destruct H1. }
  destruct (w + ns - 1 <? wk_nw t) eqn:Est.
  - apply Nat.ltb_lt in Est. cbn [app wrun]. rewrite step_wait. cbn [wrun]. rewrite step_bar. cbn [wrun wq wps wpr wt waw waf wv].
    set (a4 := mk_wa (skipn (length (wq (wset a2 t3)) - 1) (wq (wset a2 t3))) (wps (wset a2 t3)) (wpr (wset a2 t3))
                 (wt (wset a2 t3)) (waw (wset a2 t3)) (waf (wset a2 t3))
                 (match wv (wset a2 t3) with Some (g', _, _) => Some (g', true, false) | None => None end)).
    assert (Hq4 : wq a4 = [mk_wgmma_group (wps a1) (wpr a1)]) by (unfold a4, wset, a2; cbn [wq]; apply skipn_last1).
    assert (Hp4 : wpr a4 = []) by reflexivity.
    assert (Hs4 : wps a4 = []) by reflexivity.
    destruct (ref_run (wk_ref t (w + ns - 1)) a4 (w + ns - 1) (proj1 (Href _))) as (a5 & R5 & A5 & B5 & C5 & D5 & F5 & G5 & I5 & J5).
    + apply (wregs_sub _ a2); [|exact Hr2]. intros r Hr1. unfold wregs in *. rewrite Hq4, Hp4 in Hr1.
      unfold a2. cbn [wpr wq]. rewrite map_app, concat_app.
      cbn [map concat wg_regs] in *. repeat rewrite in_app_iff in *. cbn [In] in *. tauto.
    + unfold a4, wset, a2. cbn [waw]. rewrite B1. exact Hlw.
    + unfold a4, wset, a2. cbn [waf]. rewrite C1. exact Hlf.
    + intros s Hs Hin. unfold wgq_a in Hin. rewrite Hq4, Hs4 in Hin. cbn [map concat wg_smem_slots] in Hin. rewrite !app_nil_r in Hin.
      exact (stage_dis w s (Hps2 s Hin) Hs).
    + rewrite wrun_app, R5. cbn [wrun]. rewrite step_fen. cbn [wrun]. rewrite step_bar. cbn [wrun].
      eexists. split; [reflexivity|].
      split; [cbn [wps]; rewrite B5; exact Hs4|]. split; [cbn [wpr]; rewrite C5; exact Hp4|].
      split.
      { apply (wregs_sub _ a2); [|exact Hr2]. intros r Hr1. unfold wregs in *. cbn [wpr wq] in Hr1. rewrite A5, C5, Hq4, Hp4 in Hr1.
        unfold a2. cbn [wpr wq]. rewrite map_app, concat_app.
        cbn [map concat wg_regs] in *. repeat rewrite in_app_iff in *. cbn [In] in *. tauto. }
      split; [cbn [waw]; exact F5|]. split; [cbn [waf]; exact F5|].
      split.
      { cbn [wv]. rewrite D5. apply vstab_bar. unfold a4, wset, a2. cbn [wv]. apply vstab_bar. rewrite D1. exact Hv. }
      intros u s Hu1 Hu2 Hu3 Hs. cbn [waw waf]. assert (W : nth s (waw a5) false = true).
      { destruct (Nat.eq_dec u (w + ns - 1)) as [->|Hne].
        - apply J5. apply (proj2 (proj2 (Href _))). exact Hs.
        - apply I5. unfold a4, wset, a2. cbn [waw]. rewrite B1. exact (proj1 (Hc u s ltac:(lia) Hu2 ltac:(lia) Hs)). }
      split; exact W.
  - cbn [app]. exists (wset a2 t3). split; [reflexivity|].
    apply Nat.ltb_ge in Est.
    split; [reflexivity|]. split; [reflexivity|]. split.
    { intros r Hr1. apply Hr2. exact Hr1. }
    split; [cbn; rewrite B1; exact Hlw|]. split; [cbn; rewrite C1; exact Hlf|].
    split; [cbn; rewrite D1; exact Hv|].
    intros u s Hu1 Hu2 Hu3 Hs. cbn. rewrite B1, C1. apply (Hc u s); try lia. exact Hs.
Qed.

Lemma wins_run : forall t g k w a, wtile_ok t -> w + k <= wk_nw t -> winv t g w a ->
  exists a', wrun a (concat (map (win_acts t) (seq w k))) = Some a' /\ winv t g (w + k) a'.
Proof.
  intros t g k. induction k as [|k IH]; intros w a Ht Hk Hi.
  - exists a. rewrite Nat.add_0_r. split; [reflexivity|exact Hi].
  - cbn [seq map concat]. rewrite wrun_app.
    destruct (win_run t g w a Ht ltac:(lia) Hi) as (a1 & R1 & H1). rewrite R1.
    destruct (IH (S w) a1 Ht ltac:(lia) H1) as (a2 & R2 & H2). exists a2. split; [exact R2|].
    replace (w + S k) with (S w + k) by lia. exact H2.
Qed.

(** At a tile start: nothing in flight, and the vote bank is fresh or holds an older evaluation. *)
Definition tinv (g : nat) (a : wa) : Prop :=
  wq a = [] /\ wps a = [] /\ wpr a = [] /\ length (waw a) = n /\ length (waf a) = n /\
  (wv a = None \/ exists g' sy rd, wv a = Some (g', sy, rd) /\ g' < g).

Lemma refs_run : forall t us a, wtile_ok t -> wq a = [] -> wps a = [] -> wpr a = [] ->
  length (waw a) = n -> length (waf a) = n ->
  exists a', wrun a (concat (map (wk_ref t) us)) = Some a' /\ wq a' = [] /\ wps a' = [] /\ wpr a' = [] /\ wv a' = wv a /\
    length (waw a') = n /\ length (waf a') = n /\
    (forall s, nth s (waw a) false = true -> nth s (waw a') false = true) /\
    forall u s, In u us -> In s (stage u) -> nth s (waw a') false = true.
Proof.
  intros t us. induction us as [|u us IH]; intros a Ht Hq Hs Hp Hw Hf.
  - exists a. repeat split; auto; intros u s [].
  - cbn [map concat]. rewrite wrun_app. pose proof Ht as Ht'. destruct Ht' as (_ & _ & _ & _ & Href).
    destruct (ref_run (wk_ref t u) a u (proj1 (Href u))) as (a1 & R1 & A1 & B1 & C1 & D1 & F1 & G1 & I1 & J1);
      try assumption.
    + intros r Hr. unfold wregs in Hr. rewrite Hq, Hp in Hr. discriminate.
    + intros s _ Hin. unfold wgq_a in Hin. rewrite Hq, Hs in Hin. destruct Hin.
    + rewrite R1. destruct (IH a1 Ht) as (a2 & R2 & A2 & B2 & C2 & D2 & F2 & G2 & I2 & J2);
        try congruence; try assumption.
      exists a2. split; [exact R2|]. split; [exact A2|]. split; [exact B2|]. split; [exact C2|].
      split; [congruence|]. split; [exact F2|]. split; [exact G2|].
      split; [intros s Hs1; apply I2, I1, Hs1|].
      intros v s [<-|Hv] Hs1; [|exact (J2 v s Hv Hs1)].
      apply I2. apply J1. apply (proj2 (proj2 (Href u))). exact Hs1.
Qed.

Lemma pro_run : forall t g a, wtile_ok t -> tinv g a ->
  exists a', wrun a (pro_acts t) = Some a' /\ winv t g 0 a'.
Proof.
  intros t g a Ht (Hq & Hs & Hp & Hw & Hf & Hv). pose proof Ht as Ht'. destruct Ht' as (Hpre & _ & _ & _ & _).
  unfold pro_acts. rewrite wrun_app.
  destruct (sc0_run (wk_pre t) a Hpre) as (t1 & R1); [unfold wregs; rewrite Hq, Hp; reflexivity|]. rewrite R1.
  rewrite wrun_app.
  destruct (refs_run t (seq 0 (Nat.min (ns - 1) (wk_nw t))) (wset a t1) Ht) as (a2 & R2 & A2 & B2 & C2 & D2 & F2 & G2 & I2 & J2);
    try assumption.
  rewrite R2. cbn [wrun]. rewrite step_fen. cbn [wrun]. rewrite step_bar. cbn [wrun wq wps wpr wt waw waf wv].
  eexists. split; [reflexivity|].
  split; [exact B2|]. split; [exact C2|]. split.
  { intros r Hr. unfold wregs in Hr. cbn [wq wpr] in Hr. rewrite A2, C2 in Hr. discriminate. }
  split; [exact F2|]. split; [exact F2|]. split.
  { rewrite D2. cbn [wset wv]. destruct Hv as [->|(g' & sy & rd & -> & L)]; [left; reflexivity|right; exists g'; split; [reflexivity|exact L]]. }
  intros u s _ Hu2 Hu3 Hs1. assert (W : nth s (waw a2) false = true).
  { apply (J2 u s); [apply in_seq; lia|exact Hs1]. }
  split; exact W.
Qed.

Lemma fin_run : forall t g a, wtile_ok t -> winv t g (wk_nw t) a ->
  exists a', wrun a (fin_acts t g) = Some a' /\ tinv (S g) a'.
Proof.
  intros t g a Ht (Hs & Hp & _ & Hw & Hf & Hv & _). destruct Ht as (_ & Hepi & _).
  unfold fin_acts. cbn [app wrun]. rewrite step_wait. cbn [wrun wstep wq wps wpr wt waw waf wv].
  rewrite Nat.sub_0_r, skipn_all.
  destruct Hv as [Ev|(g' & Ev & L)]; rewrite Ev; cbn [Nat.eqb andb negb].
  all: try (replace (g' <? g) with true by (symmetry; apply Nat.ltb_lt; exact L)); cbn [andb negb wrun wstep wv].
  all: rewrite Nat.eqb_refl; cbn [andb]; rewrite step_bar; cbn [wv]; rewrite !Nat.eqb_refl; cbn [andb wrun].
  all: destruct (sc0_run (wk_epi t) (mk_wa [] (wps a) (wpr a) (wt a) (waw a) (waf a) (Some (g, true, true))) Hepi) as (t1 & R1);
    [unfold wregs; cbn [wpr wq]; rewrite Hp; reflexivity|].
  all: cbn [wq wps wpr wt waw waf wv]; rewrite R1; eexists; split; [reflexivity|].
  all: unfold tinv, wset; cbn [wq wps wpr waw waf wv].
  all: refine (conj eq_refl (conj Hs (conj Hp (conj Hw (conj Hf _))))); right; exists g, true, true; split; [reflexivity|lia].
Qed.

Lemma tile_run : forall t g a, wtile_ok t -> tinv g a ->
  exists a', wrun a (wtile_acts t g) = Some a' /\ tinv (S g) a'.
Proof.
  intros t g a Ht Hi. unfold wtile_acts. rewrite wrun_app.
  destruct (pro_run t g a Ht Hi) as (a1 & R1 & H1). rewrite R1. rewrite wrun_app.
  destruct (wins_run t g (wk_nw t) 0 a1 Ht ltac:(lia) H1) as (a2 & R2 & H2). rewrite R2.
  exact (fin_run t g a2 Ht H2).
Qed.

Lemma tiles_run : forall ts g a, Forall wtile_ok ts -> tinv g a ->
  exists a', wrun a (concat (map (fun p => wtile_acts (snd p) (fst p)) (combine (seq g (length ts)) ts))) = Some a' /\
    tinv (g + length ts) a'.
Proof.
  induction ts as [|t ts IH]; intros g a Hts Hi.
  - exists a. rewrite Nat.add_0_r. split; [reflexivity|exact Hi].
  - inversion Hts as [|? ? Ht Hts']; subst. cbn [length seq combine map concat fst snd]. rewrite wrun_app.
    destruct (tile_run t g a Ht Hi) as (a1 & R1 & H1). rewrite R1.
    destruct (IH (S g) a1 Hts' H1) as (a2 & R2 & H2). exists a2. split; [exact R2|].
    replace (g + S (length ts)) with (S g + length ts) by lia. exact H2.
Qed.

Lemma tinv_init : tinv 0 wa0.
Proof. unfold tinv, wa0. cbn. rewrite !repeat_length. repeat split; auto. Qed.

Theorem wg_prog_wrun : forall ts, Forall wtile_ok ts -> wrun wa0 (wg_prog ts) <> None.
Proof.
  intros ts Hts. destruct (tiles_run ts 0 wa0 Hts tinv_init) as (a & R & _). unfold wg_prog. rewrite R. discriminate.
Qed.

(** The tile program is accepted by the epoch monitor in every schedule of its one role. *)
Theorem wg_prog_bridge_safe : forall ts, Forall wtile_ok ts -> bridge_safe wst0 (solo (wg_prog ts)).
Proof. intros ts Hts. apply wrun_bridge_safe. exact (wg_prog_wrun ts Hts). Qed.

(** *** Settled between the threads of the role *)
(** The wgmma groups in flight never name the vote bank. *)
Definition qv (t : thread_sync) : Prop := forall s, In s (concat (fst (ts_wg t))) \/ In s (snd (ts_wg t)) -> s <> vs.
Definition sat (t : thread_sync) : Prop := settled_at t /\ qv t.
(** At a tile start nothing is unsettled but the vote read of the previous tile. *)
Definition tst (t : thread_sync) : Prop := (ts_w t = [] /\ (forall s, In s (ts_r t) -> s = vs) /\ ts_m t = [] /\
  ts_f t = false /\ ts_fm t = false /\ ts_a t = [] /\ ts_e t = [] /\ ts_l t = false) /\ qv t.

Lemma sat0 : sat thread_sync0.
Proof. split; [exact settled0|]. intros s [[]|[]]. Qed.
Lemma sat_tst : forall t, sat t -> tst t.
Proof. intros t ((A & B & C & D & E & F & G & I) & Q). split; [|exact Q]. repeat split; auto. rewrite B. intros s []. Qed.

Lemma sc0_settle : forall t x, is_sc0 x = true -> settle_step t x = Some t.
Proof. intros t x H. destruct t; destruct x; try discriminate; destruct r; try discriminate; reflexivity. Qed.

Lemma scx_sc0 : forall x, is_scx x = true -> is_sc0 x = true.
Proof. intros x H. destruct x; try discriminate; destruct r; try discriminate; reflexivity. Qed.

Lemma sc0s_settle : forall l (P : thread_sync -> Prop), forallb is_sc0 l = true -> runs_to P P l.
Proof.
  induction l as [|x l IH]; intros P Hl t Ht; [exists t; split; [reflexivity|exact Ht]|].
  cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. cbn [settle_run]. rewrite (sc0_settle t x Hx). exact (IH P Hl t Ht).
Qed.

Lemma scxs_sc0s : forall l, forallb is_scx l = true -> forallb is_sc0 l = true.
Proof. induction l as [|x l IH]; intros H; [reflexivity|]. cbn in *. apply andb_prop in H as [H1 H2]. rewrite (scx_sc0 x H1). exact (IH H2). Qed.

Lemma written_app : forall a b, written (a ++ b) = written a ++ written b.
Proof. intros a b. unfold written. apply flat_map_app. Qed.

Lemma written_stage : forall w l s, forallb (ref_okb w) l = true -> In s (written l) -> In s (stage w).
Proof.
  intros w l s Hl Hs. unfold written in Hs. apply in_flat_map in Hs as (x & Hx & Hs).
  pose proof (proj1 (forallb_forall _ _) Hl x Hx) as E. unfold ref_okb in E.
  destruct x; cbn in Hs; try contradiction. destruct Hs as [<-|[]].
  destruct r; cbn in E; [|discriminate]. apply nat_in_list_true_iff. exact E.
Qed.

Lemma wwrites_settle : forall l t, NoDup (written l) -> (forall x, In x l -> is_sc0 x = true \/ exists s, x = ActGenericWrite 0 s) ->
  ts_l t = false -> (forall s, In s (written l) -> ~ In s (ts_r t)) -> (forall s, In s (written l) -> ~ In s (ts_w t)) ->
  exists t', settle_run t l = Some t' /\ ts_wg t' = ts_wg t.
Proof.
  induction l as [|x l IH]; intros t Hnd Hx Hl Hr Hw; [exists t; split; reflexivity|].
  destruct (Hx x (or_introl eq_refl)) as [Hs|(s & ->)].
  - assert (Ew : written (x :: l) = written l) by (destruct x; try discriminate; destruct r; try discriminate; reflexivity).
    rewrite Ew in Hnd, Hr, Hw. cbn [settle_run]. rewrite (sc0_settle t x Hs). apply IH; try assumption.
    intros y Hy. exact (Hx y (or_intror Hy)).
  - change (written (ActGenericWrite 0 s :: l)) with (s :: written l) in Hnd, Hr, Hw.
    inversion Hnd as [|? ? Hs Hnd']; subst. destruct t as [w rd mb f fm ar ae l0 cp wg bk]. cbn in Hl, Hr, Hw. subst.
    cbn [settle_run settle_step].
    assert (E1 : no_slot_of w [s] = true).
    { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s w) eqn:E; [|reflexivity].
      apply nat_in_list_true_iff in E. exfalso. exact (Hw s (or_introl eq_refl) E). }
    assert (E2 : no_slot_of rd [s] = true).
    { unfold no_slot_of. cbn. rewrite andb_true_r. destruct (nat_in_list s rd) eqn:E; [|reflexivity].
      apply nat_in_list_true_iff in E. exfalso. exact (Hr s (or_introl eq_refl) E). }
    rewrite E1, E2. cbn. destruct (IH (mk_thread_sync (s :: w) rd mb f fm ar ae false cp wg bk)) as (t' & R' & W');
      [exact Hnd'|intros y Hy; exact (Hx y (or_intror Hy))|reflexivity| | |].
    + intros y Hy. exact (Hr y (or_intror Hy)).
    + intros y Hy [->|Hin]; [contradiction|exact (Hw y (or_intror Hy) Hin)].
    + exists t'. split; [exact R'|exact W'].
Qed.

Lemma ref_elems : forall w l x, forallb (ref_okb w) l = true -> In x l -> is_sc0 x = true \/ exists s, x = ActGenericWrite 0 s.
Proof.
  intros w l x Hl Hx. pose proof (proj1 (forallb_forall _ _) Hl x Hx) as E. unfold ref_okb in E.
  destruct (is_scx x) eqn:Ex; [left; exact (scx_sc0 x Ex)|]. right. destruct x; try discriminate. destruct r; [|discriminate].
  exists s. reflexivity.
Qed.

Lemma concat_skipn_in : forall (L : list (list slot_id)) k s, In s (concat (skipn k L)) -> In s (concat L).
Proof. intros L k s H. rewrite <- (firstn_skipn k L), concat_app. apply in_or_app. right. exact H. Qed.
Lemma concat_firstn_in : forall (L : list (list slot_id)) k s, In s (concat (firstn k L)) -> In s (concat L).
Proof. intros L k s H. rewrite <- (firstn_skipn k L), concat_app. apply in_or_app. left. exact H. Qed.

Lemma bar_settle : runs_to qv sat [wbar].
Proof. intros t Q. destruct t. eexists. split; [reflexivity|]. split; [repeat split|exact Q]. Qed.

Lemma fen_settle : runs_to qv qv [wfen].
Proof. intros t Q. destruct t. eexists. split; [reflexivity|exact Q]. Qed.

Lemma wait_settle : forall k, runs_to qv qv [ActWgmmaWait 0 k].
Proof.
  intros k t Q. destruct t as [w rd mb f fm ar ae l cp [q p] bk]. eexists. split; [reflexivity|].
  intros s Hs. apply Q. cbn in Hs |- *. destruct Hs as [Hs|Hs]; [left; exact (concat_skipn_in _ _ _ Hs)|right; exact Hs].
Qed.

Lemma iss_settle : forall w l, forallb (iss_okb w) l = true -> runs_to sat sat l.
Proof.
  intros w l. induction l as [|x l IH]; intros Hl t Ht; [exists t; split; [reflexivity|exact Ht]|].
  cbn [forallb] in Hl. apply andb_prop in Hl as [Hx Hl]. unfold iss_okb in Hx.
  destruct (is_scx x) eqn:Ex.
  - cbn [settle_run]. rewrite (sc0_settle t x (scx_sc0 x Ex)). exact (IH Hl t Ht).
  - cbn [orb] in Hx. destruct x; try discriminate. destruct r; [|discriminate].
    apply andb_prop in Hx as [Hx _]. apply andb_prop in Hx as [_ Hin].
    destruct t as [w0 rd mb f fm ar ae l0 cp [q p] bk]. destruct Ht as ((A & B & C & D & E & F & G & I) & Q). cbn in A, B, C, D, E, F, G, I. subst.
    cbn [settle_run settle_step]. rewrite no_slot_of_nil. cbn. apply IH; [exact Hl|]. split; [repeat split|].
    intros s Hs. cbn in Hs. destruct Hs as [Hs|Hs]; [exact (Q s (or_introl Hs))|].
    apply in_app_or in Hs as [Hs|Hs]; [|exact (Q s (or_intror Hs))].
    pose proof (proj1 (forallb_forall _ _) Hin s Hs) as E. cbn beta in E. apply nat_in_list_true_iff in E.
    exact (proj2 (stage_props _ _ E)).
Qed.

Lemma commit_settle : runs_to sat sat [ActWgmmaCommit 0].
Proof.
  intros t ((A & B & C & D & E & F & G & I) & Q). destruct t as [w rd mb f fm ar ae l cp [q p] bk]. cbn in *. subst.
  eexists. split; [reflexivity|]. split; [repeat split|]. intros s Hs. cbn in Hs. apply Q. cbn.
  destruct Hs as [Hs|[]]. rewrite concat_app in Hs. cbn in Hs. rewrite app_nil_r in Hs. apply in_app_or in Hs. exact Hs.
Qed.

Lemma win_settle : forall t w, wtile_ok t -> runs_to sat sat (win_acts t w).
Proof.
  intros t w (_ & _ & Hiss & Hmid & Href). unfold win_acts.
  apply (runs_to_app _ sat); [intros t0 H0; destruct t0; eexists; split; [reflexivity|exact H0]|].
  apply (runs_to_app _ sat); [exact (iss_settle w _ (Hiss w))|].
  apply (runs_to_app _ sat); [exact commit_settle|].
  apply (runs_to_app _ sat); [exact (sc0s_settle _ _ (scxs_sc0s _ (Hmid w)))|].
  destruct (w + ns - 1 <? wk_nw t).
  - apply (runs_to_app _ qv _ [ActWgmmaWait 0 1]); [intros t0 H0; exact (wait_settle 1 t0 (proj2 H0))|].
    apply (runs_to_app _ sat _ [wbar]); [apply bar_settle|].
    apply (runs_to_app _ qv).
    + intros t0 ((A & B & C & D & E & F & G & I0) & Q). destruct (Href (w + ns - 1)) as (Hr & Hnd & _).
      destruct (wwrites_settle (wk_ref t (w + ns - 1)) t0 Hnd (fun x Hx => ref_elems _ _ x Hr Hx) I0) as (t1 & R1 & W1).
      * rewrite B. intros s _ [].
      * rewrite A. intros s _ [].
      * exists t1. split; [exact R1|]. intros s Hs. rewrite W1 in Hs. exact (Q s Hs).
    + apply (runs_to_app _ qv _ [wfen]); [apply fen_settle|apply bar_settle].
  - intros t0 H0. exists t0. split; [reflexivity|exact H0].
Qed.

Lemma wins_settle : forall t us, wtile_ok t -> runs_to sat sat (concat (map (win_acts t) us)).
Proof.
  intros t us Ht. induction us as [|u us IH]; [intros t0 H0; exists t0; split; [reflexivity|exact H0]|].
  cbn [map concat]. exact (runs_to_app _ _ _ _ _ (win_settle t u Ht) IH).
Qed.

Lemma refs_nodup : forall t m k, wtile_ok t -> k + m <= ns -> NoDup (written (concat (map (wk_ref t) (seq k m)))) /\
  forall s, In s (written (concat (map (wk_ref t) (seq k m)))) -> exists u, k <= u < k + m /\ In s (stg u).
Proof.
  intros t m. induction m as [|m IH]; intros k Ht Hk.
  - split; [constructor|intros s []].
  - pose proof Ht as Ht'. destruct Ht' as (_ & _ & _ & _ & Href). cbn [seq map concat]. rewrite written_app.
    destruct (IH (S k) Ht ltac:(lia)) as (Hnd & Hin).
    assert (Hst : forall s, In s (written (wk_ref t k)) -> In s (stg k)).
    { intros s Hs. pose proof (written_stage k _ s (proj1 (Href k)) Hs) as E. unfold stage in E.
      rewrite Nat.mod_small in E by lia. exact E. }
    split.
    + apply NoDup_app; [exact (proj1 (proj2 (Href k)))|exact Hnd|].
      intros s H1 H2. destruct (Hin s H2) as (u & Hu & Hs2). destruct Hstg as (_ & _ & Hd).
      exact (Hd k u s ltac:(lia) ltac:(lia) ltac:(lia) (Hst s H1) Hs2).
    + intros s Hs. apply in_app_or in Hs as [Hs|Hs].
      * exists k. split; [lia|exact (Hst s Hs)].
      * destruct (Hin s Hs) as (u & Hu & Hs2). exists u. split; [lia|exact Hs2].
Qed.

Lemma pro_settle : forall t, wtile_ok t -> runs_to tst sat (pro_acts t).
Proof.
  intros t Ht. pose proof Ht as Ht'. destruct Ht' as (Hpre & _ & _ & _ & Href). unfold pro_acts.
  apply (runs_to_app _ tst); [exact (sc0s_settle _ _ Hpre)|].
  apply (runs_to_app _ qv).
  - intros t0 ((A & B & C & D & E & F & G & I0) & Q).
    destruct (refs_nodup t (Nat.min (ns - 1) (wk_nw t)) 0 Ht ltac:(lia)) as (Hnd & Hin).
    destruct (wwrites_settle _ t0 Hnd) as (t1 & R1 & W1).
    + intros x Hx. apply in_concat in Hx as (l & Hl & Hx). apply in_map_iff in Hl as (u & <- & _).
      exact (ref_elems u _ x (proj1 (Href u)) Hx).
    + exact I0.
    + intros s Hs Hr. apply B in Hr. subst. destruct (Hin vs Hs) as (u & Hu & Hs2). destruct Hstg as (_ & Hl & _).
      exact (proj2 (Hl u vs ltac:(lia) Hs2) eq_refl).
    + rewrite A. intros s _ [].
    + exists t1. split; [exact R1|]. intros s Hs. rewrite W1 in Hs. exact (Q s Hs).
  - apply (runs_to_app _ qv _ [wfen]); [apply fen_settle|apply bar_settle].
Qed.

Lemma fin_settle : forall t g, wtile_ok t -> runs_to sat tst (fin_acts t g).
Proof.
  intros t g (_ & Hepi & _). unfold fin_acts.
  apply (runs_to_app _ tst); [|exact (sc0s_settle _ _ Hepi)].
  intros t0 ((A & B & C & D & E & F & G & I0) & Q). destruct t0 as [w rd mb f fm ar ae l cp [q p] bk]. cbn in *. subst.
  assert (Hr : existsb (Nat.eqb vs) (concat (firstn (length q - 0) q) ++ []) = false).
  { destruct (existsb (Nat.eqb vs) (concat (firstn (length q - 0) q) ++ [])) eqn:E; [|reflexivity]. exfalso.
    change (nat_in_list vs (concat (firstn (length q - 0) q) ++ []) = true) in E.
    apply nat_in_list_true_iff in E. rewrite app_nil_r in E.
    exact (Q vs (or_introl (concat_firstn_in _ _ _ E)) eq_refl). }
  cbn [settle_run settle_step app]. rewrite Hr. cbn.
  eexists. split; [reflexivity|]. split.
  - repeat split. intros s [->|[]]. reflexivity.
  - intros s Hs. apply Q. cbn in Hs |- *. destruct Hs as [Hs|Hs]; [left; exact (concat_skipn_in _ _ _ Hs)|right; exact Hs].
Qed.

Lemma tile_settle : forall t g, wtile_ok t -> runs_to tst tst (wtile_acts t g).
Proof.
  intros t g Ht. unfold wtile_acts. apply (runs_to_app _ sat); [exact (pro_settle t Ht)|].
  apply (runs_to_app _ sat); [exact (wins_settle t _ Ht)|exact (fin_settle t g Ht)].
Qed.

Lemma tiles_settle : forall ts g, Forall wtile_ok ts ->
  runs_to tst tst (concat (map (fun p => wtile_acts (snd p) (fst p)) (combine (seq g (length ts)) ts))).
Proof.
  induction ts as [|t ts IH]; intros g Hts; [intros t0 H0; exists t0; split; [reflexivity|exact H0]|].
  inversion Hts as [|? ? Ht Hts']; subst. cbn [length seq combine map concat fst snd].
  exact (runs_to_app _ _ _ _ _ (tile_settle t g Ht) (IH (S g) Hts')).
Qed.

Theorem wg_prog_settled : forall ts, Forall wtile_ok ts -> thread_settled (wg_prog ts).
Proof.
  intros ts Hts. destruct (tiles_settle ts 0 Hts thread_sync0 (sat_tst _ sat0)) as (t & E & _).
  unfold thread_settled, wg_prog. rewrite E. discriminate.
Qed.

(** The one-role theorem of the tile program: accepted in every schedule and settled between the role's threads. *)
Theorem wg_prog_one_role : forall ts, Forall wtile_ok ts ->
  bridge_safe wst0 (solo (wg_prog ts)) /\ thread_settled (wg_prog ts).
Proof. intros ts Hts. split; [exact (wg_prog_bridge_safe ts Hts)|exact (wg_prog_settled ts Hts)]. Qed.

(** With the kernel's register setup in front: scalar work of the role, then the tile program. *)
Theorem wg_kernel_one_role : forall pre ts, forallb is_sc0 pre = true -> Forall wtile_ok ts ->
  bridge_safe wst0 (solo (pre ++ wg_prog ts)) /\ thread_settled (pre ++ wg_prog ts).
Proof.
  intros pre ts Hp Hts. split.
  - apply wrun_bridge_safe. rewrite wrun_app.
    destruct (sc0_run pre wa0 Hp eq_refl) as (t1 & R1). rewrite R1.
    assert (Hi : tinv 0 (wset wa0 t1)) by exact tinv_init.
    destruct (tiles_run ts 0 _ Hts Hi) as (a & R & _). unfold wg_prog. rewrite R. discriminate.
  - destruct (runs_to_app _ _ _ _ _ (sc0s_settle pre tst Hp) (tiles_settle ts 0 Hts) thread_sync0 (sat_tst _ sat0))
      as (t & E & _).
    unfold thread_settled, wg_prog. rewrite E. discriminate.
Qed.

End WgProgram.

End WgOneRole.
