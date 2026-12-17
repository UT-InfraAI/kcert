(** * Non-Invasive [stmatrix] + TMA-Store Epilogue Extension for Ping-Pong [wgmma]

    Clean modular companion to [Kcert.Analyses.staged.PingPongWgmmaKernel]
    proving that extending each consumer warpgroup's non-overlapping epilogue
    [ppt_epi] with:
    - [stmatrix.sync.aligned.m8n8.x4.shared.b16] to a consumer-private SMEM
      epilogue slot disjoint from the TMA input ring ([ActGenericWrite c s_c]),
    - [fence.proxy.async.shared::cta] ([ActFenceProxyAsync c false]),
    - warpgroup-local [bar.sync (1 + c), 128] ([ActBarSync (pp_epi_bar c) [c] 128]),
    - [cp.async.bulk.tensor.global.shared::cta] TMA store ([ActBulkStoreIssue c [s_c]]),
    - [cp.async.bulk.commit_group] ([ActBulkCommit c]),
    - [cp.async.bulk.wait_group.read 0] ([ActBulkWait c 0]),
    - warpgroup-local [bar.sync (1 + c), 128] before the next tile's [stmatrix],
    preserves full race-freedom ([bridge_safe]), deadlock-freedom / phase
    soundness ([thread_phased]), private slot disjointness, and intra-warp
    [stmatrix.m8n8.x4] write-race-freedom ([pingpong_stmatrix_tma_epilogue_sound],
    all [Closed under the global context]). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia ZArith.ZArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge
  PtxStMatrix TmaBulkStore.
From Kcert.Analyses.staged Require Import PhasedRingDef PingPongWgmmaKernel StMatrixTheory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** 1. Consumer-Private [stmatrix] + TMA-Store Epilogue Definition *)

Definition pp_epi_n_slots (rp : pp_ring_params) : nat := ppr_n_slots rp + 2.
Definition pp_epi_slot (rp : pp_ring_params) (c : role_id) : slot_id := ppr_n_slots rp + c.
Definition pp_epi_bar (c : role_id) : bar_id := 1 + c.

Definition pp_epi_st0 (rp : pp_ring_params) : epoch_state :=
  init_epoch_state pp_n_roles (pp_epi_n_slots rp) pp_threads.

Definition pp_stmatrix_tma_epi_acts (s_c : slot_id) (c : role_id) : list epoch_action :=
  [ ActGenericWrite c s_c;
    ActFenceProxyAsync c false;
    ActBarSync (pp_epi_bar c) [c] 128;
    ActBulkStoreIssue c [s_c];
    ActBulkCommit c;
    ActBulkWait c 0;
    ActBarSync (pp_epi_bar c) [c] 128 ].

Definition pp_epi_tile (rp : pp_ring_params) (c : role_id) (tl : pp_cons_tile) : pp_cons_tile :=
  mk_pp_cons_tile (ppt_pre tl) (ppt_chunks tl)
    (ppt_epi tl ++ pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c).

Definition pp_epi_prog (rp : pp_ring_params) (P : pp_program) : pp_program :=
  mk_pp_program
    (pp_rounds P) (pp_chunks P) (pp_init_pre P) (pp_prod_ch P)
    (fun c t => if c <? 2 then pp_epi_tile rp c (pp_tile P c t) else pp_tile P c t)
    (pp_tail_pre P) (pp_tail_post P).

Definition pp_epi_progs (rp : pp_ring_params) (P : pp_program) : role_progs :=
  pp_progs rp (pp_epi_prog rp P).

(** Consumer epilogue slots are strictly disjoint from the TMA input ring and from each other. *)
Lemma pp_epi_slots_disjoint_from_ring : forall rp,
  pp_ring_wf rp ->
  pp_epi_slot rp 0 <> pp_epi_slot rp 1 /\
  forall c s, c < 2 -> s < ppr_R rp -> ~ In (pp_epi_slot rp c) (ppr_stage_slots rp s).
Proof.
  intros rp Hwf. split; [unfold pp_epi_slot; lia|].
  intros c s Hc Hs Hin.
  destruct (ppr_Hslots_ok rp Hwf s Hs) as [_ [_ Hlt]].
  rewrite Forall_forall in Hlt. specialize (Hlt _ Hin).
  unfold pp_epi_slot in Hlt. lia.
Qed.

(** Intra-warp [stmatrix.m8n8.x4] writes into a consumer's private epilogue slot are write-race-free. *)
Lemma pp_epi_stmatrix_no_write_race : forall trans row_ptrs l1 r1 h1 l2 r2 h2,
  stmatrix_row_ptrs_valid StMatrixX4 row_ptrs ->
  l1 < 32 -> r1 < 4 -> h1 < 2 ->
  l2 < 32 -> r2 < 4 -> h2 < 2 ->
  (l1, r1, h1) <> (l2, r2, h2) ->
  (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
          stmatrix_write_addr trans row_ptrs l2 r2 h2) >= 2)%Z.
Proof.
  intros trans row_ptrs l1 r1 h1 l2 r2 h2 Hvalid Hl1 Hr1 Hh1 Hl2 Hr2 Hh2 Hne.
  destruct (Z_ge_lt_dec (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
                                stmatrix_write_addr trans row_ptrs l2 r2 h2)) 2) as [Hge | Hlt];
    [exact Hge|].
  exfalso. apply Hne.
  destruct (stmatrix_no_write_race StMatrixX4 trans row_ptrs l1 r1 h1 l2 r2 h2
    Hvalid Hl1 Hr1 Hh1 Hl2 Hr2 Hh2 Hlt) as [-> [-> ->]]. reflexivity.
Qed.

(** ** 2. Epilogue Block Insertion and Base-Action Characterization *)

Inductive epi_inserted (ep : list epoch_action) : list epoch_action -> list epoch_action -> Prop :=
| EiNil : epi_inserted ep [] []
| EiCons : forall a lb le, epi_inserted ep lb le -> epi_inserted ep (a :: lb) (a :: le)
| EiBlock : forall lb le, epi_inserted ep lb le -> epi_inserted ep lb (ep ++ le).

Lemma epi_inserted_refl : forall ep l, epi_inserted ep l l.
Proof. intros ep l. induction l; constructor; auto. Qed.

Lemma epi_inserted_app : forall ep lb1 le1 lb2 le2,
  epi_inserted ep lb1 le1 -> epi_inserted ep lb2 le2 ->
  epi_inserted ep (lb1 ++ lb2) (le1 ++ le2).
Proof.
  intros ep lb1 le1 lb2 le2 H1 H2.
  induction H1; cbn; [exact H2 | constructor; exact IHepi_inserted |].
  rewrite <- app_assoc. constructor. exact IHepi_inserted.
Qed.

Lemma epi_inserted_flat_map : forall ep {A : Type} (f g : A -> list epoch_action) xs,
  (forall x, In x xs -> epi_inserted ep (f x) (g x)) ->
  epi_inserted ep (flat_map f xs) (flat_map g xs).
Proof.
  intros ep A f g xs H. induction xs as [|x rest IH]; cbn; [constructor|].
  apply epi_inserted_app; [apply H; left; reflexivity | apply IH; intros y Hy; apply H; right; exact Hy].
Qed.

Lemma pp_epi_progs_inserted_cons : forall rp P c,
  c < 2 ->
  epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c)
    (pp_progs rp P c) (pp_epi_progs rp P c).
Proof.
  intros rp P c Hc.
  unfold pp_epi_progs, pp_progs, pp_role_main, pp_epi_prog.
  cbn [pp_rounds pp_chunks pp_init_pre pp_prod_ch pp_tile pp_tail_pre pp_tail_post].
  rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)), (proj2 (Nat.ltb_lt c 2) Hc).
  repeat apply epi_inserted_app; try apply epi_inserted_refl.
  apply epi_inserted_flat_map. intros t _.
  unfold pp_cons_tile_acts, pp_epi_tile.
  cbn [ppt_pre ppt_chunks ppt_epi].
  repeat apply epi_inserted_app; try apply epi_inserted_refl.
  rewrite <- (app_nil_r (ppt_epi (pp_tile P c t))) at 1.
  apply epi_inserted_app; [apply epi_inserted_refl |].
  rewrite <- (app_nil_r (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c)).
  constructor. constructor.
Qed.

Lemma pp_epi_progs_other : forall rp P r,
  2 <= r -> pp_epi_progs rp P r = pp_progs rp P r.
Proof.
  intros rp P r Hr. unfold pp_epi_progs, pp_progs, pp_role_main, pp_epi_prog.
  cbn [pp_rounds pp_chunks pp_init_pre pp_prod_ch pp_tile pp_tail_pre pp_tail_post].
  destruct (Nat.ltb_spec r 3); [|reflexivity].
  destruct (Nat.ltb_spec r 2); [lia | reflexivity].
Qed.

(** Every action that can ever appear in a base ping-pong program [pp_progs rp P]. *)
Definition pp_base_act (rp : pp_ring_params) (a : epoch_action) : Prop :=
  match a with
  | ActScalarRegRead r _ | ActScalarRegWrite r _ => r < 3
  | ActBarSync b ps n => b = 0 /\ ps = [0; 1; 2] /\ n = 384
  | ActMbarInit r _ arr => r = pp_prod /\ 0 < arr
  | ActFenceMbarInit r => r = pp_prod
  | ActMbarExpectTx r _ _ el => r = pp_prod /\ el = true
  | ActMbarTmaIssue r _ ss => r = pp_prod /\ Forall (fun x => x < ppr_n_slots rp) ss
  | ActMbarTmaComplete _ => True
  | ActMbarArrive r _ cnt el => r < 2 /\ 0 < cnt /\ el = false
  | ActMbarTryWait r _ _ el => (r = pp_prod /\ el = true) \/ (r < 2 /\ el = false)
  | ActWgmmaFence r | ActWgmmaCommit r | ActWgmmaWait r _ => r < 2
  | ActWgmmaIssue r ss _ => r < 2 /\ Forall (fun x => x < ppr_n_slots rp) ss
  | _ => False
  end.

Lemma pp_sc_base_act : forall rp r a, r < 3 -> is_sc_r r a = true -> pp_base_act rp a.
Proof.
  intros rp r a Hr Hsc. destruct a; try discriminate; cbn in Hsc; apply Nat.eqb_eq in Hsc; subst; exact Hr.
Qed.

Lemma pp_scx_base_act : forall rp r a, r < 3 -> is_scx_r (ppr_AR rp) r a = true -> pp_base_act rp a.
Proof.
  intros rp r a Hr Hsc. destruct a; try discriminate; cbn in Hsc; apply andb_prop in Hsc as [Heq _];
  apply Nat.eqb_eq in Heq; subst; exact Hr.
Qed.

Lemma pp_progs_base_acts : forall rp P r a,
  pp_ring_wf rp -> pp_program_ok rp P ->
  In a (pp_progs rp P r) -> pp_base_act rp a.
Proof.
  intros rp P r a Hwf (HC & Hinit & Hprod & Hcons & Htp & Htq) Hin.
  unfold pp_progs in Hin. destruct (Nat.ltb_spec r 3) as [Hr | _]; [|contradiction].
  rewrite !in_app_iff in Hin.
  destruct Hin as [Hin | [Hin | [Hin | Hin]]].
  - specialize (Hinit r Hr). rewrite forallb_forall in Hinit.
    eapply pp_sc_base_act; [exact Hr | exact (Hinit a Hin)].
  - destruct (Nat.eqb_spec r pp_prod) as [-> | _]; [|contradiction].
    unfold pp_mbar_init_acts in Hin. rewrite in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    + apply in_flat_map in Hin as [s [_ [<- | [<- | []]]]]; cbn; auto with arith.
    + destruct Hin as [<- | [<- | [<- | []]]]; cbn; auto with arith.
  - destruct Hin as [<- | []]; cbn; auto.
  - unfold pp_role_main in Hin. rewrite in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + destruct (Nat.ltb_spec r 2) as [Hr2 | Hr2].
      * apply in_flat_map in Hin as [t [Ht Hin]]. apply in_seq in Ht.
        destruct (Hcons r t Hr2 ltac:(lia)) as (Hpre & Hepi & Hch).
        unfold pp_cons_tile_acts in Hin. rewrite !in_app_iff in Hin.
        destruct Hin as [Hin | [Hin | [Hin | [Hin | Hin]]]].
        -- rewrite forallb_forall in Hpre; eapply pp_sc_base_act; [exact Hr | exact (Hpre a Hin)].
        -- destruct (Nat.eqb_spec r 0); [destruct (0 <? t) |];
             try contradiction; destruct Hin as [<- | []]; cbn; right; split; auto.
        -- apply in_flat_map in Hin as [ck [Hck Hin]]. apply in_seq in Hck.
           destruct (Hch ck ltac:(lia)) as (Hcpre & Hciss & Hcmid).
           unfold pp_cons_chunk_acts in Hin. rewrite !in_app_iff in Hin.
           destruct Hin as [Hin | [Hin | [Hin | [Hin | [Hin | Hin]]]]].
           ++ rewrite forallb_forall in Hcpre. specialize (Hcpre a Hin).
              destruct (ck =? 0); [eapply pp_sc_base_act | eapply pp_scx_base_act]; eauto.
           ++ destruct Hin as [<- | [<- | []]]; cbn; [right; auto | exact Hr2].
           ++ rewrite forallb_forall in Hciss. specialize (Hciss a Hin).
              unfold pp_is_iss_r in Hciss. apply orb_true_iff in Hciss as [Hscx | Hwg].
              ** eapply pp_scx_base_act; eauto.
              ** destruct a; try discriminate. repeat rewrite andb_true_iff in Hwg.
                 destruct Hwg as [[[[Hq _] _] Hss] _]. apply Nat.eqb_eq in Hq; subst.
                 split; [exact Hr2|].
                 apply Forall_forall. intros x Hx.
                 rewrite forallb_forall in Hss. specialize (Hss x Hx).
                 apply nat_in_list_true_iff in Hss.
                 assert (Hm : ((2 * t + r) * pp_chunks P + ck) mod ppr_R rp < ppr_R rp)
                   by (apply Nat.mod_upper_bound; pose proof (ppr_HR rp Hwf); lia).
                 destruct (ppr_Hslots_ok rp Hwf _ Hm) as [_ [_ Hlt]].
                 rewrite Forall_forall in Hlt; exact (Hlt x Hss).
           ++ destruct Hin as [<- | []]; cbn; exact Hr2.
           ++ rewrite forallb_forall in Hcmid; eapply pp_scx_base_act; eauto.
           ++ destruct (negb (ck =? 0)); [|contradiction].
              destruct Hin as [<- | [<- | []]]; cbn; auto with arith.
        -- destruct Hin as [<- | [<- | [<- | []]]]; cbn; auto with arith.
        -- rewrite forallb_forall in Hepi; eapply pp_sc_base_act; [exact Hr | exact (Hepi a Hin)].
      * assert (Hr_eq : r = pp_prod) by (unfold pp_prod; lia). subst r.
        apply in_flat_map in Hin as [g [Hg Hin]]. apply in_seq in Hg.
        destruct (Hprod g ltac:(lia)) as (Hppre & Hpmid & Hppost).
        unfold pp_prod_chunk_acts in Hin. rewrite !in_app_iff in Hin.
        destruct Hin as [Hin | [Hin | [Hin | [Hin | [Hin | Hin]]]]].
        -- rewrite forallb_forall in Hppre; eapply pp_sc_base_act; [exact Hr | exact (Hppre a Hin)].
        -- destruct Hin as [<- | []]; cbn; left; auto.
        -- rewrite forallb_forall in Hpmid; eapply pp_sc_base_act; [exact Hr | exact (Hpmid a Hin)].
        -- destruct Hin as [<- | []]; cbn; auto.
        -- apply in_map_iff in Hin as [x [<- Hx]]. cbn. split; [reflexivity|].
           assert (Hm : g mod ppr_R rp < ppr_R rp)
             by (apply Nat.mod_upper_bound; pose proof (ppr_HR rp Hwf); lia).
           destruct (ppr_Hslots_ok rp Hwf _ Hm) as [_ [_ Hlt]].
           rewrite Forall_forall in Hlt. constructor; [exact (Hlt x Hx) | constructor].
        -- rewrite forallb_forall in Hppost; eapply pp_sc_base_act; [exact Hr | exact (Hppost a Hin)].
    + unfold pp_role_tail in Hin. rewrite !in_app_iff in Hin.
      destruct Hin as [Hin | [Hin | Hin]].
      * specialize (Htp r Hr). rewrite forallb_forall in Htp; eapply pp_sc_base_act; eauto.
      * destruct (ppr_trailing_bar rp); [|contradiction].
        destruct Hin as [<- | []]; cbn; auto.
      * specialize (Htq r Hr). rewrite forallb_forall in Htq; eapply pp_sc_base_act; eauto.
Qed.

(** ** 3. Order-Preserving Clock Embedding ([val_ok]) *)

Definition strict_mono (f : nat -> nat) : Prop :=
  forall a b, a < b -> f a < f b.

Lemma strict_mono_le : forall f, strict_mono f -> forall a b, a <= b -> f a <= f b.
Proof.
  intros f Hm a b Hab. destruct (Nat.eq_dec a b) as [-> | Hne]; [lia | specialize (Hm a b ltac:(lia)); lia].
Qed.

Lemma strict_mono_max : forall f, strict_mono f -> forall a b, f (Nat.max a b) = Nat.max (f a) (f b).
Proof.
  intros f Hm a b. destruct (Nat.le_ge_cases a b) as [H | H].
  - rewrite Nat.max_r by exact H. rewrite Nat.max_r by (apply strict_mono_le; auto). reflexivity.
  - rewrite Nat.max_l by exact H. rewrite Nat.max_l by (apply strict_mono_le; auto). reflexivity.
Qed.

Definition val_ok (f : nat -> nat) (cur bump v_base v_ext : nat) : Prop :=
  v_base <= cur /\
  f v_base <= v_ext /\
  (v_base < cur -> v_ext < f (S v_base)) /\
  v_ext <= f cur + bump.

Definition phi_step (f : nat -> nat) (cur bump n : nat) : nat :=
  if n <=? cur then f n else S (f cur + bump) + (n - S cur).

Lemma strict_mono_id : strict_mono (fun n => n).
Proof. intros a b H; exact H. Qed.

Lemma strict_mono_phi_step : forall f cur bump,
  strict_mono f -> strict_mono (phi_step f cur bump).
Proof.
  intros f cur bump Hm a b Hab. unfold phi_step.
  destruct (Nat.leb_spec a cur), (Nat.leb_spec b cur).
  - apply Hm; exact Hab.
  - pose proof (strict_mono_le f Hm a cur ltac:(lia)). lia.
  - lia.
  - lia.
Qed.

Lemma phi_step_old : forall f cur bump n, n <= cur -> phi_step f cur bump n = f n.
Proof. intros f cur bump n H. unfold phi_step. rewrite (proj2 (Nat.leb_le n cur) H). reflexivity. Qed.

Lemma phi_step_next : forall f cur bump, phi_step f cur bump (S cur) = S (f cur + bump).
Proof.
  intros f cur bump. unfold phi_step.
  destruct (Nat.leb_spec (S cur) cur); [lia | lia].
Qed.

Lemma val_ok_zero : forall f cur bump, strict_mono f -> f 0 = 0 -> val_ok f cur bump 0 0.
Proof.
  intros f cur bump Hm Hz. unfold val_ok.
  repeat split; try lia.
  intro H. pose proof (Hm 0 1 ltac:(lia)). lia.
Qed.

Lemma val_ok_max : forall f cur bump a1 b1 a2 b2,
  strict_mono f ->
  val_ok f cur bump a1 b1 -> val_ok f cur bump a2 b2 ->
  val_ok f cur bump (Nat.max a1 a2) (Nat.max b1 b2).
Proof.
  intros f cur bump a1 b1 a2 b2 Hm (Ha1 & Hf1 & Hlt1 & Hup1) (Ha2 & Hf2 & Hlt2 & Hup2).
  unfold val_ok. repeat split; try lia.
  - rewrite strict_mono_max by exact Hm. lia.
  - intro Hmax.
    assert (H1 : b1 < f (S (Nat.max a1 a2))).
    { pose proof (Hlt1 ltac:(lia)). pose proof (strict_mono_le f Hm (S a1) (S (Nat.max a1 a2)) ltac:(lia)). lia. }
    assert (H2 : b2 < f (S (Nat.max a1 a2))).
    { pose proof (Hlt2 ltac:(lia)). pose proof (strict_mono_le f Hm (S a2) (S (Nat.max a1 a2)) ltac:(lia)). lia. }
    lia.
Qed.

Lemma val_ok_bump_ext : forall f cur bump vb ve,
  val_ok f cur bump vb ve -> val_ok f cur (S bump) vb ve.
Proof. intros f cur bump vb ve (H1 & H2 & H3 & H4); repeat split; lia. Qed.

Lemma val_ok_own_bump : forall f cur bump,
  val_ok f cur (S bump) cur (S (f cur + bump)).
Proof. intros f cur bump; repeat split; lia. Qed.

Lemma val_ok_step_old : forall f cur bump vb ve,
  val_ok f cur bump vb ve ->
  val_ok (phi_step f cur bump) (S cur) 0 vb ve.
Proof.
  intros f cur bump vb ve (H1 & H2 & H3 & H4).
  unfold val_ok. rewrite phi_step_old by exact H1. rewrite phi_step_next.
  repeat split; try lia.
  intros _. destruct (Nat.eq_dec vb cur) as [-> | Hne].
  - rewrite phi_step_next. lia.
  - rewrite phi_step_old by lia. apply H3; lia.
Qed.

Lemma val_ok_step_new : forall f cur bump,
  val_ok (phi_step f cur bump) (S cur) 0 (S cur) (S (f cur + bump)).
Proof.
  intros f cur bump. unfold val_ok. rewrite phi_step_next. repeat split; lia.
Qed.

Lemma val_ok_happens_after : forall f cur bump we vb ve,
  strict_mono f -> we <= cur -> val_ok f cur bump vb ve ->
  (we <=? vb) = (f we <=? ve).
Proof.
  intros f cur bump we vb ve Hm Hwe (Hvb & Hf & Hlt & _).
  destruct (Nat.leb_spec we vb) as [Hle | Hgt].
  - symmetry. apply Nat.leb_le. pose proof (strict_mono_le f Hm we vb Hle). lia.
  - symmetry. apply Nat.leb_gt.
    pose proof (Hlt ltac:(lia)).
    pose proof (strict_mono_le f Hm (S vb) we ltac:(lia)). lia.
Qed.

(** ** 4. Simulation Invariant ([epi_sim]) and Epilogue Step Safety *)

Definition ep_suffix (rp : pp_ring_params) (c ph : nat) : list epoch_action :=
  skipn ph (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c).

Definition epi_slot_inv (rp : pp_ring_params) (st : epoch_state) (c ph : nat) : Prop :=
  let s_c := pp_epi_slot rp c in
  let sl := es_slots st s_c in
  let rs := es_roles st c in
  let vc := rs_vc rs c in
  match ph with
  | 0 =>
      sl_owner sl = OwnerNone /\
      (sl_writer sl = None \/ exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      (forall rr re, In (rr, re) (sl_readers sl) -> rr = c /\ re <= vc) /\
      rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []
  | 1 =>
      sl_owner sl = OwnerNone /\ sl_proxy sl = VisGeneric /\
      (exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      sl_readers sl = [] /\
      rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []
  | 2 | 3 =>
      sl_owner sl = OwnerNone /\ sl_proxy sl = VisBoth /\
      (exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      sl_readers sl = [] /\
      rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []
  | 4 =>
      sl_owner sl = OwnerBulkStore c /\ sl_proxy sl = VisBoth /\
      (exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      sl_readers sl = [] /\
      rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [s_c]
  | 5 =>
      sl_owner sl = OwnerBulkStore c /\ sl_proxy sl = VisBoth /\
      (exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      sl_readers sl = [] /\
      rs_bulk_queue rs = [[s_c]] /\ rs_bulk_pending rs = []
  | 6 =>
      sl_owner sl = OwnerNone /\
      (exists e, sl_writer sl = Some (c, e) /\ e <= vc) /\
      (forall rr re, In (rr, re) (sl_readers sl) -> rr = c /\ re <= vc) /\
      rs_bulk_queue rs = [] /\ rs_bulk_pending rs = []
  | _ => False
  end.

Definition vc_sim (phi : role_id -> nat -> nat) (cur bump : role_id -> nat)
    (vc_b vc_e : vclock) : Prop :=
  forall r, val_ok (phi r) (cur r) (bump r) (vc_b r) (vc_e r).

Definition epoch_pairs_sim (phi : role_id -> nat -> nat) (cur : role_id -> nat)
    (ps_b ps_e : list (role_id * nat)) : Prop :=
  Forall2 (fun pb pe => fst pb = fst pe /\ fst pb < 2 /\ snd pb <= cur (fst pb) /\
                        snd pe = phi (fst pb) (snd pb)) ps_b ps_e.

Definition ring_slot_sim (phi : role_id -> nat -> nat) (cur : role_id -> nat)
    (sl_b sl_e : slot_record) : Prop :=
  sl_proxy sl_e = sl_proxy sl_b /\
  sl_owner sl_e = sl_owner sl_b /\
  (sl_writer sl_b = None /\ sl_writer sl_e = None \/
   exists e, sl_writer sl_b = Some (pp_env_role, e) /\ sl_writer sl_e = Some (pp_env_role, e)) /\
  epoch_pairs_sim phi cur (sl_readers sl_b) (sl_readers sl_e).

Definition mbar_sim (phi : role_id -> nat -> nat) (cur bump : role_id -> nat)
    (mb_b mb_e : mbar_record) : Prop :=
  mb_init_arrivals mb_e = mb_init_arrivals mb_b /\
  mb_init_role mb_e = pp_prod /\
  mb_init_role mb_b = pp_prod /\
  mb_init_vc mb_e pp_prod = mb_init_vc mb_b pp_prod /\
  mb_init_vc mb_b pp_prod <= cur pp_prod /\
  mb_fenced_init mb_e = mb_fenced_init mb_b /\
  mb_phase mb_e = mb_phase mb_b /\
  mb_arrived mb_e = mb_arrived mb_b /\
  mb_pending_tx mb_e = mb_pending_tx mb_b /\
  mb_issued_tmas mb_e = mb_issued_tmas mb_b /\
  mb_completed_tmas mb_e = mb_completed_tmas mb_b /\
  vc_sim phi cur bump (mb_phase_vc mb_b) (mb_phase_vc mb_e) /\
  mb_phase_slots mb_e = mb_phase_slots mb_b /\
  (forall p,
     match mb_completed_vcs mb_b p, mb_completed_vcs mb_e p with
     | None, None => True
     | Some vb, Some ve => vc_sim phi cur bump vb ve
     | _, _ => False
     end).

Record epi_sim (rp : pp_ring_params) (phi : role_id -> nat -> nat)
    (bump : role_id -> nat) (ph : role_id -> nat)
    (st_b st_e : epoch_state) : Prop := {
  esim_n_roles_b : es_n_roles st_b = pp_n_roles;
  esim_n_roles_e : es_n_roles st_e = pp_n_roles;
  esim_n_slots_b : es_n_slots st_b = ppr_n_slots rp;
  esim_n_slots_e : es_n_slots st_e = pp_epi_n_slots rp;
  esim_threads_b : es_role_threads st_b = pp_threads;
  esim_threads_e : es_role_threads st_e = pp_threads;
  esim_mono : forall r, strict_mono (phi r) /\ phi r 0 = 0;
  esim_other_id : forall r, 2 <= r -> (forall n, phi r n = n) /\ bump r = 0;
  esim_own_vc : forall r,
    rs_vc (es_roles st_e r) r = phi r (rs_vc (es_roles st_b r) r) + bump r;
  esim_vc : forall q,
    vc_sim phi (fun r => rs_vc (es_roles st_b r) r) bump
      (rs_vc (es_roles st_b q)) (rs_vc (es_roles st_e q));
  esim_role_queues : forall q,
    rs_cp_queue (es_roles st_e q) = rs_cp_queue (es_roles st_b q) /\
    rs_cp_pending (es_roles st_e q) = rs_cp_pending (es_roles st_b q) /\
    rs_wgmma_queue (es_roles st_e q) = rs_wgmma_queue (es_roles st_b q) /\
    rs_wgmma_pending_smem (es_roles st_e q) = rs_wgmma_pending_smem (es_roles st_b q) /\
    rs_wgmma_pending_regs (es_roles st_e q) = rs_wgmma_pending_regs (es_roles st_b q) /\
    rs_wgmma_touched_regs (es_roles st_e q) = rs_wgmma_touched_regs (es_roles st_b q);
  esim_wgmma_ring : forall q,
    Forall (fun s => s < ppr_n_slots rp) (rs_wgmma_pending_smem (es_roles st_b q)) /\
    Forall (fun g => Forall (fun s => s < ppr_n_slots rp) (wg_smem_slots g)) (rs_wgmma_queue (es_roles st_b q));
  esim_ring_slots : forall s, s < ppr_n_slots rp ->
    ring_slot_sim phi (fun r => rs_vc (es_roles st_b r) r) (es_slots st_b s) (es_slots st_e s);
  esim_epi_slot : forall c, c < 2 -> epi_slot_inv rp st_e c (ph c);
  esim_mbars : forall m,
    match es_mbars st_b m, es_mbars st_e m with
    | None, None => True
    | Some mb_b, Some mb_e => mbar_sim phi (fun r => rs_vc (es_roles st_b r) r) bump mb_b mb_e
    | _, _ => False
    end;
  esim_mbar_ids : es_mbar_ids st_e = es_mbar_ids st_b;
  esim_bar0 : es_bars st_e 0 = es_bars st_b 0;
  esim_epi_bar : forall c, c < 2 ->
    es_bars st_e (pp_epi_bar c) = None \/ es_bars st_e (pp_epi_bar c) = Some ([c], 128);
  esim_unfenced_b : es_unfenced st_b = [];
  esim_unfenced_e : es_unfenced st_e = []
}.

Definition prog_sim (rp : pp_ring_params) (ph : role_id -> nat) (p_b p_e : role_progs) : Prop :=
  (forall r a, In a (p_b r) -> pp_base_act rp a) /\
  (forall r, 2 <= r -> p_e r = p_b r) /\
  (forall c, c < 2 ->
     ph c <= 6 /\
     if ph c =? 0
     then epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) (p_b c) (p_e c)
     else exists rest, p_e c = ep_suffix rp c (ph c) ++ rest /\
            epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) (p_b c) rest).

(** Initial simulation holds for any valid ping-pong kernel. *)
Lemma epi_sim_init : forall rp,
  epi_sim rp (fun _ n => n) (fun _ => 0) (fun _ => 0) (pp_st0 rp) (pp_epi_st0 rp).
Proof.
  intro rp.
  unfold pp_st0, pp_epi_st0, init_epoch_state.
  constructor; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intro r. split; [exact strict_mono_id | reflexivity].
  - intros r _. split; [intro; reflexivity | reflexivity].
  - intro r. unfold vc_empty; lia.
  - intros q r. unfold vc_empty. apply val_ok_zero; [exact strict_mono_id | reflexivity].
  - intro q. repeat split; reflexivity.
  - intro q. unfold empty_role_state; cbn. split; constructor.
  - intros s Hs. unfold ring_slot_sim, empty_slot_record; cbn.
    repeat split; try reflexivity; [left; split; reflexivity | constructor].
  - intros c Hc. unfold epi_slot_inv, empty_slot_record, empty_role_state; cbn.
    split; [reflexivity|]. split; [left; reflexivity|].
    split; [intros rr re Hin; destruct Hin | split; reflexivity].
  - intro m. exact I.
  - reflexivity.
  - reflexivity.
  - intros c Hc. left; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma prog_sim_init : forall rp P,
  pp_ring_wf rp -> pp_program_ok rp P ->
  prog_sim rp (fun _ => 0) (pp_progs rp P) (pp_epi_progs rp P).
Proof.
  intros rp P Hwf Hpok. unfold prog_sim. split; [|split].
  - intros r a Hin. exact (pp_progs_base_acts rp P r a Hwf Hpok Hin).
  - intros r Hr. exact (pp_epi_progs_other rp P r Hr).
  - intros c Hc. split; [lia | cbn; exact (pp_epi_progs_inserted_cons rp P c Hc)].
Qed.

(** Helper: upd_nat on functions. *)
Definition fn_upd {A : Type} (f : nat -> A) (k : nat) (v : A) : nat -> A :=
  fun x => if x =? k then v else f x.

Lemma fn_upd_eq : forall {A} (f : nat -> A) k v, fn_upd f k v k = v.
Proof. intros A f k v. unfold fn_upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma fn_upd_neq : forall {A} (f : nat -> A) k v x, x <> k -> fn_upd f k v x = f x.
Proof. intros A f k v x H. unfold fn_upd. destruct (Nat.eqb_spec x k); [contradiction | reflexivity]. Qed.

Lemma pp_epi_layout_ok : layout_okb pp_n_roles pp_threads = true.
Proof. vm_compute; reflexivity. Qed.

Lemma pp_epi_act_wf_cons : forall rp st c a,
  es_n_roles st = pp_n_roles ->
  es_n_slots st = pp_epi_n_slots rp ->
  es_role_threads st = pp_threads ->
  c < 2 ->
  (a = ActGenericWrite c (pp_epi_slot rp c) \/
   a = ActFenceProxyAsync c false \/
   a = ActBarSync (pp_epi_bar c) [c] 128 \/
   a = ActBulkStoreIssue c [pp_epi_slot rp c] \/
   a = ActBulkCommit c \/
   a = ActBulkWait c 0) ->
  act_wf st a = true.
Proof.
  intros rp st c a Hnr Hns Hth Hc Ha.
  eapply act_wf_of_layout; [exact Hnr | exact Hth | exact pp_epi_layout_ok |].
  destruct Ha as [-> | [-> | [-> | [-> | [-> | ->]]]]];
    unfold act_shape_ok, role_ok, slot_ok, pp_epi_slot, pp_epi_bar, role_threads_sum;
    rewrite Hnr; try rewrite Hns; try rewrite Hth;
    unfold pp_n_roles, pp_epi_n_slots; cbn [forallb nodupb nat_in_list].
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)),
            (proj2 (Nat.ltb_lt (ppr_n_slots rp + c) (ppr_n_slots rp + 2)) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)).
    assert (Hb : 1 + c < 16) by lia.
    rewrite (proj2 (Nat.ltb_lt _ 16) Hb). unfold pp_threads; cbn; reflexivity.
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)),
            (proj2 (Nat.ltb_lt (ppr_n_slots rp + c) (ppr_n_slots rp + 2)) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.ltb_lt c 3) ltac:(lia)). reflexivity.
Qed.

Definition fence_step_slot (c : role_id) (vc : vclock) (acc : epoch_state) (s : slot_id) : epoch_state :=
  let sl := es_slots acc s in
  match sl_proxy sl, sl_writer sl with
  | VisGeneric, Some (wr, we) =>
      if (wr =? c) && vc_happens_after vc wr we then
        upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisBoth (sl_owner sl))
      else acc
  | _, _ => acc
  end.

Lemma fold_fence_preserves_meta : forall c vc xs st,
  let st' := fold_left (fence_step_slot c vc) xs st in
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st /\
  es_roles st' = es_roles st /\
  es_mbars st' = es_mbars st /\
  es_mbar_ids st' = es_mbar_ids st /\
  es_bars st' = es_bars st /\
  es_unfenced st' = es_unfenced st.
Proof.
  intros c vc xs. induction xs as [|x rest IH]; intro st; cbn; [repeat split; reflexivity|].
  destruct (IH (fence_step_slot c vc st x)) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8).
  unfold fence_step_slot in *.
  destruct (sl_proxy (es_slots st x)); try (repeat split; assumption).
  destruct (sl_writer (es_slots st x)) as [[wr we]|]; try (repeat split; assumption).
  destruct ((wr =? c) && vc_happens_after vc wr we); cbn in *; repeat split; assumption.
Qed.

Lemma fold_fence_slot_other : forall c vc xs st s,
  (sl_writer (es_slots st s) = None \/ exists wr e, sl_writer (es_slots st s) = Some (wr, e) /\ wr <> c) ->
  es_slots (fold_left (fence_step_slot c vc) xs st) s = es_slots st s.
Proof.
  intros c vc xs. induction xs as [|x rest IH]; intros st s Hwr; cbn; [reflexivity|].
  assert (Hstep : es_slots (fence_step_slot c vc st x) s = es_slots st s).
  { unfold fence_step_slot. destruct (Nat.eqb_spec s x) as [<- | Hne].
    - destruct (sl_proxy (es_slots st s)); try reflexivity.
      destruct Hwr as [-> | [wr [e [-> Hne']]]]; [reflexivity|].
      rewrite (proj2 (Nat.eqb_neq _ _) Hne'). reflexivity.
    - destruct (sl_proxy (es_slots st x)); try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|]; try reflexivity.
      destruct ((wr =? c) && vc_happens_after vc wr we); try reflexivity.
      cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hne). reflexivity. }
  rewrite IH by (rewrite Hstep; exact Hwr). exact Hstep.
Qed.

Lemma fold_fence_slot_both_stable : forall c vc xs st s,
  sl_proxy (es_slots st s) = VisBoth ->
  es_slots (fold_left (fence_step_slot c vc) xs st) s = es_slots st s.
Proof.
  intros c vc xs. induction xs as [|x rest IH]; intros st s Hb; cbn; [reflexivity|].
  assert (Hstep : es_slots (fence_step_slot c vc st x) s = es_slots st s).
  { unfold fence_step_slot. destruct (Nat.eqb_spec s x) as [<- | Hne].
    - rewrite Hb. reflexivity.
    - destruct (sl_proxy (es_slots st x)); try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|]; try reflexivity.
      destruct ((wr =? c) && vc_happens_after vc wr we); try reflexivity.
      cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hne). reflexivity. }
  rewrite IH by (rewrite Hstep; exact Hb). exact Hstep.
Qed.

Lemma fold_fence_slot_promotes : forall c vc xs st s e,
  In s xs ->
  sl_proxy (es_slots st s) = VisGeneric ->
  sl_writer (es_slots st s) = Some (c, e) ->
  e <= vc c ->
  es_slots (fold_left (fence_step_slot c vc) xs st) s =
  mk_slot_record (sl_writer (es_slots st s)) (sl_readers (es_slots st s))
                 VisBoth (sl_owner (es_slots st s)).
Proof.
  intros c vc xs. induction xs as [|x rest IH]; intros st s e Hin Hpx Hwr He; [contradiction|].
  cbn [fold_left].
  destruct (Nat.eqb_spec s x) as [-> | Hne].
  - assert (Hst1 : es_slots (fence_step_slot c vc st x) x =
      mk_slot_record (sl_writer (es_slots st x)) (sl_readers (es_slots st x))
                     VisBoth (sl_owner (es_slots st x))).
    { unfold fence_step_slot. rewrite Hpx, Hwr, Nat.eqb_refl.
      unfold vc_happens_after. rewrite (proj2 (Nat.leb_le _ _) He).
      cbn. rewrite Nat.eqb_refl. reflexivity. }
    rewrite fold_fence_slot_both_stable by (rewrite Hst1; reflexivity). exact Hst1.
  - destruct Hin as [Hbad | Hrest]; [symmetry in Hbad; contradiction|].
    assert (Hst1 : es_slots (fence_step_slot c vc st x) s = es_slots st s).
    { unfold fence_step_slot.
      destruct (sl_proxy (es_slots st x)); try reflexivity.
      destruct (sl_writer (es_slots st x)) as [[wr we]|]; try reflexivity.
      destruct ((wr =? c) && vc_happens_after vc wr we); try reflexivity.
      cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hne). reflexivity. }
    rewrite (IH _ s e Hrest); [rewrite Hst1; reflexivity | rewrite Hst1; exact Hpx | rewrite Hst1; exact Hwr | exact He].
Qed.

Lemma mbar_sim_bump_ext : forall phi cur bump c mb_b mb_e,
  mbar_sim phi cur bump mb_b mb_e ->
  mbar_sim phi cur (fn_upd bump c (S (bump c))) mb_b mb_e.
Proof.
  intros phi cur bump c mb_b mb_e (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  unfold mbar_sim.
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
  split; [exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
  split; [exact A9 | split; [exact A10 | split; [exact A11 | split; [| split; [exact A13 |]]]]]]]]]]]]].
  - intro r. destruct (Nat.eqb_spec r c) as [-> | Hne];
      [rewrite fn_upd_eq; apply val_ok_bump_ext; apply A12 | rewrite fn_upd_neq by exact Hne; apply A12].
  - intro p. specialize (A14 p).
    destruct (mb_completed_vcs mb_b p) as [vb|], (mb_completed_vcs mb_e p) as [ve|]; try exact A14.
    intro r. destruct (Nat.eqb_spec r c) as [-> | Hne];
      [rewrite fn_upd_eq; apply val_ok_bump_ext; apply A14 | rewrite fn_upd_neq by exact Hne; apply A14].
Qed.

Lemma epoch_step_some_outcome : forall st a st',
  epoch_step st a = Some st' -> epoch_step_outcome st a = StepOk st'.
Proof.
  intros st a st' H. unfold epoch_step, epoch_step_outcome in *.
  destruct (act_wf st a); [|discriminate]. cbn [negb].
  destruct a; try (rewrite H; reflexivity).
  cbn [epoch_step_core] in H.
  destruct (es_mbars st m) as [mb|]; [|discriminate].
  destruct (mbar_visible_to (rs_vc (es_roles st r)) r mb); [|discriminate].
  destruct (Bool.eqb (Nat.odd (mb_phase mb)) parity); [discriminate|].
  destruct (mb_phase mb); [inversion H; reflexivity|].
  destruct (mb_completed_vcs mb n); [inversion H; reflexivity | discriminate].
Qed.

(** Every one of the 7 epilogue steps of consumer [c < 2] succeeds and preserves [epi_sim]. *)
Lemma epi_step_preserves_sim : forall rp phi bump ph st_b st_e c a,
  epi_sim rp phi bump ph st_b st_e ->
  c < 2 ->
  ph c <= 6 ->
  nth_error (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) (ph c) = Some a ->
  exists st_e' bump',
    epoch_step st_e a = Some st_e' /\
    epoch_step_outcome st_e a = StepOk st_e' /\
    epi_sim rp phi bump' (fn_upd ph c ((ph c + 1) mod 7)) st_b st_e' /\
    (forall r, r <> c -> bump' r = bump r) /\
    (bump' c = bump c \/ bump' c = S (bump c)).
Proof.
  intros rp phi bump ph st_b st_e c a Hsim Hc Hph Ha.
  assert (Hnr : es_n_roles st_e = pp_n_roles) by exact (esim_n_roles_e _ _ _ _ _ _ Hsim).
  assert (Hns : es_n_slots st_e = pp_epi_n_slots rp) by exact (esim_n_slots_e _ _ _ _ _ _ Hsim).
  assert (Hth : es_role_threads st_e = pp_threads) by exact (esim_threads_e _ _ _ _ _ _ Hsim).
  assert (Hsl : epi_slot_inv rp st_e c (ph c)) by exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc).
  destruct (ph c) as [|[|[|[|[|[|[|k]]]]]]] eqn:Eph; try lia;
    cbn [nth_error pp_stmatrix_tma_epi_acts] in Ha; inversion Ha; subst a; clear Ha.
  - (* ph = 0: ActGenericWrite c (pp_epi_slot rp c) *)
    assert (Hwf : act_wf st_e (ActGenericWrite c (pp_epi_slot rp c)) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    destruct Hsl as (Hown & Hwr & Hrds & Hbq & Hbp).
    assert (Hwritable : slot_writable_by (rs_vc (es_roles st_e c)) (es_slots st_e (pp_epi_slot rp c)) = true).
    { unfold slot_writable_by, slot_owner_is_none, slot_writer_happens_before, slot_readers_happen_before.
      rewrite Hown. cbn [andb].
      apply andb_true_iff; split.
      - destruct Hwr as [-> | [e [-> He]]]; [reflexivity | apply Nat.leb_le; exact He].
      - apply forallb_forall. intros [rr re] Hin.
        destruct (Hrds rr re Hin) as [-> Hle]. apply Nat.leb_le; exact Hle. }
    set (rs := es_roles st_e c).
    set (vc' := vc_inc c (rs_vc rs)).
    set (sl' := mk_slot_record (Some (c, vc' c)) [] VisGeneric OwnerNone).
    set (st' := upd_slot (upd_role st_e c (set_role_vc rs vc')) (pp_epi_slot rp c) sl').
    exists st', (fn_upd bump c (S (bump c))).
    assert (Hstep : epoch_step st_e (ActGenericWrite c (pp_epi_slot rp c)) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. cbn. rewrite Hwritable. reflexivity. }
    split; [exact Hstep | split; [| split; [| split]]].
    + unfold epoch_step_outcome. rewrite Hwf; cbn. rewrite Hwritable; reflexivity.
    + unfold st'; constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim);
        try exact Hnr; try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact Hns;
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact Hth;
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      * intros r Hr. rewrite fn_upd_neq by lia. exact (esim_other_id _ _ _ _ _ _ Hsim r Hr).
      * intro r. destruct (Nat.eqb_spec r c) as [-> | Hne].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; unfold vc', rs; rewrite vc_inc_same.
           rewrite (esim_own_vc _ _ _ _ _ _ Hsim c). lia.
        -- rewrite fn_upd_neq by exact Hne. exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      * intros q r. destruct (Nat.eqb_spec q c) as [-> | Hqc], (Nat.eqb_spec r c) as [-> | Hrc].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; unfold vc', rs; rewrite vc_inc_same.
           rewrite (esim_own_vc _ _ _ _ _ _ Hsim c). apply val_ok_own_bump.
        -- rewrite fn_upd_neq by exact Hrc; cbn [rs_vc set_role_vc]; unfold vc', rs; rewrite vc_inc_other by exact Hrc.
           exact (esim_vc _ _ _ _ _ _ Hsim c r).
        -- rewrite fn_upd_eq. apply val_ok_bump_ext. exact (esim_vc _ _ _ _ _ _ Hsim q c).
        -- rewrite fn_upd_neq by exact Hrc. exact (esim_vc _ _ _ _ _ _ Hsim q r).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | Hne]; cbn; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros s Hs. destruct (Nat.eqb_spec s (pp_epi_slot rp c)) as [Heq | _];
          [unfold pp_epi_slot in Heq; lia | exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs)].
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq. unfold epi_slot_inv; cbn. rewrite !Nat.eqb_refl; cbn.
           repeat split; try reflexivity; try exact Hbq; try exact Hbp.
           exists (vc' c). split; [reflexivity | lia].
        -- rewrite fn_upd_neq by exact Hne.
           pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           assert (Hsne : pp_epi_slot rp c' <> pp_epi_slot rp c) by (unfold pp_epi_slot; lia).
           unfold epi_slot_inv in Hsl' |- *. cbn.
           rewrite (proj2 (Nat.eqb_neq _ _) Hsne), (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
      * intro m. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        exact (mbar_sim_bump_ext _ _ _ c _ _ Hmb).
    + intros r Hne. rewrite fn_upd_neq by exact Hne; reflexivity.
    + right. rewrite fn_upd_eq; reflexivity.
  - (* ph = 1: ActFenceProxyAsync c false *)
    assert (Hwf : act_wf st_e (ActFenceProxyAsync c false) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    destruct Hsl as (Hown & Hpx & [ew [Hwr Hew]] & Hrds & Hbq & Hbp).
    set (vc := rs_vc (es_roles st_e c)).
    set (st1 := fold_left (fence_step_slot c vc) (seq 0 (es_n_slots st_e)) st_e).
    set (st' := set_unfenced st1 (unfenced_clear c (es_unfenced st_e))).
    destruct (fold_fence_preserves_meta c vc (seq 0 (es_n_slots st_e)) st_e)
      as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    fold st1 in F1, F2, F3, F4, F5, F6, F7, F8.
    exists st', bump.
    assert (Hstep : epoch_step st_e (ActFenceProxyAsync c false) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. reflexivity. }
    split; [exact Hstep | split; [| split; [| split]]].
    + unfold epoch_step_outcome. rewrite Hwf. reflexivity.
    + unfold st'; constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try congruence;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim).
      * intro r. rewrite F4. exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      * intro q. rewrite F4. exact (esim_vc _ _ _ _ _ _ Hsim q).
      * intro q. rewrite F4. exact (esim_role_queues _ _ _ _ _ _ Hsim q).
      * intros s Hs.
        unfold st1; rewrite fold_fence_slot_other.
        -- exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs).
        -- destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (_ & _ & [[_ Hn] | [e [_ He]]] & _);
             [left; exact Hn | right; exists pp_env_role, e; split; [exact He | unfold pp_env_role; lia]].
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq. unfold epi_slot_inv; cbn. rewrite F4.
           assert (Hin_seq : In (pp_epi_slot rp c) (seq 0 (es_n_slots st_e)))
             by (apply in_seq; rewrite Hns; unfold pp_epi_slot, pp_epi_n_slots; lia).
           unfold st1; rewrite (fold_fence_slot_promotes c vc _ st_e (pp_epi_slot rp c) ew Hin_seq Hpx Hwr Hew).
           cbn. split; [exact Hown | split; [reflexivity | split; [exists ew; split; assumption | auto]]].
        -- rewrite fn_upd_neq by exact Hne.
           pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           unfold epi_slot_inv in Hsl' |- *. cbn. rewrite F4.
           unfold st1; rewrite fold_fence_slot_other; [exact Hsl'|].
           destruct (ph c') as [|[|[|[|[|[|[|k]]]]]]] eqn:E; cbn in Hsl'; try contradiction;
             try (destruct Hsl' as (_ & [Hn | [e [He _]]] & _); [left; exact Hn | right; exists c', e; auto]);
             try (destruct Hsl' as (_ & _ & [e [He _]] & _); right; exists c', e; auto);
             try (destruct Hsl' as (_ & [e [He _]] & _); right; exists c', e; auto).
      * intro m. rewrite F5. exact (esim_mbars _ _ _ _ _ _ Hsim m).
      * rewrite F6. exact (esim_mbar_ids _ _ _ _ _ _ Hsim).
      * rewrite F7. exact (esim_bar0 _ _ _ _ _ _ Hsim).
      * intros c' Hc'. rewrite F7. exact (esim_epi_bar _ _ _ _ _ _ Hsim c' Hc').
      * rewrite (esim_unfenced_e _ _ _ _ _ _ Hsim). reflexivity.
    + intros; reflexivity.
    + left; reflexivity.
  - (* ph = 2: ActBarSync (pp_epi_bar c) [c] 128 *)
    assert (Hwf : act_wf st_e (ActBarSync (pp_epi_bar c) [c] 128) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    assert (Hbok : bar_ok st_e (pp_epi_bar c) [c] 128 = true).
    { destruct (esim_epi_bar _ _ _ _ _ _ Hsim c Hc) as [Hn | Hs];
        [apply bar_ok_fresh; exact Hn | apply bar_ok_bound_same; exact Hs]. }
    set (st' := bar_sync_apply (bar_bind st_e (pp_epi_bar c) [c] 128) [c]).
    exists st', (fn_upd bump c (S (bump c))).
    assert (Hstep : epoch_step st_e (ActBarSync (pp_epi_bar c) [c] 128) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. cbn [epoch_step_core]. rewrite Hbok. reflexivity. }
    assert (Hroles_st' : forall q, es_roles st' q =
      if q =? c then set_role_vc (es_roles st_e c) (vc_join vc_empty (vc_inc c (rs_vc (es_roles st_e c))))
      else es_roles st_e q).
    { intro q. unfold st', bar_sync_apply, bar_bind.
      destruct (es_bars st_e (pp_epi_bar c)); cbn;
        destruct (Nat.eqb_spec q c) as [-> | Hne];
        [rewrite !Nat.eqb_refl; unfold set_role_vc; destruct (es_roles st_e c); reflexivity
        | reflexivity
        | rewrite !Nat.eqb_refl; unfold set_role_vc; destruct (es_roles st_e c); reflexivity
        | reflexivity]. }
    assert (Hvc_join_empty : forall vc r, vc_join vc_empty vc r = vc r) by (intros; unfold vc_join, vc_empty; lia).
    assert (Hslots_st' : es_slots st' = es_slots st_e).
    { unfold st', bar_sync_apply, bar_bind; destruct (es_bars st_e (pp_epi_bar c)); reflexivity. }
    assert (Hmbars_st' : es_mbars st' = es_mbars st_e /\ es_mbar_ids st' = es_mbar_ids st_e /\
                          es_unfenced st' = es_unfenced st_e /\ es_n_roles st' = es_n_roles st_e /\
                          es_n_slots st' = es_n_slots st_e /\ es_role_threads st' = es_role_threads st_e).
    { unfold st', bar_sync_apply, bar_bind; destruct (es_bars st_e (pp_epi_bar c)); repeat split; reflexivity. }
    destruct Hmbars_st' as (M1 & M2 & M3 & M4 & M5 & M6).
    assert (Hbars_st' : forall b, es_bars st' b =
      if b =? pp_epi_bar c then match es_bars st_e (pp_epi_bar c) with None => Some ([c], 128) | Some br => Some br end
      else es_bars st_e b).
    { intro b. unfold st', bar_sync_apply; cbn. apply bar_bind_bars. }
    split; [exact Hstep | split; [| split; [| split]]].
    + exact (epoch_step_some_outcome _ _ _ Hstep).
    + constructor;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try congruence;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim).
      * intros r Hr. rewrite fn_upd_neq by lia. exact (esim_other_id _ _ _ _ _ _ Hsim r Hr).
      * intro r. rewrite Hroles_st'. destruct (Nat.eqb_spec r c) as [-> | Hne].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c); lia.
        -- rewrite fn_upd_neq by exact Hne. exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      * intros q r. rewrite Hroles_st'.
        destruct (Nat.eqb_spec q c) as [-> | Hqc], (Nat.eqb_spec r c) as [-> | Hrc].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c).
           apply val_ok_own_bump.
        -- rewrite fn_upd_neq by exact Hrc; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_other by exact Hrc.
           exact (esim_vc _ _ _ _ _ _ Hsim c r).
        -- rewrite fn_upd_eq; apply val_ok_bump_ext; exact (esim_vc _ _ _ _ _ _ Hsim q c).
        -- rewrite fn_upd_neq by exact Hrc; exact (esim_vc _ _ _ _ _ _ Hsim q r).
      * intro q. rewrite Hroles_st'. destruct (Nat.eqb_spec q c) as [-> | Hne]; cbn;
          exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros s Hs. rewrite Hslots_st'. exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs).
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq. unfold epi_slot_inv in Hsl |- *.
           rewrite Hslots_st', Hroles_st', Nat.eqb_refl; cbn [rs_vc set_role_vc rs_bulk_queue rs_bulk_pending] in Hsl |- *.
           destruct Hsl as (S1 & S2 & [ew [S3 S4]] & S5 & S6 & S7).
           repeat split; try assumption. exists ew. rewrite Hvc_join_empty, vc_inc_same. split; [exact S3 | lia].
        -- rewrite fn_upd_neq by exact Hne. pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           unfold epi_slot_inv in Hsl' |- *. rewrite Hslots_st', Hroles_st', (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
      * intro m. rewrite M1. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        exact (mbar_sim_bump_ext _ _ _ c _ _ Hmb).
      * rewrite M2. exact (esim_mbar_ids _ _ _ _ _ _ Hsim).
      * rewrite Hbars_st'. unfold pp_epi_bar. cbn. exact (esim_bar0 _ _ _ _ _ _ Hsim).
      * intros c' Hc'. rewrite Hbars_st'. destruct (Nat.eqb_spec (pp_epi_bar c') (pp_epi_bar c)) as [Heq | Hne].
        -- assert (c' = c) by (unfold pp_epi_bar in Heq; lia). subst c'.
           destruct (esim_epi_bar _ _ _ _ _ _ Hsim c Hc) as [-> | ->]; right; reflexivity.
        -- exact (esim_epi_bar _ _ _ _ _ _ Hsim c' Hc').
      * rewrite M3. exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
    + intros r Hne. rewrite fn_upd_neq by exact Hne; reflexivity.
    + right. rewrite fn_upd_eq; reflexivity.
  - (* ph = 3: ActBulkStoreIssue c [pp_epi_slot rp c] *)
    assert (Hwf : act_wf st_e (ActBulkStoreIssue c [pp_epi_slot rp c]) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    destruct Hsl as (Hown & Hpx & [ew [Hwr Hew]] & Hrds & Hbq & Hbp).
    assert (Hsok :
      proxy_async_ok (sl_proxy (es_slots st_e (pp_epi_slot rp c))) &&
      slot_owner_allows_bulk_store c (sl_owner (es_slots st_e (pp_epi_slot rp c))) &&
      slot_has_visible_writer (rs_vc (es_roles st_e c)) (es_slots st_e (pp_epi_slot rp c)) = true).
    { rewrite Hpx, Hown; unfold slot_has_visible_writer, vc_happens_after; rewrite Hwr.
      cbn. apply Nat.leb_le; exact Hew. }
    set (rs := es_roles st_e c).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                  (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs) ([pp_epi_slot rp c] ++ rs_bulk_pending rs)).
    set (sl := es_slots st_e (pp_epi_slot rp c)).
    set (st' := upd_slot (upd_role st_e c rs') (pp_epi_slot rp c)
                  (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (OwnerBulkStore c))).
    exists st', bump.
    assert (Hstep : epoch_step st_e (ActBulkStoreIssue c [pp_epi_slot rp c]) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. cbn. rewrite Hsok; cbn. reflexivity. }
    split; [exact Hstep | split; [| split; [| split]]].
    + unfold epoch_step_outcome. rewrite Hwf; cbn. rewrite Hsok; cbn. reflexivity.
    + unfold st'; constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact Hnr;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact Hns;
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact Hth;
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_mbars _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      * intro r. destruct (Nat.eqb_spec r c) as [-> | _]; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | _]; exact (esim_vc _ _ _ _ _ _ Hsim _).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | _]; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros s Hs. destruct (Nat.eqb_spec s (pp_epi_slot rp c)) as [Heq | _];
          [unfold pp_epi_slot in Heq; lia | exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs)].
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq; unfold epi_slot_inv, sl, rs', rs; cbn. rewrite !Nat.eqb_refl; cbn.
           repeat split; try assumption; [exists ew; split; assumption | rewrite Hbp; reflexivity].
        -- rewrite fn_upd_neq by exact Hne. pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           assert (Hsne : pp_epi_slot rp c' <> pp_epi_slot rp c) by (unfold pp_epi_slot; lia).
           unfold epi_slot_inv in Hsl' |- *; cbn.
           rewrite (proj2 (Nat.eqb_neq _ _) Hsne), (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
    + intros; reflexivity.
    + left; reflexivity.
  - (* ph = 4: ActBulkCommit c *)
    assert (Hwf : act_wf st_e (ActBulkCommit c) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    destruct Hsl as (Hown & Hpx & [ew [Hwr Hew]] & Hrds & Hbq & Hbp).
    set (rs := es_roles st_e c).
    set (rs' := mk_role_state (rs_vc rs) (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                  (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  (rs_bulk_queue rs ++ [rs_bulk_pending rs]) []).
    set (st' := upd_role st_e c rs').
    exists st', bump.
    assert (Hstep : epoch_step st_e (ActBulkCommit c) = Some st')
      by (rewrite epoch_step_unfold_wf by exact Hwf; reflexivity).
    split; [exact Hstep | split; [| split; [| split]]].
    + unfold epoch_step_outcome. rewrite Hwf; reflexivity.
    + unfold st'; constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact Hnr;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact Hns;
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact Hth;
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_ring_slots _ _ _ _ _ _ Hsim);
        try exact (esim_mbars _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      * intro r. destruct (Nat.eqb_spec r c) as [-> | _]; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | _]; exact (esim_vc _ _ _ _ _ _ Hsim _).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | _]; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq; unfold epi_slot_inv, rs', rs; cbn. rewrite Nat.eqb_refl; cbn.
           repeat split; try assumption; [exists ew; split; assumption | rewrite Hbq, Hbp; reflexivity].
        -- rewrite fn_upd_neq by exact Hne. pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           unfold epi_slot_inv in Hsl' |- *; cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
    + intros; reflexivity.
    + left; reflexivity.
  - (* ph = 5: ActBulkWait c 0 *)
    assert (Hwf : act_wf st_e (ActBulkWait c 0) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    destruct Hsl as (Hown & Hpx & [ew [Hwr Hew]] & Hrds & Hbq & Hbp).
    set (rs := es_roles st_e c).
    set (vc' := vc_inc c (rs_vc rs)).
    set (rs' := mk_role_state vc' (rs_cp_queue rs) (rs_cp_pending rs)
                  (rs_wgmma_queue rs) (rs_wgmma_pending_smem rs)
                  (rs_wgmma_pending_regs rs) (rs_wgmma_touched_regs rs)
                  [] []).
    set (sl := es_slots st_e (pp_epi_slot rp c)).
    set (st' := upd_slot (upd_role st_e c rs') (pp_epi_slot rp c)
                  (mk_slot_record (sl_writer sl) (epoch_pair_add c (vc' c) (sl_readers sl)) (sl_proxy sl) OwnerNone)).
    exists st', (fn_upd bump c (S (bump c))).
    assert (Hstep : epoch_step st_e (ActBulkWait c 0) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. cbn [epoch_step_core].
      rewrite Hbq, Hbp; cbn. rewrite Hown, Nat.eqb_refl. reflexivity. }
    split; [exact Hstep | split; [| split; [| split]]].
    + exact (epoch_step_some_outcome _ _ _ Hstep).
    + unfold st'; constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact Hnr;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact Hns;
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact Hth;
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      * intros r Hr. rewrite fn_upd_neq by lia. exact (esim_other_id _ _ _ _ _ _ Hsim r Hr).
      * intro r. destruct (Nat.eqb_spec r c) as [-> | Hne].
        -- rewrite fn_upd_eq; unfold rs', vc', rs; cbn [rs_vc]; rewrite vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c); lia.
        -- rewrite fn_upd_neq by exact Hne; exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      * intros q r. destruct (Nat.eqb_spec q c) as [-> | Hqc], (Nat.eqb_spec r c) as [-> | Hrc].
        -- rewrite fn_upd_eq; unfold rs', vc', rs; cbn [rs_vc]; rewrite vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c).
           apply val_ok_own_bump.
        -- rewrite fn_upd_neq by exact Hrc; unfold rs', vc', rs; cbn [rs_vc]; rewrite vc_inc_other by exact Hrc.
           exact (esim_vc _ _ _ _ _ _ Hsim c r).
        -- rewrite fn_upd_eq; apply val_ok_bump_ext; exact (esim_vc _ _ _ _ _ _ Hsim q c).
        -- rewrite fn_upd_neq by exact Hrc; exact (esim_vc _ _ _ _ _ _ Hsim q r).
      * intro q. destruct (Nat.eqb_spec q c) as [-> | _]; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros s Hs. destruct (Nat.eqb_spec s (pp_epi_slot rp c)) as [Heq | _];
          [unfold pp_epi_slot in Heq; lia | exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs)].
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq; unfold epi_slot_inv, sl, rs', vc', rs; cbn. rewrite !Nat.eqb_refl; cbn.
           split; [reflexivity | split; [| split; [| split; reflexivity]]].
           ++ exists ew. rewrite Hwr. rewrite vc_inc_same. split; [reflexivity | lia].
           ++ rewrite Hrds; cbn. intros rr re [Hpair | []]. inversion Hpair; subst; split; lia.
        -- rewrite fn_upd_neq by exact Hne. pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           assert (Hsne : pp_epi_slot rp c' <> pp_epi_slot rp c) by (unfold pp_epi_slot; lia).
           unfold epi_slot_inv in Hsl' |- *; cbn.
           rewrite (proj2 (Nat.eqb_neq _ _) Hsne), (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
      * intro m. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        exact (mbar_sim_bump_ext _ _ _ c _ _ Hmb).
    + intros r Hne. rewrite fn_upd_neq by exact Hne; reflexivity.
    + right. rewrite fn_upd_eq; reflexivity.
  - (* ph = 6: ActBarSync (pp_epi_bar c) [c] 128 -> returns to ph = 0 *)
    assert (Hwf : act_wf st_e (ActBarSync (pp_epi_bar c) [c] 128) = true)
      by (eapply pp_epi_act_wf_cons; eauto 10).
    assert (Hbok : bar_ok st_e (pp_epi_bar c) [c] 128 = true).
    { destruct (esim_epi_bar _ _ _ _ _ _ Hsim c Hc) as [Hn | Hs];
        [apply bar_ok_fresh; exact Hn | apply bar_ok_bound_same; exact Hs]. }
    set (st' := bar_sync_apply (bar_bind st_e (pp_epi_bar c) [c] 128) [c]).
    exists st', (fn_upd bump c (S (bump c))).
    assert (Hstep : epoch_step st_e (ActBarSync (pp_epi_bar c) [c] 128) = Some st').
    { rewrite epoch_step_unfold_wf by exact Hwf. cbn [epoch_step_core]. rewrite Hbok. reflexivity. }
    assert (Hroles_st' : forall q, es_roles st' q =
      if q =? c then set_role_vc (es_roles st_e c) (vc_join vc_empty (vc_inc c (rs_vc (es_roles st_e c))))
      else es_roles st_e q).
    { intro q. unfold st', bar_sync_apply, bar_bind.
      destruct (es_bars st_e (pp_epi_bar c)); cbn;
        destruct (Nat.eqb_spec q c) as [-> | Hne];
        [rewrite !Nat.eqb_refl; unfold set_role_vc; destruct (es_roles st_e c); reflexivity
        | reflexivity
        | rewrite !Nat.eqb_refl; unfold set_role_vc; destruct (es_roles st_e c); reflexivity
        | reflexivity]. }
    assert (Hvc_join_empty : forall vc r, vc_join vc_empty vc r = vc r) by (intros; unfold vc_join, vc_empty; lia).
    assert (Hslots_st' : es_slots st' = es_slots st_e).
    { unfold st', bar_sync_apply, bar_bind; destruct (es_bars st_e (pp_epi_bar c)); reflexivity. }
    assert (Hmbars_st' : es_mbars st' = es_mbars st_e /\ es_mbar_ids st' = es_mbar_ids st_e /\
                          es_unfenced st' = es_unfenced st_e /\ es_n_roles st' = es_n_roles st_e /\
                          es_n_slots st' = es_n_slots st_e /\ es_role_threads st' = es_role_threads st_e).
    { unfold st', bar_sync_apply, bar_bind; destruct (es_bars st_e (pp_epi_bar c)); repeat split; reflexivity. }
    destruct Hmbars_st' as (M1 & M2 & M3 & M4 & M5 & M6).
    assert (Hbars_st' : forall b, es_bars st' b =
      if b =? pp_epi_bar c then match es_bars st_e (pp_epi_bar c) with None => Some ([c], 128) | Some br => Some br end
      else es_bars st_e b).
    { intro b. unfold st', bar_sync_apply; cbn. apply bar_bind_bars. }
    split; [exact Hstep | split; [| split; [| split]]].
    + exact (epoch_step_some_outcome _ _ _ Hstep).
    + constructor;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try congruence;
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim).
      * intros r Hr. rewrite fn_upd_neq by lia. exact (esim_other_id _ _ _ _ _ _ Hsim r Hr).
      * intro r. rewrite Hroles_st'. destruct (Nat.eqb_spec r c) as [-> | Hne].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c); lia.
        -- rewrite fn_upd_neq by exact Hne. exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      * intros q r. rewrite Hroles_st'.
        destruct (Nat.eqb_spec q c) as [-> | Hqc], (Nat.eqb_spec r c) as [-> | Hrc].
        -- rewrite fn_upd_eq; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim c).
           apply val_ok_own_bump.
        -- rewrite fn_upd_neq by exact Hrc; cbn [rs_vc set_role_vc]; rewrite Hvc_join_empty, vc_inc_other by exact Hrc.
           exact (esim_vc _ _ _ _ _ _ Hsim c r).
        -- rewrite fn_upd_eq; apply val_ok_bump_ext; exact (esim_vc _ _ _ _ _ _ Hsim q c).
        -- rewrite fn_upd_neq by exact Hrc; exact (esim_vc _ _ _ _ _ _ Hsim q r).
      * intro q. rewrite Hroles_st'. destruct (Nat.eqb_spec q c) as [-> | Hne]; cbn;
          exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      * intros s Hs. rewrite Hslots_st'. exact (esim_ring_slots _ _ _ _ _ _ Hsim s Hs).
      * intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
        -- rewrite fn_upd_eq. unfold epi_slot_inv in Hsl |- *.
           rewrite Hslots_st', Hroles_st', Nat.eqb_refl; cbn [rs_vc set_role_vc rs_bulk_queue rs_bulk_pending] in Hsl |- *.
           destruct Hsl as (S1 & [ew [S2 S3]] & S4 & S5 & S6).
           split; [exact S1 | split; [right; exists ew; rewrite Hvc_join_empty, vc_inc_same; split; [exact S2 | lia] |
           split; [intros rr re Hin; destruct (S4 rr re Hin) as [Hr Hle]; rewrite Hvc_join_empty, vc_inc_same; split; [exact Hr | lia] |
           split; assumption]]].
        -- rewrite fn_upd_neq by exact Hne. pose proof (esim_epi_slot _ _ _ _ _ _ Hsim c' Hc') as Hsl'.
           unfold epi_slot_inv in Hsl' |- *. rewrite Hslots_st', Hroles_st', (proj2 (Nat.eqb_neq _ _) Hne). exact Hsl'.
      * intro m. rewrite M1. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        exact (mbar_sim_bump_ext _ _ _ c _ _ Hmb).
      * rewrite M2. exact (esim_mbar_ids _ _ _ _ _ _ Hsim).
      * rewrite Hbars_st'. unfold pp_epi_bar. cbn. exact (esim_bar0 _ _ _ _ _ _ Hsim).
      * intros c' Hc'. rewrite Hbars_st'. destruct (Nat.eqb_spec (pp_epi_bar c') (pp_epi_bar c)) as [Heq | Hne].
        -- assert (c' = c) by (unfold pp_epi_bar in Heq; lia). subst c'.
           destruct (esim_epi_bar _ _ _ _ _ _ Hsim c Hc) as [-> | ->]; right; reflexivity.
        -- exact (esim_epi_bar _ _ _ _ _ _ Hsim c' Hc').
      * rewrite M3. exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
    + intros r Hne. rewrite fn_upd_neq by exact Hne; reflexivity.
    + right. rewrite fn_upd_eq; reflexivity.
Qed.

(** ** 5. Base-Action Simulation and Race-Freedom ([bridge_safe]) *)

Lemma vc_sim_join : forall phi cur bump vb1 ve1 vb2 ve2,
  (forall r, strict_mono (phi r)) ->
  vc_sim phi cur bump vb1 ve1 -> vc_sim phi cur bump vb2 ve2 ->
  vc_sim phi cur bump (vc_join vb1 vb2) (vc_join ve1 ve2).
Proof.
  intros phi cur bump vb1 ve1 vb2 ve2 Hm H1 H2 r.
  unfold vc_join. apply val_ok_max; [apply Hm | apply H1 | apply H2].
Qed.

Lemma vc_sim_step_one : forall phi cur bump c vb ve,
  c < 2 ->
  vc_sim phi cur bump vb ve ->
  vc_sim (fn_upd phi c (phi_step (phi c) (cur c) (bump c)))
         (fn_upd cur c (S (cur c))) (fn_upd bump c 0) vb ve.
Proof.
  intros phi cur bump c vb ve Hc H r.
  destruct (Nat.eqb_spec r c) as [-> | Hne].
  - rewrite !fn_upd_eq. apply val_ok_step_old. apply H.
  - rewrite !fn_upd_neq by exact Hne. apply H.
Qed.

Lemma vc_sim_step_env : forall phi cur bump vb ve,
  (forall n, phi pp_env_role n = n) -> bump pp_env_role = 0 ->
  vc_sim phi cur bump vb ve ->
  vc_sim phi (fn_upd cur pp_env_role (S (cur pp_env_role))) bump vb ve.
Proof.
  intros phi cur bump vb ve Hid Hb H r.
  destruct (Nat.eqb_spec r pp_env_role) as [-> | Hne].
  - rewrite fn_upd_eq. specialize (H pp_env_role).
    destruct H as (H1 & H2 & H3 & H4).
    unfold val_ok. rewrite !Hid, Hb in *. repeat split; lia.
  - rewrite fn_upd_neq by exact Hne. apply H.
Qed.

Lemma epoch_pairs_sim_step_one : forall phi cur bump c ps_b ps_e,
  epoch_pairs_sim phi cur ps_b ps_e ->
  epoch_pairs_sim (fn_upd phi c (phi_step (phi c) (cur c) (bump c)))
                  (fn_upd cur c (S (cur c))) ps_b ps_e.
Proof.
  intros phi cur bump c ps_b ps_e H. induction H; [constructor|].
  constructor; [|exact IHForall2].
  destruct H as (H1 & H2 & H3 & H4).
  destruct (Nat.eqb_spec (fst x) c) as [Heq | Hne].
  - rewrite Heq, !fn_upd_eq, phi_step_old by (rewrite <- Heq; exact H3).
    repeat split; try (rewrite <- Heq; assumption); try (rewrite <- Heq; lia).
  - rewrite !fn_upd_neq by exact Hne. repeat split; assumption.
Qed.

Lemma epoch_pairs_sim_step_env : forall phi cur ps_b ps_e,
  epoch_pairs_sim phi cur ps_b ps_e ->
  epoch_pairs_sim phi (fn_upd cur pp_env_role (S (cur pp_env_role))) ps_b ps_e.
Proof.
  intros phi cur ps_b ps_e H. induction H; [constructor|].
  constructor; [|exact IHForall2].
  destruct H as (H1 & H2 & H3 & H4).
  rewrite fn_upd_neq by (unfold pp_env_role; lia). repeat split; assumption.
Qed.

Lemma epoch_pairs_sim_add : forall phi cur c eb ee ps_b ps_e,
  strict_mono (phi c) ->
  c < 2 -> eb <= cur c -> ee = phi c eb ->
  epoch_pairs_sim phi cur ps_b ps_e ->
  epoch_pairs_sim phi cur (epoch_pair_add c eb ps_b) (epoch_pair_add c ee ps_e).
Proof.
  intros phi cur c eb ee ps_b ps_e Hm Hc Heb Hee H.
  induction H; cbn.
  - constructor; [cbn; repeat split; try assumption; reflexivity | constructor].
  - destruct x as [rx ex], y as [ry ey].
    destruct H as (H1 & H2 & H3 & H4); cbn in H1, H2, H3, H4. subst ry.
    destruct (Nat.eqb_spec rx c) as [-> | Hne].
    + constructor; [cbn; repeat split; try reflexivity; try lia; rewrite Hee, H4, strict_mono_max by exact Hm; reflexivity | exact H0].
    + constructor; [cbn; repeat split; try assumption; reflexivity | exact IHForall2].
Qed.

Lemma ring_slot_sim_step_one : forall phi cur bump c sl_b sl_e,
  ring_slot_sim phi cur sl_b sl_e ->
  ring_slot_sim (fn_upd phi c (phi_step (phi c) (cur c) (bump c)))
                (fn_upd cur c (S (cur c))) sl_b sl_e.
Proof.
  intros phi cur bump c sl_b sl_e (H1 & H2 & H3 & H4).
  repeat split; try assumption. apply epoch_pairs_sim_step_one; exact H4.
Qed.

Lemma ring_slot_sim_step_env : forall phi cur sl_b sl_e,
  ring_slot_sim phi cur sl_b sl_e ->
  ring_slot_sim phi (fn_upd cur pp_env_role (S (cur pp_env_role))) sl_b sl_e.
Proof.
  intros phi cur sl_b sl_e (H1 & H2 & H3 & H4).
  repeat split; try assumption. apply epoch_pairs_sim_step_env; exact H4.
Qed.

Lemma mbar_sim_step_one : forall phi cur bump c mb_b mb_e,
  c < 2 ->
  mbar_sim phi cur bump mb_b mb_e ->
  mbar_sim (fn_upd phi c (phi_step (phi c) (cur c) (bump c)))
           (fn_upd cur c (S (cur c))) (fn_upd bump c 0) mb_b mb_e.
Proof.
  intros phi cur bump c mb_b mb_e Hc (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  unfold mbar_sim.
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
  split; [rewrite fn_upd_neq by (unfold pp_prod; lia); exact A5 |
  split; [exact A6 | split; [exact A7 | split; [exact A8 |
  split; [exact A9 | split; [exact A10 | split; [exact A11 |
  split; [apply vc_sim_step_one; [exact Hc | exact A12] |
  split; [exact A13 |]]]]]]]]]]]]].
  intro p. specialize (A14 p).
  destruct (mb_completed_vcs mb_b p) as [vb|], (mb_completed_vcs mb_e p) as [ve|]; try exact A14.
  apply vc_sim_step_one; [exact Hc | exact A14].
Qed.

Lemma mbar_sim_step_env : forall phi cur bump mb_b mb_e,
  (forall n, phi pp_env_role n = n) -> bump pp_env_role = 0 ->
  mbar_sim phi cur bump mb_b mb_e ->
  mbar_sim phi (fn_upd cur pp_env_role (S (cur pp_env_role))) bump mb_b mb_e.
Proof.
  intros phi cur bump mb_b mb_e Hid Hb (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  unfold mbar_sim.
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
  split; [rewrite fn_upd_neq by (unfold pp_prod, pp_env_role; lia); exact A5 |
  split; [exact A6 | split; [exact A7 | split; [exact A8 |
  split; [exact A9 | split; [exact A10 | split; [exact A11 |
  split; [apply vc_sim_step_env; assumption |
  split; [exact A13 |]]]]]]]]]]]]].
  intro p. specialize (A14 p).
  destruct (mb_completed_vcs mb_b p) as [vb|], (mb_completed_vcs mb_e p) as [ve|]; try exact A14.
  apply vc_sim_step_env; assumption.
Qed.

Lemma slot_writer_hb_sim : forall phi cur bump vc_b vc_e sl_b sl_e,
  (forall n, phi pp_env_role n = n) -> bump pp_env_role = 0 ->
  vc_sim phi cur bump vc_b vc_e ->
  ring_slot_sim phi cur sl_b sl_e ->
  slot_writer_happens_before vc_e sl_e = slot_writer_happens_before vc_b sl_b /\
  slot_has_visible_writer vc_e sl_e = slot_has_visible_writer vc_b sl_b.
Proof.
  intros phi cur bump vc_b vc_e sl_b sl_e Hid Hb Hvc (_ & _ & [[Hnb Hne] | [e [Hwb Hwe]]] & _).
  - unfold slot_writer_happens_before, slot_has_visible_writer; rewrite Hnb, Hne; split; reflexivity.
  - unfold slot_writer_happens_before, slot_has_visible_writer, vc_happens_after; rewrite Hwb, Hwe.
    specialize (Hvc pp_env_role). destruct Hvc as (V1 & V2 & V3 & V4).
    rewrite !Hid, Hb in *.
    assert (Heq : vc_e pp_env_role = vc_b pp_env_role) by lia.
    rewrite Heq; split; reflexivity.
Qed.

Lemma slot_readers_hb_sim : forall phi cur bump vc_b vc_e ps_b ps_e,
  (forall r, strict_mono (phi r)) ->
  vc_sim phi cur bump vc_b vc_e ->
  epoch_pairs_sim phi cur ps_b ps_e ->
  forallb (fun '(rr, re) => vc_happens_after vc_e rr re) ps_e =
  forallb (fun '(rr, re) => vc_happens_after vc_b rr re) ps_b.
Proof.
  intros phi cur bump vc_b vc_e ps_b ps_e Hm Hvc Hps.
  induction Hps; cbn; [reflexivity|].
  destruct x as [rx ex], y as [ry ey].
  destruct H as (H1 & H2 & H3 & H4); cbn in H1, H2, H3, H4. subst ry ey.
  rewrite IHHps. unfold vc_happens_after.
  rewrite <- (val_ok_happens_after (phi rx) (cur rx) (bump rx) ex (vc_b rx) (vc_e rx)
                (Hm rx) H3 (Hvc rx)).
  reflexivity.
Qed.

Lemma slot_writable_sim : forall phi cur bump vc_b vc_e sl_b sl_e,
  (forall r, strict_mono (phi r)) ->
  (forall n, phi pp_env_role n = n) -> bump pp_env_role = 0 ->
  vc_sim phi cur bump vc_b vc_e ->
  ring_slot_sim phi cur sl_b sl_e ->
  slot_writable_by vc_e sl_e = slot_writable_by vc_b sl_b.
Proof.
  intros phi cur bump vc_b vc_e sl_b sl_e Hm Hid Hb Hvc Hsl.
  unfold slot_writable_by.
  destruct (slot_writer_hb_sim phi cur bump vc_b vc_e sl_b sl_e Hid Hb Hvc Hsl) as [Hw _].
  destruct Hsl as (_ & Hown & _ & Hrds).
  rewrite Hown, Hw.
  unfold slot_readers_happen_before.
  rewrite (slot_readers_hb_sim phi cur bump vc_b vc_e _ _ Hm Hvc Hrds).
  reflexivity.
Qed.

Lemma mbar_visible_sim : forall phi cur bump vc_b vc_e r mb_b mb_e,
  (forall n, phi pp_prod n = n) -> bump pp_prod = 0 ->
  vc_sim phi cur bump vc_b vc_e ->
  mbar_sim phi cur bump mb_b mb_e ->
  mbar_visible_to vc_e r mb_e = mbar_visible_to vc_b r mb_b.
Proof.
  intros phi cur bump vc_b vc_e r mb_b mb_e Hid Hb Hvc
    (_ & Hr_e & Hr_b & Hivc & _ & Hfen & _).
  unfold mbar_visible_to. rewrite Hr_e, Hr_b, Hfen, Hivc.
  destruct (r =? pp_prod); [reflexivity|].
  unfold vc_happens_after. specialize (Hvc pp_prod).
  destruct Hvc as (V1 & V2 & V3 & V4). rewrite !Hid, Hb in *.
  assert (Heq : vc_e pp_prod = vc_b pp_prod) by lia. rewrite Heq; reflexivity.
Qed.

Lemma epi_slot_inv_vc_monotone : forall rp st1 st2 c ph,
  es_slots st2 (pp_epi_slot rp c) = es_slots st1 (pp_epi_slot rp c) ->
  rs_bulk_queue (es_roles st2 c) = rs_bulk_queue (es_roles st1 c) ->
  rs_bulk_pending (es_roles st2 c) = rs_bulk_pending (es_roles st1 c) ->
  rs_vc (es_roles st1 c) c <= rs_vc (es_roles st2 c) c ->
  epi_slot_inv rp st1 c ph ->
  epi_slot_inv rp st2 c ph.
Proof.
  intros rp st1 st2 c ph Hsl Hbq Hbp Hle Hinv.
  unfold epi_slot_inv in Hinv |- *. rewrite Hsl, Hbq, Hbp.
  destruct ph as [|[|[|[|[|[|[|k]]]]]]]; try exact Hinv.
  - destruct Hinv as (I1 & I2 & I3 & I4 & I5).
    split; [exact I1 | split; [| split; [| split; assumption]]].
    + destruct I2 as [Hn | [e [He Hle']]]; [left; exact Hn | right; exists e; split; [exact He | lia]].
    + intros rr re Hin. destruct (I3 rr re Hin) as [Hrr Hre]. split; [exact Hrr | lia].
  - destruct Hinv as (I1 & I2 & [e [He Hle']] & I4 & I5 & I6).
    repeat split; try assumption; exists e; split; [exact He | lia].
  - destruct Hinv as (I1 & I2 & [e [He Hle']] & I4 & I5 & I6).
    repeat split; try assumption; exists e; split; [exact He | lia].
  - destruct Hinv as (I1 & I2 & [e [He Hle']] & I4 & I5 & I6).
    repeat split; try assumption; exists e; split; [exact He | lia].
  - destruct Hinv as (I1 & I2 & [e [He Hle']] & I4 & I5 & I6).
    repeat split; try assumption; exists e; split; [exact He | lia].
  - destruct Hinv as (I1 & I2 & [e [He Hle']] & I4 & I5 & I6).
    repeat split; try assumption; exists e; split; [exact He | lia].
  - destruct Hinv as (I1 & [e [He Hle']] & I3 & I4 & I5).
    split; [exact I1 | split; [exists e; split; [exact He | lia] | split; [| split; assumption]]].
    intros rr re Hin. destruct (I3 rr re Hin) as [Hrr Hre]. split; [exact Hrr | lia].
Qed.

Lemma base_act_wf_sim : forall rp phi bump ph st_b st_e a,
  epi_sim rp phi bump ph st_b st_e ->
  pp_base_act rp a ->
  act_wf st_e a = act_wf st_b a.
Proof.
  intros rp phi bump ph st_b st_e a Hsim Hbase.
  unfold act_wf, roles_layout_ok.
  rewrite (esim_n_roles_b _ _ _ _ _ _ Hsim), (esim_n_roles_e _ _ _ _ _ _ Hsim),
          (esim_threads_b _ _ _ _ _ _ Hsim), (esim_threads_e _ _ _ _ _ _ Hsim).
  f_equal.
  destruct a; cbn in Hbase; try contradiction;
    unfold act_shape_ok, role_ok, slot_ok, role_wg_okb, EpochStep.role_start, role_threads_sum;
    try rewrite (esim_n_roles_b _ _ _ _ _ _ Hsim); try rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim);
    try rewrite (esim_threads_b _ _ _ _ _ _ Hsim); try rewrite (esim_threads_e _ _ _ _ _ _ Hsim);
    try reflexivity.
  - destruct Hbase as [_ Hss]. f_equal.
    rewrite (esim_n_slots_b _ _ _ _ _ _ Hsim), (esim_n_slots_e _ _ _ _ _ _ Hsim).
    induction Hss; cbn [forallb]; [reflexivity|].
    rewrite (proj2 (Nat.ltb_lt x (ppr_n_slots rp)) H),
            (proj2 (Nat.ltb_lt x (pp_epi_n_slots rp)) ltac:(unfold pp_epi_n_slots; lia)).
    exact IHHss.
  - destruct Hbase as [_ Hss]. f_equal.
    rewrite (esim_n_slots_b _ _ _ _ _ _ Hsim), (esim_n_slots_e _ _ _ _ _ _ Hsim).
    induction Hss; cbn [forallb]; [reflexivity|].
    rewrite (proj2 (Nat.ltb_lt x (ppr_n_slots rp)) H),
            (proj2 (Nat.ltb_lt x (pp_epi_n_slots rp)) ltac:(unfold pp_epi_n_slots; lia)).
    exact IHHss.
Qed.

Lemma mbar_maybe_complete_sim : forall rp phi bump ph st_b st_e m mb_b mb_e,
  epi_sim rp phi bump ph st_b st_e ->
  mbar_sim phi (fun r => rs_vc (es_roles st_b r) r) bump mb_b mb_e ->
  epi_sim rp phi bump ph (mbar_maybe_complete st_b m mb_b) (mbar_maybe_complete st_e m mb_e).
Proof.
  intros rp phi bump ph st_b st_e m mb_b mb_e Hsim Hmb.
  pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
  unfold mbar_maybe_complete.
  rewrite A1, A8, A9, A10, A11, A7, A13.
  destruct ((mb_arrived mb_b =? mb_init_arrivals mb_b) &&
            (mb_pending_tx mb_b =? 0) &&
            (mb_completed_tmas mb_b =? mb_issued_tmas mb_b)) eqn:Hcomp.
  - (* Phase completes *)
    assert (Henv_eq : role_env st_e = pp_env_role /\ role_env st_b = pp_env_role).
    { unfold role_env, pp_env_role, pp_n_roles.
      rewrite (esim_n_roles_b _ _ _ _ _ _ Hsim), (esim_n_roles_e _ _ _ _ _ _ Hsim). split; reflexivity. }
    destruct Henv_eq as [He_env Hb_env].
    assert (Henv_vc : rs_vc (es_roles st_e pp_env_role) pp_env_role =
                      rs_vc (es_roles st_b pp_env_role) pp_env_role).
    { rewrite (esim_own_vc _ _ _ _ _ _ Hsim pp_env_role).
      destruct (esim_other_id _ _ _ _ _ _ Hsim pp_env_role ltac:(unfold pp_env_role; lia)) as [Hid Hb0].
      rewrite Hid, Hb0; lia. }
    set (env_epoch := S (rs_vc (es_roles st_b pp_env_role) pp_env_role)).
    set (st1_b := upd_mbar (upd_role st_b pp_env_role
                    (set_role_vc (es_roles st_b pp_env_role)
                      (vc_set pp_env_role env_epoch (rs_vc (es_roles st_b pp_env_role)))))
                    m (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b)
                         (mb_init_vc mb_b) (mb_fenced_init mb_b)
                         (S (mb_phase mb_b)) 0 0 0 0 vc_empty []
                         (fun p' => if p' =? mb_phase mb_b
                                    then Some (vc_set pp_env_role env_epoch (mb_phase_vc mb_b))
                                    else mb_completed_vcs mb_b p'))).
    set (st1_e := upd_mbar (upd_role st_e pp_env_role
                    (set_role_vc (es_roles st_e pp_env_role)
                      (vc_set pp_env_role env_epoch (rs_vc (es_roles st_e pp_env_role)))))
                    m (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_e)
                         (mb_init_vc mb_e) (mb_fenced_init mb_b)
                         (S (mb_phase mb_b)) 0 0 0 0 vc_empty []
                         (fun p' => if p' =? mb_phase mb_b
                                    then Some (vc_set pp_env_role env_epoch (mb_phase_vc mb_e))
                                    else mb_completed_vcs mb_e p'))).
    rewrite He_env, Hb_env, Henv_vc, A6.
    fold env_epoch.
    assert (Hst1 : epi_sim rp phi bump ph st1_b st1_e).
    { destruct (esim_other_id _ _ _ _ _ _ Hsim pp_env_role ltac:(unfold pp_env_role; lia)) as [Henv_id Henv_b].
      assert (Hcur_eq : forall r, rs_vc (es_roles st1_b r) r =
        fn_upd (fun r0 => rs_vc (es_roles st_b r0) r0) pp_env_role env_epoch r).
      { intro r. unfold st1_b; cbn [es_roles upd_mbar upd_role].
        destruct (Nat.eqb_spec r pp_env_role) as [-> | Hne].
        - cbn [rs_vc set_role_vc]. rewrite fn_upd_eq, vc_set_same. reflexivity.
        - rewrite fn_upd_neq by exact Hne. reflexivity. }
      constructor;
        try (unfold st1_b; cbn; exact (esim_n_roles_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_n_roles_e _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_n_slots_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_n_slots_e _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_threads_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_threads_e _ _ _ _ _ _ Hsim));
        try exact (esim_mono _ _ _ _ _ _ Hsim);
        try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try (unfold st1_b, st1_e; cbn; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try (unfold st1_b, st1_e; cbn; exact (esim_bar0 _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_epi_bar _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_unfenced_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_unfenced_e _ _ _ _ _ _ Hsim)).
      - intro r. unfold st1_b, st1_e; cbn [es_roles upd_mbar upd_role].
        destruct (Nat.eqb_spec r pp_env_role) as [-> | Hne].
        + cbn [rs_vc set_role_vc]. rewrite !vc_set_same, Henv_id, Henv_b; lia.
        + exact (esim_own_vc _ _ _ _ _ _ Hsim r).
      - intros q r. rewrite Hcur_eq. unfold st1_b, st1_e; cbn [es_roles upd_mbar upd_role].
        destruct (Nat.eqb_spec q pp_env_role) as [-> | Hq], (Nat.eqb_spec r pp_env_role) as [-> | Hr].
        + cbn [rs_vc set_role_vc]. rewrite fn_upd_eq, !vc_set_same. unfold val_ok; rewrite !Henv_id, Henv_b. repeat split; lia.
        + cbn [rs_vc set_role_vc]. rewrite fn_upd_neq by exact Hr. rewrite !vc_set_other by exact Hr. exact (esim_vc _ _ _ _ _ _ Hsim pp_env_role r).
        + apply (vc_sim_step_env phi (fun r0 => rs_vc (es_roles st_b r0) r0) bump _ _ Henv_id Henv_b
                   (esim_vc _ _ _ _ _ _ Hsim q) pp_env_role).
        + rewrite fn_upd_neq by exact Hr. exact (esim_vc _ _ _ _ _ _ Hsim q r).
      - intro q. unfold st1_b, st1_e; cbn. destruct (Nat.eqb_spec q pp_env_role) as [-> | _];
          exact (esim_role_queues _ _ _ _ _ _ Hsim _).
      - intro q. unfold st1_b; cbn. destruct (Nat.eqb_spec q pp_env_role) as [-> | _];
          exact (esim_wgmma_ring _ _ _ _ _ _ Hsim _).
      - intros s Hs.
        destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4).
        change (es_slots st1_b s) with (es_slots st_b s).
        change (es_slots st1_e s) with (es_slots st_e s).
        unfold ring_slot_sim; repeat split; try assumption.
        clear - R4 Hcur_eq. induction R4; [constructor |].
        constructor; [|exact IHR4].
        destruct H as (P1 & P2 & P3 & P4). rewrite Hcur_eq, fn_upd_neq by (unfold pp_env_role; lia).
        repeat split; assumption.
      - intros c Hc. unfold st1_e.
        eapply (epi_slot_inv_vc_monotone rp st_e); [reflexivity | | | | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)];
          cbn; rewrite (proj2 (Nat.eqb_neq c pp_env_role) ltac:(unfold pp_env_role; lia)); lia || reflexivity.
      - intro m'.
        assert (Hvc_env_lift : forall vb ve,
          vc_sim phi (fun r => rs_vc (es_roles st_b r) r) bump vb ve ->
          vc_sim phi (fun r => rs_vc (es_roles st1_b r) r) bump vb ve).
        { intros vb ve Hv r. rewrite Hcur_eq. apply vc_sim_step_env; assumption. }
        assert (Hmb_b1 : es_mbars st1_b m' = if m' =? m then Some (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b)
          (mb_init_vc mb_b) (mb_fenced_init mb_b) (S (mb_phase mb_b)) 0 0 0 0 vc_empty []
          (fun p' => if p' =? mb_phase mb_b then Some (vc_set pp_env_role env_epoch (mb_phase_vc mb_b)) else mb_completed_vcs mb_b p'))
          else es_mbars st_b m') by reflexivity.
        assert (Hmb_e1 : es_mbars st1_e m' = if m' =? m then Some (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_e)
          (mb_init_vc mb_e) (mb_fenced_init mb_b) (S (mb_phase mb_b)) 0 0 0 0 vc_empty []
          (fun p' => if p' =? mb_phase mb_b then Some (vc_set pp_env_role env_epoch (mb_phase_vc mb_e)) else mb_completed_vcs mb_e p'))
          else es_mbars st_e m') by reflexivity.
        rewrite Hmb_b1, Hmb_e1.
        destruct (Nat.eqb_spec m' m) as [-> | Hne].
        + unfold mbar_sim; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
          split; [reflexivity | split; [exact A2 | split; [exact A3 | split; [exact A4 |
          split; [rewrite Hcur_eq, fn_upd_neq by (unfold pp_prod, pp_env_role; lia); exact A5 |
          split; [reflexivity | split; [reflexivity | split; [reflexivity |
          split; [reflexivity | split; [reflexivity | split; [reflexivity |
          split; [intro r; apply val_ok_zero; apply (esim_mono _ _ _ _ _ _ Hsim) |
          split; [reflexivity |]]]]]]]]]]]]].
          intro p. destruct (Nat.eqb_spec p (mb_phase mb_b)) as [-> | Hp].
          * intro r. rewrite Hcur_eq. destruct (Nat.eqb_spec r pp_env_role) as [-> | Hr].
            -- rewrite fn_upd_eq, !vc_set_same. unfold val_ok; rewrite !Henv_id, Henv_b. repeat split; lia.
            -- rewrite fn_upd_neq by exact Hr. rewrite !vc_set_other by exact Hr. apply A12.
          * specialize (A14 p).
            destruct (mb_completed_vcs mb_b p) as [vb|], (mb_completed_vcs mb_e p) as [ve|];
              try contradiction; try exact I.
            apply Hvc_env_lift; exact A14.
        + pose proof (esim_mbars _ _ _ _ _ _ Hsim m') as Hmb'.
          destruct (es_mbars st_b m') as [mb_b'|], (es_mbars st_e m') as [mb_e'|];
            try contradiction; try exact I.
          destruct Hmb' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14).
          unfold mbar_sim.
          split; [exact B1 | split; [exact B2 | split; [exact B3 | split; [exact B4 |
          split; [rewrite Hcur_eq, fn_upd_neq by (unfold pp_prod, pp_env_role; lia); exact B5 |
          split; [exact B6 | split; [exact B7 | split; [exact B8 |
          split; [exact B9 | split; [exact B10 | split; [exact B11 |
          split; [apply Hvc_env_lift; exact B12 |
          split; [exact B13 |]]]]]]]]]]]]].
          intro p. specialize (B14 p).
          destruct (mb_completed_vcs mb_b' p) as [vb|], (mb_completed_vcs mb_e' p) as [ve|];
            try contradiction; try exact I.
          apply Hvc_env_lift; exact B14.
      - unfold st1_b, st1_e; cbn; f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim). }
    (* Now fold over mb_phase_slots mb_b *)
    assert (Hfold : forall xs sa sb,
      epi_sim rp phi bump ph sa sb ->
      epi_sim rp phi bump ph
        (fold_left (fun acc s => let sl := es_slots acc s in
           match sl_owner sl with
           | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
             then upd_slot acc s (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else acc
           | _ => acc end) xs sa)
        (fold_left (fun acc s => let sl := es_slots acc s in
           match sl_owner sl with
           | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
             then upd_slot acc s (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else acc
           | _ => acc end) xs sb)).
    { induction xs as [|x rest IH]; intros sa sb Hs; cbn; [exact Hs|].
      apply IH.
      destruct (Nat.ltb_spec x (ppr_n_slots rp)) as [Hx | Hx].
      - destruct (esim_ring_slots _ _ _ _ _ _ Hs x Hx) as (_ & Hown & _).
        rewrite Hown. destruct (sl_owner (es_slots sa x)) as [| |m' p'| | |]; try exact Hs.
        destruct ((m' =? m) && (p' =? mb_phase mb_b)); [|exact Hs].
        constructor; cbn;
          try exact (esim_n_roles_b _ _ _ _ _ _ Hs); try exact (esim_n_roles_e _ _ _ _ _ _ Hs);
          try exact (esim_n_slots_b _ _ _ _ _ _ Hs); try exact (esim_n_slots_e _ _ _ _ _ _ Hs);
          try exact (esim_threads_b _ _ _ _ _ _ Hs); try exact (esim_threads_e _ _ _ _ _ _ Hs);
          try exact (esim_mono _ _ _ _ _ _ Hs); try exact (esim_other_id _ _ _ _ _ _ Hs);
          try exact (esim_own_vc _ _ _ _ _ _ Hs); try exact (esim_vc _ _ _ _ _ _ Hs);
          try exact (esim_role_queues _ _ _ _ _ _ Hs); try exact (esim_wgmma_ring _ _ _ _ _ _ Hs);
          try exact (esim_mbars _ _ _ _ _ _ Hs); try exact (esim_mbar_ids _ _ _ _ _ _ Hs);
          try exact (esim_bar0 _ _ _ _ _ _ Hs); try exact (esim_epi_bar _ _ _ _ _ _ Hs);
          try exact (esim_unfenced_b _ _ _ _ _ _ Hs); try exact (esim_unfenced_e _ _ _ _ _ _ Hs).
        + intros s' Hs'. destruct (Nat.eqb_spec s' x) as [-> | _];
            [repeat split; [right; exists env_epoch; split; reflexivity | constructor]
            | exact (esim_ring_slots _ _ _ _ _ _ Hs s' Hs')].
        + intros c Hc. pose proof (esim_epi_slot _ _ _ _ _ _ Hs c Hc) as Hslc.
          eapply (epi_slot_inv_vc_monotone rp sb); [cbn; rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) x) ltac:(unfold pp_epi_slot; lia)); reflexivity
            | reflexivity | reflexivity | cbn; lia | exact Hslc].
      - (* x >= ppr_n_slots rp: neither ring nor OwnerTma on epi slots *)
        assert (Hnot_tma_e : forall c, c < 2 -> match sl_owner (es_slots sb (pp_epi_slot rp c)) with OwnerTma _ _ => False | _ => True end).
        { intros c Hc. pose proof (esim_epi_slot _ _ _ _ _ _ Hs c Hc) as Hslc.
          destruct (ph c) as [|[|[|[|[|[|[|k]]]]]]]; cbn in Hslc; try contradiction;
            destruct Hslc as [Hown _]; rewrite Hown; exact I. }
        assert (Hkeep : forall st s,
          ppr_n_slots rp <= s ->
          (forall c, c < 2 -> s = pp_epi_slot rp c -> match sl_owner (es_slots st s) with OwnerTma _ _ => False | _ => True end) ->
          (forall s0, s0 < ppr_n_slots rp -> es_slots (match sl_owner (es_slots st s) with
             | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
               then upd_slot st s (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else st
             | _ => st end) s0 = es_slots st s0) /\
          (forall c, c < 2 -> es_slots (match sl_owner (es_slots st s) with
             | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
               then upd_slot st s (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else st
             | _ => st end) (pp_epi_slot rp c) = es_slots st (pp_epi_slot rp c))).
        { intros st s Hs_ge Hnt. split.
          - intros s0 Hs0. destruct (sl_owner (es_slots st s)) as [| |m' p'| | |]; try reflexivity.
            destruct ((m' =? m) && (p' =? mb_phase mb_b)); try reflexivity.
            cbn. rewrite (proj2 (Nat.eqb_neq s0 s) ltac:(lia)). reflexivity.
          - intros c Hc. destruct (Nat.eqb_spec (pp_epi_slot rp c) s) as [Heq | Hne].
            + specialize (Hnt c Hc (eq_sym Heq)). rewrite <- Heq in Hnt |- *.
              destruct (sl_owner (es_slots st (pp_epi_slot rp c))); try contradiction; reflexivity.
            + destruct (sl_owner (es_slots st s)) as [| |m' p'| | |]; try reflexivity.
              destruct ((m' =? m) && (p' =? mb_phase mb_b)); try reflexivity.
              cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hne). reflexivity. }
        destruct (Hkeep sb x Hx (fun c Hc Heq => eq_ind_r (fun s => match sl_owner (es_slots sb s) with OwnerTma _ _ => False | _ => True end) (Hnot_tma_e c Hc) Heq))
          as [Hb_ring Hb_epi].
        assert (Ha_ring : forall s0, s0 < ppr_n_slots rp ->
          es_slots (match sl_owner (es_slots sa x) with
            | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
              then upd_slot sa x (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else sa
            | _ => sa end) s0 = es_slots sa s0).
        { intros s0 Hs0. destruct (sl_owner (es_slots sa x)) as [| |m' p'| | |]; try reflexivity.
          destruct ((m' =? m) && (p' =? mb_phase mb_b)); try reflexivity.
          cbn. rewrite (proj2 (Nat.eqb_neq s0 x) ltac:(lia)). reflexivity. }
        set (sa' := match sl_owner (es_slots sa x) with
          | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
            then upd_slot sa x (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else sa
          | _ => sa end) in *.
        set (sb' := match sl_owner (es_slots sb x) with
          | OwnerTma m' p' => if (m' =? m) && (p' =? mb_phase mb_b)
            then upd_slot sb x (mk_slot_record (Some (pp_env_role, env_epoch)) [] VisBoth OwnerNone) else sb
          | _ => sb end) in *.
        assert (Hmeta_a : es_n_roles sa' = es_n_roles sa /\ es_n_slots sa' = es_n_slots sa /\
          es_role_threads sa' = es_role_threads sa /\ es_roles sa' = es_roles sa /\
          es_mbars sa' = es_mbars sa /\ es_mbar_ids sa' = es_mbar_ids sa /\
          es_bars sa' = es_bars sa /\ es_unfenced sa' = es_unfenced sa).
        { unfold sa'; destruct (sl_owner (es_slots sa x)) as [| |m' p'| | |]; try (repeat split; reflexivity);
            destruct ((m' =? m) && (p' =? mb_phase mb_b)); repeat split; reflexivity. }
        assert (Hmeta_b : es_n_roles sb' = es_n_roles sb /\ es_n_slots sb' = es_n_slots sb /\
          es_role_threads sb' = es_role_threads sb /\ es_roles sb' = es_roles sb /\
          es_mbars sb' = es_mbars sb /\ es_mbar_ids sb' = es_mbar_ids sb /\
          es_bars sb' = es_bars sb /\ es_unfenced sb' = es_unfenced sb).
        { unfold sb'; destruct (sl_owner (es_slots sb x)) as [| |m' p'| | |]; try (repeat split; reflexivity);
            destruct ((m' =? m) && (p' =? mb_phase mb_b)); repeat split; reflexivity. }
        destruct Hmeta_a as (MA1 & MA2 & MA3 & MA4 & MA5 & MA6 & MA7 & MA8).
        destruct Hmeta_b as (MB1 & MB2 & MB3 & MB4 & MB5 & MB6 & MB7 & MB8).
        constructor.
        + rewrite MA1; exact (esim_n_roles_b _ _ _ _ _ _ Hs).
        + rewrite MB1; exact (esim_n_roles_e _ _ _ _ _ _ Hs).
        + rewrite MA2; exact (esim_n_slots_b _ _ _ _ _ _ Hs).
        + rewrite MB2; exact (esim_n_slots_e _ _ _ _ _ _ Hs).
        + rewrite MA3; exact (esim_threads_b _ _ _ _ _ _ Hs).
        + rewrite MB3; exact (esim_threads_e _ _ _ _ _ _ Hs).
        + exact (esim_mono _ _ _ _ _ _ Hs).
        + exact (esim_other_id _ _ _ _ _ _ Hs).
        + intro r; rewrite MA4, MB4; exact (esim_own_vc _ _ _ _ _ _ Hs r).
        + intro q; rewrite MA4, MB4; exact (esim_vc _ _ _ _ _ _ Hs q).
        + intro q; rewrite MA4, MB4; exact (esim_role_queues _ _ _ _ _ _ Hs q).
        + intro q; rewrite MA4; exact (esim_wgmma_ring _ _ _ _ _ _ Hs q).
        + intros s0 Hs0; rewrite MA4, Ha_ring, Hb_ring by exact Hs0; exact (esim_ring_slots _ _ _ _ _ _ Hs s0 Hs0).
        + intros c Hc; eapply (epi_slot_inv_vc_monotone rp sb);
            [exact (Hb_epi c Hc) | rewrite MB4; reflexivity | rewrite MB4; reflexivity
            | rewrite MB4; lia | exact (esim_epi_slot _ _ _ _ _ _ Hs c Hc)].
        + intro m0; rewrite MA4, MA5, MB5; exact (esim_mbars _ _ _ _ _ _ Hs m0).
        + rewrite MA6, MB6; exact (esim_mbar_ids _ _ _ _ _ _ Hs).
        + rewrite MA7, MB7; exact (esim_bar0 _ _ _ _ _ _ Hs).
        + intros c Hc; rewrite MB7; exact (esim_epi_bar _ _ _ _ _ _ Hs c Hc).
        + rewrite MA8; exact (esim_unfenced_b _ _ _ _ _ _ Hs).
        + rewrite MB8; exact (esim_unfenced_e _ _ _ _ _ _ Hs). }
    exact (Hfold (mb_phase_slots mb_b) st1_b st1_e Hst1).
  - (* Phase stays open *)
    constructor; cbn;
      try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
      try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
      try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
      try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
      try exact (esim_own_vc _ _ _ _ _ _ Hsim); try exact (esim_vc _ _ _ _ _ _ Hsim);
      try exact (esim_role_queues _ _ _ _ _ _ Hsim); try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
      try exact (esim_ring_slots _ _ _ _ _ _ Hsim); try exact (esim_epi_slot _ _ _ _ _ _ Hsim);
      try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
      try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
      try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
    intro m'. destruct (Nat.eqb_spec m' m) as [-> | _]; [exact Hmb | exact (esim_mbars _ _ _ _ _ _ Hsim m')].
Qed.

(** Every base ping-pong action behaves identically under [epi_sim]: same
    [StepErr] outcome, and every [Some] step simulates in lockstep. *)
Lemma base_step_sim : forall rp phi bump ph st_b st_e a,
  epi_sim rp phi bump ph st_b st_e ->
  pp_base_act rp a ->
  (epoch_step_outcome st_e a = StepErr <-> epoch_step_outcome st_b a = StepErr) /\
  (forall st_e', epoch_step st_e a = Some st_e' ->
     exists st_b' phi' bump',
       epoch_step st_b a = Some st_b' /\
       epi_sim rp phi' bump' ph st_b' st_e' /\
       (forall r n, n <= rs_vc (es_roles st_b r) r -> phi' r n = phi r n)) /\
  (forall st_b', epoch_step st_b a = Some st_b' ->
     exists st_e' phi' bump',
       epoch_step st_e a = Some st_e' /\
       epi_sim rp phi' bump' ph st_b' st_e' /\
       (forall r n, n <= rs_vc (es_roles st_b r) r -> phi' r n = phi r n)).
Proof.
  intros rp phi bump ph st_b st_e a Hsim Hbase.
  assert (Hwf_eq : act_wf st_e a = act_wf st_b a) by exact (base_act_wf_sim _ _ _ _ _ _ _ Hsim Hbase).
  assert (Hm : forall r, strict_mono (phi r)) by (intro r; apply (esim_mono _ _ _ _ _ _ Hsim)).
  destruct (esim_other_id _ _ _ _ _ _ Hsim pp_prod ltac:(unfold pp_prod; lia)) as [Hprod_id Hprod_b].
  destruct (esim_other_id _ _ _ _ _ _ Hsim pp_env_role ltac:(unfold pp_env_role; lia)) as [Henv_id Henv_b].
  destruct (act_wf st_b a) eqn:Hwf.
  2:{
    assert (Hwf_e : act_wf st_e a = false) by congruence.
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn.
    repeat split; intros; try reflexivity; discriminate.
  }
  assert (Hwf_e : act_wf st_e a = true) by congruence.
  (* Helper tactic to close deterministic no-error steps that produce exact st_b', st_e' *)
  destruct a; cbn in Hbase; try contradiction.
  - (* ActScalarRegRead *)
    destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (_ & _ & Hwq & _ & Hwr & _).
    assert (Hrif : reg_in_flight (es_roles st_e r) reg = reg_in_flight (es_roles st_b r) reg)
      by (unfold reg_in_flight; rewrite Hwq, Hwr; reflexivity).
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    rewrite Hrif. destruct (reg_in_flight (es_roles st_b r) reg).
    + repeat split; intros; try reflexivity; discriminate.
    + split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim | intros ? ? _; reflexivity]])].
  - (* ActScalarRegWrite *)
    destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (_ & _ & Hwq & _ & Hwr & _).
    assert (Hrif : reg_in_flight (es_roles st_e r) reg = reg_in_flight (es_roles st_b r) reg)
      by (unfold reg_in_flight; rewrite Hwq, Hwr; reflexivity).
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    rewrite Hrif. destruct (reg_in_flight (es_roles st_b r) reg).
    + repeat split; intros; try reflexivity; discriminate.
    + assert (Hsim' : epi_sim rp phi bump ph
        (upd_role st_b r (mk_role_state (rs_vc (es_roles st_b r)) (rs_cp_queue (es_roles st_b r))
           (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
           (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r))
           (nat_list_add reg (rs_wgmma_touched_regs (es_roles st_b r)))
           (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r))))
        (upd_role st_e r (mk_role_state (rs_vc (es_roles st_e r)) (rs_cp_queue (es_roles st_e r))
           (rs_cp_pending (es_roles st_e r)) (rs_wgmma_queue (es_roles st_e r))
           (rs_wgmma_pending_smem (es_roles st_e r)) (rs_wgmma_pending_regs (es_roles st_e r))
           (nat_list_add reg (rs_wgmma_touched_regs (es_roles st_e r)))
           (rs_bulk_queue (es_roles st_e r)) (rs_bulk_pending (es_roles st_e r))))).
      { constructor; cbn;
          try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
          try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
          try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
          try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
          try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
          try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
          try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
        - intro r0. destruct (Nat.eqb_spec r0 r) as [-> | _]; cbn; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
        - intros q r0. destruct (Nat.eqb_spec q r) as [-> | _], (Nat.eqb_spec r0 r) as [-> | _];
            cbn; exact (esim_vc _ _ _ _ _ _ Hsim _ _).
        - intro q. destruct (Nat.eqb_spec q r) as [-> | _];
            [destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
             cbn; rewrite Q1, Q2, Q3, Q4, Q5, Q6; repeat split; reflexivity
            | exact (esim_role_queues _ _ _ _ _ _ Hsim q)].
        - intro q. destruct (Nat.eqb_spec q r) as [-> | _]; cbn; exact (esim_wgmma_ring _ _ _ _ _ _ Hsim _).
        - intros s Hs.
          destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4).
          repeat split; try assumption.
          clear - R4. induction R4; [constructor | constructor; [|exact IHR4]].
          destruct H as (P1 & P2 & P3 & P4). destruct (Nat.eqb_spec (fst x) r) as [Heq | _]; [cbn; rewrite <- Heq |]; repeat split; assumption.
        - intros c Hc. eapply (epi_slot_inv_vc_monotone rp st_e);
            [reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
            | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
        - intro m. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
          destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
          assert (Hcur : forall r0, rs_vc (if r0 =? r then mk_role_state (rs_vc (es_roles st_b r))
            (rs_cp_queue (es_roles st_b r)) (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
            (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r))
            (nat_list_add reg (rs_wgmma_touched_regs (es_roles st_b r)))
            (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r)) else es_roles st_b r0) r0 =
            rs_vc (es_roles st_b r0) r0) by (intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; reflexivity).
          destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
          unfold mbar_sim.
          split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
          split; [rewrite Hcur; exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
          split; [exact A9 | split; [exact A10 | split; [exact A11 |
          split; [intro r0; rewrite Hcur; exact (A12 r0) |
          split; [exact A13 |]]]]]]]]]]]]].
          intro p; specialize (A14 p).
          destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
          intro r0; rewrite Hcur; exact (A14 r0). }
      split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActBarSync 0 [0;1;2] 384 *)
    destruct Hbase as (Hb0 & Hps & Hth). subst b participants threads.
    assert (Hbok : bar_ok st_e 0 [0; 1; 2] 384 = bar_ok st_b 0 [0; 1; 2] 384)
      by (unfold bar_ok; rewrite (esim_bar0 _ _ _ _ _ _ Hsim); reflexivity).
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    rewrite Hbok. destruct (bar_ok st_b 0 [0; 1; 2] 384) eqn:Ebok.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    set (cur := fun r => rs_vc (es_roles st_b r) r).
    set (phi' := fun r => if r <? 2 then phi_step (phi r) (cur r) (bump r) else phi r).
    set (bump' := fun (_ : role_id) => 0).
    set (st_b' := bar_sync_apply (bar_bind st_b 0 [0; 1; 2] 384) [0; 1; 2]).
    set (st_e' := bar_sync_apply (bar_bind st_e 0 [0; 1; 2] 384) [0; 1; 2]).
    assert (Hphi'_mono : forall r, strict_mono (phi' r) /\ phi' r 0 = 0).
    { intro r. unfold phi'. destruct (Nat.ltb_spec r 2).
      - split; [apply strict_mono_phi_step; apply Hm | rewrite phi_step_old by lia; apply (esim_mono _ _ _ _ _ _ Hsim)].
      - exact (esim_mono _ _ _ _ _ _ Hsim r). }
    assert (Hphi'_other : forall r, 2 <= r -> (forall n, phi' r n = n) /\ bump' r = 0).
    { intros r Hr. unfold phi', bump'. destruct (Nat.ltb_spec r 2); [lia |].
      split; [apply (esim_other_id _ _ _ _ _ _ Hsim r Hr) | reflexivity]. }
    assert (Hst_bar_meta :
      es_n_roles st_b' = pp_n_roles /\ es_n_roles st_e' = pp_n_roles /\
      es_n_slots st_b' = ppr_n_slots rp /\ es_n_slots st_e' = pp_epi_n_slots rp /\
      es_role_threads st_b' = pp_threads /\ es_role_threads st_e' = pp_threads /\
      es_slots st_b' = es_slots st_b /\ es_slots st_e' = es_slots st_e /\
      es_mbars st_b' = es_mbars st_b /\ es_mbars st_e' = es_mbars st_e /\
      es_mbar_ids st_b' = es_mbar_ids st_b /\ es_mbar_ids st_e' = es_mbar_ids st_e /\
      es_unfenced st_b' = es_unfenced st_b /\ es_unfenced st_e' = es_unfenced st_e).
    { unfold st_b', st_e', bar_sync_apply, bar_bind.
      destruct (es_bars st_b 0), (es_bars st_e 0); cbn; repeat split;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        reflexivity. }
    destruct Hst_bar_meta as (BM1 & BM2 & BM3 & BM4 & BM5 & BM6 & BM7 & BM8 & BM9 & BM10 & BM11 & BM12 & BM13 & BM14).
    assert (Hbar_vc : forall st q,
      let st' := bar_sync_apply (bar_bind st 0 [0; 1; 2] 384) [0; 1; 2] in
      let m := vc_join (vc_join (vc_join vc_empty (vc_inc 0 (rs_vc (es_roles st 0))))
                                (vc_inc 1 (rs_vc (es_roles st 1))))
                       (vc_inc 2 (rs_vc (es_roles st 2))) in
      es_roles st' q = if q <? 3 then set_role_vc (es_roles st q) m else es_roles st q).
    { intros st q. unfold bar_sync_apply, bar_bind.
      destruct (es_bars st 0); cbn;
        destruct q as [|[|[|q']]]; cbn; unfold set_role_vc;
        try (destruct (es_roles st 0); reflexivity);
        try (destruct (es_roles st 1); reflexivity);
        try (destruct (es_roles st 2); reflexivity);
        reflexivity. }
    set (mb := vc_join (vc_join (vc_join vc_empty (vc_inc 0 (rs_vc (es_roles st_b 0))))
                                (vc_inc 1 (rs_vc (es_roles st_b 1))))
                       (vc_inc 2 (rs_vc (es_roles st_b 2)))).
    set (me := vc_join (vc_join (vc_join vc_empty (vc_inc 0 (rs_vc (es_roles st_e 0))))
                                (vc_inc 1 (rs_vc (es_roles st_e 1))))
                       (vc_inc 2 (rs_vc (es_roles st_e 2)))).
    assert (Hcur' : forall r, rs_vc (es_roles st_b' r) r = if r <? 3 then S (cur r) else cur r).
    { intro r. unfold st_b'; rewrite Hbar_vc; cbv zeta.
      destruct r as [|[|[|r']]]; cbn [Nat.ltb Nat.leb rs_vc set_role_vc];
        unfold vc_join, vc_empty, vc_inc, cur; cbn [Nat.eqb]; try reflexivity.
      - pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 1 0)).
        pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 2 0)). lia.
      - pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 0 1)).
        pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 2 1)). lia.
      - pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 0 2)).
        pose proof (proj1 (esim_vc _ _ _ _ _ _ Hsim 1 2)). lia. }
    assert (Hcur_e' : forall r, rs_vc (es_roles st_e' r) r = phi' r (rs_vc (es_roles st_b' r) r)).
    { intro r. rewrite Hcur'. unfold st_e'; rewrite Hbar_vc; cbv zeta.
      destruct r as [|[|[|r']]]; cbn [Nat.ltb Nat.leb rs_vc set_role_vc];
        unfold phi', vc_join, vc_empty, vc_inc, cur; cbn [Nat.eqb Nat.ltb Nat.leb].
      - rewrite phi_step_next, (esim_own_vc _ _ _ _ _ _ Hsim 0).
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 1 0)))).
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 2 0)))). lia.
      - rewrite phi_step_next, (esim_own_vc _ _ _ _ _ _ Hsim 1).
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 0 1)))).
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 2 1)))). lia.
      - rewrite (esim_own_vc _ _ _ _ _ _ Hsim 2).
        unfold pp_prod in Hprod_id, Hprod_b.
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 0 2)))).
        pose proof (proj2 (proj2 (proj2 (esim_vc _ _ _ _ _ _ Hsim 1 2)))).
        rewrite !Hprod_id, !Hprod_b in *. lia.
      - rewrite (esim_own_vc _ _ _ _ _ _ Hsim (S (S (S r')))).
        destruct (esim_other_id _ _ _ _ _ _ Hsim (S (S (S r'))) ltac:(lia)) as [Hid Hb0].
        rewrite !Hid, Hb0; lia. }
    assert (Hval_lift : forall vb ve r,
      val_ok (phi r) (cur r) (bump r) vb ve ->
      val_ok (phi' r) (rs_vc (es_roles st_b' r) r) 0 vb ve).
    { intros vb ve r Hv. rewrite Hcur'. unfold phi'.
      destruct r as [|[|[|r']]]; cbn.
      - apply val_ok_step_old; exact Hv.
      - apply val_ok_step_old; exact Hv.
      - destruct Hv as (V1 & V2 & V3 & V4). unfold val_ok. unfold pp_prod in Hprod_id, Hprod_b.
        rewrite !Hprod_id, !Hprod_b in *. repeat split; lia.
      - destruct (esim_other_id _ _ _ _ _ _ Hsim (S (S (S r'))) ltac:(lia)) as [Hid Hb0].
        rewrite Hb0 in Hv; exact Hv. }
    assert (Hinc_ok : forall q r, q < 3 ->
      val_ok (phi' r) (rs_vc (es_roles st_b' r) r) 0
        (vc_inc q (rs_vc (es_roles st_b q)) r) (vc_inc q (rs_vc (es_roles st_e q)) r)).
    { intros q r Hq. destruct (Nat.eqb_spec r q) as [-> | Hne].
      - rewrite !vc_inc_same, Hcur'. rewrite (proj2 (Nat.ltb_lt q 3) Hq).
        rewrite (esim_own_vc _ _ _ _ _ _ Hsim q). unfold phi', cur.
        destruct q as [|[|[|q']]]; try lia; cbn.
        + apply val_ok_step_new.
        + apply val_ok_step_new.
        + unfold val_ok. unfold pp_prod in Hprod_id, Hprod_b. rewrite !Hprod_id, !Hprod_b. repeat split; lia.
      - rewrite !vc_inc_other by exact Hne. apply Hval_lift; exact (esim_vc _ _ _ _ _ _ Hsim q r). }
    assert (Hsim' : epi_sim rp phi' bump' ph st_b' st_e').
    { constructor;
        try exact BM1; try exact BM2; try exact BM3; try exact BM4; try exact BM5; try exact BM6;
        try exact Hphi'_mono; try exact Hphi'_other.
      - intro r. rewrite Hcur_e'; unfold bump'; lia.
      - intros q r.
        replace (es_roles st_b' q) with (if q <? 3 then set_role_vc (es_roles st_b q) mb else es_roles st_b q)
          by (symmetry; exact (Hbar_vc st_b q)).
        replace (es_roles st_e' q) with (if q <? 3 then set_role_vc (es_roles st_e q) me else es_roles st_e q)
          by (symmetry; exact (Hbar_vc st_e q)).
        destruct (Nat.ltb_spec q 3) as [Hq | Hq]; cbn [rs_vc set_role_vc].
        + unfold mb, me, bump', vc_join.
          repeat apply val_ok_max; try (apply Hphi'_mono);
            try (apply val_ok_zero; apply Hphi'_mono); apply Hinc_ok; lia.
        + apply Hval_lift; exact (esim_vc _ _ _ _ _ _ Hsim q r).
      - intro q. unfold st_b', st_e'; rewrite !Hbar_vc.
        destruct (q <? 3); cbn; exact (esim_role_queues _ _ _ _ _ _ Hsim q).
      - intro q. unfold st_b'; rewrite Hbar_vc.
        destruct (q <? 3); cbn; exact (esim_wgmma_ring _ _ _ _ _ _ Hsim q).
      - intros s Hs. rewrite BM7, BM8.
        destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4).
        repeat split; try assumption.
        clear - R4 Hcur'. induction R4; [constructor | constructor; [|exact IHR4]].
        destruct H as (P1 & P2 & P3 & P4). rewrite Hcur'. unfold phi', cur in *.
        rewrite (proj2 (Nat.ltb_lt (fst x) 3) ltac:(lia)), (proj2 (Nat.ltb_lt (fst x) 2) P2).
        rewrite phi_step_old by exact P3. repeat split; try assumption; lia.
      - intros c Hc. eapply (epi_slot_inv_vc_monotone rp st_e);
          [exact (f_equal (fun f => f (pp_epi_slot rp c)) BM8)
          | unfold st_e'; rewrite Hbar_vc, (proj2 (Nat.ltb_lt c 3) ltac:(lia)); reflexivity
          | unfold st_e'; rewrite Hbar_vc, (proj2 (Nat.ltb_lt c 3) ltac:(lia)); reflexivity
          | rewrite Hcur_e', Hcur', (proj2 (Nat.ltb_lt c 3) ltac:(lia));
            unfold phi'; rewrite (proj2 (Nat.ltb_lt c 2) Hc), phi_step_next;
            rewrite (esim_own_vc _ _ _ _ _ _ Hsim c); unfold cur; lia
          | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
      - intro m. rewrite BM9, BM10. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
        unfold mbar_sim.
        split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
        split; [rewrite Hcur'; unfold cur, pp_prod in *; cbn; lia |
        split; [exact A6 | split; [exact A7 | split; [exact A8 |
        split; [exact A9 | split; [exact A10 | split; [exact A11 |
        split; [intro r; apply Hval_lift; exact (A12 r) |
        split; [exact A13 |]]]]]]]]]]]]].
        intro p; specialize (A14 p).
        destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
        intro r; apply Hval_lift; exact (A14 r).
      - rewrite BM11, BM12. exact (esim_mbar_ids _ _ _ _ _ _ Hsim).
      - unfold st_b', st_e', bar_sync_apply; cbn. rewrite !bar_bind_bars, Nat.eqb_refl, (esim_bar0 _ _ _ _ _ _ Hsim). reflexivity.
      - intros c Hc. unfold st_e', bar_sync_apply; cbn. rewrite bar_bind_bars.
        unfold pp_epi_bar; cbn. exact (esim_epi_bar _ _ _ _ _ _ Hsim c Hc).
      - rewrite BM13; exact (esim_unfenced_b _ _ _ _ _ _ Hsim).
      - rewrite BM14; exact (esim_unfenced_e _ _ _ _ _ _ Hsim). }
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi', bump'; (split; [reflexivity | split; [exact Hsim' | intros r0 n0 Hle0; unfold phi'; destruct (Nat.ltb_spec r0 2); [apply phi_step_old; exact Hle0 | reflexivity]]])].
  - (* ActWgmmaFence *)
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    assert (Hsim' : epi_sim rp phi bump ph
      (upd_role st_b r (mk_role_state (rs_vc (es_roles st_b r)) (rs_cp_queue (es_roles st_b r))
         (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
         (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r)) []
         (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r))))
      (upd_role st_e r (mk_role_state (rs_vc (es_roles st_e r)) (rs_cp_queue (es_roles st_e r))
         (rs_cp_pending (es_roles st_e r)) (rs_wgmma_queue (es_roles st_e r))
         (rs_wgmma_pending_smem (es_roles st_e r)) (rs_wgmma_pending_regs (es_roles st_e r)) []
         (rs_bulk_queue (es_roles st_e r)) (rs_bulk_pending (es_roles st_e r))))).
    { constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      - intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; cbn; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
      - intros q r0; destruct (Nat.eqb_spec q r) as [-> | _], (Nat.eqb_spec r0 r) as [-> | _];
          cbn; exact (esim_vc _ _ _ _ _ _ Hsim _ _).
      - intro q; destruct (Nat.eqb_spec q r) as [-> | _];
          [destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (Q1 & Q2 & Q3 & Q4 & Q5 & _);
           cbn; repeat split; assumption || reflexivity
          | exact (esim_role_queues _ _ _ _ _ _ Hsim q)].
      - intro q; destruct (Nat.eqb_spec q r) as [-> | _]; cbn; exact (esim_wgmma_ring _ _ _ _ _ _ Hsim _).
      - intros s Hs. destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4).
        repeat split; try assumption.
        clear - R4; induction R4; [constructor | constructor; [|exact IHR4]].
        destruct H as (P1 & P2 & P3 & P4); destruct (Nat.eqb_spec (fst x) r) as [Heq | _]; [cbn; rewrite <- Heq |]; repeat split; assumption.
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
          [reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
          | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
      - intro m; pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        assert (Hcur : forall r0, rs_vc (if r0 =? r then mk_role_state (rs_vc (es_roles st_b r))
          (rs_cp_queue (es_roles st_b r)) (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
          (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r)) []
          (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r)) else es_roles st_b r0) r0 =
          rs_vc (es_roles st_b r0) r0) by (intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; reflexivity).
        destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
        unfold mbar_sim.
        split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
        split; [rewrite Hcur; exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
        split; [exact A9 | split; [exact A10 | split; [exact A11 |
        split; [intro r0; rewrite Hcur; exact (A12 r0) | split; [exact A13 |]]]]]]]]]]]]].
        intro p; specialize (A14 p).
        destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
        intro r0; rewrite Hcur; exact (A14 r0). }
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActWgmmaIssue *)
    destruct Hbase as [Hr Hss].
    destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    assert (Hregs_ok :
      forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles st_e r)))) regs =
      forallb (fun reg => negb (nat_in_list reg (rs_wgmma_touched_regs (es_roles st_b r)))) regs)
      by (rewrite Q6; reflexivity).
    assert (Hsmem_ok :
      forallb (fun s => let sl := es_slots st_e s in
        proxy_async_ok (sl_proxy sl) && slot_owner_allows_wgmma (sl_owner sl) &&
        slot_has_visible_writer (rs_vc (es_roles st_e r)) sl) smem =
      forallb (fun s => let sl := es_slots st_b s in
        proxy_async_ok (sl_proxy sl) && slot_owner_allows_wgmma (sl_owner sl) &&
        slot_has_visible_writer (rs_vc (es_roles st_b r)) sl) smem).
    { clear Hwf Hwf_eq Hwf_e. induction Hss; cbn [forallb]; [reflexivity|].
      f_equal; [|exact IHHss].
      destruct (esim_ring_slots _ _ _ _ _ _ Hsim x H) as (S1 & S2 & _).
      destruct (slot_writer_hb_sim _ _ _ _ _ _ _ Henv_id Henv_b (esim_vc _ _ _ _ _ _ Hsim r)
                  (esim_ring_slots _ _ _ _ _ _ Hsim x H)) as [_ Svis].
      rewrite S1, S2, Svis. reflexivity. }
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    cbv zeta in Hsmem_ok. rewrite Hregs_ok, Hsmem_ok.
    destruct (_ && _).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    set (st1_b := upd_role st_b r (mk_role_state (rs_vc (es_roles st_b r)) (rs_cp_queue (es_roles st_b r))
      (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
      (smem ++ rs_wgmma_pending_smem (es_roles st_b r)) (regs ++ rs_wgmma_pending_regs (es_roles st_b r))
      (rs_wgmma_touched_regs (es_roles st_b r)) (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r)))).
    set (st1_e := upd_role st_e r (mk_role_state (rs_vc (es_roles st_e r)) (rs_cp_queue (es_roles st_e r))
      (rs_cp_pending (es_roles st_e r)) (rs_wgmma_queue (es_roles st_e r))
      (smem ++ rs_wgmma_pending_smem (es_roles st_e r)) (regs ++ rs_wgmma_pending_regs (es_roles st_e r))
      (rs_wgmma_touched_regs (es_roles st_e r)) (rs_bulk_queue (es_roles st_e r)) (rs_bulk_pending (es_roles st_e r)))).
    assert (Hst1 : epi_sim rp phi bump ph st1_b st1_e).
    { constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      - intro r0; unfold st1_b, st1_e; cbn; destruct (Nat.eqb_spec r0 r) as [-> | _]; cbn; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
      - intros q r0; unfold st1_b, st1_e; cbn; destruct (Nat.eqb_spec q r) as [-> | _], (Nat.eqb_spec r0 r) as [-> | _];
          cbn; exact (esim_vc _ _ _ _ _ _ Hsim _ _).
      - intro q; unfold st1_b, st1_e; cbn; destruct (Nat.eqb_spec q r) as [-> | _];
          [cbn; rewrite Q1, Q2, Q3, Q4, Q5, Q6; repeat split; reflexivity | exact (esim_role_queues _ _ _ _ _ _ Hsim q)].
      - intro q; unfold st1_b; cbn; destruct (Nat.eqb_spec q r) as [-> | _];
          [cbn; destruct (esim_wgmma_ring _ _ _ _ _ _ Hsim r) as [Wp Wq]; split; [apply Forall_app; auto | exact Wq]
          | exact (esim_wgmma_ring _ _ _ _ _ _ Hsim q)].
      - intros s Hs; unfold st1_b, st1_e; cbn;
        destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4); repeat split; try assumption.
        clear - R4; induction R4; [constructor | constructor; [|exact IHR4]].
        destruct H as (P1 & P2 & P3 & P4); destruct (Nat.eqb_spec (fst x) r) as [Heq | _]; [cbn; rewrite <- Heq |]; repeat split; assumption.
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
          [reflexivity | unfold st1_e; cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity | unfold st1_e; cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
          | unfold st1_e; cbn; destruct (Nat.eqb_spec c r) as [-> | _]; cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
      - intro m; unfold st1_b, st1_e; cbn; pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        assert (Hcur : forall r0, rs_vc (if r0 =? r then mk_role_state (rs_vc (es_roles st_b r))
          (rs_cp_queue (es_roles st_b r)) (rs_cp_pending (es_roles st_b r)) (rs_wgmma_queue (es_roles st_b r))
          (smem ++ rs_wgmma_pending_smem (es_roles st_b r)) (regs ++ rs_wgmma_pending_regs (es_roles st_b r))
          (rs_wgmma_touched_regs (es_roles st_b r)) (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r))
          else es_roles st_b r0) r0 = rs_vc (es_roles st_b r0) r0)
          by (intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; reflexivity).
        destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
        unfold mbar_sim.
        split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
        split; [rewrite Hcur; exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
        split; [exact A9 | split; [exact A10 | split; [exact A11 |
        split; [intro r0; rewrite Hcur; exact (A12 r0) | split; [exact A13 |]]]]]]]]]]]]].
        intro p; specialize (A14 p); destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
        intro r0; rewrite Hcur; exact (A14 r0). }
    assert (Hfold : forall xs sa sb,
      Forall (fun x => x < ppr_n_slots rp) xs ->
      epi_sim rp phi bump ph sa sb ->
      epi_sim rp phi bump ph
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner r (sl_owner sl)))) xs sa)
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) (sl_proxy sl) (add_wgmma_owner r (sl_owner sl)))) xs sb)).
    { induction xs as [|x rest IH]; intros sa sb Hxs Hs; cbn; [exact Hs|].
      inversion Hxs; subst. apply IH; [exact H2|].
      constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hs); try exact (esim_n_roles_e _ _ _ _ _ _ Hs);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hs); try exact (esim_n_slots_e _ _ _ _ _ _ Hs);
        try exact (esim_threads_b _ _ _ _ _ _ Hs); try exact (esim_threads_e _ _ _ _ _ _ Hs);
        try exact (esim_mono _ _ _ _ _ _ Hs); try exact (esim_other_id _ _ _ _ _ _ Hs);
        try exact (esim_own_vc _ _ _ _ _ _ Hs); try exact (esim_vc _ _ _ _ _ _ Hs);
        try exact (esim_role_queues _ _ _ _ _ _ Hs); try exact (esim_wgmma_ring _ _ _ _ _ _ Hs);
        try exact (esim_mbars _ _ _ _ _ _ Hs); try exact (esim_mbar_ids _ _ _ _ _ _ Hs);
        try exact (esim_bar0 _ _ _ _ _ _ Hs); try exact (esim_epi_bar _ _ _ _ _ _ Hs);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hs); try exact (esim_unfenced_e _ _ _ _ _ _ Hs).
      - intros s Hs'. destruct (Nat.eqb_spec s x) as [-> | _];
          [destruct (esim_ring_slots _ _ _ _ _ _ Hs x H1) as (S1 & S2 & S3 & S4);
           unfold ring_slot_sim; cbn; rewrite S2; repeat split; assumption || reflexivity
          | exact (esim_ring_slots _ _ _ _ _ _ Hs s Hs')].
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp sb);
          [cbn; rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) x) ltac:(unfold pp_epi_slot; lia)); reflexivity
          | reflexivity | reflexivity | cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hs c Hc)]. }
    pose proof (Hfold smem st1_b st1_e Hss Hst1) as Hsim'.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActWgmmaCommit *)
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    assert (Hsim' : epi_sim rp phi bump ph
      (upd_role st_b r (mk_role_state (rs_vc (es_roles st_b r)) (rs_cp_queue (es_roles st_b r))
         (rs_cp_pending (es_roles st_b r))
         (rs_wgmma_queue (es_roles st_b r) ++ [mk_wgmma_group (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r))])
         [] [] (rs_wgmma_touched_regs (es_roles st_b r))
         (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r))))
      (upd_role st_e r (mk_role_state (rs_vc (es_roles st_e r)) (rs_cp_queue (es_roles st_e r))
         (rs_cp_pending (es_roles st_e r))
         (rs_wgmma_queue (es_roles st_e r) ++ [mk_wgmma_group (rs_wgmma_pending_smem (es_roles st_e r)) (rs_wgmma_pending_regs (es_roles st_e r))])
         [] [] (rs_wgmma_touched_regs (es_roles st_e r))
         (rs_bulk_queue (es_roles st_e r)) (rs_bulk_pending (es_roles st_e r))))).
    { constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      - intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; cbn; exact (esim_own_vc _ _ _ _ _ _ Hsim _).
      - intros q r0; destruct (Nat.eqb_spec q r) as [-> | _], (Nat.eqb_spec r0 r) as [-> | _];
          cbn; exact (esim_vc _ _ _ _ _ _ Hsim _ _).
      - intro q; destruct (Nat.eqb_spec q r) as [-> | _];
          [cbn; rewrite Q1, Q2, Q3, Q4, Q5, Q6; repeat split; reflexivity | exact (esim_role_queues _ _ _ _ _ _ Hsim q)].
      - intro q; destruct (Nat.eqb_spec q r) as [-> | _];
          [cbn; destruct (esim_wgmma_ring _ _ _ _ _ _ Hsim r) as [Wp Wq];
           split; [constructor | apply Forall_app; split; [exact Wq | constructor; [exact Wp | constructor]]]
          | exact (esim_wgmma_ring _ _ _ _ _ _ Hsim q)].
      - intros s Hs; destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4); repeat split; try assumption.
        clear - R4; induction R4; [constructor | constructor; [|exact IHR4]].
        destruct H as (P1 & P2 & P3 & P4); destruct (Nat.eqb_spec (fst x) r) as [Heq | _]; [cbn; rewrite <- Heq |]; repeat split; assumption.
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
          [reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
          | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
      - intro m; pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        assert (Hcur : forall r0, rs_vc (if r0 =? r then mk_role_state (rs_vc (es_roles st_b r))
          (rs_cp_queue (es_roles st_b r)) (rs_cp_pending (es_roles st_b r))
          (rs_wgmma_queue (es_roles st_b r) ++ [mk_wgmma_group (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r))])
          [] [] (rs_wgmma_touched_regs (es_roles st_b r)) (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r))
          else es_roles st_b r0) r0 = rs_vc (es_roles st_b r0) r0)
          by (intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; reflexivity).
        destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
        unfold mbar_sim.
        split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
        split; [rewrite Hcur; exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
        split; [exact A9 | split; [exact A10 | split; [exact A11 |
        split; [intro r0; rewrite Hcur; exact (A12 r0) | split; [exact A13 |]]]]]]]]]]]]].
        intro p; specialize (A14 p); destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
        intro r0; rewrite Hcur; exact (A14 r0). }
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActWgmmaWait *)
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    destruct (esim_role_queues _ _ _ _ _ _ Hsim r) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    set (cur := fun r0 => rs_vc (es_roles st_b r0) r0).
    set (phi' := fn_upd phi r (phi_step (phi r) (cur r) (bump r))).
    set (bump' := fn_upd bump r 0).
    set (q := rs_wgmma_queue (es_roles st_b r)).
    set (retire_n := length q - keep).
    set (retired_smem := concat (map wg_smem_slots (firstn retire_n q))).
    set (kept := skipn retire_n q).
    set (vc_b' := vc_inc r (rs_vc (es_roles st_b r))).
    set (vc_e' := vc_inc r (rs_vc (es_roles st_e r))).
    set (st1_b := upd_role st_b r (mk_role_state vc_b' (rs_cp_queue (es_roles st_b r)) (rs_cp_pending (es_roles st_b r))
                    kept (rs_wgmma_pending_smem (es_roles st_b r)) (rs_wgmma_pending_regs (es_roles st_b r))
                    (rs_wgmma_touched_regs (es_roles st_b r)) (rs_bulk_queue (es_roles st_b r)) (rs_bulk_pending (es_roles st_b r)))).
    set (st1_e := upd_role st_e r (mk_role_state vc_e' (rs_cp_queue (es_roles st_e r)) (rs_cp_pending (es_roles st_e r))
                    kept (rs_wgmma_pending_smem (es_roles st_e r)) (rs_wgmma_pending_regs (es_roles st_e r))
                    (rs_wgmma_touched_regs (es_roles st_e r)) (rs_bulk_queue (es_roles st_e r)) (rs_bulk_pending (es_roles st_e r)))).
    assert (Hret_kept : Forall (fun g => Forall (fun s => s < ppr_n_slots rp) (wg_smem_slots g)) (firstn retire_n q) /\
                        Forall (fun g => Forall (fun s => s < ppr_n_slots rp) (wg_smem_slots g)) kept).
    { destruct (esim_wgmma_ring _ _ _ _ _ _ Hsim r) as [_ Wq].
      fold q in Wq. rewrite <- (firstn_skipn retire_n q) in Wq.
      apply Forall_app in Wq. exact Wq. }
    destruct Hret_kept as [Hfirst_ring Hkept_ring].
    assert (Hret_ring : Forall (fun s => s < ppr_n_slots rp) retired_smem).
    { apply Forall_forall. intros s Hs. unfold retired_smem in Hs.
      apply in_concat in Hs as [ls [Hls Hsls]].
      apply in_map_iff in Hls as [g [<- Hg]].
      rewrite Forall_forall in Hfirst_ring. specialize (Hfirst_ring g Hg).
      rewrite Forall_forall in Hfirst_ring. exact (Hfirst_ring s Hsls). }
    assert (Hst1 : epi_sim rp phi' bump' ph st1_b st1_e).
    { assert (Hcur1 : forall r0, rs_vc (es_roles st1_b r0) r0 = fn_upd cur r (S (cur r)) r0).
      { intro r0; unfold st1_b; cbn [es_roles upd_role]; destruct (Nat.eqb_spec r0 r) as [-> | Hne];
          [cbn [rs_vc]; rewrite fn_upd_eq; unfold vc_b', cur; rewrite vc_inc_same; reflexivity
          | rewrite fn_upd_neq by exact Hne; reflexivity]. }
      constructor;
        try (unfold st1_b; cbn; exact (esim_n_roles_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_n_roles_e _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_n_slots_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_n_slots_e _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_threads_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_threads_e _ _ _ _ _ _ Hsim));
        try (unfold st1_b, st1_e; cbn; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
        try (unfold st1_b, st1_e; cbn; exact (esim_bar0 _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_epi_bar _ _ _ _ _ _ Hsim));
        try (unfold st1_b; cbn; exact (esim_unfenced_b _ _ _ _ _ _ Hsim));
        try (unfold st1_e; cbn; exact (esim_unfenced_e _ _ _ _ _ _ Hsim)).
      - intro r0. unfold phi'. destruct (Nat.eqb_spec r0 r) as [-> | Hne].
        + rewrite fn_upd_eq; split; [apply strict_mono_phi_step; apply Hm | rewrite phi_step_old by lia; apply (esim_mono _ _ _ _ _ _ Hsim)].
        + rewrite fn_upd_neq by exact Hne; exact (esim_mono _ _ _ _ _ _ Hsim r0).
      - intros r0 Hr0. unfold phi', bump'. rewrite !fn_upd_neq by lia. exact (esim_other_id _ _ _ _ _ _ Hsim r0 Hr0).
      - intro r0. rewrite Hcur1. unfold st1_e, phi', bump'; cbn [es_roles upd_role]. destruct (Nat.eqb_spec r0 r) as [-> | Hne].
        + cbn [rs_vc]. rewrite !fn_upd_eq, phi_step_next. unfold vc_e'; rewrite vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim r); unfold cur; lia.
        + rewrite !fn_upd_neq by exact Hne. exact (esim_own_vc _ _ _ _ _ _ Hsim r0).
      - intros q0 r0. rewrite Hcur1. unfold st1_b, st1_e, phi', bump'; cbn [es_roles upd_role].
        destruct (Nat.eqb_spec q0 r) as [-> | Hq], (Nat.eqb_spec r0 r) as [-> | Hr].
        + cbn [rs_vc]. rewrite !fn_upd_eq; unfold vc_b', vc_e'; rewrite !vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim r); unfold cur; apply val_ok_step_new.
        + cbn [rs_vc]. rewrite !fn_upd_neq by exact Hr; unfold vc_b', vc_e'; rewrite !vc_inc_other by exact Hr; exact (esim_vc _ _ _ _ _ _ Hsim r r0).
        + rewrite !fn_upd_eq; apply val_ok_step_old; exact (esim_vc _ _ _ _ _ _ Hsim q0 r).
        + rewrite !fn_upd_neq by exact Hr; exact (esim_vc _ _ _ _ _ _ Hsim q0 r0).
      - intro q0; unfold st1_b, st1_e; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 r) as [-> | _];
          [cbn; rewrite Q1, Q2, Q4, Q5, Q6; repeat split; reflexivity | exact (esim_role_queues _ _ _ _ _ _ Hsim q0)].
      - intro q0; unfold st1_b; cbn [es_roles upd_role]; destruct (Nat.eqb_spec q0 r) as [-> | _];
          [cbn; split; [apply (esim_wgmma_ring _ _ _ _ _ _ Hsim r) | exact Hkept_ring]
          | exact (esim_wgmma_ring _ _ _ _ _ _ Hsim q0)].
      - intros s Hs.
        change (es_slots st1_b s) with (es_slots st_b s).
        change (es_slots st1_e s) with (es_slots st_e s).
        destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4).
        repeat split; try assumption.
        clear - R4 Hcur1. induction R4; [constructor | constructor; [|exact IHR4]].
        destruct H as (P1 & P2 & P3 & P4). rewrite Hcur1. unfold phi'.
        destruct (Nat.eqb_spec (fst x) r) as [Heq | Hne].
        + rewrite Heq, !fn_upd_eq, phi_step_old by (rewrite <- Heq; exact P3).
          unfold cur. repeat split; try (rewrite <- Heq; assumption); try (rewrite <- Heq; lia).
        + rewrite !fn_upd_neq by exact Hne. repeat split; assumption.
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
          [reflexivity | unfold st1_e; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
          | unfold st1_e; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
          | unfold st1_e; cbn [es_roles upd_role]; destruct (Nat.eqb_spec c r) as [-> | _]; [cbn [rs_vc]; unfold vc_e'; rewrite vc_inc_same; lia | lia]
          | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
      - intro m.
        change (es_mbars st1_b m) with (es_mbars st_b m).
        change (es_mbars st1_e m) with (es_mbars st_e m).
        pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try exact Hmb.
        pose proof (mbar_sim_step_one phi cur bump r mb_b mb_e Hbase Hmb) as Hmb'.
        destruct Hmb' as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
        unfold mbar_sim.
        split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
        split; [rewrite Hcur1; exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
        split; [exact A9 | split; [exact A10 | split; [exact A11 |
        split; [intro r0; rewrite Hcur1; exact (A12 r0) | split; [exact A13 |]]]]]]]]]]]]].
        intro p; specialize (A14 p); destruct (mb_completed_vcs mb_b p), (mb_completed_vcs mb_e p); try exact A14.
        intro r0; rewrite Hcur1; exact (A14 r0). }
    assert (Hfold : forall xs sa sb,
      Forall (fun s => s < ppr_n_slots rp) xs ->
      epi_sim rp phi' bump' ph sa sb ->
      rs_vc (es_roles sa r) r = S (cur r) ->
      epi_sim rp phi' bump' ph
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc_b' r) (sl_readers sl))
             (sl_proxy sl) (release_wgmma_owner r (sl_owner sl)))) xs sa)
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (epoch_pair_add r (vc_e' r) (sl_readers sl))
             (sl_proxy sl) (release_wgmma_owner r (sl_owner sl)))) xs sb)).
    { induction xs as [|x rest IH]; intros sa sb Hxs Hs Hcr; cbn; [exact Hs|].
      inversion Hxs; subst. apply IH; [exact H2 | | exact Hcr].
      constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hs); try exact (esim_n_roles_e _ _ _ _ _ _ Hs);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hs); try exact (esim_n_slots_e _ _ _ _ _ _ Hs);
        try exact (esim_threads_b _ _ _ _ _ _ Hs); try exact (esim_threads_e _ _ _ _ _ _ Hs);
        try exact (esim_mono _ _ _ _ _ _ Hs); try exact (esim_other_id _ _ _ _ _ _ Hs);
        try exact (esim_own_vc _ _ _ _ _ _ Hs); try exact (esim_vc _ _ _ _ _ _ Hs);
        try exact (esim_role_queues _ _ _ _ _ _ Hs); try exact (esim_wgmma_ring _ _ _ _ _ _ Hs);
        try exact (esim_mbars _ _ _ _ _ _ Hs); try exact (esim_mbar_ids _ _ _ _ _ _ Hs);
        try exact (esim_bar0 _ _ _ _ _ _ Hs); try exact (esim_epi_bar _ _ _ _ _ _ Hs);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hs); try exact (esim_unfenced_e _ _ _ _ _ _ Hs).
      - intros s Hs'. destruct (Nat.eqb_spec s x) as [-> | _];
          [destruct (esim_ring_slots _ _ _ _ _ _ Hs x H1) as (S1 & S2 & S3 & S4);
           unfold ring_slot_sim; cbn; rewrite S2; repeat split; try assumption;
           apply epoch_pairs_sim_add; [apply (esim_mono _ _ _ _ _ _ Hs) | exact Hbase | unfold vc_b'; rewrite vc_inc_same, Hcr; unfold cur; lia
             | unfold vc_b', vc_e', phi'; rewrite !vc_inc_same, fn_upd_eq, phi_step_next, (esim_own_vc _ _ _ _ _ _ Hsim r); unfold cur; lia
             | exact S4]
          | exact (esim_ring_slots _ _ _ _ _ _ Hs s Hs')].
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp sb);
          [cbn; rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) x) ltac:(unfold pp_epi_slot; lia)); reflexivity
          | reflexivity | reflexivity | cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hs c Hc)]. }
    assert (Hst1_r : rs_vc (es_roles st1_b r) r = S (cur r))
      by (unfold st1_b; cbn [es_roles upd_role]; rewrite Nat.eqb_refl; cbn [rs_vc]; unfold vc_b', cur; rewrite vc_inc_same; reflexivity).
    pose proof (Hfold retired_smem st1_b st1_e Hret_ring Hst1 Hst1_r) as Hsim'.
    rewrite Q3. fold q retire_n retired_smem kept vc_b' vc_e' st1_b st1_e.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi', bump'; (split; [reflexivity | split; [exact Hsim' | intros r0 n0 Hle0; unfold phi'; destruct (Nat.eqb_spec r0 r) as [-> | Hne0]; [rewrite fn_upd_eq; apply phi_step_old; exact Hle0 | rewrite fn_upd_neq by exact Hne0; reflexivity]]])].
  - (* ActMbarInit *)
    destruct Hbase as [-> Harr].
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    rewrite (proj2 (Nat.eqb_neq arrivals 0) ltac:(lia)).
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|] eqn:Emb, (es_mbars st_e m) as [mb_e|] eqn:Eme;
      try contradiction.
    + repeat split; intros; try reflexivity; discriminate.
    + set (st1_b := upd_mbar (upd_role st_b pp_prod (set_role_vc (es_roles st_b pp_prod) (vc_inc pp_prod (rs_vc (es_roles st_b pp_prod))))) m
            (mk_mbar_record arrivals pp_prod (vc_inc pp_prod (rs_vc (es_roles st_b pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))).
      set (st1_e := upd_mbar (upd_role st_e pp_prod (set_role_vc (es_roles st_e pp_prod) (vc_inc pp_prod (rs_vc (es_roles st_e pp_prod))))) m
            (mk_mbar_record arrivals pp_prod (vc_inc pp_prod (rs_vc (es_roles st_e pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None))).
      assert (Hcur1 : forall r0, rs_vc (es_roles st1_b r0) r0 =
        fn_upd (fun r1 => rs_vc (es_roles st_b r1) r1) pp_prod (S (rs_vc (es_roles st_b pp_prod) pp_prod)) r0).
      { intro r0; unfold st1_b; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r0 pp_prod) as [-> | Hne];
          [cbn [rs_vc set_role_vc]; rewrite fn_upd_eq, vc_inc_same; reflexivity
          | rewrite fn_upd_neq by exact Hne; reflexivity]. }
      assert (Hvc_prod_lift : forall vb ve,
        vc_sim phi (fun r0 => rs_vc (es_roles st_b r0) r0) bump vb ve ->
        vc_sim phi (fun r0 => rs_vc (es_roles st1_b r0) r0) bump vb ve).
      { intros vb ve Hv r0. rewrite Hcur1. destruct (Nat.eqb_spec r0 pp_prod) as [-> | Hne].
        - rewrite fn_upd_eq. specialize (Hv pp_prod). destruct Hv as (V1 & V2 & V3 & V4).
          unfold val_ok; rewrite !Hprod_id, Hprod_b in *; repeat split; lia.
        - rewrite fn_upd_neq by exact Hne; apply Hv. }
      assert (Hsim' : epi_sim rp phi bump ph st1_b st1_e).
      { constructor;
          try (unfold st1_b; cbn; exact (esim_n_roles_b _ _ _ _ _ _ Hsim));
          try (unfold st1_e; cbn; exact (esim_n_roles_e _ _ _ _ _ _ Hsim));
          try (unfold st1_b; cbn; exact (esim_n_slots_b _ _ _ _ _ _ Hsim));
          try (unfold st1_e; cbn; exact (esim_n_slots_e _ _ _ _ _ _ Hsim));
          try (unfold st1_b; cbn; exact (esim_threads_b _ _ _ _ _ _ Hsim));
          try (unfold st1_e; cbn; exact (esim_threads_e _ _ _ _ _ _ Hsim));
          try exact (esim_mono _ _ _ _ _ _ Hsim);
          try exact (esim_other_id _ _ _ _ _ _ Hsim);
          try (unfold st1_b, st1_e; cbn; f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim));
          try (unfold st1_b, st1_e; cbn; exact (esim_bar0 _ _ _ _ _ _ Hsim));
          try (unfold st1_e; cbn; exact (esim_epi_bar _ _ _ _ _ _ Hsim));
          try (unfold st1_b; cbn; exact (esim_unfenced_b _ _ _ _ _ _ Hsim));
          try (unfold st1_e; cbn; exact (esim_unfenced_e _ _ _ _ _ _ Hsim)).
        - intro r0; unfold st1_b, st1_e; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec r0 pp_prod) as [-> | _];
            [cbn [rs_vc set_role_vc]; rewrite !vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim pp_prod), !Hprod_id, Hprod_b; lia
            | exact (esim_own_vc _ _ _ _ _ _ Hsim r0)].
        - intros q r0; rewrite Hcur1; unfold st1_b, st1_e; cbn [es_roles upd_mbar upd_role];
            destruct (Nat.eqb_spec q pp_prod) as [-> | _], (Nat.eqb_spec r0 pp_prod) as [-> | Hne].
          + cbn [rs_vc set_role_vc]; rewrite fn_upd_eq, !vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim pp_prod).
            unfold val_ok; rewrite !Hprod_id, Hprod_b; repeat split; lia.
          + cbn [rs_vc set_role_vc]; rewrite fn_upd_neq by exact Hne; rewrite !vc_inc_other by exact Hne; exact (esim_vc _ _ _ _ _ _ Hsim pp_prod r0).
          + rewrite fn_upd_eq; pose proof (esim_vc _ _ _ _ _ _ Hsim q pp_prod) as (V1 & V2 & V3 & V4).
            unfold val_ok; rewrite !Hprod_id, Hprod_b in *; repeat split; lia.
          + rewrite fn_upd_neq by exact Hne; exact (esim_vc _ _ _ _ _ _ Hsim q r0).
        - intro q; unfold st1_b, st1_e; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec q pp_prod) as [-> | _];
            cbn; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
        - intro q; unfold st1_b; cbn [es_roles upd_mbar upd_role]; destruct (Nat.eqb_spec q pp_prod) as [-> | _];
            cbn; exact (esim_wgmma_ring _ _ _ _ _ _ Hsim _).
        - intros s Hs; change (es_slots st1_b s) with (es_slots st_b s); change (es_slots st1_e s) with (es_slots st_e s);
            destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4); repeat split; try assumption.
          clear - R4 Hcur1; induction R4; [constructor | constructor; [|exact IHR4]].
          destruct H as (P1 & P2 & P3 & P4); rewrite Hcur1, fn_upd_neq by (unfold pp_prod; lia); repeat split; assumption.
        - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
            [reflexivity
            | unfold st1_e; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); reflexivity
            | unfold st1_e; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); reflexivity
            | unfold st1_e; cbn [es_roles upd_mbar upd_role]; rewrite (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia)); lia
            | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
        - intro m'.
          change (es_mbars st1_b m') with (if m' =? m then Some (mk_mbar_record arrivals pp_prod (vc_inc pp_prod (rs_vc (es_roles st_b pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)) else es_mbars st_b m').
          change (es_mbars st1_e m') with (if m' =? m then Some (mk_mbar_record arrivals pp_prod (vc_inc pp_prod (rs_vc (es_roles st_e pp_prod))) false 0 0 0 0 0 vc_empty [] (fun _ => None)) else es_mbars st_e m').
          destruct (Nat.eqb_spec m' m) as [-> | _].
          + unfold mbar_sim; cbn [mb_init_arrivals mb_init_role mb_init_vc mb_fenced_init mb_phase mb_arrived mb_pending_tx mb_issued_tmas mb_completed_tmas mb_phase_vc mb_phase_slots mb_completed_vcs].
            split; [reflexivity | split; [reflexivity | split; [reflexivity |
            split; [rewrite !vc_inc_same, (esim_own_vc _ _ _ _ _ _ Hsim pp_prod), Hprod_id, Hprod_b; lia |
            split; [rewrite Hcur1, fn_upd_eq, vc_inc_same; lia |
            split; [reflexivity | split; [reflexivity | split; [reflexivity |
            split; [reflexivity | split; [reflexivity | split; [reflexivity |
            split; [intro r0; apply val_ok_zero; apply (esim_mono _ _ _ _ _ _ Hsim) |
            split; [reflexivity | intro p; exact I]]]]]]]]]]]]].
          + pose proof (esim_mbars _ _ _ _ _ _ Hsim m') as Hmb'.
            destruct (es_mbars st_b m') as [mb_b'|], (es_mbars st_e m') as [mb_e'|]; try contradiction; try exact I.
            destruct Hmb' as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14).
            unfold mbar_sim.
            split; [exact B1 | split; [exact B2 | split; [exact B3 | split; [exact B4 |
            split; [rewrite Hcur1, fn_upd_eq; lia | split; [exact B6 | split; [exact B7 | split; [exact B8 |
            split; [exact B9 | split; [exact B10 | split; [exact B11 |
            split; [apply Hvc_prod_lift; exact B12 | split; [exact B13 |]]]]]]]]]]]]].
            intro p; specialize (B14 p); destruct (mb_completed_vcs mb_b' p), (mb_completed_vcs mb_e' p); try contradiction; try exact I.
            apply Hvc_prod_lift; exact B14. }
      split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActFenceMbarInit *)
    subst r.
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    assert (Hsim' : epi_sim rp phi bump ph
      (mk_epoch_state (es_n_roles st_b) (es_n_slots st_b) (es_role_threads st_b) (es_roles st_b) (es_slots st_b)
        (fun m => match es_mbars st_b m with
           | Some mb => if mb_init_role mb =? pp_prod
             then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (es_roles st_b pp_prod)) true
               (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb)
               (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
             else Some mb
           | None => None end)
        (es_mbar_ids st_b) (es_bars st_b) (es_syncs st_b) (es_unfenced st_b))
      (mk_epoch_state (es_n_roles st_e) (es_n_slots st_e) (es_role_threads st_e) (es_roles st_e) (es_slots st_e)
        (fun m => match es_mbars st_e m with
           | Some mb => if mb_init_role mb =? pp_prod
             then Some (mk_mbar_record (mb_init_arrivals mb) (mb_init_role mb) (rs_vc (es_roles st_e pp_prod)) true
               (mb_phase mb) (mb_arrived mb) (mb_pending_tx mb) (mb_issued_tmas mb) (mb_completed_tmas mb)
               (mb_phase_vc mb) (mb_phase_slots mb) (mb_completed_vcs mb))
             else Some mb
           | None => None end)
        (es_mbar_ids st_e) (es_bars st_e) (es_syncs st_e) (es_unfenced st_e))).
    { constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_own_vc _ _ _ _ _ _ Hsim); try exact (esim_vc _ _ _ _ _ _ Hsim);
        try exact (esim_role_queues _ _ _ _ _ _ Hsim); try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_ring_slots _ _ _ _ _ _ Hsim); try exact (esim_epi_slot _ _ _ _ _ _ Hsim);
        try exact (esim_mbar_ids _ _ _ _ _ _ Hsim); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      intro m. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
      destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction; try exact I.
      destruct Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
      rewrite A2, A3, Nat.eqb_refl. unfold mbar_sim; cbn.
      split; [exact A1 | split; [reflexivity | split; [reflexivity |
      split; [rewrite (esim_own_vc _ _ _ _ _ _ Hsim pp_prod), Hprod_id, Hprod_b; lia |
      split; [lia | split; [reflexivity | split; [exact A7 | split; [exact A8 |
      split; [exact A9 | split; [exact A10 | split; [exact A11 | split; [exact A12 |
      split; [exact A13 | exact A14]]]]]]]]]]]]]. }
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActMbarExpectTx *)
    destruct Hbase as [-> ->].
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite (mbar_visible_sim _ _ _ _ _ _ _ _ Hprod_id Hprod_b (esim_vc _ _ _ _ _ _ Hsim pp_prod) Hmb).
    rewrite A1, A8. cbn [negb Nat.eqb andb].
    destruct (mbar_visible_to (rs_vc (es_roles st_b pp_prod)) pp_prod mb_b && (mb_arrived mb_b + 1 <=? mb_init_arrivals mb_b)).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    assert (Hmb' : mbar_sim phi (fun r => rs_vc (es_roles st_b r) r) bump
      (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b) (mb_init_vc mb_b) (mb_fenced_init mb_b)
         (mb_phase mb_b) (mb_arrived mb_b + 1) (mb_pending_tx mb_b + tokens) (mb_issued_tmas mb_b)
         (mb_completed_tmas mb_b) (vc_join (mb_phase_vc mb_b) (rs_vc (es_roles st_b pp_prod)))
         (mb_phase_slots mb_b) (mb_completed_vcs mb_b))
      (mk_mbar_record (mb_init_arrivals mb_e) (mb_init_role mb_e) (mb_init_vc mb_e) (mb_fenced_init mb_e)
         (mb_phase mb_e) (mb_arrived mb_e + 1) (mb_pending_tx mb_e + tokens) (mb_issued_tmas mb_e)
         (mb_completed_tmas mb_e) (vc_join (mb_phase_vc mb_e) (rs_vc (es_roles st_e pp_prod)))
         (mb_phase_slots mb_e) (mb_completed_vcs mb_e))).
    { unfold mbar_sim; cbn.
      split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
      split; [exact A5 | split; [exact A6 | split; [exact A7 | split; [lia |
      split; [lia | split; [exact A10 | split; [exact A11 |
      split; [apply vc_sim_join; [exact Hm | exact A12 | exact (esim_vc _ _ _ _ _ _ Hsim pp_prod)] |
      split; [exact A13 | exact A14]]]]]]]]]]]]]. }
    pose proof (mbar_maybe_complete_sim _ _ _ _ _ _ m _ _ Hsim Hmb') as Hsim'.
    rewrite A1, A8 in Hsim'.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActMbarTmaIssue *)
    destruct Hbase as [-> Hss].
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite (mbar_visible_sim _ _ _ _ _ _ _ _ Hprod_id Hprod_b (esim_vc _ _ _ _ _ _ Hsim pp_prod) Hmb).
    assert (Hsok :
      forallb (fun s => slot_writable_by (rs_vc (es_roles st_e pp_prod)) (es_slots st_e s) &&
        slot_reads_fenced st_e s && slot_store_fenced st_e s) slots =
      forallb (fun s => slot_writable_by (rs_vc (es_roles st_b pp_prod)) (es_slots st_b s) &&
        slot_reads_fenced st_b s && slot_store_fenced st_b s) slots).
    { clear Hwf Hwf_eq Hwf_e. induction Hss; cbn [forallb]; [reflexivity|].
      f_equal; [|exact IHHss].
      destruct (esim_ring_slots _ _ _ _ _ _ Hsim x H) as (S1 & _ & [[Hwb Hwe] | [e [Hwb Hwe]]] & _);
        unfold slot_reads_fenced, slot_store_fenced, role_env;
        rewrite (esim_unfenced_b _ _ _ _ _ _ Hsim), (esim_unfenced_e _ _ _ _ _ _ Hsim),
                (esim_n_roles_b _ _ _ _ _ _ Hsim), (esim_n_roles_e _ _ _ _ _ _ Hsim),
                S1, Hwb, Hwe,
                (slot_writable_sim _ _ _ _ _ _ _ Hm Henv_id Henv_b (esim_vc _ _ _ _ _ _ Hsim pp_prod)
                   (esim_ring_slots _ _ _ _ _ _ Hsim x H)); reflexivity. }
    rewrite Hsok.
    destruct (mbar_visible_to (rs_vc (es_roles st_b pp_prod)) pp_prod mb_b &&
      forallb (fun s => slot_writable_by (rs_vc (es_roles st_b pp_prod)) (es_slots st_b s) &&
        slot_reads_fenced st_b s && slot_store_fenced st_b s) slots).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    set (mb_b1 := mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b) (mb_init_vc mb_b) (mb_fenced_init mb_b)
      (mb_phase mb_b) (mb_arrived mb_b) (mb_pending_tx mb_b) (S (mb_issued_tmas mb_b)) (mb_completed_tmas mb_b)
      (mb_phase_vc mb_b) (nat_list_union (mb_phase_slots mb_b) slots) (mb_completed_vcs mb_b)).
    set (mb_e1 := mk_mbar_record (mb_init_arrivals mb_e) (mb_init_role mb_e) (mb_init_vc mb_e) (mb_fenced_init mb_e)
      (mb_phase mb_e) (mb_arrived mb_e) (mb_pending_tx mb_e) (S (mb_issued_tmas mb_e)) (mb_completed_tmas mb_e)
      (mb_phase_vc mb_e) (nat_list_union (mb_phase_slots mb_e) slots) (mb_completed_vcs mb_e)).
    assert (Hst1 : epi_sim rp phi bump ph (upd_mbar st_b m mb_b1) (upd_mbar st_e m mb_e1)).
    { constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
        try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
        try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
        try exact (esim_own_vc _ _ _ _ _ _ Hsim); try exact (esim_vc _ _ _ _ _ _ Hsim);
        try exact (esim_role_queues _ _ _ _ _ _ Hsim); try exact (esim_wgmma_ring _ _ _ _ _ _ Hsim);
        try exact (esim_ring_slots _ _ _ _ _ _ Hsim); try exact (esim_epi_slot _ _ _ _ _ _ Hsim);
        try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
        try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
      intro m'. destruct (Nat.eqb_spec m' m) as [-> | _]; [|exact (esim_mbars _ _ _ _ _ _ Hsim m')].
      unfold mbar_sim, mb_b1, mb_e1; cbn.
      split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
      split; [exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
      split; [exact A9 | split; [lia | split; [exact A11 | split; [exact A12 |
      split; [rewrite A13; reflexivity | exact A14]]]]]]]]]]]]]. }
    assert (Hfold : forall xs sa sb,
      Forall (fun s => s < ppr_n_slots rp) xs ->
      epi_sim rp phi bump ph sa sb ->
      epi_sim rp phi bump ph
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisNone (OwnerTma m (mb_phase mb_b)))) xs sa)
        (fold_left (fun acc s => let sl := es_slots acc s in
           upd_slot acc s (mk_slot_record (sl_writer sl) (sl_readers sl) VisNone (OwnerTma m (mb_phase mb_e)))) xs sb)).
    { induction xs as [|x rest IH]; intros sa sb Hxs Hs; cbn; [exact Hs|].
      inversion Hxs; subst. apply IH; [exact H2|].
      constructor; cbn;
        try exact (esim_n_roles_b _ _ _ _ _ _ Hs); try exact (esim_n_roles_e _ _ _ _ _ _ Hs);
        try exact (esim_n_slots_b _ _ _ _ _ _ Hs); try exact (esim_n_slots_e _ _ _ _ _ _ Hs);
        try exact (esim_threads_b _ _ _ _ _ _ Hs); try exact (esim_threads_e _ _ _ _ _ _ Hs);
        try exact (esim_mono _ _ _ _ _ _ Hs); try exact (esim_other_id _ _ _ _ _ _ Hs);
        try exact (esim_own_vc _ _ _ _ _ _ Hs); try exact (esim_vc _ _ _ _ _ _ Hs);
        try exact (esim_role_queues _ _ _ _ _ _ Hs); try exact (esim_wgmma_ring _ _ _ _ _ _ Hs);
        try exact (esim_mbars _ _ _ _ _ _ Hs); try exact (esim_mbar_ids _ _ _ _ _ _ Hs);
        try exact (esim_bar0 _ _ _ _ _ _ Hs); try exact (esim_epi_bar _ _ _ _ _ _ Hs);
        try exact (esim_unfenced_b _ _ _ _ _ _ Hs); try exact (esim_unfenced_e _ _ _ _ _ _ Hs).
      - intros s Hs'. destruct (Nat.eqb_spec s x) as [-> | _];
          [destruct (esim_ring_slots _ _ _ _ _ _ Hs x H1) as (_ & _ & S3 & S4);
           unfold ring_slot_sim; cbn; rewrite A7; repeat split; assumption || reflexivity
          | exact (esim_ring_slots _ _ _ _ _ _ Hs s Hs')].
      - intros c Hc; eapply (epi_slot_inv_vc_monotone rp sb);
          [cbn; rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) x) ltac:(unfold pp_epi_slot; lia)); reflexivity
          | reflexivity | reflexivity | cbn; lia | exact (esim_epi_slot _ _ _ _ _ _ Hs c Hc)]. }
    pose proof (Hfold slots _ _ Hss Hst1) as Hsim'.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActMbarTmaComplete *)
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite A9, A10, A11. destruct (mb_pending_tx mb_b) as [|tx'].
    { repeat split; intros; try reflexivity; discriminate. }
    destruct (mb_completed_tmas mb_b <? mb_issued_tmas mb_b).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    assert (Hmb' : mbar_sim phi (fun r => rs_vc (es_roles st_b r) r) bump
      (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b) (mb_init_vc mb_b) (mb_fenced_init mb_b)
         (mb_phase mb_b) (mb_arrived mb_b) tx' (mb_issued_tmas mb_b)
         (S (mb_completed_tmas mb_b)) (mb_phase_vc mb_b) (mb_phase_slots mb_b) (mb_completed_vcs mb_b))
      (mk_mbar_record (mb_init_arrivals mb_e) (mb_init_role mb_e) (mb_init_vc mb_e) (mb_fenced_init mb_e)
         (mb_phase mb_e) (mb_arrived mb_e) tx' (mb_issued_tmas mb_e)
         (S (mb_completed_tmas mb_e)) (mb_phase_vc mb_e) (mb_phase_slots mb_e) (mb_completed_vcs mb_e))).
    { unfold mbar_sim; cbn.
      split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
      split; [exact A5 | split; [exact A6 | split; [exact A7 | split; [exact A8 |
      split; [reflexivity | split; [exact A10 | split; [lia | split; [exact A12 |
      split; [exact A13 | exact A14]]]]]]]]]]]]]. }
    pose proof (mbar_maybe_complete_sim _ _ _ _ _ _ m _ _ Hsim Hmb') as Hsim'.
    rewrite A10, A11 in Hsim'.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActMbarArrive *)
    destruct Hbase as (Hr & Hcnt & ->).
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite (esim_threads_b _ _ _ _ _ _ Hsim), (esim_threads_e _ _ _ _ _ _ Hsim),
            (mbar_visible_sim _ _ _ _ _ _ _ _ Hprod_id Hprod_b (esim_vc _ _ _ _ _ _ Hsim r) Hmb), A1, A8.
    destruct (negb (pp_threads r * count =? 0) &&
              mbar_visible_to (rs_vc (es_roles st_b r)) r mb_b &&
              (mb_arrived mb_b + pp_threads r * count <=? mb_init_arrivals mb_b)).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    assert (Hmb' : mbar_sim phi (fun r0 => rs_vc (es_roles st_b r0) r0) bump
      (mk_mbar_record (mb_init_arrivals mb_b) (mb_init_role mb_b) (mb_init_vc mb_b) (mb_fenced_init mb_b)
         (mb_phase mb_b) (mb_arrived mb_b + pp_threads r * count) (mb_pending_tx mb_b)
         (mb_issued_tmas mb_b) (mb_completed_tmas mb_b)
         (vc_join (mb_phase_vc mb_b) (rs_vc (es_roles st_b r))) (mb_phase_slots mb_b) (mb_completed_vcs mb_b))
      (mk_mbar_record (mb_init_arrivals mb_e) (mb_init_role mb_e) (mb_init_vc mb_e) (mb_fenced_init mb_e)
         (mb_phase mb_e) (mb_arrived mb_e + pp_threads r * count) (mb_pending_tx mb_e)
         (mb_issued_tmas mb_e) (mb_completed_tmas mb_e)
         (vc_join (mb_phase_vc mb_e) (rs_vc (es_roles st_e r))) (mb_phase_slots mb_e) (mb_completed_vcs mb_e))).
    { unfold mbar_sim; cbn.
      split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 |
      split; [exact A5 | split; [exact A6 | split; [exact A7 | split; [lia |
      split; [exact A9 | split; [exact A10 | split; [exact A11 |
      split; [apply vc_sim_join; [exact Hm | exact A12 | exact (esim_vc _ _ _ _ _ _ Hsim r)] |
      split; [exact A13 | exact A14]]]]]]]]]]]]]. }
    pose proof (mbar_maybe_complete_sim _ _ _ _ _ _ m _ _ Hsim Hmb') as Hsim'.
    rewrite A1, A8 in Hsim'.
    split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
  - (* ActMbarTryWait *)
    unfold epoch_step, epoch_step_outcome; rewrite Hwf, Hwf_e; cbn [negb epoch_step_core].
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction.
    2:{ repeat split; intros; try reflexivity; discriminate. }
    pose proof Hmb as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    rewrite (mbar_visible_sim _ _ _ _ _ _ _ _ Hprod_id Hprod_b (esim_vc _ _ _ _ _ _ Hsim r) Hmb), A7.
    destruct (mbar_visible_to (rs_vc (es_roles st_b r)) r mb_b).
    2:{ repeat split; intros; try reflexivity; discriminate. }
    destruct (Bool.eqb (Nat.odd (mb_phase mb_b)) parity).
    + repeat split; intros; try discriminate; reflexivity.
    + destruct (mb_phase mb_b) as [|prev].
      * split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim | intros ? ? _; reflexivity]])].
      * specialize (A14 prev).
        destruct (mb_completed_vcs mb_b prev) as [vb|], (mb_completed_vcs mb_e prev) as [ve|]; try contradiction.
        2:{ repeat split; intros; try reflexivity; discriminate. }
        assert (Hsim' : epi_sim rp phi bump ph
          (upd_role st_b r (set_role_vc (es_roles st_b r) (vc_join (rs_vc (es_roles st_b r)) vb)))
          (upd_role st_e r (set_role_vc (es_roles st_e r) (vc_join (rs_vc (es_roles st_e r)) ve)))).
        { assert (Hown_b : vc_join (rs_vc (es_roles st_b r)) vb r = rs_vc (es_roles st_b r) r).
          { unfold vc_join. pose proof (proj1 (A14 r)). lia. }
          assert (Hown_e : vc_join (rs_vc (es_roles st_e r)) ve r = rs_vc (es_roles st_e r) r).
          { unfold vc_join. pose proof (proj2 (proj2 (proj2 (A14 r)))).
            rewrite (esim_own_vc _ _ _ _ _ _ Hsim r) in *. lia. }
          assert (Hcur : forall r0, rs_vc (if r0 =? r then set_role_vc (es_roles st_b r) (vc_join (rs_vc (es_roles st_b r)) vb)
            else es_roles st_b r0) r0 = rs_vc (es_roles st_b r0) r0)
            by (intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _]; [exact Hown_b | reflexivity]).
          constructor; cbn;
            try exact (esim_n_roles_b _ _ _ _ _ _ Hsim); try exact (esim_n_roles_e _ _ _ _ _ _ Hsim);
            try exact (esim_n_slots_b _ _ _ _ _ _ Hsim); try exact (esim_n_slots_e _ _ _ _ _ _ Hsim);
            try exact (esim_threads_b _ _ _ _ _ _ Hsim); try exact (esim_threads_e _ _ _ _ _ _ Hsim);
            try exact (esim_mono _ _ _ _ _ _ Hsim); try exact (esim_other_id _ _ _ _ _ _ Hsim);
            try exact (esim_mbar_ids _ _ _ _ _ _ Hsim);
      try (f_equal; exact (esim_mbar_ids _ _ _ _ _ _ Hsim)); try exact (esim_bar0 _ _ _ _ _ _ Hsim);
            try exact (esim_epi_bar _ _ _ _ _ _ Hsim);
            try exact (esim_unfenced_b _ _ _ _ _ _ Hsim); try exact (esim_unfenced_e _ _ _ _ _ _ Hsim).
          - intro r0; destruct (Nat.eqb_spec r0 r) as [-> | _];
              [cbn; rewrite Hown_b, Hown_e; exact (esim_own_vc _ _ _ _ _ _ Hsim r) | exact (esim_own_vc _ _ _ _ _ _ Hsim r0)].
          - intros q r0. rewrite Hcur. destruct (Nat.eqb_spec q r) as [-> | _];
              [cbn; unfold vc_join; apply val_ok_max; [exact (Hm r0) | exact (esim_vc _ _ _ _ _ _ Hsim r r0) | exact (A14 r0)]
              | exact (esim_vc _ _ _ _ _ _ Hsim q r0)].
          - intro q; destruct (Nat.eqb_spec q r) as [-> | _]; cbn; exact (esim_role_queues _ _ _ _ _ _ Hsim _).
          - intro q; destruct (Nat.eqb_spec q r) as [-> | _]; cbn; exact (esim_wgmma_ring _ _ _ _ _ _ Hsim _).
          - intros s Hs; destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (R1 & R2 & R3 & R4); repeat split; try assumption.
            clear - R4 Hcur; induction R4; [constructor | constructor; [|exact IHR4]].
            destruct H as (P1 & P2 & P3 & P4); rewrite Hcur; repeat split; assumption.
          - intros c Hc; eapply (epi_slot_inv_vc_monotone rp st_e);
              [reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; reflexivity
              | cbn; destruct (Nat.eqb_spec c r) as [-> | _]; [cbn; unfold vc_join; lia | lia]
              | exact (esim_epi_slot _ _ _ _ _ _ Hsim c Hc)].
          - intro m0; pose proof (esim_mbars _ _ _ _ _ _ Hsim m0) as Hmb0.
            destruct (es_mbars st_b m0) as [mb_b0|], (es_mbars st_e m0) as [mb_e0|]; try exact Hmb0.
            destruct Hmb0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14).
            unfold mbar_sim.
            split; [exact B1 | split; [exact B2 | split; [exact B3 | split; [exact B4 |
            split; [rewrite Hcur; exact B5 | split; [exact B6 | split; [exact B7 | split; [exact B8 |
            split; [exact B9 | split; [exact B10 | split; [exact B11 |
            split; [intro r0; rewrite Hcur; exact (B12 r0) | split; [exact B13 |]]]]]]]]]]]]].
            intro p; specialize (B14 p); destruct (mb_completed_vcs mb_b0 p), (mb_completed_vcs mb_e0 p); try exact B14.
            intro r0; rewrite Hcur; exact (B14 r0). }
        split; [split; [discriminate | discriminate] | split; intros st' Hs; inversion Hs; subst; eexists _, phi, bump; (split; [reflexivity | split; [exact Hsim' | intros ? ? _; reflexivity]])].
Qed.

(** Helper: classifying a ready action of the extended program [p_e] under [prog_sim]. *)
Lemma epi_ready_classify : forall rp phi bump ph st_b st_e p_b p_e a p_e',
  epi_sim rp phi bump ph st_b st_e ->
  prog_sim rp ph p_b p_e ->
  bridge_ready st_e p_e a p_e' ->
  (exists c, c < 2 /\ ph c <= 6 /\
     nth_error (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) (ph c) = Some a /\
     prog_sim rp (fn_upd ph c ((ph c + 1) mod 7)) p_b p_e') \/
  (exists p_b', pp_base_act rp a /\ bridge_ready st_b p_b a p_b' /\ prog_sim rp ph p_b' p_e').
Proof.
  intros rp phi bump ph st_b st_e p_b p_e a p_e' Hsim (Hbase_all & Hother & Hcons) Hrd.
  inversion Hrd; subst.
  - (* ReadyRole *)
    destruct (Nat.ltb_spec r 2) as [Hr | Hr].
    + destruct (Hcons r Hr) as [Hph Hrel].
      destruct (ph r) as [|[|[|[|[|[|[|k]]]]]]] eqn:Eph; try lia; cbn [Nat.eqb] in Hrel.
      * (* ph r = 0: inversion on epi_inserted *)
        inversion Hrel as [Hnil1 Hnil2 | a0 lb0 le0 Hins Hlb Hle | lb0 le0 Hins Hlb Hle].
        -- rewrite <- Hnil2 in H. discriminate.
        -- rewrite <- Hle in H. inversion H; subst a0 le0.
           right. exists (set_prog p_b r lb0).
           assert (Hba : pp_base_act rp a) by (apply (Hbase_all r a); rewrite <- Hlb; left; reflexivity).
           split; [exact Hba | split; [eapply ReadyRole; [symmetry; exact Hlb | exact H0] |]].
           unfold prog_sim; split; [|split].
           ++ intros r0 a1 Hin. unfold set_prog in Hin. destruct (Nat.eqb_spec r0 r) as [-> | _];
                [apply (Hbase_all r a1); rewrite <- Hlb; right; exact Hin | exact (Hbase_all r0 a1 Hin)].
           ++ intros r0 Hr0. unfold set_prog. rewrite ! (proj2 (Nat.eqb_neq r0 r) ltac:(lia)). exact (Hother r0 Hr0).
           ++ intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
              ** split; [lia | rewrite Eph; cbn; unfold set_prog; rewrite !Nat.eqb_refl; exact Hins].
              ** destruct (Hcons c Hc) as [Hpc Hrc]; split; [exact Hpc | unfold set_prog; rewrite !(proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
        -- rewrite <- Hle in H. cbn in H. inversion H; subst a rest.
           left. exists r. split; [lia | split; [lia | split; [rewrite Eph; reflexivity | split; [|split]]]].
           ++ intros r0 a1 Hin; exact (Hbase_all r0 a1 Hin).
           ++ intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (Hother r0 Hr0).
           ++ intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
              ** rewrite fn_upd_eq, Eph; cbn. split; [lia | exists le0; unfold set_prog; rewrite Nat.eqb_refl; split; [reflexivity | exact Hins]].
              ** rewrite fn_upd_neq by exact Hne. destruct (Hcons c Hc) as [Hpc Hrc].
                 split; [exact Hpc | unfold set_prog; rewrite (proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
      * (* ph r = 1: ActFenceProxyAsync *)
        destruct Hrel as [le0 [Hpe Hins]]. rewrite Hpe in H; cbn in H; inversion H; subst a rest.
        left. exists r. split; [lia | split; [lia | split; [rewrite Eph; reflexivity | split; [|split]]]].
        -- intros r0 a1 Hin; exact (Hbase_all r0 a1 Hin).
        -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (Hother r0 Hr0).
        -- intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph; cbn. split; [lia | exists le0; unfold set_prog; rewrite Nat.eqb_refl; split; [reflexivity | exact Hins]].
           ++ rewrite fn_upd_neq by exact Hne; destruct (Hcons c Hc) as [Hpc Hrc];
                split; [exact Hpc | unfold set_prog; rewrite (proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
      * (* ph r = 2: ActBarSync — impossible for ReadyRole since act_role = None *)
        destruct Hrel as [le0 [Hpe _]]. rewrite Hpe in H; cbn in H; inversion H; subst a; discriminate.
      * (* ph r = 3: ActBulkStoreIssue *)
        destruct Hrel as [le0 [Hpe Hins]]. rewrite Hpe in H; cbn in H; inversion H; subst a rest.
        left. exists r. split; [lia | split; [lia | split; [rewrite Eph; reflexivity | split; [|split]]]].
        -- intros r0 a1 Hin; exact (Hbase_all r0 a1 Hin).
        -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (Hother r0 Hr0).
        -- intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph; cbn. split; [lia | exists le0; unfold set_prog; rewrite Nat.eqb_refl; split; [reflexivity | exact Hins]].
           ++ rewrite fn_upd_neq by exact Hne; destruct (Hcons c Hc) as [Hpc Hrc];
                split; [exact Hpc | unfold set_prog; rewrite (proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
      * (* ph r = 4: ActBulkCommit *)
        destruct Hrel as [le0 [Hpe Hins]]. rewrite Hpe in H; cbn in H; inversion H; subst a rest.
        left. exists r. split; [lia | split; [lia | split; [rewrite Eph; reflexivity | split; [|split]]]].
        -- intros r0 a1 Hin; exact (Hbase_all r0 a1 Hin).
        -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (Hother r0 Hr0).
        -- intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph; cbn. split; [lia | exists le0; unfold set_prog; rewrite Nat.eqb_refl; split; [reflexivity | exact Hins]].
           ++ rewrite fn_upd_neq by exact Hne; destruct (Hcons c Hc) as [Hpc Hrc];
                split; [exact Hpc | unfold set_prog; rewrite (proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
      * (* ph r = 5: ActBulkWait *)
        destruct Hrel as [le0 [Hpe Hins]]. rewrite Hpe in H; cbn in H; inversion H; subst a rest.
        left. exists r. split; [lia | split; [lia | split; [rewrite Eph; reflexivity | split; [|split]]]].
        -- intros r0 a1 Hin; exact (Hbase_all r0 a1 Hin).
        -- intros r0 Hr0; unfold set_prog; rewrite (proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (Hother r0 Hr0).
        -- intros c Hc. destruct (Nat.eqb_spec c r) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph; cbn. split; [lia | exists le0; unfold set_prog; rewrite Nat.eqb_refl; split; [reflexivity | exact Hins]].
           ++ rewrite fn_upd_neq by exact Hne; destruct (Hcons c Hc) as [Hpc Hrc];
                split; [exact Hpc | unfold set_prog; rewrite (proj2 (Nat.eqb_neq c r) Hne); exact Hrc].
      * (* ph r = 6: ActBarSync — impossible for ReadyRole *)
        destruct Hrel as [le0 [Hpe _]]. rewrite Hpe in H; cbn in H; inversion H; subst a; discriminate.
    + (* r >= 2: producer or unused role -> pure base action *)
      right. rewrite (Hother r Hr) in H.
      exists (set_prog p_b r rest).
      assert (Hba : pp_base_act rp a) by (apply (Hbase_all r a); rewrite H; left; reflexivity).
      split; [exact Hba | split; [eapply ReadyRole; [exact H | exact H0] |]].
      unfold prog_sim; split; [|split].
      * intros r0 a1 Hin; unfold set_prog in Hin; destruct (Nat.eqb_spec r0 r) as [-> | _];
          [apply (Hbase_all r a1); rewrite H; right; exact Hin | exact (Hbase_all r0 a1 Hin)].
      * intros r0 Hr0; unfold set_prog; destruct (Nat.eqb_spec r0 r) as [-> | _]; [reflexivity | exact (Hother r0 Hr0)].
      * intros c Hc; unfold set_prog; rewrite !(proj2 (Nat.eqb_neq c r) ltac:(lia)); exact (Hcons c Hc).
  - (* ReadyBar *)
    destruct ps as [|r0 ps_rest]; [contradiction|].
    destruct (H0 r0 ltac:(left; reflexivity)) as [rest0 Hr0].
    destruct (Nat.ltb_spec r0 2) as [Hr0_lt | Hr0_ge].
    + destruct (Hcons r0 Hr0_lt) as [Hph0 Hrel0].
      destruct (ph r0) as [|[|[|[|[|[|[|k]]]]]]] eqn:Eph0; try lia; cbn [Nat.eqb] in Hrel0.
      * (* ph r0 = 0: must be base bar 0 [0;1;2] 384 *)
        inversion Hrel0 as [Hnil1 Hnil2 | a0 lb0 le0 Hins Hlb Hle | lb0 le0 Hins Hlb Hle].
        -- rewrite <- Hnil2 in Hr0; discriminate.
        -- rewrite <- Hle in Hr0; inversion Hr0; subst a0 le0.
           assert (Hba : pp_base_act rp (ActBarSync b (r0 :: ps_rest) n))
             by (apply (Hbase_all r0 _); rewrite <- Hlb; left; reflexivity).
           destruct Hba as (Hb0 & Hps_eq & Hn). subst b n.
           assert (Hall : forall r, In r (r0 :: ps_rest) -> exists rest_b, p_b r = ActBarSync 0 (r0 :: ps_rest) 384 :: rest_b /\
             (r < 2 -> ph r = 0 /\ epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp r) r) rest_b (tl (p_e r)))).
           { intros r Hin. destruct (H0 r Hin) as [re Hpe].
             destruct (Nat.ltb_spec r 2) as [Hr2 | Hr2].
             - destruct (Hcons r Hr2) as [Hphr Hrelr].
               destruct (ph r) as [|[|[|[|[|[|[|k']]]]]]] eqn:Ephr; try lia; cbn [Nat.eqb] in Hrelr.
               + inversion Hrelr as [Hn1 Hn2 | a1 lb1 le1 Hi1 Hlb1 Hle1 | lb1 le1 Hi1 Hlb1 Hle1].
                 * rewrite <- Hn2 in Hpe; discriminate.
                 * rewrite <- Hle1 in Hpe; inversion Hpe; subst a1 le1.
                   exists lb1; split; [reflexivity | intros _; split; [reflexivity | exact Hi1]].
                 * rewrite <- Hle1 in Hpe; cbn in Hpe; discriminate.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; discriminate.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; inversion Hpe; unfold pp_epi_bar in *; lia.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; discriminate.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; discriminate.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; discriminate.
               + destruct Hrelr as [le1 [He1 _]]; rewrite He1 in Hpe; cbn in Hpe; inversion Hpe; unfold pp_epi_bar in *; lia.
             - rewrite (Hother r Hr2) in Hpe. exists re; split; [exact Hpe | lia]. }
           right. exists (pass_barrier p_b (r0 :: ps_rest)).
           split; [cbn; auto | split].
           ++ apply ReadyBar; [exact H | intros r Hin; destruct (Hall r Hin) as [rb [Hrb _]]; exists rb; exact Hrb].
           ++ unfold prog_sim; split; [|split].
              ** intros r a1 Hin; unfold pass_barrier in Hin.
                 destruct (nat_in_list r (r0 :: ps_rest)) eqn:Ein; [|exact (Hbase_all r a1 Hin)].
                 apply nat_in_list_true_iff in Ein; destruct (Hall r Ein) as [rb [Hrb _]].
                 rewrite Hrb in Hin; cbn in Hin; apply (Hbase_all r a1); rewrite Hrb; right; exact Hin.
              ** intros r Hr2; unfold pass_barrier; rewrite (Hother r Hr2); reflexivity.
              ** intros c Hc; unfold pass_barrier.
                 destruct (nat_in_list c (r0 :: ps_rest)) eqn:Ein; [|exact (Hcons c Hc)].
                 apply nat_in_list_true_iff in Ein; destruct (Hall c Ein) as [rb [Hrb Hc']].
                 destruct (Hc' Hc) as [Hphc Hic]. rewrite Hrb; cbn. split; [lia | rewrite Hphc; exact Hic].
        -- rewrite <- Hle in Hr0; cbn in Hr0; discriminate.
      * destruct Hrel0 as [le0 [He0 _]]; rewrite He0 in Hr0; cbn in Hr0; discriminate.
      * (* ph r0 = 2: ActBarSync (pp_epi_bar r0) [r0] 128 *)
        destruct Hrel0 as [le0 [He0 Hins0]]. rewrite He0 in Hr0; cbn in Hr0; inversion Hr0; subst b ps_rest n rest0.
        left. exists r0. split; [lia | split; [lia | split; [rewrite Eph0; reflexivity | split; [|split]]]].
        -- intros r a1 Hin; exact (Hbase_all r a1 Hin).
        -- intros r Hr2; unfold pass_barrier; cbn; rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); exact (Hother r Hr2).
        -- intros c Hc. destruct (Nat.eqb_spec c r0) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph0; cbn. split; [lia | exists le0; unfold pass_barrier; cbn; rewrite Nat.eqb_refl, He0; cbn; split; [reflexivity | exact Hins0]].
           ++ rewrite fn_upd_neq by exact Hne; unfold pass_barrier; cbn; rewrite (proj2 (Nat.eqb_neq c r0) Hne); exact (Hcons c Hc).
      * destruct Hrel0 as [le0 [He0 _]]; rewrite He0 in Hr0; cbn in Hr0; discriminate.
      * destruct Hrel0 as [le0 [He0 _]]; rewrite He0 in Hr0; cbn in Hr0; discriminate.
      * destruct Hrel0 as [le0 [He0 _]]; rewrite He0 in Hr0; cbn in Hr0; discriminate.
      * (* ph r0 = 6: ActBarSync (pp_epi_bar r0) [r0] 128 -> returns to ph = 0 *)
        destruct Hrel0 as [le0 [He0 Hins0]]. rewrite He0 in Hr0; cbn in Hr0; inversion Hr0; subst b ps_rest n rest0.
        left. exists r0. split; [lia | split; [lia | split; [rewrite Eph0; reflexivity | split; [|split]]]].
        -- intros r a1 Hin; exact (Hbase_all r a1 Hin).
        -- intros r Hr2; unfold pass_barrier; cbn; rewrite (proj2 (Nat.eqb_neq r r0) ltac:(lia)); exact (Hother r Hr2).
        -- intros c Hc. destruct (Nat.eqb_spec c r0) as [-> | Hne].
           ++ rewrite fn_upd_eq, Eph0; cbn. split; [lia | unfold pass_barrier; cbn; rewrite Nat.eqb_refl, He0; cbn; exact Hins0].
           ++ rewrite fn_upd_neq by exact Hne; unfold pass_barrier; cbn; rewrite (proj2 (Nat.eqb_neq c r0) Hne); exact (Hcons c Hc).
    + (* r0 >= 2 -> base bar 0 [0;1;2] 384 *)
      rewrite (Hother r0 Hr0_ge) in Hr0.
      assert (Hba : pp_base_act rp (ActBarSync b (r0 :: ps_rest) n))
        by (apply (Hbase_all r0 _); rewrite Hr0; left; reflexivity).
      destruct Hba as (Hb0 & Hps_eq & Hn). exfalso; inversion Hps_eq; lia.
  - (* ReadyCluster: impossible in both base and epi *)
    destruct ps as [|r0 ps_rest]; [contradiction|].
    destruct (H0 r0 ltac:(left; reflexivity)) as [rest0 Hr0].
    destruct (Nat.ltb_spec r0 2) as [Hr0_lt | Hr0_ge].
    + destruct (Hcons r0 Hr0_lt) as [Hph0 Hrel0].
      destruct (ph r0) as [|[|[|[|[|[|[|k]]]]]]] eqn:Eph0; try lia; cbn [Nat.eqb] in Hrel0;
        try (destruct Hrel0 as [le0 [He0 _]]; rewrite He0 in Hr0; cbn in Hr0; discriminate).
      inversion Hrel0 as [Hn1 Hn2 | a0 lb0 le0 Hi Hlb Hle | lb0 le0 Hi Hlb Hle];
        [rewrite <- Hn2 in Hr0; discriminate
        | rewrite <- Hle in Hr0; inversion Hr0; subst a0;
          exfalso; apply (Hbase_all r0 (ActClusterSync (r0 :: ps_rest) n)); rewrite <- Hlb; left; reflexivity
        | rewrite <- Hle in Hr0; cbn in Hr0; discriminate].
    + rewrite (Hother r0 Hr0_ge) in Hr0.
      exfalso; apply (Hbase_all r0 (ActClusterSync (r0 :: ps_rest) n)); rewrite Hr0; left; reflexivity.
  - (* ReadyTma *)
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    rewrite H in Hmb. destruct (es_mbars st_b m) as [mb_b|] eqn:Emb; [|contradiction].
    destruct Hmb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & A11 & _).
    right. exists p_b. split; [cbn; exact I | split; [eapply ReadyTma; [exact Emb | lia] |]].
    split; [exact Hbase_all | split; [exact Hother | exact Hcons]].
Qed.

(** Every reachable schedule of [pp_epi_progs rp P] simulates a reachable schedule of [pp_progs rp P]. *)
Lemma epi_sched_sim : forall rp P acts st_e p_e,
  pp_ring_wf rp -> pp_program_ok rp P ->
  bridge_sched (pp_epi_st0 rp) (pp_epi_progs rp P) acts st_e p_e ->
  exists acts_b st_b p_b phi bump ph,
    bridge_sched (pp_st0 rp) (pp_progs rp P) acts_b st_b p_b /\
    epi_sim rp phi bump ph st_b st_e /\
    prog_sim rp ph p_b p_e.
Proof.
  intros rp P acts st_e p_e Hwf Hpok Hsched.
  assert (Hgen : forall st0_e p0_e acts0 st1_e p1_e,
    bridge_sched st0_e p0_e acts0 st1_e p1_e ->
    forall acts_b st0_b p0_b phi bump ph,
      bridge_sched (pp_st0 rp) (pp_progs rp P) acts_b st0_b p0_b ->
      epi_sim rp phi bump ph st0_b st0_e ->
      prog_sim rp ph p0_b p0_e ->
      exists acts_b' st1_b p1_b phi' bump' ph',
        bridge_sched (pp_st0 rp) (pp_progs rp P) acts_b' st1_b p1_b /\
        epi_sim rp phi' bump' ph' st1_b st1_e /\
        prog_sim rp ph' p1_b p1_e).
  { intros st0_e p0_e acts0 st1_e p1_e Hs.
    induction Hs; intros acts_b st0_b p0_b phi bump ph Hbs Hsim Hps.
    - exists acts_b, st0_b, p0_b, phi, bump, ph; auto.
    - destruct (epi_ready_classify _ _ _ _ _ _ _ _ _ _ Hsim Hps H)
        as [[c [Hc [Hphc [Hnth Hps']]]] | [p1_b [Hba [Hrd_b Hps']]]].
      + destruct (epi_step_preserves_sim _ _ _ _ _ _ c a Hsim Hc Hphc Hnth)
          as [st1_e' [bump' [Hstep' [_ [Hsim' _]]]]].
        rewrite H0 in Hstep'; inversion Hstep'; subst st1_e'.
        exact (IHHs acts_b st0_b p0_b phi bump' (fn_upd ph c ((ph c + 1) mod 7)) Hbs Hsim' Hps').
      + destruct (base_step_sim _ _ _ _ _ _ a Hsim Hba) as [_ [Hsim_e _]].
        destruct (Hsim_e st1 H0) as [st1_b [phi' [bump' [Hstep_b [Hsim' _]]]]].
        assert (Hbs' : bridge_sched (pp_st0 rp) (pp_progs rp P) (acts_b ++ [a]) st1_b p1_b).
        { clear - Hbs Hrd_b Hstep_b. induction Hbs; cbn.
          - econstructor; [exact Hrd_b | exact Hstep_b | constructor].
          - econstructor; [exact H | exact H0 | exact (IHHbs Hrd_b Hstep_b)]. }
        exact (IHHs (acts_b ++ [a]) st1_b p1_b phi' bump' ph Hbs' Hsim' Hps'). }
  exact (Hgen _ _ _ _ _ Hsched [] (pp_st0 rp) (pp_progs rp P) (fun _ n => n) (fun _ => 0) (fun _ => 0)
           (SchedNil _ _) (epi_sim_init rp) (prog_sim_init rp P Hwf Hpok)).
Qed.

(** Race-freedom ([bridge_safe]) for the extended ping-pong kernel with [stmatrix] + TMA-store epilogue. *)
Theorem pp_epi_program_safe : forall rp P,
  pp_ring_wf rp -> pp_program_ok rp P ->
  bridge_safe (pp_epi_st0 rp) (pp_epi_progs rp P).
Proof.
  intros rp P Hwf Hpok acts st_e p_e a p_e' Hsched Hrd.
  pose proof (pp_program_safe rp P Hwf Hpok) as Hbase_safe.
  destruct (epi_sched_sim rp P acts st_e p_e Hwf Hpok Hsched)
    as (acts_b & st_b & p_b & phi & bump & ph & Hbs & Hsim & Hps).
  destruct (epi_ready_classify _ _ _ _ _ _ _ _ _ _ Hsim Hps Hrd)
    as [[c [Hc [Hphc [Hnth _]]]] | [p_b' [Hba [Hrd_b _]]]].
  - destruct (epi_step_preserves_sim _ _ _ _ _ _ c a Hsim Hc Hphc Hnth)
      as [st' [bump' [_ [Hout _]]]].
    rewrite Hout. discriminate.
  - destruct (base_step_sim _ _ _ _ _ _ a Hsim Hba) as [Herr _].
    intro Hbad. apply (Hbase_safe acts_b st_b p_b a p_b' Hbs Hrd_b).
    apply Herr; exact Hbad.
Qed.


(** ** 6. Phased Completeness ([thread_phased]) and Main Companion Theorem *)

Lemma fact_eqb_refl : forall f, fact_eqb f f = true.
Proof. intros [r | r | m]; cbn; apply Nat.eqb_refl. Qed.

Lemma fact_eqb_eq : forall a b, fact_eqb a b = true <-> a = b.
Proof.
  intros [x|x|x] [y|y|y]; cbn; split; intro H; try discriminate;
    try (apply Nat.eqb_eq in H; subst; reflexivity);
    inversion H; apply Nat.eqb_refl.
Qed.

Lemma fact_eqb_neq : forall a b, fact_eqb a b = false <-> a <> b.
Proof.
  intros a b; split; intros H.
  - intro Heq; subst; rewrite fact_eqb_refl in H; discriminate.
  - destruct (fact_eqb a b) eqn:E; [apply fact_eqb_eq in E; contradiction | reflexivity].
Qed.

Definition know_nodup (k : know) : Prop := NoDup (map fst k).

Lemma count_of_not_in : forall k f, ~ In f (map fst k) -> count_of k f = 0.
Proof.
  induction k as [|[g x] rest IH]; intros f Hnin; [reflexivity|].
  cbn in Hnin. unfold count_of; cbn [find fst].
  destruct (fact_eqb g f) eqn:E.
  - apply fact_eqb_eq in E; exfalso; apply Hnin; left; exact E.
  - apply IH; intro Hin; apply Hnin; right; exact Hin.
Qed.

Lemma learn_in_fst : forall f n k g,
  In g (map fst (learn f n k)) <-> g = f \/ In g (map fst k).
Proof.
  intros f n k g. induction k as [|[h x] rest IH]; cbn.
  - split; intros [H | H]; try contradiction; left; congruence.
  - destruct (fact_eqb h f) eqn:E; cbn.
    + apply fact_eqb_eq in E; subst h; split; intros [H | H]; try (left; congruence); try (right; right; exact H);
        destruct H as [H | H]; [left; congruence | right; exact H].
    + rewrite IH; tauto.
Qed.

Lemma learn_nodup : forall f n k, know_nodup k -> know_nodup (learn f n k).
Proof.
  intros f n k Hnd. induction k as [|[h x] rest IH]; unfold know_nodup in *; cbn in *.
  - constructor; [intro H; destruct H | constructor].
  - inversion Hnd; subst. destruct (fact_eqb h f) eqn:E; cbn.
    + constructor; assumption.
    + constructor; [|apply IH; exact H2].
      rewrite learn_in_fst. intros [Heq | Hin]; [subst h; rewrite fact_eqb_refl in E; discriminate | contradiction].
Qed.

Lemma count_of_learn_same : forall f n k,
  know_nodup k -> count_of (learn f n k) f = Nat.max (count_of k f) n.
Proof.
  intros f n k Hnd. induction k as [|[h x] rest IH]; unfold know_nodup in *.
  - unfold count_of; cbn. rewrite fact_eqb_refl; cbn; lia.
  - cbn in Hnd; inversion Hnd; subst.
    cbn [learn]. destruct (fact_eqb h f) eqn:E.
    + unfold count_of; cbn [find fst snd]. rewrite E; cbn; reflexivity.
    + unfold count_of; cbn [find fst snd]. rewrite E. apply IH; exact H2.
Qed.

Lemma count_of_learn_other : forall f g n k,
  fact_eqb f g = false -> count_of (learn f n k) g = count_of k g.
Proof.
  intros f g n k Hne. induction k as [|[h x] rest IH].
  - unfold count_of; cbn [learn find fst snd]. rewrite Hne; reflexivity.
  - cbn [learn]. destruct (fact_eqb h f) eqn:E.
    + apply fact_eqb_eq in E; subst h. unfold count_of; cbn [find fst snd].
      rewrite Hne; reflexivity.
    + unfold count_of; cbn [find fst snd]. destruct (fact_eqb h g); [reflexivity | exact IH].
Qed.

Lemma know_join_nodup : forall a b, know_nodup b -> know_nodup (know_join a b).
Proof.
  induction a as [|[g x] rest IH]; intros b Hnd; [exact Hnd|].
  cbn [know_join fold_left fst snd]. apply IH; apply learn_nodup; exact Hnd.
Qed.

Lemma count_of_know_join : forall a b f,
  know_nodup a -> know_nodup b ->
  count_of (know_join a b) f = Nat.max (count_of a f) (count_of b f).
Proof.
  induction a as [|[g x] rest IH]; intros b f Hnda Hndb.
  - cbn [know_join fold_left]. unfold count_of at 2; cbn; lia.
  - unfold know_nodup in Hnda; cbn in Hnda; inversion Hnda; subst.
    cbn [know_join fold_left fst snd].
    rewrite IH by (try exact H2; apply learn_nodup; exact Hndb).
    destruct (fact_eqb g f) eqn:E.
    + apply fact_eqb_eq in E; subst g.
      rewrite count_of_learn_same by exact Hndb.
      rewrite (count_of_not_in rest f H1).
      unfold count_of at 2; cbn [find fst snd]. rewrite fact_eqb_refl; cbn; lia.
    + rewrite count_of_learn_other by exact E.
      unfold count_of at 3; cbn [find fst snd]. rewrite E; reflexivity.
Qed.

Lemma role_gives_nodup : forall st ks r,
  know_nodup (kn_lead ks r) -> know_nodup (role_gives st ks r).
Proof.
  intros st ks r Hnd. unfold role_gives. repeat apply learn_nodup; exact Hnd.
Qed.

Definition know_le (phi : role_id -> nat -> nat) (cur : role_id -> nat) (kb ke : know) : Prop :=
  (forall m, count_of ke (FPhase m) = count_of kb (FPhase m)) /\
  (forall r, 2 <= r -> count_of ke (FFence r) = count_of kb (FFence r)) /\
  (forall r, count_of kb (FAcc r) <= cur r /\ phi r (count_of kb (FAcc r)) <= count_of ke (FAcc r)).

Lemma know_le_nil : forall phi cur,
  (forall r, phi r 0 = 0) -> know_le phi cur [] [].
Proof.
  intros phi cur Hz. unfold know_le; split; [|split]; intros; try reflexivity.
  cbn; rewrite Hz; lia.
Qed.

Lemma know_le_step : forall phi phi' cur cur' kb ke,
  (forall r n, n <= cur r -> phi' r n = phi r n) ->
  (forall r, cur r <= cur' r) ->
  know_le phi cur kb ke -> know_le phi' cur' kb ke.
Proof.
  intros phi phi' cur cur' kb ke Hphi Hcur (Hph & Hfen & Hacc).
  unfold know_le; split; [exact Hph | split; [exact Hfen |]].
  intro r; destruct (Hacc r) as [Hle1 Hle2].
  rewrite (Hphi r _ Hle1). specialize (Hcur r); split; lia.
Qed.

Lemma know_le_join : forall phi cur ab ae bb be,
  (forall r, strict_mono (phi r)) ->
  know_nodup ab -> know_nodup ae -> know_nodup bb -> know_nodup be ->
  know_le phi cur ab ae -> know_le phi cur bb be ->
  know_le phi cur (know_join ab bb) (know_join ae be).
Proof.
  intros phi cur ab ae bb be Hm Hna1 Hna2 Hnb1 Hnb2 (A1 & A2 & A3) (B1 & B2 & B3).
  unfold know_le; split; [|split].
  - intro m. rewrite !count_of_know_join by assumption. rewrite A1, B1; reflexivity.
  - intros r Hr. rewrite !count_of_know_join by assumption. rewrite A2, B2 by exact Hr; reflexivity.
  - intro r. rewrite !count_of_know_join by assumption.
    destruct (A3 r) as [A31 A32], (B3 r) as [B31 B32].
    split; [lia |].
    destruct (Nat.le_ge_cases (count_of ab (FAcc r)) (count_of bb (FAcc r))) as [Hle | Hle].
    + rewrite (Nat.max_r _ _ Hle); lia.
    + rewrite (Nat.max_l _ _ Hle); lia.
Qed.

Lemma know_le_learn_phase : forall phi cur m n kb ke,
  know_nodup kb -> know_nodup ke ->
  know_le phi cur kb ke ->
  know_le phi cur (learn (FPhase m) n kb) (learn (FPhase m) n ke).
Proof.
  intros phi cur m n kb ke Hnb Hne (H1 & H2 & H3).
  unfold know_le; split; [|split].
  - intro m0. destruct (Nat.eqb_spec m0 m) as [-> | Hneq].
    + rewrite !count_of_learn_same by assumption. rewrite H1; reflexivity.
    + rewrite !count_of_learn_other by (cbn; apply Nat.eqb_neq; congruence). exact (H1 m0).
  - intros r Hr. rewrite !count_of_learn_other by reflexivity. exact (H2 r Hr).
  - intro r. rewrite !count_of_learn_other by reflexivity. exact (H3 r).
Qed.

Lemma know_le_role_gives : forall rp phi bump ph st_b st_e ks_b ks_e r,
  epi_sim rp phi bump ph st_b st_e ->
  know_nodup (kn_lead ks_b r) -> know_nodup (kn_lead ks_e r) ->
  (2 <= r -> kn_fence ks_e r = kn_fence ks_b r) ->
  know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_lead ks_b r) (kn_lead ks_e r) ->
  know_le phi (fun q => rs_vc (es_roles st_b q) q) (role_gives st_b ks_b r) (role_gives st_e ks_e r).
Proof.
  intros rp phi bump ph st_b st_e ks_b ks_e r Hsim Hnb Hne Hfen (H1 & H2 & H3).
  unfold role_gives, know_le; split; [|split].
  - intro m. repeat (rewrite count_of_learn_other; [|reflexivity]). exact (H1 m).
  - intros q Hq.
    rewrite (count_of_learn_other (FAcc r) (FFence q)) by reflexivity.
    rewrite (count_of_learn_other (FAcc r) (FFence q)) by reflexivity.
    destruct (Nat.eqb_spec q r) as [-> | Hneq].
    + rewrite !count_of_learn_same by assumption. rewrite H2, Hfen by exact Hq; reflexivity.
    + rewrite !count_of_learn_other by (cbn; apply Nat.eqb_neq; congruence). exact (H2 q Hq).
  - intro q. destruct (Nat.eqb_spec q r) as [-> | Hneq].
    + rewrite !count_of_learn_same by (apply learn_nodup; assumption).
      repeat (rewrite count_of_learn_other; [|reflexivity]).
      destruct (H3 r) as [H31 H32].
      unfold own_epoch. rewrite (esim_own_vc _ _ _ _ _ _ Hsim r).
      split; [lia |].
      destruct (Nat.le_ge_cases (count_of (kn_lead ks_b r) (FAcc r)) (rs_vc (es_roles st_b r) r)) as [Hle | Hle].
      * rewrite (Nat.max_r _ _ Hle); lia.
      * rewrite (Nat.max_l _ _ Hle); lia.
    + repeat (rewrite count_of_learn_other; [|cbn; try reflexivity; apply Nat.eqb_neq; congruence]).
      exact (H3 q).
Qed.

Lemma fold_left_preserves : forall {A B} (P : A -> Prop) (f : A -> B -> A) (l : list B) (a : A),
  (forall acc x, In x l -> P acc -> P (f acc x)) ->
  P a -> P (fold_left f l a).
Proof.
  intros A B P f l. induction l as [|x xs IH]; intros a Hf Ha; [exact Ha|].
  cbn [fold_left]. apply IH; [intros acc y Hy; apply Hf; right; exact Hy | apply Hf; [left; reflexivity | exact Ha]].
Qed.

Lemma base_step_own_vc_mono : forall rp st1 st2 a r,
  pp_base_act rp a -> epoch_step st1 a = Some st2 ->
  rs_vc (es_roles st1 r) r <= rs_vc (es_roles st2 r) r.
Proof.
  intros rp st1 st2 a r Hba Hstep.
  destruct (act_wf st1 a) eqn:Hwf; [|unfold epoch_step in Hstep; rewrite Hwf in Hstep; discriminate].
  rewrite epoch_step_unfold_wf in Hstep by exact Hwf.
  assert (Hmmc_r : forall st0 m0 mb0,
    rs_vc (es_roles st0 r) r <= rs_vc (es_roles (mbar_maybe_complete st0 m0 mb0) r) r).
  { intros st0 m0 mb0. unfold mbar_maybe_complete.
    destruct ((mb_arrived mb0 =? mb_init_arrivals mb0) && (mb_pending_tx mb0 =? 0) && (mb_completed_tmas mb0 =? mb_issued_tmas mb0)); [|cbn; lia].
    apply (fold_left_preserves (fun acc => rs_vc (es_roles st0 r) r <= rs_vc (es_roles acc r) r)).
    - intros acc s _ Hacc. destruct (sl_owner (es_slots acc s)); try exact Hacc.
      destruct ((_ =? m0) && (_ =? mb_phase mb0)); exact Hacc.
    - unfold upd_mbar, upd_role, set_role_vc; cbn [es_roles rs_vc].
      destruct (Nat.eqb_spec r (role_env st0)) as [-> | _]; [cbn [rs_vc]; rewrite vc_set_same; lia | lia]. }
  assert (Hfold_r : forall f ss st0,
    es_roles (fold_left (fun st' s => upd_slot st' s (f st' s)) ss st0) = es_roles st0).
  { intros f ss; induction ss as [|s ss IH]; intros st0; [reflexivity | cbn [fold_left]; rewrite IH; reflexivity]. }
  destruct a; cbn in Hba; try contradiction; cbn [epoch_step_core] in Hstep.
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; subst; lia].
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; subst; cbn; destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; lia | lia]].
  - destruct Hba as (Hb0 & Hps & Hth); subst.
    destruct (bar_ok st1 0 [0; 1; 2] 384); [|discriminate].
    inversion Hstep; subst.
    assert (Hbar_vc : forall q,
      es_roles (bar_sync_apply (bar_bind st1 0 [0; 1; 2] 384) [0; 1; 2]) q =
      if q <? 3 then set_role_vc (es_roles st1 q)
        (vc_join (vc_join (vc_join vc_empty (vc_inc 0 (rs_vc (es_roles st1 0))))
                          (vc_inc 1 (rs_vc (es_roles st1 1))))
                 (vc_inc 2 (rs_vc (es_roles st1 2))))
      else es_roles st1 q).
    { intro q; unfold bar_sync_apply, bar_bind; destruct (es_bars st1 0); cbn;
        destruct q as [|[|[|q']]]; cbn; unfold set_role_vc;
        try (destruct (es_roles st1 0); reflexivity);
        try (destruct (es_roles st1 1); reflexivity);
        try (destruct (es_roles st1 2); reflexivity); reflexivity. }
    rewrite Hbar_vc; destruct r as [|[|[|r']]]; cbn [Nat.ltb Nat.leb rs_vc set_role_vc];
      unfold vc_join, vc_empty, vc_inc, vc_set; cbn [Nat.eqb]; lia.
  - inversion Hstep; subst; cbn; destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; lia | lia].
  - destruct (forallb _ _ && forallb _ _); [|discriminate].
    inversion Hstep; subst. rewrite Hfold_r; cbn; destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; lia | lia].
  - inversion Hstep; subst; cbn; destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; lia | lia].
  - inversion Hstep; subst. rewrite Hfold_r; cbn.
    destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; rewrite vc_inc_same; lia | lia].
  - destruct (_ =? 0); [discriminate|]. destruct (es_mbars st1 m); [discriminate|]. inversion Hstep; subst; cbn.
    destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; rewrite vc_inc_same; lia | lia].
  - inversion Hstep; subst; cbn; lia.
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst; apply Hmmc_r.
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst. rewrite Hfold_r; cbn; lia.
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mb_pending_tx mb); [discriminate|].
    destruct (mb_completed_tmas mb <? mb_issued_tmas mb); [|discriminate].
    inversion Hstep; subst; apply Hmmc_r.
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst; apply Hmmc_r.
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mbar_visible_to _ _ _); [|discriminate].
    destruct (Bool.eqb _ _); [discriminate|].
    destruct (mb_phase mb) as [|prev]; [inversion Hstep; subst; lia|].
    destruct (mb_completed_vcs mb prev); [|discriminate].
    inversion Hstep; subst; cbn.
    destruct (Nat.eqb_spec r r0) as [-> | _]; [cbn; unfold vc_join; lia | lia].
Qed.

Lemma base_step_preserves_epi_slot : forall rp st1 st2 a c,
  pp_base_act rp a -> c < 2 ->
  (forall q, Forall (fun g => Forall (fun s => s < ppr_n_slots rp) (wg_smem_slots g)) (rs_wgmma_queue (es_roles st1 q))) ->
  (forall m mb, es_mbars st1 m = Some mb -> Forall (fun s => s < ppr_n_slots rp) (mb_phase_slots mb)) ->
  epoch_step st1 a = Some st2 ->
  es_slots st2 (pp_epi_slot rp c) = es_slots st1 (pp_epi_slot rp c).
Proof.
  intros rp st1 st2 a c Hba Hc Hwg Hmb_slots Hstep.
  destruct (act_wf st1 a) eqn:Hwf; [|unfold epoch_step in Hstep; rewrite Hwf in Hstep; discriminate].
  rewrite epoch_step_unfold_wf in Hstep by exact Hwf.
  assert (Hfold_other : forall f ss st0,
    Forall (fun s => s < ppr_n_slots rp) ss ->
    es_slots (fold_left (fun st' s => upd_slot st' s (f st' s)) ss st0) (pp_epi_slot rp c) =
    es_slots st0 (pp_epi_slot rp c)).
  { intros f ss st0 Hss. revert st0. induction Hss; intros st0; [reflexivity|].
    cbn [fold_left]. rewrite IHHss; cbn.
    rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) x) ltac:(unfold pp_epi_slot; lia)); reflexivity. }
  assert (Hmmc : forall st0 m mb,
    Forall (fun s => s < ppr_n_slots rp) (mb_phase_slots mb) ->
    es_slots (mbar_maybe_complete st0 m mb) (pp_epi_slot rp c) = es_slots st0 (pp_epi_slot rp c)).
  { intros st0 m mb Hms. unfold mbar_maybe_complete.
    destruct ((mb_arrived mb =? mb_init_arrivals mb) && (mb_pending_tx mb =? 0) && (mb_completed_tmas mb =? mb_issued_tmas mb)); [|reflexivity].
    apply (fold_left_preserves (fun acc => es_slots acc (pp_epi_slot rp c) = es_slots st0 (pp_epi_slot rp c))).
    - intros acc s Hs Hacc. rewrite Forall_forall in Hms; specialize (Hms s Hs).
      destruct (sl_owner (es_slots acc s)); try exact Hacc.
      destruct ((_ =? m) && (_ =? mb_phase mb)); [cbn; rewrite (proj2 (Nat.eqb_neq (pp_epi_slot rp c) s) ltac:(unfold pp_epi_slot; lia)); exact Hacc | exact Hacc].
    - reflexivity. }
  destruct a; cbn in Hba; try contradiction; cbn [epoch_step_core] in Hstep.
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; reflexivity].
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; reflexivity].
  - destruct Hba as (Hb0 & Hps & Hth); subst.
    destruct (bar_ok st1 0 [0; 1; 2] 384); [|discriminate]. inversion Hstep; subst.
    unfold bar_sync_apply, bar_bind; destruct (es_bars st1 0); reflexivity.
  - inversion Hstep; reflexivity.
  - destruct Hba as [_ Hss]. destruct (forallb _ _ && forallb _ _); [|discriminate].
    inversion Hstep; subst. rewrite Hfold_other; [reflexivity | exact Hss].
  - inversion Hstep; reflexivity.
  - inversion Hstep; subst. rewrite Hfold_other; [reflexivity|].
    apply Forall_forall. intros s Hs. apply in_concat in Hs as [l [Hl Hs]].
    apply in_map_iff in Hl as [g [<- Hg]].
    assert (Hg' : In g (rs_wgmma_queue (es_roles st1 r)))
      by (rewrite <- (firstn_skipn (length (rs_wgmma_queue (es_roles st1 r)) - keep) (rs_wgmma_queue (es_roles st1 r)));
          apply in_or_app; left; exact Hg).
    specialize (Hwg r). rewrite Forall_forall in Hwg. specialize (Hwg g Hg').
    rewrite Forall_forall in Hwg; exact (Hwg s Hs).
  - destruct (_ =? 0); [discriminate|]. destruct (es_mbars st1 m); [discriminate|]. inversion Hstep; reflexivity.
  - inversion Hstep; reflexivity.
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst. apply Hmmc; cbn. exact (Hmb_slots m mb Emb).
  - destruct Hba as [_ Hss]. destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst. rewrite Hfold_other; [reflexivity | exact Hss].
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (mb_pending_tx mb); [discriminate|].
    destruct (mb_completed_tmas mb <? mb_issued_tmas mb); [|discriminate].
    inversion Hstep; subst. apply Hmmc; cbn. exact (Hmb_slots m mb Emb).
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst. apply Hmmc; cbn. exact (Hmb_slots m mb Emb).
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mbar_visible_to _ _ _); [|discriminate].
    destruct (Bool.eqb _ _); [discriminate|].
    destruct (mb_phase mb) as [|prev]; [inversion Hstep; reflexivity|].
    destruct (mb_completed_vcs mb prev); [|discriminate]. inversion Hstep; reflexivity.
Qed.

(** Invariant: all [mb_phase_slots] stay inside the base ring [< ppr_n_slots rp]. *)
Definition mb_slots_in_ring (rp : pp_ring_params) (st : epoch_state) : Prop :=
  forall m mb, es_mbars st m = Some mb -> Forall (fun s => s < ppr_n_slots rp) (mb_phase_slots mb).

Lemma mb_slots_in_ring_base_step : forall rp st1 st2 a,
  pp_base_act rp a -> mb_slots_in_ring rp st1 -> epoch_step st1 a = Some st2 ->
  mb_slots_in_ring rp st2.
Proof.
  intros rp st1 st2 a Hba Hmr Hstep.
  destruct (act_wf st1 a) eqn:Hwf; [|unfold epoch_step in Hstep; rewrite Hwf in Hstep; discriminate].
  rewrite epoch_step_unfold_wf in Hstep by exact Hwf.
  assert (Hmmc : forall st0 m0 mb0,
    mb_slots_in_ring rp st0 ->
    Forall (fun s => s < ppr_n_slots rp) (mb_phase_slots mb0) ->
    mb_slots_in_ring rp (mbar_maybe_complete st0 m0 mb0)).
  { intros st0 m0 mb0 H0 Hms. unfold mbar_maybe_complete.
    destruct ((mb_arrived mb0 =? mb_init_arrivals mb0) && (mb_pending_tx mb0 =? 0) && (mb_completed_tmas mb0 =? mb_issued_tmas mb0)).
    - apply (fold_left_preserves (mb_slots_in_ring rp)).
      + intros acc s _ Hacc. destruct (sl_owner (es_slots acc s)); try exact Hacc.
        destruct ((_ =? m0) && (_ =? mb_phase mb0)); exact Hacc.
      + intros m mb Emb; cbn [es_mbars upd_mbar upd_role] in Emb.
        destruct (Nat.eqb_spec m m0) as [-> | _]; [inversion Emb; constructor | exact (H0 m mb Emb)].
    - intros m mb Emb; cbn [es_mbars upd_mbar] in Emb.
      destruct (Nat.eqb_spec m m0) as [-> | _]; [inversion Emb; subst; exact Hms | exact (H0 m mb Emb)]. }
  assert (Hfold_mb : forall f ss st0,
    mb_slots_in_ring rp st0 ->
    mb_slots_in_ring rp (fold_left (fun st' s => upd_slot st' s (f st' s)) ss st0)).
  { intros f ss st0 H0. revert st0 H0. induction ss as [|s ss IH]; intros st0 H0; [exact H0|].
    cbn [fold_left]. apply IH; exact H0. }
  destruct a; cbn in Hba; try contradiction; cbn [epoch_step_core] in Hstep.
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; subst; exact Hmr].
  - destruct (reg_in_flight _ _); [discriminate | inversion Hstep; subst; exact Hmr].
  - destruct Hba as (? & ? & ?); subst. destruct (bar_ok _ _ _ _); [|discriminate]. inversion Hstep; subst.
    intros m mb Emb; unfold bar_sync_apply, bar_bind in Emb; destruct (es_bars st1 0); exact (Hmr m mb Emb).
  - inversion Hstep; subst; exact Hmr.
  - destruct (forallb _ _ && forallb _ _); [|discriminate]. inversion Hstep; subst. apply Hfold_mb; exact Hmr.
  - inversion Hstep; subst; exact Hmr.
  - inversion Hstep; subst. apply Hfold_mb; exact Hmr.
  - destruct (_ =? 0); [discriminate|]. destruct (es_mbars st1 m); [discriminate|]. inversion Hstep; subst.
    intros m0 mb0 Emb; cbn in Emb; destruct (Nat.eqb_spec m0 m); [inversion Emb; constructor | exact (Hmr m0 mb0 Emb)].
  - inversion Hstep; subst. intros m0 mb0 Emb; cbn in Emb.
    destruct (es_mbars st1 m0) as [mb1|] eqn:E1; [|discriminate].
    destruct (mb_init_role mb1 =? _); inversion Emb; subst; [exact (Hmr m0 mb1 E1) | exact (Hmr m0 mb0 E1)].
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate]. inversion Hstep; subst.
    apply Hmmc; [exact Hmr | exact (Hmr m mb Emb)].
  - destruct Hba as [_ Hss]. destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (mbar_visible_to _ _ _ && _); [|discriminate]. inversion Hstep; subst.
    apply Hfold_mb. intros m0 mb0 Emb0; cbn in Emb0.
    destruct (Nat.eqb_spec m0 m) as [-> | _]; [|exact (Hmr m0 mb0 Emb0)].
    inversion Emb0; subst; cbn.
    assert (Hnu : forall xs ys, Forall (fun x => x < ppr_n_slots rp) xs ->
      Forall (fun x => x < ppr_n_slots rp) ys ->
      Forall (fun x => x < ppr_n_slots rp) (nat_list_union xs ys)).
    { intros xs ys Hxs Hys. induction Hxs; cbn [nat_list_union]; [exact Hys|].
      unfold nat_list_add; destruct (nat_in_list x _); [exact IHHxs | constructor; assumption]. }
    exact (Hnu _ _ (Hmr m mb Emb) Hss).
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (mb_pending_tx mb); [discriminate|].
    destruct (mb_completed_tmas mb <? mb_issued_tmas mb); [|discriminate].
    inversion Hstep; subst. apply Hmmc; [exact Hmr | exact (Hmr m mb Emb)].
  - destruct (es_mbars st1 m) as [mb|] eqn:Emb; [|discriminate].
    destruct (negb _ && mbar_visible_to _ _ _ && _); [|discriminate].
    inversion Hstep; subst. apply Hmmc; [exact Hmr | exact (Hmr m mb Emb)].
  - destruct (es_mbars st1 m) as [mb|]; [|discriminate].
    destruct (mbar_visible_to _ _ _); [|discriminate].
    destruct (Bool.eqb _ _); [discriminate|].
    destruct (mb_phase mb) as [|prev]; [inversion Hstep; subst; exact Hmr|].
    destruct (mb_completed_vcs mb prev); [|discriminate]. inversion Hstep; subst; exact Hmr.
Qed.

(** Simulation invariant on [kstate] linking base and epilogue-extended phased runs. *)
Record kstate_sim (rp : pp_ring_params) (phi : role_id -> nat -> nat)
    (st_b st_e : epoch_state) (ks_b ks_e : kstate) : Prop := {
  ksim_nodup_all_b : forall r, know_nodup (kn_all ks_b r);
  ksim_nodup_all_e : forall r, know_nodup (kn_all ks_e r);
  ksim_nodup_lead_b : forall r, know_nodup (kn_lead ks_b r);
  ksim_nodup_lead_e : forall r, know_nodup (kn_lead ks_e r);
  ksim_nodup_now_b : forall m, know_nodup (kn_now ks_b m);
  ksim_nodup_now_e : forall m, know_nodup (kn_now ks_e m);
  ksim_nodup_done_b : forall m, know_nodup (kn_done ks_b m);
  ksim_nodup_done_e : forall m, know_nodup (kn_done ks_e m);
  ksim_all : forall r, know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_all ks_b r) (kn_all ks_e r);
  ksim_lead : forall r, know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_lead ks_b r) (kn_lead ks_e r);
  ksim_cons_eq : forall c, c < 2 -> kn_all ks_e c = kn_lead ks_e c;
  ksim_now : forall m, know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_now ks_b m) (kn_now ks_e m);
  ksim_done : forall m, know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_done ks_b m) (kn_done ks_e m);
  ksim_fence : forall r, 2 <= r -> kn_fence ks_e r = kn_fence ks_b r;
  ksim_env : kn_env ks_e = kn_env ks_b;
  ksim_px_ring : forall s, s < ppr_n_slots rp -> kn_px ks_e s = kn_px ks_b s;
  ksim_init : forall m,
    kn_init ks_e m = kn_init ks_b m /\
    match kn_init ks_b m with
    | None => True
    | Some (r, e, _) => r = pp_prod /\ e <= rs_vc (es_roles st_b pp_prod) pp_prod
    end;
  ksim_rf_ring : forall s, s < ppr_n_slots rp -> kn_rf ks_e s = [] /\ kn_rf ks_b s = [];
  ksim_epi_knows : forall c, c < 2 ->
    (match sl_writer (es_slots st_e (pp_epi_slot rp c)) with
     | None => True
     | Some (q, ew) => q = c /\ ew <= count_of (kn_all ks_e c) (FAcc c)
     end) /\
    (forall rr er, In (rr, er) (sl_readers (es_slots st_e (pp_epi_slot rp c))) ->
       rr = c /\ er <= count_of (kn_all ks_e c) (FAcc c))
}.

Lemma kstate_sim_init : forall rp,
  kstate_sim rp (fun _ n => n) (pp_st0 rp) (pp_epi_st0 rp) kstate0 kstate0.
Proof.
  intro rp.
  constructor; cbn.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; constructor.
  - intro; apply know_le_nil; reflexivity.
  - intro; apply know_le_nil; reflexivity.
  - intros; reflexivity.
  - intro; apply know_le_nil; reflexivity.
  - intro; apply know_le_nil; reflexivity.
  - intros; reflexivity.
  - reflexivity.
  - intros; reflexivity.
  - intro m; split; [reflexivity | exact I].
  - intros; split; reflexivity.
  - intros c _; unfold pp_epi_st0, init_epoch_state, empty_slot_record; cbn.
    split; [exact I | intros rr er H; destruct H].
Qed.

(** Helper: transitive composition of [know_sched] with explicit final [kstate]. *)
Inductive know_sched_to : epoch_state -> kstate -> role_progs -> list (epoch_action * nat) ->
    epoch_state -> kstate -> role_progs -> Prop :=
| KstNil : forall st ks p, know_sched_to st ks p [] st ks p
| KstCons : forall st ks p a st1 p1 tr st2 ks2 p2,
    bridge_ready st p a p1 -> epoch_step st a = Some st1 -> needs_met st ks a = true ->
    know_sched_to st1 (teach st st1 ks a) p1 tr st2 ks2 p2 ->
    know_sched_to st ks p ((a, act_phase st a) :: tr) st2 ks2 p2.

Lemma know_sched_to_app : forall st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 p2,
  know_sched_to st0 ks0 p0 tr1 st1 ks1 p1 ->
  know_sched st1 ks1 p1 tr2 st2 p2 ->
  know_sched st0 ks0 p0 (tr1 ++ tr2) st2 p2.
Proof.
  intros st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 p2 H1 H2.
  induction H1; cbn; [exact H2 | econstructor; eauto].
Qed.

Lemma know_sched_to_trans : forall st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2,
  know_sched_to st0 ks0 p0 tr1 st1 ks1 p1 ->
  know_sched_to st1 ks1 p1 tr2 st2 ks2 p2 ->
  know_sched_to st0 ks0 p0 (tr1 ++ tr2) st2 ks2 p2.
Proof.
  intros st0 ks0 p0 tr1 st1 ks1 p1 tr2 st2 ks2 p2 H1 H2.
  induction H1; cbn; [exact H2 | econstructor; eauto].
Qed.

(** Execute a complete 7-action [stmatrix] + TMA-store epilogue block for consumer [c < 2]
    inside [know_sched_to], preserving [epi_sim], [kstate_sim], and [mb_slots_in_ring]. *)
Lemma epi_run_block_ksched : forall rp phi bump st_b st_e ks_b ks_e p_e c rest,
  c < 2 ->
  epi_sim rp phi bump (fun _ => 0) st_b st_e ->
  kstate_sim rp phi st_b st_e ks_b ks_e ->
  mb_slots_in_ring rp st_e ->
  p_e c = pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c ++ rest ->
  exists tr_blk st_e' ks_e' bump' p_e',
    know_sched_to st_e ks_e p_e tr_blk st_e' ks_e' p_e' /\
    (forall r, r <> c -> p_e' r = p_e r) /\
    p_e' c = rest /\
    epi_sim rp phi bump' (fun _ => 0) st_b st_e' /\
    kstate_sim rp phi st_b st_e' ks_b ks_e' /\
    mb_slots_in_ring rp st_e'.
Proof.
  intros rp phi bump st_b st_e ks_b ks_e p_e c rest Hc Hsim Hks Hmr Hpe.
  set (s_c := pp_epi_slot rp c).
  assert (Hupd_ph : forall k k', fn_upd (fn_upd (fun _ : role_id => 0) c k) c k' = fn_upd (fun _ : role_id => 0) c k'
    -> True) by (intros; exact I).
  (* Step 0: ActGenericWrite c s_c *)
  set (ph0 := fun (_ : role_id) => 0).
  destruct (epi_step_preserves_sim rp phi bump ph0 st_b st_e c (ActGenericWrite c s_c)
              Hsim Hc ltac:(unfold ph0; lia) eq_refl) as (st1 & b1 & Hstep0 & _ & Hsim1 & _ & _).
  set (ph1 := fn_upd ph0 c 1).
  change (epi_sim rp phi b1 ph1 st_b st1) in Hsim1.
  set (p1 := set_prog p_e c (ep_suffix rp c 1 ++ rest)).
  assert (Hrd0 : bridge_ready st_e p_e (ActGenericWrite c s_c) p1).
  { eapply ReadyRole; [exact Hpe | reflexivity]. }
  assert (Hnm0 : needs_met st_e ks_e (ActGenericWrite c s_c) = true).
  { cbn [needs_met]. apply andb_true_iff; split.
    - unfold knows_writer. destruct (ksim_epi_knows _ _ _ _ _ _ Hks c Hc) as [Hwr _].
      fold s_c in Hwr. destruct (sl_writer (es_slots st_e s_c)) as [[q ew]|]; [|reflexivity].
      destruct Hwr as [-> Hew]. unfold role_env. rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim).
      unfold pp_n_roles. rewrite (proj2 (Nat.eqb_neq c 3) ltac:(lia)).
      unfold knows; apply Nat.leb_le; exact Hew.
    - unfold knows_readers. destruct (ksim_epi_knows _ _ _ _ _ _ Hks c Hc) as [_ Hrds].
      fold s_c in Hrds. apply forallb_forall; intros [rr er] Hin.
      destruct (Hrds rr er Hin) as [-> Her]. cbn; unfold knows; apply Nat.leb_le; exact Her. }
  assert (Ht0 : teach st_e st1 ks_e (ActGenericWrite c s_c) = ks_e) by reflexivity.
  (* Step 1: ActFenceProxyAsync c false *)
  assert (Hph1c : ph1 c = 1) by (unfold ph1; apply fn_upd_eq).
  destruct (epi_step_preserves_sim rp phi b1 ph1 st_b st1 c (ActFenceProxyAsync c false)
              Hsim1 Hc ltac:(rewrite Hph1c; lia) ltac:(rewrite Hph1c; reflexivity))
    as (st2 & b2 & Hstep1 & _ & Hsim2 & _ & _).
  set (ph2 := fn_upd ph1 c ((ph1 c + 1) mod 7)).
  fold ph2 in Hsim2.
  set (p2 := set_prog p1 c (ep_suffix rp c 2 ++ rest)).
  assert (Hrd1 : bridge_ready st1 p1 (ActFenceProxyAsync c false) p2).
  { eapply ReadyRole; [unfold p1, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]. }
  set (ks2 := teach st1 st2 ks_e (ActFenceProxyAsync c false)).
  (* Step 2: ActBarSync (pp_epi_bar c) [c] 128 *)
  assert (Hph2c : ph2 c = 2) by (unfold ph2; rewrite fn_upd_eq, Hph1c; reflexivity).
  destruct (epi_step_preserves_sim rp phi b2 ph2 st_b st2 c (ActBarSync (pp_epi_bar c) [c] 128)
              Hsim2 Hc ltac:(rewrite Hph2c; lia) ltac:(rewrite Hph2c; reflexivity))
    as (st3 & b3 & Hstep2 & _ & Hsim3 & _ & _).
  set (ph3 := fn_upd ph2 c ((ph2 c + 1) mod 7)).
  fold ph3 in Hsim3.
  set (p3 := pass_barrier p2 [c]).
  assert (Hrd2 : bridge_ready st2 p2 (ActBarSync (pp_epi_bar c) [c] 128) p3).
  { apply ReadyBar; [discriminate | intros r [<- | []]].
    exists (ep_suffix rp c 3 ++ rest). unfold p2, set_prog; rewrite Nat.eqb_refl; reflexivity. }
  set (ks3 := teach st2 st3 ks2 (ActBarSync (pp_epi_bar c) [c] 128)).
  (* Step 3: ActBulkStoreIssue c [s_c] *)
  assert (Hph3c : ph3 c = 3) by (unfold ph3; rewrite fn_upd_eq, Hph2c; reflexivity).
  destruct (epi_step_preserves_sim rp phi b3 ph3 st_b st3 c (ActBulkStoreIssue c [s_c])
              Hsim3 Hc ltac:(rewrite Hph3c; lia) ltac:(rewrite Hph3c; reflexivity))
    as (st4 & b4 & Hstep3 & _ & Hsim4 & _ & _).
  set (ph4 := fn_upd ph3 c ((ph3 c + 1) mod 7)).
  fold ph4 in Hsim4.
  set (p4 := set_prog p3 c (ep_suffix rp c 4 ++ rest)).
  assert (Hrd3 : bridge_ready st3 p3 (ActBulkStoreIssue c [s_c]) p4).
  { eapply ReadyRole; [unfold p3, pass_barrier, p2, set_prog; cbn; rewrite Nat.eqb_refl; reflexivity | reflexivity]. }
  assert (Hnm3 : needs_met st3 ks3 (ActBulkStoreIssue c [s_c]) = true).
  { cbn [needs_met forallb]. rewrite andb_true_r. apply andb_true_iff; split.
    - (* knows_writer st3 ks3 (kn_all ks3 c) s_c *)
      pose proof (esim_epi_slot _ _ _ _ _ _ Hsim3 c Hc) as Hsl3.
      rewrite Hph3c in Hsl3. destruct Hsl3 as (_ & _ & [ew [Hwr3 Hew3]] & _).
      pose proof (esim_epi_slot _ _ _ _ _ _ Hsim2 c Hc) as Hsl2.
      rewrite Hph2c in Hsl2. destruct Hsl2 as (_ & _ & [ew2 [Hwr2 Hew2]] & _).
      (* Note: step 2 (ActBarSync) doesn't modify es_slots! So es_slots st3 = es_slots st2, ew = ew2 <= own_epoch st2 c *)
      assert (Hsl23 : es_slots st3 s_c = es_slots st2 s_c).
      { unfold epoch_step in Hstep2. destruct (act_wf st2 _); [|discriminate].
        cbn [negb epoch_step_core] in Hstep2. destruct (bar_ok _ _ _ _); [|discriminate].
        inversion Hstep2; subst; unfold bar_sync_apply, bar_bind; destruct (es_bars st2 (pp_epi_bar c)); reflexivity. }
      fold s_c in Hwr3, Hwr2.
      rewrite Hsl23 in Hwr3. rewrite Hwr2 in Hwr3. inversion Hwr3; subst ew2.
      unfold knows_writer. rewrite Hsl23, Hwr2.
      unfold role_env. rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim3). unfold pp_n_roles.
      rewrite (proj2 (Nat.eqb_neq c 3) ltac:(lia)).
      unfold knows, ks3; cbn [teach set_kn kn_all fold_left]. unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
      rewrite count_of_know_join by (try constructor; apply role_gives_nodup; unfold ks2; cbn; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c)).
      unfold role_gives. rewrite count_of_learn_same by (apply learn_nodup; unfold ks2; cbn; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c)).
      apply Nat.leb_le; unfold own_epoch; lia.
    - (* knows_fence st3 ks3 (kn_all ks3 c) s_c *)
      pose proof (esim_epi_slot _ _ _ _ _ _ Hsim1 c Hc) as Hsl1.
      rewrite Hph1c in Hsl1. destruct Hsl1 as (_ & Hpx1 & _).
      pose proof (esim_epi_slot _ _ _ _ _ _ Hsim2 c Hc) as Hsl2.
      rewrite Hph2c in Hsl2. destruct Hsl2 as (_ & Hpx2 & [ew2 [Hwr2 _]] & _).
      assert (Hsl23 : es_slots st3 s_c = es_slots st2 s_c).
      { unfold epoch_step in Hstep2. destruct (act_wf st2 _); [|discriminate].
        cbn [negb epoch_step_core] in Hstep2. destruct (bar_ok _ _ _ _); [|discriminate].
        inversion Hstep2; subst; unfold bar_sync_apply, bar_bind; destruct (es_bars st2 (pp_epi_bar c)); reflexivity. }
      fold s_c in Hpx1, Hpx2, Hwr2.
      unfold knows_fence. rewrite Hsl23, Hwr2.
      unfold ks3; cbn [teach set_kn kn_px kn_all fold_left].
      unfold ks2; cbn [teach set_fence fence_reads kn_px kn_fence kn_lead].
      rewrite Hpx1, Hpx2; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
      apply orb_true_iff; right.
      unfold knows.
      rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c)).
      unfold role_gives. rewrite count_of_learn_other by reflexivity.
      rewrite count_of_learn_same by exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c).
      cbn [kn_fence set_fence fence_reads]; unfold upd; rewrite Nat.eqb_refl. apply Nat.leb_le; lia. }
  assert (Ht3 : teach st3 st4 ks3 (ActBulkStoreIssue c [s_c]) = ks3) by reflexivity.
  (* Step 4: ActBulkCommit c *)
  assert (Hph4c : ph4 c = 4) by (unfold ph4; rewrite fn_upd_eq, Hph3c; reflexivity).
  destruct (epi_step_preserves_sim rp phi b4 ph4 st_b st4 c (ActBulkCommit c)
              Hsim4 Hc ltac:(rewrite Hph4c; lia) ltac:(rewrite Hph4c; reflexivity))
    as (st5 & b5 & Hstep4 & _ & Hsim5 & _ & _).
  set (ph5 := fn_upd ph4 c ((ph4 c + 1) mod 7)).
  fold ph5 in Hsim5.
  set (p5 := set_prog p4 c (ep_suffix rp c 5 ++ rest)).
  assert (Hrd4 : bridge_ready st4 p4 (ActBulkCommit c) p5).
  { eapply ReadyRole; [unfold p4, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]. }
  (* Step 5: ActBulkWait c 0 *)
  assert (Hph5c : ph5 c = 5) by (unfold ph5; rewrite fn_upd_eq, Hph4c; reflexivity).
  destruct (epi_step_preserves_sim rp phi b5 ph5 st_b st5 c (ActBulkWait c 0)
              Hsim5 Hc ltac:(rewrite Hph5c; lia) ltac:(rewrite Hph5c; reflexivity))
    as (st6 & b6 & Hstep5 & _ & Hsim6 & _ & _).
  set (ph6 := fn_upd ph5 c ((ph5 c + 1) mod 7)).
  fold ph6 in Hsim6.
  set (p6 := set_prog p5 c (ep_suffix rp c 6 ++ rest)).
  assert (Hrd5 : bridge_ready st5 p5 (ActBulkWait c 0) p6).
  { eapply ReadyRole; [unfold p5, set_prog; rewrite Nat.eqb_refl; reflexivity | reflexivity]. }
  (* Step 6: ActBarSync (pp_epi_bar c) [c] 128 *)
  assert (Hph6c : ph6 c = 6) by (unfold ph6; rewrite fn_upd_eq, Hph5c; reflexivity).
  destruct (epi_step_preserves_sim rp phi b6 ph6 st_b st6 c (ActBarSync (pp_epi_bar c) [c] 128)
              Hsim6 Hc ltac:(rewrite Hph6c; lia) ltac:(rewrite Hph6c; reflexivity))
    as (st7 & b7 & Hstep6 & _ & Hsim7 & _ & _).
  set (ph7 := fn_upd ph6 c ((ph6 c + 1) mod 7)).
  fold ph7 in Hsim7.
  set (p7 := pass_barrier p6 [c]).
  assert (Hrd6 : bridge_ready st6 p6 (ActBarSync (pp_epi_bar c) [c] 128) p7).
  { apply ReadyBar; [discriminate | intros r [<- | []]].
    exists rest. unfold p6, set_prog; rewrite Nat.eqb_refl; reflexivity. }
  set (ks7 := teach st6 st7 ks3 (ActBarSync (pp_epi_bar c) [c] 128)).
  (* Verify ph7 r = 0 for all r *)
  assert (Hsim7_0 : epi_sim rp phi b7 (fun _ => 0) st_b st7).
  { assert (Hph7_zero : forall r, ph7 r = 0).
    { intro r. destruct (Nat.eqb_spec r c) as [-> | Hne];
        [unfold ph7; rewrite fn_upd_eq, Hph6c; reflexivity
        | unfold ph7, ph6, ph5, ph4, ph3, ph2, ph1, ph0; rewrite !fn_upd_neq by exact Hne; reflexivity]. }
    destruct Hsim7; constructor; try assumption.
    intros c' Hc'; rewrite <- (Hph7_zero c'); exact (esim_epi_slot0 c' Hc'). }
  (* Verify mb_slots_in_ring preserved: none of the 7 steps alter es_mbars! *)
  assert (Hmr7 : mb_slots_in_ring rp st7).
  { intros m mb Emb.
    pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmbe.
    pose proof (esim_mbars _ _ _ _ _ _ Hsim7_0 m) as Hmb7.
    rewrite Emb in Hmb7. destruct (es_mbars st_b m) as [mb_b|]; [|contradiction].
    destruct (es_mbars st_e m) as [mb_e|] eqn:Eme; [|contradiction].
    destruct Hmbe as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpse & _).
    destruct Hmb7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hps7 & _).
    rewrite Hps7, <- Hpse. exact (Hmr m mb_e Eme). }
  (* Helper: relation between ks3 and ks_e, and between ks7 and ks3 *)
  assert (Hks3_nd : know_nodup (kn_all ks3 c) /\ know_nodup (kn_lead ks3 c)).
  { unfold ks3; cbn [teach set_kn kn_all kn_lead fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
    split; apply know_join_nodup; try constructor. }
  assert (Hks7_nd : know_nodup (kn_all ks7 c) /\ know_nodup (kn_lead ks7 c)).
  { unfold ks7; cbn [teach set_kn kn_all kn_lead fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
    split; apply know_join_nodup; try constructor. }
  assert (Hks3_le : know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_all ks_b c) (kn_all ks3 c)).
  { unfold ks3; cbn [teach set_kn kn_all fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
    destruct (ksim_all _ _ _ _ _ _ Hks c) as (A1 & A2 & A3).
    assert (Hndc : know_nodup (kn_lead ks_e c)) by exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c).
    unfold know_le; split; [|split].
    - intro m. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hndc).
      unfold role_gives; rewrite !count_of_learn_other by reflexivity.
      cbn [kn_lead ks2 teach set_fence fence_reads]. rewrite <- (ksim_cons_eq _ _ _ _ _ _ Hks c Hc).
      rewrite A1; change (count_of [] _) with 0; lia.
    - intros r Hr. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hndc).
      unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; lia).
      cbn [kn_lead ks2 teach set_fence fence_reads]. rewrite <- (ksim_cons_eq _ _ _ _ _ _ Hks c Hc).
      rewrite A2 by exact Hr; change (count_of [] _) with 0; lia.
    - intro r. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hndc).
      destruct (A3 r) as [H31 H32]; split; [exact H31|].
      destruct (Nat.eqb_spec r c) as [-> | Hne].
      + unfold role_gives; rewrite count_of_learn_same by (apply learn_nodup; exact Hndc).
        rewrite count_of_learn_other by reflexivity.
        cbn [kn_lead ks2 teach set_fence fence_reads]. rewrite <- (ksim_cons_eq _ _ _ _ _ _ Hks c Hc); lia.
      + unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; congruence).
        cbn [kn_lead ks2 teach set_fence fence_reads]. rewrite <- (ksim_cons_eq _ _ _ _ _ _ Hks c Hc); lia. }
  assert (Hks7_le : know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_all ks_b c) (kn_all ks7 c)).
  { unfold ks7; cbn [teach set_kn kn_all fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
    destruct Hks3_le as (A1 & A2 & A3).
    assert (Hnd3 : know_nodup (kn_lead ks3 c)) by exact (proj2 Hks3_nd).
    assert (Heq3 : kn_lead ks3 c = kn_all ks3 c) by (unfold ks3; cbn; rewrite Nat.eqb_refl; reflexivity).
    unfold know_le; split; [|split].
    - intro m. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      unfold role_gives; rewrite !count_of_learn_other by reflexivity.
      rewrite Heq3, A1; change (count_of [] _) with 0; lia.
    - intros r Hr. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; lia).
      rewrite Heq3, A2 by exact Hr; change (count_of [] _) with 0; lia.
    - intro r. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      destruct (A3 r) as [H31 H32]; split; [exact H31|].
      destruct (Nat.eqb_spec r c) as [-> | Hne].
      + unfold role_gives; rewrite count_of_learn_same by (apply learn_nodup; exact Hnd3).
        rewrite count_of_learn_other by reflexivity. rewrite Heq3; lia.
      + unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; congruence).
        rewrite Heq3; lia. }
  assert (Hks7_lead_le : know_le phi (fun q => rs_vc (es_roles st_b q) q) (kn_lead ks_b c) (kn_lead ks7 c)).
  { assert (Heq7 : kn_lead ks7 c = kn_all ks7 c) by (unfold ks7; cbn; rewrite Nat.eqb_refl; reflexivity).
    rewrite Heq7.
    (* We also know know_le (kn_lead ks_b c) (kn_lead ks_e c) = (kn_all ks_e c), and ks7 >= ks3 >= ks_e! *)
    unfold ks7; cbn [teach set_kn kn_all fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
    destruct (ksim_lead _ _ _ _ _ _ Hks c) as (L1 & L2 & L3).
    assert (Hnd3 : know_nodup (kn_lead ks3 c)) by exact (proj2 Hks3_nd).
    assert (Hndc : know_nodup (kn_lead ks_e c)) by exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks c).
    assert (H3_ge_e : forall f, count_of (kn_lead ks_e c) f <= count_of (kn_lead ks3 c) f /\
              (match f with FPhase _ => count_of (kn_lead ks3 c) f = count_of (kn_lead ks_e c) f
                          | FFence r => 2 <= r -> count_of (kn_lead ks3 c) f = count_of (kn_lead ks_e c) f
                          | FAcc _ => True end)).
    { intro f. unfold ks3; cbn [teach set_kn kn_lead fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
      rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hndc).
      destruct f as [r | r | m].
      - destruct (Nat.eqb_spec r c) as [-> | Hne].
        + unfold role_gives; rewrite count_of_learn_same by (apply learn_nodup; exact Hndc).
          rewrite count_of_learn_other by reflexivity; cbn; split; [lia | exact I].
        + unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; congruence).
          cbn; split; [lia | exact I].
      - unfold role_gives; rewrite count_of_learn_other by reflexivity.
        destruct (Nat.eqb_spec r c) as [-> | Hne].
        + rewrite count_of_learn_same by exact Hndc; cbn; split; [lia | lia].
        + rewrite count_of_learn_other by (cbn; apply Nat.eqb_neq; congruence); cbn; split; [lia | intros _; change (count_of [] _) with 0; lia].
      - unfold role_gives; rewrite !count_of_learn_other by reflexivity; cbn; split; [lia | change (count_of [] _) with 0; lia]. }
    unfold know_le; split; [|split].
    - intro m. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      unfold role_gives; rewrite !count_of_learn_other by reflexivity.
      rewrite (proj2 (H3_ge_e (FPhase m))), L1; change (count_of [] _) with 0; lia.
    - intros r Hr. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; lia).
      rewrite (proj2 (H3_ge_e (FFence r)) Hr), L2 by exact Hr; change (count_of [] _) with 0; lia.
    - intro r. rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact Hnd3).
      destruct (L3 r) as [L31 L32]; split; [exact L31|].
      pose proof (proj1 (H3_ge_e (FAcc r))) as Hge.
      destruct (Nat.eqb_spec r c) as [-> | Hne].
      + unfold role_gives; rewrite count_of_learn_same by (apply learn_nodup; exact Hnd3).
        rewrite count_of_learn_other by reflexivity; lia.
      + unfold role_gives; rewrite !count_of_learn_other by (cbn; try reflexivity; apply Nat.eqb_neq; congruence); lia. }
  (* Verify kstate_sim rp phi st_b st7 ks_b ks7 *)
  assert (Hks7 : kstate_sim rp phi st_b st7 ks_b ks7).
  { constructor.
    - exact (ksim_nodup_all_b _ _ _ _ _ _ Hks).
    - intro r; destruct (Nat.eqb_spec r c) as [-> | Hne];
        [exact (proj1 Hks7_nd) | unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq r c) Hne); exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r)].
    - exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks).
    - intro r; destruct (Nat.eqb_spec r c) as [-> | Hne];
        [exact (proj2 Hks7_nd) | unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq r c) Hne); exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r)].
    - exact (ksim_nodup_now_b _ _ _ _ _ _ Hks).
    - exact (ksim_nodup_now_e _ _ _ _ _ _ Hks).
    - exact (ksim_nodup_done_b _ _ _ _ _ _ Hks).
    - exact (ksim_nodup_done_e _ _ _ _ _ _ Hks).
    - intro r; destruct (Nat.eqb_spec r c) as [-> | Hne];
        [exact Hks7_le | unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq r c) Hne); exact (ksim_all _ _ _ _ _ _ Hks r)].
    - intro r; destruct (Nat.eqb_spec r c) as [-> | Hne];
        [exact Hks7_lead_le | unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq r c) Hne); exact (ksim_lead _ _ _ _ _ _ Hks r)].
    - intros c' Hc'; destruct (Nat.eqb_spec c' c) as [-> | Hne];
        [unfold ks7; cbn; rewrite Nat.eqb_refl; reflexivity
        | unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq c' c) Hne); exact (ksim_cons_eq _ _ _ _ _ _ Hks c' Hc')].
    - exact (ksim_now _ _ _ _ _ _ Hks).
    - exact (ksim_done _ _ _ _ _ _ Hks).
    - intros r Hr; unfold ks7, ks3, ks2; cbn; unfold upd; rewrite (proj2 (Nat.eqb_neq r c) ltac:(lia));
        exact (ksim_fence _ _ _ _ _ _ Hks r Hr).
    - exact (ksim_env _ _ _ _ _ _ Hks).
    - intros s Hs; unfold ks7, ks3, ks2; cbn.
      destruct (esim_ring_slots _ _ _ _ _ _ Hsim1 s Hs) as [Hp1 _].
      destruct (esim_ring_slots _ _ _ _ _ _ Hsim2 s Hs) as [Hp2 _].
      rewrite Hp1, Hp2. destruct (sl_proxy (es_slots st_b s)); exact (ksim_px_ring _ _ _ _ _ _ Hks s Hs).
    - exact (ksim_init _ _ _ _ _ _ Hks).
    - intros s Hs; unfold ks7, ks3, ks2; cbn.
      rewrite (esim_unfenced_e _ _ _ _ _ _ Hsim1); cbn. exact (ksim_rf_ring _ _ _ _ _ _ Hks s Hs).
    - intros c' Hc'. destruct (Nat.eqb_spec c' c) as [-> | Hne].
      + (* Consumer c: step 6 bar.sync taught FAcc c >= own_epoch st6 c, and es_slots st7 = es_slots st6! *)
        assert (Hsl67 : es_slots st7 s_c = es_slots st6 s_c).
        { unfold epoch_step in Hstep6. destruct (act_wf st6 _); [|discriminate].
          cbn [negb epoch_step_core] in Hstep6. destruct (bar_ok _ _ _ _); [|discriminate].
          inversion Hstep6; subst; unfold bar_sync_apply, bar_bind; destruct (es_bars st6 (pp_epi_bar c)); reflexivity. }
        pose proof (esim_epi_slot _ _ _ _ _ _ Hsim6 c Hc) as Hsl6.
        rewrite Hph6c in Hsl6. destruct Hsl6 as (_ & [ew [Hwr6 Hew6]] & Hrds6 & _).
        assert (Hcnt7 : own_epoch st6 c <= count_of (kn_all ks7 c) (FAcc c)).
        { unfold ks7; cbn [teach set_kn kn_all fold_left]; unfold nat_in_list; cbn [existsb]; rewrite Nat.eqb_refl; cbn [orb].
          rewrite count_of_know_join by (try constructor; apply role_gives_nodup; exact (proj2 Hks3_nd)).
          unfold role_gives; rewrite count_of_learn_same by (apply learn_nodup; exact (proj2 Hks3_nd)); lia. }
        fold s_c in Hwr6, Hrds6 |- *. rewrite Hsl67, Hwr6. split.
        * split; [reflexivity | unfold own_epoch in Hcnt7; lia].
        * intros rr er Hin. destruct (Hrds6 rr er Hin) as [-> Her]. split; [reflexivity | unfold own_epoch in Hcnt7; lia].
      + (* Other consumer c' <> c: none of c's 7 steps touch es_slots (pp_epi_slot rp c') or kn_all c'! *)
        assert (Hsl_other : es_slots st7 (pp_epi_slot rp c') = es_slots st_e (pp_epi_slot rp c')).
        { assert (Hsne : pp_epi_slot rp c' <> s_c) by (unfold s_c, pp_epi_slot; lia).
          assert (H0 : es_slots st1 (pp_epi_slot rp c') = es_slots st_e (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep0; destruct (act_wf st_e _); [|discriminate]; cbn [negb epoch_step_core] in Hstep0.
            destruct (slot_writable_by _ _); [|discriminate]; inversion Hstep0; cbn.
            rewrite (proj2 (Nat.eqb_neq _ _) Hsne); reflexivity. }
          assert (H1 : es_slots st2 (pp_epi_slot rp c') = es_slots st1 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep1; destruct (act_wf st1 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep1.
            inversion Hstep1; subst.
            assert (Hwr' : match sl_writer (es_slots st1 (pp_epi_slot rp c')) with None => True | Some (r', _) => r' <> c end).
            { pose proof (esim_epi_slot _ _ _ _ _ _ Hsim1 c' Hc') as Hinv'.
              assert (Hph1' : ph1 c' = 0) by (unfold ph1, ph0; rewrite fn_upd_neq by exact Hne; reflexivity).
              rewrite Hph1' in Hinv'. destruct Hinv' as (_ & [-> | [ew' [-> _]]] & _); [exact I | exact Hne]. }
            apply (fold_left_preserves (fun acc => es_slots acc (pp_epi_slot rp c') = es_slots st1 (pp_epi_slot rp c'))).
            - intros acc s _ Hacc.
              destruct (sl_proxy (es_slots acc s)); try exact Hacc.
              destruct (sl_writer (es_slots acc s)) as [[r' e']|] eqn:Ewr; try exact Hacc.
              destruct (Nat.eqb_spec r' c) as [-> | _]; [|cbn [andb]; exact Hacc].
              destruct (vc_happens_after _ _ _); [|cbn [andb]; exact Hacc].
              cbn [andb es_slots upd_slot].
              destruct (Nat.eqb_spec (pp_epi_slot rp c') s) as [Heq | _]; [|exact Hacc].
              subst s; rewrite Hacc in Ewr; rewrite Ewr in Hwr'; contradiction.
            - reflexivity. }
          assert (H2 : es_slots st3 (pp_epi_slot rp c') = es_slots st2 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep2; destruct (act_wf st2 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep2.
            destruct (bar_ok _ _ _ _); [|discriminate]; inversion Hstep2; subst; unfold bar_sync_apply, bar_bind; destruct (es_bars st2 (pp_epi_bar c)); reflexivity. }
          assert (H3 : es_slots st4 (pp_epi_slot rp c') = es_slots st3 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep3; destruct (act_wf st3 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep3.
            destruct (forallb _ _); [|discriminate]; inversion Hstep3; cbn.
            rewrite (proj2 (Nat.eqb_neq _ _) Hsne); reflexivity. }
          assert (H4 : es_slots st5 (pp_epi_slot rp c') = es_slots st4 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep4; destruct (act_wf st4 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep4; inversion Hstep4; reflexivity. }
          assert (H5 : es_slots st6 (pp_epi_slot rp c') = es_slots st5 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep5; destruct (act_wf st5 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep5.
            pose proof (esim_epi_slot _ _ _ _ _ _ Hsim5 c Hc) as Hinv5.
            rewrite Hph5c in Hinv5. destruct Hinv5 as (Hown5 & _ & _ & _ & Hbq5 & Hbp5).
            rewrite Hbq5, Hbp5 in Hstep5; cbn in Hstep5. rewrite Hown5, Nat.eqb_refl in Hstep5.
            inversion Hstep5; subst; cbn; fold s_c; rewrite (proj2 (Nat.eqb_neq _ _) Hsne); reflexivity. }
          assert (H6 : es_slots st7 (pp_epi_slot rp c') = es_slots st6 (pp_epi_slot rp c')).
          { unfold epoch_step in Hstep6; destruct (act_wf st6 _); [|discriminate]; cbn [negb epoch_step_core] in Hstep6.
            destruct (bar_ok _ _ _ _); [|discriminate]; inversion Hstep6; subst; unfold bar_sync_apply, bar_bind; destruct (es_bars st6 (pp_epi_bar c)); reflexivity. }
          congruence. }
        rewrite Hsl_other.
        assert (Hka_other : kn_all ks7 c' = kn_all ks_e c').
        { unfold ks7, ks3, ks2; cbn; rewrite (proj2 (Nat.eqb_neq c' c) Hne); reflexivity. }
        rewrite Hka_other; exact (ksim_epi_knows _ _ _ _ _ _ Hks c' Hc'). }
  eexists _, st7, ks7, b7, p7.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply KstCons; [exact Hrd0 | exact Hstep0 | exact Hnm0 | rewrite Ht0].
    eapply KstCons; [exact Hrd1 | exact Hstep1 | reflexivity | fold ks2].
    eapply KstCons; [exact Hrd2 | exact Hstep2 | reflexivity | fold ks3].
    eapply KstCons; [exact Hrd3 | exact Hstep3 | exact Hnm3 | rewrite Ht3].
    eapply KstCons; [exact Hrd4 | exact Hstep4 | reflexivity |].
    eapply KstCons; [exact Hrd5 | exact Hstep5 | reflexivity |].
    eapply KstCons; [exact Hrd6 | exact Hstep6 | reflexivity | fold ks7; constructor].
  - intros r Hne. unfold p7, p6, p5, p4, p3, p2, p1, pass_barrier, set_prog; cbn.
    rewrite !(proj2 (Nat.eqb_neq r c) Hne); reflexivity.
  - unfold p7, pass_barrier, p6, set_prog; cbn; rewrite Nat.eqb_refl; reflexivity.
  - exact Hsim7_0.
  - exact Hks7.
  - exact Hmr7.
Qed.


(** Drain all leading inserted epilogue blocks of consumer [c < 2] until [p_e c]
    exposes the head action of [p_b c] (or reaches [[]] when [p_b c = []]). *)
Lemma drain_cons_epi_blocks : forall rp phi bump st_b st_e ks_b ks_e p_b p_e c,
  c < 2 ->
  epi_sim rp phi bump (fun _ => 0) st_b st_e ->
  kstate_sim rp phi st_b st_e ks_b ks_e ->
  mb_slots_in_ring rp st_e ->
  prog_sim rp (fun _ => 0) p_b p_e ->
  exists tr_d st_e' ks_e' bump' p_e',
    know_sched_to st_e ks_e p_e tr_d st_e' ks_e' p_e' /\
    (forall r, r <> c -> p_e' r = p_e r) /\
    epi_sim rp phi bump' (fun _ => 0) st_b st_e' /\
    kstate_sim rp phi st_b st_e' ks_b ks_e' /\
    mb_slots_in_ring rp st_e' /\
    prog_sim rp (fun _ => 0) p_b p_e' /\
    match p_b c with
    | [] => p_e' c = []
    | a :: lb => exists le, p_e' c = a :: le /\
        epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) lb le
    end.
Proof.
  intros rp phi bump st_b st_e ks_b ks_e p_b p_e c Hc Hsim Hks Hmr Hps.
  destruct Hps as (Hba & Hoth & Hcons).
  destruct (Hcons c Hc) as [_ Hins0]; cbn [Nat.eqb] in Hins0.
  assert (Hgen : forall lb le,
    epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) lb le ->
    forall bump0 st0 ks0 p0,
      p_b c = lb -> p0 c = le ->
      epi_sim rp phi bump0 (fun _ => 0) st_b st0 ->
      kstate_sim rp phi st_b st0 ks_b ks0 ->
      mb_slots_in_ring rp st0 ->
      prog_sim rp (fun _ => 0) p_b p0 ->
      exists tr_d st1 ks1 bump1 p1,
        know_sched_to st0 ks0 p0 tr_d st1 ks1 p1 /\
        (forall r, r <> c -> p1 r = p0 r) /\
        epi_sim rp phi bump1 (fun _ => 0) st_b st1 /\
        kstate_sim rp phi st_b st1 ks_b ks1 /\
        mb_slots_in_ring rp st1 /\
        prog_sim rp (fun _ => 0) p_b p1 /\
        match lb with
        | [] => p1 c = []
        | a :: lb' => exists le', p1 c = a :: le' /\
            epi_inserted (pp_stmatrix_tma_epi_acts (pp_epi_slot rp c) c) lb' le'
        end).
  { intros lb le Hins. induction Hins; intros bump0 st0 ks0 p0 Hlb Hle Hsim0 Hks0 Hmr0 Hps0.
    - exists [], st0, ks0, bump0, p0.
      split; [constructor | split; [intros; reflexivity | split; [exact Hsim0 | split; [exact Hks0 | split; [exact Hmr0 | split; [exact Hps0 | exact Hle]]]]]].
    - exists [], st0, ks0, bump0, p0.
      split; [constructor | split; [intros; reflexivity | split; [exact Hsim0 | split; [exact Hks0 | split; [exact Hmr0 | split; [exact Hps0 | exists le; split; [exact Hle | exact Hins]]]]]]].
    - destruct (epi_run_block_ksched rp phi bump0 st_b st0 ks_b ks0 p0 c le Hc Hsim0 Hks0 Hmr0 Hle)
        as (tr1 & st1 & ks1 & bump1 & p1 & Hk1 & Hoth1 & Hc1 & Hsim1 & Hks1 & Hmr1).
      assert (Hps1 : prog_sim rp (fun _ => 0) p_b p1).
      { destruct Hps0 as (P1 & P2 & P3). split; [exact P1 | split].
        - intros r Hr; rewrite Hoth1 by lia; exact (P2 r Hr).
        - intros c' Hc'; destruct (Nat.eqb_spec c' c) as [-> | Hne].
          + split; [lia | cbn; rewrite Hlb, Hc1; exact Hins].
          + rewrite Hoth1 by exact Hne; exact (P3 c' Hc'). }
      destruct (IHHins bump1 st1 ks1 p1 Hlb Hc1 Hsim1 Hks1 Hmr1 Hps1)
        as (tr2 & st2 & ks2 & bump2 & p2 & Hk2 & Hoth2 & Hsim2 & Hks2 & Hmr2 & Hps2 & Hhead).
      exists (tr1 ++ tr2), st2, ks2, bump2, p2.
      split; [eapply know_sched_to_trans; [exact Hk1 | exact Hk2] |
      split; [intros r Hne; rewrite Hoth2, Hoth1 by exact Hne; reflexivity |
      split; [exact Hsim2 | split; [exact Hks2 | split; [exact Hmr2 | split; [exact Hps2 | exact Hhead]]]]]]. }
  exact (Hgen (p_b c) (p_e c) Hins0 bump st_e ks_e p_e eq_refl eq_refl Hsim Hks Hmr (conj Hba (conj Hoth Hcons))).
Qed.

(** [needs_met] transfers from base to extended state for every base action. *)
Lemma base_needs_met_sim : forall rp phi bump ph st_b st_e ks_b ks_e a,
  epi_sim rp phi bump ph st_b st_e ->
  kstate_sim rp phi st_b st_e ks_b ks_e ->
  pp_base_act rp a ->
  needs_met st_b ks_b a = true ->
  needs_met st_e ks_e a = true.
Proof.
  intros rp phi bump ph st_b st_e ks_b ks_e a Hsim Hks Hba Hnm.
  assert (Hphase : forall m, phase_of st_e m = phase_of st_b m).
  { intro m. unfold phase_of. pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
    destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction; try reflexivity.
    destruct Hmb as (_ & _ & _ & _ & _ & _ & Hph & _); exact Hph. }
  assert (Hmbar : forall m kb ke,
    know_le phi (fun q => rs_vc (es_roles st_b q) q) kb ke ->
    knows_mbar ks_b kb m = true -> knows_mbar ks_e ke m = true).
  { intros m kb ke (K1 & K2 & K3) Hkm. unfold knows_mbar in *.
    destruct (ksim_init _ _ _ _ _ _ Hks m) as [Hieq Hir].
    rewrite Hieq. destruct (kn_init ks_b m) as [[[r e] n]|]; [|discriminate].
    destruct Hir as [-> _]. apply andb_prop in Hkm as [He Hn].
    apply andb_true_iff; split; unfold knows in *.
    - apply Nat.leb_le in He; apply Nat.leb_le.
      destruct (K3 pp_prod) as [_ Hle].
      destruct (esim_other_id _ _ _ _ _ _ Hsim pp_prod ltac:(unfold pp_prod; lia)) as [Hid _].
      rewrite Hid in Hle; lia.
    - rewrite K2 by (unfold pp_prod; lia); exact Hn. }
  assert (Hwr : forall s kb ke, s < ppr_n_slots rp ->
    know_le phi (fun q => rs_vc (es_roles st_b q) q) kb ke ->
    knows_writer st_b ks_b kb s = true -> knows_writer st_e ks_e ke s = true).
  { intros s kb ke Hs (K1 & _ & _) Hkw. unfold knows_writer in *.
    destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (_ & _ & [[Hnb Hne] | [e [Hwb Hwe]]] & _).
    - rewrite Hne; reflexivity.
    - rewrite Hwb in Hkw; rewrite Hwe.
      unfold role_env in Hkw |- *.
      rewrite (esim_n_roles_b _ _ _ _ _ _ Hsim) in Hkw; rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim).
      unfold pp_env_role, pp_n_roles in *; rewrite Nat.eqb_refl in Hkw |- *.
      rewrite (ksim_env _ _ _ _ _ _ Hks).
      destruct (find (fun x => fst x =? e) (kn_env ks_b)) as [[_ [m n]]|]; [|discriminate].
      unfold knows in *; rewrite K1; exact Hkw. }
  assert (Hrd : forall s kb ke, s < ppr_n_slots rp ->
    know_le phi (fun q => rs_vc (es_roles st_b q) q) kb ke ->
    knows_readers st_b kb s = true -> knows_readers st_e ke s = true).
  { intros s kb ke Hs (_ & _ & K3) Hkr. unfold knows_readers in *.
    destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hs) as (_ & _ & _ & Hps).
    set (lb := sl_readers (es_slots st_b s)) in Hps, Hkr.
    set (le := sl_readers (es_slots st_e s)) in Hps |- *.
    clearbody lb le; revert Hkr; induction Hps; intro Hkr; [reflexivity|].
    cbn [forallb] in Hkr |- *. apply andb_prop in Hkr as [Hx Hxs].
    apply andb_true_iff; split; [|apply IHHps; exact Hxs].
    destruct x as [rx ex], y as [ry ey]; cbn in H, Hx |- *.
    destruct H as (Hfst & _ & _ & Hsnd); subst ry ey.
    unfold knows in Hx |- *. apply Nat.leb_le in Hx; apply Nat.leb_le.
    destruct (K3 rx) as [_ Hle].
    eapply Nat.le_trans; [|exact Hle].
    apply strict_mono_le; [apply (esim_mono _ _ _ _ _ _ Hsim) | exact Hx]. }
  destruct a; cbn in Hba; try contradiction; cbn [needs_met] in Hnm |- *; try exact Hnm.
  - (* ActWgmmaIssue *)
    destruct Hba as [_ Hss]. rewrite forallb_forall in Hnm |- *.
    intros s Hs. specialize (Hnm s Hs). rewrite Forall_forall in Hss; specialize (Hss s Hs).
    apply andb_prop in Hnm as [Hw Hf]. apply andb_true_iff; split.
    + eapply Hwr; [exact Hss | exact (ksim_all _ _ _ _ _ _ Hks r) | exact Hw].
    + unfold knows_fence in Hf |- *.
      destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hss) as (_ & _ & [[Hnb _] | [e [Hwb Hwe]]] & _).
      * rewrite Hnb in Hf; discriminate.
      * rewrite Hwe; unfold role_env; rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim). unfold pp_env_role, pp_n_roles.
        rewrite Nat.eqb_refl. destruct (kn_px ks_e s) as [[? ?]|]; reflexivity.
  - (* ActMbarExpectTx *)
    destruct Hba as [-> ->]. apply andb_prop in Hnm as [Hm Hp].
    apply andb_true_iff; split.
    + eapply Hmbar; [exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact Hm].
    + rewrite Hphase, (proj1 (ksim_lead _ _ _ _ _ _ Hks pp_prod) m); exact Hp.
  - (* ActMbarTmaIssue *)
    destruct Hba as [-> Hss].
    apply andb_prop in Hnm as [Hmp Hsl]. apply andb_prop in Hmp as [Hm Hp].
    apply andb_true_iff; split; [apply andb_true_iff; split|].
    + eapply Hmbar; [exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact Hm].
    + rewrite Hphase, (proj1 (ksim_lead _ _ _ _ _ _ Hks pp_prod) m); exact Hp.
    + rewrite forallb_forall in Hsl |- *. intros s Hs.
      specialize (Hsl s Hs). rewrite Forall_forall in Hss; specialize (Hss s Hs).
      repeat rewrite andb_true_iff in Hsl |- *. destruct Hsl as [[[Hw Hr] Hsf] Hrf].
      repeat split.
      * eapply Hwr; [exact Hss | exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact Hw].
      * eapply Hrd; [exact Hss | exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact Hr].
      * unfold knows_store_fence.
        destruct (esim_ring_slots _ _ _ _ _ _ Hsim s Hss) as (_ & _ & [[_ Hne] | [e [_ Hwe]]] & _).
        -- rewrite Hne; reflexivity.
        -- rewrite Hwe; unfold role_env; rewrite (esim_n_roles_e _ _ _ _ _ _ Hsim); unfold pp_env_role, pp_n_roles;
             rewrite Nat.eqb_refl; reflexivity.
      * unfold knows_read_fences; rewrite (proj1 (ksim_rf_ring _ _ _ _ _ _ Hks s Hss)); reflexivity.
  - (* ActMbarArrive *)
    destruct Hba as [Hr [_ ->]]. apply andb_prop in Hnm as [Hm Hp].
    apply andb_true_iff; split.
    + eapply Hmbar; [exact (ksim_all _ _ _ _ _ _ Hks r) | exact Hm].
    + rewrite Hphase, (proj1 (ksim_all _ _ _ _ _ _ Hks r) m); exact Hp.
  - (* ActMbarTryWait *)
    destruct Hba as [[-> ->] | [Hr ->]]; apply andb_prop in Hnm as [Hm Hp]; apply andb_true_iff; split.
    + eapply Hmbar; [exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact Hm].
    + rewrite Hphase, (proj1 (ksim_lead _ _ _ _ _ _ Hks pp_prod) m); exact Hp.
    + eapply Hmbar; [exact (ksim_all _ _ _ _ _ _ Hks r) | exact Hm].
    + rewrite Hphase, (proj1 (ksim_all _ _ _ _ _ _ Hks r) m); exact Hp.
Qed.

(** [teach] preserves [kstate_sim] across every base action. *)
Lemma base_teach_sim : forall rp phi phi' bump bump' ph st_b st_e st_b' st_e' ks_b ks_e a,
  epi_sim rp phi bump ph st_b st_e ->
  epi_sim rp phi' bump' ph st_b' st_e' ->
  (forall r n, n <= rs_vc (es_roles st_b r) r -> phi' r n = phi r n) ->
  kstate_sim rp phi st_b st_e ks_b ks_e ->
  mb_slots_in_ring rp st_e ->
  pp_base_act rp a ->
  epoch_step st_b a = Some st_b' ->
  epoch_step st_e a = Some st_e' ->
  kstate_sim rp phi' st_b' st_e' (teach st_b st_b' ks_b a) (teach st_e st_e' ks_e a).
Proof.
  intros rp phi phi' bump bump' ph st_b st_e st_b' st_e' ks_b ks_e a Hsim Hsim' Hphi Hks Hmr Hba Hsb Hse.
  assert (Hcur_mono : forall r, rs_vc (es_roles st_b r) r <= rs_vc (es_roles st_b' r) r)
    by (intro r; eapply base_step_own_vc_mono; [exact Hba | exact Hsb]).
  assert (Hepi_sl : forall c, c < 2 -> es_slots st_e' (pp_epi_slot rp c) = es_slots st_e (pp_epi_slot rp c)).
  { intros c Hc. eapply base_step_preserves_epi_slot; [exact Hba | exact Hc | | exact Hmr | exact Hse].
    intro q. rewrite (proj1 (proj2 (proj2 (esim_role_queues _ _ _ _ _ _ Hsim q)))).
    exact (proj2 (esim_wgmma_ring _ _ _ _ _ _ Hsim q)). }
  assert (Hphase : forall m, phase_of st_e m = phase_of st_b m /\ phase_of st_e' m = phase_of st_b' m).
  { intro m. split; unfold phase_of;
      [pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb; destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]
      |pose proof (esim_mbars _ _ _ _ _ _ Hsim' m) as Hmb; destruct (es_mbars st_b' m) as [mb_b|], (es_mbars st_e' m) as [mb_e|]];
      try contradiction; try reflexivity; destruct Hmb as (_ & _ & _ & _ & _ & _ & Hph & _); exact Hph. }
  assert (Henv_eq : own_epoch st_e' (role_env st_e') = own_epoch st_b' (role_env st_b')).
  { unfold own_epoch, role_env. rewrite (esim_n_roles_b _ _ _ _ _ _ Hsim'), (esim_n_roles_e _ _ _ _ _ _ Hsim').
    rewrite (esim_own_vc _ _ _ _ _ _ Hsim' pp_n_roles).
    destruct (esim_other_id _ _ _ _ _ _ Hsim' pp_n_roles ltac:(unfold pp_n_roles; lia)) as [Hid Hb].
    rewrite Hid, Hb; lia. }
  assert (Hnoop : forall ks1 ks2,
    kstate_sim rp phi st_b st_e ks1 ks2 ->
    kstate_sim rp phi' st_b' st_e' ks1 ks2).
  { intros ks1 ks2 H1. constructor;
      try exact (ksim_nodup_all_b _ _ _ _ _ _ H1); try exact (ksim_nodup_all_e _ _ _ _ _ _ H1);
      try exact (ksim_nodup_lead_b _ _ _ _ _ _ H1); try exact (ksim_nodup_lead_e _ _ _ _ _ _ H1);
      try exact (ksim_nodup_now_b _ _ _ _ _ _ H1); try exact (ksim_nodup_now_e _ _ _ _ _ _ H1);
      try exact (ksim_nodup_done_b _ _ _ _ _ _ H1); try exact (ksim_nodup_done_e _ _ _ _ _ _ H1);
      try exact (ksim_cons_eq _ _ _ _ _ _ H1); try exact (ksim_fence _ _ _ _ _ _ H1);
      try exact (ksim_env _ _ _ _ _ _ H1); try exact (ksim_px_ring _ _ _ _ _ _ H1);
      try exact (ksim_rf_ring _ _ _ _ _ _ H1).
    - intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ H1 r)].
    - intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ H1 r)].
    - intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ H1 m)].
    - intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ H1 m)].
    - intro m; destruct (ksim_init _ _ _ _ _ _ H1 m) as [Hieq Hir]; split; [exact Hieq|].
      destruct (kn_init ks1 m) as [[[r e] n]|]; [|exact I].
      destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
    - intros c Hc; rewrite (Hepi_sl c Hc); exact (ksim_epi_knows _ _ _ _ _ _ H1 c Hc). }
  assert (Hclose : forall m ks1 ks2,
    kstate_sim rp phi st_b st_e ks1 ks2 ->
    kstate_sim rp phi' st_b' st_e' (close_phase st_b st_b' m ks1) (close_phase st_e st_e' m ks2)).
  { intros m ks1 ks2 H1. unfold close_phase.
    destruct (Hphase m) as [Hp1 Hp2]. rewrite Hp1, Hp2.
    destruct (phase_of st_b m =? phase_of st_b' m); [exact (Hnoop _ _ H1)|].
    constructor; cbn;
      try exact (ksim_nodup_all_b _ _ _ _ _ _ H1); try exact (ksim_nodup_all_e _ _ _ _ _ _ H1);
      try exact (ksim_nodup_lead_b _ _ _ _ _ _ H1); try exact (ksim_nodup_lead_e _ _ _ _ _ _ H1);
      try exact (ksim_cons_eq _ _ _ _ _ _ H1); try exact (ksim_fence _ _ _ _ _ _ H1);
      try exact (ksim_px_ring _ _ _ _ _ _ H1); try exact (ksim_rf_ring _ _ _ _ _ _ H1).
    - intro m0; unfold upd; destruct (m0 =? m); [constructor | exact (ksim_nodup_now_b _ _ _ _ _ _ H1 m0)].
    - intro m0; unfold upd; destruct (m0 =? m); [constructor | exact (ksim_nodup_now_e _ _ _ _ _ _ H1 m0)].
    - intro m0; unfold upd; destruct (m0 =? m); [apply learn_nodup; exact (ksim_nodup_now_b _ _ _ _ _ _ H1 m) | exact (ksim_nodup_done_b _ _ _ _ _ _ H1 m0)].
    - intro m0; unfold upd; destruct (m0 =? m); [apply learn_nodup; exact (ksim_nodup_now_e _ _ _ _ _ _ H1 m) | exact (ksim_nodup_done_e _ _ _ _ _ _ H1 m0)].
    - intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ H1 r)].
    - intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ H1 r)].
    - intro m0; unfold upd; destruct (m0 =? m);
        [apply know_le_nil; intro r; apply (esim_mono _ _ _ _ _ _ Hsim')
        | eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ H1 m0)]].
    - intro m0; unfold upd; destruct (m0 =? m).
      + eapply know_le_step; [exact Hphi | exact Hcur_mono |].
        apply know_le_learn_phase; [exact (ksim_nodup_now_b _ _ _ _ _ _ H1 m)
                                   | exact (ksim_nodup_now_e _ _ _ _ _ _ H1 m)
                                   | exact (ksim_now _ _ _ _ _ _ H1 m)].
      + eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ H1 m0)].
    - rewrite Henv_eq, (ksim_env _ _ _ _ _ _ H1); reflexivity.
    - intro m0; destruct (ksim_init _ _ _ _ _ _ H1 m0) as [Hieq Hir]; split; [exact Hieq|].
      destruct (kn_init ks1 m0) as [[[r e] n]|]; [|exact I].
      destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
    - intros c Hc; rewrite (Hepi_sl c Hc); exact (ksim_epi_knows _ _ _ _ _ _ H1 c Hc). }
  destruct a; cbn in Hba; try contradiction; cbn [teach]; try exact (Hnoop _ _ Hks).
  - (* ActBarSync 0 [0; 1; 2] 384 *)
    destruct Hba as (-> & -> & ->).
    set (kb := fold_left (fun k r => know_join (role_gives st_b ks_b r) k) [0; 1; 2] []).
    set (ke := fold_left (fun k r => know_join (role_gives st_e ks_e r) k) [0; 1; 2] []).
    assert (Hnd_kb : know_nodup kb)
      by (unfold kb; cbn [fold_left]; repeat apply know_join_nodup; constructor).
    assert (Hnd_ke : know_nodup ke)
      by (unfold ke; cbn [fold_left]; repeat apply know_join_nodup; constructor).
    assert (Hrg : forall r, know_le phi (fun q => rs_vc (es_roles st_b q) q) (role_gives st_b ks_b r) (role_gives st_e ks_e r)).
    { intro r. eapply know_le_role_gives;
        [exact Hsim | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r)
        | exact (ksim_fence _ _ _ _ _ _ Hks r) | exact (ksim_lead _ _ _ _ _ _ Hks r)]. }
    assert (Hle_k : know_le phi (fun q => rs_vc (es_roles st_b q) q) kb ke).
    { unfold kb, ke; cbn [fold_left].
      repeat (apply know_le_join; try (intro; apply (esim_mono _ _ _ _ _ _ Hsim));
        repeat apply know_join_nodup; try apply role_gives_nodup;
        try exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks _);
        try exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks _);
        try apply NoDup_nil; try apply Hrg).
      apply know_le_nil; intro; apply (esim_mono _ _ _ _ _ _ Hsim). }
    assert (Hke_ge : forall c, c < 2 -> count_of (kn_all ks_e c) (FAcc c) <= count_of ke (FAcc c)).
    { intros c Hc. rewrite (ksim_cons_eq _ _ _ _ _ _ Hks c Hc).
      unfold ke; cbn [fold_left].
      rewrite !count_of_know_join by (repeat apply know_join_nodup; try apply role_gives_nodup;
        try exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks _); try constructor).
      assert (Hrg_ge : forall q, count_of (kn_lead ks_e q) (FAcc q) <= count_of (role_gives st_e ks_e q) (FAcc q)).
      { intro q. unfold role_gives.
        rewrite count_of_learn_same by (apply learn_nodup; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks q)).
        rewrite count_of_learn_other by reflexivity; lia. }
      destruct c as [|[|?]]; [pose proof (Hrg_ge 0) | pose proof (Hrg_ge 1) | lia]; lia. }
    constructor; cbn [set_kn kn_all kn_lead kn_now kn_done kn_fence kn_env kn_px kn_init kn_rf];
      try exact (ksim_nodup_now_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_now_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
      try exact (ksim_fence _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
      try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_rf_ring _ _ _ _ _ _ Hks).
    + intro r; destruct (nat_in_list r [0; 1; 2]); [exact Hnd_kb | exact (ksim_nodup_all_b _ _ _ _ _ _ Hks r)].
    + intro r; destruct (nat_in_list r [0; 1; 2]); [exact Hnd_ke | exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r)].
    + intro r; destruct (nat_in_list r [0; 1; 2]); [exact Hnd_kb | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r)].
    + intro r; destruct (nat_in_list r [0; 1; 2]); [exact Hnd_ke | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r)].
    + intro r; destruct (nat_in_list r [0; 1; 2]);
        eapply know_le_step; [exact Hphi | exact Hcur_mono | exact Hle_k | exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ Hks r)].
    + intro r; destruct (nat_in_list r [0; 1; 2]);
        eapply know_le_step; [exact Hphi | exact Hcur_mono | exact Hle_k | exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ Hks r)].
    + intros c Hc; destruct c as [|[|?]]; [reflexivity | reflexivity | lia].
    + intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ Hks m)].
    + intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ Hks m)].
    + intro m; destruct (ksim_init _ _ _ _ _ _ Hks m) as [Hieq Hir]; split; [exact Hieq|].
      destruct (kn_init ks_b m) as [[[r e] n]|]; [|exact I].
      destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
    + intros c Hc. rewrite (Hepi_sl c Hc).
      assert (Hin : nat_in_list c [0; 1; 2] = true) by (destruct c as [|[|?]]; [reflexivity | reflexivity | lia]).
      rewrite Hin. destruct (ksim_epi_knows _ _ _ _ _ _ Hks c Hc) as [Hwr Hrds].
      pose proof (Hke_ge c Hc) as Hge. split.
      * destruct (sl_writer _ ) as [[q ew]|]; [|exact I]. destruct Hwr as [-> Hew]; split; [reflexivity | lia].
      * intros rr er Hri; destruct (Hrds rr er Hri) as [-> Her]; split; [reflexivity | lia].
  - (* ActFenceMbarInit pp_prod *)
    subst r. constructor; cbn;
      try exact (ksim_nodup_all_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_all_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_now_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_now_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
      try exact (ksim_cons_eq _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
      try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_rf_ring _ _ _ _ _ _ Hks).
    + intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ Hks r)].
    + intro r; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ Hks r)].
    + intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ Hks m)].
    + intro m; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ Hks m)].
    + intros r Hr; unfold upd; destruct (Nat.eqb_spec r pp_prod) as [-> | _];
        [f_equal; exact (ksim_fence _ _ _ _ _ _ Hks pp_prod ltac:(unfold pp_prod; lia)) | exact (ksim_fence _ _ _ _ _ _ Hks r Hr)].
    + intro m. destruct (ksim_init _ _ _ _ _ _ Hks m) as [Hieq Hir].
      rewrite Hieq. destruct (kn_init ks_b m) as [[[r0 e0] n0]|].
      * split; [reflexivity|]. destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
      * pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
        destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction; [|split; [reflexivity | exact I]].
        destruct Hmb as (_ & Hre & Hrb & _). rewrite Hre, Hrb, Nat.eqb_refl.
        unfold own_epoch. rewrite (esim_own_vc _ _ _ _ _ _ Hsim pp_prod).
        destruct (esim_other_id _ _ _ _ _ _ Hsim pp_prod ltac:(unfold pp_prod; lia)) as [Hid Hb].
        rewrite Hid, Hb, Nat.add_0_r, (ksim_fence _ _ _ _ _ _ Hks pp_prod ltac:(unfold pp_prod; lia)).
        split; [reflexivity | split; [reflexivity | exact (Hcur_mono pp_prod)]].
    + intros c Hc; rewrite (Hepi_sl c Hc); exact (ksim_epi_knows _ _ _ _ _ _ Hks c Hc).
  - (* ActMbarExpectTx pp_prod m tx true *)
    destruct Hba as [-> ->]. apply Hclose.
    constructor; cbn;
      try exact (ksim_nodup_all_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_all_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
      try exact (ksim_all _ _ _ _ _ _ Hks); try exact (ksim_lead _ _ _ _ _ _ Hks);
      try exact (ksim_cons_eq _ _ _ _ _ _ Hks); try exact (ksim_done _ _ _ _ _ _ Hks);
      try exact (ksim_fence _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
      try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_init _ _ _ _ _ _ Hks);
      try exact (ksim_rf_ring _ _ _ _ _ _ Hks); try exact (ksim_epi_knows _ _ _ _ _ _ Hks).
    + intro m0; unfold upd; destruct (m0 =? m); [apply know_join_nodup; exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m0)].
    + intro m0; unfold upd; destruct (m0 =? m); [apply know_join_nodup; exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m0)].
    + intro m0; unfold upd; destruct (m0 =? m); [|exact (ksim_now _ _ _ _ _ _ Hks m0)].
      apply know_le_join;
        [intro; apply (esim_mono _ _ _ _ _ _ Hsim)
        | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks pp_prod) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks pp_prod)
        | exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m)
        | exact (ksim_lead _ _ _ _ _ _ Hks pp_prod) | exact (ksim_now _ _ _ _ _ _ Hks m)].
  - (* ActMbarTmaComplete *)
    exact (Hclose m _ _ Hks).
  - (* ActMbarArrive r m cnt false *)
    destruct Hba as [Hr [_ ->]]. apply Hclose.
    constructor; cbn;
      try exact (ksim_nodup_all_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_all_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks);
      try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
      try exact (ksim_all _ _ _ _ _ _ Hks); try exact (ksim_lead _ _ _ _ _ _ Hks);
      try exact (ksim_cons_eq _ _ _ _ _ _ Hks); try exact (ksim_done _ _ _ _ _ _ Hks);
      try exact (ksim_fence _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
      try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_init _ _ _ _ _ _ Hks);
      try exact (ksim_rf_ring _ _ _ _ _ _ Hks); try exact (ksim_epi_knows _ _ _ _ _ _ Hks).
    + intro m0; unfold upd; destruct (m0 =? m); [apply know_join_nodup; exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m0)].
    + intro m0; unfold upd; destruct (m0 =? m); [apply know_join_nodup; exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m0)].
    + intro m0; unfold upd; destruct (m0 =? m); [|exact (ksim_now _ _ _ _ _ _ Hks m0)].
      apply know_le_join;
        [intro; apply (esim_mono _ _ _ _ _ _ Hsim)
        | apply role_gives_nodup; exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r)
        | apply role_gives_nodup; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r)
        | exact (ksim_nodup_now_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_now_e _ _ _ _ _ _ Hks m)
        | eapply know_le_role_gives; [exact Hsim | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r) | exact (ksim_fence _ _ _ _ _ _ Hks r) | exact (ksim_lead _ _ _ _ _ _ Hks r)]
        | exact (ksim_now _ _ _ _ _ _ Hks m)].
  - (* ActMbarTryWait *)
    destruct Hba as [[-> ->] | [Hr ->]].
    + (* producer el = true *)
      constructor; cbn;
        try exact (ksim_nodup_all_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_all_e _ _ _ _ _ _ Hks);
        try exact (ksim_nodup_now_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_now_e _ _ _ _ _ _ Hks);
        try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
        try exact (ksim_fence _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
        try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_rf_ring _ _ _ _ _ _ Hks).
      * intro r0; unfold upd; destruct (r0 =? pp_prod); [apply know_join_nodup; exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks pp_prod) | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? pp_prod); [apply know_join_nodup; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks pp_prod) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r0)].
      * intro r0; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? pp_prod);
          [eapply know_le_step; [exact Hphi | exact Hcur_mono | apply know_le_join;
            [intro; apply (esim_mono _ _ _ _ _ _ Hsim)
            | exact (ksim_nodup_done_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_done_e _ _ _ _ _ _ Hks m)
            | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks pp_prod) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks pp_prod)
            | exact (ksim_done _ _ _ _ _ _ Hks m) | exact (ksim_lead _ _ _ _ _ _ Hks pp_prod)]]
          | eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ Hks r0)]].
      * intros c Hc; unfold upd; rewrite (proj2 (Nat.eqb_neq c pp_prod) ltac:(unfold pp_prod; lia));
          exact (ksim_cons_eq _ _ _ _ _ _ Hks c Hc).
      * intro m0; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ Hks m0)].
      * intro m0; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ Hks m0)].
      * intro m0; destruct (ksim_init _ _ _ _ _ _ Hks m0) as [Hieq Hir]; split; [exact Hieq|].
        destruct (kn_init ks_b m0) as [[[r0 e0] n0]|]; [|exact I].
        destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
      * intros c Hc; rewrite (Hepi_sl c Hc); exact (ksim_epi_knows _ _ _ _ _ _ Hks c Hc).
    + (* consumer r < 2, el = false *)
      constructor; cbn;
        try exact (ksim_nodup_now_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_now_e _ _ _ _ _ _ Hks);
        try exact (ksim_nodup_done_b _ _ _ _ _ _ Hks); try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks);
        try exact (ksim_fence _ _ _ _ _ _ Hks); try exact (ksim_env _ _ _ _ _ _ Hks);
        try exact (ksim_px_ring _ _ _ _ _ _ Hks); try exact (ksim_rf_ring _ _ _ _ _ _ Hks).
      * intro r0; unfold upd; destruct (r0 =? r); [apply know_join_nodup; exact (ksim_nodup_all_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_all_b _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? r); [apply know_join_nodup; exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r) | exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? r); [apply know_join_nodup; exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? r); [apply know_join_nodup; exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r0)].
      * intro r0; unfold upd; destruct (r0 =? r);
          [eapply know_le_step; [exact Hphi | exact Hcur_mono | apply know_le_join;
            [intro; apply (esim_mono _ _ _ _ _ _ Hsim)
            | exact (ksim_nodup_done_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_done_e _ _ _ _ _ _ Hks m)
            | exact (ksim_nodup_all_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r)
            | exact (ksim_done _ _ _ _ _ _ Hks m) | exact (ksim_all _ _ _ _ _ _ Hks r)]]
          | eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_all _ _ _ _ _ _ Hks r0)]].
      * intro r0; unfold upd; destruct (r0 =? r);
          [eapply know_le_step; [exact Hphi | exact Hcur_mono | apply know_le_join;
            [intro; apply (esim_mono _ _ _ _ _ _ Hsim)
            | exact (ksim_nodup_done_b _ _ _ _ _ _ Hks m) | exact (ksim_nodup_done_e _ _ _ _ _ _ Hks m)
            | exact (ksim_nodup_lead_b _ _ _ _ _ _ Hks r) | exact (ksim_nodup_lead_e _ _ _ _ _ _ Hks r)
            | exact (ksim_done _ _ _ _ _ _ Hks m) | exact (ksim_lead _ _ _ _ _ _ Hks r)]]
          | eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_lead _ _ _ _ _ _ Hks r0)]].
      * intros c Hc; unfold upd; destruct (Nat.eqb_spec c r) as [-> | _];
          [rewrite (ksim_cons_eq _ _ _ _ _ _ Hks r Hr); reflexivity | exact (ksim_cons_eq _ _ _ _ _ _ Hks c Hc)].
      * intro m0; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_now _ _ _ _ _ _ Hks m0)].
      * intro m0; eapply know_le_step; [exact Hphi | exact Hcur_mono | exact (ksim_done _ _ _ _ _ _ Hks m0)].
      * intro m0; destruct (ksim_init _ _ _ _ _ _ Hks m0) as [Hieq Hir]; split; [exact Hieq|].
        destruct (kn_init ks_b m0) as [[[r0 e0] n0]|]; [|exact I].
        destruct Hir as [-> Hle]; split; [reflexivity | pose proof (Hcur_mono pp_prod); lia].
      * intros c Hc. rewrite (Hepi_sl c Hc). unfold upd.
        destruct (ksim_epi_knows _ _ _ _ _ _ Hks c Hc) as [Hwr Hrds].
        destruct (Nat.eqb_spec c r) as [-> | _]; [|split; assumption].
        assert (Hge : count_of (kn_all ks_e r) (FAcc r) <= count_of (know_join (kn_done ks_e m) (kn_all ks_e r)) (FAcc r)).
        { rewrite count_of_know_join by (try exact (ksim_nodup_done_e _ _ _ _ _ _ Hks m); exact (ksim_nodup_all_e _ _ _ _ _ _ Hks r)); lia. }
        split.
        -- destruct (sl_writer _) as [[q ew]|]; [|exact I]. destruct Hwr as [-> Hew]; split; [reflexivity | lia].
        -- intros rr er Hri; destruct (Hrds rr er Hri) as [-> Her]; split; [reflexivity | lia].
Qed.

Lemma quiet_sim : forall rp phi bump ph st_b st_e,
  epi_sim rp phi bump ph st_b st_e ->
  quiet st_e = quiet st_b.
Proof.
  intros rp phi bump ph st_b st_e Hsim.
  unfold quiet, tma_quiet. rewrite (esim_mbar_ids _ _ _ _ _ _ Hsim).
  induction (es_mbar_ids st_b) as [|m ms IH]; [reflexivity|].
  cbn [forallb]. rewrite IH. f_equal.
  pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
  destruct (es_mbars st_b m) as [mb_b|], (es_mbars st_e m) as [mb_e|]; try contradiction; try reflexivity.
  destruct Hmb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiss & Hcmp & _).
  rewrite Hiss, Hcmp; reflexivity.
Qed.

(** Lift a complete phased run of [pp_progs rp P] into a complete phased run of [pp_epi_progs rp P]. *)
Lemma base_ksched_sim : forall rp st_b ks_b p_b tr_b st_b_end p_b_end,
  know_sched st_b ks_b p_b tr_b st_b_end p_b_end ->
  (forall r, p_b_end r = []) ->
  quiet st_b_end = true ->
  forall phi bump st_e ks_e p_e,
    epi_sim rp phi bump (fun _ => 0) st_b st_e ->
    kstate_sim rp phi st_b st_e ks_b ks_e ->
    mb_slots_in_ring rp st_e ->
    prog_sim rp (fun _ => 0) p_b p_e ->
    exists tr_e st_e_end p_e_end,
      know_sched st_e ks_e p_e tr_e st_e_end p_e_end /\
      (forall r, p_e_end r = []) /\
      quiet st_e_end = true.
Proof.
  intros rp st_b ks_b p_b tr_b st_b_end p_b_end Hksch.
  induction Hksch; intros Hemp Hq phi bump st_e ks_e p_e Hsim Hks Hmr Hps.
  - (* KnowNil: drain any trailing epilogue blocks on consumers 0 and 1 *)
    destruct (drain_cons_epi_blocks rp phi bump st st_e ks ks_e p p_e 0 ltac:(lia) Hsim Hks Hmr Hps)
      as (tr0 & st0 & ks0 & b0 & p0 & Hk0 & Hoth0 & Hsim0 & Hks0 & Hmr0 & Hps0 & Hhd0).
    rewrite Hemp in Hhd0.
    destruct (drain_cons_epi_blocks rp phi b0 st st0 ks ks0 p p0 1 ltac:(lia) Hsim0 Hks0 Hmr0 Hps0)
      as (tr1 & st1 & ks1 & b1 & p1 & Hk1 & Hoth1 & Hsim1 & Hks1 & Hmr1 & Hps1 & Hhd1).
    rewrite Hemp in Hhd1.
    exists ((tr0 ++ tr1) ++ []), st1, p1.
    split; [eapply know_sched_to_app; [eapply know_sched_to_trans; [exact Hk0 | exact Hk1] | constructor] | split].
    + intro r. destruct (Nat.ltb_spec r 2) as [Hr2 | Hr2].
      * destruct r as [|[|?]]; [rewrite Hoth1 by lia; exact Hhd0 | exact Hhd1 | lia].
      * destruct Hps1 as (_ & Hoth & _). rewrite Hoth by exact Hr2. exact (Hemp r).
    + rewrite (quiet_sim _ _ _ _ _ _ Hsim1); exact Hq.
  - (* KnowCons *)
    destruct Hps as (Hba_all & Hoth & Hcons).
    assert (Hps_orig : prog_sim rp (fun _ => 0) p p_e) by (split; [exact Hba_all | split; [exact Hoth | exact Hcons]]).
    (* First drain any leading epilogue blocks blocking the ready base action [a], then execute [a]. *)
    inversion H as [r a0 rest Hpr Har | b ps n Hne Hall | ps n Hne Hall | m mb Emb Hlt]; subst.
    + (* ReadyRole r *)
      assert (Hba : pp_base_act rp a) by (apply (Hba_all r a); rewrite Hpr; left; reflexivity).
      destruct (Nat.ltb_spec r 2) as [Hr2 | Hr2].
      * (* Consumer base action: drain leading epilogue blocks on [r] first *)
        destruct (drain_cons_epi_blocks rp phi bump st st_e ks ks_e p p_e r Hr2 Hsim Hks Hmr Hps_orig)
          as (tr_d & st_d & ks_d & b_d & p_d & Hkd & _ & Hsim_d & Hks_d & Hmr_d & Hps_d & Hhd_d).
        rewrite Hpr in Hhd_d. destruct Hhd_d as [le_d [Hpd_r Hins_d]].
        assert (Hrd_e : bridge_ready st_d p_d a (set_prog p_d r le_d))
          by (eapply ReadyRole; [exact Hpd_r | exact Har]).
        destruct (base_step_sim rp phi b_d (fun _ => 0) st st_d a Hsim_d Hba) as (_ & _ & Hsim_b).
        destruct (Hsim_b st1 H0) as (st1_e & phi' & bump' & Hstep_e & Hsim1 & Hphi').
        assert (Hnm_e : needs_met st_d ks_d a = true)
          by (eapply base_needs_met_sim; [exact Hsim_d | exact Hks_d | exact Hba | exact H1]).
        assert (Hks1 : kstate_sim rp phi' st1 st1_e (teach st st1 ks a) (teach st_d st1_e ks_d a))
          by (eapply base_teach_sim; [exact Hsim_d | exact Hsim1 | exact Hphi' | exact Hks_d | exact Hmr_d | exact Hba | exact H0 | exact Hstep_e]).
        assert (Hmr1 : mb_slots_in_ring rp st1_e)
          by (eapply mb_slots_in_ring_base_step; [exact Hba | exact Hmr_d | exact Hstep_e]).
        assert (Hps1 : prog_sim rp (fun _ => 0) (set_prog p r rest) (set_prog p_d r le_d)).
        { destruct Hps_d as (D1 & D2 & D3). split; [|split].
          - intros r0 a0 Hin; unfold set_prog in Hin; destruct (Nat.eqb_spec r0 r) as [-> | _];
              [apply (D1 r a0); rewrite Hpr; right; exact Hin | exact (D1 r0 a0 Hin)].
          - intros r0 Hr0; unfold set_prog; rewrite !(proj2 (Nat.eqb_neq r0 r) ltac:(lia)); exact (D2 r0 Hr0).
          - intros c Hc; destruct (Nat.eqb_spec c r) as [-> | Hne].
            + split; [lia | cbn; unfold set_prog; rewrite !Nat.eqb_refl; exact Hins_d].
            + unfold set_prog; rewrite !(proj2 (Nat.eqb_neq c r) Hne); exact (D3 c Hc). }
        destruct (IHHksch Hemp Hq phi' bump' st1_e (teach st_d st1_e ks_d a) (set_prog p_d r le_d) Hsim1 Hks1 Hmr1 Hps1)
          as (tr_rest & st_end & p_end & Hk_rest & Hemp_end & Hq_end).
        exists (tr_d ++ (a, act_phase st_d a) :: tr_rest), st_end, p_end.
        split; [eapply know_sched_to_app; [exact Hkd | econstructor; [exact Hrd_e | exact Hstep_e | exact Hnm_e | exact Hk_rest]] | split; assumption].
      * (* Non-consumer base action r >= 2: directly ready! *)
        assert (Hrd_e : bridge_ready st_e p_e a (set_prog p_e r rest))
          by (eapply ReadyRole; [rewrite (Hoth r Hr2); exact Hpr | exact Har]).
        destruct (base_step_sim rp phi bump (fun _ => 0) st st_e a Hsim Hba) as (_ & _ & Hsim_b).
        destruct (Hsim_b st1 H0) as (st1_e & phi' & bump' & Hstep_e & Hsim1 & Hphi').
        assert (Hnm_e : needs_met st_e ks_e a = true)
          by (eapply base_needs_met_sim; [exact Hsim | exact Hks | exact Hba | exact H1]).
        assert (Hks1 : kstate_sim rp phi' st1 st1_e (teach st st1 ks a) (teach st_e st1_e ks_e a))
          by (eapply base_teach_sim; [exact Hsim | exact Hsim1 | exact Hphi' | exact Hks | exact Hmr | exact Hba | exact H0 | exact Hstep_e]).
        assert (Hmr1 : mb_slots_in_ring rp st1_e)
          by (eapply mb_slots_in_ring_base_step; [exact Hba | exact Hmr | exact Hstep_e]).
        assert (Hps1 : prog_sim rp (fun _ => 0) (set_prog p r rest) (set_prog p_e r rest)).
        { split; [|split].
          - intros r0 a0 Hin; unfold set_prog in Hin; destruct (Nat.eqb_spec r0 r) as [-> | _];
              [apply (Hba_all r a0); rewrite Hpr; right; exact Hin | exact (Hba_all r0 a0 Hin)].
          - intros r0 Hr0; unfold set_prog; destruct (Nat.eqb_spec r0 r) as [-> | _]; [reflexivity | exact (Hoth r0 Hr0)].
          - intros c Hc; unfold set_prog; rewrite !(proj2 (Nat.eqb_neq c r) ltac:(lia)); exact (Hcons c Hc). }
        destruct (IHHksch Hemp Hq phi' bump' st1_e (teach st_e st1_e ks_e a) (set_prog p_e r rest) Hsim1 Hks1 Hmr1 Hps1)
          as (tr_rest & st_end & p_end & Hk_rest & Hemp_end & Hq_end).
        exists ((a, act_phase st_e a) :: tr_rest), st_end, p_end.
        split; [econstructor; [exact Hrd_e | exact Hstep_e | exact Hnm_e | exact Hk_rest] | split; assumption].
    + (* ReadyBar *)
      destruct ps as [|r0 ps_rest]; [contradiction|].
      destruct (Hall r0 ltac:(left; reflexivity)) as [rest0 Hr0].
      assert (Hba : pp_base_act rp (ActBarSync b (r0 :: ps_rest) n))
        by (apply (Hba_all r0 _); rewrite Hr0; left; reflexivity).
      destruct Hba as (-> & Hps_eq & ->). rewrite Hps_eq in *.
      destruct (Hall 0 ltac:(left; reflexivity)) as [rb0 Hrb0].
      destruct (Hall 1 ltac:(right; left; reflexivity)) as [rb1 Hrb1].
      destruct (Hall 2 ltac:(right; right; left; reflexivity)) as [rb2 Hrb2].
      (* Drain consumer 0 then consumer 1 *)
      destruct (drain_cons_epi_blocks rp phi bump st st_e ks ks_e p p_e 0 ltac:(lia) Hsim Hks Hmr Hps_orig)
        as (tr0 & st0 & ks0 & b0 & p0 & Hk0 & Hoth0 & Hsim0 & Hks0 & Hmr0 & Hps0 & Hhd0).
      rewrite Hrb0 in Hhd0. destruct Hhd0 as [le0 [Hp0_0 Hins0]].
      destruct (drain_cons_epi_blocks rp phi b0 st st0 ks ks0 p p0 1 ltac:(lia) Hsim0 Hks0 Hmr0 Hps0)
        as (tr1 & st1_d & ks1_d & b1 & p1_d & Hk1 & Hoth1 & Hsim1_d & Hks1_d & Hmr1_d & Hps1_d & Hhd1).
      rewrite Hrb1 in Hhd1. destruct Hhd1 as [le1 [Hp1_1 Hins1]].
      assert (Hp1_0 : p1_d 0 = ActBarSync 0 [0; 1; 2] 384 :: le0) by (rewrite Hoth1 by lia; exact Hp0_0).
      assert (Hp1_2 : p1_d 2 = ActBarSync 0 [0; 1; 2] 384 :: rb2)
        by (destruct Hps1_d as (_ & D2 & _); rewrite D2 by lia; exact Hrb2).
      assert (Hrd_e : bridge_ready st1_d p1_d (ActBarSync 0 [0; 1; 2] 384) (pass_barrier p1_d [0; 1; 2])).
      { apply ReadyBar; [discriminate|].
        intros r [<- | [<- | [<- | []]]]; [exists le0; exact Hp1_0 | exists le1; exact Hp1_1 | exists rb2; exact Hp1_2]. }
      assert (Hba_bar : pp_base_act rp (ActBarSync 0 [0; 1; 2] 384)) by (cbn; repeat split; reflexivity).
      destruct (base_step_sim rp phi b1 (fun _ => 0) st st1_d (ActBarSync 0 [0; 1; 2] 384) Hsim1_d Hba_bar)
        as (_ & _ & Hsim_b).
      destruct (Hsim_b st1 H0) as (st1_e & phi' & bump' & Hstep_e & Hsim1 & Hphi').
      assert (Hks1 : kstate_sim rp phi' st1 st1_e (teach st st1 ks (ActBarSync 0 [0; 1; 2] 384))
                       (teach st1_d st1_e ks1_d (ActBarSync 0 [0; 1; 2] 384)))
        by (eapply base_teach_sim; [exact Hsim1_d | exact Hsim1 | exact Hphi' | exact Hks1_d | exact Hmr1_d | exact Hba_bar | exact H0 | exact Hstep_e]).
      assert (Hmr1 : mb_slots_in_ring rp st1_e)
        by (eapply mb_slots_in_ring_base_step; [exact Hba_bar | exact Hmr1_d | exact Hstep_e]).
      assert (Hps1 : prog_sim rp (fun _ => 0) (pass_barrier p [0; 1; 2]) (pass_barrier p1_d [0; 1; 2])).
      { destruct Hps1_d as (D1 & D2 & D3). split; [|split].
        - intros r a0 Hin; unfold pass_barrier in Hin.
          destruct (nat_in_list r [0; 1; 2]) eqn:Ein; [|exact (D1 r a0 Hin)].
          apply nat_in_list_true_iff in Ein; destruct Ein as [<- | [<- | [<- | []]]];
            [rewrite Hrb0 in Hin; apply (D1 0 a0); rewrite Hrb0; right; exact Hin
            | rewrite Hrb1 in Hin; apply (D1 1 a0); rewrite Hrb1; right; exact Hin
            | rewrite Hrb2 in Hin; apply (D1 2 a0); rewrite Hrb2; right; exact Hin].
        - intros r Hr2; unfold pass_barrier; rewrite D2 by exact Hr2; reflexivity.
        - intros c Hc; unfold pass_barrier.
          destruct c as [|[|?]]; [| |lia].
          + cbn [nat_in_list]. rewrite Hrb0, Hp1_0; cbn [tl]; split; [lia | exact Hins0].
          + cbn [nat_in_list]. rewrite Hrb1, Hp1_1; cbn [tl]; split; [lia | exact Hins1]. }
      destruct (IHHksch Hemp Hq phi' bump' st1_e (teach st1_d st1_e ks1_d (ActBarSync 0 [0; 1; 2] 384))
                  (pass_barrier p1_d [0; 1; 2]) Hsim1 Hks1 Hmr1 Hps1)
        as (tr_rest & st_end & p_end & Hk_rest & Hemp_end & Hq_end).
      exists ((tr0 ++ tr1) ++ (ActBarSync 0 [0; 1; 2] 384, act_phase st1_d (ActBarSync 0 [0; 1; 2] 384)) :: tr_rest), st_end, p_end.
      split; [eapply know_sched_to_app; [eapply know_sched_to_trans; [exact Hk0 | exact Hk1]
             | econstructor; [exact Hrd_e | exact Hstep_e | reflexivity | exact Hk_rest]] | split; assumption].
    + (* ReadyCluster: impossible in base ping-pong *)
      destruct ps as [|r0 ps_rest]; [contradiction|].
      destruct (Hall r0 ltac:(left; reflexivity)) as [rest0 Hr0].
      exfalso; apply (Hba_all r0 (ActClusterSync (r0 :: ps_rest) n)); rewrite Hr0; left; reflexivity.
    + (* ReadyTma *)
      pose proof (esim_mbars _ _ _ _ _ _ Hsim m) as Hmb.
      rewrite Emb in Hmb. destruct (es_mbars st_e m) as [mb_e|] eqn:Embe; [|contradiction].
      destruct Hmb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hiss & Hcmp & _).
      assert (Hrd_e : bridge_ready st_e p_e (ActMbarTmaComplete m) p_e)
        by (eapply ReadyTma; [exact Embe | lia]).
      destruct (base_step_sim rp phi bump (fun _ => 0) st st_e (ActMbarTmaComplete m) Hsim I) as (_ & _ & Hsim_b).
      destruct (Hsim_b st1 H0) as (st1_e & phi' & bump' & Hstep_e & Hsim1 & Hphi').
      assert (Hks1 : kstate_sim rp phi' st1 st1_e (teach st st1 ks (ActMbarTmaComplete m))
                       (teach st_e st1_e ks_e (ActMbarTmaComplete m)))
        by (eapply base_teach_sim; [exact Hsim | exact Hsim1 | exact Hphi' | exact Hks | exact Hmr | exact I | exact H0 | exact Hstep_e]).
      assert (Hmr1 : mb_slots_in_ring rp st1_e)
        by exact (mb_slots_in_ring_base_step rp st_e st1_e (ActMbarTmaComplete m) I Hmr Hstep_e).
      destruct (IHHksch Hemp Hq phi' bump' st1_e (teach st_e st1_e ks_e (ActMbarTmaComplete m)) p_e Hsim1 Hks1 Hmr1 Hps_orig)
        as (tr_rest & st_end & p_end & Hk_rest & Hemp_end & Hq_end).
      exists ((ActMbarTmaComplete m, act_phase st_e (ActMbarTmaComplete m)) :: tr_rest), st_end, p_end.
      split; [econstructor; [exact Hrd_e | exact Hstep_e | reflexivity | exact Hk_rest] | split; assumption].
Qed.

(** Deadlock-freedom and phased completeness ([thread_phased]) for the extended
    ping-pong kernel with [stmatrix] + TMA-store epilogue. *)
Theorem pp_epi_program_phased : forall rp P,
  pp_ring_wf rp -> pp_program_ok rp P ->
  thread_phased (pp_epi_st0 rp) (pp_epi_progs rp P).
Proof.
  intros rp P Hwf Hpok.
  destruct (pp_program_phased rp P Hwf Hpok) as (tr_b & st_b_end & p_b_end & Hksch & Hemp & Hq).
  assert (Hmr0 : mb_slots_in_ring rp (pp_epi_st0 rp)) by (intros m mb Emb; discriminate).
  destruct (base_ksched_sim rp (pp_st0 rp) kstate0 (pp_progs rp P) tr_b st_b_end p_b_end
              Hksch Hemp Hq (fun _ n => n) (fun _ => 0) (pp_epi_st0 rp) kstate0 (pp_epi_progs rp P)
              (epi_sim_init rp) (kstate_sim_init rp) Hmr0 (prog_sim_init rp P Hwf Hpok))
    as (tr_e & st_e_end & p_e_end & Hks_e & Hemp_e & Hq_e).
  exists tr_e, st_e_end, p_e_end. repeat split; assumption.
Qed.

(** ** Main Companion Soundness Theorem *)

(** Non-invasive companion soundness theorem for Ping-Pong [wgmma] kernels extended
    with [stmatrix.m8n8.x4] -> [fence.proxy.async.shared::cta] -> [cp.async.bulk.tensor]
    TMA store -> [cp.async.bulk.wait_group.read 0] in each consumer warpgroup's
    epilogue phase ([ppt_epi]):
    1. Arbitrary-interleaving race-freedom ([bridge_safe]);
    2. Deadlock-free complete phased execution ([thread_phased]);
    3. Private consumer epilogue slots are mutually disjoint and disjoint from every
       stage slot in the TMA input ring;
    4. Every [stmatrix.m8n8.x4] write inside a consumer warp is intra-warp write-race-free. *)
Theorem pingpong_stmatrix_tma_epilogue_sound : forall rp P,
  pp_ring_wf rp -> pp_program_ok rp P ->
  bridge_safe (pp_epi_st0 rp) (pp_epi_progs rp P) /\
  thread_phased (pp_epi_st0 rp) (pp_epi_progs rp P) /\
  (pp_epi_slot rp 0 <> pp_epi_slot rp 1 /\
   forall c s, c < 2 -> s < ppr_R rp -> ~ In (pp_epi_slot rp c) (ppr_stage_slots rp s)) /\
  (forall trans row_ptrs l1 r1 h1 l2 r2 h2,
     stmatrix_row_ptrs_valid StMatrixX4 row_ptrs ->
     l1 < 32 -> r1 < 4 -> h1 < 2 ->
     l2 < 32 -> r2 < 4 -> h2 < 2 ->
     (l1, r1, h1) <> (l2, r2, h2) ->
     (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
             stmatrix_write_addr trans row_ptrs l2 r2 h2) >= 2)%Z).
Proof.
  intros rp P Hwf Hpok.
  split; [exact (pp_epi_program_safe rp P Hwf Hpok) |
  split; [exact (pp_epi_program_phased rp P Hwf Hpok) |
  split; [exact (pp_epi_slots_disjoint_from_ring rp Hwf) |]]].
  exact pp_epi_stmatrix_no_write_race.
Qed.
