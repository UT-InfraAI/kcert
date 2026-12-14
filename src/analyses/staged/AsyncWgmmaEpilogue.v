(** * [WgmmaTwoRing] with a Modelled Epilogue (KCert #1649)

    [wgmma_two_ring_program] ends with the consumers' [wgmma.wait_group 0] +
    [bar.sync 1, 256]: the accumulators are never written out.  This file
    appends a single-tile epilogue and proves the whole-program theorems of
    [AsyncWgmmaFullProgram.v] for the extended program.

    1. Program.  [wgmma_two_ring_epilogue_program R ...] is
       [AsyncSeq (wgmma_two_ring_program R ...) wgmma_epilogue_stmt]: after
       the role split closes, both consumer warpgroups ([%is_cons_wg]) run
       - [llvm.store] of their accumulator fragment into the output staging
         buffer [6]: consumer 0 into stage 0 (slot [3 * R + 6]), consumer 1
         into stage 1 (slot [3 * R + 7]); the two halves are disjoint slots,
         since a shared slot would need a barrier between the two writes
         ([slot_writable_by] requires the previous writer to happen before);
       - [fence.proxy.async] (it only promotes the issuing role's own
         generic writes, so each consumer fences its own half);
       - [bar.sync 1, 256] (the consumer barrier, bound to
         [([RoleCons0; RoleCons1], 256)]): orders consumer 1's write before
         consumer 0's bulk store;
       - under the elected [%is_c0_lead] (one thread of consumer 0): two
         TMA bulk tensor stores ([cp.async.bulk.tensor.global.shared.cta]),
         one per half, then [cp.async.bulk.commit_group] and
         [cp.async.bulk.wait_group.read 0].  Bulk async-groups are
         per-thread state, so the issuing thread itself commits and waits;
         the wait releases both halves ([OwnerBulkStore] -> [OwnerNone]) and
         drains the bulk queue, which [conc_complete] requires.
       The staging buffer [6] is buffer [3 + 3] of the existing operand
       region layout ([wgmma_ring_cfg] / [wgmma_ring_spec]: depth 2, base
       [3 * R + 2 * (6 - 3)]), so the slot layout grows parametrically from
       [3 * R + 6] to [3 * R + 8] slots ([wgmma_epi_init_state]) with no
       change to the configuration.

    2. Main phase by simulation.  The extended state is the original state
       widened to [3 * R + 8] slots ([st_widen]).  Every action that is
       well-formed in the narrow state steps identically in the wide state
       as long as the two extra slots are untouched ([core_widen],
       [outcome_widen]), and every step of the original program keeps them
       empty ([step_keeps_empty]).  While both consumers are still in the
       original program, every concurrent step of the extended per-role
       programs is a step of the original ones and back ([lift_step],
       [lower_step]); the original whole-program invariant [wgmma_full_inv]
       therefore carries over ([epi_main_inv]).

    3. Epilogue phase.  When the consumers finish the original program the
       original state is final ([wgmma_full_inv_final]: the producer is done,
       every TMA has completed, every role is drained).  [epi_phase_inv]
       describes the nine remaining steps; [epi_phase_step] proves it
       inductive, error-free and deadlock-free.

    4. Theorems.  [wgmma_two_ring_epilogue_program_no_err] and
       [wgmma_two_ring_epilogue_program_complete]: for every [R >= 2] and
       every chunk count, every interleaving of the projected program from
       [wgmma_epi_init_state R] is error-free, every reachable state is
       complete or can step, every run has at most
       [60 * total + 2 * R + 19] steps, and a complete (drained) state is
       reachable.  [wgmma_epi_bulk_store_ordered]: whenever consumer 0 can
       issue a bulk store of a staging half, that half carries [VisBoth]
       (its writer fenced it) and its writer's epoch is in consumer 0's
       clock (barrier-ordered).  [wgmma_epi_acc_not_in_flight]: whenever a
       consumer is about to store its staging half, none of its registers is
       in flight, so its accumulator read is safe. *)

From Stdlib Require Import Arith Bool List Lia String ZArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker
  AsyncCpAsyncRing AsyncWgmmaTwoRingBase
  AsyncWgmmaTwoRingCons0 AsyncWgmmaTwoRingCons1 AsyncComposites AsyncProjection
  AsyncWgmmaProgram AsyncWgmmaFullProgram AsyncOpConsistency.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** 1. The Epilogue Program and Its Projection *)

Section EpilogueProgram.
  Local Open Scope string_scope.

  Definition wgmma_epilogue_stmt : async_mlir_stmt :=
    AsyncRoleIf "%is_cons_wg" [RoleCons0; RoleCons1] false
      (async_seq
         [ AsyncRoleIf "%is_c0" [RoleCons0] false
             (AsyncSmemStore "%out_c0" "%ptr_out0" (mk_smem_slot_ref 6 0) 16)
             (Some (AsyncSmemStore "%out_c1" "%ptr_out1" (mk_smem_slot_ref 6 1) 16));
           AsyncNvvm (NvvmFenceProxyAsync "cta");
           AsyncNvvm (NvvmNamedBarrier "%bar1" "%c256" 1 256);
           AsyncRoleIf "%is_c0_lead" [RoleCons0] true
             (async_seq
                [ AsyncNvvm (NvvmCpAsyncBulkTensorStore "%tmap_c" (mk_smem_slot_ref 6 0) ["%n"; "%m0"]);
                  AsyncNvvm (NvvmCpAsyncBulkTensorStore "%tmap_c" (mk_smem_slot_ref 6 1) ["%n"; "%m1"]);
                  AsyncNvvm NvvmCpAsyncBulkCommitGroup;
                  AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 true) ])
             None ])
      None.

  Definition wgmma_two_ring_epilogue_program (R tma_a0 tma_a1 tma_b : nat) : async_mlir_stmt :=
    AsyncSeq (wgmma_two_ring_program R tma_a0 tma_a1 tma_b) wgmma_epilogue_stmt.

End EpilogueProgram.

Section EpilogueProjection.

  (** Slot layout [3 * R + 8]: the original [3 * R + 6] slots plus the
      output staging halves [3 * R + 6] (consumer 0) and [3 * R + 7]
      (consumer 1). *)
  Definition wgmma_epi_init_state (R : nat) : epoch_state :=
    init_epoch_state 3 (3 * R + 8) wgmma_threads.

  Definition wgmma_bar1 : epoch_action := ActBarSync 1 [RoleCons0; RoleCons1] 256.

  Definition epi0_acts (R : nat) : list epoch_action :=
    [ ActGenericWrite RoleCons0 (3 * R + 6);
      ActFenceProxyAsync RoleCons0 false;
      wgmma_bar1;
      ActBulkStoreIssue RoleCons0 [3 * R + 6];
      ActBulkStoreIssue RoleCons0 [3 * R + 7];
      ActBulkCommit RoleCons0;
      ActBulkWait RoleCons0 0 ].

  Definition epi1_acts (R : nat) : list epoch_action :=
    [ ActGenericWrite RoleCons1 (3 * R + 7);
      ActFenceProxyAsync RoleCons1 false;
      wgmma_bar1 ].

  (** Appends the epilogue traces to the consumers' programs. *)
  Definition epi_att (R : nat) (lp l0 l1 : list epoch_action) : role_pcs :=
    [ (RoleProd, lp); (RoleCons0, (l0 ++ epi0_acts R)%list); (RoleCons1, (l1 ++ epi1_acts R)%list) ].

  Definition wgmma_epi_program_pcs (R tma_a0 tma_a1 tma_b total : nat) : role_pcs :=
    stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
      wgmma_roles wgmma_roles false 0 (wgmma_two_ring_epilogue_program R tma_a0 tma_a1 tma_b).

  Lemma wgmma_epilogue_straight : stmt_straight wgmma_epilogue_stmt.
  Proof. cbn. tauto. Qed.

  Lemma wgmma_epilogue_trace : forall R r,
    stmt_role_trace (wgmma_ring_cfg R) r wgmma_roles false 0 wgmma_epilogue_stmt =
    if r =? RoleCons0 then epi0_acts R
    else if r =? RoleCons1 then epi1_acts R else [].
  Proof.
    intros R r. unfold wgmma_epilogue_stmt, async_seq, wgmma_ring_cfg, epi0_acts, epi1_acts, wgmma_bar1.
    destruct r as [|[|[|r]]]; cbn; try reflexivity; repeat (f_equal; try lia).
  Qed.

  Lemma stmt_trace_seq : forall T bo tc cfg roles el it p s1 s2,
    stmt_trace T bo tc cfg roles el it p (AsyncSeq s1 s2) =
    stmt_trace T bo tc cfg roles el it (p ++ [0]) s1 ++ stmt_trace T bo tc cfg roles el it (p ++ [1]) s2.
  Proof. reflexivity. Qed.

  Lemma map_wgmma_roles : forall A (f : role_id -> A),
    map f wgmma_roles = [f RoleProd; f RoleCons0; f RoleCons1].
  Proof. reflexivity. Qed.

  Theorem wgmma_epi_program_proj : forall R tma_a0 tma_a1 tma_b total,
    R >= 2 ->
    wgmma_epi_program_pcs R tma_a0 tma_a1 tma_b total =
    epi_att R (prod_init_acts R ++ flat_map (prod_chunk_acts R) (seq 0 total))%list
      (wgmma_bar0 :: flat_map (cons0_chunk_acts R) (seq 0 total) ++ cons0_drain_acts)%list
      (wgmma_bar0 :: flat_map (cons1_chunk_acts R) (seq 0 total) ++ cons1_drain_acts)%list.
  Proof.
    intros R a0 a1 b total HR.
    pose proof (wgmma_full_program_proj R a0 a1 b total HR) as Hf.
    unfold wgmma_full_program_pcs, stmt_role_pcs, pcs_of in Hf.
    unfold wgmma_epi_program_pcs, stmt_role_pcs, pcs_of, wgmma_two_ring_epilogue_program.
    rewrite stmt_trace_seq.
    rewrite (stmt_trace_const_path (wgmma_two_ring_program R a0 a1 b) _ _ _ _ _ _ _ _ []).
    rewrite (stmt_trace_const_path wgmma_epilogue_stmt _ _ _ _ _ _ _ _ []).
    set (tr := stmt_trace wgmma_threads (fun _ : list nat => false) (fun _ : list nat => total)
                 (wgmma_ring_cfg R) wgmma_roles false 0 [] (wgmma_two_ring_program R a0 a1 b)) in *.
    clearbody tr.
    unfold wgmma_roles in Hf. cbn [map] in Hf |- *.
    rewrite map_wgmma_roles. cbv beta.
    rewrite !proj_role_app.
    rewrite !(proj_trace_straight _ _ _ _ _ wgmma_epilogue_stmt) by exact wgmma_epilogue_straight.
    rewrite !wgmma_epilogue_trace.
    unfold wgmma_full_conc_pcs, wgmma_init_pcs in Hf.
    injection Hf as H0 H1 H2.
    rewrite H0, H1, H2. cbn [Nat.eqb RoleProd RoleCons0 RoleCons1].
    unfold epi_att. rewrite app_nil_r. reflexivity.
  Qed.

End EpilogueProjection.

(** ** 2. Widening the Slot Count *)

Section Widen.

  Definition st_widen (N : nat) (st : epoch_state) : epoch_state :=
    mk_epoch_state (es_n_roles st) N (es_role_threads st) (es_roles st) (es_slots st)
      (es_mbars st) (es_mbar_ids st) (es_bars st) (es_syncs st) (es_unfenced st).
  Lemma widen_set_unfenced : forall N st l,
    set_unfenced (st_widen N st) l = st_widen N (set_unfenced st l).
  Proof. reflexivity. Qed.

  Lemma widen_reads_fenced : forall N st, slot_reads_fenced (st_widen N st) = slot_reads_fenced st.
  Proof. reflexivity. Qed.
  Lemma widen_store_fenced : forall N st, slot_store_fenced (st_widen N st) = slot_store_fenced st.
  Proof. reflexivity. Qed.

  Lemma widen_upd_role : forall N st r rs,
    upd_role (st_widen N st) r rs = st_widen N (upd_role st r rs).
  Proof. reflexivity. Qed.
  Lemma widen_upd_slot : forall N st s sl,
    upd_slot (st_widen N st) s sl = st_widen N (upd_slot st s sl).
  Proof. reflexivity. Qed.
  Lemma widen_upd_mbar : forall N st m mb,
    upd_mbar (st_widen N st) m mb = st_widen N (upd_mbar st m mb).
  Proof. reflexivity. Qed.
  Lemma widen_upd_bar : forall N st b br,
    upd_bar (st_widen N st) b br = st_widen N (upd_bar st b br).
  Proof. reflexivity. Qed.

  Lemma fold_widen : forall A (f : epoch_state -> A -> epoch_state) N l st,
    (forall acc x, f (st_widen N acc) x = st_widen N (f acc x)) ->
    fold_left f l (st_widen N st) = st_widen N (fold_left f l st).
  Proof.
    intros A f N l. induction l as [|x l IH]; intros st Hf; cbn; [reflexivity|].
    rewrite Hf. apply IH. exact Hf.
  Qed.

  Ltac wproj N st :=
    change (es_roles (st_widen N st)) with (es_roles st) in *;
    change (es_slots (st_widen N st)) with (es_slots st) in *;
    change (es_mbars (st_widen N st)) with (es_mbars st) in *;
    change (es_bars (st_widen N st)) with (es_bars st) in *;
    change (es_syncs (st_widen N st)) with (es_syncs st) in *;
    change (es_unfenced (st_widen N st)) with (es_unfenced st) in *;
    change (es_role_threads (st_widen N st)) with (es_role_threads st) in *;
    change (es_n_roles (st_widen N st)) with (es_n_roles st) in *;
    change (es_mbar_ids (st_widen N st)) with (es_mbar_ids st) in *;
    change (role_env (st_widen N st)) with (role_env st) in *;
    change (tma_quiet (st_widen N st)) with (tma_quiet st) in *.

  Ltac widen_body :=
    let acc := fresh "acc" in let x := fresh "x" in
    intros acc x; unfold st_widen, upd_slot, upd_role, upd_mbar, upd_bar; cbn;
    repeat (match goal with |- context [match ?y with _ => _ end] => destruct y end);
    reflexivity.

  Lemma mbar_maybe_complete_widen : forall N st m mb,
    mbar_maybe_complete (st_widen N st) m mb = st_widen N (mbar_maybe_complete st m mb).
  Proof.
    intros N st m mb. unfold mbar_maybe_complete. wproj N st.
    destruct (_ && _ && _); [|apply widen_upd_mbar].
    cbv zeta. rewrite widen_upd_role, widen_upd_mbar.
    apply fold_widen. widen_body.
  Qed.

  Lemma bar_sync_apply_widen : forall N st ps,
    bar_sync_apply (st_widen N st) ps = st_widen N (bar_sync_apply st ps).
  Proof.
    intros N st ps. unfold bar_sync_apply. cbv zeta.
    change (log_sync (st_widen N st) ps) with (st_widen N (log_sync st ps)).
    rewrite fold_widen by widen_body.
    rewrite fold_widen by widen_body.
    reflexivity.
  Qed.

  Lemma bar_bind_widen : forall N st b ps n,
    bar_bind (st_widen N st) b ps n = st_widen N (bar_bind st b ps n).
  Proof. intros. unfold bar_bind. wproj N st. destruct (es_bars st b); reflexivity. Qed.

  (** The fence over the narrow slots, then over the extra slots, which it
      leaves alone because none of them holds a generic write. *)
  Lemma fence_fold_extra : forall (f : epoch_state -> nat -> epoch_state) l st,
    (forall acc x s, x <> s -> es_slots (f acc x) s = es_slots acc s) ->
    (forall acc x, sl_proxy (es_slots acc x) <> VisGeneric -> f acc x = acc) ->
    (forall x, In x l -> sl_proxy (es_slots st x) <> VisGeneric) ->
    NoDup l ->
    fold_left f l st = st.
  Proof.
    intros f l. induction l as [|x l IH]; intros st Hoth Hid Hnv Hnd; cbn; [reflexivity|].
    inversion Hnd as [|? ? Hnx Hnd']; subst.
    rewrite (Hid st x (Hnv x (or_introl eq_refl))).
    apply IH; auto. intros y Hy. apply Hnv. right. exact Hy.
  Qed.

  Lemma core_widen : forall st a N,
    es_n_slots st <= N ->
    (forall s, es_n_slots st <= s < N -> sl_proxy (es_slots st s) <> VisGeneric) ->
    epoch_step_core (st_widen N st) a = option_map (st_widen N) (epoch_step_core st a).
  Proof.
    intros st a N HN Hext.
    destruct a; cbn [epoch_step_core]; wproj N st;
      change (bar_ok (st_widen N st)) with (bar_ok st);
      rewrite ?widen_reads_fenced, ?widen_store_fenced;
      try (repeat (match goal with |- context [match ?y with _ => _ end] =>
                     match y with
                     | context [fold_left] => fail 1
                     | _ => destruct y
                     end end);
           cbn [option_map];
           rewrite ?widen_set_unfenced, ?widen_upd_role, ?widen_upd_slot, ?widen_upd_mbar, ?widen_upd_bar,
             ?bar_bind_widen, ?bar_sync_apply_widen, ?mbar_maybe_complete_widen;
           try reflexivity;
           (rewrite fold_widen by widen_body); reflexivity).
    (* [ActFenceProxyAsync r false]: the fold over [seq 0 N] is the fold over the
       narrow slots followed by a no-op over the extra ones. *)
    destruct elected; [reflexivity|]. cbn [option_map]. f_equal. rewrite <- widen_set_unfenced. f_equal.
    pose proof (fence_proxy_async_fold_spec r (rs_vc (es_roles st r)) (seq 0 (es_n_slots st)) st)
      as Hspec. cbv zeta in Hspec.
    match goal with |- fold_left ?f _ _ = _ => set (F := f) in * end.
    change (es_n_slots (st_widen N st)) with N.
    replace N with (es_n_slots st + (N - es_n_slots st)) at 1 by lia.
    rewrite seq_app, fold_left_app, Nat.add_0_l.
    rewrite fold_widen by (unfold F; widen_body).
    destruct Hspec as (_ & _ & _ & _ & _ & Hsl).
    apply fence_fold_extra.
    - intros acc x s0 Hne. unfold F. cbv beta.
      destruct (sl_proxy (es_slots acc x)); try reflexivity.
      destruct (sl_writer (es_slots acc x)) as [[wr we]|]; try reflexivity.
      destruct (_ && _); [|reflexivity].
      unfold st_widen, upd_slot; cbn. destruct (Nat.eqb_spec s0 x); [congruence | reflexivity].
    - intros acc x Hnv. unfold F. cbv beta.
      destruct (sl_proxy (es_slots acc x)); try reflexivity. contradiction.
    - intros x Hx. apply in_seq in Hx. cbn [es_slots st_widen].
      destruct (Hsl x) as (_ & _ & _ & _ & Hn & _).
      rewrite Hn; apply Hext; lia.
    - apply seq_NoDup.
  Qed.

  Lemma forallb_slot_ok_widen : forall N st l,
    es_n_slots st <= N ->
    forallb (slot_ok st) l = true -> forallb (slot_ok (st_widen N st)) l = true.
  Proof.
    intros N st l HN H. rewrite forallb_forall in *. intros x Hx.
    specialize (H x Hx). unfold slot_ok in *. cbn [es_n_slots st_widen].
    apply Nat.ltb_lt in H. apply Nat.ltb_lt. lia.
  Qed.

  Lemma act_wf_widen : forall N st a,
    es_n_slots st <= N -> act_wf st a = true -> act_wf (st_widen N st) a = true.
  Proof.
    intros N st a HN H. apply act_wf_split in H as [Hl Hs].
    apply act_wf_split. split; [exact Hl|].
    destruct a; cbn [act_shape_ok] in *;
      change (role_ok (st_widen N st)) with (role_ok st);
      change (role_wg_okb (st_widen N st)) with (role_wg_okb st);
      change (role_threads_sum (st_widen N st)) with (role_threads_sum st);
      repeat match goal with
             | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
             end;
      repeat (apply andb_true_intro; split); try assumption; try reflexivity;
      try (apply forallb_slot_ok_widen; assumption);
      try (unfold slot_ok in *; cbn [es_n_slots st_widen];
           apply Nat.ltb_lt; match goal with H : (_ <? es_n_slots st) = true |- _ =>
                                apply Nat.ltb_lt in H end; lia).
    all: unfold role_wg_okb in *;
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
      assumption.
  Qed.

  Definition outcome_map (f : epoch_state -> epoch_state) (o : step_outcome) : step_outcome :=
    match o with
    | StepOk s => StepOk (f s)
    | StepBlocked => StepBlocked
    | StepErr => StepErr
    end.

  Lemma outcome_widen : forall st a N,
    es_n_slots st <= N ->
    (forall s, es_n_slots st <= s < N -> sl_proxy (es_slots st s) <> VisGeneric) ->
    act_wf st a = true ->
    epoch_step_outcome (st_widen N st) a = outcome_map (st_widen N) (epoch_step_outcome st a).
  Proof.
    intros st a N HN Hext Hwf.
    unfold epoch_step_outcome. rewrite (act_wf_widen N st a HN Hwf), Hwf. cbn [negb].
    destruct a;
      try (rewrite (core_widen st _ N HN Hext); destruct (epoch_step_core st _); reflexivity).
    wproj N st.
    destruct (es_mbars st m) as [mb|]; [|reflexivity].
    destruct (mbar_visible_to _ _ _); [|reflexivity].
    destruct (Bool.eqb _ _); [reflexivity|].
    destruct (mb_phase mb); [reflexivity|].
    destruct (mb_completed_vcs mb _); [|reflexivity].
    rewrite widen_upd_role. reflexivity.
  Qed.

End Widen.

(** ** 3. Steps Keep the Extra Slots Empty *)

Section KeepEmpty.

  Lemma fold_keeps_slot : forall A (f : epoch_state -> A -> epoch_state) l st s
      (P : slot_record -> Prop),
    (forall acc x, In x l -> P (es_slots acc s) -> P (es_slots (f acc x) s)) ->
    P (es_slots st s) -> P (es_slots (fold_left f l st) s).
  Proof.
    intros A f l. induction l as [|x l IH]; intros st s P Hf H; cbn; [exact H|].
    apply IH; [intros acc y Hy; apply Hf; right; exact Hy | apply Hf; [left; reflexivity | exact H]].
  Qed.

  Lemma mbar_maybe_complete_keeps_empty : forall st m mb s,
    es_slots st s = empty_slot_record ->
    es_slots (mbar_maybe_complete st m mb) s = empty_slot_record.
  Proof.
    intros st m mb s H. unfold mbar_maybe_complete.
    destruct (_ && _ && _); [|exact H]. cbv zeta.
    apply (fold_keeps_slot _ _ _ _ s (fun sl => sl = empty_slot_record)); [|exact H].
    intros acc x _ Hp. cbv beta zeta.
    destruct (Nat.eq_dec x s) as [->|Hne].
    - rewrite Hp. exact Hp.
    - destruct (sl_owner (es_slots acc x)); try exact Hp.
      destruct (_ && _); [rewrite upd_slot_other by congruence|]; exact Hp.
  Qed.

  Lemma bar_sync_apply_slots : forall st ps, es_slots (bar_sync_apply st ps) = es_slots st.
  Proof.
    intros st ps. unfold bar_sync_apply. cbv zeta.
    assert (Hf : forall (f : epoch_state -> role_id -> epoch_state) l st0,
               (forall acc x, es_slots (f acc x) = es_slots acc) ->
               es_slots (fold_left f l st0) = es_slots st0).
    { intros f l. induction l as [|x l IH]; intros st0 H; cbn; [reflexivity|].
      rewrite IH by exact H. apply H. }
    rewrite Hf by reflexivity. rewrite Hf by reflexivity. reflexivity.
  Qed.

  Lemma bar_bind_slots : forall st b ps n, es_slots (bar_bind st b ps n) = es_slots st.
  Proof. intros. unfold bar_bind. destruct (es_bars st b); reflexivity. Qed.

  Lemma forallb_slot_ok_in : forall st l x,
    forallb (slot_ok st) l = true -> In x l -> x < es_n_slots st.
  Proof.
    intros st l x H Hx. rewrite forallb_forall in H. apply Nat.ltb_lt. exact (H x Hx).
  Qed.

  Lemma in_firstn_l : forall A n (l : list A) x, In x (firstn n l) -> In x l.
  Proof.
    intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H.
  Qed.

  Ltac bound_close Hn Hww :=
    exfalso;
    first
      [ match goal with
        | Hx : In ?s (seq _ _) |- _ => apply in_seq in Hx; lia
        end
      | match goal with
        | Hf : forallb (slot_ok ?st) ?l = true, Hx : In ?s ?l |- _ =>
            pose proof (forallb_slot_ok_in _ _ _ Hf Hx); lia
        end
      | match goal with
        | Hx : In ?s (List.concat (map wg_smem_slots (firstn _ _))) |- _ =>
            apply in_concat in Hx as [l0 [Hl0 Hsl0]];
            apply in_map_iff in Hl0 as [g0 [<- Hg0]];
            apply in_firstn_l in Hg0;
            pose proof (Hww _ _ eq_refl g0 _ Hg0 Hsl0); lia
        end ].

  Ltac keep_body Hn Hww :=
    let acc := fresh "acc" in let x := fresh "x" in
    let Hx := fresh "Hx" in let Hp := fresh "Hp" in let Hne := fresh "Hne" in
    intros acc x Hx Hp; cbv beta zeta;
    match goal with |- es_slots _ ?s = _ =>
      destruct (Nat.eq_dec x s) as [->|Hne];
      [ rewrite Hp; cbn;
        repeat (match goal with |- context [if ?y then _ else _] => destruct y end);
        first [ exact Hp | bound_close Hn Hww ]
      | repeat (match goal with |- context [match ?y with _ => _ end] => destruct y end);
        try exact Hp; rewrite upd_slot_other by congruence; exact Hp ]
    end.

  (** A successful step leaves an empty slot beyond the declared slot count
      empty, provided a [wgmma.wait_group] retires no group touching it. *)
  Lemma step_keeps_empty : forall st a st' s,
    epoch_step st a = Some st' ->
    es_n_slots st <= s ->
    es_slots st s = empty_slot_record ->
    (forall r k, a = ActWgmmaWait r k ->
       forall g x, In g (rs_wgmma_queue (es_roles st r)) -> In x (wg_smem_slots g) ->
       x < es_n_slots st) ->
    es_slots st' s = empty_slot_record.
  Proof.
    intros st a st' s Hs Hn He Hww.
    pose proof (epoch_step_wf _ _ _ Hs) as Hwf. rewrite epoch_step_unfold_wf in Hs by exact Hwf.
    apply act_wf_split in Hwf as [_ Hsh].
    destruct a; cbn [epoch_step_core act_shape_ok] in Hs, Hsh;
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
      repeat match type of Hs with
      | (if ?c then _ else _) = Some _ => destruct c; try discriminate
      | match ?x with Some _ => _ | None => _ end = Some _ => destruct x; try discriminate
      | match ?x with [] => _ | _ :: _ => _ end = Some _ => destruct x; try discriminate
      | match ?x with 0 => _ | S _ => _ end = Some _ => destruct x; try discriminate
      | match sl_owner ?x with _ => _ end = Some _ => destruct (sl_owner x); try discriminate
      end;
      inversion Hs; subst; clear Hs;
      rewrite ?bar_sync_apply_slots, ?bar_bind_slots;
      try apply mbar_maybe_complete_keeps_empty;
      try exact He.
    all: try (match goal with Hk : slot_ok ?stx ?s0 = true |- _ =>
                unfold slot_ok in Hk; apply Nat.ltb_lt in Hk;
                rewrite upd_slot_other by lia; exact He end).
    all: try (apply (fold_keeps_slot _ _ _ _ s (fun sl => sl = empty_slot_record));
              [ keep_body Hn Hww | cbn [es_slots upd_role upd_mbar set_unfenced]; exact He ]).
  Qed.

End KeepEmpty.

(** ** 4. The Original Program Ends in a Final State *)

Section FinalState.

  Lemma raw_final : forall R total pg p_pc c0_pc c1_pc st s,
    R >= 1 -> s < R -> pg <= total ->
    wgmma_raw_slot_inv R total pg p_pc total c0_pc c1_pc st s ->
    (pg < total -> s = pg mod R -> False) /\
    (pg = total -> exists fm em, es_mbars st s = Some fm /\ es_mbars st (R + s) = Some em /\
        mb_completed_tmas fm = mb_issued_tmas fm /\ mb_completed_tmas em = mb_issued_tmas em).
  Proof.
    intros R total pg p_pc c0_pc c1_pc st s HR Hs Hpg Hraw.
    destruct Hraw as [fm [em [Efm [Eem [F1 [F2 [F3 [Fv0 [Fv1 [E1 [E2 [E3 [Ev0 [Ev1
      [O1 [O2 [Oc0 [Oc1 [O3 [O4 [Em1 [Em2 [Em3 [Em4 [Em5 [Em6 [Ec0 [Ec1 [Hwr Hcases]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    unfold cons0_arrived_cycles, cons1_arrived_cycles, prod_started_cycles in *.
    rewrite Nat.ltb_irrefl in O1, O2, O4, Em1, Hcases, Ec0, Ec1.
    cbn [andb] in O1, O2, O4, Em1, Hcases. rewrite !Nat.add_0_r in O1, O2, O4, Em1, Hcases.
    split.
    - intros Hlt ->.
      pose proof (ring_slot_phase_mono R (S pg) total (pg mod R) ltac:(lia) Hs ltac:(lia)) as Hm.
      rewrite ring_slot_phase_step_same in Hm by lia.
      rewrite ring_slot_phase_current in O3, O4, Hcases by lia.
      rewrite (proj2 (Nat.ltb_lt pg total) Hlt), Nat.eqb_refl in O3, O4, Hcases.
      cbn [andb] in O3, O4, Hcases.
      destruct (1 <=? p_pc) eqn:Ep; cbn in O3, O4, Hcases.
      + apply Nat.leb_le in Ep.
        destruct Hcases as [(Hph & _ & _ & _ & _ & _ & Hn & _) | (ph & Hps & Hph & _)].
        * apply Hn. split_and; [lia | reflexivity | lia].
        * lia.
      + lia.
    - intros ->. exists fm, em. split_and; [exact Efm | exact Eem | | lia].
      rewrite Nat.ltb_irrefl in Hcases. cbn [andb] in Hcases. rewrite Nat.add_0_r in Hcases.
      destruct Hcases as [(Hph & _ & _ & Hi & Hc & _) | (ph & Hps & Hph & _)]; lia.
  Qed.

  (** Facts of a final state of the original program. *)
  Definition wgmma_final_facts (R : nat) (st : epoch_state) : Prop :=
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\ es_role_threads st = wgmma_threads /\
    tmas_drained st /\ wgmma_bars_ok st /\
    role_drained (es_roles st RoleProd) /\ role_drained (es_roles st RoleCons0) /\
    role_drained (es_roles st RoleCons1).

  Lemma cons0_tail_nil : forall R total g c0_pc,
    cons0_tail R total g c0_pc = [] -> g >= total /\ c0_pc >= 2.
  Proof.
    intros R total g c0_pc H. unfold cons0_tail in H.
    destruct (g <? total) eqn:E.
    - apply app_eq_nil in H as [_ H]. apply app_eq_nil in H as [_ H]. discriminate.
    - apply Nat.ltb_ge in E. split; [exact E|].
      destruct c0_pc as [|[|c]]; [discriminate | discriminate | lia].
  Qed.

  Lemma cons1_tail_nil : forall R total g c1_pc,
    cons1_tail R total g c1_pc = [] -> g >= total /\ c1_pc >= 2.
  Proof.
    intros R total g c1_pc H. unfold cons1_tail in H.
    destruct (g <? total) eqn:E.
    - apply app_eq_nil in H as [_ H]. apply app_eq_nil in H as [_ H]. discriminate.
    - apply Nat.ltb_ge in E. split; [exact E|].
      destruct c1_pc as [|[|c]]; [discriminate | discriminate | lia].
  Qed.

  Theorem wgmma_full_inv_final : forall R total st lp l0 l1,
    R >= 2 ->
    wgmma_full_inv R total st [(RoleProd, lp); (RoleCons0, l0); (RoleCons1, l1)] ->
    l0 = [] \/ l1 = [] ->
    lp = [] /\ l0 = [] /\ l1 = [] /\ wgmma_final_facts R st.
  Proof.
    intros R total st lp l0 l1 HR Hinv Hnil.
    destruct Hinv as [Hi | Hm].
    - exfalso.
      destruct Hi as [(j & _ & _ & Hp) | [(j & _ & _ & Hp) | (_ & Hp)]];
        unfold wgmma_init_pcs in Hp; injection Hp as _ H0 H1;
        destruct Hnil as [-> | ->]; discriminate.
    - destruct Hm as [(pg & p_pc & g & c0_pc & c1_pc & Hpg & Hg & Hppc_lt & Hppc_eq & Hg_lt & Hg_eq &
                      Hpcs & Hnr & Hns & Hth & Hmb_hi & Hraw & Hop & Hunf) [Hbars Hdr]].
      injection Hpcs as Hlp Hl0 Hl1.
      assert (Hgt : g = total /\ c0_pc = 2 /\ c1_pc = 2).
      { destruct Hnil as [-> | ->].
        - destruct (cons0_tail_nil _ _ _ _ (eq_sym Hl0)) as [H1 H2].
          assert (g = total) by lia. subst g. destruct (Hg_eq eq_refl) as (A & B & C). lia.
        - destruct (cons1_tail_nil _ _ _ _ (eq_sym Hl1)) as [H1 H2].
          assert (g = total) by lia. subst g. destruct (Hg_eq eq_refl) as (A & B & C). lia. }
      destruct Hgt as (-> & -> & ->).
      assert (Hpgt : pg = total).
      { destruct (Nat.lt_ge_cases pg total) as [Hlt|]; [|lia]. exfalso.
        pose proof (Nat.mod_upper_bound pg R ltac:(lia)) as Hs.
        exact (proj1 (raw_final R total pg p_pc 2 2 st (pg mod R) ltac:(lia) Hs Hpg (Hraw _ Hs)) Hlt eq_refl). }
      subst pg. rewrite (Hppc_eq eq_refl) in *.
      assert (Hb : (total <? total) = false) by apply Nat.ltb_irrefl.
      unfold wgmma_op_ring_inv in Hop; cbv zeta in Hop; rewrite Hb in Hop;
        cbn [andb Nat.eqb] in Hop;
        destruct Hop as (P1 & P2 & P3 & P4 & _ & _ & P7 & P8 & _).
      split_and.
      + subst lp. unfold prod_tail. rewrite Hb. reflexivity.
      + subst l0. unfold cons0_tail. rewrite Hb. reflexivity.
      + subst l1. unfold cons1_tail. rewrite Hb. reflexivity.
      + unfold wgmma_final_facts. split_and; try assumption.
        * intros m mb Hmb.
          destruct (Nat.lt_ge_cases m R) as [HmR|HmR].
          -- destruct (proj2 (raw_final R total total 0 2 2 st m ltac:(lia) HmR ltac:(lia) (Hraw m HmR)) eq_refl)
               as (fm & em & Hf & _ & Hc & _).
             rewrite Hf in Hmb. injection Hmb as <-. exact Hc.
          -- destruct (Nat.lt_ge_cases m (2 * R)) as [Hm2|Hm2].
             ++ destruct (proj2 (raw_final R total total 0 2 2 st (m - R) ltac:(lia) ltac:(lia) ltac:(lia)
                                   (Hraw (m - R) ltac:(lia))) eq_refl)
                  as (fm & em & _ & He & _ & Hc).
                replace (R + (m - R)) with m in He by lia.
                rewrite He in Hmb. injection Hmb as <-. exact Hc.
             ++ rewrite (Hmb_hi m Hm2) in Hmb. discriminate.
        * destruct (Hdr RoleProd) as (D1 & D2 & D3 & D4 & D5).
          destruct (D5 eq_refl) as (E1 & E2 & E3). repeat split; assumption.
        * destruct (Hdr RoleCons0) as (D1 & D2 & D3 & D4 & _). repeat split; assumption.
        * destruct (Hdr RoleCons1) as (D1 & D2 & D3 & D4 & _). repeat split; assumption.
  Qed.

End FinalState.

(** ** 5. Main Phase: Lifting Steps of the Original Program *)

Section Lift.

  Definition small_pcs (lp l0 l1 : list epoch_action) : role_pcs :=
    [(RoleProd, lp); (RoleCons0, l0); (RoleCons1, l1)].

  Definition extra_empty (R : nat) (st : epoch_state) : Prop :=
    es_slots st (3 * R + 6) = empty_slot_record /\ es_slots st (3 * R + 7) = empty_slot_record.

  Lemma extra_not_generic : forall R st,
    es_n_slots st = 3 * R + 6 -> extra_empty R st ->
    forall s, es_n_slots st <= s < 3 * R + 8 -> sl_proxy (es_slots st s) <> VisGeneric.
  Proof.
    intros R st Hn [H6 H7] s Hs. rewrite Hn in Hs.
    assert (s = 3 * R + 6 \/ s = 3 * R + 7) as [-> | ->] by lia;
      [rewrite H6 | rewrite H7]; discriminate.
  Qed.

  Lemma outcome_not_err_wf : forall st a,
    epoch_step_outcome st a <> StepErr -> act_wf st a = true.
  Proof.
    intros st a H. unfold epoch_step_outcome in H.
    destruct (act_wf st a); [reflexivity | exfalso; apply H; reflexivity].
  Qed.

  Lemma lookup_att : forall R lp l0 l1 r,
    lookup_pc r (epi_att R lp l0 l1) =
    match r with
    | 0 => Some lp | 1 => Some (l0 ++ epi0_acts R) | 2 => Some (l1 ++ epi1_acts R) | _ => None
    end.
  Proof. intros R lp l0 l1 [|[|[|r]]]; reflexivity. Qed.

  Lemma lookup_small : forall lp l0 l1 r,
    lookup_pc r (small_pcs lp l0 l1) =
    match r with 0 => Some lp | 1 => Some l0 | 2 => Some l1 | _ => None end.
  Proof. intros lp l0 l1 [|[|[|r]]]; reflexivity. Qed.

  (** Heads agree while both consumers are in the original program. *)
  Lemma head_att : forall R lp l0 l1 r act rest,
    l0 <> [] -> l1 <> [] ->
    lookup_pc r (epi_att R lp l0 l1) = Some (act :: rest) ->
    exists rest_s lp' l0' l1',
      lookup_pc r (small_pcs lp l0 l1) = Some (act :: rest_s) /\
      update_pc r rest_s (small_pcs lp l0 l1) = small_pcs lp' l0' l1' /\
      update_pc r rest (epi_att R lp l0 l1) = epi_att R lp' l0' l1'.
  Proof.
    intros R lp l0 l1 r act rest H0 H1 H. rewrite lookup_att in H.
    destruct r as [|[|[|r]]]; try discriminate; injection H as H.
    - subst lp. exists rest, rest, l0, l1. split_and; reflexivity.
    - destruct l0 as [|a0 l0']; [contradiction|]. injection H as -> <-.
      exists l0', lp, l0', l1. split_and; reflexivity.
    - destruct l1 as [|a1 l1']; [contradiction|]. injection H as -> <-.
      exists l1', lp, l0, l1'. split_and; reflexivity.
  Qed.

  Lemma head_small : forall R lp l0 l1 r act rest_s,
    lookup_pc r (small_pcs lp l0 l1) = Some (act :: rest_s) ->
    exists rest lp' l0' l1',
      lookup_pc r (epi_att R lp l0 l1) = Some (act :: rest) /\
      update_pc r rest_s (small_pcs lp l0 l1) = small_pcs lp' l0' l1' /\
      update_pc r rest (epi_att R lp l0 l1) = epi_att R lp' l0' l1'.
  Proof.
    intros R lp l0 l1 r act rest_s H. rewrite lookup_small in H.
    destruct r as [|[|[|r]]]; try discriminate; injection H as ->.
    - exists rest_s, rest_s, l0, l1. split_and; reflexivity.
    - exists (rest_s ++ epi0_acts R), lp, rest_s, l1. split_and; reflexivity.
    - exists (rest_s ++ epi1_acts R), lp, l0, rest_s. split_and; reflexivity.
  Qed.

  Lemma barrier_att_iff : forall R lp l0 l1 b ps th,
    l0 <> [] -> l1 <> [] ->
    (all_at_barrier b ps th (epi_att R lp l0 l1) <-> all_at_barrier b ps th (small_pcs lp l0 l1)).
  Proof.
    intros R lp l0 l1 b ps th H0 H1.
    destruct l0 as [|a0 l0']; [contradiction|]. destruct l1 as [|a1 l1']; [contradiction|].
    unfold all_at_barrier. split; intros H r Hr; destruct (H r Hr) as [rest Hl];
      rewrite ?lookup_att, ?lookup_small in Hl |- *;
      destruct r as [|[|[|r]]]; try discriminate; injection Hl as Hl;
      try (subst; eexists; reflexivity);
      cbn [app] in *; injection Hl as -> _; eexists; reflexivity.
  Qed.

  Lemma advance_att : forall R lp l0 l1 ps,
    l0 <> [] -> l1 <> [] ->
    exists lp' l0' l1',
      advance_barrier_pcs ps (small_pcs lp l0 l1) = small_pcs lp' l0' l1' /\
      advance_barrier_pcs ps (epi_att R lp l0 l1) = epi_att R lp' l0' l1'.
  Proof.
    intros R lp l0 l1 ps H0 H1.
    destruct l0 as [|a0 l0']; [contradiction|]. destruct l1 as [|a1 l1']; [contradiction|].
    unfold small_pcs, epi_att. cbn [advance_barrier_pcs app].
    eexists _, _, _. split; [reflexivity|].
    destruct (nat_in_list RoleCons0 ps), (nat_in_list RoleCons1 ps); reflexivity.
  Qed.

  Definition epi_N (R : nat) : nat := 3 * R + 8.

  (** Every concurrent step of the extended programs from a widened state is
      a step of the original programs (and errors are excluded with them). *)
  Lemma lift_step : forall R stS lp l0 l1 o,
    l0 <> [] -> l1 <> [] ->
    es_n_slots stS = 3 * R + 6 -> extra_empty R stS ->
    ~ conc_step stS (small_pcs lp l0 l1) ConcErr ->
    conc_step (st_widen (epi_N R) stS) (epi_att R lp l0 l1) o ->
    o <> ConcErr /\
    (forall stB' pcsB', o = ConcOk stB' pcsB' ->
       exists stS' lp' l0' l1',
         conc_step stS (small_pcs lp l0 l1) (ConcOk stS' (small_pcs lp' l0' l1')) /\
         stB' = st_widen (epi_N R) stS' /\ pcsB' = epi_att R lp' l0' l1').
  Proof.
    intros R stS lp l0 l1 o H0 H1 Hn Hx Hne Hs.
    pose proof (extra_not_generic R stS Hn Hx) as Hng.
    assert (HN : es_n_slots stS <= epi_N R) by (unfold epi_N; lia).
    assert (Hout : forall a, epoch_step_outcome stS a <> StepErr ->
              epoch_step_outcome (st_widen (epi_N R) stS) a =
              outcome_map (st_widen (epi_N R)) (epoch_step_outcome stS a))
      by (intros a Ha; apply outcome_widen; [exact HN | exact Hng | apply outcome_not_err_wf; exact Ha]).
    inversion Hs as [? ? r act rest st1 Hlk Hla Hok
                    | ? ? r act rest Hlk Hla Hok
                    | ? ? r act rest Hlk Hla Hok
                    | ? ? b ps th st1 Hpne Hall Hok
                    | ? ? b ps th Hpne Hall Hok
                    | ? ? m mb st1 Hmb Hlt Hok
                    | ? ? m mb Hmb Hlt Hok]; subst.
    - destruct (head_att R lp l0 l1 r act rest H0 H1 Hlk) as (rs & lp' & l0' & l1' & Hl & Hu & Hu').
      assert (Hse : epoch_step_outcome stS act <> StepErr)
        by (intros He; apply Hne; eapply ConcStepLocalErr; eassumption).
      rewrite (Hout act Hse) in Hok.
      destruct (epoch_step_outcome stS act) as [stS'| |] eqn:E; cbn in Hok; try discriminate.
      injection Hok as <-. split; [discriminate|]. intros stB' pcsB' Heq. injection Heq as <- <-.
      exists stS', lp', l0', l1'. split_and; [| reflexivity | exact Hu'].
      rewrite <- Hu. eapply ConcStepLocalOk; eassumption.
    - split; [discriminate | intros; discriminate].
    - exfalso. destruct (head_att R lp l0 l1 r act rest H0 H1 Hlk) as (rs & lp' & l0' & l1' & Hl & _).
      assert (Hse : epoch_step_outcome stS act <> StepErr)
        by (intros He; apply Hne; eapply ConcStepLocalErr; eassumption).
      rewrite (Hout act Hse) in Hok. destruct (epoch_step_outcome stS act) eqn:E; try discriminate; exact (Hse eq_refl).
    - apply (barrier_att_iff R lp l0 l1 b ps th H0 H1) in Hall.
      assert (Hse : epoch_step_outcome stS (ActBarSync b ps th) <> StepErr)
        by (intros He; apply Hne; eapply ConcStepBarrierErr; eassumption).
      rewrite (Hout _ Hse) in Hok.
      destruct (epoch_step_outcome stS (ActBarSync b ps th)) as [stS'| |] eqn:E; cbn in Hok; try discriminate.
      injection Hok as <-. split; [discriminate|]. intros stB' pcsB' Heq. injection Heq as <- <-.
      destruct (advance_att R lp l0 l1 ps H0 H1) as (lp' & l0' & l1' & Ha & Ha').
      exists stS', lp', l0', l1'. split_and; [| reflexivity | exact Ha'].
      rewrite <- Ha. eapply ConcStepBarrierOk; eassumption.
    - exfalso. apply (barrier_att_iff R lp l0 l1 b ps th H0 H1) in Hall.
      assert (Hse : epoch_step_outcome stS (ActBarSync b ps th) <> StepErr)
        by (intros He; apply Hne; eapply ConcStepBarrierErr; eassumption).
      rewrite (Hout _ Hse) in Hok. destruct (epoch_step_outcome stS _) eqn:E; try discriminate; exact (Hse eq_refl).
    - change (es_mbars (st_widen (epi_N R) stS)) with (es_mbars stS) in Hmb.
      assert (Hse : epoch_step_outcome stS (ActMbarTmaComplete m) <> StepErr)
        by (intros He; apply Hne; eapply ConcStepEnvTmaErr; eassumption).
      rewrite (Hout _ Hse) in Hok.
      destruct (epoch_step_outcome stS (ActMbarTmaComplete m)) as [stS'| |] eqn:E; cbn in Hok; try discriminate.
      injection Hok as <-. split; [discriminate|]. intros stB' pcsB' Heq. injection Heq as <- <-.
      exists stS', lp, l0, l1. split_and; [| reflexivity | reflexivity].
      eapply ConcStepEnvTmaOk; eassumption.
    - exfalso. change (es_mbars (st_widen (epi_N R) stS)) with (es_mbars stS) in Hmb.
      assert (Hse : epoch_step_outcome stS (ActMbarTmaComplete m) <> StepErr)
        by (intros He; apply Hne; eapply ConcStepEnvTmaErr; eassumption).
      rewrite (Hout _ Hse) in Hok. destruct (epoch_step_outcome stS _) eqn:E; try discriminate; exact (Hse eq_refl).
  Qed.

  (** Every [ConcOk] step of the original programs is one of the extended
      programs. *)
  Lemma lower_step : forall R stS lp l0 l1 stS' pcsS',
    es_n_slots stS = 3 * R + 6 -> extra_empty R stS ->
    conc_step stS (small_pcs lp l0 l1) (ConcOk stS' pcsS') ->
    l0 <> [] -> l1 <> [] ->
    exists pcsB', conc_step (st_widen (epi_N R) stS) (epi_att R lp l0 l1)
                    (ConcOk (st_widen (epi_N R) stS') pcsB').
  Proof.
    intros R stS lp l0 l1 stS' pcsS' Hn Hx Hs H0 H1.
    pose proof (extra_not_generic R stS Hn Hx) as Hng.
    assert (HN : es_n_slots stS <= epi_N R) by (unfold epi_N; lia).
    assert (Hout : forall a st1, epoch_step_outcome stS a = StepOk st1 ->
              epoch_step_outcome (st_widen (epi_N R) stS) a = StepOk (st_widen (epi_N R) st1)).
    { intros a st1 Ha. rewrite outcome_widen; [rewrite Ha; reflexivity | exact HN | exact Hng |].
      apply outcome_not_err_wf. rewrite Ha. discriminate. }
    inversion Hs as [? ? r act rest st1 Hlk Hla Hok
                    | | | ? ? b ps th st1 Hpne Hall Hok
                    | | ? ? m mb st1 Hmb Hlt Hok | ]; subst.
    - destruct (head_small R lp l0 l1 r act rest Hlk) as (rest' & lp' & l0' & l1' & Hl & _ & _).
      eexists. eapply ConcStepLocalOk; [exact Hl | exact Hla | exact (Hout _ _ Hok)].
    - apply (barrier_att_iff R lp l0 l1 b ps th H0 H1) in Hall.
      eexists. eapply ConcStepBarrierOk; [exact Hpne | exact Hall | exact (Hout _ _ Hok)].
    - eexists. eapply ConcStepEnvTmaOk; [exact Hmb | exact Hlt | exact (Hout _ _ Hok)].
  Qed.

End Lift.

(** ** 6. Epilogue Phase *)

Section EpiPhase.

  Definition epi_bulk_pending (R k0 : nat) : list slot_id :=
    if k0 =? 4 then [3 * R + 6] else if k0 =? 5 then [3 * R + 7; 3 * R + 6] else [].

  Definition epi_bulk_queue (R k0 : nat) : list (list slot_id) :=
    if k0 =? 6 then [[3 * R + 7; 3 * R + 6]] else [].

  (** State after [k0] epilogue actions of consumer 0 and [k1] of consumer 1. *)
  Definition epi_state_ok (R k0 k1 : nat) (st : epoch_state) : Prop :=
    let rs0 := es_roles st RoleCons0 in
    let rs1 := es_roles st RoleCons1 in
    let s0 := es_slots st (3 * R + 6) in
    let s1 := es_slots st (3 * R + 7) in
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 8 /\ es_role_threads st = wgmma_threads /\
    tmas_drained st /\
    (es_bars st 1 = None \/ es_bars st 1 = Some ([RoleCons0; RoleCons1], 256)) /\
    role_drained (es_roles st RoleProd) /\ role_drained rs1 /\
    rs_cp_queue rs0 = [] /\ rs_cp_pending rs0 = [] /\ rs_wgmma_queue rs0 = [] /\
    rs_wgmma_pending_smem rs0 = [] /\ rs_wgmma_pending_regs rs0 = [] /\
    rs_bulk_queue rs0 = epi_bulk_queue R k0 /\ rs_bulk_pending rs0 = epi_bulk_pending R k0 /\
    (k0 = 0 -> s0 = empty_slot_record) /\
    (1 <= k0 -> exists e0, sl_writer s0 = Some (RoleCons0, e0) /\ e0 <= rs_vc rs0 RoleCons0 /\
        sl_proxy s0 = (if k0 =? 1 then VisGeneric else VisBoth) /\
        sl_owner s0 = (if (4 <=? k0) && (k0 <=? 6) then OwnerBulkStore RoleCons0 else OwnerNone)) /\
    (k1 = 0 -> s1 = empty_slot_record) /\
    (1 <= k1 -> exists e1, sl_writer s1 = Some (RoleCons1, e1) /\ e1 <= rs_vc rs1 RoleCons1 /\
        (3 <= k0 -> e1 <= rs_vc rs0 RoleCons1) /\
        sl_proxy s1 = (if k1 =? 1 then VisGeneric else VisBoth) /\
        sl_owner s1 = (if (5 <=? k0) && (k0 <=? 6) then OwnerBulkStore RoleCons0 else OwnerNone)).

  Definition epi_k_ok (k0 k1 : nat) : Prop :=
    k0 <= 7 /\ k1 <= 3 /\ ((k0 <= 2 /\ k1 <= 2) \/ (3 <= k0 /\ k1 = 3)).

  Definition epi_pcs (R k0 k1 : nat) : role_pcs :=
    [ (RoleProd, []); (RoleCons0, skipn k0 (epi0_acts R)); (RoleCons1, skipn k1 (epi1_acts R)) ].

  Definition epi_phase_inv (R : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    exists k0 k1, epi_k_ok k0 k1 /\ pcs = epi_pcs R k0 k1 /\ epi_state_ok R k0 k1 st.

  Lemma eqb_76 : forall R, (3 * R + 7 =? 3 * R + 6) = false.
  Proof. intros R. apply Nat.eqb_neq. lia. Qed.
  Lemma eqb_67 : forall R, (3 * R + 6 =? 3 * R + 7) = false.
  Proof. intros R. apply Nat.eqb_neq. lia. Qed.

  Lemma cons_eq_inv : forall A (x y : A) l m, x :: l = y :: m -> x = y /\ l = m.
  Proof. intros A x y l m H. injection H as -> ->. split; reflexivity. Qed.

  Lemma slot_writable_empty : forall vc, slot_writable_by vc empty_slot_record = true.
  Proof. reflexivity. Qed.

  Ltac epi_wf Hnr Hns Hth :=
    apply (act_wf_of_layout _ _ 3 wgmma_threads Hnr Hth eq_refl);
    cbn [act_shape_ok forallb]; unfold role_ok, slot_ok; rewrite ?Hnr, ?Hns;
    repeat (apply andb_true_intro; split); try reflexivity; apply Nat.ltb_lt; lia.

  Ltac epi_post :=
    cbn [es_n_roles es_n_slots es_role_threads es_roles es_slots es_mbars es_bars
         upd_slot upd_role set_role_vc rs_vc rs_cp_queue rs_cp_pending rs_wgmma_queue
         rs_wgmma_pending_smem rs_wgmma_pending_regs rs_wgmma_touched_regs rs_bulk_queue
         rs_bulk_pending sl_writer sl_readers sl_proxy sl_owner Nat.eqb RoleProd RoleCons0 RoleCons1 set_unfenced];
    rewrite ?eqb_76, ?eqb_67, ?Nat.eqb_refl.

  Lemma epi_fence_step : forall st r,
    act_wf st (ActFenceProxyAsync r false) = true ->
    exists st', epoch_step_outcome st (ActFenceProxyAsync r false) = StepOk st' /\
      es_n_roles st' = es_n_roles st /\ es_n_slots st' = es_n_slots st /\
      es_role_threads st' = es_role_threads st /\
      (forall r', es_roles st' r' = es_roles st r') /\
      (forall m, es_mbars st' m = es_mbars st m) /\ es_bars st' = es_bars st /\
      (forall s,
         sl_writer (es_slots st' s) = sl_writer (es_slots st s) /\
         sl_owner (es_slots st' s) = sl_owner (es_slots st s) /\
         (s < es_n_slots st -> sl_proxy (es_slots st s) = VisGeneric ->
          (exists we, sl_writer (es_slots st s) = Some (r, we) /\
                      vc_happens_after (rs_vc (es_roles st r)) r we = true) ->
          sl_proxy (es_slots st' s) = VisBoth) /\
         (sl_proxy (es_slots st s) <> VisGeneric -> es_slots st' s = es_slots st s) /\
         ((forall we, sl_writer (es_slots st s) <> Some (r, we)) -> es_slots st' s = es_slots st s)).
  Proof.
    intros st r Hwf.
    pose proof (fence_proxy_async_fold_spec r (rs_vc (es_roles st r)) (seq 0 (es_n_slots st)) st)
      as Hf. cbv zeta in Hf.
    destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6).
    unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core]. cbv zeta.
    eexists. split; [reflexivity|].
    split_and; try assumption.
    - apply (epoch_step_bars_nonbar st (ActFenceProxyAsync r false));
        [unfold epoch_step; rewrite Hwf; reflexivity | intros b ps n Hc; discriminate].
    - intros s. destruct (F6 s) as (W & _ & O & P & N & U).
      split_and; try assumption.
      intros Hs. apply P. apply in_seq. lia.
  Qed.

  (** One local step of consumer 0. *)
  Lemma epi_c0_local : forall R k0 k1 st act rest,
    epi_k_ok k0 k1 -> epi_state_ok R k0 k1 st ->
    skipn k0 (epi0_acts R) = act :: rest -> is_local_action act = true ->
    rest = skipn (S k0) (epi0_acts R) /\
    exists st', epoch_step_outcome st act = StepOk st' /\ epi_state_ok R (S k0) k1 st'.
  Proof.
    intros R k0 k1 st act rest Hk Hst Hsk Hloc.
    split; [destruct k0 as [|[|[|[|[|[|[|k0]]]]]]]; cbn in Hsk |- *; rewrite ?skipn_nil in Hsk;
            try discriminate; injection Hsk as _ <-; reflexivity|].
    destruct Hk as (Hk0 & Hk1 & Hph).
    unfold epi_state_ok in Hst |- *; cbv zeta in Hst |- *.
    destruct Hst as (Hnr & Hns & Hth & Htd & Hb1 & HdP & HdC1 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 &
                     S0e & S0 & S1e & S1).
    unfold epi0_acts in Hsk.
    destruct k0 as [|[|[|[|[|[|[|k0]]]]]]]; cbn [skipn] in Hsk; rewrite ?skipn_nil in Hsk;
      try discriminate; apply cons_eq_inv in Hsk as [<- _]; try discriminate Hloc.
    - (* k0 = 0: generic write of the staging half *)
      assert (Hwf : act_wf st (ActGenericWrite RoleCons0 (3 * R + 6)) = true) by epi_wf Hnr Hns Hth.
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core].
      rewrite (S0e eq_refl), slot_writable_empty.
      eexists; split; [reflexivity|].
      epi_post. split_and; try (intros; lia); try assumption; try reflexivity.
      + intros _. eexists. split_and; reflexivity.
      + intros Hk1'. destruct (S1 Hk1') as (e1 & W1 & V1 & _ & P1 & O1).
        exists e1. split_and; try assumption; lia.
    - (* k0 = 1: fence of consumer 0's own write *)
      assert (Hwf : act_wf st (ActFenceProxyAsync RoleCons0 false) = true) by epi_wf Hnr Hns Hth.
      destruct (epi_fence_step st RoleCons0 Hwf) as (st' & Ho & F1 & F2 & F3 & F4 & F5 & F6 & F7).
      exists st'. split; [exact Ho|].
      destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0). cbn [Nat.eqb Nat.leb andb] in P0, O0.
      rewrite F1, F2, F3, !F4, F6.
      split_and; try assumption; try (intros; lia).
      + intros m mb Hm. apply (Htd m). rewrite <- F5. exact Hm.
      + intros _. exists e0. destruct (F7 (3 * R + 6)) as (W & O & P & _ & _).
        split_and; [rewrite W; exact W0 | exact V0 | | rewrite O; exact O0].
        apply P; [lia | exact P0 | exists e0; split; [exact W0 | apply Nat.leb_le; exact V0]].
      + intros Hk1z. rewrite (proj1 (proj2 (proj2 (proj2 (F7 (3 * R + 7)))))); [exact (S1e Hk1z)|].
        rewrite (S1e Hk1z). discriminate.
      + intros Hk1'. destruct (S1 Hk1') as (e1 & W1 & V1 & _ & P1 & O1).
        rewrite (proj2 (proj2 (proj2 (proj2 (F7 (3 * R + 7)))))) by (intros we; rewrite W1; discriminate).
        exists e1. split_and; try assumption; lia.
    - (* k0 = 3: bulk store of the consumer-0 half *)
      assert (Hk13 : k1 = 3) by lia. subst k1.
      assert (Hwf : act_wf st (ActBulkStoreIssue RoleCons0 [3 * R + 6]) = true) by epi_wf Hnr Hns Hth.
      destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0). cbn [Nat.eqb Nat.leb andb] in P0, O0.
      destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & V1' & P1 & O1). cbn [Nat.eqb Nat.leb andb] in P1, O1.
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core forallb]. cbv zeta.
      rewrite P0, O0. unfold slot_has_visible_writer, vc_happens_after. rewrite W0.
      rewrite (proj2 (Nat.leb_le _ _) V0). cbn [proxy_async_ok slot_owner_allows_bulk_store andb].
      eexists; split; [reflexivity|].
      cbn [fold_left]. epi_post. cbn [sl_writer sl_readers sl_proxy sl_owner Nat.leb andb].
      rewrite Q7. split_and; try (intros; lia); try assumption; try reflexivity.
      + intros _. exists e0. split_and; try assumption; reflexivity.
      + intros _. exists e1. split_and; try assumption; try reflexivity; intros; lia.
    - (* k0 = 4: bulk store of the consumer-1 half *)
      assert (Hk13 : k1 = 3) by lia. subst k1.
      assert (Hwf : act_wf st (ActBulkStoreIssue RoleCons0 [3 * R + 7]) = true) by epi_wf Hnr Hns Hth.
      destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0). cbn [Nat.eqb Nat.leb andb] in P0, O0.
      destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & V1' & P1 & O1). cbn [Nat.eqb Nat.leb andb] in P1, O1.
      specialize (V1' ltac:(lia)).
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core forallb]. cbv zeta.
      rewrite P1, O1. unfold slot_has_visible_writer, vc_happens_after. rewrite W1.
      rewrite (proj2 (Nat.leb_le _ _) V1'). cbn [proxy_async_ok slot_owner_allows_bulk_store andb].
      eexists; split; [reflexivity|].
      cbn [fold_left]. epi_post. cbn [sl_writer sl_readers sl_proxy sl_owner Nat.leb andb].
      rewrite Q7. split_and; try (intros; lia); try assumption; try reflexivity.
      + intros _. exists e0. split_and; try assumption; reflexivity.
      + intros _. exists e1. split_and; try assumption; try reflexivity; intros; lia.
    - (* k0 = 5: commit *)
      assert (Hk13 : k1 = 3) by lia. subst k1.
      assert (Hwf : act_wf st (ActBulkCommit RoleCons0) = true) by epi_wf Hnr Hns Hth.
      destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0). cbn [Nat.eqb Nat.leb andb] in P0, O0.
      destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & V1' & P1 & O1). cbn [Nat.eqb Nat.leb andb] in P1, O1.
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core]. cbv zeta.
      eexists; split; [reflexivity|].
      epi_post. rewrite Q6, Q7. split_and; try (intros; lia); try assumption; try reflexivity.
      + intros _. exists e0. split_and; try assumption; reflexivity.
      + intros _. exists e1. split_and; try assumption; try reflexivity; intros; lia.
    - (* k0 = 6: wait_group 0 retires both halves *)
      assert (Hk13 : k1 = 3) by lia. subst k1.
      assert (Hwf : act_wf st (ActBulkWait RoleCons0 0) = true) by epi_wf Hnr Hns Hth.
      destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0). cbn [Nat.eqb Nat.leb andb] in P0, O0.
      destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & V1' & P1 & O1). cbn [Nat.eqb Nat.leb andb] in P1, O1.
      specialize (V1' ltac:(lia)).
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core]. cbv zeta.
      rewrite Q6, Q7. cbn [epi_bulk_queue epi_bulk_pending Nat.eqb Datatypes.length Nat.sub firstn skipn
                           List.concat app fold_left nat_in_list existsb].
      epi_post. rewrite O1. cbn [Nat.eqb]. epi_post. rewrite O0. cbn [Nat.eqb].
      eexists; split; [reflexivity|].
      epi_post. cbn [sl_writer sl_readers sl_proxy sl_owner Nat.leb andb].
      unfold vc_inc. replace (RoleCons1 =? RoleCons0) with false by reflexivity. rewrite ?Nat.eqb_refl.
      split_and; try (intros; lia); try assumption; try reflexivity.
      + intros _. exists e0. split_and; try assumption; try reflexivity; lia.
      + intros _. exists e1. split_and; try assumption; try reflexivity; intros; lia.
  Qed.

  (** One local step of consumer 1. *)
  Lemma epi_c1_local : forall R k0 k1 st act rest,
    epi_k_ok k0 k1 -> epi_state_ok R k0 k1 st ->
    skipn k1 (epi1_acts R) = act :: rest -> is_local_action act = true ->
    rest = skipn (S k1) (epi1_acts R) /\
    exists st', epoch_step_outcome st act = StepOk st' /\ epi_state_ok R k0 (S k1) st'.
  Proof.
    intros R k0 k1 st act rest Hk Hst Hsk Hloc.
    split; [destruct k1 as [|[|[|[|k1]]]]; cbn in Hsk |- *; rewrite ?skipn_nil in Hsk;
            try discriminate; injection Hsk as _ <-; reflexivity|].
    destruct Hk as (Hk0 & Hk1 & Hph).
    unfold epi_state_ok in Hst |- *; cbv zeta in Hst |- *.
    destruct Hst as (Hnr & Hns & Hth & Htd & Hb1 & HdP & HdC1 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 &
                     S0e & S0 & S1e & S1).
    unfold epi1_acts in Hsk.
    destruct k1 as [|[|[|k1]]]; cbn [skipn] in Hsk; rewrite ?skipn_nil in Hsk;
      try discriminate; apply cons_eq_inv in Hsk as [<- _]; try discriminate Hloc.
    - (* k1 = 0: generic write of the staging half *)
      assert (Hk02 : k0 <= 2) by lia.
      assert (Hwf : act_wf st (ActGenericWrite RoleCons1 (3 * R + 7)) = true) by epi_wf Hnr Hns Hth.
      unfold epoch_step_outcome. rewrite Hwf. cbn [negb epoch_step_core].
      rewrite (S1e eq_refl), slot_writable_empty.
      eexists; split; [reflexivity|].
      epi_post. split_and; try (intros; lia); try assumption; try reflexivity.
      intros _. eexists. replace (5 <=? k0) with false by (symmetry; apply Nat.leb_gt; lia). split_and; try reflexivity; intros; lia.
    - (* k1 = 1: fence of consumer 1's own write *)
      assert (Hk02 : k0 <= 2) by lia.
      assert (Hwf : act_wf st (ActFenceProxyAsync RoleCons1 false) = true) by epi_wf Hnr Hns Hth.
      destruct (epi_fence_step st RoleCons1 Hwf) as (st' & Ho & F1 & F2 & F3 & F4 & F5 & F6 & F7).
      exists st'. split; [exact Ho|].
      destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & _ & P1 & O1). cbn [Nat.eqb Nat.leb andb] in P1, O1.
      rewrite F1, F2, F3, !F4, F6.
      split_and; try assumption; try (intros; lia).
      + intros m mb Hm. apply (Htd m). rewrite <- F5. exact Hm.
      + intros Hk0z. rewrite (proj1 (proj2 (proj2 (proj2 (F7 (3 * R + 6)))))); [exact (S0e Hk0z)|].
        rewrite (S0e Hk0z). discriminate.
      + intros Hk0'. destruct (S0 Hk0') as (e0 & W0 & V0 & P0 & O0).
        rewrite (proj2 (proj2 (proj2 (proj2 (F7 (3 * R + 6)))))) by (intros we; rewrite W0; discriminate).
        exists e0. split_and; assumption.
      + intros _. exists e1. destruct (F7 (3 * R + 7)) as (W & O & P & _ & _).
        split_and; [rewrite W; exact W1 | exact V1 | intros; lia | | rewrite O; exact O1].
        apply P; [lia | exact P1 | exists e1; split; [exact W1 | apply Nat.leb_le; exact V1]].
  Qed.

  (** The consumer barrier [bar.sync 1, 256] at [(2, 2)]. *)
  Lemma epi_bar : forall R st,
    epi_state_ok R 2 2 st ->
    epoch_step_outcome st wgmma_bar1 <> StepErr /\
    (forall st', epoch_step_outcome st wgmma_bar1 = StepOk st' -> epi_state_ok R 3 3 st').
  Proof.
    intros R st Hst.
    unfold epi_state_ok in Hst |- *; cbv zeta in Hst |- *.
    destruct Hst as (Hnr & Hns & Hth & Htd & Hb1 & HdP & HdC1 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 &
                     S0e & S0 & S1e & S1).
    destruct (wgmma_bar_sync_2_spec st Hnr Hth Hb1) as
      (st1 & merged & Hstep & Bnr & Bns & Bth & Bsl & Bmb & Bun & Brp & Br3 & Brc0 & Brc1 & Hle0 & Hle1 & _).
    unfold wgmma_bar1. rewrite Hstep. split; [discriminate|].
    intros st' Heq. injection Heq as <-.
    assert (Hbars : es_bars st1 1 = Some ([RoleCons0; RoleCons1], 256)).
    { pose proof (epoch_step_bars st (ActBarSync 1 [RoleCons0; RoleCons1] 256) st1) as Hb.
      rewrite epoch_step_outcome_compat, Hstep in Hb. specialize (Hb eq_refl).
      rewrite Hb, bar_bind_bars. cbn [Nat.eqb]. destruct Hb1 as [-> | ->]; reflexivity. }
    destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & O0).
    destruct (S1 ltac:(lia)) as (e1 & W1 & V1 & _ & P1 & O1).
    rewrite Bnr, Bns, Bth, Bsl, Brp, Brc0, Brc1, Hbars.
    split_and; try assumption; try (intros; lia); try (right; reflexivity).
    - intros m mb Hm. apply (Htd m). rewrite <- Bmb. exact Hm.
    - intros _. exists e0. split_and; try assumption.
      cbn [set_role_vc rs_vc]. specialize (Hle0 RoleCons0). lia.
    - intros _. exists e1. split_and; try assumption; cbn [set_role_vc rs_vc].
      + specialize (Hle1 RoleCons1). lia.
      + intros _. specialize (Hle1 RoleCons1). lia.
  Qed.

  Lemma epi0_shape : forall R k0 act rest,
    skipn k0 (epi0_acts R) = act :: rest ->
    (is_local_action act = true /\ k0 <> 2 /\ k0 < 7) \/
    (k0 = 2 /\ act = wgmma_bar1).
  Proof.
    intros R k0 act rest H. unfold epi0_acts in H.
    destruct k0 as [|[|[|[|[|[|[|k0]]]]]]]; cbn [skipn] in H; rewrite ?skipn_nil in H;
      try discriminate; apply cons_eq_inv in H as [<- _];
      first [right; split; reflexivity | left; split_and; [reflexivity | lia | lia]].
  Qed.

  Lemma epi1_shape : forall R k1 act rest,
    skipn k1 (epi1_acts R) = act :: rest ->
    (is_local_action act = true /\ k1 < 2) \/ (k1 = 2 /\ act = wgmma_bar1).
  Proof.
    intros R k1 act rest H. unfold epi1_acts in H.
    destruct k1 as [|[|[|k1]]]; cbn [skipn] in H; rewrite ?skipn_nil in H;
      try discriminate; apply cons_eq_inv in H as [<- _].
    - left. split; [reflexivity | lia].
    - left. split; [reflexivity | lia].
    - right. split; reflexivity.
  Qed.

  Definition epi_mu (pcs : role_pcs) : nat :=
    match pcs with
    | [(_, _); (_, L0); (_, L1)] =>
        List.length L0 + List.length L1 - (if 5 <=? List.length L0 then 1 else 0)
    | _ => 0
    end.

  Lemma epi_mu_pcs : forall R k0 k1, k0 <= 7 -> k1 <= 3 ->
    epi_mu (epi_pcs R k0 k1) = (7 - k0) + (3 - k1) - (if 5 <=? 7 - k0 then 1 else 0).
  Proof.
    intros R k0 k1 H0 H1. unfold epi_mu, epi_pcs.
    rewrite !length_skipn. reflexivity.
  Qed.

  Lemma epi_lookup : forall R k0 k1 r,
    lookup_pc r (epi_pcs R k0 k1) =
    match r with
    | 0 => Some [] | 1 => Some (skipn k0 (epi0_acts R)) | 2 => Some (skipn k1 (epi1_acts R))
    | _ => None end.
  Proof. intros R k0 k1 [|[|[|r]]]; reflexivity. Qed.

  Lemma epi_phase_step : forall R st pcs,
    epi_phase_inv R st pcs ->
    (forall st' pcs', conc_step st pcs (ConcOk st' pcs') ->
       epi_phase_inv R st' pcs' /\ epi_mu pcs' < epi_mu pcs) /\
    ~ conc_step st pcs ConcErr /\
    (conc_complete st pcs \/ conc_can_progress st pcs).
  Proof.
    intros R st pcs (k0 & k1 & Hk & -> & Hst).
    assert (Hk' := Hk). destruct Hk' as (Hk0 & Hk1 & Hph).
    assert (Htd : tmas_drained st) by (unfold epi_state_ok in Hst; cbv zeta in Hst; tauto).
    (* Facts about the possible steps. *)
    assert (Hloc : forall r act rest, lookup_pc r (epi_pcs R k0 k1) = Some (act :: rest) ->
              is_local_action act = true ->
              exists k0' k1' st', epoch_step_outcome st act = StepOk st' /\
                update_pc r rest (epi_pcs R k0 k1) = epi_pcs R k0' k1' /\
                epi_k_ok k0' k1' /\ epi_state_ok R k0' k1' st' /\
                epi_mu (epi_pcs R k0' k1') < epi_mu (epi_pcs R k0 k1)).
    { intros r act rest Hl Hla. rewrite epi_lookup in Hl.
      destruct r as [|[|[|r]]]; try discriminate; injection Hl as Hl.
      - destruct (epi0_shape R k0 act rest Hl) as [(_ & Hn2 & Hlt) | (_ & ->)]; [|discriminate].
        destruct (epi_c0_local R k0 k1 st act rest Hk Hst Hl Hla) as (-> & st' & Ho & Hs').
        exists (S k0), k1, st'. split_and; [exact Ho | reflexivity | unfold epi_k_ok; lia | exact Hs' | ].
        + rewrite !epi_mu_pcs by lia.
          destruct (5 <=? 7 - S k0) eqn:E1, (5 <=? 7 - k0) eqn:E2;
            apply Nat.leb_le in E1 || apply Nat.leb_gt in E1;
            apply Nat.leb_le in E2 || apply Nat.leb_gt in E2; lia.
      - destruct (epi1_shape R k1 act rest Hl) as [(_ & Hlt) | (_ & ->)]; [|discriminate].
        destruct (epi_c1_local R k0 k1 st act rest Hk Hst Hl Hla) as (-> & st' & Ho & Hs').
        exists k0, (S k1), st'. split_and; [exact Ho | reflexivity | unfold epi_k_ok; lia | exact Hs' | ].
        + assert (k0 <= 2) by lia. rewrite !epi_mu_pcs by lia.
          replace (5 <=? 7 - k0) with true by (symmetry; apply Nat.leb_le; lia). lia. }
    assert (Hbar : forall b ps th, ps <> [] -> all_at_barrier b ps th (epi_pcs R k0 k1) ->
              k0 = 2 /\ k1 = 2 /\ b = 1 /\ ps = [RoleCons0; RoleCons1] /\ th = 256).
    { intros b ps th Hne Hall.
      destruct ps as [|r ps']; [contradiction|].
      destruct (Hall r (or_introl eq_refl)) as [rest Hl]. rewrite epi_lookup in Hl.
      assert (Hps : b = 1 /\ r :: ps' = [RoleCons0; RoleCons1] /\ th = 256).
      { destruct r as [|[|[|r]]]; try discriminate; injection Hl as Hl.
        - destruct (epi0_shape R k0 _ rest Hl) as [(Hx & _) | (_ & Hx)]; [discriminate|].
          unfold wgmma_bar1 in Hx. inversion Hx; subst; split_and; reflexivity.
        - destruct (epi1_shape R k1 _ rest Hl) as [(Hx & _) | (_ & Hx)]; [discriminate|].
          unfold wgmma_bar1 in Hx. inversion Hx; subst; split_and; reflexivity. }
      destruct Hps as (-> & Hps & ->). rewrite Hps in Hall.
      destruct (Hall RoleCons0 (or_introl eq_refl)) as [r0 H0].
      destruct (Hall RoleCons1 (or_intror (or_introl eq_refl))) as [r1 H1].
      rewrite epi_lookup in H0, H1. cbn in H0, H1. injection H0 as H0. injection H1 as H1.
      destruct (epi0_shape R k0 _ r0 H0) as [(Hx & _) | (? & _)]; [discriminate|].
      destruct (epi1_shape R k1 _ r1 H1) as [(Hx & _) | (? & _)]; [discriminate|].
      split_and; assumption || reflexivity. }
    assert (Henv : forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb -> False).
    { intros m mb Hm Hlt. rewrite (Htd m mb Hm) in Hlt. lia. }
    split_and.
    - intros st' pcs' Hs. remember (epi_pcs R k0 k1) as P eqn:HP.
      inversion Hs as [? ? r act rest st1 Hlk Hla Hok
                      | | | ? ? b ps th st1 Hpne Hall Hok
                      | | ? ? m mb st1 Hmb Hlt Hok | ]; subst.
      + destruct (Hloc r act rest Hlk Hla) as (k0' & k1' & st'' & Ho & Hu & Hk'' & Hs'' & Hmu).
        rewrite Ho in Hok. injection Hok as <-. rewrite Hu.
        split; [exists k0', k1'; split_and; [exact Hk'' | reflexivity | exact Hs''] | exact Hmu].
      + destruct (Hbar b ps th Hpne Hall) as (-> & -> & -> & -> & ->).
        destruct (epi_bar R st Hst) as [_ Hb]. specialize (Hb _ Hok).
        split.
        * exists 3, 3. split_and; [unfold epi_k_ok; lia | reflexivity | exact Hb].
        * rewrite !epi_mu_pcs by lia. cbn. lia.
      + exfalso. exact (Henv m mb Hmb Hlt).
    - intros He. remember (epi_pcs R k0 k1) as P eqn:HP.
      inversion He as [| | ? ? r act rest Hlk Hla Hok
                      | | ? ? b ps th Hpne Hall Hok
                      | | ? ? m mb Hmb Hlt Hok]; subst.
      + destruct (Hloc r act rest Hlk Hla) as (k0' & k1' & st'' & Ho & _).
        rewrite Ho in Hok. discriminate.
      + destruct (Hbar b ps th Hpne Hall) as (-> & -> & -> & -> & ->).
        destruct (epi_bar R st Hst) as [Hb _]. exact (Hb Hok).
      + exact (Henv m mb Hmb Hlt).
    - assert (Hc0 : forall act rest, skipn k0 (epi0_acts R) = act :: rest -> is_local_action act = true ->
                conc_can_progress st (epi_pcs R k0 k1)).
      { intros act rest Hl Hla.
        assert (Hlk : lookup_pc 1 (epi_pcs R k0 k1) = Some (act :: rest)) by (rewrite epi_lookup; rewrite Hl; reflexivity).
        destruct (Hloc 1 act rest Hlk Hla) as (k0' & k1' & st'' & Ho & _).
        exists st'', (update_pc 1 rest (epi_pcs R k0 k1)). eapply ConcStepLocalOk; eassumption. }
      assert (Hc1 : forall act rest, skipn k1 (epi1_acts R) = act :: rest -> is_local_action act = true ->
                conc_can_progress st (epi_pcs R k0 k1)).
      { intros act rest Hl Hla.
        assert (Hlk : lookup_pc 2 (epi_pcs R k0 k1) = Some (act :: rest)) by (rewrite epi_lookup; rewrite Hl; reflexivity).
        destruct (Hloc 2 act rest Hlk Hla) as (k0' & k1' & st'' & Ho & _).
        exists st'', (update_pc 2 rest (epi_pcs R k0 k1)). eapply ConcStepLocalOk; eassumption. }
      destruct k0 as [|[|[|[|[|[|[|[|k0]]]]]]]]; try lia.
      1,2,4,5,6,7: right; eapply Hc0; [unfold epi0_acts; cbn [skipn]; reflexivity | reflexivity].
      + (* k0 = 2 *)
        destruct k1 as [|[|[|k1]]]; try lia.
        1,2: right; eapply Hc1; [unfold epi1_acts; cbn [skipn]; reflexivity | reflexivity].
        right. destruct (epi_bar R st Hst) as [Hb _].
        destruct (epoch_step_outcome st wgmma_bar1) as [st1| |] eqn:E.
        * exists st1, (advance_barrier_pcs [RoleCons0; RoleCons1] (epi_pcs R 2 2)).
          eapply ConcStepBarrierOk; [discriminate | | exact E].
          intros r Hr. destruct Hr as [<- | [<- | []]]; eexists; reflexivity.
        * exfalso. unfold epoch_step_outcome, wgmma_bar1 in E.
          destruct (act_wf st (ActBarSync 1 [RoleCons0; RoleCons1] 256)); cbn [negb] in E; [|discriminate].
          destruct (epoch_step_core st (ActBarSync 1 [RoleCons0; RoleCons1] 256)); discriminate.
        * exfalso. exact (Hb eq_refl).
      + (* k0 = 7: complete *)
        left. assert (k1 = 3) by lia. subst k1.
        unfold epi_state_ok in Hst; cbv zeta in Hst.
        destruct Hst as (Hnr & Hns & Hth & _ & Hb1 & HdP & HdC1 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _).
        unfold conc_complete. split_and; [ | exact Htd | ].
        * intros r acts Hin. cbn in Hin.
          destruct Hin as [H | [H | [H | []]]]; injection H as _ <-; reflexivity.
        * intros r Hr. rewrite Hnr in Hr.
          destruct r as [|[|[|r]]]; try lia; [exact HdP | | exact HdC1].
          unfold role_drained. split_and; assumption.
  Qed.

End EpiPhase.

(** ** 7. Whole Program *)

Section Whole.

  Lemma list_eq_dec_nil : forall A (l : list A), {l = []} + {l <> []}.
  Proof. intros A [|x l]; [left; reflexivity | right; discriminate]. Qed.

  (** Layout and [wgmma]-queue bound of the original invariant. *)
  Lemma full_inv_shape : forall R total st pcs,
    wgmma_full_inv R total st pcs ->
    es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\
    (forall r g x, r < 3 -> In g (rs_wgmma_queue (es_roles st r)) -> In x (wg_smem_slots g) ->
       x < 3 * R + 6).
  Proof.
    intros R total st pcs Hinv.
    assert (Hinit : es_n_roles st = 3 -> es_n_slots st = 3 * R + 6 ->
              (forall r, r <> RoleProd -> es_roles st r = empty_role_state) -> wgmma_drain_inv st ->
              es_n_roles st = 3 /\ es_n_slots st = 3 * R + 6 /\
              (forall r g x, r < 3 -> In g (rs_wgmma_queue (es_roles st r)) -> In x (wg_smem_slots g) ->
                 x < 3 * R + 6)).
    { intros Hnr Hns Hemp Hdr. split_and; try assumption.
      intros r g x _ Hg _. destruct (Nat.eq_dec r RoleProd) as [-> | Hne].
      - destruct (Hdr RoleProd) as (_ & _ & _ & _ & HP). rewrite (proj1 (HP eq_refl)) in Hg. destruct Hg.
      - rewrite (Hemp r Hne) in Hg. destruct Hg. }
    destruct Hinv as [Hi | ((pg & p_pc & g & c0_pc & c1_pc & _ & _ & _ & _ & _ & _ & _ & Hnr & Hns & _ & _ & _ & Hop & _)
                            & _ & Hdr)].
    - destruct Hi as [(j & _ & Hp & _) | [(j & _ & Hp & _) | (Hp & _)]].
      + destruct Hp as (Hnr & Hns & _ & _ & Hemp & _ & _ & _ & Hdr & _). exact (Hinit Hnr Hns Hemp Hdr).
      + destruct Hp as (Hnr & Hns & _ & _ & Hemp & _ & _ & _ & Hdr & _). exact (Hinit Hnr Hns Hemp Hdr).
      + destruct Hp as (Hnr & Hns & _ & _ & Hemp & _ & _ & _ & Hdr & _). exact (Hinit Hnr Hns Hemp Hdr).
    - split_and; try assumption.
      destruct Hop as (_ & _ & _ & _ & _ & _ & HQ0 & HQ1 & _).
      pose proof (Nat.mod_upper_bound g 2 ltac:(lia)) as Hm.
      intros r gr x Hr Hg Hx. destruct r as [|[|[|r]]]; try lia.
      + change 0 with RoleProd in Hg. destruct (Hdr RoleProd) as (_ & _ & _ & _ & HP). rewrite (proj1 (HP eq_refl)) in Hg. destruct Hg.
      + change 1 with RoleCons0 in Hg. rewrite HQ0 in Hg.
        destruct (g <? total), (c0_pc <=? 10), (g =? 0), (c0_pc =? 11), (c0_pc =? 0);
          cbn [In app] in Hg;
          repeat match goal with
                 | H : _ \/ _ |- _ => destruct H as [H | H]
                 | H : False |- _ => destruct H
                 end; subst gr; cbn [wg_smem_slots In] in Hx; lia.
      + change 2 with RoleCons1 in Hg. rewrite HQ1 in Hg.
        destruct (g <? total), (c1_pc <=? 9), (g =? 0), (c1_pc =? 10), (c1_pc =? 0);
          cbn [In app] in Hg;
          repeat match goal with
                 | H : _ \/ _ |- _ => destruct H as [H | H]
                 | H : False |- _ => destruct H
                 end; subst gr; cbn [wg_smem_slots In] in Hx; lia.
  Qed.

  Lemma extra_keep_step : forall R st a st',
    es_n_roles st = 3 -> es_n_slots st = 3 * R + 6 ->
    (forall r g x, r < 3 -> In g (rs_wgmma_queue (es_roles st r)) -> In x (wg_smem_slots g) ->
       x < 3 * R + 6) ->
    extra_empty R st -> epoch_step st a = Some st' -> extra_empty R st'.
  Proof.
    intros R st a st' Hnr Hns Hq [E6 E7] Hs.
    assert (Hw : forall r k, a = ActWgmmaWait r k ->
              forall g x, In g (rs_wgmma_queue (es_roles st r)) -> In x (wg_smem_slots g) ->
              x < es_n_slots st).
    { intros r k -> g x Hg Hx. rewrite Hns.
      unfold epoch_step in Hs. destruct (act_wf st (ActWgmmaWait r k)) eqn:Hwf; [|discriminate].
      apply act_wf_split in Hwf as [_ Hsh]. cbn [act_shape_ok] in Hsh.
      apply andb_true_iff in Hsh as [Hro _]. unfold role_ok in Hro. apply Nat.ltb_lt in Hro.
      apply (Hq r g x); [lia | exact Hg | exact Hx]. }
    split; (eapply step_keeps_empty; [exact Hs | lia | assumption | exact Hw]).
  Qed.

  Lemma outcome_ok_step : forall st a st',
    epoch_step_outcome st a = StepOk st' -> epoch_step st a = Some st'.
  Proof. intros st a st' H. rewrite epoch_step_outcome_compat, H. reflexivity. Qed.

  Lemma extra_conc_step : forall R total stS pcs stS' pcs',
    wgmma_full_inv R total stS pcs -> extra_empty R stS ->
    conc_step stS pcs (ConcOk stS' pcs') -> extra_empty R stS'.
  Proof.
    intros R total stS pcs stS' pcs' Hinv Hx Hs.
    destruct (full_inv_shape R total stS pcs Hinv) as (Hnr & Hns & Hq).
    inversion Hs; subst;
      (eapply extra_keep_step; [exact Hnr | exact Hns | exact Hq | exact Hx |];
       apply outcome_ok_step; eassumption).
  Qed.

  Definition epi_main_inv (R total : nat) (stB : epoch_state) (pcsB : role_pcs) : Prop :=
    exists stS lp l0 l1,
      wgmma_full_inv R total stS (small_pcs lp l0 l1) /\ l0 <> [] /\ l1 <> [] /\
      extra_empty R stS /\ stB = st_widen (epi_N R) stS /\ pcsB = epi_att R lp l0 l1.

  Definition epi_inv (R total : nat) (st : epoch_state) (pcs : role_pcs) : Prop :=
    epi_main_inv R total st pcs \/ epi_phase_inv R st pcs.

  (** Ranking: the original ranking plus the nine epilogue steps while the
      consumers are in the original program, [epi_mu] afterwards. *)
  Definition epi_full_mu (R total : nat) (st : epoch_state) (pcs : role_pcs) : nat :=
    match pcs with
    | [(_, lp); (_, L0); (_, L1)] =>
        if 7 <? List.length L0 then
          wgmma_full_mu R total st
            (small_pcs lp (firstn (List.length L0 - 7) L0) (firstn (List.length L1 - 3) L1)) + 9
        else epi_mu pcs
    | _ => 0
    end.

  Lemma firstn_app_len : forall A (l m : list A) k,
    List.length m = k -> firstn (List.length (l ++ m) - k) (l ++ m) = l.
  Proof.
    intros A l m k Hk. rewrite length_app, <- Hk, Nat.add_sub, firstn_app, Nat.sub_diag,
      firstn_O, app_nil_r, firstn_all. reflexivity.
  Qed.

  Lemma mu_main : forall R total stS lp l0 l1,
    l0 <> [] ->
    epi_full_mu R total (st_widen (epi_N R) stS) (epi_att R lp l0 l1) =
    wgmma_full_mu R total stS (small_pcs lp l0 l1) + 9.
  Proof.
    intros R total stS lp l0 l1 H0. unfold epi_full_mu, epi_att.
    rewrite (firstn_app_len _ l0 (epi0_acts R) 7 eq_refl), (firstn_app_len _ l1 (epi1_acts R) 3 eq_refl).
    replace (7 <? List.length (l0 ++ epi0_acts R)) with true.
    - reflexivity.
    - symmetry. apply Nat.ltb_lt. rewrite length_app.
      destruct l0; [contradiction | cbn; lia].
  Qed.

  Lemma mu_phase : forall R total st pcs,
    epi_phase_inv R st pcs -> epi_full_mu R total st pcs = epi_mu pcs /\ epi_mu pcs <= 9.
  Proof.
    intros R total st pcs (k0 & k1 & (Hk0 & Hk1 & _) & -> & _).
    split.
    - unfold epi_pcs. cbn [epi_full_mu]. rewrite length_skipn. change (Datatypes.length (epi0_acts R)) with 7.
      replace (7 <? 7 - k0) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
    - rewrite epi_mu_pcs by assumption. destruct (5 <=? 7 - k0) eqn:E; [lia | apply Nat.leb_gt in E; lia].
  Qed.

  Lemma epi_state_ok_init : forall R stS,
    wgmma_final_facts R stS -> extra_empty R stS ->
    epi_state_ok R 0 0 (st_widen (epi_N R) stS).
  Proof.
    intros R stS (Hnr & Hns & Hth & Htd & (_ & Hb1) & HdP & HdC0 & HdC1) [E6 E7].
    destruct HdC0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    unfold epi_state_ok; cbv zeta. cbn [st_widen es_n_roles es_n_slots es_role_threads es_roles es_slots es_bars].
    split_and; try assumption; try reflexivity; try (intros; lia); intros _; assumption.
  Qed.

  Lemma epi_inv_step : forall R total st pcs,
    R >= 2 -> epi_inv R total st pcs ->
    (forall st' pcs', conc_step st pcs (ConcOk st' pcs') ->
       epi_inv R total st' pcs' /\ epi_full_mu R total st' pcs' < epi_full_mu R total st pcs) /\
    ~ conc_step st pcs ConcErr /\
    (conc_complete st pcs \/ conc_can_progress st pcs).
  Proof.
    intros R total st pcs HR [Hm | Hp].
    - destruct Hm as (stS & lp & l0 & l1 & Hfull & H0 & H1 & Hx & -> & ->).
      destruct (wgmma_full_inv_step R total stS _ HR Hfull) as (Hpres & Hne & Hprog).
      destruct (full_inv_shape R total stS _ Hfull) as (_ & Hns & _).
      split_and.
      + intros st' pcs' Hs.
        destruct (lift_step R stS lp l0 l1 _ H0 H1 Hns Hx Hne Hs) as [_ Hl].
        destruct (Hl st' pcs' eq_refl) as (stS' & lp' & l0' & l1' & Hss & -> & ->).
        destruct (Hpres _ _ Hss) as [Hfull' Hlt].
        pose proof (extra_conc_step R total stS _ stS' _ Hfull Hx Hss) as Hx'.
        rewrite (mu_main R total stS lp l0 l1 H0).
        destruct (list_eq_dec_nil _ l0') as [Hn0 | Hn0]; [|destruct (list_eq_dec_nil _ l1') as [Hn1 | Hn1]].
        3: { split; [left; exists stS', lp', l0', l1'; split_and; try assumption; reflexivity |].
             rewrite (mu_main R total stS' lp' l0' l1' Hn0). lia. }
        all: assert (Hnil : l0' = [] \/ l1' = []) by tauto;
             destruct (wgmma_full_inv_final R total stS' lp' l0' l1' HR Hfull' Hnil) as (-> & -> & -> & Hfin);
             split; [right; exists 0, 0; split_and;
                     [unfold epi_k_ok; lia | reflexivity | apply epi_state_ok_init; assumption] |];
             change (epi_full_mu R total (st_widen (epi_N R) stS') (epi_att R [] [] [])) with 9; lia.
      + intros He. destruct (lift_step R stS lp l0 l1 _ H0 H1 Hns Hx Hne He) as [Hc _]. exact (Hc eq_refl).
      + destruct Hprog as [(Hd & _) | (stS' & pcsS' & Hs)].
        * exfalso. apply H0. apply (Hd RoleCons0). right. left. reflexivity.
        * right. destruct (lower_step R stS lp l0 l1 stS' pcsS' Hns Hx Hs H0 H1) as [pcsB' Hb].
          exists (st_widen (epi_N R) stS'), pcsB'. exact Hb.
    - destruct (epi_phase_step R st pcs Hp) as (Hpres & Hne & Hprog).
      destruct (mu_phase R total st pcs Hp) as [Hmu _].
      split_and; [| exact Hne | exact Hprog].
      intros st' pcs' Hs. destruct (Hpres _ _ Hs) as [Hp' Hlt].
      destruct (mu_phase R total st' pcs' Hp') as [Hmu' _].
      split; [right; exact Hp' | lia].
  Qed.

End Whole.

(** ** 8. Headline Theorems *)

Section EpilogueTheorems.

  Lemma wgmma_epi_init_widen : forall R,
    wgmma_epi_init_state R = st_widen (epi_N R) (wgmma_init_state R).
  Proof. reflexivity. Qed.

  Lemma epi_inv_init : forall R a0 a1 b total,
    R >= 2 ->
    epi_inv R total (wgmma_epi_init_state R) (wgmma_epi_program_pcs R a0 a1 b total).
  Proof.
    intros R a0 a1 b total HR. rewrite wgmma_epi_program_proj by exact HR.
    left. exists (wgmma_init_state R), (prod_init_acts R ++ flat_map (prod_chunk_acts R) (seq 0 total)),
      (wgmma_bar0 :: flat_map (cons0_chunk_acts R) (seq 0 total) ++ cons0_drain_acts),
      (wgmma_bar0 :: flat_map (cons1_chunk_acts R) (seq 0 total) ++ cons1_drain_acts).
    split_and; try discriminate; try reflexivity;
      [exact (wgmma_full_inv_init R total) | split; reflexivity].
  Qed.

  Lemma epi_mu_init : forall R a0 a1 b total,
    R >= 2 ->
    epi_full_mu R total (wgmma_epi_init_state R) (wgmma_epi_program_pcs R a0 a1 b total) =
    60 * total + 2 * R + 19.
  Proof.
    intros R a0 a1 b total HR. rewrite wgmma_epi_program_proj by exact HR.
    rewrite wgmma_epi_init_widen, mu_main by discriminate.
    change (small_pcs _ _ _) with (wgmma_full_conc_pcs R total).
    rewrite wgmma_full_mu_init_state. lia.
  Qed.

  (** Every interleaving of the projected program with the epilogue, from
      the initial state with the two staging slots, is error-free. *)
  Theorem wgmma_two_ring_epilogue_program_no_err : forall R tma_a0 tma_a1 tma_b total o,
    R >= 2 ->
    exec_concurrent (wgmma_epi_init_state R)
      (wgmma_epi_program_pcs R tma_a0 tma_a1 tma_b total) o ->
    o <> ExecErr.
  Proof.
    intros R a0 a1 b total o HR Hexec.
    refine (proj1 (concurrent_no_err (epi_inv R total) _ _ (epi_inv_init R a0 a1 b total HR) _ o Hexec)).
    intros st pcs Hinv. destruct (epi_inv_step R total st pcs HR Hinv) as (Hp & Hne & _).
    split; [intros st' pcs' Hs; exact (proj1 (Hp st' pcs' Hs)) | exact Hne].
  Qed.

  (** Progress (no reachable deadlock), termination within
      [60 * total + 2 * R + 19] steps (the [60 * total + 2 * R + 10] of the
      original program plus the nine epilogue steps: seven of consumer 0,
      three of consumer 1, the shared barrier counted once), and
      reachability of a complete state: every role done, every TMA
      completed, every role drained (in particular the bulk store group
      waited). *)
  Theorem wgmma_two_ring_epilogue_program_complete : forall R tma_a0 tma_a1 tma_b total,
    R >= 2 ->
    let st0 := wgmma_epi_init_state R in
    let pcs0 := wgmma_epi_program_pcs R tma_a0 tma_a1 tma_b total in
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 2 * R + 19) /\
    (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
  Proof.
    intros R a0 a1 b total HR st0 pcs0. unfold st0, pcs0.
    rewrite <- (epi_mu_init R a0 a1 b total HR).
    apply (concurrent_complete (epi_inv R total) (epi_full_mu R total)).
    - exact (epi_inv_init R a0 a1 b total HR).
    - intros st pcs st' pcs' Hinv Hs. exact (proj1 (epi_inv_step R total st pcs HR Hinv) st' pcs' Hs).
    - intros st pcs Hinv. exact (proj2 (proj2 (epi_inv_step R total st pcs HR Hinv))).
  Qed.

  Lemma reach_inv : forall (Inv : epoch_state -> role_pcs -> Prop),
    (forall st pcs st' pcs', Inv st pcs -> conc_step st pcs (ConcOk st' pcs') -> Inv st' pcs') ->
    forall n st0 pcs0 st pcs, conc_reach_n n st0 pcs0 st pcs -> Inv st0 pcs0 -> Inv st pcs.
  Proof.
    intros Inv Hs n st0 pcs0 st pcs Hr. induction Hr as [|n st pcs st1 pcs1 st2 pcs2 H1 Hr IH]; intros Hi.
    - exact Hi.
    - apply IH. exact (Hs _ _ _ _ Hi H1).
  Qed.

  Lemma epi_reach_inv : forall R a0 a1 b total n st pcs,
    R >= 2 ->
    conc_reach_n n (wgmma_epi_init_state R) (wgmma_epi_program_pcs R a0 a1 b total) st pcs ->
    epi_inv R total st pcs.
  Proof.
    intros R a0 a1 b total n st pcs HR Hr.
    refine (reach_inv (epi_inv R total) _ n _ _ st pcs Hr (epi_inv_init R a0 a1 b total HR)).
    intros st1 pcs1 st2 pcs2 Hi Hs. exact (proj1 (proj1 (epi_inv_step R total st1 pcs1 HR Hi) st2 pcs2 Hs)).
  Qed.

  (** The consumer-0 head while the consumers are in the original program
      is never a bulk-store action. *)
  Lemma full_inv_c0_head : forall R total st lp l0 l1 a rest,
    wgmma_full_inv R total st (small_pcs lp l0 l1) -> l0 = a :: rest ->
    a = wgmma_bar0 \/ wgmma_act_frame_ok a = true.
  Proof.
    intros R total st lp l0 l1 a rest Hinv ->.
    destruct Hinv as [Hi | ((pg & p_pc & g & c0_pc & c1_pc & _ & _ & _ & _ & _ & _ & Hpcs & _) & _)].
    - left. destruct Hi as [(j & _ & _ & Hp) | [(j & _ & _ & Hp) | (_ & Hp)]];
        unfold wgmma_init_pcs, small_pcs in Hp; injection Hp; intros; subst; reflexivity.
    - right. unfold small_pcs in Hpcs. injection Hpcs as _ H0 _.
      destruct (wgmma_frame_ok_tails R total pg p_pc g c0_pc c1_pc) as (_ & F0 & _).
      rewrite <- H0 in F0. cbn [forallb] in F0. apply andb_true_iff in F0. exact (proj1 F0).
  Qed.

  (** Data-level ordering of the output TMA store: in every reachable state
      in which consumer 0's next action is a bulk store of one slot, that
      slot is one of the two staging halves, its proxy state is [VisBoth]
      (its writer executed [fence.proxy.async] after the [llvm.store]), and
      its writer -- consumer 0 for stage 0, consumer 1 for stage 1 -- has
      an epoch in consumer 0's vector clock (the store happens before the
      bulk store: program order for stage 0, [bar.sync 1, 256] for
      stage 1). *)
  Corollary wgmma_epi_bulk_store_ordered : forall R tma_a0 tma_a1 tma_b total n st pcs s rest,
    R >= 2 ->
    conc_reach_n n (wgmma_epi_init_state R) (wgmma_epi_program_pcs R tma_a0 tma_a1 tma_b total) st pcs ->
    lookup_pc RoleCons0 pcs = Some (ActBulkStoreIssue RoleCons0 [s] :: rest) ->
    sl_proxy (es_slots st s) = VisBoth /\
    exists w e, ((s = 3 * R + 6 /\ w = RoleCons0) \/ (s = 3 * R + 7 /\ w = RoleCons1)) /\
      sl_writer (es_slots st s) = Some (w, e) /\ e <= rs_vc (es_roles st RoleCons0) w.
  Proof.
    intros R a0 a1 b total n st pcs s rest HR Hr Hl.
    destruct (epi_reach_inv R a0 a1 b total n st pcs HR Hr) as [Hm | Hp].
    - exfalso. destruct Hm as (stS & lp & l0 & l1 & Hfull & H0 & _ & _ & _ & ->).
      cbn in Hl. injection Hl as Hl.
      destruct l0 as [|a l0']; [contradiction|]. cbn [app] in Hl. injection Hl as -> _.
      destruct (full_inv_c0_head R total stS lp _ l1 _ l0' Hfull eq_refl) as [Hb | Hb];
        [discriminate | discriminate].
    - destruct Hp as (k0 & k1 & (Hk0 & Hk1 & Hph) & -> & Hst).
      cbn in Hl. injection Hl as Hl. unfold epi0_acts in Hl.
      unfold epi_state_ok in Hst; cbv zeta in Hst.
      destruct Hst as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S0 & _ & S1).
      destruct k0 as [|[|[|[|[|[|[|k0]]]]]]]; cbn [skipn] in Hl; rewrite ?skipn_nil in Hl;
        try discriminate; apply cons_eq_inv in Hl as [Hl _]; try discriminate Hl;
        injection Hl as <-.
      + destruct (S0 ltac:(lia)) as (e0 & W0 & V0 & P0 & _).
        split; [exact P0|]. exists RoleCons0, e0. split_and; [left; split; reflexivity | exact W0 | exact V0].
      + assert (k1 = 3) by lia. subst k1.
        destruct (S1 ltac:(lia)) as (e1 & W1 & _ & V1 & P1 & _).
        split; [exact P1|]. exists RoleCons1, e1.
        split_and; [right; split; reflexivity | exact W1 | apply V1; lia].
  Qed.

  (** The accumulator registers are not in flight when the epilogue starts:
      in every reachable state in which a consumer's remaining program is
      exactly its epilogue (its next action is the [llvm.store] of its
      accumulator fragment), no register of that consumer is a pending or
      queued [wgmma] destination ([reg_in_flight] is what
      [ActScalarRegRead] checks). *)
  Corollary wgmma_epi_acc_not_in_flight : forall R tma_a0 tma_a1 tma_b total n st pcs,
    R >= 2 ->
    conc_reach_n n (wgmma_epi_init_state R) (wgmma_epi_program_pcs R tma_a0 tma_a1 tma_b total) st pcs ->
    (lookup_pc RoleCons0 pcs = Some (epi0_acts R) ->
       forall reg, reg_in_flight (es_roles st RoleCons0) reg = false) /\
    (lookup_pc RoleCons1 pcs = Some (epi1_acts R) ->
       forall reg, reg_in_flight (es_roles st RoleCons1) reg = false).
  Proof.
    intros R a0 a1 b total n st pcs HR Hr.
    destruct (epi_reach_inv R a0 a1 b total n st pcs HR Hr) as [Hm | Hp].
    - destruct Hm as (stS & lp & l0 & l1 & _ & H0 & H1 & _ & _ & ->).
      split; intros Hl; exfalso; cbn in Hl; injection Hl as Hl;
        apply (f_equal (@List.length _)) in Hl; rewrite length_app in Hl.
      + destruct l0; [contradiction | cbn in Hl; lia].
      + destruct l1; [contradiction | cbn in Hl; lia].
    - destruct Hp as (k0 & k1 & _ & -> & Hst).
      unfold epi_state_ok in Hst; cbv zeta in Hst.
      destruct Hst as (_ & _ & _ & _ & _ & _ & HdC1 & _ & _ & Q3 & _ & Q5 & _).
      destruct HdC1 as (_ & _ & R3 & _ & R5 & _).
      split; intros _ reg; unfold reg_in_flight; [rewrite Q3, Q5 | rewrite R3, R5]; reflexivity.
  Qed.

  (** [R = 3] instances. *)
  Corollary wgmma_two_ring_epilogue_program_3_no_err : forall tma_a0 tma_a1 tma_b total o,
    exec_concurrent (wgmma_epi_init_state 3) (wgmma_epi_program_pcs 3 tma_a0 tma_a1 tma_b total) o ->
    o <> ExecErr.
  Proof.
    intros a0 a1 b total o H. exact (wgmma_two_ring_epilogue_program_no_err 3 a0 a1 b total o ltac:(lia) H).
  Qed.

End EpilogueTheorems.

(** ** 9. Validator Instances *)

Definition wgmma_epi_program_inst (R : nat) : async_mlir_stmt :=
  wgmma_two_ring_epilogue_program R wgmma_box_a wgmma_box_a wgmma_box_b.

Theorem wgmma_epilogue_consistent_2 :
  async_cfg_consistent (wgmma_ring_spec 2) wgmma_threads wgmma_uniform_conds (wgmma_epi_program_inst 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem wgmma_epilogue_consistent_3 :
  async_cfg_consistent (wgmma_ring_spec 3) wgmma_threads wgmma_uniform_conds (wgmma_epi_program_inst 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem wgmma_epilogue_consistent_4 :
  async_cfg_consistent (wgmma_ring_spec 4) wgmma_threads wgmma_uniform_conds (wgmma_epi_program_inst 4) = true.
Proof. vm_compute. reflexivity. Qed.
