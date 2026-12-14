(** * #1702 Part 2: the two cluster actions erase to one-CTA ones (KCert #1702)

    - [arrive_warps_erase]: [ActMbarArriveWarps r m] steps exactly as [ActMbarArrive r m (threads r / 32) true]
      (the outcome too).  So every fact about the elected-arrive arm (frame, dataflow, [step_view]) holds for it.
    - [cluster_sync_step]: [ActClusterSync ps n] is [bar_sync_apply] guarded by [tma_quiet].
    - [cluster_sync_erase]: on a barrier id that is still unbound, [ActClusterSync ps n] and [ActBarSync b ps n] give the
      same state except for [es_bars] (the cluster barrier binds no id), when no TMA is in flight.
    Definitions and proofs only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
Import ListNotations.

Theorem arrive_warps_erase : forall st r m,
  epoch_step st (ActMbarArriveWarps r m) = epoch_step st (ActMbarArrive r m (es_role_threads st r / 32) true).
Proof. intros st r m. reflexivity. Qed.

Theorem arrive_warps_erase_outcome : forall st r m,
  epoch_step_outcome st (ActMbarArriveWarps r m) = epoch_step_outcome st (ActMbarArrive r m (es_role_threads st r / 32) true).
Proof. intros st r m. reflexivity. Qed.

Theorem cluster_sync_step : forall st ps n, ps <> [] ->
  epoch_step st (ActClusterSync ps n) =
  if act_wf st (ActClusterSync ps n) && tma_quiet st then Some (bar_sync_apply st ps) else None.
Proof.
  intros st ps n Ne. unfold epoch_step. destruct (act_wf st _); [|reflexivity]. cbn [andb epoch_step_core].
  destruct ps; [congruence|]. reflexivity.
Qed.

(** The state with its barrier records replaced. *)
Definition set_bars (st : epoch_state) (f : bar_id -> option bar_record) : epoch_state :=
  mk_epoch_state (es_n_roles st) (es_n_slots st) (es_role_threads st) (es_roles st) (es_slots st) (es_mbars st)
    (es_mbar_ids st) f (es_syncs st) (es_unfenced st).

Lemma fold_set_bars : forall (g : epoch_state -> role_id -> role_state) ps st f,
  (forall acc r, g (set_bars acc f) r = g acc r) ->
  fold_left (fun acc r => upd_role acc r (g acc r)) ps (set_bars st f) =
  set_bars (fold_left (fun acc r => upd_role acc r (g acc r)) ps st) f.
Proof.
  intros g ps. induction ps as [|r ps IH]; intros st f G; cbn [fold_left]; [reflexivity|].
  rewrite G. rewrite <- IH by exact G. reflexivity.
Qed.

Lemma fold_join_set_bars : forall ps st f,
  fold_left (fun acc r => vc_join acc (rs_vc (es_roles (set_bars st f) r))) ps vc_empty =
  fold_left (fun acc r => vc_join acc (rs_vc (es_roles st r))) ps vc_empty.
Proof. reflexivity. Qed.

Lemma bar_sync_apply_set_bars : forall st ps f, bar_sync_apply (set_bars st f) ps = set_bars (bar_sync_apply st ps) f.
Proof.
  intros st ps f. unfold bar_sync_apply.
  assert (E1 : log_sync (set_bars st f) ps = set_bars (log_sync st ps) f) by reflexivity. rewrite E1.
  rewrite (fold_set_bars (fun acc r => set_role_vc (es_roles acc r) (vc_inc r (rs_vc (es_roles acc r))))) by reflexivity.
  rewrite (fold_set_bars (fun acc r => set_role_vc (es_roles acc r) _)) by reflexivity.
  reflexivity.
Qed.

Lemma set_bars_same : forall st, set_bars st (es_bars st) = st.
Proof. intros []. reflexivity. Qed.

Theorem cluster_sync_erase : forall st b ps n,
  act_wf st (ActBarSync b ps n) = true -> act_wf st (ActClusterSync ps n) = true ->
  es_bars st b = None -> tma_quiet st = true ->
  exists st', epoch_step st (ActBarSync b ps n) = Some st' /\
              epoch_step st (ActClusterSync ps n) = Some (set_bars st' (es_bars st)).
Proof.
  intros st b ps n Wb Wc Fresh Q.
  assert (Ne : ps <> []) by (apply act_wf_split in Wb as [_ W]; cbn in W; destruct ps; [discriminate|congruence]).
  exists (bar_sync_apply (bar_bind st b ps n) ps). split.
  - unfold epoch_step. rewrite Wb. cbn [epoch_step_core]. destruct ps; [congruence|].
    rewrite (bar_ok_fresh _ _ _ _ Fresh). reflexivity.
  - rewrite (cluster_sync_step _ _ _ Ne), Wc, Q. cbn [andb]. f_equal.
    rewrite (bar_bind_fresh _ _ _ _ Fresh).
    assert (E : upd_bar st b (ps, n) = set_bars st (fun b' => if Nat.eqb b' b then Some (ps, n) else es_bars st b'))
      by reflexivity.
    rewrite E, bar_sync_apply_set_bars. unfold set_bars at 1. cbn [es_n_roles es_n_slots es_role_threads es_roles
      es_slots es_mbars es_mbar_ids es_bars es_syncs es_unfenced].
    pose proof (bar_sync_apply_frame st ps) as F. unfold es_frame in F. injection F as F1 F2 F3 F4.
    rewrite <- (set_bars_same (bar_sync_apply st ps)) at 1. rewrite F4. reflexivity.
Qed.
