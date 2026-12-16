(** * Per-Role Projection of Typed Async Statements (KCert #1649)

    The lockstep semantics [exec_stmt] runs every role of a statement in
    lockstep, one lowered action after another.  This file shows that the
    lockstep run is ONE particular interleaving of the concurrent semantics
    [exec_concurrent] over per-role programs obtained by projection:

    - [stmt_trace T bo tc cfg roles el it p s] is the linear action trace the
      lockstep semantics executes for [s] (the same lowering as [exec_stmt]:
      [lower_prim_actions], [lower_nvvm_op], generic smem loads/stores, and
      [ActBarSync] for [gpu.barrier]).  Data-dependent control is resolved
      by explicit oracles indexed by the statement-tree path [p] of the
      dynamic occurrence (loop iterations are part of the path, so every
      dynamic occurrence has its own path):
        * [bo p] is the decision of the [AsyncBranchIf] at path [p];
        * [tc p] is the absolute end iteration of the [AsyncFor] at [p]
          (entered at iteration [it], it runs iterations [it .. tc p - 1],
          matching [exec_stmt]'s [ExecForStepOk], which advances [it]).
      [AsyncRoleIf] is resolved statically as in [exec_stmt]: the then-arm
      runs with the active roles and the [elected] flag of the [RoleIf], the
      else-arm with [complement_roles roles active] and [elected = false].
    - [gpu.barrier] ([AsyncBarrier]) lowers to
      [ActBarSync 0 roles (threads_sum T roles)] (id 0, as [exec_barrier_outcome]) where [T] is a thread map
      passed as a parameter; the bridge theorems instantiate it with
      [es_role_threads st] of the initial state, which no [epoch_step] ever
      changes ([proj_run_ok_meta]), so the count equals the
      [role_threads_sum] that [exec_stmt] computes at the barrier.
    - [proj_role r tr] keeps the actions of role [r] and every [ActBarSync]
      in which [r] participates; [stmt_role_pcs] builds the [role_pcs] of
      all roles of a universe [univ].

    Bridge theorems ("lockstep is one interleaving"):
    - [lockstep_ok_interleaving]: an [ExecOk st'] lockstep run is reached by
      the concurrent semantics from the projected programs, ending with all
      programs finished.
    - [lockstep_err_interleaving] / [lockstep_blocked_interleaving]: a
      lockstep error (resp. block) is reproduced by some interleaving.
      Errors need [stmt_bar_scoped]: [exec_stmt] rejects a [gpu.barrier] run
      by a strict role subset outright (a scope check with no counterpart in
      the concurrent semantics), so the error direction assumes every
      [gpu.barrier] is reached by the full CTA.
    - [concurrent_safety_implies_lockstep_safety]: if every interleaving of
      every oracle's projection is error-free, so is every lockstep run.
    - [stmt_trace_exec]: conversely, for EVERY oracle the trace is a real
      lockstep execution path, so a concurrent theorem quantified over all
      oracles covers all of the typed program's control paths and nothing
      else. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Action Ownership & Projection *)

Definition act_owner (a : epoch_action) : option role_id :=
  match a with
  | ActBarSync _ _ _ | ActMbarTmaComplete _ | ActClusterSync _ _ => None
  | ActGenericWrite r _ | ActGenericRead r _
  | ActScalarRegRead r _ | ActScalarRegWrite r _
  | ActCpAsyncIssue r _ | ActCpAsyncCommit r | ActCpAsyncWait r _
  | ActFenceProxyAsync r _ | ActWgmmaFence r | ActWgmmaIssue r _ _
  | ActWgmmaCommit r | ActWgmmaWait r _
  | ActBulkStoreIssue r _ | ActBulkCommit r | ActBulkWait r _
  | ActMbarInit r _ _ | ActFenceMbarInit r
  | ActMbarExpectTx r _ _ _ | ActMbarTmaIssue r _ _
  | ActMbarArrive r _ _ _ | ActMbarTryWait r _ _ _
  | ActVoteStore r _ _ _ _ | ActVoteRead r _ _ _ | ActMbarArriveWarps r _ => Some r
  end.

Definition proj_involves (r : role_id) (a : epoch_action) : bool :=
  match a with
  | ActBarSync _ ps _ | ActClusterSync ps _ => nat_in_list r ps
  | _ => match act_owner a with Some o => Nat.eqb o r | None => false end
  end.

Definition proj_role (r : role_id) (tr : list epoch_action) : list epoch_action :=
  filter (proj_involves r) tr.

Definition pcs_of (univ : list role_id) (f : role_id -> list epoch_action) : role_pcs :=
  map (fun r => (r, f r)) univ.

(** An action can be placed in the role programs of [univ]: a local action's
    role is in [univ]; a barrier has a non-empty participant set inside
    [univ]; environment TMA completions never occur in a role program. *)
Definition proj_ok (univ : list role_id) (a : epoch_action) : Prop :=
  match a with
  | ActBarSync _ ps _ => ps <> [] /\ incl ps univ
  | _ => match act_owner a with Some o => In o univ | None => False end
  end.

Lemma local_owner : forall a,
  is_local_action a = true -> exists o, act_owner a = Some o.
Proof. intros a H. destruct a; simpl in *; try discriminate; eauto. Qed.

Lemma proj_involves_local : forall a o r,
  is_local_action a = true -> act_owner a = Some o ->
  proj_involves r a = Nat.eqb o r.
Proof. intros a o r H1 H2. destruct a; simpl in *; try discriminate; congruence. Qed.

Lemma proj_ok_local : forall univ a o,
  is_local_action a = true -> act_owner a = Some o -> proj_ok univ a -> In o univ.
Proof.
  intros univ a o H1 H2 H3. destruct a; simpl in *; try discriminate;
    inversion H2; subst; exact H3.
Qed.

Lemma nat_in_list_In : forall x xs, In x xs -> nat_in_list x xs = true.
Proof.
  intros x xs H. unfold nat_in_list. apply existsb_exists.
  exists x. split; [exact H | apply Nat.eqb_refl].
Qed.

Lemma proj_role_app : forall r t1 t2,
  proj_role r (t1 ++ t2) = proj_role r t1 ++ proj_role r t2.
Proof. intros. unfold proj_role. apply filter_app. Qed.

Lemma proj_role_concat : forall r ls,
  proj_role r (concat ls) = concat (map (proj_role r) ls).
Proof.
  intros r ls. induction ls as [|l ls IH]; simpl; [reflexivity|].
  rewrite proj_role_app, IH. reflexivity.
Qed.

(** ** [pcs_of] Algebra *)

Lemma pcs_of_ext : forall univ f g,
  (forall r, In r univ -> f r = g r) -> pcs_of univ f = pcs_of univ g.
Proof.
  intros univ f g H. unfold pcs_of. apply map_ext_in.
  intros r Hr. rewrite (H r Hr). reflexivity.
Qed.

Lemma lookup_pcs_of : forall univ f r,
  In r univ -> lookup_pc r (pcs_of univ f) = Some (f r).
Proof.
  intros univ f r. induction univ as [|a u IH]; simpl; intros Hin; [contradiction|].
  destruct (Nat.eqb_spec a r) as [<-|Hne]; [reflexivity|].
  destruct Hin as [Heq|Hin]; [contradiction|exact (IH Hin)].
Qed.

Lemma update_pcs_of : forall univ f r x,
  NoDup univ ->
  update_pc r x (pcs_of univ f) =
  pcs_of univ (fun r' => if Nat.eqb r' r then x else f r').
Proof.
  intros univ f r x. induction univ as [|a u IH]; simpl; intros Hnd; [reflexivity|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct (Nat.eqb_spec a r) as [<-|Hne].
  - f_equal. apply pcs_of_ext. intros r' Hr'.
    destruct (Nat.eqb_spec r' a); [subst; contradiction | reflexivity].
  - f_equal. exact (IH Hnd').
Qed.

Lemma advance_pcs_of : forall univ f ps,
  advance_barrier_pcs ps (pcs_of univ f) =
  pcs_of univ (fun r => if nat_in_list r ps then tl (f r) else f r).
Proof.
  intros univ f ps. induction univ as [|a u IH]; simpl; [reflexivity|].
  rewrite IH. destruct (nat_in_list a ps); [destruct (f a)|]; reflexivity.
Qed.

(** ** Outcome Lemmas *)

Lemma run_outcome_app : forall st t1 t2,
  run_actions_outcome st (t1 ++ t2) =
  match run_actions_outcome st t1 with
  | ExecOk st1 => run_actions_outcome st1 t2
  | o => o
  end.
Proof.
  intros st t1 t2. induction t1 as [|a t1 IH] in st |- *; simpl; [reflexivity|].
  destruct (epoch_step_outcome st a); auto.
Qed.

Lemma bar_not_blocked : forall st b ps th,
  epoch_step_outcome st (ActBarSync b ps th) <> StepBlocked.
Proof.
  intros st b ps th. unfold epoch_step_outcome.
  destruct (negb (act_wf st _)); [discriminate|].
  destruct (epoch_step_core st _); discriminate.
Qed.

(** Shape metadata never changes along a step (copy of the corresponding
    lemma of [AsyncCpAsyncRing], which this file must not import). *)
Lemma proj_fold_left_meta : forall A (f : epoch_state -> A -> epoch_state) xs st0 st,
  es_n_roles st0 = es_n_roles st ->
  es_n_slots st0 = es_n_slots st ->
  es_role_threads st0 = es_role_threads st ->
  (forall acc x,
     es_n_roles (f acc x) = es_n_roles acc /\
     es_n_slots (f acc x) = es_n_slots acc /\
     es_role_threads (f acc x) = es_role_threads acc) ->
  es_n_roles (fold_left f xs st0) = es_n_roles st /\
  es_n_slots (fold_left f xs st0) = es_n_slots st /\
  es_role_threads (fold_left f xs st0) = es_role_threads st.
Proof.
  intros A f xs st0 st H1 H2 H3 Hf.
  induction xs as [|x rest IH] in st0, H1, H2, H3 |- *; simpl.
  - repeat split; assumption.
  - destruct (Hf st0 x) as [G1 [G2 G3]].
    apply IH; congruence.
Qed.

Lemma proj_step_meta : forall st act st',
  epoch_step st act = Some st' ->
  es_n_roles st' = es_n_roles st /\
  es_n_slots st' = es_n_slots st /\
  es_role_threads st' = es_role_threads st.
Proof. exact epoch_step_shape. Qed.

Lemma proj_run_ok_meta : forall st tr st',
  run_actions_outcome st tr = ExecOk st' ->
  es_n_roles st' = es_n_roles st /\ es_role_threads st' = es_role_threads st.
Proof.
  intros st tr. induction tr as [|a tr IH] in st |- *; intros st' H; simpl in H.
  - inversion H; subst. split; reflexivity.
  - destruct (epoch_step_outcome st a) as [st1| |] eqn:Hs; try discriminate.
    assert (Hst : epoch_step st a = Some st1)
      by (rewrite epoch_step_outcome_compat, Hs; reflexivity).
    destruct (proj_step_meta _ _ _ Hst) as [A1 [_ A3]].
    destruct (IH _ _ H) as [B1 B3]. split; congruence.
Qed.

(** ** Trace-Level Bridge: a Linear Run is One Interleaving *)

Section TraceBridge.
  Variable univ : list role_id.
  Hypothesis Hnd : NoDup univ.

  Lemma trace_head_lookup : forall a tr tl r,
    proj_ok univ a ->
    proj_involves r a = true -> In r univ ->
    lookup_pc r (pcs_of univ (fun r' => proj_role r' (a :: tr) ++ tl r')) =
    Some (a :: (proj_role r tr ++ tl r)).
  Proof.
    intros a tr tl r _ Hinv Hin. rewrite lookup_pcs_of by exact Hin.
    unfold proj_role. simpl. rewrite Hinv. reflexivity.
  Qed.

  (** The pcs reached by firing the head action [a] of the trace. *)
  Lemma trace_head_pcs_local : forall a o tr tl,
    is_local_action a = true -> act_owner a = Some o ->
    update_pc o (proj_role o tr ++ tl o)
      (pcs_of univ (fun r => proj_role r (a :: tr) ++ tl r)) =
    pcs_of univ (fun r => proj_role r tr ++ tl r).
  Proof.
    intros a o tr tl Hloc Ho. rewrite update_pcs_of by exact Hnd.
    apply pcs_of_ext. intros r _. unfold proj_role. simpl.
    rewrite (proj_involves_local a o r Hloc Ho).
    destruct (Nat.eqb_spec r o) as [->|Hne]; [rewrite ?Nat.eqb_refl; reflexivity|].
    destruct (Nat.eqb_spec o r); [congruence | reflexivity].
  Qed.

  Lemma trace_head_pcs_bar : forall b ps th tr tl,
    advance_barrier_pcs ps
      (pcs_of univ (fun r => proj_role r (ActBarSync b ps th :: tr) ++ tl r)) =
    pcs_of univ (fun r => proj_role r tr ++ tl r).
  Proof.
    intros b ps th tr tl. rewrite advance_pcs_of. apply pcs_of_ext.
    intros r _. unfold proj_role. simpl.
    destruct (nat_in_list r ps); reflexivity.
  Qed.

  Lemma trace_head_all_at_barrier : forall b ps th tr tl,
    incl ps univ ->
    all_at_barrier b ps th
      (pcs_of univ (fun r => proj_role r (ActBarSync b ps th :: tr) ++ tl r)).
  Proof.
    intros b ps th tr tl Hincl r Hr.
    eexists. apply trace_head_lookup;
      [split; [intros ->; destruct Hr | exact Hincl] | simpl; apply nat_in_list_In; exact Hr
      | apply Hincl; exact Hr].
  Qed.

  Lemma trace_head_step_ok : forall a tr tl st st1,
    proj_ok univ a ->
    epoch_step_outcome st a = StepOk st1 ->
    conc_step st (pcs_of univ (fun r => proj_role r (a :: tr) ++ tl r))
      (ConcOk st1 (pcs_of univ (fun r => proj_role r tr ++ tl r))).
  Proof.
    intros a tr tl st st1 Hok Hs.
    destruct (is_local_action a) eqn:Hloc.
    - destruct (local_owner a Hloc) as [o Ho].
      pose proof (proj_ok_local univ a o Hloc Ho Hok) as Hin.
      rewrite <- (trace_head_pcs_local a o tr tl Hloc Ho).
      eapply ConcStepLocalOk; [| exact Hloc | exact Hs].
      apply trace_head_lookup; [exact Hok | | exact Hin].
      rewrite (proj_involves_local a o o Hloc Ho). apply Nat.eqb_refl.
    - destruct a; try discriminate Hloc; try (simpl in Hok; contradiction).
      destruct Hok as [Hne Hincl].
      match goal with
      | |- context [ActBarSync ?b ?ps ?th] => rewrite <- (trace_head_pcs_bar b ps th tr tl)
      end.
      eapply ConcStepBarrierOk; [exact Hne | | exact Hs].
      apply trace_head_all_at_barrier. exact Hincl.
  Qed.

  Lemma trace_head_step_err : forall a tr tl st,
    proj_ok univ a ->
    epoch_step_outcome st a = StepErr ->
    conc_step st (pcs_of univ (fun r => proj_role r (a :: tr) ++ tl r)) ConcErr.
  Proof.
    intros a tr tl st Hok Hs.
    destruct (is_local_action a) eqn:Hloc.
    - destruct (local_owner a Hloc) as [o Ho].
      pose proof (proj_ok_local univ a o Hloc Ho Hok) as Hin.
      eapply ConcStepLocalErr; [| exact Hloc | exact Hs].
      apply trace_head_lookup; [exact Hok | | exact Hin].
      rewrite (proj_involves_local a o o Hloc Ho). apply Nat.eqb_refl.
    - destruct a; try discriminate Hloc; try (simpl in Hok; contradiction).
      destruct Hok as [Hne Hincl].
      eapply ConcStepBarrierErr; [exact Hne | | exact Hs].
      apply trace_head_all_at_barrier. exact Hincl.
  Qed.

  Lemma trace_head_step_blocked : forall a tr tl st,
    proj_ok univ a ->
    epoch_step_outcome st a = StepBlocked ->
    let pcs := pcs_of univ (fun r => proj_role r (a :: tr) ++ tl r) in
    conc_step st pcs (ConcBlocked st pcs).
  Proof.
    intros a tr tl st Hok Hs pcs.
    destruct (is_local_action a) eqn:Hloc.
    - destruct (local_owner a Hloc) as [o Ho].
      pose proof (proj_ok_local univ a o Hloc Ho Hok) as Hin.
      eapply ConcStepLocalBlocked; [| exact Hloc | exact Hs].
      apply trace_head_lookup; [exact Hok | | exact Hin].
      rewrite (proj_involves_local a o o Hloc Ho). apply Nat.eqb_refl.
    - destruct a; try discriminate Hloc; try (simpl in Hok; contradiction).
      exfalso. exact (bar_not_blocked _ _ _ _ Hs).
  Qed.

  (** A successful linear run of [tr] is reached by [length tr] concurrent
      steps from the projected programs (each followed by its tail [tl r]). *)
  Theorem trace_ok_reach : forall tr st st' tl,
    Forall (proj_ok univ) tr ->
    run_actions_outcome st tr = ExecOk st' ->
    conc_reach_n (length tr) st (pcs_of univ (fun r => proj_role r tr ++ tl r))
      st' (pcs_of univ tl).
  Proof.
    intros tr. induction tr as [|a tr IH]; intros st st' tl Hall Hrun; simpl in Hrun.
    - inversion Hrun; subst.
      replace (pcs_of univ (fun r => proj_role r [] ++ tl r)) with (pcs_of univ tl)
        by (apply pcs_of_ext; reflexivity).
      constructor.
    - inversion Hall as [|? ? Hok Hall']; subst.
      destruct (epoch_step_outcome st a) as [st1| |] eqn:Hs; try discriminate.
      simpl. eapply ConcReachStep; [eapply trace_head_step_ok; eassumption |].
      exact (IH st1 st' tl Hall' Hrun).
  Qed.

  Theorem trace_err_reach : forall tr st tl,
    Forall (proj_ok univ) tr ->
    run_actions_outcome st tr = ExecErr ->
    exists k st1 pcs1,
      conc_reach_n k st (pcs_of univ (fun r => proj_role r tr ++ tl r)) st1 pcs1 /\
      conc_step st1 pcs1 ConcErr.
  Proof.
    intros tr. induction tr as [|a tr IH]; intros st tl Hall Hrun; simpl in Hrun;
      [discriminate|].
    inversion Hall as [|? ? Hok Hall']; subst.
    destruct (epoch_step_outcome st a) as [st1| |] eqn:Hs; try discriminate.
    - destruct (IH st1 tl Hall' Hrun) as [k [st2 [pcs2 [Hr He]]]].
      exists (S k), st2, pcs2. split; [|exact He].
      eapply ConcReachStep; [eapply trace_head_step_ok; eassumption | exact Hr].
    - exists 0. eexists. eexists. split; [constructor|].
      eapply trace_head_step_err; eassumption.
  Qed.

  Theorem trace_blocked_reach : forall tr st tl,
    Forall (proj_ok univ) tr ->
    run_actions_outcome st tr = ExecBlocked ->
    exists k st1 pcs1,
      conc_reach_n k st (pcs_of univ (fun r => proj_role r tr ++ tl r)) st1 pcs1 /\
      conc_step st1 pcs1 (ConcBlocked st1 pcs1).
  Proof.
    intros tr. induction tr as [|a tr IH]; intros st tl Hall Hrun; simpl in Hrun;
      [discriminate|].
    inversion Hall as [|? ? Hok Hall']; subst.
    destruct (epoch_step_outcome st a) as [st1| |] eqn:Hs; try discriminate.
    - destruct (IH st1 tl Hall' Hrun) as [k [st2 [pcs2 [Hr He]]]].
      exists (S k), st2, pcs2. split; [|exact He].
      eapply ConcReachStep; [eapply trace_head_step_ok; eassumption | exact Hr].
    - exists 0. eexists. eexists. split; [constructor|].
      exact (trace_head_step_blocked a tr tl st Hok Hs).
  Qed.
End TraceBridge.

Lemma conc_reach_exec : forall k st pcs st1 pcs1 o,
  conc_reach_n k st pcs st1 pcs1 ->
  exec_concurrent st1 pcs1 o -> exec_concurrent st pcs o.
Proof.
  intros k st pcs st1 pcs1 o Hr. induction Hr; intros He; [exact He|].
  eapply ExecConcStepOk; [eassumption | auto].
Qed.

(** ** Statement Traces with Branch / Trip-Count Oracles *)

Definition threads_sum (T : role_id -> nat) (rs : list role_id) : nat :=
  fold_right (fun r acc => T r + acc) 0 rs.

Fixpoint stmt_trace (T : role_id -> nat) (bo : list nat -> bool) (tc : list nat -> nat)
    (cfg : async_check_cfg) (roles : list role_id) (el : bool) (it : nat)
    (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
  match s with
  | AsyncSkip => []
  | AsyncPrim pr => lower_prim_actions roles pr
  | AsyncNvvm op => lower_nvvm_op cfg roles el it op
  | AsyncSmemLoad _ _ slot _ =>
      map (fun r => ActGenericRead r (acc_slot_index cfg slot it)) roles
  | AsyncSmemStore _ _ slot _ =>
      map (fun r => ActGenericWrite r (acc_slot_index cfg slot it)) roles
  | AsyncBarrier site => [ActBarSync 0 roles (threads_sum T roles)]
  | AsyncSeq s1 s2 =>
      stmt_trace T bo tc cfg roles el it (p ++ [0]) s1 ++
      stmt_trace T bo tc cfg roles el it (p ++ [1]) s2
  | AsyncBranchIf _ tb eo =>
      if bo p then stmt_trace T bo tc cfg roles el it (p ++ [0]) tb
      else match eo with
           | Some eb => stmt_trace T bo tc cfg roles el it (p ++ [1]) eb
           | None => []
           end
  | AsyncRoleIf _ active el' tb eo =>
      stmt_trace T bo tc cfg active el' it (p ++ [0]) tb ++
      match eo with
      | Some eb => stmt_trace T bo tc cfg (complement_roles roles active) false it (p ++ [1]) eb
      | None => []
      end
  | AsyncFor _ _ _ _ _ body =>
      concat (map (fun i => stmt_trace T bo tc cfg roles el i (p ++ [i]) body)
                  (seq it (tc p - it)))
  | AsyncLocalIf _ body => stmt_trace T bo tc cfg roles el it (p ++ [0]) body
  | AsyncBranchIfV _ rs tb eb =>
      (* the trace of [brv_desugar]: each arm then its monitor-only carry *)
      if bo p then stmt_trace T bo tc cfg roles el it ((p ++ [0]) ++ [0]) tb ++ lower_prim_actions roles (brv_carry_prim br_then rs)
      else stmt_trace T bo tc cfg roles el it ((p ++ [1]) ++ [0]) eb ++ lower_prim_actions roles (brv_carry_prim br_else rs)
  end.

Definition stmt_role_pcs (T : role_id -> nat) (bo : list nat -> bool) (tc : list nat -> nat)
    (cfg : async_check_cfg) (univ roles : list role_id) (el : bool) (it : nat)
    (s : async_mlir_stmt) : role_pcs :=
  pcs_of univ (fun r => proj_role r (stmt_trace T bo tc cfg roles el it [] s)).

Definition nvvm_named_barrierb (op : nvvm_op) : bool :=
  match op with NvvmNamedBarrier _ _ _ _ => true | _ => false end.

(** Static role well-formedness: every role set used is inside [univ], and
    every barrier ([gpu.barrier] or named) is executed by a non-empty set. *)
Fixpoint stmt_roles_ok (univ roles : list role_id) (s : async_mlir_stmt) : Prop :=
  incl roles univ /\
  match s with
  | AsyncBarrier _ => roles <> []
  | AsyncNvvm op => nvvm_named_barrierb op = true -> roles <> []
  | AsyncFor _ _ _ _ _ body => stmt_roles_ok univ roles body
  | AsyncRoleIf _ active _ tb eo =>
      stmt_roles_ok univ active tb /\
      match eo with
      | Some eb => stmt_roles_ok univ (complement_roles roles active) eb
      | None => True
      end
  | AsyncBranchIf _ tb eo =>
      stmt_roles_ok univ roles tb /\
      match eo with Some eb => stmt_roles_ok univ roles eb | None => True end
  | AsyncSeq s1 s2 => stmt_roles_ok univ roles s1 /\ stmt_roles_ok univ roles s2
  | AsyncLocalIf _ body => stmt_roles_ok univ roles body
  | AsyncBranchIfV _ _ tb eb => stmt_roles_ok univ roles tb /\ stmt_roles_ok univ roles eb
  | _ => True
  end.

(** Every [gpu.barrier] is reached by the full CTA [seq 0 nr]. *)
Fixpoint stmt_bar_scoped (nr : nat) (roles : list role_id) (s : async_mlir_stmt) : Prop :=
  match s with
  | AsyncBarrier _ => roles = seq 0 nr
  | AsyncFor _ _ _ _ _ body => stmt_bar_scoped nr roles body
  | AsyncRoleIf _ active _ tb eo =>
      stmt_bar_scoped nr active tb /\
      match eo with
      | Some eb => stmt_bar_scoped nr (complement_roles roles active) eb
      | None => True
      end
  | AsyncBranchIf _ tb eo =>
      stmt_bar_scoped nr roles tb /\
      match eo with Some eb => stmt_bar_scoped nr roles eb | None => True end
  | AsyncSeq s1 s2 => stmt_bar_scoped nr roles s1 /\ stmt_bar_scoped nr roles s2
  | AsyncLocalIf _ body => stmt_bar_scoped nr roles body
  | AsyncBranchIfV _ _ tb eb => stmt_bar_scoped nr roles tb /\ stmt_bar_scoped nr roles eb
  | _ => True
  end.

(** Induction principle with an induction hypothesis for optional else-arms. *)
Definition opt_P (P : async_mlir_stmt -> Prop) (eo : option async_mlir_stmt) : Prop :=
  match eo with Some eb => P eb | None => True end.

Section StmtInd.
  Variable P : async_mlir_stmt -> Prop.
  Hypothesis HPrim : forall pr, P (AsyncPrim pr).
  Hypothesis HNvvm : forall op, P (AsyncNvvm op).
  Hypothesis HLoad : forall d ptr slot w, P (AsyncSmemLoad d ptr slot w).
  Hypothesis HStore : forall v ptr slot w, P (AsyncSmemStore v ptr slot w).
  Hypothesis HBar : forall site, P (AsyncBarrier site).
  Hypothesis HFor : forall iv lo hi step iargs body, P body -> P (AsyncFor iv lo hi step iargs body).
  Hypothesis HRoleIf : forall pred active el tb eo,
    P tb -> opt_P P eo -> P (AsyncRoleIf pred active el tb eo).
  Hypothesis HBranch : forall cond tb eo, P tb -> opt_P P eo -> P (AsyncBranchIf cond tb eo).
  Hypothesis HSeq : forall s1 s2, P s1 -> P s2 -> P (AsyncSeq s1 s2).
  Hypothesis HSkip : P AsyncSkip.
  Hypothesis HLocal : forall cond body, P body -> P (AsyncLocalIf cond body).
  Hypothesis HBrV : forall cond rs tb eb, P tb -> P eb -> P (AsyncBranchIfV cond rs tb eb).

  Fixpoint stmt_ind' (s : async_mlir_stmt) : P s :=
    match s with
    | AsyncPrim pr => HPrim pr
    | AsyncNvvm op => HNvvm op
    | AsyncSmemLoad d ptr slot w => HLoad d ptr slot w
    | AsyncSmemStore v ptr slot w => HStore v ptr slot w
    | AsyncBarrier site => HBar site
    | AsyncFor iv lo hi step iargs body => HFor iv lo hi step iargs body (stmt_ind' body)
    | AsyncRoleIf pred active el tb eo =>
        HRoleIf pred active el tb eo (stmt_ind' tb)
          (match eo as eo' return opt_P P eo' with
           | Some eb => stmt_ind' eb
           | None => I
           end)
    | AsyncBranchIf cond tb eo =>
        HBranch cond tb eo (stmt_ind' tb)
          (match eo as eo' return opt_P P eo' with
           | Some eb => stmt_ind' eb
           | None => I
           end)
    | AsyncSeq s1 s2 => HSeq s1 s2 (stmt_ind' s1) (stmt_ind' s2)
    | AsyncSkip => HSkip
    | AsyncLocalIf cond body => HLocal cond body (stmt_ind' body)
    | AsyncBranchIfV cond rs tb eb => HBrV cond rs tb eb (stmt_ind' tb) (stmt_ind' eb)
    end.
End StmtInd.

Ltac g8_proj Ha Hincl :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  apply in_flat_map in Ha as [r [Hr Ha]];
  repeat match goal with
         | H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H]
         | H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- _]]
         | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
         | H : In _ [] |- _ => destruct H
         end; simpl; apply Hincl; exact Hr.

Lemma lower_nvvm_proj_ok : forall univ cfg roles el it op,
  incl roles univ ->
  (nvvm_named_barrierb op = true -> roles <> []) ->
  Forall (proj_ok univ) (lower_nvvm_op cfg roles el it op).
Proof.
  intros univ cfg roles el it op Hincl Hnb. apply Forall_forall. intros a Ha.
  destruct op; simpl in Ha; try contradiction;
    try (apply in_map_iff in Ha; destruct Ha as [r [<- Hr]]; simpl; apply Hincl; exact Hr).
  - destruct Ha as [<- | []]. simpl. split; [apply Hnb; reflexivity | exact Hincl].
  - apply in_flat_map in Ha as [r [Hr Ha]]. apply in_map_iff in Ha as [b [<- _]].
    simpl. apply Hincl. exact Hr.
  (* the Group 8 ops (#1697): one role per [flat_map] block *)
  all: idtac.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl. (* the S1 staging store *)
  - g8_proj Ha Hincl. (* the S1 accumulator read (review 041) *)
  - g8_proj Ha Hincl. (* NvvmHwExpF32 *)
  - g8_proj Ha Hincl. (* NvvmHwDivF32 *)
  - g8_proj Ha Hincl. (* NvvmShflBflyF32 *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmSqrtRnF *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmGlobalVecLoad *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmGlobalSelectVecLoad4 *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmSmemVecLoadAt *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmSmemVecStoreN *)
  - g8_proj Ha Hincl. (* Wave 4 NvvmGlobalAligned16 *)
  - g8_proj Ha Hincl. (* the S2 tensor-map pointer *)
  - g8_proj Ha Hincl. (* the S3 SW128 descriptor builder *)
  - g8_proj Ha Hincl. (* the S3 descriptor-register wgmma *)
  - g8_proj Ha Hincl. (* the S3 register-A wgmma *)
  - g8_proj Ha Hincl. (* the S3 vector<2xi32> smem load *)
  - g8_proj Ha Hincl. (* the S3 warp butterfly shuffle *)
  - g8_proj Ha Hincl. (* the S3 warp idx shuffle *)
  - g8_proj Ha Hincl. (* the S3 ex2.approx.f32 *)
  - g8_proj Ha Hincl. (* the S3 rcp.approx.f32 *)
  - g8_proj Ha Hincl. (* the S3 tanh.approx.f32 *)
  - g8_proj Ha Hincl. (* the S3 rsqrt.approx.f32 *)
  - g8_proj Ha Hincl. (* the S3 vector<4xi32> smem load *)
  - g8_proj Ha Hincl. (* the S3 vector<2xf32> smem store *)
  - g8_proj Ha Hincl. (* the S3 vector<4xi32> smem store *)
  - apply in_flat_map in Ha as [r [Hr [<-|[<-|Ha]]]]; try (cbn; apply Hincl; exact Hr);
      apply in_app_or in Ha as [Ha|[<-|[]]];
      [apply in_flat_map in Ha as [x [_ [<-|[<-|[]]]]]; cbn; apply Hincl; exact Hr
      |cbn; apply Hincl; exact Hr].
  - destruct w0 as [[[[? ?] ?] ?] ?]; apply in_flat_map in Ha as [r [Hr Ha]];
      apply in_app_or in Ha as [Ha|[<-|[]]]; [|cbn; apply Hincl; exact Hr];
      cbn [fst] in Ha; apply in_app_or in Ha as [[<-|[<-|[<-|[<-|[]]]]]|Ha]; try (cbn; apply Hincl; exact Hr);
      apply in_flat_map in Ha as [[[[[? ?] ?] ?] ?] [_ [<-|[<-|[<-|[<-|[]]]]]]]; cbn; apply Hincl; exact Hr.
  - g8_proj Ha Hincl.
  - g8_proj Ha Hincl. (* NvvmStMatrixAt *)
  - g8_proj Ha Hincl. (* NvvmReduxSync *)
  - g8_proj Ha Hincl. (* NvvmHwSinF32 *)
  - g8_proj Ha Hincl. (* NvvmHwCosF32 *)
Qed.

Lemma stmt_trace_proj_ok : forall s T bo tc cfg univ roles el it p,
  stmt_roles_ok univ roles s ->
  Forall (proj_ok univ) (stmt_trace T bo tc cfg roles el it p s).
Proof.
  intros s. induction s as [pr | op | d ptr slot w | v ptr slot w | site
                         | iv lo hi step iargs body IH
                         | pred active el' tb eo IHt IHe
                         | cond tb eo IHt IHe
                         | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
    intros T bo tc cfg univ roles el it p [Hincl Hs]; simpl.
  - apply Forall_forall. intros a Ha. unfold lower_prim_actions in Ha.
    apply in_flat_map in Ha as [r [Hr Ha]]. apply in_app_or in Ha as [Ha|Ha];
      apply in_map_iff in Ha as [x [<- _]]; simpl; apply Hincl; exact Hr.
  - apply lower_nvvm_proj_ok; assumption.
  - apply Forall_forall. intros a Ha. apply in_map_iff in Ha as [r [<- Hr]].
    simpl. apply Hincl. exact Hr.
  - apply Forall_forall. intros a Ha. apply in_map_iff in Ha as [r [<- Hr]].
    simpl. apply Hincl. exact Hr.
  - constructor; [simpl; split; assumption | constructor].
  - apply Forall_forall. intros a Ha. apply in_concat in Ha as [l [Hl Ha]].
    apply in_map_iff in Hl as [i [<- _]].
    exact (proj1 (Forall_forall _ _) (IH T bo tc cfg univ roles el i _ Hs) a Ha).
  - destruct Hs as [Ht He]. apply Forall_app. split; [apply IHt; exact Ht|].
    destruct eo as [eb|]; [apply IHe; exact He | constructor].
  - destruct Hs as [Ht He]. destruct (bo p); [apply IHt; exact Ht|].
    destruct eo as [eb|]; [apply IHe; exact He | constructor].
  - destruct Hs as [H1 H2]. apply Forall_app. split; [apply IH1 | apply IH2]; assumption.
  - constructor.
  - apply IHl. exact Hs.
  - destruct Hs as [Ht He].
    assert (Hc : forall pick, Forall (proj_ok univ) (lower_prim_actions roles (brv_carry_prim pick vrs))).
    { intros pick. apply Forall_forall. intros a Ha. unfold lower_prim_actions in Ha.
      apply in_flat_map in Ha as [r [Hr Ha]]. apply in_app_or in Ha as [Ha|Ha];
        apply in_map_iff in Ha as [x [<- _]]; simpl; apply Hincl; exact Hr. }
    destruct (bo p); apply Forall_app; (split; [|apply Hc]); [apply IHvt; exact Ht|apply IHve; exact He].
Qed.

(** The trace at path [p] depends only on the oracles at paths extending [p]. *)
Lemma stmt_trace_agree : forall s T cfg bo1 tc1 bo2 tc2 roles el it p,
  (forall q, bo1 (p ++ q) = bo2 (p ++ q)) ->
  (forall q, tc1 (p ++ q) = tc2 (p ++ q)) ->
  stmt_trace T bo1 tc1 cfg roles el it p s = stmt_trace T bo2 tc2 cfg roles el it p s.
Proof.
  intros s. induction s as [pr | op | d ptr slot w | v ptr slot w | site
                         | iv lo hi step iargs body IH
                         | pred active el' tb eo IHt IHe
                         | cond tb eo IHt IHe
                         | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
    intros T cfg bo1 tc1 bo2 tc2 roles el it p Hb Ht; simpl; try reflexivity.
  - assert (Htp : tc1 p = tc2 p) by (rewrite <- (app_nil_r p); apply Ht).
    rewrite Htp. f_equal. apply map_ext. intros i. apply IH;
      intros q; rewrite <- app_assoc; [apply Hb | apply Ht].
  - f_equal; [apply IHt; intros q; rewrite <- app_assoc; [apply Hb | apply Ht]|].
    destruct eo as [eb|]; [|reflexivity].
    apply IHe; intros q; rewrite <- app_assoc; [apply Hb | apply Ht].
  - assert (Hbp : bo1 p = bo2 p) by (rewrite <- (app_nil_r p); apply Hb).
    rewrite Hbp. destruct (bo2 p); [apply IHt; intros q; rewrite <- app_assoc; [apply Hb | apply Ht]|].
    destruct eo as [eb|]; [|reflexivity].
    apply IHe; intros q; rewrite <- app_assoc; [apply Hb | apply Ht].
  - f_equal; [apply IH1 | apply IH2]; intros q; rewrite <- app_assoc;
      [apply Hb | apply Ht | apply Hb | apply Ht].
  - apply IHl; intros q; rewrite <- app_assoc; [apply Hb | apply Ht].
  - assert (Hbp : bo1 p = bo2 p) by (rewrite <- (app_nil_r p); apply Hb).
    rewrite Hbp. destruct (bo2 p); f_equal; [apply IHvt|apply IHve]; intros q; rewrite <- !app_assoc;
      [apply Hb | apply Ht | apply Hb | apply Ht].
Qed.

(** Path prefix test used to glue oracles of disjoint subtrees. *)
Fixpoint prefixb (p q : list nat) : bool :=
  match p, q with
  | [], _ => true
  | x :: p', y :: q' => Nat.eqb x y && prefixb p' q'
  | _ :: _, [] => false
  end.

Lemma prefixb_app : forall p a b, prefixb (p ++ a) (p ++ b) = prefixb a b.
Proof.
  intros p a b. induction p as [|x p IH]; simpl; [reflexivity|].
  rewrite Nat.eqb_refl. exact IH.
Qed.

Lemma prefixb_ext : forall p i q, prefixb (p ++ [i]) ((p ++ [i]) ++ q) = true.
Proof.
  intros p i q. rewrite <- app_assoc, prefixb_app. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma prefixb_other : forall p i j q, i <> j -> prefixb (p ++ [i]) ((p ++ [j]) ++ q) = false.
Proof.
  intros p i j q Hne. rewrite <- app_assoc, prefixb_app. simpl.
  destruct (Nat.eqb_spec i j); [contradiction | reflexivity].
Qed.

Lemma prefixb_self : forall p i, prefixb (p ++ [i]) p = false.
Proof.
  intros p i. rewrite <- (app_nil_r p) at 2. rewrite prefixb_app. reflexivity.
Qed.

Lemma path_ext_neq : forall (p : list nat) i q, (p ++ [i]) ++ q <> p.
Proof.
  intros p i q H. apply (f_equal (@length nat)) in H.
  rewrite !length_app in H. simpl in H. lia.
Qed.

Lemma for_trace_unfold : forall T bo tc cfg roles el it p iv lo hi step iargs body,
  stmt_trace T bo tc cfg roles el it p (AsyncFor iv lo hi step iargs body) =
  concat (map (fun i => stmt_trace T bo tc cfg roles el i (p ++ [i]) body)
              (seq it (tc p - it))).
Proof. reflexivity. Qed.

Lemma ok_ne_err : forall st, ExecOk st <> ExecErr.
Proof. discriminate. Qed.

Lemma blocked_ne_err : ExecBlocked <> ExecErr.
Proof. discriminate. Qed.

(** ** Lockstep Runs Are Traces *)

(** Every lockstep execution follows the trace of SOME oracle.  For error
    outcomes, [gpu.barrier] must be full-CTA ([stmt_bar_scoped]): otherwise
    [exec_stmt] fails on the scope check, which is not an action. *)
Theorem exec_stmt_trace_exists : forall cfg roles el it s st o,
  exec_stmt cfg roles el it s st o ->
  forall p, (o <> ExecErr \/ stmt_bar_scoped (es_n_roles st) roles s) ->
  exists bo tc,
    run_actions_outcome st (stmt_trace (es_role_threads st) bo tc cfg roles el it p s) = o.
Proof.
  intros cfg roles el it s st o Hexec.
  induction Hexec; intros q Hsc.
  - exists (fun _ => true), (fun _ => 0). reflexivity.
  - exists (fun _ => true), (fun _ => 0). exact H.
  - exists (fun _ => true), (fun _ => 0). exact H.
  - exists (fun _ => true), (fun _ => 0). exact H.
  - exists (fun _ => true), (fun _ => 0). exact H.
  - (* Barrier *)
    exists (fun _ => true), (fun _ => 0). simpl.
    unfold exec_barrier_outcome in H.
    change (role_threads_sum st roles) with (threads_sum (es_role_threads st) roles) in H.
    destruct (nat_list_eqb roles (seq 0 (es_n_roles st))) eqn:E.
    + rewrite <- H. destruct (epoch_step_outcome st _); reflexivity.
    + subst o. destruct Hsc as [Hne | Hsc]; [contradiction Hne; reflexivity|].
      simpl in Hsc. subst roles. rewrite (proj2 (nat_list_eqb_eq _ _) eq_refl) in E.
      discriminate.
  - (* SeqOk *)
    destruct (IHHexec1 (q ++ [0]) (or_introl (ok_ne_err _))) as [bo1 [tc1 H1]].
    destruct (proj_run_ok_meta _ _ _ H1) as [Hnr HT].
    assert (Hsc2 : o <> ExecErr \/ stmt_bar_scoped (es_n_roles st1) roles s2).
    { rewrite Hnr. destruct Hsc as [Hne | [_ Hs2]]; [left | right]; assumption. }
    destruct (IHHexec2 (q ++ [1]) Hsc2) as [bo2 [tc2 H2]]. rewrite HT in H2.
    exists (fun x => if prefixb (q ++ [0]) x then bo1 x else bo2 x),
           (fun x => if prefixb (q ++ [0]) x then tc1 x else tc2 x).
    simpl. rewrite run_outcome_app.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [| intros x; rewrite prefixb_ext; reflexivity | intros x; rewrite prefixb_ext; reflexivity].
    rewrite H1.
    erewrite stmt_trace_agree with (bo2 := bo2) (tc2 := tc2);
      [exact H2 | intros x; rewrite prefixb_other by discriminate; reflexivity
                | intros x; rewrite prefixb_other by discriminate; reflexivity].
  - (* SeqBlocked *)
    destruct (IHHexec (q ++ [0]) (or_introl blocked_ne_err)) as [bo1 [tc1 H1]].
    exists bo1, tc1. simpl. rewrite run_outcome_app, H1. reflexivity.
  - (* SeqErr *)
    assert (Hsc1 : ExecErr <> ExecErr \/ stmt_bar_scoped (es_n_roles st) roles s1).
    { destruct Hsc as [Hne | [Hs1 _]]; [left | right]; assumption. }
    destruct (IHHexec (q ++ [0]) Hsc1) as [bo1 [tc1 H1]].
    exists bo1, tc1. simpl. rewrite run_outcome_app, H1. reflexivity.
  - (* BranchTrue *)
    assert (Hsc1 : o <> ExecErr \/ stmt_bar_scoped (es_n_roles st) roles tb).
    { destruct Hsc as [Hne | [Hs1 _]]; [left | right]; assumption. }
    destruct (IHHexec (q ++ [0]) Hsc1) as [bo1 [tc1 H1]].
    exists (fun x => if prefixb (q ++ [0]) x then bo1 x else true), tc1.
    simpl. rewrite prefixb_self.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [exact H1 | intros x; rewrite prefixb_ext; reflexivity | reflexivity].
  - (* BranchFalseSome *)
    assert (Hsc1 : o <> ExecErr \/ stmt_bar_scoped (es_n_roles st) roles eb).
    { destruct Hsc as [Hne | [_ Hs1]]; [left | right]; assumption. }
    destruct (IHHexec (q ++ [1]) Hsc1) as [bo1 [tc1 H1]].
    exists (fun x => if prefixb (q ++ [1]) x then bo1 x else false), tc1.
    simpl. rewrite prefixb_self.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [exact H1 | intros x; rewrite prefixb_ext; reflexivity | reflexivity].
  - (* BranchFalseNone *)
    exists (fun _ => false), (fun _ => 0). reflexivity.
  - (* RoleIfNone *)
    assert (Hsc1 : o <> ExecErr \/ stmt_bar_scoped (es_n_roles st) active tb).
    { destruct Hsc as [Hne | [Hs1 _]]; [left | right]; assumption. }
    destruct (IHHexec (q ++ [0]) Hsc1) as [bo1 [tc1 H1]].
    exists bo1, tc1. simpl. rewrite app_nil_r. exact H1.
  - (* RoleIfSomeOk *)
    destruct (IHHexec1 (q ++ [0]) (or_introl (ok_ne_err _))) as [bo1 [tc1 H1]].
    destruct (proj_run_ok_meta _ _ _ H1) as [Hnr HT].
    assert (Hsc2 : o <> ExecErr \/
                   stmt_bar_scoped (es_n_roles st1) (complement_roles roles active) eb).
    { rewrite Hnr. destruct Hsc as [Hne | [_ Hs2]]; [left | right]; assumption. }
    destruct (IHHexec2 (q ++ [1]) Hsc2) as [bo2 [tc2 H2]]. rewrite HT in H2.
    exists (fun x => if prefixb (q ++ [0]) x then bo1 x else bo2 x),
           (fun x => if prefixb (q ++ [0]) x then tc1 x else tc2 x).
    simpl. rewrite run_outcome_app.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [| intros x; rewrite prefixb_ext; reflexivity | intros x; rewrite prefixb_ext; reflexivity].
    rewrite H1.
    erewrite stmt_trace_agree with (bo2 := bo2) (tc2 := tc2);
      [exact H2 | intros x; rewrite prefixb_other by discriminate; reflexivity
                | intros x; rewrite prefixb_other by discriminate; reflexivity].
  - (* RoleIfSomeBlocked *)
    destruct (IHHexec (q ++ [0]) (or_introl blocked_ne_err)) as [bo1 [tc1 H1]].
    exists bo1, tc1. simpl. rewrite run_outcome_app, H1. reflexivity.
  - (* RoleIfSomeErr *)
    assert (Hsc1 : ExecErr <> ExecErr \/ stmt_bar_scoped (es_n_roles st) active tb).
    { destruct Hsc as [Hne | [Hs1 _]]; [left | right]; assumption. }
    destruct (IHHexec (q ++ [0]) Hsc1) as [bo1 [tc1 H1]].
    exists bo1, tc1. simpl. rewrite run_outcome_app, H1. reflexivity.
  - (* ForZero *)
    exists (fun _ => true), (fun _ => it). simpl. rewrite Nat.sub_diag. reflexivity.
  - (* ForStepOk *)
    destruct (IHHexec1 (q ++ [it]) (or_introl (ok_ne_err _))) as [bo1 [tc1 H1]].
    destruct (proj_run_ok_meta _ _ _ H1) as [Hnr HT].
    assert (Hsc2 : o <> ExecErr \/
                   stmt_bar_scoped (es_n_roles st1) roles (AsyncFor iv lo hi step iargs body)).
    { rewrite Hnr. exact Hsc. }
    destruct (IHHexec2 q Hsc2) as [bo2 [tc2 H2]]. rewrite HT in H2.
    rewrite for_trace_unfold in H2.
    exists (fun x => if prefixb (q ++ [it]) x then bo1 x else bo2 x),
           (fun x => if list_eq_dec Nat.eq_dec x q then Nat.max (S it) (tc2 q)
                     else if prefixb (q ++ [it]) x then tc1 x else tc2 x).
    rewrite for_trace_unfold.
    destruct (list_eq_dec Nat.eq_dec q q) as [_|Hne]; [|contradiction Hne; reflexivity].
    replace (Nat.max (S it) (tc2 q) - it) with (S (tc2 q - S it)) by lia.
    cbn [seq map concat]. rewrite run_outcome_app.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [| intros x; rewrite prefixb_ext; reflexivity
       | intros x; destruct (list_eq_dec Nat.eq_dec _ q) as [E|_];
           [exfalso; exact (path_ext_neq _ _ _ E) | rewrite prefixb_ext; reflexivity]].
    rewrite H1. rewrite <- H2. f_equal. f_equal.
    apply map_ext_in. intros i Hi. apply in_seq in Hi.
    apply stmt_trace_agree.
    + intros x. rewrite prefixb_other by lia. reflexivity.
    + intros x. destruct (list_eq_dec Nat.eq_dec _ q) as [E|_];
        [exfalso; exact (path_ext_neq _ _ _ E) | rewrite prefixb_other by lia; reflexivity].
  - (* ForStepBlocked *)
    destruct (IHHexec (q ++ [it]) (or_introl blocked_ne_err)) as [bo1 [tc1 H1]].
    exists bo1, (fun x => if list_eq_dec Nat.eq_dec x q then S it else tc1 x).
    rewrite for_trace_unfold.
    destruct (list_eq_dec Nat.eq_dec q q) as [_|Hne]; [|contradiction Hne; reflexivity].
    replace (S it - it) with 1 by lia. cbn [seq map concat]. rewrite run_outcome_app.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [rewrite H1; reflexivity | reflexivity
       | intros x; destruct (list_eq_dec Nat.eq_dec _ q) as [E|_];
           [exfalso; exact (path_ext_neq _ _ _ E) | reflexivity]].
  - (* ForStepErr *)
    destruct (IHHexec (q ++ [it]) Hsc) as [bo1 [tc1 H1]].
    exists bo1, (fun x => if list_eq_dec Nat.eq_dec x q then S it else tc1 x).
    rewrite for_trace_unfold.
    destruct (list_eq_dec Nat.eq_dec q q) as [_|Hne]; [|contradiction Hne; reflexivity].
    replace (S it - it) with 1 by lia. cbn [seq map concat]. rewrite run_outcome_app.
    erewrite stmt_trace_agree with (bo2 := bo1) (tc2 := tc1);
      [rewrite H1; reflexivity | reflexivity
       | intros x; destruct (list_eq_dec Nat.eq_dec _ q) as [E|_];
           [exfalso; exact (path_ext_neq _ _ _ E) | reflexivity]].
  - (* LocalIf *)
    destruct (IHHexec (q ++ [0]) Hsc) as [bo1 [tc1 H1]]. exists bo1, tc1. exact H1.
  - (* BranchIfV: the trace is the trace of [brv_desugar] *)
    assert (Hsc1 : o <> ExecErr \/ stmt_bar_scoped (es_n_roles st) roles (brv_desugar cond rs tb eb)).
    { destruct Hsc as [Hne | [Hs1 Hs2]]; [left; exact Hne | right; cbn; tauto]. }
    destruct (IHHexec q Hsc1) as [bo1 [tc1 H1]]. exists bo1, tc1. exact H1.
Qed.

(** Conversely, EVERY oracle's trace is a lockstep execution path with the
    same outcome (under full-CTA [gpu.barrier]s). *)
Theorem stmt_trace_exec : forall s cfg bo tc roles el it p st o,
  stmt_bar_scoped (es_n_roles st) roles s ->
  run_actions_outcome st (stmt_trace (es_role_threads st) bo tc cfg roles el it p s) = o ->
  exec_stmt cfg roles el it s st o.
Proof.
  intros s. induction s as [pr | op | d ptr slot w | v ptr slot w | site
                         | iv lo hi step iargs body IH
                         | pred active el' tb eo IHt IHe
                         | cond tb eo IHt IHe
                         | s1 s2 IH1 IH2 | | lc lb IHl | vc vrs vt ve IHvt IHve ] using stmt_ind';
    intros cfg bo tc roles el it p st o Hsc Hrun; simpl in Hrun.
  - constructor. exact Hrun.
  - constructor. exact Hrun.
  - constructor. exact Hrun.
  - constructor. exact Hrun.
  - constructor. unfold exec_barrier_outcome. simpl in Hsc. subst roles.
    rewrite (proj2 (nat_list_eqb_eq _ _) eq_refl).
    change (role_threads_sum st (seq 0 (es_n_roles st)))
      with (threads_sum (es_role_threads st) (seq 0 (es_n_roles st))).
    rewrite <- Hrun. destruct (epoch_step_outcome st _); reflexivity.
  - (* For: induction on the remaining iteration count *)
    simpl in Hsc.
    assert (Hgen : forall m it st o,
              tc p - it = m ->
              stmt_bar_scoped (es_n_roles st) roles body ->
              run_actions_outcome st
                (concat (map (fun i => stmt_trace (es_role_threads st) bo tc cfg roles el i
                                         (p ++ [i]) body) (seq it m))) = o ->
              exec_stmt cfg roles el it (AsyncFor iv lo hi step iargs body) st o).
    { induction m as [|m IHm]; intros it0 st0 o0 Hm Hsc0 Hr; simpl in Hr.
      - inversion Hr; subst. constructor.
      - rewrite run_outcome_app in Hr.
        destruct (run_actions_outcome st0
                    (stmt_trace (es_role_threads st0) bo tc cfg roles el it0 (p ++ [it0]) body))
          as [st1| |] eqn:E1.
        + destruct (proj_run_ok_meta _ _ _ E1) as [Hnr HT].
          eapply ExecForStepOk; [eapply IH; [exact Hsc0 | exact E1] |].
          apply (IHm (S it0) st1 o0); [lia | rewrite Hnr; exact Hsc0 | rewrite HT; exact Hr].
        + subst o0. apply ExecForStepBlocked. eapply IH; [exact Hsc0 | exact E1].
        + subst o0. apply ExecForStepErr. eapply IH; [exact Hsc0 | exact E1]. }
    exact (Hgen _ it st o eq_refl Hsc Hrun).
  - (* RoleIf *)
    destruct Hsc as [Hst Hse].
    destruct eo as [eb|].
    + rewrite run_outcome_app in Hrun.
      destruct (run_actions_outcome st
                  (stmt_trace (es_role_threads st) bo tc cfg active el' it (p ++ [0]) tb))
        as [st1| |] eqn:E1.
      * destruct (proj_run_ok_meta _ _ _ E1) as [Hnr HT].
        eapply ExecRoleIfSomeOk; [eapply IHt; [exact Hst | exact E1] |].
        eapply IHe; [rewrite Hnr; exact Hse | rewrite HT; exact Hrun].
      * subst o. apply ExecRoleIfSomeBlocked. eapply IHt; [exact Hst | exact E1].
      * subst o. apply ExecRoleIfSomeErr. eapply IHt; [exact Hst | exact E1].
    + rewrite app_nil_r in Hrun. apply ExecRoleIfNone. eapply IHt; [exact Hst | exact Hrun].
  - (* BranchIf *)
    destruct Hsc as [Hst Hse].
    destruct (bo p).
    + apply ExecBranchTrue. eapply IHt; [exact Hst | exact Hrun].
    + destruct eo as [eb|].
      * apply ExecBranchFalseSome. eapply IHe; [exact Hse | exact Hrun].
      * simpl in Hrun. subst o. apply ExecBranchFalseNone.
  - (* Seq *)
    destruct Hsc as [Hs1 Hs2].
    rewrite run_outcome_app in Hrun.
    destruct (run_actions_outcome st
                (stmt_trace (es_role_threads st) bo tc cfg roles el it (p ++ [0]) s1))
      as [st1| |] eqn:E1.
    + destruct (proj_run_ok_meta _ _ _ E1) as [Hnr HT].
      eapply ExecSeqOk; [eapply IH1; [exact Hs1 | exact E1] |].
      eapply IH2; [rewrite Hnr; exact Hs2 | rewrite HT; exact Hrun].
    + subst o. apply ExecSeqBlocked. eapply IH1; [exact Hs1 | exact E1].
    + subst o. apply ExecSeqErr. eapply IH1; [exact Hs1 | exact E1].
  - inversion Hrun; subst. constructor.
  - apply ExecLocalIf. eapply IHl; [exact Hsc | exact Hrun].
  - apply ExecBranchIfV. unfold brv_desugar. destruct Hsc as [Hst Hse].
    destruct (bo p); [apply ExecBranchTrue|apply ExecBranchFalseSome]; rewrite run_outcome_app in Hrun;
      match type of Hrun with context [run_actions_outcome st ?l] =>
        destruct (run_actions_outcome st l) as [st1| |] eqn:E1 end;
      first [ eapply ExecSeqOk; [first [eapply IHvt; [exact Hst | exact E1] | eapply IHve; [exact Hse | exact E1]] |];
              constructor; exact Hrun
            | subst o; apply ExecSeqBlocked; first [eapply IHvt; [exact Hst | exact E1] | eapply IHve; [exact Hse | exact E1]]
            | subst o; apply ExecSeqErr; first [eapply IHvt; [exact Hst | exact E1] | eapply IHve; [exact Hse | exact E1]] ].
Qed.

(** ** Lockstep Is One Interleaving *)

Theorem lockstep_ok_interleaving : forall cfg univ roles el it s st st',
  NoDup univ ->
  stmt_roles_ok univ roles s ->
  exec_stmt cfg roles el it s st (ExecOk st') ->
  exists bo tc k,
    conc_reach_n k st (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s)
      st' (pcs_of univ (fun _ => [])) /\
    pcs_done (pcs_of univ (fun _ => [])) /\
    exec_concurrent st (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s)
      (ExecOk st').
Proof.
  intros cfg univ roles el it s st st' Hnd Hok Hexec.
  destruct (exec_stmt_trace_exists _ _ _ _ _ _ _ Hexec [] (or_introl (ok_ne_err _)))
    as [bo [tc Hrun]].
  pose proof (trace_ok_reach univ Hnd _ st st' (fun _ => [])
                (stmt_trace_proj_ok s _ bo tc cfg univ roles el it [] Hok) Hrun) as Hr.
  cbv beta in Hr.
  replace (pcs_of univ (fun r => proj_role r (stmt_trace (es_role_threads st) bo tc cfg roles el it [] s) ++ []))
    with (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) in Hr
    by (apply pcs_of_ext; intros; rewrite app_nil_r; reflexivity).
  exists bo, tc, (length (stmt_trace (es_role_threads st) bo tc cfg roles el it [] s)).
  split; [exact Hr|]. split.
  - intros r acts Hin. unfold pcs_of in Hin. apply in_map_iff in Hin as [x [E _]].
    inversion E; reflexivity.
  - eapply conc_reach_exec; [exact Hr | constructor].
Qed.

Theorem lockstep_err_interleaving : forall cfg univ roles el it s st,
  NoDup univ ->
  stmt_roles_ok univ roles s ->
  stmt_bar_scoped (es_n_roles st) roles s ->
  exec_stmt cfg roles el it s st ExecErr ->
  exists bo tc,
    exec_concurrent st (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) ExecErr.
Proof.
  intros cfg univ roles el it s st Hnd Hok Hsc Hexec.
  destruct (exec_stmt_trace_exists _ _ _ _ _ _ _ Hexec [] (or_intror Hsc)) as [bo [tc Hrun]].
  destruct (trace_err_reach univ Hnd _ st (fun _ => [])
              (stmt_trace_proj_ok s _ bo tc cfg univ roles el it [] Hok) Hrun)
    as [k [st1 [pcs1 [Hr He]]]].
  cbv beta in Hr.
  replace (pcs_of univ (fun r => proj_role r (stmt_trace (es_role_threads st) bo tc cfg roles el it [] s) ++ []))
    with (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) in Hr
    by (apply pcs_of_ext; intros; rewrite app_nil_r; reflexivity).
  exists bo, tc. eapply conc_reach_exec; [exact Hr | apply ExecConcStepErr; exact He].
Qed.

Theorem lockstep_blocked_interleaving : forall cfg univ roles el it s st,
  NoDup univ ->
  stmt_roles_ok univ roles s ->
  exec_stmt cfg roles el it s st ExecBlocked ->
  exists bo tc,
    exec_concurrent st (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) ExecBlocked.
Proof.
  intros cfg univ roles el it s st Hnd Hok Hexec.
  destruct (exec_stmt_trace_exists _ _ _ _ _ _ _ Hexec [] (or_introl blocked_ne_err))
    as [bo [tc Hrun]].
  destruct (trace_blocked_reach univ Hnd _ st (fun _ => [])
              (stmt_trace_proj_ok s _ bo tc cfg univ roles el it [] Hok) Hrun)
    as [k [st1 [pcs1 [Hr He]]]].
  cbv beta in Hr.
  replace (pcs_of univ (fun r => proj_role r (stmt_trace (es_role_threads st) bo tc cfg roles el it [] s) ++ []))
    with (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) in Hr
    by (apply pcs_of_ext; intros; rewrite app_nil_r; reflexivity).
  exists bo, tc. eapply conc_reach_exec; [exact Hr | apply ExecConcStepBlocked; exact He].
Qed.

(** Concurrent safety of the projection (for every oracle) implies lockstep
    safety of the typed statement. *)
Corollary concurrent_safety_implies_lockstep_safety : forall cfg univ roles el it s st,
  NoDup univ ->
  stmt_roles_ok univ roles s ->
  stmt_bar_scoped (es_n_roles st) roles s ->
  (forall bo tc o,
     exec_concurrent st (stmt_role_pcs (es_role_threads st) bo tc cfg univ roles el it s) o ->
     o <> ExecErr) ->
  forall o, exec_stmt cfg roles el it s st o -> o <> ExecErr.
Proof.
  intros cfg univ roles el it s st Hnd Hok Hsc Hconc o Hexec ->.
  destruct (lockstep_err_interleaving _ _ _ _ _ _ _ Hnd Hok Hsc Hexec) as [bo [tc Hc]].
  exact (Hconc bo tc ExecErr Hc eq_refl).
Qed.

(** ** Helpers for [async_seq] *)

Lemma stmt_roles_ok_async_seq : forall univ roles l,
  incl roles univ ->
  Forall (stmt_roles_ok univ roles) l ->
  stmt_roles_ok univ roles (async_seq l).
Proof.
  intros univ roles l Hincl Hall. induction Hall as [|x l Hx Hl IH]; simpl.
  - split; [exact Hincl | exact I].
  - split; [exact Hincl | split; assumption].
Qed.

Lemma stmt_bar_scoped_async_seq : forall nr roles l,
  Forall (stmt_bar_scoped nr roles) l ->
  stmt_bar_scoped nr roles (async_seq l).
Proof.
  intros nr roles l Hall. induction Hall as [|x l Hx Hl IH]; simpl; [exact I|].
  split; assumption.
Qed.
