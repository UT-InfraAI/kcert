(** * Multi-CTA Hopper Cluster DSMEM Protocol Checker and Verified Protocols (Phase 4A)

    Formalizes a decidable static checker ([cluster_dsmem_protocol_ok]) and soundness
    theorems for general multi-CTA Hopper ([sm_90a]) DSMEM protocols, instantiated on two
    concrete protocols parameterized by [N in {2, 4, 8, 16}]:

    1. **Ring-Exchange Protocol** ([ring_exchange_protocol]):
       Every CTA [r < N] writes its local payload to SMEM in phase 0, completes a cluster
       barrier, and across [N - 1] barrier-separated rounds reads peer [(r + step) mod N]'s
       SMEM via [mapa.shared::cluster] + [ld.shared::cluster] (foundation for Ring Attention
       and cluster AllGather), closing with a final cluster barrier before [CLUSTER_EXIT].
    2. **Cluster-Wide Tree Reduction Protocol** ([cluster_reduction_protocol]):
       For [N = 2^k] ([k in {1, 2, 3, 4}], i.e. [N in {2, 4, 8, 16}]), initializes each CTA's
       SMEM slot 0 with [partial_val r] and operationally combines per-CTA partial buffers
       across all [N] CTAs in [k = log2 N] DSMEM rounds using [DsmemLocalAddRemote] (with zero
       precomputed sum literals and zero global memory traffic; foundation for cluster Split-K
       and cluster LayerNorm/RMSNorm).

    Main theorems (all closed under the global context, zero custom axioms):
    - [cluster_dsmem_protocol_sound]: any protocol accepted by [cluster_dsmem_protocol_ok]
      is deadlock-free, DSMEM race-free, satisfies Hopper [CLUSTER_EXIT] barrier bracketing
      (no remote DSMEM or remote mbarrier access in the final phase after the last wait), and
      satisfies phase-barrier visibility in every interleaved execution.
    - [neg_cluster_exit_remote_after_final_wait_rejected] and
      [neg_remote_mbar_in_split_window_rejected]: executable negative controls confirming
      rejection of unbracketed post-wait remote accesses and split-window remote mbarrier
      arrivals.
    - [cluster_ring_exchange_sound]: for every [N in {2, 4, 8, 16}] and payload function,
      [ring_exchange_protocol] passes [cluster_dsmem_protocol_ok], has bijective peer
      permutations per round, is deadlock-free and race-free, and every remote load in
      round [step] observes [payload ((r + step) mod N)].
    - [cluster_reduction_sound]: for every [k in {1, 2, 3, 4}] ([N in {2, 4, 8, 16}]) and
      partial buffer function, [cluster_reduction_protocol] passes [cluster_dsmem_protocol_ok],
      is deadlock-free and race-free, every stage's operational [DsmemLocalAddRemote] step
      dynamically computes [tree_sum partial_val (S s) r] from DSMEM, and CTA 0's final DSMEM
      slot holds [list_sum (map partial_val (seq 0 (2^k)))]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import PtxClusterDsmem.
From Kcert.Analyses.staged Require Import ClusterDsmemTheory.
Import ListNotations.

(** * 1. Protocol Syntax and Interleaved Program Semantics *)

Record cluster_dsmem_protocol : Type := mk_cluster_dsmem_protocol {
  cp_dims : cluster_dims;
  cp_smem_bytes : nat;
  cp_progs : list (list dsmem_op)
}.

Definition cp_N (P : cluster_dsmem_protocol) : nat :=
  cluster_size (cp_dims P).

Definition cp_prog (P : cluster_dsmem_protocol) (r : nat) : list dsmem_op :=
  nth r (cp_progs P) [].

Definition rem_init (P : cluster_dsmem_protocol) : nat -> list dsmem_op :=
  fun r => cp_prog P r.

Definition rem_upd (rem : nat -> list dsmem_op) (r : nat) (l : list dsmem_op) : nat -> list dsmem_op :=
  fun q => if q =? r then l else rem q.

Definition protocol_done (N : nat) (rem : nat -> list dsmem_op) : Prop :=
  forall r, r < N -> rem r = [].

Inductive prog_step (N SB : nat) :
    (dsmem_state * (nat -> list dsmem_op)) -> dsmem_event ->
    (dsmem_state * (nat -> list dsmem_op)) -> Prop :=
| ProgStep : forall st rem r op rest ev st',
    rem r = op :: rest ->
    ev_cta ev = r ->
    ev_op ev = op ->
    dsmem_step N SB st ev st' ->
    prog_step N SB (st, rem) ev (st', rem_upd rem r rest).

Inductive prog_steps (N SB : nat) :
    (dsmem_state * (nat -> list dsmem_op)) -> list dsmem_event ->
    (dsmem_state * (nat -> list dsmem_op)) -> Prop :=
| PStepsNil : forall cfg, prog_steps N SB cfg [] cfg
| PStepsCons : forall cfg0 ev cfg1 tr cfg2,
    prog_step N SB cfg0 ev cfg1 ->
    prog_steps N SB cfg1 tr cfg2 ->
    prog_steps N SB cfg0 (ev :: tr) cfg2.

Lemma prog_steps_dsmem_steps : forall N SB st0 rem0 tr st rem,
  prog_steps N SB (st0, rem0) tr (st, rem) ->
  dsmem_steps N SB st0 tr st.
Proof.
  intros N SB st0 rem0 tr st rem H.
  remember (st0, rem0) as c0 eqn:Ec0.
  remember (st, rem) as c1 eqn:Ec1.
  revert st0 rem0 st rem Ec0 Ec1.
  induction H; intros st0 rem0 st rem Ec0 Ec1; subst.
  - injection Ec1 as -> ->. constructor.
  - destruct cfg1 as [st1 rem1].
    inversion H as [? ? r0 op rest ? ? Hrem Hcta Hop Hstep]; subst.
    econstructor; [exact Hstep | eapply IHprog_steps; reflexivity].
Qed.

(** * 2. Decidable Static Protocol Checker ([cluster_dsmem_protocol_ok]) *)

Record static_access : Type := mk_static_access {
  sa_cta : nat;
  sa_phase : nat;
  sa_addr : nat;
  sa_is_write : bool
}.

Definition ak_is_write (k : dsmem_access_kind) : bool :=
  match k with AkRead => false | AkWrite => true end.

(** Statically validates a single CTA [r]'s op list from barrier state [(w, a)] and
    remote-exit-bracket flag [pending_remote], returning [(total_barriers, static_accesses)]
    if:
    - all local and remote DSMEM accesses (and remote mbarrier arrivals) are in-bounds and
      balanced ([a = w], never inside the split-barrier window [a = S w]);
    - all [ClusterBarrierArrive]/[ClusterBarrierWait] pairs are properly matched;
    - every remote DSMEM access or remote mbarrier arrival is followed by a closing
      [ClusterBarrierArrive] + [ClusterBarrierWait] before CTA exit ([pending_remote = false]
      at [ops = []]), enforcing Hopper's [CLUSTER_EXIT] barrier bracket. *)
Fixpoint check_cta_ops (N SB r w a : nat) (pending_remote : bool) (ops : list dsmem_op)
    : option (nat * list static_access) :=
  match ops with
  | [] => if (a =? w) && negb pending_remote then Some (w, []) else None
  | op :: rest =>
      match op with
      | ClusterBarrierArrive =>
          if a =? w then check_cta_ops N SB r w (S a) pending_remote rest else None
      | ClusterBarrierWait =>
          if a =? S w then check_cta_ops N SB r (S w) a false rest else None
      | DsmemLocalStore off _ =>
          if (a =? w) && (off <? SB) then
            match check_cta_ops N SB r w a pending_remote rest with
            | Some (b, accs) => Some (b, mk_static_access r w (dsmem_addr SB r off) true :: accs)
            | None => None
            end
          else None
      | DsmemLocalLoad off =>
          if (a =? w) && (off <? SB) then
            match check_cta_ops N SB r w a pending_remote rest with
            | Some (b, accs) => Some (b, mk_static_access r w (dsmem_addr SB r off) false :: accs)
            | None => None
            end
          else None
      | DsmemRemoteLoad peer off =>
          if (a =? w) && (peer <? N) && (off <? SB) then
            match check_cta_ops N SB r w a true rest with
            | Some (b, accs) => Some (b, mk_static_access r w (dsmem_addr SB peer off) false :: accs)
            | None => None
            end
          else None
      | DsmemRemoteStore peer off _ =>
          if (a =? w) && (peer <? N) && (off <? SB) then
            match check_cta_ops N SB r w a true rest with
            | Some (b, accs) => Some (b, mk_static_access r w (dsmem_addr SB peer off) true :: accs)
            | None => None
            end
          else None
      | DsmemLocalAddRemote peer peer_off local_off dst_off =>
          if (a =? w) && (peer <? N) && (peer_off <? SB) && (local_off <? SB) && (dst_off <? SB) then
            match check_cta_ops N SB r w a true rest with
            | Some (b, accs) =>
                Some (b, mk_static_access r w (dsmem_addr SB r local_off) false ::
                         mk_static_access r w (dsmem_addr SB peer peer_off) false ::
                         mk_static_access r w (dsmem_addr SB r dst_off) true :: accs)
            | None => None
            end
          else None
      | DsmemRemoteMbarArrive peer _ =>
          if (a =? w) && (peer <? N) then check_cta_ops N SB r w a true rest else None
      end
  end.

Fixpoint check_all_ctas_aux (N SB : nat) (progs : list (list dsmem_op)) (ranks : list nat)
    : option (option nat * list static_access) :=
  match ranks with
  | [] => Some (None, [])
  | r :: rest =>
      match check_cta_ops N SB r 0 0 false (nth r progs []), check_all_ctas_aux N SB progs rest with
      | Some (b, accs), Some (None, accs_rest) => Some (Some b, accs ++ accs_rest)
      | Some (b, accs), Some (Some b', accs_rest) =>
          if b =? b' then Some (Some b, accs ++ accs_rest) else None
      | _, _ => None
      end
  end.

Definition check_all_ctas (N SB : nat) (progs : list (list dsmem_op))
    : option (nat * list static_access) :=
  match check_all_ctas_aux N SB progs (seq 0 N) with
  | Some (Some b, accs) => Some (b, accs)
  | _ => None
  end.

Definition accesses_conflict_same_phaseb (a1 a2 : static_access) : bool :=
  negb (sa_cta a1 =? sa_cta a2) &&
  (sa_phase a1 =? sa_phase a2) &&
  (sa_addr a1 =? sa_addr a2) &&
  (sa_is_write a1 || sa_is_write a2).

Definition no_same_phase_conflictsb (accs : list static_access) : bool :=
  forallb (fun a1 => forallb (fun a2 => negb (accesses_conflict_same_phaseb a1 a2)) accs) accs.

(** Decidable protocol checker for multi-CTA Hopper DSMEM protocols. *)
Definition cluster_dsmem_protocol_ok (P : cluster_dsmem_protocol) : bool :=
  let N := cp_N P in
  let SB := cp_smem_bytes P in
  valid_hopper_cluster_dimsb (cp_dims P) &&
  (0 <? SB) &&
  (length (cp_progs P) =? N) &&
  match check_all_ctas N SB (cp_progs P) with
  | Some (_, all_accs) => no_same_phase_conflictsb all_accs
  | None => false
  end.

(** * 3. Properties of the Static Checker *)

Lemma check_cta_ops_app : forall N SB r w a p ops1 ops2 b1 accs1 b2 accs2 w1 a1 p1,
  (* Helper for composing sequential phases when ops1 ends at (w1, a1, p1) *)
  (forall ops, check_cta_ops N SB r w a p (ops1 ++ ops) =
     match check_cta_ops N SB r w1 a1 p1 ops with
     | Some (b, accs) => Some (b, accs1 ++ accs)
     | None => None
     end) ->
  check_cta_ops N SB r w1 a1 p1 ops2 = Some (b2, accs2) ->
  b1 = b2 ->
  check_cta_ops N SB r w a p (ops1 ++ ops2) = Some (b1, accs1 ++ accs2).
Proof.
  intros N SB r w a p ops1 ops2 b1 accs1 b2 accs2 w1 a1 p1 H H2 ->.
  rewrite H, H2. reflexivity.
Qed.

Lemma check_cta_ops_le : forall N SB r w a p ops b accs,
  check_cta_ops N SB r w a p ops = Some (b, accs) ->
  w <= b /\ a <= b /\ (p = true -> w < b).
Proof.
  intros N SB r w a p ops. revert w a p.
  induction ops as [|op rest IH]; intros w a p b accs H; cbn in H.
  - destruct ((a =? w) && negb p) eqn:Hc; [|discriminate].
    apply andb_prop in Hc as [Haw Hp]. apply Nat.eqb_eq in Haw.
    destruct p; [discriminate|].
    injection H as <- <-. repeat split; try lia; discriminate.
  - destruct op;
      repeat match goal with
      | H : (if ?c then _ else None) = Some _ |- _ =>
          destruct c eqn:?; [|discriminate]
      | H : match check_cta_ops ?N ?SB ?r ?w ?a ?p ?rest with _ => _ end = Some _ |- _ =>
          destruct (check_cta_ops N SB r w a p rest) as [[b0 accs0]|] eqn:Hrec; [|discriminate];
          injection H as <- <-
      end;
      try (apply IH in H as (H1 & H2 & H3); repeat split; try lia; intros Hp; try exact (H3 Hp); try exact (H3 eq_refl); lia);
      try (apply IH in Hrec as (H1 & H2 & H3); repeat split; try lia; intros Hp; try exact (H3 Hp); try exact (H3 eq_refl); lia).
Qed.

Lemma check_cta_ops_nil_eq : forall N SB r w a p b accs,
  check_cta_ops N SB r w a p [] = Some (b, accs) ->
  w = b /\ a = b /\ p = false /\ accs = [].
Proof.
  intros N SB r w a p b accs H. cbn in H.
  destruct ((a =? w) && negb p) eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [Haw Hp]. apply Nat.eqb_eq in Haw.
  destruct p; [discriminate|].
  injection H as <- <-. auto.
Qed.

Lemma check_all_ctas_aux_spec : forall N SB progs ranks b accs,
  check_all_ctas_aux N SB progs ranks = Some (Some b, accs) ->
  forall r, In r ranks ->
    exists r_accs,
      check_cta_ops N SB r 0 0 false (nth r progs []) = Some (b, r_accs) /\
      (forall x, In x r_accs -> In x accs).
Proof.
  intros N SB progs ranks.
  induction ranks as [|r0 rest IH]; intros b accs H r Hin; cbn in H; [discriminate|].
  destruct (check_cta_ops N SB r0 0 0 false (nth r0 progs [])) as [[b0 a0]|] eqn:Hr0; [|discriminate].
  destruct (check_all_ctas_aux N SB progs rest) as [[[b1|] a1]|] eqn:Hrest; [| |discriminate].
  - destruct (Nat.eqb_spec b0 b1) as [<-|]; [|discriminate].
    injection H as <- <-.
    destruct Hin as [->|Hin].
    + exists a0. split; [exact Hr0|intros x Hx; apply in_or_app; left; exact Hx].
    + destruct (IH b0 a1 eq_refl r Hin) as (ra & Hra & Hsub).
      exists ra. split; [exact Hra|intros x Hx; apply in_or_app; right; apply Hsub, Hx].
  - injection H as <- <-.
    destruct Hin as [->|Hin].
    + exists a0. split; [exact Hr0|intros x Hx; apply in_or_app; left; exact Hx].
    + exfalso. destruct rest; [inversion Hin|].
      cbn in Hrest.
      destruct (check_cta_ops N SB n 0 0 false (nth n progs [])) as [[? ?]|]; [|discriminate].
      destruct (check_all_ctas_aux N SB progs rest) as [[[?|] ?]|]; try discriminate.
      destruct (_ =? _); discriminate.
Qed.

Lemma check_all_ctas_aux_intro : forall N SB progs ranks b,
  ranks <> [] ->
  (forall r, In r ranks -> exists r_accs, check_cta_ops N SB r 0 0 false (nth r progs []) = Some (b, r_accs)) ->
  exists accs,
    check_all_ctas_aux N SB progs ranks = Some (Some b, accs) /\
    (forall x, In x accs ->
       exists r r_accs, In r ranks /\
         check_cta_ops N SB r 0 0 false (nth r progs []) = Some (b, r_accs) /\
         In x r_accs).
Proof.
  intros N SB progs ranks.
  induction ranks as [|r0 rest IH]; intros b Hne Hall; [contradiction|].
  destruct (Hall r0 (or_introl eq_refl)) as (a0 & Ha0).
  destruct rest as [|r1 rest'].
  - exists (a0 ++ []). cbn. rewrite Ha0. split; [reflexivity|].
    intros x Hx. rewrite app_nil_r in Hx.
    exists r0, a0. auto.
  - set (rest0 := r1 :: rest').
    destruct (IH b ltac:(discriminate) (fun r Hr => Hall r (or_intror Hr))) as (a1 & Ha1 & Hin1).
    exists (a0 ++ a1).
    change (check_all_ctas_aux N SB progs (r0 :: rest0)) with
      (match check_cta_ops N SB r0 0 0 false (nth r0 progs []), check_all_ctas_aux N SB progs rest0 with
       | Some (b1, accs1), Some (None, accs_rest) => Some (Some b1, accs1 ++ accs_rest)
       | Some (b1, accs1), Some (Some b', accs_rest) =>
           if b1 =? b' then Some (Some b1, accs1 ++ accs_rest) else None
       | _, _ => None
       end).
    fold rest0 in Ha1. rewrite Ha0, Ha1, Nat.eqb_refl. split; [reflexivity|].
    intros x Hx. apply in_app_iff in Hx as [Hx|Hx].
    + exists r0, a0. repeat split; [left; reflexivity | exact Ha0 | exact Hx].
    + destruct (Hin1 x Hx) as (r & ra & Hr & Hra & Hxin).
      exists r, ra. repeat split; [right; exact Hr | exact Hra | exact Hxin].
Qed.

Lemma check_all_ctas_spec : forall N SB progs b accs,
  check_all_ctas N SB progs = Some (b, accs) ->
  forall r, r < N ->
    exists r_accs,
      check_cta_ops N SB r 0 0 false (nth r progs []) = Some (b, r_accs) /\
      (forall x, In x r_accs -> In x accs).
Proof.
  intros N SB progs b accs H r Hr.
  unfold check_all_ctas in H.
  destruct (check_all_ctas_aux N SB progs (seq 0 N)) as [[[b0|] a0]|] eqn:Haux; try discriminate.
  injection H as <- <-.
  eapply check_all_ctas_aux_spec; [exact Haux|apply in_seq; lia].
Qed.

Lemma no_same_phase_conflictsb_spec : forall accs,
  no_same_phase_conflictsb accs = true <->
  forall a1 a2, In a1 accs -> In a2 accs ->
    sa_cta a1 <> sa_cta a2 ->
    sa_phase a1 = sa_phase a2 ->
    sa_addr a1 = sa_addr a2 ->
    sa_is_write a1 = false /\ sa_is_write a2 = false.
Proof.
  intros accs. unfold no_same_phase_conflictsb, accesses_conflict_same_phaseb.
  rewrite forallb_forall. split.
  - intros H a1 a2 H1 H2 Hcta Hph Haddr.
    specialize (H a1 H1). rewrite forallb_forall in H. specialize (H a2 H2).
    rewrite negb_true_iff in H.
    destruct (Nat.eqb_spec (sa_cta a1) (sa_cta a2)); [contradiction|].
    rewrite Hph, Haddr, !Nat.eqb_refl in H. cbn in H.
    destruct (sa_is_write a1), (sa_is_write a2); cbn in H; try discriminate; auto.
  - intros H a1 H1. rewrite forallb_forall. intros a2 H2.
    rewrite negb_true_iff.
    destruct (Nat.eqb_spec (sa_cta a1) (sa_cta a2)) as [Heq|Hne]; [reflexivity|].
    destruct (Nat.eqb_spec (sa_phase a1) (sa_phase a2)) as [Hph|]; [|cbn; reflexivity].
    destruct (Nat.eqb_spec (sa_addr a1) (sa_addr a2)) as [Haddr|]; [|cbn; reflexivity].
    destruct (H a1 a2 H1 H2 Hne Hph Haddr) as [Hw1 Hw2].
    rewrite Hw1, Hw2. reflexivity.
Qed.

(** * 4. Execution Invariant, Race-Freedom, Deadlock-Freedom, and General Soundness *)

Definition prog_checked_inv (N SB B : nat) (all_accs : list static_access)
    (st : dsmem_state) (rem : nat -> list dsmem_op) : Prop :=
  forall r, r < N ->
    exists p_rem r_accs,
      check_cta_ops N SB r (ds_wait_phase st r) (ds_arr_phase st r) p_rem (rem r) = Some (B, r_accs) /\
      (forall x, In x r_accs -> In x all_accs).

Lemma prog_step_preserves_inv : forall N SB B all_accs st rem ev st' rem',
  prog_checked_inv N SB B all_accs st rem ->
  prog_step N SB (st, rem) ev (st', rem') ->
  prog_checked_inv N SB B all_accs st' rem' /\
  access_balanced SB ev /\
  (op_is_remote (ev_op ev) = true -> ev_arr_phase ev < B) /\
  (forall addr k,
     In (addr, k) (op_accesses SB (ev_cta ev) (ev_op ev)) ->
     In (mk_static_access (ev_cta ev) (ev_arr_phase ev) addr (ak_is_write k)) all_accs).
Proof.
  intros N SB B all_accs st rem ev st' rem' Hinv Hps.
  inversion Hps as [st0 rem0 r op rest ev0 st1 Hrem Hcta Hop Hstep Heq1 Heq2 Heq3].
  subst st0 rem0 ev0 st1 rem'.
  destruct (dsmem_step_ev_phases _ _ _ _ _ Hstep) as (Hr & Hw_ev & Ha_ev).
  rewrite Hcta in Hr, Hw_ev, Ha_ev.
  destruct (Hinv r Hr) as (p_rem & r_accs & Hchk & Hsub).
  rewrite Hrem in Hchk.
  assert (Hinv' : prog_checked_inv N SB B all_accs st' (rem_upd rem r rest) /\
                  access_balanced SB ev /\
                  (op_is_remote (ev_op ev) = true -> ev_arr_phase ev < B) /\
                  (forall addr k,
                     In (addr, k) (op_accesses SB (ev_cta ev) (ev_op ev)) ->
                     In (mk_static_access (ev_cta ev) (ev_arr_phase ev) addr (ak_is_write k)) all_accs)).
  { inversion Hstep; subst; cbn [ev_cta ev_op ev_wait_phase ev_arr_phase check_cta_ops] in Hchk;
      match type of Hchk with
      | (if ?c then _ else None) = _ => destruct c eqn:Hcond; [|discriminate]
      end.
    - (* StepLocalStore *)
      apply andb_prop in Hcond as [Haw Hoff]. apply Nat.eqb_eq in Haw.
      match type of Hchk with
      | match ?e with _ => _ end = _ => destruct e as [[b0 a0]|] eqn:Hrec; [|discriminate]
      end.
      injection Hchk as <- <-. repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists p_rem, a0. split; [exact Hrec|intros x Hx; apply Hsub; right; exact Hx].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + cbn; discriminate.
      + intros addr k Ha. cbn in Ha. destruct Ha as [Ha|[]]. injection Ha as <- <-. cbn.
        rewrite Haw. apply Hsub. left; reflexivity.
    - (* StepLocalLoad *)
      apply andb_prop in Hcond as [Haw Hoff]. apply Nat.eqb_eq in Haw.
      match type of Hchk with
      | match ?e with _ => _ end = _ => destruct e as [[b0 a0]|] eqn:Hrec; [|discriminate]
      end.
      injection Hchk as <- <-. repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists p_rem, a0. split; [exact Hrec|intros x Hx; apply Hsub; right; exact Hx].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + cbn; discriminate.
      + intros addr k Ha. cbn in Ha. destruct Ha as [Ha|[]]. injection Ha as <- <-. cbn.
        rewrite Haw. apply Hsub. left; reflexivity.
    - (* StepRemoteLoad *)
      apply andb_prop in Hcond as [Hc1 Hoff]. apply andb_prop in Hc1 as [Haw Hpeer]. apply Nat.eqb_eq in Haw.
      match type of Hchk with
      | match ?e with _ => _ end = _ => destruct e as [[b0 a0]|] eqn:Hrec; [|discriminate]
      end.
      injection Hchk as <- <-.
      pose proof (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hrec) as (_ & _ & HltB).
      repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists true, a0. split; [exact Hrec|intros x Hx; apply Hsub; right; exact Hx].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + intros _. cbn. rewrite Haw. exact (HltB eq_refl).
      + intros addr k Ha. cbn in Ha. destruct Ha as [Ha|[]]. injection Ha as <- <-. cbn.
        rewrite Haw. apply Hsub. left; reflexivity.
    - (* StepRemoteStore *)
      apply andb_prop in Hcond as [Hc1 Hoff]. apply andb_prop in Hc1 as [Haw Hpeer]. apply Nat.eqb_eq in Haw.
      match type of Hchk with
      | match ?e with _ => _ end = _ => destruct e as [[b0 a0]|] eqn:Hrec; [|discriminate]
      end.
      injection Hchk as <- <-.
      pose proof (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hrec) as (_ & _ & HltB).
      repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists true, a0. split; [exact Hrec|intros x Hx; apply Hsub; right; exact Hx].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + intros _. cbn. rewrite Haw. exact (HltB eq_refl).
      + intros addr k Ha. cbn in Ha. destruct Ha as [Ha|[]]. injection Ha as <- <-. cbn.
        rewrite Haw. apply Hsub. left; reflexivity.
    - (* StepLocalAddRemote *)
      apply andb_prop in Hcond as [Hc1 Hdst].
      apply andb_prop in Hc1 as [Hc2 Hloc].
      apply andb_prop in Hc2 as [Hc3 Hpoff].
      apply andb_prop in Hc3 as [Haw Hpeer].
      apply Nat.eqb_eq in Haw.
      match type of Hchk with
      | match ?e with _ => _ end = _ => destruct e as [[b0 a0]|] eqn:Hrec; [|discriminate]
      end.
      injection Hchk as <- <-.
      pose proof (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hrec) as (_ & _ & HltB).
      repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists true, a0. split; [exact Hrec|intros x Hx; apply Hsub; right; right; right; exact Hx].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + intros _. cbn. rewrite Haw. exact (HltB eq_refl).
      + intros addr k Ha. cbn in Ha.
        destruct Ha as [Ha|[Ha|[Ha|[]]]]; injection Ha as <- <-; cbn; rewrite Haw; apply Hsub.
        * left; reflexivity.
        * right; left; reflexivity.
        * right; right; left; reflexivity.
    - (* StepRemoteMbarArrive *)
      apply andb_prop in Hcond as [Haw Hpeer]. apply Nat.eqb_eq in Haw.
      pose proof (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hchk) as (_ & _ & HltB).
      repeat split.
      + intros q Hq. unfold rem_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists true, r_accs. split; [exact Hchk|exact Hsub].
        * exact (Hinv q Hq).
      + intros _. cbn. exact Haw.
      + intros _. cbn. rewrite Haw. exact (HltB eq_refl).
      + intros addr k [].
    - (* StepClusterArrive *)
      repeat split.
      + intros q Hq. unfold rem_upd, nat_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists p_rem, r_accs. split; [exact Hchk|exact Hsub].
        * exact (Hinv q Hq).
      + intros [Hcontra|Hcontra]; cbn in Hcontra; [exfalso; apply Hcontra; reflexivity|discriminate].
      + cbn; discriminate.
      + intros addr k [].
    - (* StepClusterWait *)
      repeat split.
      + intros q Hq. unfold rem_upd, nat_upd; cbn.
        match goal with |- context [q =? ?rr] => destruct (Nat.eqb_spec q rr) as [->|Hne] end.
        * exists false, r_accs. split; [exact Hchk|exact Hsub].
        * exact (Hinv q Hq).
      + intros [Hcontra|Hcontra]; cbn in Hcontra; [exfalso; apply Hcontra; reflexivity|discriminate].
      + cbn; discriminate.
      + intros addr k []. }
  exact Hinv'.
Qed.

Lemma prog_steps_preserves_inv : forall N SB B all_accs st0 rem0 tr st rem,
  prog_checked_inv N SB B all_accs st0 rem0 ->
  prog_steps N SB (st0, rem0) tr (st, rem) ->
  prog_checked_inv N SB B all_accs st rem /\
  (forall e, In e tr -> access_balanced SB e) /\
  (forall e, In e tr -> op_is_remote (ev_op e) = true -> ev_arr_phase e < B) /\
  (forall e addr k,
     In e tr ->
     In (addr, k) (op_accesses SB (ev_cta e) (ev_op e)) ->
     In (mk_static_access (ev_cta e) (ev_arr_phase e) addr (ak_is_write k)) all_accs).
Proof.
  intros N SB B all_accs st0 rem0 tr st rem Hinv Hsteps.
  remember (st0, rem0) as c0 eqn:Ec0.
  remember (st, rem) as c1 eqn:Ec1.
  revert st0 rem0 st rem Ec0 Ec1 Hinv.
  induction Hsteps; intros st0 rem0 st rem Ec0 Ec1 Hinv; subst.
  - injection Ec1 as -> ->. repeat split; [exact Hinv | intros e [] | intros e [] | intros e addr k []].
  - destruct cfg1 as [st1 rem1].
    destruct (prog_step_preserves_inv _ _ _ _ _ _ _ _ _ Hinv H) as (Hinv1 & Hbal1 & Hrem1 & Hacc1).
    destruct (IHHsteps st1 rem1 st rem eq_refl eq_refl Hinv1) as (Hinv2 & Hbal2 & Hrem2 & Hacc2).
    repeat split; [exact Hinv2 | | | ].
    + intros e [<-|Hin]; [exact Hbal1 | apply Hbal2, Hin].
    + intros e [<-|Hin] Hr; [exact (Hrem1 Hr) | exact (Hrem2 e Hin Hr)].
    + intros e addr k [<-|Hin] Ha; [apply Hacc1; exact Ha | eapply Hacc2; eauto].
Qed.

(** Constructive argmin over a nonempty list of CTAs: picks an unfinished CTA with
    minimum [ds_arr_phase]. *)
Fixpoint min_by_key (f : nat -> nat) (d : nat) (l : list nat) : nat :=
  match l with
  | [] => d
  | x :: rest =>
      let m := min_by_key f x rest in
      if f x <=? f m then x else m
  end.

Lemma min_by_key_in : forall f d l,
  l <> [] -> In (min_by_key f d l) l.
Proof.
  intros f d l. revert d.
  induction l as [|x rest IH]; intros d Hne; [contradiction|].
  cbn. destruct rest as [|y rest'].
  - cbn. rewrite Nat.leb_refl. left; reflexivity.
  - destruct (Nat.leb_spec (f x) (f (min_by_key f x (y :: rest')))); [left; reflexivity|].
    right. apply IH. discriminate.
Qed.

Lemma min_by_key_le : forall f d l z,
  In z l -> f (min_by_key f d l) <= f z.
Proof.
  intros f d l. revert d.
  induction l as [|x rest IH]; intros d z Hz; [contradiction|].
  cbn. destruct rest as [|y rest'].
  - cbn. rewrite Nat.leb_refl. destruct Hz as [<-|[]]. lia.
  - destruct (Nat.leb_spec (f x) (f (min_by_key f x (y :: rest')))) as [Hle|Hgt].
    + destruct Hz as [<-|Hz]; [lia|].
      specialize (IH x z Hz). lia.
    + destruct Hz as [<-|Hz]; [lia|].
      apply IH, Hz.
Qed.

(** Deadlock-freedom lemma for any reachable checked configuration. *)
Lemma prog_checked_deadlock_free : forall N SB B all_accs st rem,
  prog_checked_inv N SB B all_accs st rem ->
  protocol_done N rem \/
  exists ev st' rem', prog_step N SB (st, rem) ev (st', rem').
Proof.
  intros N SB B all_accs st rem Hinv.
  set (unfinished := filter (fun r => match rem r with [] => false | _ => true end) (seq 0 N)).
  destruct unfinished as [|u0 urest] eqn:Hunf.
  - left. intros r Hr.
    destruct (rem r) as [|op rest] eqn:Hrem; [reflexivity|].
    exfalso.
    assert (Hin : In r unfinished).
    { unfold unfinished. apply filter_In. split; [apply in_seq; lia|rewrite Hrem; reflexivity]. }
    rewrite Hunf in Hin. exact Hin.
  - right.
    set (r := min_by_key (ds_arr_phase st) u0 (u0 :: urest)).
    assert (Hr_in : In r (u0 :: urest)) by (apply min_by_key_in; discriminate).
    assert (Hr_unf : In r unfinished) by (rewrite Hunf; exact Hr_in).
    unfold unfinished in Hr_unf. apply filter_In in Hr_unf as [Hr_seq Hr_remb].
    apply in_seq in Hr_seq. assert (Hr : r < N) by lia.
    destruct (rem r) as [|op rest] eqn:Hremr; [discriminate|].
    destruct (Hinv r Hr) as (p_rem & r_accs & Hchk & _).
    rewrite Hremr in Hchk.
    destruct op; cbn [check_cta_ops] in Hchk.
    + (* DsmemLocalStore *)
      destruct ((ds_arr_phase st r =? ds_wait_phase st r) && (off <? SB)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [_ Hoff]. apply Nat.ltb_lt in Hoff.
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepLocalStore N SB st r off val Hr Hoff)]; reflexivity.
    + (* DsmemLocalLoad *)
      destruct ((ds_arr_phase st r =? ds_wait_phase st r) && (off <? SB)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [_ Hoff]. apply Nat.ltb_lt in Hoff.
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepLocalLoad N SB st r off Hr Hoff)]; reflexivity.
    + (* DsmemRemoteLoad *)
      destruct (((ds_arr_phase st r =? ds_wait_phase st r) && (peer_rank <? N)) && (off <? SB)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [Hc1 Hoff]. apply andb_prop in Hc1 as [_ Hpeer].
      apply Nat.ltb_lt in Hoff, Hpeer.
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepRemoteLoad N SB st r peer_rank off Hr Hpeer Hoff)]; reflexivity.
    + (* DsmemRemoteStore *)
      destruct (((ds_arr_phase st r =? ds_wait_phase st r) && (peer_rank <? N)) && (off <? SB)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [Hc1 Hoff]. apply andb_prop in Hc1 as [_ Hpeer].
      apply Nat.ltb_lt in Hoff, Hpeer.
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepRemoteStore N SB st r peer_rank off val Hr Hpeer Hoff)]; reflexivity.
    + (* DsmemLocalAddRemote *)
      destruct (((((ds_arr_phase st r =? ds_wait_phase st r) && (peer_rank <? N)) &&
                   (peer_off <? SB)) && (local_off <? SB)) && (dst_off <? SB)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [Hc1 Hdst].
      apply andb_prop in Hc1 as [Hc2 Hloc].
      apply andb_prop in Hc2 as [Hc3 Hpoff].
      apply andb_prop in Hc3 as [_ Hpeer].
      apply Nat.ltb_lt in Hdst, Hloc, Hpoff, Hpeer.
      eexists _, _, _. eapply ProgStep;
        [exact Hremr| | |apply (StepLocalAddRemote N SB st r peer_rank peer_off local_off dst_off Hr Hpeer Hpoff Hloc Hdst)];
        reflexivity.
    + (* DsmemRemoteMbarArrive *)
      destruct ((ds_arr_phase st r =? ds_wait_phase st r) && (peer_rank <? N)) eqn:Hc; [|discriminate].
      apply andb_prop in Hc as [_ Hpeer]. apply Nat.ltb_lt in Hpeer.
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepRemoteMbarArrive N SB st r peer_rank mbar_id Hr Hpeer)]; reflexivity.
    + (* ClusterBarrierArrive *)
      destruct (Nat.eqb_spec (ds_arr_phase st r) (ds_wait_phase st r)) as [Heq|]; [|discriminate].
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepClusterArrive N SB st r Hr Heq)]; reflexivity.
    + (* ClusterBarrierWait *)
      destruct (Nat.eqb_spec (ds_arr_phase st r) (S (ds_wait_phase st r))) as [Heq|]; [|discriminate].
      destruct (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hchk) as [HleB _].
      assert (Hall_arr : forall k, k < N -> ds_wait_phase st r < ds_arr_phase st k).
      { intros k Hk.
        destruct (rem k) as [|opk restk] eqn:Hremk.
        - destruct (Hinv k Hk) as (pk & k_accs & Hchkk & _). rewrite Hremk in Hchkk.
          destruct (check_cta_ops_nil_eq _ _ _ _ _ _ _ _ Hchkk) as [_ [Hak _]]. lia.
        - assert (Hk_in : In k (u0 :: urest)).
          { rewrite <- Hunf. unfold unfinished. apply filter_In.
            split; [apply in_seq; lia|rewrite Hremk; reflexivity]. }
          pose proof (min_by_key_le (ds_arr_phase st) u0 (u0 :: urest) k Hk_in) as Hmin.
          fold r in Hmin. lia. }
      eexists _, _, _. eapply ProgStep; [exact Hremr| | |apply (StepClusterWait N SB st r Hr Heq Hall_arr)]; reflexivity.
Qed.

(** General Protocol Soundness Theorem:
    Any multi-CTA Hopper DSMEM protocol accepted by [cluster_dsmem_protocol_ok] satisfies:
    1. Valid Hopper cluster dimensions ([1 <= N <= 16]) and positive SMEM size;
    2. Deadlock-freedom at every reachable configuration;
    3. Complete DSMEM race-freedom ([trace_race_free]) on every reachable trace;
    4. Hopper [CLUSTER_EXIT] barrier bracketing: every remote DSMEM / remote mbarrier event
       occurs in a balanced phase strictly before the cluster's final exit barrier [B];
    5. Exact cross-CTA barrier visibility on every reachable trace. *)
Theorem cluster_dsmem_protocol_sound :
  forall P m0 tr st rem,
    cluster_dsmem_protocol_ok P = true ->
    prog_steps (cp_N P) (cp_smem_bytes P) (dsmem_init_state m0, rem_init P) tr (st, rem) ->
    valid_hopper_cluster_dims (cp_dims P) /\
    0 < cp_smem_bytes P /\
    (protocol_done (cp_N P) rem \/
     exists ev st' rem', prog_step (cp_N P) (cp_smem_bytes P) (st, rem) ev (st', rem')) /\
    trace_race_free (cp_smem_bytes P) tr /\
    (exists B,
       (forall r, r < cp_N P -> ds_wait_phase st r <= B /\ (rem r = [] -> ds_wait_phase st r = B)) /\
       (forall e, In e tr -> op_is_remote (ev_op e) = true ->
          ev_arr_phase e = ev_wait_phase e /\ ev_arr_phase e < B)) /\
    (forall p r r' off v v_obs iw ir ew er,
       nth_error tr iw = Some ew ->
       nth_error tr ir = Some er ->
       ev_cta ew = r' ->
       ev_op ew = DsmemLocalStore off v ->
       ev_wait_phase ew = p ->
       ev_arr_phase ew = p ->
       ev_cta er = r ->
       ev_op er = DsmemRemoteLoad r' off ->
       ev_wait_phase er = S p ->
       ev_arr_phase er = S p ->
       ev_obs_val er = Some v_obs ->
       (forall k ek,
          nth_error tr k = Some ek ->
          In (dsmem_addr (cp_smem_bytes P) r' off, AkWrite)
             (op_accesses (cp_smem_bytes P) (ev_cta ek) (ev_op ek)) ->
          k <> iw ->
          ev_arr_phase ek < p \/ S p < ev_arr_phase ek) ->
       iw < ir /\ cb_hb ew er /\ v_obs = v).
Proof.
  intros P m0 tr st rem Hok Hsteps.
  unfold cluster_dsmem_protocol_ok in Hok.
  repeat rewrite andb_true_iff in Hok.
  destruct Hok as (((Hdims & Hsb) & Hlen) & Hchk_all).
  apply valid_hopper_cluster_dimsb_spec in Hdims.
  apply Nat.ltb_lt in Hsb.
  apply Nat.eqb_eq in Hlen.
  destruct (check_all_ctas (cp_N P) (cp_smem_bytes P) (cp_progs P)) as [[B all_accs]|] eqn:Hca;
    [|discriminate].
  pose proof (proj1 (no_same_phase_conflictsb_spec _) Hchk_all) as Hnoconf.
  assert (Hinv0 : prog_checked_inv (cp_N P) (cp_smem_bytes P) B all_accs
                                   (dsmem_init_state m0) (rem_init P)).
  { intros r Hr. unfold dsmem_init_state, rem_init, cp_prog; cbn.
    exists false. eapply check_all_ctas_spec; [exact Hca|exact Hr]. }
  destruct (prog_steps_preserves_inv _ _ _ _ _ _ _ _ _ Hinv0 Hsteps)
    as (Hinv & Hbal & Hrem_lt & Hacc_in).
  assert (Hdsteps : dsmem_steps (cp_N P) (cp_smem_bytes P) (dsmem_init_state m0) tr st)
    by (eapply prog_steps_dsmem_steps; exact Hsteps).
  split; [exact Hdims|].
  split; [exact Hsb|].
  split; [eapply prog_checked_deadlock_free; exact Hinv|].
  split.
  - eapply cluster_dsmem_phase_race_free; [exact Hdsteps | exact Hbal | ].
    intros i j e1 e2 Hi Hj Hne (addr & k1 & k2 & Ha1 & Ha2 & Hw) Hph.
    assert (Hin1 : In (mk_static_access (ev_cta e1) (ev_arr_phase e1) addr (ak_is_write k1)) all_accs)
      by (eapply Hacc_in; [eapply nth_error_In; eauto|exact Ha1]).
    assert (Hin2 : In (mk_static_access (ev_cta e2) (ev_arr_phase e2) addr (ak_is_write k2)) all_accs)
      by (eapply Hacc_in; [eapply nth_error_In; eauto|exact Ha2]).
    destruct (Hnoconf _ _ Hin1 Hin2 Hne Hph eq_refl) as [Hw1 Hw2].
    cbn in Hw1, Hw2.
    destruct Hw as [->| ->]; cbn in *; discriminate.
  - split.
    + exists B. split.
      * intros r Hr. destruct (Hinv r Hr) as (p_rem & r_accs & Hchk & _).
        split.
        -- destruct (check_cta_ops_le _ _ _ _ _ _ _ _ _ Hchk); lia.
        -- intro Hnil. rewrite Hnil in Hchk.
           destruct (check_cta_ops_nil_eq _ _ _ _ _ _ _ _ Hchk) as [Hw _]. exact Hw.
      * intros e Hin Hrem. split; [apply Hbal; [exact Hin|right; exact Hrem] | exact (Hrem_lt e Hin Hrem)].
    + intros p r r' off v v_obs iw ir ew er Hiw Hir Hctaw Hopw Hww Haw Hctar Hopr Hwr Har Hvr Huniq.
      eapply cluster_dsmem_barrier_visibility;
        [exact Hsb|exact Hdsteps|exact Hiw|exact Hir|exact Hctaw|exact Hopw|exact Hww|exact Haw|
         exact Hctar|exact Hopr|exact Hwr|exact Har|exact Hvr|].
      intros k ek Hk Hacc Hkne.
      split.
      * apply Hbal; [eapply nth_error_In; eauto|left; intro Hnil; rewrite Hnil in Hacc; exact Hacc].
      * eapply Huniq; eauto.
Qed.

(** Executable negative controls for Hopper [CLUSTER_EXIT] bracketing and split-window
    remote mbarrier arrivals. *)
Definition cluster_exit_hazard_protocol : cluster_dsmem_protocol :=
  mk_cluster_dsmem_protocol dims_2cta 1
    [[DsmemLocalStore 0 42; ClusterBarrierArrive; ClusterBarrierWait];
     [ClusterBarrierArrive; ClusterBarrierWait; DsmemRemoteLoad 0 0]].

Theorem neg_cluster_exit_remote_after_final_wait_rejected :
  cluster_dsmem_protocol_ok cluster_exit_hazard_protocol = false.
Proof. reflexivity. Qed.

Definition split_window_mbar_protocol : cluster_dsmem_protocol :=
  mk_cluster_dsmem_protocol dims_2cta 1
    [[ClusterBarrierArrive; DsmemRemoteMbarArrive 1 0; ClusterBarrierWait;
      ClusterBarrierArrive; ClusterBarrierWait];
     [ClusterBarrierArrive; ClusterBarrierWait;
      ClusterBarrierArrive; ClusterBarrierWait]].

Theorem neg_remote_mbar_in_split_window_rejected :
  cluster_dsmem_protocol_ok split_window_mbar_protocol = false.
Proof. reflexivity. Qed.

(** * 5. Trace-to-Program Correspondence Helpers *)

(** Every CTA [r]'s executed ops in [tr], combined with [rem r], reconstructs [rem0 r]. *)
Fixpoint cta_trace (r : nat) (tr : list dsmem_event) : list dsmem_event :=
  match tr with
  | [] => []
  | e :: rest => if ev_cta e =? r then e :: cta_trace r rest else cta_trace r rest
  end.

Lemma prog_steps_cta_proj : forall N SB st0 rem0 tr st rem r,
  prog_steps N SB (st0, rem0) tr (st, rem) ->
  rem0 r = map ev_op (cta_trace r tr) ++ rem r.
Proof.
  intros N SB st0 rem0 tr st rem r Hsteps.
  remember (st0, rem0) as c0 eqn:Ec0.
  remember (st, rem) as c1 eqn:Ec1.
  revert st0 rem0 st rem Ec0 Ec1.
  induction Hsteps; intros st0 rem0 st rem Ec0 Ec1; subst.
  - injection Ec1 as -> ->. reflexivity.
  - destruct cfg1 as [st1 rem1].
    inversion H as [? ? r0 op rest ? ? Hrem Hcta Hop Hstep]; subst.
    specialize (IHHsteps st1 (rem_upd rem0 (ev_cta ev) rest) st rem eq_refl eq_refl).
    cbn [cta_trace]. unfold rem_upd in IHHsteps.
    destruct (Nat.eqb_spec (ev_cta ev) r) as [Heq|Hne].
    + rewrite Heq in *. rewrite Hrem, Nat.eqb_refl in *. cbn. congruence.
    + rewrite (proj2 (Nat.eqb_neq r (ev_cta ev)) ltac:(lia)) in IHHsteps.
      exact IHHsteps.
Qed.

Lemma cta_trace_In : forall r tr e,
  In e (cta_trace r tr) <-> In e tr /\ ev_cta e = r.
Proof.
  intros r tr e. induction tr as [|e0 rest IH]; cbn; [tauto|].
  destruct (Nat.eqb_spec (ev_cta e0) r) as [Heq|Hne]; cbn; rewrite IH; split.
  - intros [<-|[Hin Hc]]; auto.
  - intros [[<-|Hin] Hc]; auto.
  - intros [Hin Hc]; auto.
  - intros [[<-|Hin] Hc]; [congruence|auto].
Qed.

(** Relating the static phase of each op in a CTA's program to its runtime [(wait, arr)] phase. *)
Fixpoint op_phases_at (w a : nat) (ops : list dsmem_op) : list (dsmem_op * nat * nat) :=
  match ops with
  | [] => []
  | op :: rest =>
      (op, w, a) ::
      match op with
      | ClusterBarrierArrive => op_phases_at w (S a) rest
      | ClusterBarrierWait => op_phases_at (S w) a rest
      | _ => op_phases_at w a rest
      end
  end.

Lemma op_phases_at_app : forall w a ops1 ops2 w1 a1,
  (forall ops, op_phases_at w a (ops1 ++ ops) = op_phases_at w a ops1 ++ op_phases_at w1 a1 ops) ->
  op_phases_at w a (ops1 ++ ops2) = op_phases_at w a ops1 ++ op_phases_at w1 a1 ops2.
Proof. auto. Qed.

Lemma prog_steps_cta_op_phases : forall N SB st0 rem0 tr st rem r,
  prog_steps N SB (st0, rem0) tr (st, rem) ->
  op_phases_at (ds_wait_phase st0 r) (ds_arr_phase st0 r) (rem0 r) =
  map (fun e => (ev_op e, ev_wait_phase e, ev_arr_phase e)) (cta_trace r tr) ++
  op_phases_at (ds_wait_phase st r) (ds_arr_phase st r) (rem r).
Proof.
  intros N SB st0 rem0 tr st rem r Hsteps.
  remember (st0, rem0) as c0 eqn:Ec0.
  remember (st, rem) as c1 eqn:Ec1.
  revert st0 rem0 st rem Ec0 Ec1.
  induction Hsteps; intros st0 rem0 st rem Ec0 Ec1; subst.
  - injection Ec1 as -> ->. reflexivity.
  - destruct cfg1 as [st1 rem1].
    inversion H as [? ? r0 op rest ? ? Hrem Hcta Hop Hstep]; subst.
    specialize (IHHsteps st1 (rem_upd rem0 (ev_cta ev) rest) st rem eq_refl eq_refl).
    cbn [cta_trace].
    unfold rem_upd in IHHsteps.
    destruct (Nat.eqb_spec (ev_cta ev) r) as [Heq|Hne].
    + rewrite Heq in *. rewrite Hrem, Nat.eqb_refl in *.
      inversion Hstep; subst; cbn in *; unfold nat_upd in IHHsteps;
      rewrite ?Heq, ?Nat.eqb_refl in *;
      rewrite IHHsteps; reflexivity.
    + rewrite (proj2 (Nat.eqb_neq r (ev_cta ev)) ltac:(lia)) in IHHsteps.
      inversion Hstep; subst; cbn in *; unfold nat_upd in IHHsteps;
      try (match type of IHHsteps with context [r =? ?rr] =>
             destruct (Nat.eqb_spec r rr); [lia|] end);
      exact IHHsteps.
Qed.

(** Corollary: in a completed execution ([rem r = []]), every [(op, w, a)] in
    [op_phases_at 0 0 (cp_prog P r)] actually occurred as some event [e] in [tr] by CTA [r],
    and conversely every event [e] by CTA [r] in [tr] appears in [op_phases_at 0 0 (cp_prog P r)]. *)
Lemma prog_steps_complete_events : forall P m0 tr st rem r,
  prog_steps (cp_N P) (cp_smem_bytes P) (dsmem_init_state m0, rem_init P) tr (st, rem) ->
  rem r = [] ->
  (forall op w a,
     In (op, w, a) (op_phases_at 0 0 (cp_prog P r)) ->
     exists i e, nth_error tr i = Some e /\ ev_cta e = r /\
                 ev_op e = op /\ ev_wait_phase e = w /\ ev_arr_phase e = a) /\
  (forall e,
     In e tr -> ev_cta e = r ->
     In (ev_op e, ev_wait_phase e, ev_arr_phase e) (op_phases_at 0 0 (cp_prog P r))).
Proof.
  intros P m0 tr st rem r Hsteps Hrem.
  pose proof (prog_steps_cta_op_phases _ _ _ _ _ _ _ r Hsteps) as Hproj.
  unfold dsmem_init_state, rem_init in Hproj; cbn in Hproj.
  rewrite Hrem, app_nil_r in Hproj.
  split.
  - intros op w a Hin. rewrite Hproj in Hin.
    apply in_map_iff in Hin as (e & Heq & Hect).
    injection Heq as Hop Hw Ha.
    apply cta_trace_In in Hect as [Hetr Hcta].
    apply In_nth_error in Hetr as (i & Hi).
    exists i, e. auto.
  - intros e Hetr Hcta. rewrite Hproj.
    apply in_map_iff. exists e. split; [reflexivity|].
    apply cta_trace_In; auto.
Qed.

Lemma prog_steps_event_in_phases : forall P m0 tr st rem e,
  prog_steps (cp_N P) (cp_smem_bytes P) (dsmem_init_state m0, rem_init P) tr (st, rem) ->
  In e tr ->
  In (ev_op e, ev_wait_phase e, ev_arr_phase e) (op_phases_at 0 0 (cp_prog P (ev_cta e))).
Proof.
  intros P m0 tr st rem e Hsteps Hin.
  pose proof (prog_steps_cta_op_phases _ _ _ _ _ _ _ (ev_cta e) Hsteps) as Hproj.
  unfold dsmem_init_state, rem_init in Hproj; cbn in Hproj.
  rewrite Hproj. apply in_or_app. left.
  apply in_map_iff. exists e. split; [reflexivity|].
  apply cta_trace_In; auto.
Qed.

(** * 6. Protocol 1: Multi-CTA Ring-Exchange Protocol ([N in {2, 4, 8, 16}]) *)

Definition valid_protocol_N (N : nat) : Prop :=
  N = 2 \/ N = 4 \/ N = 8 \/ N = 16.

Definition ring_dims (N : nat) : cluster_dims := mk_cluster_dims N 1 1.

Definition ring_rounds (N r : nat) : list dsmem_op :=
  flat_map (fun step => [DsmemRemoteLoad ((r + step) mod N) 0;
                         ClusterBarrierArrive; ClusterBarrierWait])
           (seq 1 (N - 1)).

Definition ring_cta_prog (N : nat) (payload : nat -> nat) (r : nat) : list dsmem_op :=
  DsmemLocalStore 0 (payload r) :: ClusterBarrierArrive :: ClusterBarrierWait ::
  ring_rounds N r.

Definition ring_exchange_protocol (N : nat) (payload : nat -> nat) : cluster_dsmem_protocol :=
  mk_cluster_dsmem_protocol (ring_dims N) 1 (map (ring_cta_prog N payload) (seq 0 N)).

Lemma ring_peer_bijective : forall N step,
  0 < N ->
  (forall r, r < N -> (r + step) mod N < N) /\
  (forall r1 r2, r1 < N -> r2 < N -> (r1 + step) mod N = (r2 + step) mod N -> r1 = r2) /\
  (forall target, target < N -> exists r, r < N /\ (r + step) mod N = target).
Proof.
  intros N step HN. repeat split.
  - intros r _. apply Nat.mod_upper_bound. lia.
  - intros r1 r2 Hr1 Hr2 Heq.
    set (s := step mod N).
    assert (Hs : s < N) by (apply Nat.mod_upper_bound; lia).
    assert (E1 : (r1 + step) mod N = (r1 + s) mod N).
    { unfold s. rewrite Nat.Div0.add_mod_idemp_r. reflexivity. }
    assert (E2 : (r2 + step) mod N = (r2 + s) mod N).
    { unfold s. rewrite Nat.Div0.add_mod_idemp_r. reflexivity. }
    rewrite E1, E2 in Heq.
    destruct (Nat.lt_ge_cases (r1 + s) N) as [H1|H1];
    destruct (Nat.lt_ge_cases (r2 + s) N) as [H2|H2].
    + rewrite !Nat.mod_small in Heq by lia. lia.
    + rewrite (Nat.mod_small (r1 + s)) in Heq by lia.
      replace (r2 + s) with ((r2 + s - N) + 1 * N) in Heq by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small in Heq by lia. lia.
    + rewrite (Nat.mod_small (r2 + s)) in Heq by lia.
      replace (r1 + s) with ((r1 + s - N) + 1 * N) in Heq by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small in Heq by lia. lia.
    + replace (r1 + s) with ((r1 + s - N) + 1 * N) in Heq by lia.
      replace (r2 + s) with ((r2 + s - N) + 1 * N) in Heq by lia.
      rewrite !Nat.Div0.mod_add, !Nat.mod_small in Heq by lia. lia.
  - intros target Ht.
    set (s := step mod N).
    assert (Hs : s < N) by (apply Nat.mod_upper_bound; lia).
    destruct (Nat.le_gt_cases s target) as [Hle|Hgt].
    + exists (target - s). split; [lia|].
      rewrite <- Nat.Div0.add_mod_idemp_r. fold s.
      replace (target - s + s) with target by lia.
      apply Nat.mod_small; lia.
    + exists (N + target - s). split; [lia|].
      rewrite <- Nat.Div0.add_mod_idemp_r. fold s.
      replace (N + target - s + s) with (target + 1 * N) by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small; lia.
Qed.

Lemma check_ring_rounds : forall N r w start len,
  0 < N ->
  exists accs,
    check_cta_ops N 1 r w w false
      (flat_map (fun step => [DsmemRemoteLoad ((r + step) mod N) 0;
                              ClusterBarrierArrive; ClusterBarrierWait])
                (seq start len)) = Some (w + len, accs) /\
    (forall x, In x accs -> sa_is_write x = false /\ w <= sa_phase x).
Proof.
  intros N r w start len HN. revert w start.
  induction len as [|len IH]; intros w start; cbn [seq flat_map app check_cta_ops].
  - exists []. rewrite Nat.eqb_refl, Nat.add_0_r. split; [reflexivity|intros x []].
  - assert (Hpeer : (r + start) mod N < N) by (apply Nat.mod_upper_bound; lia).
    rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Hpeer). cbn [andb Nat.ltb Nat.leb check_cta_ops].
    rewrite !Nat.eqb_refl.
    destruct (IH (S w) (S start)) as (accs & Hrec & Hinv).
    rewrite Hrec.
    eexists. split; [f_equal; f_equal; lia|].
    intros x [<-|Hx]; cbn; [split; [reflexivity|lia]|].
    destruct (Hinv x Hx) as [Hw Hph]. split; [exact Hw|lia].
Qed.

Lemma check_ring_cta_prog : forall N payload r,
  1 <= N ->
  exists accs,
    check_cta_ops N 1 r 0 0 false (ring_cta_prog N payload r) = Some (N, accs) /\
    (forall x, In x accs ->
       (sa_cta x = r /\ sa_phase x = 0 /\ sa_addr x = dsmem_addr 1 r 0 /\ sa_is_write x = true) \/
       (sa_is_write x = false /\ 1 <= sa_phase x)).
Proof.
  intros N payload r HN. unfold ring_cta_prog, ring_rounds.
  cbn [check_cta_ops Nat.eqb Nat.ltb Nat.leb andb].
  destruct (check_ring_rounds N r 1 1 (N - 1) ltac:(lia)) as (accs & Hrec & Hinv).
  rewrite Hrec.
  replace (1 + (N - 1)) with N by lia.
  eexists. split; [reflexivity|].
  intros x [<-|Hx]; [left; cbn; auto|right; apply Hinv, Hx].
Qed.

Theorem ring_exchange_protocol_ok : forall N payload,
  2 <= N <= 16 ->
  cluster_dsmem_protocol_ok (ring_exchange_protocol N payload) = true.
Proof.
  intros N payload HN.
  unfold cluster_dsmem_protocol_ok, ring_exchange_protocol, cp_N, ring_dims, cluster_size; cbn.
  rewrite !andb_true_iff.
  assert (HN1 : N * 1 * 1 = N) by lia. rewrite HN1.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec.
    unfold valid_hopper_cluster_dims, cluster_size; cbn; lia.
  - apply Nat.eqb_eq. rewrite length_map, length_seq. reflexivity.
  - unfold check_all_ctas.
    destruct (check_all_ctas_aux_intro N 1 (map (ring_cta_prog N payload) (seq 0 N)) (seq 0 N) N)
      as (all_accs & Haux & Hin_all).
    + destruct N; [lia|discriminate].
    + intros r Hr. apply in_seq in Hr.
      rewrite nth_indep with (d' := ring_cta_prog N payload 0) by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth by lia. rewrite Nat.add_0_l.
      destruct (check_ring_cta_prog N payload r ltac:(lia)) as (accs & Hchk & _).
      exists accs; exact Hchk.
    + rewrite Haux. apply no_same_phase_conflictsb_spec.
      intros a1 a2 H1 H2 Hne Hph Haddr.
      destruct (Hin_all a1 H1) as (r1 & ra1 & Hr1 & Hchk1 & Ha1).
      destruct (Hin_all a2 H2) as (r2 & ra2 & Hr2 & Hchk2 & Ha2).
      apply in_seq in Hr1, Hr2.
      rewrite nth_indep with (d' := ring_cta_prog N payload 0) in Hchk1 by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth in Hchk1 by lia. rewrite Nat.add_0_l in Hchk1.
      rewrite nth_indep with (d' := ring_cta_prog N payload 0) in Hchk2 by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth in Hchk2 by lia. rewrite Nat.add_0_l in Hchk2.
      destruct (check_ring_cta_prog N payload r1 ltac:(lia)) as (ra1' & Hchk1' & Hspec1).
      destruct (check_ring_cta_prog N payload r2 ltac:(lia)) as (ra2' & Hchk2' & Hspec2).
      rewrite Hchk1' in Hchk1. injection Hchk1 as <-.
      rewrite Hchk2' in Hchk2. injection Hchk2 as <-.
      destruct (Hspec1 a1 Ha1) as [(Hc1 & Hp1 & Haddr1 & Hw1)|(Hw1 & Hp1)];
      destruct (Hspec2 a2 Ha2) as [(Hc2 & Hp2 & Haddr2 & Hw2)|(Hw2 & Hp2)].
      * exfalso.
        assert (Heq : dsmem_addr 1 r1 0 = dsmem_addr 1 r2 0) by congruence.
        apply (dsmem_addr_injective 1 r1 0 r2 0 ltac:(lia) ltac:(lia) ltac:(lia)) in Heq as [Hr _].
        congruence.
      * lia.
      * lia.
      * auto.
Qed.

Lemma op_phases_ring_rounds : forall N r w start len,
  forall op w' a',
    In (op, w', a')
       (op_phases_at w w
          (flat_map (fun step => [DsmemRemoteLoad ((r + step) mod N) 0;
                                  ClusterBarrierArrive; ClusterBarrierWait])
                    (seq start len))) ->
    (exists k, k < len /\ op = DsmemRemoteLoad ((r + (start + k)) mod N) 0 /\
               w' = w + k /\ a' = w + k) \/
    op = ClusterBarrierArrive \/ op = ClusterBarrierWait.
Proof.
  intros N r w start len. revert w start.
  induction len as [|len IH]; intros w start op w' a' Hin; cbn in Hin; [contradiction|].
  destruct Hin as [H1|[H2|[H3|Hrest]]].
  - injection H1 as <- <- <-. left. exists 0. repeat split; try lia. f_equal. f_equal. lia.
  - injection H2 as <- _ _. right; left; reflexivity.
  - injection H3 as <- _ _. right; right; reflexivity.
  - destruct (IH (S w) (S start) op w' a' Hrest) as [(k & Hk & Hop & Hw' & Ha')|Hbar].
    + left. exists (S k). repeat split; try lia; rewrite Hop; f_equal; f_equal; lia.
    + right; exact Hbar.
Qed.

Lemma op_phases_ring_cta_prog_in : forall N payload r step,
  1 <= step -> step < N ->
  In (DsmemRemoteLoad ((r + step) mod N) 0, step, step)
     (op_phases_at 0 0 (ring_cta_prog N payload r)).
Proof.
  intros N payload r step H1 H2.
  unfold ring_cta_prog, ring_rounds. cbn. right; right; right.
  assert (Hgen : forall w start len k, k < len ->
    In (DsmemRemoteLoad ((r + (start + k)) mod N) 0, w + k, w + k)
       (op_phases_at w w
          (flat_map (fun s => [DsmemRemoteLoad ((r + s) mod N) 0;
                               ClusterBarrierArrive; ClusterBarrierWait])
                    (seq start len)))).
  { intros w start len. revert w start.
    induction len as [|len IH]; intros w start k Hk; [lia|].
    cbn. destruct k as [|k'].
    - left. rewrite Nat.add_0_r, Nat.add_0_r. reflexivity.
    - right; right; right.
      replace (start + S k') with (S start + k') by lia.
      replace (w + S k') with (S w + k') by lia.
      apply IH; lia. }
  specialize (Hgen 1 1 (N - 1) (step - 1) ltac:(lia)).
  replace (1 + (step - 1)) with step in Hgen by lia.
  exact Hgen.
Qed.

(** Main Theorem for Protocol 1 (Ring Exchange):
    For every [N in {2, 4, 8, 16}] and arbitrary per-CTA payload function [payload]:
    - [cluster_dsmem_protocol_ok] accepts [ring_exchange_protocol N payload];
    - Every round's peer mapping [r |-> (r + step) mod N] is a bijection on [[0, N)];
    - Every reachable execution is deadlock-free and race-free;
    - In every completed interleaved execution, EVERY [DsmemRemoteLoad peer 0] in round
      [step] ([1 <= step < N]) observes the exact payload [payload peer], and for every
      CTA [r < N] and every round [1 <= step < N] such a load occurs with [peer = (r + step) mod N]. *)
Theorem cluster_ring_exchange_sound :
  forall N payload m0 tr st rem,
    valid_protocol_N N ->
    prog_steps (cp_N (ring_exchange_protocol N payload))
               (cp_smem_bytes (ring_exchange_protocol N payload))
               (dsmem_init_state m0, rem_init (ring_exchange_protocol N payload))
               tr (st, rem) ->
    cluster_dsmem_protocol_ok (ring_exchange_protocol N payload) = true /\
    (forall step,
       (forall r, r < N -> (r + step) mod N < N) /\
       (forall r1 r2, r1 < N -> r2 < N -> (r1 + step) mod N = (r2 + step) mod N -> r1 = r2) /\
       (forall target, target < N -> exists r, r < N /\ (r + step) mod N = target)) /\
    (protocol_done N rem \/
     exists ev st' rem', prog_step N 1 (st, rem) ev (st', rem')) /\
    trace_race_free 1 tr /\
    (protocol_done N rem ->
     (forall r step, r < N -> 1 <= step -> step < N ->
        exists ir er,
          nth_error tr ir = Some er /\
          ev_cta er = r /\
          ev_op er = DsmemRemoteLoad ((r + step) mod N) 0 /\
          ev_wait_phase er = step /\
          ev_arr_phase er = step /\
          ev_obs_val er = Some (payload ((r + step) mod N))) /\
     (forall ir er peer v_obs,
        nth_error tr ir = Some er ->
        ev_op er = DsmemRemoteLoad peer 0 ->
        ev_obs_val er = Some v_obs ->
        v_obs = payload peer)).
Proof.
  intros N payload m0 tr st rem HN Hsteps.
  assert (HN_range : 2 <= N <= 16) by (unfold valid_protocol_N in HN; lia).
  assert (Hok : cluster_dsmem_protocol_ok (ring_exchange_protocol N payload) = true)
    by (apply ring_exchange_protocol_ok; exact HN_range).
  assert (HcpN : cp_N (ring_exchange_protocol N payload) = N)
    by (unfold cp_N, ring_exchange_protocol, ring_dims, cluster_size; cbn; lia).
  assert (HcpS : cp_smem_bytes (ring_exchange_protocol N payload) = 1) by reflexivity.
  destruct (cluster_dsmem_protocol_sound _ _ _ _ _ Hok Hsteps)
    as (_ & _ & Hdf & Hrf & _).
  rewrite HcpN, HcpS in Hdf, Hsteps. rewrite HcpS in Hrf.
  assert (Hdsteps : dsmem_steps N 1 (dsmem_init_state m0) tr st)
    by (eapply prog_steps_dsmem_steps; exact Hsteps).
  assert (Hcp_prog : forall q, q < N -> cp_prog (ring_exchange_protocol N payload) q = ring_cta_prog N payload q).
  { intros q Hq. unfold cp_prog, ring_exchange_protocol; cbn.
    rewrite nth_indep with (d' := ring_cta_prog N payload 0) by (rewrite length_map, length_seq; lia).
    rewrite map_nth, seq_nth by lia. reflexivity. }
  assert (Hno_other_write : forall k ek peer,
    nth_error tr k = Some ek ->
    In (dsmem_addr 1 peer 0, AkWrite) (op_accesses 1 (ev_cta ek) (ev_op ek)) ->
    ev_cta ek = peer /\ ev_op ek = DsmemLocalStore 0 (payload peer) /\
    ev_wait_phase ek = 0 /\ ev_arr_phase ek = 0).
  { intros k ek peer Hk Hacc.
    assert (Hin_tr : In ek tr) by (eapply nth_error_In; exact Hk).
    assert (Hcta_lt : ev_cta ek < N).
    { destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hk) as (_ & _ & s1 & s2 & _ & _ & _ & Hst & _).
      destruct (dsmem_step_ev_phases _ _ _ _ _ Hst) as [Hlt _]. exact Hlt. }
    pose proof (prog_steps_event_in_phases (ring_exchange_protocol N payload) m0 tr st rem ek) as Hph.
    rewrite HcpN, HcpS in Hph. specialize (Hph Hsteps Hin_tr).
    rewrite Hcp_prog in Hph by exact Hcta_lt.
    unfold ring_cta_prog, ring_rounds in Hph; cbn in Hph.
    destruct Hph as [H1|[H2|[H3|Hrest]]].
    - injection H1 as Hop Hw Ha.
      rewrite <- Hop in Hacc; cbn in Hacc. destruct Hacc as [Hacc|[]]. injection Hacc as Haddr.
      apply (dsmem_addr_injective 1 (ev_cta ek) 0 peer 0 ltac:(lia) ltac:(lia) ltac:(lia)) in Haddr as [Heq _].
      subst peer. auto.
    - injection H2 as Hop _ _. rewrite <- Hop in Hacc; exfalso; exact Hacc.
    - injection H3 as Hop _ _. rewrite <- Hop in Hacc; exfalso; exact Hacc.
    - destruct (op_phases_ring_rounds N (ev_cta ek) 1 1 (N - 1) _ _ _ Hrest)
        as [(? & _ & Hop & _)|[Hop|Hop]]; rewrite Hop in Hacc; cbn in Hacc;
        try (exfalso; exact Hacc); destruct Hacc as [Hacc|[]]; discriminate. }
  assert (Hobs_all : protocol_done N rem ->
    forall ir er peer v_obs,
      nth_error tr ir = Some er ->
      ev_op er = DsmemRemoteLoad peer 0 ->
      ev_obs_val er = Some v_obs ->
      v_obs = payload peer).
  { intros Hdone ir er peer v_obs Hir Hopr Hvr.
    assert (Hin_r : In er tr) by (eapply nth_error_In; exact Hir).
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hir) as (_ & _ & sr1 & sr2 & _ & _ & _ & Hstepr & _).
    assert (Hpeer_lt : peer < N) by (inversion Hstepr; subst; cbn in Hopr; congruence).
    assert (Hcta_r_lt : ev_cta er < N) by (destruct (dsmem_step_ev_phases _ _ _ _ _ Hstepr); auto).
    pose proof (prog_steps_event_in_phases (ring_exchange_protocol N payload) m0 tr st rem er) as Hphr.
    rewrite HcpN, HcpS in Hphr. specialize (Hphr Hsteps Hin_r).
    rewrite Hcp_prog in Hphr by exact Hcta_r_lt.
    unfold ring_cta_prog, ring_rounds in Hphr; cbn in Hphr.
    assert (Hwr_ge1 : 1 <= ev_wait_phase er).
    { destruct Hphr as [H1|[H2|[H3|Hrest]]];
        try (injection H1 as Hop _ _; rewrite <- Hop in Hopr; discriminate);
        try (injection H2 as Hop _ _; rewrite <- Hop in Hopr; discriminate);
        try (injection H3 as Hop _ _; rewrite <- Hop in Hopr; discriminate).
      destruct (op_phases_ring_rounds N (ev_cta er) 1 1 (N - 1) _ _ _ Hrest)
        as [(k & _ & _ & Hw' & _)|[Hop|Hop]];
        try (rewrite Hop in Hopr; discriminate).
      lia. }
    pose proof (prog_steps_complete_events (ring_exchange_protocol N payload) m0 tr st rem peer) as Hcomp.
    rewrite HcpN, HcpS in Hcomp.
    destruct (Hcomp Hsteps (Hdone peer Hpeer_lt)) as [Hocc _].
    rewrite Hcp_prog in Hocc by exact Hpeer_lt.
    destruct (Hocc (DsmemLocalStore 0 (payload peer)) 0 0 (or_introl eq_refl))
      as (iw & ew & Hiw & Hctaw & Hopw & Hww & Haw).
    assert (Hlt : iw < ir).
    { eapply dsmem_steps_hb_order; [apply phase_invariant_init|exact Hdsteps|exact Hiw|exact Hir|lia]. }
    eapply dsmem_steps_no_intervening_write_obs;
      [exact Hdsteps|exact Hlt|exact Hiw|exact Hir| | | |exact Hvr|].
    - rewrite Hctaw, Hopw. left; reflexivity.
    - rewrite Hopw. reflexivity.
    - rewrite Hopr. reflexivity.
    - intros k ek Hkiw Hkir Hk Hacc.
      destruct (Hno_other_write k ek peer Hk Hacc) as (Hck & Hopk & Hwk & Hak).
      (* Can't have two writes by peer in phase 0 since peer only has one LocalStore in its program! *)
      assert (Hunique_w : k = iw).
      { destruct (Nat.eq_dec k iw) as [Heq|Hne]; [exact Heq|].
        exfalso.
        pose proof (prog_steps_cta_proj N 1 (dsmem_init_state m0) (rem_init (ring_exchange_protocol N payload)) tr st rem peer Hsteps) as Hproj.
        unfold rem_init in Hproj. rewrite Hcp_prog in Hproj by exact Hpeer_lt.
        rewrite (Hdone peer Hpeer_lt), app_nil_r in Hproj.
        (* Split tr at iw < k *)
        destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hiw) as (tr1 & tr2 & _ & _ & Htr & Hlen1 & _ & _ & _).
        rewrite Htr in Hk. rewrite nth_error_app2 in Hk by lia.
        replace (k - length tr1) with (S (k - S iw)) in Hk by lia.
        cbn [nth_error] in Hk.
        assert (Hin_ek : In ek tr2) by (eapply nth_error_In; exact Hk).
        assert (Hct_app : forall a b, cta_trace peer (a ++ b) = cta_trace peer a ++ cta_trace peer b).
        { induction a as [|x xs IHa]; intros b; cbn; [reflexivity|].
          destruct (ev_cta x =? peer); cbn; [f_equal|]; apply IHa. }
        rewrite Htr, Hct_app in Hproj. cbn [cta_trace] in Hproj.
        rewrite Hctaw, Nat.eqb_refl in Hproj.
        rewrite map_app in Hproj. cbn [map] in Hproj.
        rewrite Hopw in Hproj. unfold ring_cta_prog in Hproj.
        assert (Hek_in_ct2 : In (DsmemLocalStore 0 (payload peer)) (map ev_op (cta_trace peer tr2))).
        { apply in_map_iff. exists ek. split; [exact Hopk|apply cta_trace_In; auto]. }
        destruct (cta_trace peer tr1) as [|e0 ct1] eqn:Hct1; cbn in Hproj.
        - injection Hproj as Htail.
          rewrite <- Htail in Hek_in_ct2.
          destruct Hek_in_ct2 as [Hbad|[Hbad|Hbad]]; try discriminate.
          unfold ring_rounds in Hbad. apply in_flat_map in Hbad as (? & _ & [?|[?|[?|[]]]]); discriminate.
        - (* Even earlier op in tr1 would mean ew is not the first op of peer *)
          assert (Hfirst : In (DsmemLocalStore 0 (payload peer)) (map ev_op ct1 ++ DsmemLocalStore 0 (payload peer) :: map ev_op (cta_trace peer tr2))).
          { apply in_or_app. right. left; reflexivity. }
          injection Hproj as _ Htail. rewrite <- Htail in Hfirst.
          destruct Hfirst as [Hbad|[Hbad|Hbad]]; try discriminate.
          unfold ring_rounds in Hbad. apply in_flat_map in Hbad as (? & _ & [?|[?|[?|[]]]]); discriminate. }
      lia. }
  split; [exact Hok|].
  split; [intros step; apply ring_peer_bijective; lia|].
  split; [exact Hdf|].
  split; [exact Hrf|].
  intros Hdone. split.
  - intros r step Hr Hs1 Hs2.
    pose proof (prog_steps_complete_events (ring_exchange_protocol N payload) m0 tr st rem r) as Hcomp.
    rewrite HcpN, HcpS in Hcomp.
    destruct (Hcomp Hsteps (Hdone r Hr)) as [Hocc _].
    rewrite Hcp_prog in Hocc by exact Hr.
    destruct (Hocc _ _ _ (op_phases_ring_cta_prog_in N payload r step Hs1 Hs2))
      as (ir & er & Hir & Hctar & Hopr & Hwr & Har).
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hir) as (_ & _ & sr1 & sr2 & _ & _ & _ & Hstepr & _).
    inversion Hstepr; subst; cbn in Hopr; try discriminate.
    injection Hopr as -> ->.
    eexists ir, _.
    repeat split; try exact Hir; try assumption; try reflexivity.
    cbn [ev_obs_val ev_cta ev_wait_phase].
    f_equal. eapply Hobs_all; [exact Hdone | exact Hir | reflexivity | reflexivity].
  - exact (Hobs_all Hdone).
Qed.

(** * 7. Protocol 2: Cluster-Wide Tree Reduction Protocol ([N = 2^k, k in {1,2,3,4}]) *)

Fixpoint list_sum (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => x + list_sum xs
  end.

Lemma list_sum_app : forall l1 l2,
  list_sum (l1 ++ l2) = list_sum l1 + list_sum l2.
Proof.
  induction l1 as [|x xs IH]; intros l2; cbn; [lia|rewrite IH; lia].
Qed.

Fixpoint tree_sum (f : nat -> nat) (s r : nat) : nat :=
  match s with
  | 0 => f r
  | S s' => tree_sum f s' r + tree_sum f s' (r + Nat.pow 2 s')
  end.

Lemma tree_sum_eq_list_sum : forall f s r,
  tree_sum f s r = list_sum (map f (seq r (Nat.pow 2 s))).
Proof.
  intros f s. induction s as [|s IH]; intros r; cbn.
  - lia.
  - rewrite Nat.add_0_r, seq_app, map_app, list_sum_app, <- !IH. reflexivity.
Qed.

Lemma pow2_pos : forall s, 1 <= Nat.pow 2 s.
Proof. induction s; cbn; lia. Qed.

Lemma pow2_divides_pow2 : forall s k,
  s <= k -> Nat.pow 2 k mod Nat.pow 2 s = 0.
Proof.
  intros s k Hle.
  replace k with ((k - s) + s) by lia.
  rewrite Nat.pow_add_r. apply Nat.Div0.mod_mul.
Qed.

Lemma pow2_peer_in_bounds : forall s k r,
  s < k ->
  r < Nat.pow 2 k ->
  r mod Nat.pow 2 (S s) = 0 ->
  r + Nat.pow 2 s < Nat.pow 2 k.
Proof.
  intros s k r Hsk Hr Hmod.
  pose proof (pow2_pos s) as Hp.
  pose proof (pow2_pos (S s)) as HpS.
  pose proof (pow2_divides_pow2 (S s) k ltac:(lia)) as HdivK.
  pose proof (Nat.div_mod r (Nat.pow 2 (S s)) ltac:(lia)) as Er.
  pose proof (Nat.div_mod (Nat.pow 2 k) (Nat.pow 2 (S s)) ltac:(lia)) as Ek.
  rewrite Hmod, Nat.add_0_r in Er.
  rewrite HdivK, Nat.add_0_r in Ek.
  assert (Hq : r / Nat.pow 2 (S s) < Nat.pow 2 k / Nat.pow 2 (S s)) by nia.
  assert (HpowS : Nat.pow 2 (S s) = 2 * Nat.pow 2 s) by (cbn; lia).
  nia.
Qed.

Lemma pow2_peer_aligned : forall s r,
  r mod Nat.pow 2 (S s) = 0 ->
  r mod Nat.pow 2 s = 0 /\ (r + Nat.pow 2 s) mod Nat.pow 2 s = 0.
Proof.
  intros s r Hmod.
  pose proof (pow2_pos s) as Hp.
  pose proof (pow2_pos (S s)) as HpS.
  pose proof (Nat.div_mod r (Nat.pow 2 (S s)) ltac:(lia)) as Er.
  rewrite Hmod, Nat.add_0_r in Er.
  assert (HpowS : Nat.pow 2 (S s) = 2 * Nat.pow 2 s) by (cbn; lia).
  assert (Hr1 : r = (2 * (r / Nat.pow 2 (S s))) * Nat.pow 2 s) by nia.
  assert (Hr2 : r + Nat.pow 2 s = (2 * (r / Nat.pow 2 (S s)) + 1) * Nat.pow 2 s) by nia.
  split; [rewrite Hr1 | rewrite Hr2]; apply Nat.Div0.mod_mul.
Qed.

(** Operational reduction stage: reads local slot [s] and remote peer [(r + 2^s)]'s
    slot [s] from DSMEM and writes their sum to local slot [S s] via [DsmemLocalAddRemote],
    with NO precomputed sum constants anywhere in the stage instructions. *)
Definition red_stage_ops (r s : nat) : list dsmem_op :=
  if r mod Nat.pow 2 (S s) =? 0 then
    [DsmemLocalAddRemote (r + Nat.pow 2 s) s s (S s);
     ClusterBarrierArrive;
     ClusterBarrierWait]
  else
    [ClusterBarrierArrive; ClusterBarrierWait].

Definition red_cta_prog (k : nat) (partial_val : nat -> nat) (r : nat) : list dsmem_op :=
  DsmemLocalStore 0 (partial_val r) :: ClusterBarrierArrive :: ClusterBarrierWait ::
  flat_map (red_stage_ops r) (seq 0 k).

Definition cluster_reduction_protocol (k : nat) (partial_val : nat -> nat)
    : cluster_dsmem_protocol :=
  let N := Nat.pow 2 k in
  mk_cluster_dsmem_protocol (mk_cluster_dims N 1 1) (S k)
    (map (red_cta_prog k partial_val) (seq 0 N)).

Lemma check_red_stages : forall k r w start len,
  r < Nat.pow 2 k ->
  start + len <= k ->
  exists accs,
    check_cta_ops (Nat.pow 2 k) (S k) r w w false
      (flat_map (red_stage_ops r) (seq start len)) = Some (w + len, accs) /\
    (forall x, In x accs ->
       sa_cta x = r /\
       w <= sa_phase x /\
       exists s,
         start <= s /\ s < start + len /\
         sa_phase x = w + (s - start) /\
         ((sa_is_write x = false /\ dsmem_offset (S k) (sa_addr x) = s) \/
          (sa_is_write x = true /\ sa_addr x = dsmem_addr (S k) r (S s)))).
Proof.
  intros k r w start len Hr Hbound. revert w start Hbound.
  induction len as [|len IH]; intros w start Hbound; cbn [seq flat_map app check_cta_ops].
  - exists []. rewrite Nat.eqb_refl, Nat.add_0_r. split; [reflexivity|intros x []].
  - unfold red_stage_ops at 1.
    destruct (Nat.eqb_spec (r mod Nat.pow 2 (S start)) 0) as [Hmod|Hnm];
      cbn [app check_cta_ops].
    + assert (Hpeer : r + Nat.pow 2 start < Nat.pow 2 k)
        by (eapply pow2_peer_in_bounds; [lia|exact Hr|exact Hmod]).
      rewrite Nat.eqb_refl.
      rewrite (proj2 (Nat.ltb_lt start (S k)) ltac:(lia)).
      rewrite (proj2 (Nat.ltb_lt _ _) Hpeer).
      rewrite (proj2 (Nat.ltb_lt (S start) (S k)) ltac:(lia)).
      cbn [andb check_cta_ops]. rewrite !Nat.eqb_refl.
      destruct (IH (S w) (S start) ltac:(lia)) as (accs & Hrec & Hinv).
      rewrite Hrec.
      eexists. split; [f_equal; f_equal; lia|].
      intros x [<-|[<-|[<-|Hx]]].
      * cbn. repeat split; [lia|].
        exists start. repeat split; try lia.
        left. split; [reflexivity|].
        destruct (dsmem_addr_decode (S k) r start ltac:(lia) ltac:(lia)) as [_ Hoff]; exact Hoff.
      * cbn. repeat split; [lia|].
        exists start. repeat split; try lia.
        left. split; [reflexivity|].
        destruct (dsmem_addr_decode (S k) (r + Nat.pow 2 start) start ltac:(lia) ltac:(lia)) as [_ Hoff]; exact Hoff.
      * cbn. repeat split; [lia|].
        exists start. repeat split; try lia; right; split; reflexivity.
      * destruct (Hinv x Hx) as (Hcta & Hw & s & Hs1 & Hs2 & Hph & Hkind).
        repeat split; try assumption; [lia|].
        exists s. repeat split; try lia; exact Hkind.
    + rewrite !Nat.eqb_refl.
      destruct (IH (S w) (S start) ltac:(lia)) as (accs & Hrec & Hinv).
      rewrite Hrec.
      eexists. split; [f_equal; f_equal; lia|].
      intros x Hx.
      destruct (Hinv x Hx) as (Hcta & Hw & s & Hs1 & Hs2 & Hph & Hkind).
      repeat split; try assumption; [lia|].
      exists s. repeat split; try lia; exact Hkind.
Qed.

Lemma check_red_cta_prog : forall k partial_val r,
  r < Nat.pow 2 k ->
  exists accs,
    check_cta_ops (Nat.pow 2 k) (S k) r 0 0 false (red_cta_prog k partial_val r) = Some (S k, accs) /\
    (forall x, In x accs ->
       sa_cta x = r /\
       ((sa_phase x = 0 /\ sa_addr x = dsmem_addr (S k) r 0 /\ sa_is_write x = true) \/
        (exists s, s < k /\ sa_phase x = S s /\
           ((sa_is_write x = false /\ dsmem_offset (S k) (sa_addr x) = s) \/
            (sa_is_write x = true /\ sa_addr x = dsmem_addr (S k) r (S s)))))).
Proof.
  intros k partial_val r Hr. unfold red_cta_prog.
  cbn [check_cta_ops Nat.eqb Nat.ltb Nat.leb andb].
  destruct (check_red_stages k r 1 0 k Hr ltac:(lia)) as (accs & Hrec & Hinv).
  rewrite Hrec.
  replace (1 + k) with (S k) by lia.
  eexists. split; [reflexivity|].
  intros x [<-|Hx]; [cbn; auto|].
  destruct (Hinv x Hx) as (Hcta & Hw & s & Hs1 & Hs2 & Hph & Hkind).
  split; [exact Hcta|]. right. exists s. repeat split; try lia; exact Hkind.
Qed.

Theorem cluster_reduction_protocol_ok : forall k partial_val,
  1 <= k <= 4 ->
  cluster_dsmem_protocol_ok (cluster_reduction_protocol k partial_val) = true.
Proof.
  intros k partial_val Hk.
  assert (HN_bound : 2 <= Nat.pow 2 k <= 16).
  { assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as [->|[->|[->| ->]]] by lia; cbn; lia. }
  unfold cluster_dsmem_protocol_ok, cluster_reduction_protocol, cp_N, cluster_size; cbn.
  rewrite !andb_true_iff.
  assert (HN1 : Nat.pow 2 k * 1 * 1 = Nat.pow 2 k) by lia. rewrite HN1.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec.
    unfold valid_hopper_cluster_dims, cluster_size; cbn; lia.
  - apply Nat.eqb_eq. rewrite length_map, length_seq. reflexivity.
  - unfold check_all_ctas.
    destruct (check_all_ctas_aux_intro (Nat.pow 2 k) (S k)
                (map (red_cta_prog k partial_val) (seq 0 (Nat.pow 2 k)))
                (seq 0 (Nat.pow 2 k)) (S k))
      as (all_accs & Haux & Hin_all).
    + destruct (Nat.pow 2 k); [lia|discriminate].
    + intros r Hr. apply in_seq in Hr.
      rewrite nth_indep with (d' := red_cta_prog k partial_val 0) by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth by lia. rewrite Nat.add_0_l.
      destruct (check_red_cta_prog k partial_val r ltac:(lia)) as (accs & Hchk & _).
      exists accs; exact Hchk.
    + rewrite Haux. apply no_same_phase_conflictsb_spec.
      intros a1 a2 H1 H2 Hne Hph Haddr.
      destruct (Hin_all a1 H1) as (r1 & ra1 & Hr1 & Hchk1 & Ha1).
      destruct (Hin_all a2 H2) as (r2 & ra2 & Hr2 & Hchk2 & Ha2).
      apply in_seq in Hr1, Hr2.
      rewrite nth_indep with (d' := red_cta_prog k partial_val 0) in Hchk1 by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth in Hchk1 by lia. rewrite Nat.add_0_l in Hchk1.
      rewrite nth_indep with (d' := red_cta_prog k partial_val 0) in Hchk2 by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth in Hchk2 by lia. rewrite Nat.add_0_l in Hchk2.
      destruct (check_red_cta_prog k partial_val r1 ltac:(lia)) as (ra1' & Hchk1' & Hspec1).
      destruct (check_red_cta_prog k partial_val r2 ltac:(lia)) as (ra2' & Hchk2' & Hspec2).
      rewrite Hchk1' in Hchk1. injection Hchk1 as <-.
      rewrite Hchk2' in Hchk2. injection Hchk2 as <-.
      destruct (Hspec1 a1 Ha1) as [Hc1 [Hbase1|(s1 & Hs1 & Hph1 & Hk1)]];
      destruct (Hspec2 a2 Ha2) as [Hc2 [Hbase2|(s2 & Hs2 & Hph2 & Hk2)]].
      * (* Both phase 0 writes to distinct CTAs' slot 0 *)
        destruct Hbase1 as (_ & Ha1_eq & _). destruct Hbase2 as (_ & Ha2_eq & _).
        exfalso.
        assert (Heq : dsmem_addr (S k) r1 0 = dsmem_addr (S k) r2 0) by congruence.
        apply (dsmem_addr_injective (S k) r1 0 r2 0 ltac:(lia) ltac:(lia) ltac:(lia)) in Heq as [Hr _].
        congruence.
      * destruct Hbase1 as [Hp1 _]. lia.
      * destruct Hbase2 as [Hp2 _]. lia.
      * (* Both in phase S s1 = S s2 *)
        assert (Hs : s1 = s2) by lia. subst s2.
        destruct Hk1 as [[Hw1 Hoff1]|[Hw1 Ha1_eq]];
        destruct Hk2 as [[Hw2 Hoff2]|[Hw2 Ha2_eq]].
        -- auto.
        -- exfalso.
           destruct (dsmem_addr_decode (S k) r2 (S s1) ltac:(lia) ltac:(lia)) as [_ Hoff2].
           rewrite <- Ha2_eq, <- Haddr in Hoff2. lia.
        -- exfalso.
           destruct (dsmem_addr_decode (S k) r1 (S s1) ltac:(lia) ltac:(lia)) as [_ Hoff1].
           rewrite <- Ha1_eq, Haddr in Hoff1. lia.
        -- exfalso.
           assert (Heq : dsmem_addr (S k) r1 (S s1) = dsmem_addr (S k) r2 (S s1)) by congruence.
           apply (dsmem_addr_injective (S k) r1 (S s1) r2 (S s1) ltac:(lia) ltac:(lia) ltac:(lia)) in Heq as [Hr _].
           congruence.
Qed.

Lemma op_phases_red_stages : forall r w start len op w' a',
  In (op, w', a') (op_phases_at w w (flat_map (red_stage_ops r) (seq start len))) ->
  (exists s,
     start <= s /\ s < start + len /\
     r mod Nat.pow 2 (S s) = 0 /\
     w' = w + (s - start) /\ a' = w + (s - start) /\
     op = DsmemLocalAddRemote (r + Nat.pow 2 s) s s (S s)) \/
  op = ClusterBarrierArrive \/ op = ClusterBarrierWait.
Proof.
  intros r w start len. revert w start.
  induction len as [|len IH]; intros w start op w' a' Hin; cbn in Hin; [contradiction|].
  unfold red_stage_ops in Hin at 1.
  destruct (Nat.eqb_spec (r mod Nat.pow 2 (S start)) 0) as [Hmod|Hnm]; cbn in Hin.
  - destruct Hin as [H1|[H2|[H3|Hrest]]].
    + injection H1 as <- <- <-. left. exists start. repeat split; try lia; auto.
    + injection H2 as <- _ _. right; left; reflexivity.
    + injection H3 as <- _ _. right; right; reflexivity.
    + destruct (IH (S w) (S start) op w' a' Hrest) as [(s & Hs1 & Hs2 & Hm & Hw' & Ha' & Hop)|Hbar].
      * left. exists s. repeat split; try lia; assumption.
      * right; exact Hbar.
  - destruct Hin as [H1|[H2|Hrest]].
    + injection H1 as <- _ _. right; left; reflexivity.
    + injection H2 as <- _ _. right; right; reflexivity.
    + destruct (IH (S w) (S start) op w' a' Hrest) as [(s & Hs1 & Hs2 & Hm & Hw' & Ha' & Hop)|Hbar].
      * left. exists s. repeat split; try lia; assumption.
      * right; exact Hbar.
Qed.

Lemma op_phases_red_stages_in : forall r w start len s,
  start <= s -> s < start + len ->
  r mod Nat.pow 2 (S s) = 0 ->
  In (DsmemLocalAddRemote (r + Nat.pow 2 s) s s (S s), w + (s - start), w + (s - start))
     (op_phases_at w w (flat_map (red_stage_ops r) (seq start len))).
Proof.
  intros r w start len. revert w start.
  induction len as [|len IH]; intros w start s H1 H2 Hmod; [lia|].
  cbn [seq flat_map].
  destruct (Nat.eq_dec s start) as [->|Hne].
  - assert (Hst : red_stage_ops r start =
      [DsmemLocalAddRemote (r + Nat.pow 2 start) start start (S start);
       ClusterBarrierArrive;
       ClusterBarrierWait]).
    { unfold red_stage_ops. rewrite Hmod, Nat.eqb_refl. reflexivity. }
    rewrite Hst. cbn [app op_phases_at In].
    replace (start - start) with 0 by lia. rewrite Nat.add_0_r.
    left; reflexivity.
  - specialize (IH (S w) (S start) s ltac:(lia) ltac:(lia) Hmod).
    replace (S w + (s - S start)) with (w + (s - start)) in IH by lia.
    destruct (r mod Nat.pow 2 (S start) =? 0) eqn:Hm.
    + assert (Hst : red_stage_ops r start =
        [DsmemLocalAddRemote (r + Nat.pow 2 start) start start (S start);
         ClusterBarrierArrive;
         ClusterBarrierWait]) by (unfold red_stage_ops; rewrite Hm; reflexivity).
      rewrite Hst. cbn [app op_phases_at In]. right; right; right; exact IH.
    + assert (Hst : red_stage_ops r start =
        [ClusterBarrierArrive; ClusterBarrierWait]) by (unfold red_stage_ops; rewrite Hm; reflexivity).
      rewrite Hst. cbn [app op_phases_at In]. right; right; exact IH.
Qed.

(** Main Theorem for Protocol 2 (Cluster-Wide Operational DSMEM Tree Reduction):
    For every [k in {1, 2, 3, 4}] ([N = 2^k in {2, 4, 8, 16}]) and per-CTA partial buffer
    function [partial_val]:
    - [cluster_dsmem_protocol_ok] accepts [cluster_reduction_protocol k partial_val];
    - Every reachable execution is deadlock-free and race-free;
    - In every completed interleaved execution:
      1. Every operational [DsmemLocalAddRemote peer s s (S s)] step by CTA [r] dynamically
         reads DSMEM inputs and computes [tree_sum partial_val (S s) r];
      2. CTA 0's final DSMEM slot [k] holds [list_sum (map partial_val (seq 0 (2^k)))],
         computed purely from the initial per-CTA payloads in DSMEM with zero oracle constants. *)
Theorem cluster_reduction_sound :
  forall k partial_val m0 tr st rem,
    1 <= k <= 4 ->
    prog_steps (cp_N (cluster_reduction_protocol k partial_val))
               (cp_smem_bytes (cluster_reduction_protocol k partial_val))
               (dsmem_init_state m0, rem_init (cluster_reduction_protocol k partial_val))
               tr (st, rem) ->
    cluster_dsmem_protocol_ok (cluster_reduction_protocol k partial_val) = true /\
    (protocol_done (Nat.pow 2 k) rem \/
     exists ev st' rem', prog_step (Nat.pow 2 k) (S k) (st, rem) ev (st', rem')) /\
    trace_race_free (S k) tr /\
    (protocol_done (Nat.pow 2 k) rem ->
     (forall ir er peer s v_obs,
        nth_error tr ir = Some er ->
        ev_op er = DsmemLocalAddRemote peer s s (S s) ->
        ev_obs_val er = Some v_obs ->
        v_obs = tree_sum partial_val (S s) (ev_cta er)) /\
     ds_mem st (dsmem_addr (S k) 0 k) = list_sum (map partial_val (seq 0 (Nat.pow 2 k)))).
Proof.
  intros k partial_val m0 tr st rem Hk Hsteps.
  set (N := Nat.pow 2 k).
  assert (Hok : cluster_dsmem_protocol_ok (cluster_reduction_protocol k partial_val) = true)
    by (apply cluster_reduction_protocol_ok; exact Hk).
  assert (HcpN : cp_N (cluster_reduction_protocol k partial_val) = N)
    by (unfold cp_N, cluster_reduction_protocol, cluster_size, N; cbn; lia).
  assert (HcpS : cp_smem_bytes (cluster_reduction_protocol k partial_val) = S k) by reflexivity.
  destruct (cluster_dsmem_protocol_sound _ _ _ _ _ Hok Hsteps)
    as (_ & _ & Hdf & Hrf & _).
  rewrite HcpN, HcpS in Hdf, Hsteps. rewrite HcpS in Hrf.
  assert (Hdsteps : dsmem_steps N (S k) (dsmem_init_state m0) tr st)
    by (eapply prog_steps_dsmem_steps; exact Hsteps).
  assert (Hcp_prog : forall q, q < N -> cp_prog (cluster_reduction_protocol k partial_val) q = red_cta_prog k partial_val q).
  { intros q Hq. unfold cp_prog, cluster_reduction_protocol; cbn.
    rewrite nth_indep with (d' := red_cta_prog k partial_val 0) by (rewrite length_map, length_seq; lia).
    rewrite map_nth, seq_nth by lia. reflexivity. }
  (* Characterize every write to (owner, slot) in tr *)
  assert (Hwrite_char : forall j ej owner slot,
    slot <= k ->
    nth_error tr j = Some ej ->
    In (dsmem_addr (S k) owner slot, AkWrite) (op_accesses (S k) (ev_cta ej) (ev_op ej)) ->
    ev_cta ej = owner /\
    ev_wait_phase ej = slot /\
    ev_arr_phase ej = slot /\
    match slot with
    | 0 => ev_op ej = DsmemLocalStore 0 (partial_val owner)
    | S s => s < k /\ owner mod Nat.pow 2 (S s) = 0 /\
             ev_op ej = DsmemLocalAddRemote (owner + Nat.pow 2 s) s s (S s)
    end).
  { intros j ej owner slot Hslot Hj Hacc.
    assert (Hin_tr : In ej tr) by (eapply nth_error_In; exact Hj).
    assert (Hcta_lt : ev_cta ej < N).
    { destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hj) as (_ & _ & s1 & s2 & _ & _ & _ & Hst & _).
      destruct (dsmem_step_ev_phases _ _ _ _ _ Hst); auto. }
    pose proof (prog_steps_event_in_phases (cluster_reduction_protocol k partial_val) m0 tr st rem ej) as Hph.
    rewrite HcpN, HcpS in Hph. specialize (Hph Hsteps Hin_tr).
    rewrite Hcp_prog in Hph by exact Hcta_lt.
    unfold red_cta_prog in Hph; cbn in Hph.
    destruct Hph as [H1|[H2|[H3|Hrest]]].
    - injection H1 as Hop Hw Ha.
      rewrite <- Hop in Hacc; cbn in Hacc. destruct Hacc as [Hacc|[]]. injection Hacc as Haddr.
      apply (dsmem_addr_injective (S k) (ev_cta ej) 0 owner slot ltac:(lia) ltac:(lia) ltac:(lia)) in Haddr as [Heq1 Heq2].
      subst owner slot. repeat split; auto.
    - injection H2 as Hop _ _. rewrite <- Hop in Hacc; exfalso; exact Hacc.
    - injection H3 as Hop _ _. rewrite <- Hop in Hacc; exfalso; exact Hacc.
    - destruct (op_phases_red_stages (ev_cta ej) 1 0 k _ _ _ Hrest)
        as [(s & _ & Hs & Hmod & Hw' & Ha' & Hop)|[Hop|Hop]];
        rewrite Hop in Hacc; cbn in Hacc; try (exfalso; exact Hacc).
      destruct Hacc as [Hbad|[Hbad|[Hacc|[]]]]; try discriminate.
      injection Hacc as Haddr.
      apply (dsmem_addr_injective (S k) (ev_cta ej) (S s) owner slot ltac:(lia) ltac:(lia) ltac:(lia)) in Haddr as [Heq1 Heq2].
      subst owner slot.
      replace (1 + (s - 0)) with (S s) in Hw', Ha' by lia.
      repeat split; auto. }
  (* Helper: no CTA writes the same slot twice in its program *)
  assert (Hwrite_unique : forall j1 j2 e1 e2 owner slot,
    slot <= k ->
    nth_error tr j1 = Some e1 ->
    nth_error tr j2 = Some e2 ->
    In (dsmem_addr (S k) owner slot, AkWrite) (op_accesses (S k) (ev_cta e1) (ev_op e1)) ->
    In (dsmem_addr (S k) owner slot, AkWrite) (op_accesses (S k) (ev_cta e2) (ev_op e2)) ->
    j1 = j2).
  { intros j1 j2 e1 e2 owner slot Hslot Hj1 Hj2 Ha1 Ha2.
    destruct (Hwrite_char j1 e1 owner slot Hslot Hj1 Ha1) as (Hc1 & _ & _ & Hop1).
    destruct (Hwrite_char j2 e2 owner slot Hslot Hj2 Ha2) as (Hc2 & _ & _ & Hop2).
    assert (Howner_lt : owner < N).
    { destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hj1) as (_ & _ & s1 & s2 & _ & _ & _ & Hst & _).
      destruct (dsmem_step_ev_phases _ _ _ _ _ Hst); lia. }
    assert (Hno_dup_op : forall op l1 l2,
      (op = DsmemLocalStore 0 (partial_val owner) \/
       exists s, op = DsmemLocalAddRemote (owner + Nat.pow 2 s) s s (S s)) ->
      red_cta_prog k partial_val owner = l1 ++ op :: l2 ->
      ~ In op l2).
    { intros op l1 l2 Hop_shape Heq.
      assert (Hstages_nodup : forall start len,
        (match op with
         | DsmemLocalStore _ _ => True
         | DsmemLocalAddRemote _ s _ _ => s < start
         | _ => False
         end ->
         ~ In op (flat_map (red_stage_ops owner) (seq start len))) /\
        (forall u1 u2,
           flat_map (red_stage_ops owner) (seq start len) = u1 ++ op :: u2 ->
           ~ In op u2)).
      { intros start len. revert start.
        induction len as [|len IH]; intros start; cbn.
        - split; [intros _ []|intros u1 u2 E; destruct u1; discriminate].
        - destruct (IH (S start)) as [Hnot Huniq].
          split.
          + intros Hcond Hin.
            unfold red_stage_ops in Hin at 1.
            destruct (owner mod Nat.pow 2 (S start) =? 0); cbn in Hin.
            * destruct Hin as [E|[E|[E|Hrest]]]; try discriminate.
              -- subst op. destruct Hop_shape as [Hbad|(s & Hs)]; [discriminate|].
                 injection Hs as _ Es _ _. lia.
              -- subst op. destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- subst op. destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- apply Hnot; [destruct op; try exact I; try lia; exact Hcond | exact Hrest].
            * destruct Hin as [E|[E|Hrest]]; try discriminate.
              -- subst op. destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- subst op. destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- apply Hnot; [destruct op; try exact I; try lia; exact Hcond | exact Hrest].
          + intros u1 u2 E.
            unfold red_stage_ops in E at 1.
            destruct (owner mod Nat.pow 2 (S start) =? 0); cbn in E.
            * destruct u1 as [|x1 [|x2 [|x3 u1']]]; cbn in E.
              -- injection E as Eop <-.
                 intros [Hbad|[Hbad|Hin]].
                 ++ rewrite <- Eop in Hbad; discriminate.
                 ++ rewrite <- Eop in Hbad; discriminate.
                 ++ apply Hnot; [rewrite <- Eop; lia | exact Hin].
              -- injection E as _ Eop _. rewrite <- Eop in Hop_shape.
                 destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- injection E as _ _ Eop _. rewrite <- Eop in Hop_shape.
                 destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- injection E as _ _ _ Htail. eapply Huniq; exact Htail.
            * destruct u1 as [|x1 [|x2 u1']]; cbn in E.
              -- injection E as Eop _. rewrite <- Eop in Hop_shape.
                 destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- injection E as _ Eop _. rewrite <- Eop in Hop_shape.
                 destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
              -- injection E as _ _ Htail. eapply Huniq; exact Htail. }
      unfold red_cta_prog in Heq.
      destruct (Hstages_nodup 0 k) as [Hnot Huniq].
      destruct l1 as [|x1 [|x2 [|x3 l1']]]; cbn in Heq.
      - injection Heq as Eop <-.
        intros [Hbad|[Hbad|Hin]]; [rewrite <- Eop in Hbad; discriminate|rewrite <- Eop in Hbad; discriminate|].
        apply Hnot; [rewrite <- Eop; exact I | exact Hin].
      - injection Heq as _ Eop _. rewrite <- Eop in Hop_shape.
        destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
      - injection Heq as _ _ Eop _. rewrite <- Eop in Hop_shape.
        destruct Hop_shape as [Hbad|(s & Hs)]; discriminate.
      - injection Heq as _ _ _ Htail. eapply Huniq; exact Htail. }
    assert (Heq_op : ev_op e1 = ev_op e2 /\
      (ev_op e1 = DsmemLocalStore 0 (partial_val owner) \/
       exists s, ev_op e1 = DsmemLocalAddRemote (owner + Nat.pow 2 s) s s (S s))).
    { destruct slot as [|s]; [split; [congruence|left; exact Hop1]|].
      destruct Hop1 as (_ & _ & Hop1). destruct Hop2 as (_ & _ & Hop2).
      split; [congruence|right; exists s; exact Hop1]. }
    destruct Heq_op as [Heq_op Hshape].
    destruct (Nat.eq_dec j1 j2) as [Heq|Hne]; [exact Heq|].
    exfalso.
    assert (Hlt_case : forall a b ea eb,
      a < b -> nth_error tr a = Some ea -> nth_error tr b = Some eb ->
      ev_cta ea = owner -> ev_cta eb = owner ->
      ev_op ea = ev_op e1 -> ev_op eb = ev_op e1 -> False).
    { intros a b ea eb Hab Ha Hb Hca Hcb Hopa Hopb.
      pose proof (prog_steps_cta_proj N (S k) (dsmem_init_state m0)
                    (rem_init (cluster_reduction_protocol k partial_val)) tr st rem owner Hsteps) as Hproj.
      unfold rem_init in Hproj. rewrite Hcp_prog in Hproj by exact Howner_lt.
      destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Ha) as (tr1 & tr2 & _ & _ & Htr & Hlen1 & _ & _ & _).
      rewrite Htr in Hb. rewrite nth_error_app2 in Hb by lia.
      replace (b - length tr1) with (S (b - S a)) in Hb by lia.
      cbn [nth_error] in Hb.
      assert (Hin_eb : In eb tr2) by (eapply nth_error_In; exact Hb).
      assert (Hct_app : forall x y, cta_trace owner (x ++ y) = cta_trace owner x ++ cta_trace owner y).
      { induction x as [|u us IHx]; intros y; cbn; [reflexivity|].
        destruct (ev_cta u =? owner); cbn; [f_equal|]; apply IHx. }
      rewrite Htr, Hct_app in Hproj. cbn [cta_trace] in Hproj.
      rewrite Hca, Nat.eqb_refl in Hproj.
      rewrite map_app in Hproj. cbn [map] in Hproj.
      rewrite Hopa, <- app_assoc in Hproj.
      eapply Hno_dup_op; [exact Hshape|exact Hproj|].
      apply in_or_app. left. apply in_map_iff.
      exists eb. split; [exact Hopb|apply cta_trace_In; auto]. }
    apply Nat.lt_gt_cases in Hne as [Hlt|Hgt];
      [eapply Hlt_case with (a := j1) (b := j2) | eapply Hlt_case with (a := j2) (b := j1)];
      eauto. }
  (* Operational frame helper: if a unique write at index iw sets addr to v,
     then at ANY later step index ir > iw (and in final state st), ds_mem holds v. *)
  assert (Hval_after_unique_write : forall owner slot iw ew v,
    slot <= k ->
    nth_error tr iw = Some ew ->
    In (dsmem_addr (S k) owner slot, AkWrite) (op_accesses (S k) (ev_cta ew) (ev_op ew)) ->
    (forall tr1 tr2 sw1 sw2,
       tr = tr1 ++ ew :: tr2 -> length tr1 = iw ->
       dsmem_steps N (S k) (dsmem_init_state m0) tr1 sw1 ->
       dsmem_step N (S k) sw1 ew sw2 ->
       dsmem_steps N (S k) sw2 tr2 st ->
       ds_mem sw2 (dsmem_addr (S k) owner slot) = v) ->
    ds_mem st (dsmem_addr (S k) owner slot) = v /\
    (forall ir er tr1' tr2' sr1 sr2,
       iw < ir ->
       tr = tr1' ++ er :: tr2' -> length tr1' = ir ->
       dsmem_steps N (S k) (dsmem_init_state m0) tr1' sr1 ->
       dsmem_step N (S k) sr1 er sr2 ->
       dsmem_steps N (S k) sr2 tr2' st ->
       ds_mem sr1 (dsmem_addr (S k) owner slot) = v)).
  { intros owner slot iw ew v Hslot Hiw Haccw Hpost.
    destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hiw)
      as (tr1 & tr2 & sw1 & sw2 & Htr & Hlen1 & Hs1 & Hstepw & Hs2).
    assert (Hmemw : ds_mem sw2 (dsmem_addr (S k) owner slot) = v)
      by (eapply Hpost; eauto).
    split.
    - rewrite <- Hmemw. eapply dsmem_steps_mem_frame; [exact Hs2|].
      intros ej Hin Hacc.
      apply In_nth_error in Hin as (idx & Hidx).
      assert (Hj : nth_error tr (S iw + idx) = Some ej).
      { rewrite Htr, nth_error_app2 by lia.
        replace (S iw + idx - length tr1) with (S idx) by lia. exact Hidx. }
      pose proof (Hwrite_unique (S iw + idx) iw ej ew owner slot Hslot Hj Hiw Hacc Haccw). lia.
    - intros ir er tr1' tr2' sr1 sr2 Hlt Htr' Hlen1' Hs1' Hstepr Hs2'.
      assert (Hir : nth_error tr ir = Some er).
      { rewrite Htr', nth_error_app2 by lia. rewrite Hlen1', Nat.sub_diag. reflexivity. }
      assert (Hir2 : nth_error tr2 (ir - S iw) = Some er).
      { rewrite Htr in Hir. rewrite nth_error_app2 in Hir by lia.
        replace (ir - length tr1) with (S (ir - S iw)) in Hir by lia. exact Hir. }
      destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hs2 Hir2)
        as (tr_mid & tr_tail & sr1_b & sr2_b & Htr2 & Hlen_mid & Hsmid & Hstepr_b & _).
      assert (Hprefix_eq : tr1' = tr1 ++ ew :: tr_mid).
      { assert (Heq_tr : tr1' ++ er :: tr2' = (tr1 ++ ew :: tr_mid) ++ er :: tr_tail).
        { rewrite <- Htr', Htr, Htr2, <- app_assoc. reflexivity. }
        assert (Hlen_eq : length tr1' = length (tr1 ++ ew :: tr_mid)).
        { rewrite length_app; cbn; lia. }
        assert (H1 : firstn (length tr1') (tr1' ++ er :: tr2') = tr1')
          by (rewrite firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity).
        assert (H2 : firstn (length (tr1 ++ ew :: tr_mid)) ((tr1 ++ ew :: tr_mid) ++ er :: tr_tail) = tr1 ++ ew :: tr_mid)
          by (rewrite firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity).
        rewrite <- Hlen_eq, <- Heq_tr, H1 in H2. exact H2. }
      assert (Hsteps_det : forall s0 l s_a s_b,
        dsmem_steps N (S k) s0 l s_a -> dsmem_steps N (S k) s0 l s_b -> s_a = s_b).
      { clear. intros s0 l. revert s0.
        induction l as [|e l IH]; intros s0 s_a s_b Ha Hb.
        - inversion Ha; inversion Hb; subst; reflexivity.
        - inversion Ha as [|? ? sa1 ? ? Hsa1 Hla]; subst.
          inversion Hb as [|? ? sb1 ? ? Hsb1 Hlb]; subst.
          assert (Hstep_eq : sa1 = sb1).
          { inversion Hsa1; inversion Hsb1; subst; try discriminate; try reflexivity;
            repeat match goal with
            | H : mk_dsmem_event _ _ _ _ _ = mk_dsmem_event _ _ _ _ _ |- _ =>
                injection H; intros; subst
            | H : DsmemLocalStore _ _ = DsmemLocalStore _ _ |- _ =>
                injection H; intros; subst
            | H : DsmemRemoteStore _ _ _ = DsmemRemoteStore _ _ _ |- _ =>
                injection H; intros; subst
            | H : DsmemLocalAddRemote _ _ _ _ = DsmemLocalAddRemote _ _ _ _ |- _ =>
                injection H; intros; subst
            | H : DsmemRemoteMbarArrive _ _ = DsmemRemoteMbarArrive _ _ |- _ =>
                injection H; intros; subst
            end; try reflexivity; try discriminate. }
          subst sb1. eapply IH; eauto. }
      assert (Hreach_b : dsmem_steps N (S k) (dsmem_init_state m0) (tr1 ++ ew :: tr_mid) sr1_b).
      { eapply dsmem_steps_app; [exact Hs1 | econstructor; [exact Hstepw | exact Hsmid]]. }
      rewrite Hprefix_eq in Hs1'.
      assert (Hsr_eq : sr1 = sr1_b) by (eapply Hsteps_det; eauto).
      subst sr1_b.
      rewrite <- Hmemw. eapply dsmem_steps_mem_frame; [exact Hsmid|].
      intros ej Hin Hacc.
      apply In_nth_error in Hin as (idx & Hidx).
      assert (Hidx_lt : idx < length tr_mid) by (apply nth_error_Some; congruence).
      assert (Hj : nth_error tr (S iw + idx) = Some ej).
      { rewrite Htr, Htr2, nth_error_app2 by lia.
        replace (S iw + idx - length tr1) with (S idx) by lia.
        cbn [nth_error]. rewrite nth_error_app1 by exact Hidx_lt. exact Hidx. }
      pose proof (Hwrite_unique (S iw + idx) iw ej ew owner slot Hslot Hj Hiw Hacc Haccw). lia. }
  split; [exact Hok|].
  split; [exact Hdf|].
  split; [exact Hrf|].
  intros Hdone.
  (* Inductive operational correctness across all reduction stages slot = 0 .. k *)
  assert (Hslot_operational : forall slot,
    slot <= k ->
    forall owner, owner < N -> owner mod Nat.pow 2 slot = 0 ->
      exists iw ew,
        nth_error tr iw = Some ew /\
        ev_cta ew = owner /\
        ev_wait_phase ew = slot /\
        ev_arr_phase ew = slot /\
        In (dsmem_addr (S k) owner slot, AkWrite) (op_accesses (S k) (ev_cta ew) (ev_op ew)) /\
        (match slot with
         | 0 => True
         | S s => ev_obs_val ew = Some (tree_sum partial_val (S s) owner)
         end) /\
        ds_mem st (dsmem_addr (S k) owner slot) = tree_sum partial_val slot owner /\
        (forall ir er tr1' tr2' sr1 sr2,
           iw < ir ->
           tr = tr1' ++ er :: tr2' -> length tr1' = ir ->
           dsmem_steps N (S k) (dsmem_init_state m0) tr1' sr1 ->
           dsmem_step N (S k) sr1 er sr2 ->
           dsmem_steps N (S k) sr2 tr2' st ->
           ds_mem sr1 (dsmem_addr (S k) owner slot) = tree_sum partial_val slot owner)).
  { intros slot. induction slot as [|s IH]; intros Hslot owner Hown Hmod.
    - (* Base case slot = 0: initial local store of partial_val owner *)
      pose proof (prog_steps_complete_events (cluster_reduction_protocol k partial_val) m0 tr st rem owner) as Hcomp.
      rewrite HcpN, HcpS in Hcomp.
      destruct (Hcomp Hsteps (Hdone owner Hown)) as [Hocc _].
      rewrite Hcp_prog in Hocc by exact Hown.
      destruct (Hocc (DsmemLocalStore 0 (partial_val owner)) 0 0 (or_introl eq_refl))
        as (iw & ew & Hiw & Hctaw & Hopw & Hww & Haw).
      assert (Haccw : In (dsmem_addr (S k) owner 0, AkWrite) (op_accesses (S k) (ev_cta ew) (ev_op ew)))
        by (rewrite Hctaw, Hopw; left; reflexivity).
      destruct (Hval_after_unique_write owner 0 iw ew (partial_val owner) ltac:(lia) Hiw Haccw)
        as [Hfin Hmid].
      + intros tr1 tr2 sw1 sw2 _ _ _ Hstepw _.
        eapply dsmem_step_write_effect; [exact Hstepw|exact Haccw|rewrite Hopw; reflexivity].
      + exists iw, ew. repeat split; try assumption; exact I.
    - (* Inductive step slot = S s: operational DsmemLocalAddRemote combines DSMEM slots *)
      destruct (pow2_peer_aligned s owner Hmod) as [Hmod1 Hmod2].
      assert (Hpeer_lt : owner + Nat.pow 2 s < N)
        by (eapply pow2_peer_in_bounds; [lia|exact Hown|exact Hmod]).
      destruct (IH ltac:(lia) owner Hown Hmod1)
        as (iw1 & ew1 & Hiw1 & _ & _ & Haw1 & _ & _ & _ & Hval1).
      destruct (IH ltac:(lia) (owner + Nat.pow 2 s) Hpeer_lt Hmod2)
        as (iw2 & ew2 & Hiw2 & _ & _ & Haw2 & _ & _ & _ & Hval2).
      pose proof (prog_steps_complete_events (cluster_reduction_protocol k partial_val) m0 tr st rem owner) as Hcomp.
      rewrite HcpN, HcpS in Hcomp.
      destruct (Hcomp Hsteps (Hdone owner Hown)) as [Hocc _].
      rewrite Hcp_prog in Hocc by exact Hown.
      assert (Hin_add : In (DsmemLocalAddRemote (owner + Nat.pow 2 s) s s (S s), S s, S s)
                           (op_phases_at 0 0 (red_cta_prog k partial_val owner))).
      { unfold red_cta_prog; cbn. right; right; right.
        pose proof (op_phases_red_stages_in owner 1 0 k s ltac:(lia) ltac:(lia) Hmod) as Hst.
        replace (1 + (s - 0)) with (S s) in Hst by lia. exact Hst. }
      destruct (Hocc _ _ _ Hin_add) as (iw & ew & Hiw & Hctaw & Hopw & Hww & Haw).
      assert (Haccw : In (dsmem_addr (S k) owner (S s), AkWrite) (op_accesses (S k) (ev_cta ew) (ev_op ew)))
        by (rewrite Hctaw, Hopw; right; right; left; reflexivity).
      assert (Hlt1 : iw1 < iw).
      { eapply dsmem_steps_hb_order; [apply phase_invariant_init|exact Hdsteps|exact Hiw1|exact Hiw|lia]. }
      assert (Hlt2 : iw2 < iw).
      { eapply dsmem_steps_hb_order; [apply phase_invariant_init|exact Hdsteps|exact Hiw2|exact Hiw|lia]. }
      assert (Hobs_and_post :
        ev_obs_val ew = Some (tree_sum partial_val (S s) owner) /\
        (forall tr1 tr2 sw1 sw2,
           tr = tr1 ++ ew :: tr2 -> length tr1 = iw ->
           dsmem_steps N (S k) (dsmem_init_state m0) tr1 sw1 ->
           dsmem_step N (S k) sw1 ew sw2 ->
           dsmem_steps N (S k) sw2 tr2 st ->
           ds_mem sw2 (dsmem_addr (S k) owner (S s)) = tree_sum partial_val (S s) owner)).
      { split.
        - destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hiw)
            as (tr1 & tr2 & sw1 & sw2 & Htr & Hlen1 & Hs1 & Hstepw & Hs2).
          pose proof (Hval1 iw ew tr1 tr2 sw1 sw2 Hlt1 Htr Hlen1 Hs1 Hstepw Hs2) as Hv1.
          pose proof (Hval2 iw ew tr1 tr2 sw1 sw2 Hlt2 Htr Hlen1 Hs1 Hstepw Hs2) as Hv2.
          destruct (dsmem_step_add_remote_effect _ _ _ _ _ _ _ _ _ Hstepw Hopw) as [Hobs _].
          rewrite Hctaw, Hv1, Hv2 in Hobs. exact Hobs.
        - intros tr1 tr2 sw1 sw2 Htr Hlen1 Hs1 Hstepw Hs2.
          pose proof (Hval1 iw ew tr1 tr2 sw1 sw2 Hlt1 Htr Hlen1 Hs1 Hstepw Hs2) as Hv1.
          pose proof (Hval2 iw ew tr1 tr2 sw1 sw2 Hlt2 Htr Hlen1 Hs1 Hstepw Hs2) as Hv2.
          destruct (dsmem_step_add_remote_effect _ _ _ _ _ _ _ _ _ Hstepw Hopw) as [_ Hmem].
          rewrite Hctaw, Hv1, Hv2 in Hmem. exact Hmem. }
      destruct Hobs_and_post as [Hobs Hpost].
      destruct (Hval_after_unique_write owner (S s) iw ew (tree_sum partial_val (S s) owner) ltac:(lia) Hiw Haccw Hpost)
        as [Hfin Hmid].
      exists iw, ew. repeat split; assumption. }
  split.
  - (* 1. Every operational DsmemLocalAddRemote computes the exact tree_sum from DSMEM *)
    intros ir er peer s v_obs Hir Hopr Hvr.
    assert (Haccr : In (dsmem_addr (S k) (ev_cta er) (S s), AkWrite) (op_accesses (S k) (ev_cta er) (ev_op er)))
      by (rewrite Hopr; right; right; left; reflexivity).
    assert (Hcta_lt : ev_cta er < N /\ S s <= k).
    { destruct (dsmem_steps_nth_split _ _ _ _ _ _ _ Hdsteps Hir) as (_ & _ & s1 & s2 & _ & _ & _ & Hst & _).
      inversion Hst; subst; cbn in Hopr; try discriminate.
      injection Hopr as -> -> -> ->. cbn; lia. }
    destruct Hcta_lt as [Hcta_lt Hss_le].
    destruct (Hwrite_char ir er (ev_cta er) (S s) Hss_le Hir Haccr)
      as (_ & _ & _ & (_ & Hmod & _)).
    destruct (Hslot_operational (S s) Hss_le (ev_cta er) Hcta_lt Hmod)
      as (iw & ew & Hiw & _ & _ & _ & Haccw & Hobs & _).
    assert (Heq : ir = iw) by (eapply Hwrite_unique; eauto).
    subst iw. rewrite Hir in Hiw. injection Hiw as <-. congruence.
  - (* 2. Final DSMEM value at CTA 0, slot k equals full cluster sum *)
    unfold N. rewrite <- tree_sum_eq_list_sum.
    assert (H0_lt : 0 < N) by (unfold N; pose proof (pow2_pos k); lia).
    destruct (Hslot_operational k ltac:(lia) 0 H0_lt (Nat.Div0.mod_0_l _))
      as (_ & _ & _ & _ & _ & _ & _ & _ & Hfin & _).
    exact Hfin.
Qed.

(** * 8. Concrete Checked Instantiations for [N in {2, 4, 8, 16}] *)

Lemma ring_and_reduction_checked_2_4_8_16 :
  cluster_dsmem_protocol_ok (ring_exchange_protocol 2 (fun r => 10 + r)) = true /\
  cluster_dsmem_protocol_ok (ring_exchange_protocol 4 (fun r => 10 + r)) = true /\
  cluster_dsmem_protocol_ok (ring_exchange_protocol 8 (fun r => 10 + r)) = true /\
  cluster_dsmem_protocol_ok (ring_exchange_protocol 16 (fun r => 10 + r)) = true /\
  cluster_dsmem_protocol_ok (cluster_reduction_protocol 1 (fun r => S r)) = true /\
  cluster_dsmem_protocol_ok (cluster_reduction_protocol 2 (fun r => S r)) = true /\
  cluster_dsmem_protocol_ok (cluster_reduction_protocol 3 (fun r => S r)) = true /\
  cluster_dsmem_protocol_ok (cluster_reduction_protocol 4 (fun r => S r)) = true.
Proof.
  repeat split;
    try (apply ring_exchange_protocol_ok; lia);
    try (apply cluster_reduction_protocol_ok; lia).
Qed.
