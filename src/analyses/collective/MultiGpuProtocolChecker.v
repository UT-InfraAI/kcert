(** * Multi-GPU Sync-Point Protocol Checker & Universal Soundness (Layer 1 — 0 TCB)

    Layer 1 ([Kcert.Analyses.collective]) derived theory over minimal Layer 0:
    - [Kcert.Spec.machine.CollectiveSyncModel] (coarse sync-point machine + [CLocalPhase] + [CRemoteWrite])
    - [Kcert.Spec.target.PtxMultiGpuPremises] (narrow profile-split [P_M1] / [P_M2])
    - [Kcert.Spec.machine.ScopedAcquireRelease]

    Proves (zero custom axioms, zero [Admitted]):
    1. Framed [CLocalPhase] local-write algebra ([apply_local_writes_*]).
    2. Decidable static protocol checker ([mgpu_protocol_ok rank P]) validating
       [ScopeSys], strict [CAsyncDrain] proxy discipline, per-channel [CGpuSettle],
       strictly monotonic epochs (anti-ABA), acyclic sync-DAG ranks, cross-GPU
       pull DRF-RA ([CRemoteCopy]/[CRemoteAdd]), cross-GPU push DRF-RA
       ([CRemoteWrite]: peer non-touch before acquire + WAW push disjointness),
       cross-GPU mixed push+pull DRF-RA across all [W >= 3] peers, and
       collective exit bracketing.
    3. Universal soundness for ANY accepted protocol:
       - [mgpu_protocol_fault_free]
       - [mgpu_protocol_drf_ra]
       - [mgpu_protocol_push_drf_ra]
       - [mgpu_protocol_mixed_push_pull_drf_ra]
       - [mgpu_protocol_cross_gpu_conflict_ordered]
       - [mgpu_protocol_deadlock_free] & constructive [mgpu_protocol_terminates]
       - **Real Bridge Theorem:** [mgpu_protocol_ok_implies_semantic_ok]
         discharging [protocol_semantic_ok P] for [P_M1].
    4. Shared list-sum and checker-stepping helpers for concrete collective modules.
    5. Twelve executable negative controls ([forall rank, mgpu_protocol_ok rank ... = false]),
       covering all original 9 hazards plus push peer-touch, push WAW, and
       [W >= 3] mixed push+pull races. *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Memory & Framed [CLocalPhase] Algebra *)

Lemma mem_upd_eq : forall m a v, mem_upd m a v a = v.
Proof. intros. unfold mem_upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma mem_upd_neq : forall m a b v, b <> a -> mem_upd m a v b = m b.
Proof. intros m a b v H. unfold mem_upd. destruct (Nat.eqb_spec b a); [congruence | reflexivity]. Qed.

Lemma apply_local_writes_other_gpu : forall S g out ws m g' off',
  Forall (fun o => o < S) ws ->
  off' < S -> g' <> g ->
  apply_local_writes S g out ws m (sym_addr S g' off') = m (sym_addr S g' off').
Proof.
  intros S g out ws. induction ws as [|o r IH]; intros m g' off' Hwf Hoff' Hneq; cbn; [reflexivity |].
  inversion Hwf as [|? ? Ho Hr]; subst.
  rewrite IH by assumption. apply mem_upd_neq. intro Heq.
  apply sym_addr_injective in Heq; [destruct Heq; congruence | exact Hoff' | exact Ho].
Qed.

Lemma apply_local_writes_notin : forall S g out ws m off',
  Forall (fun o => o < S) ws ->
  off' < S -> ~ In off' ws ->
  apply_local_writes S g out ws m (sym_addr S g off') = m (sym_addr S g off').
Proof.
  intros S g out ws. induction ws as [|o r IH]; intros m off' Hwf Hoff' Hnin; cbn; [reflexivity |].
  inversion Hwf as [|? ? Ho Hr]; subst.
  rewrite IH; [| exact Hr | exact Hoff' | intro Hin; apply Hnin; right; exact Hin].
  apply mem_upd_neq. intro Heq.
  apply sym_addr_injective in Heq; [destruct Heq as [_ Heq]; apply Hnin; left; congruence | exact Hoff' | exact Ho].
Qed.

Lemma apply_local_writes_in_nodup : forall S g out ws m off,
  Forall (fun o => o < S) ws ->
  NoDup ws ->
  In off ws ->
  apply_local_writes S g out ws m (sym_addr S g off) = out off.
Proof.
  intros S g out ws. induction ws as [|o r IH]; intros m off Hwf Hnd Hin; [inversion Hin |].
  inversion Hwf as [|? ? Ho Hr]; subst.
  inversion Hnd as [|? ? Hnin Hndr]; subst.
  cbn [apply_local_writes].
  destruct Hin as [-> | Hin].
  - rewrite apply_local_writes_notin by assumption. apply mem_upd_eq.
  - apply IH; assumption.
Qed.

Lemma NoDup_seq : forall start len, NoDup (seq start len).
Proof.
  intros start len. revert start. induction len as [|len IH]; intro start; cbn; constructor.
  - intro Hin. apply in_seq in Hin. lia.
  - apply IH.
Qed.

(** ** 2. Interleaved Program Helpers & Decidable Static Protocol Checker *)

Definition scope_cross_gpu_validb (sc : sync_scope) : bool :=
  match sc with ScopeSys => true | _ => false end.

Lemma cprog_steps_app : forall W S c0 tr1 c1 tr2 c2,
  cprog_steps W S c0 tr1 c1 ->
  cprog_steps W S c1 tr2 c2 ->
  cprog_steps W S c0 (tr1 ++ tr2) c2.
Proof.
  intros W S c0 tr1 c1 tr2 c2 H1 H2.
  induction H1; cbn; [exact H2 | eapply CPStepsCons; eauto].
Qed.

Lemma cprog_steps_inv : forall W S (Inv : coarse_state -> (nat -> list coarse_op) -> Prop)
    st0 rem0 tr st1 rem1,
  Inv st0 rem0 ->
  (forall st rem g op st' rem', Inv st rem -> cprog_step W S (st, rem) (g, op) (st', rem') -> Inv st' rem') ->
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  Inv st1 rem1.
Proof.
  intros W S Inv st0 rem0 tr st1 rem1 H0 Hstep Hsteps.
  remember (st0, rem0) as c0 eqn:Ec0.
  remember (st1, rem1) as c1 eqn:Ec1.
  revert st0 rem0 st1 rem1 Ec0 Ec1 H0.
  induction Hsteps as [c | c0 [g op] c_mid rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 Ec0 Ec1 H0.
  - subst. inversion Ec1; subst. exact H0.
  - destruct c_mid as [stm remm]. subst c0.
    eapply IH; [reflexivity | exact Ec1 | eapply Hstep; eassumption].
Qed.

(** Per-GPU checker state:
    - [gcs_dirty_async]: true if an async write occurred since last [CAsyncDrain].
      Synchronous [CLocalPhase _ _ _ false] requires [gcs_dirty_async = false].
    - [gcs_settled_ch]: per-channel settlement map; writes clear all channels,
      [CGpuSettle _ ch ep] settles channel [ch], and [CSysRelease sc ch ep] requires [ch] settled.
    - [gcs_ep]: monotonic last-released epoch per channel (anti-ABA).
    - [gcs_rank]: static sync-DAG topological rank along GPU [g].
    - [gcs_acq]: statically guaranteed acquired epoch per [(peer, ch)].
    - [gcs_exited]: whether [CExit] has executed. *)
Record gpu_check_state : Type := mk_gpu_check_state {
  gcs_dirty_async : bool;
  gcs_settled_ch : nat -> bool;
  gcs_ep : nat -> nat;
  gcs_rank : nat;
  gcs_acq : nat -> nat -> nat;
  gcs_exited : bool;
}.

Definition gcs_init : gpu_check_state :=
  mk_gpu_check_state false (fun _ => true) (fun _ => 0) 0 (fun _ _ => 0) false.

(** Check whether a peer's program releases [(ch, ep')] with [ep <= ep'] at a rank [<= r]. *)
Fixpoint has_release_ge_le_rank (rank : nat -> nat -> nat -> nat) (peer ch ep r : nat)
    (ops : list coarse_op) : bool :=
  match ops with
  | [] => false
  | CSysRelease sc ch' ep' :: rest =>
      if scope_cross_gpu_validb sc && (ch' =? ch) && (ep <=? ep') && (rank peer ch' ep' <=? r)
      then true
      else has_release_ge_le_rank rank peer ch ep r rest
  | _ :: rest => has_release_ge_le_rank rank peer ch ep r rest
  end.

Fixpoint has_acquire_before_exit (g ch ep : nat) (ops : list coarse_op) : bool :=
  match ops with
  | [] => false
  | CExit :: _ => false
  | CSysAcquire sc peer ch' ep' :: rest =>
      if scope_cross_gpu_validb sc && (peer =? g) && (ch' =? ch) && (ep <=? ep')
      then true
      else has_acquire_before_exit g ch ep rest
  | _ :: rest => has_acquire_before_exit g ch ep rest
  end.

Fixpoint suffix_releases (ops : list coarse_op) : list (nat * nat) :=
  match ops with
  | [] => []
  | CSysRelease sc ch ep :: rest =>
      if scope_cross_gpu_validb sc then (ch, ep) :: suffix_releases rest else suffix_releases rest
  | _ :: rest => suffix_releases rest
  end.

(** Cross-GPU Pull DRF-RA check:
    For a remote read of [(peer, peer_off)] by GPU [g] whose statically acquired epochs
    from [peer] are [acq_peer : nat -> nat], verify that EVERY op in [peer_ops] writing
    [peer_off] is ordered BEFORE [g]'s read via an already-acquired [ScopeSys] release
    (i.e. there exists [(ch, ep)] in the peer's suffix AFTER that write with [ep <= acq_peer ch]). *)
Fixpoint peer_writes_ordered_before (peer_off : nat) (acq_peer : nat -> nat)
    (peer_ops : list coarse_op) : bool :=
  match peer_ops with
  | [] => true
  | op :: rest =>
      let ok_here :=
        if op_writes_off peer_off op then
          existsb (fun '(ch, ep) => ep <=? acq_peer ch) (suffix_releases rest)
        else true in
      ok_here && peer_writes_ordered_before peer_off acq_peer rest
  end.

(** Cross-GPU Push DRF-RA check:
    For a remote write (push) to [(peer, dst_off)] by GPU [g] whose already-acquired
    epochs from [peer] are [acq_peer] and whose already-released epochs are [sig_g],
    verify that EVERY op in [peer_ops] touching [dst_off] either:
    1. precedes a [ScopeSys] release on [peer] already acquired by [g] ([ep <= acq_peer ch]), OR
    2. comes AFTER a [CSysAcquire ScopeSys g ch ep] with [sig_g ch < ep] (a future release from [g]). *)
Fixpoint peer_no_touch_before_g_rel (g off : nat) (acq_peer sig_g : nat -> nat)
    (peer_ops : list coarse_op) : bool :=
  match peer_ops with
  | [] => true
  | CSysAcquire sc p ch ep :: rest =>
      if scope_cross_gpu_validb sc && (p =? g) && (sig_g ch <? ep) then true
      else peer_no_touch_before_g_rel g off acq_peer sig_g rest
  | op :: rest =>
      let ok_here :=
        if op_touches_local_off off op then
          existsb (fun '(ch, ep) => ep <=? acq_peer ch) (suffix_releases rest)
        else true in
      ok_here && peer_no_touch_before_g_rel g off acq_peer sig_g rest
  end.

(** Cross-GPU Mixed Push+Pull DRF-RA check (pull side):
    For a remote read of [(peer, peer_off)] by GPU [g], verify that EVERY
    [CRemoteWrite peer _ peer_off] in any other GPU [q]'s program precedes a
    [ScopeSys] release on [q] already acquired by [g] ([ep <= acq_q ch]). *)
Fixpoint peer_push_writes_ordered_before (peer off : nat) (acq_q : nat -> nat)
    (q_ops : list coarse_op) : bool :=
  match q_ops with
  | [] => true
  | op :: rest =>
      let ok_here :=
        if op_remote_writes_target peer off op then
          existsb (fun '(ch, ep) => ep <=? acq_q ch) (suffix_releases rest)
        else true in
      ok_here && peer_push_writes_ordered_before peer off acq_q rest
  end.

(** Cross-GPU Mixed Push+Pull DRF-RA check (push side):
    For a remote write (push) to [(peer, dst_off)] by GPU [g], verify that
    EVERY remote read of [(peer, dst_off)] in any other GPU [q]'s program either:
    1. precedes a [ScopeSys] release on [q] already acquired by [g], OR
    2. comes AFTER a [CSysAcquire ScopeSys g ch ep] with [sig_g ch < ep]. *)
Fixpoint peer_no_remote_read_before_g_rel (g peer off : nat) (acq_q sig_g : nat -> nat)
    (q_ops : list coarse_op) : bool :=
  match q_ops with
  | [] => true
  | CSysAcquire sc p ch ep :: rest =>
      if scope_cross_gpu_validb sc && (p =? g) && (sig_g ch <? ep) then true
      else peer_no_remote_read_before_g_rel g peer off acq_q sig_g rest
  | op :: rest =>
      let ok_here :=
        if op_remote_reads_target peer off op then
          existsb (fun '(ch, ep) => ep <=? acq_q ch) (suffix_releases rest)
        else true in
      ok_here && peer_no_remote_read_before_g_rel g peer off acq_q sig_g rest
  end.

(** Combined single-pass per-GPU validator checking bounds, [ScopeSys], strict
    [CAsyncDrain] proxy discipline (including on sync local phases), per-channel
    [CGpuSettle], monotonic epochs, acyclic sync-DAG ranks, cross-GPU pull & push
    DRF-RA, and collective exit bracketing. Never inspects opaque [stage] functions! *)
Fixpoint check_gpu_ops (P : mgpu_protocol) (rank : nat -> nat -> nat -> nat) (g : nat)
    (st : gpu_check_state) (ops : list coarse_op) : option gpu_check_state :=
  let W := mp_world_size P in
  let S := mp_buf_slots P in
  let C := mp_num_channels P in
  match ops with
  | [] => if gcs_exited st && negb (gcs_dirty_async st) then Some st else None
  | op :: rest =>
      if gcs_exited st then None
      else match op with
      | CLocalPhase reads writes _ is_async =>
          let proxy_ok := if is_async then true else negb (gcs_dirty_async st) in
          if forallb (fun o => o <? S) reads &&
             forallb (fun o => o <? S) writes && proxy_ok then
            check_gpu_ops P rank g
              (mk_gpu_check_state (orb (gcs_dirty_async st) is_async) (fun _ => false)
                                  (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              rest
          else None
      | CAsyncDrain =>
          check_gpu_ops P rank g
            (mk_gpu_check_state false (gcs_settled_ch st) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
            rest
      | CGpuSettle _ ch ep =>
          if (ch <? C) && (0 <? ep) && negb (gcs_dirty_async st) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (bool_upd1 (gcs_settled_ch st) ch true)
                                  (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              rest
          else None
      | CSysRelease sc ch ep =>
          if scope_cross_gpu_validb sc && (ch <? C) &&
             gcs_settled_ch st ch && negb (gcs_dirty_async st) &&
             (gcs_ep st ch <? ep) && (gcs_rank st <=? rank g ch ep) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (gcs_settled_ch st) (nat_upd1 (gcs_ep st) ch ep)
                                  (rank g ch ep) (gcs_acq st) false)
              rest
          else None
      | CSysAcquire sc peer ch ep =>
          if scope_cross_gpu_validb sc && (peer <? W) && (ch <? C) && (0 <? ep) &&
             has_release_ge_le_rank rank peer ch ep (rank peer ch ep) (mp_prog P peer) then
            check_gpu_ops P rank g
              (mk_gpu_check_state (gcs_dirty_async st) (gcs_settled_ch st) (gcs_ep st)
                                  (Nat.max (gcs_rank st) (Datatypes.S (rank peer ch ep)))
                                  (nat_upd2 (gcs_acq st) peer ch (Nat.max (gcs_acq st peer ch) ep))
                                  false)
              rest
          else None
      | CRemoteCopy peer peer_off dst_off =>
          if (peer <? W) && (peer_off <? S) && (dst_off <? S) && negb (gcs_dirty_async st) &&
             (if peer =? g then true
              else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
             forallb (fun q =>
               if q =? g then true
               else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
               (seq 0 W) &&
             existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer))
                     (suffix_releases rest) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              rest
          else None
      | CRemoteAdd peer peer_off local_off dst_off =>
          if (peer <? W) && (peer_off <? S) && (local_off <? S) && (dst_off <? S) &&
             negb (gcs_dirty_async st) &&
             (if peer =? g then true
              else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
             forallb (fun q =>
               if q =? g then true
               else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
               (seq 0 W) &&
             existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer))
                     (suffix_releases rest) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              rest
          else None
      | CRemoteWrite peer local_off dst_off =>
          if (peer <? W) && (local_off <? S) && (dst_off <? S) && negb (gcs_dirty_async st) &&
             (if peer =? g then true
              else peer_no_touch_before_g_rel g dst_off (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) &&
                   forallb (fun q =>
                     if q =? g then true
                     else forallb (fun op => negb (op_remote_writes_target peer dst_off op))
                                  (mp_prog P q))
                     (seq 0 W)) &&
             forallb (fun q =>
               if q =? g then true
               else peer_no_remote_read_before_g_rel g peer dst_off (gcs_acq st q) (gcs_ep st) (mp_prog P q))
               (seq 0 W) &&
             existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer))
                     (suffix_releases rest) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              rest
          else None
      | CExit =>
          if negb (gcs_dirty_async st) then
            check_gpu_ops P rank g
              (mk_gpu_check_state false (gcs_settled_ch st) (gcs_ep st) (gcs_rank st) (gcs_acq st) true)
              rest
          else None
      end
  end.

Definition mgpu_protocol_ok (rank : nat -> nat -> nat -> nat) (P : mgpu_protocol) : bool :=
  let W := mp_world_size P in
  let S := mp_buf_slots P in
  let C := mp_num_channels P in
  (1 <=? W) && (1 <=? S) && (1 <=? C) && (length (mp_progs P) =? W) &&
  forallb (fun g =>
    match check_gpu_ops P rank g gcs_init (mp_prog P g) with
    | Some _ => true
    | None => false
    end) (seq 0 W).

(** ** 3. General Soundness Theorems for ANY Accepted Protocol:
          Fault-Freedom, Pull & Push DRF-RA, Deadlock-Freedom, Termination & Semantic Bridge *)

Lemma check_gpu_ops_monotonic_releases : forall P rank g st ops st_end,
  check_gpu_ops P rank g st ops = Some st_end ->
  forall ch ep, In (ch, ep) (suffix_releases ops) ->
    gcs_ep st ch < ep /\ gcs_rank st <= rank g ch ep.
Proof.
  intros P rank g st ops. revert st.
  induction ops as [|op rest IH]; intros st st_end Hchk ch ep Hin; [inversion Hin |].
  cbn [check_gpu_ops] in Hchk.
  destruct (gcs_exited st) eqn:Hex; [discriminate |].
  destruct op.
  - destruct (forallb (fun o => o <? mp_buf_slots P) reads &&
              forallb (fun o => o <? mp_buf_slots P) writes &&
              (if is_async then true else negb (gcs_dirty_async st))); [| discriminate].
    apply (IH _ _ Hchk ch ep Hin).
  - apply (IH _ _ Hchk ch ep Hin).
  - destruct ((ch0 <? mp_num_channels P) && (0 <? ep0) && negb (gcs_dirty_async st)); [| discriminate].
    apply (IH _ _ Hchk ch ep Hin).
  - destruct (scope_cross_gpu_validb sc && (ch0 <? mp_num_channels P) && gcs_settled_ch st ch0 &&
              negb (gcs_dirty_async st) && (gcs_ep st ch0 <? ep0) && (gcs_rank st <=? rank g ch0 ep0)) eqn:Hok;
      [| discriminate].
    repeat rewrite Bool.andb_true_iff in Hok.
    destruct Hok as [[[[[Hsc _] _] _] Hlt] Hrk].
    apply Nat.ltb_lt in Hlt. apply Nat.leb_le in Hrk.
    cbn [suffix_releases] in Hin. rewrite Hsc in Hin.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. split; assumption.
    + specialize (IH _ _ Hchk ch ep Hin) as [Hlt' Hrk']. cbn in Hlt', Hrk'. unfold nat_upd1 in Hlt'.
      split; [destruct (Nat.eqb_spec ch ch0); subst; lia | lia].
  - destruct (scope_cross_gpu_validb sc && (peer <? mp_world_size P) && (ch0 <? mp_num_channels P) &&
              (0 <? ep0) && has_release_ge_le_rank rank peer ch0 ep0 (rank peer ch0 ep0) (mp_prog P peer));
      [| discriminate].
    specialize (IH _ _ Hchk ch ep Hin) as [Hlt' Hrk']. cbn in Hlt', Hrk'. split; [exact Hlt' | lia].
  - destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
              negb (gcs_dirty_async st) &&
              (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
              forallb (fun q =>
                if q =? g then true
                else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch0, ep0) => has_acquire_before_exit g ch0 ep0 (mp_prog P peer)) (suffix_releases rest));
      [| discriminate].
    apply (IH _ _ Hchk ch ep Hin).
  - destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (local_off <? mp_buf_slots P) &&
              (dst_off <? mp_buf_slots P) && negb (gcs_dirty_async st) &&
              (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
              forallb (fun q =>
                if q =? g then true
                else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch0, ep0) => has_acquire_before_exit g ch0 ep0 (mp_prog P peer)) (suffix_releases rest));
      [| discriminate].
    apply (IH _ _ Hchk ch ep Hin).
  - destruct ((peer <? mp_world_size P) && (local_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
              negb (gcs_dirty_async st) &&
              (if peer =? g then true
               else peer_no_touch_before_g_rel g dst_off (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) &&
                    forallb (fun q =>
                      if q =? g then true
                      else forallb (fun op => negb (op_remote_writes_target peer dst_off op))
                                   (mp_prog P q))
                      (seq 0 (mp_world_size P))) &&
              forallb (fun q =>
                if q =? g then true
                else peer_no_remote_read_before_g_rel g peer dst_off (gcs_acq st q) (gcs_ep st) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch0, ep0) => has_acquire_before_exit g ch0 ep0 (mp_prog P peer)) (suffix_releases rest));
      [| discriminate].
    apply (IH _ _ Hchk ch ep Hin).
  - destruct (negb (gcs_dirty_async st)); [| discriminate].
    destruct rest as [|op2 rest2]; [inversion Hin | discriminate].
Qed.

Lemma check_gpu_ops_head_info : forall P rank g st op rest st_end,
  check_gpu_ops P rank g st (op :: rest) = Some st_end ->
  exists st', check_gpu_ops P rank g st' rest = Some st_end /\
    gcs_exited st = false /\
    gcs_exited st' = (match op with CExit => true | _ => false end) /\
    (match op with
     | CLocalPhase reads writes _ _ =>
         Forall (fun o => o < mp_buf_slots P) reads /\
         Forall (fun o => o < mp_buf_slots P) writes /\
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     | CAsyncDrain | CGpuSettle _ _ _ | CExit =>
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     | CSysRelease sc ch ep =>
         scope_cross_gpu_validb sc = true /\ gcs_ep st ch < ep /\ gcs_rank st <= rank g ch ep /\
         (forall ch', gcs_ep st' ch' = if ch' =? ch then ep else gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     | CSysAcquire sc peer ch ep =>
         scope_cross_gpu_validb sc = true /\ peer < mp_world_size P /\
         has_release_ge_le_rank rank peer ch ep (rank peer ch ep) (mp_prog P peer) = true /\
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = if (p =? peer) && (c =? ch) then Nat.max (gcs_acq st peer ch) ep else gcs_acq st p c)
     | CRemoteCopy peer peer_off dst_off =>
         peer < mp_world_size P /\ peer_off < mp_buf_slots P /\ dst_off < mp_buf_slots P /\
         (peer <> g -> peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer) = true) /\
         (forall q, q < mp_world_size P -> q <> g ->
            peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q) = true) /\
         existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest) = true /\
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     | CRemoteAdd peer peer_off local_off dst_off =>
         peer < mp_world_size P /\ peer_off < mp_buf_slots P /\ local_off < mp_buf_slots P /\ dst_off < mp_buf_slots P /\
         (peer <> g -> peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer) = true) /\
         (forall q, q < mp_world_size P -> q <> g ->
            peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q) = true) /\
         existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest) = true /\
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     | CRemoteWrite peer local_off dst_off =>
         peer < mp_world_size P /\ local_off < mp_buf_slots P /\ dst_off < mp_buf_slots P /\
         (peer <> g ->
            peer_no_touch_before_g_rel g dst_off (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) = true /\
            forallb (fun q =>
              if q =? g then true
              else forallb (fun op0 => negb (op_remote_writes_target peer dst_off op0))
                           (mp_prog P q))
              (seq 0 (mp_world_size P)) = true) /\
         (forall q, q < mp_world_size P -> q <> g ->
            peer_no_remote_read_before_g_rel g peer dst_off (gcs_acq st q) (gcs_ep st) (mp_prog P q) = true) /\
         existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest) = true /\
         (forall ch', gcs_ep st' ch' = gcs_ep st ch') /\
         (forall p c, gcs_acq st' p c = gcs_acq st p c)
     end).
Proof.
  intros P rank g st op rest st_end Hchk.
  cbn [check_gpu_ops] in Hchk.
  destruct (gcs_exited st) eqn:Hex; [discriminate |].
  destruct op.
  - destruct (forallb (fun o => o <? mp_buf_slots P) reads &&
              forallb (fun o => o <? mp_buf_slots P) writes &&
              (if is_async then true else negb (gcs_dirty_async st))) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[Hr Hw] _].
    assert (Hrf : Forall (fun o => o < mp_buf_slots P) reads)
      by (apply Forall_forall; intros o Hin; apply Nat.ltb_lt; exact (proj1 (forallb_forall _ _) Hr o Hin)).
    assert (Hwf : Forall (fun o => o < mp_buf_slots P) writes)
      by (apply Forall_forall; intros o Hin; apply Nat.ltb_lt; exact (proj1 (forallb_forall _ _) Hw o Hin)).
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hrf; try exact Hwf; try reflexivity; intros; reflexivity].
  - eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try reflexivity; intros; reflexivity].
  - destruct ((ch <? mp_num_channels P) && (0 <? ep) && negb (gcs_dirty_async st)); [| discriminate].
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try reflexivity; intros; reflexivity].
  - destruct (scope_cross_gpu_validb sc && (ch <? mp_num_channels P) && gcs_settled_ch st ch &&
              negb (gcs_dirty_async st) && (gcs_ep st ch <? ep) && (gcs_rank st <=? rank g ch ep)) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[[Hsc _] _] _] Hlt] Hrk].
    apply Nat.ltb_lt in Hlt. apply Nat.leb_le in Hrk.
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hsc; try exact Hlt; try exact Hrk;
      try reflexivity; intros; reflexivity].
  - destruct (scope_cross_gpu_validb sc && (peer <? mp_world_size P) && (ch <? mp_num_channels P) &&
              (0 <? ep) && has_release_ge_le_rank rank peer ch ep (rank peer ch ep) (mp_prog P peer)) eqn:Ho; [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[Hsc Hp] _] _] Hhr].
    apply Nat.ltb_lt in Hp.
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hsc; try exact Hp; try exact Hhr;
      try reflexivity; intros; reflexivity].
  - destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
              negb (gcs_dirty_async st) &&
              (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
              forallb (fun q =>
                if q =? g then true
                else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
      [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[[[Hp Hpo] Hdo] _] Hdrf] Hmix] Hbr].
    apply Nat.ltb_lt in Hp, Hpo, Hdo.
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hp; try exact Hpo; try exact Hdo;
      try exact Hbr; try reflexivity; try (intros; reflexivity)].
    + intro Hneq. destruct (Nat.eqb_spec peer g); [congruence | exact Hdrf].
    + intros q Hq Hqg.
      assert (Hin : In q (seq 0 (mp_world_size P))) by (apply in_seq; lia).
      pose proof (proj1 (forallb_forall _ _) Hmix q Hin) as Hfq. cbn beta in Hfq.
      destruct (Nat.eqb_spec q g); [congruence | exact Hfq].
  - destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (local_off <? mp_buf_slots P) &&
              (dst_off <? mp_buf_slots P) && negb (gcs_dirty_async st) &&
              (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
              forallb (fun q =>
                if q =? g then true
                else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
      [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[[[[Hp Hpo] Hlo] Hdo] _] Hdrf] Hmix] Hbr].
    apply Nat.ltb_lt in Hp, Hpo, Hlo, Hdo.
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hp; try exact Hpo; try exact Hlo; try exact Hdo;
      try exact Hbr; try reflexivity; try (intros; reflexivity)].
    + intro Hneq. destruct (Nat.eqb_spec peer g); [congruence | exact Hdrf].
    + intros q Hq Hqg.
      assert (Hin : In q (seq 0 (mp_world_size P))) by (apply in_seq; lia).
      pose proof (proj1 (forallb_forall _ _) Hmix q Hin) as Hfq. cbn beta in Hfq.
      destruct (Nat.eqb_spec q g); [congruence | exact Hfq].
  - destruct ((peer <? mp_world_size P) && (local_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
              negb (gcs_dirty_async st) &&
              (if peer =? g then true
               else peer_no_touch_before_g_rel g dst_off (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) &&
                    forallb (fun q =>
                      if q =? g then true
                      else forallb (fun op0 => negb (op_remote_writes_target peer dst_off op0))
                                   (mp_prog P q))
                      (seq 0 (mp_world_size P))) &&
              forallb (fun q =>
                if q =? g then true
                else peer_no_remote_read_before_g_rel g peer dst_off (gcs_acq st q) (gcs_ep st) (mp_prog P q))
                (seq 0 (mp_world_size P)) &&
              existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
      [| discriminate].
    repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[[[Hp Hlo] Hdo] _] Hpush] Hmix] Hbr].
    apply Nat.ltb_lt in Hp, Hlo, Hdo.
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try exact Hp; try exact Hlo; try exact Hdo;
      try exact Hbr; try reflexivity; try (intros; reflexivity)].
    + intro Hneq. destruct (Nat.eqb_spec peer g); [congruence | apply Bool.andb_true_iff in Hpush; exact Hpush].
    + intros q Hq Hqg.
      assert (Hin : In q (seq 0 (mp_world_size P))) by (apply in_seq; lia).
      pose proof (proj1 (forallb_forall _ _) Hmix q Hin) as Hfq. cbn beta in Hfq.
      destruct (Nat.eqb_spec q g); [congruence | exact Hfq].
  - destruct (negb (gcs_dirty_async st)); [| discriminate].
    eexists. split; [exact Hchk | repeat match goal with |- _ /\ _ => split end;
      try exact Hex; try reflexivity; intros; reflexivity].
Qed.

Lemma has_release_ge_le_rank_in_suffix : forall rank peer ch ep r ops,
  has_release_ge_le_rank rank peer ch ep r ops = true ->
  exists ep', ep <= ep' /\ rank peer ch ep' <= r /\ In (ch, ep') (suffix_releases ops).
Proof.
  intros rank peer ch ep r ops. induction ops as [|op rest IH]; intros H; [discriminate |].
  destruct op; cbn in H;
    try (apply IH in H as [ep' [Ha [Hb Hc]]]; exists ep'; cbn [suffix_releases]; auto).
  destruct (scope_cross_gpu_validb sc) eqn:Hsc; cbn in H;
    [| apply IH in H as [ep' [Ha [Hb Hc]]]; exists ep'; cbn [suffix_releases]; rewrite Hsc; auto].
  destruct (Nat.eqb_spec ch0 ch); destruct (Nat.leb_spec ep ep0); destruct (Nat.leb_spec (rank peer ch0 ep0) r);
    cbn in H; subst.
  1: exists ep0; split; [lia | split; [lia | cbn [suffix_releases]; rewrite Hsc; cbn [In]; left; reflexivity]].
  all: apply IH in H as [ep' [Ha [Hb Hc]]]; exists ep'; split; [exact Ha | split; [exact Hb | cbn [suffix_releases]; rewrite Hsc; cbn [In]; right; exact Hc]].
Qed.

Lemma scope_valid_is_sys : forall sc, scope_cross_gpu_validb sc = true -> sc = ScopeSys.
Proof. intros []; cbn; intros; try discriminate; reflexivity. Qed.

(** Master inductive invariant for ANY protocol accepted by [mgpu_protocol_ok rank P = true].
    Establishes simultaneously across ALL reachable interleaved states:
    1. Fault-freedom ([cs_fault st = false]),
    2. Suffix validity + live [cs_sig], [cs_acq], [cs_exited], [cs_sig_scope = ScopeSys],
       and prefix-acquire soundness ([In (CSysAcquire ScopeSys p ch ep) pre -> ep <= cs_acq st g p ch]),
    3. Exit-bracketing invariant,
    4. Suffix relation ([exists pre, mp_prog P g = pre ++ rem g]) for pull/push DRF-RA and deadlock-freedom! *)
Definition master_inv (rank : nat -> nat -> nat -> nat) (P : mgpu_protocol)
    (st : coarse_state) (rem : nat -> list coarse_op) : Prop :=
  cs_fault st = false /\
  (forall g, g < mp_world_size P ->
     exists gcs gcs_end pre,
       mp_prog P g = pre ++ rem g /\
       check_gpu_ops P rank g gcs (rem g) = Some gcs_end /\
       (forall ch, gcs_ep gcs ch = cs_sig st g ch) /\
       (forall ch, 0 < cs_sig st g ch -> cs_sig_scope st g ch = ScopeSys) /\
       (forall p ch, gcs_acq gcs p ch = cs_acq st g p ch) /\
       (forall p ch, cs_acq st g p ch <= cs_sig st p ch) /\
       (forall p ch ep, In (CSysAcquire ScopeSys p ch ep) pre -> ep <= cs_acq st g p ch) /\
       gcs_exited gcs = cs_exited st g) /\
  (forall g peer ch ep, g < mp_world_size P -> peer < mp_world_size P ->
     has_acquire_before_exit g ch ep (mp_prog P peer) = true ->
     (cs_exited st peer = false /\ has_acquire_before_exit g ch ep (rem peer) = true) \/
     ep <= cs_sig st g ch) /\
  (forall g ch ep r, g < mp_world_size P ->
     has_release_ge_le_rank rank g ch ep r (mp_prog P g) = true ->
     has_release_ge_le_rank rank g ch ep r (rem g) = true \/ ep <= cs_sig st g ch).

Lemma master_inv_init : forall rank P m0,
  mgpu_protocol_ok rank P = true ->
  master_inv rank P (coarse_init m0) (rem_init P).
Proof.
  intros rank P m0 Hok.
  unfold mgpu_protocol_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[[_ _] _] _] Hall].
  pose proof (proj1 (forallb_forall _ _) Hall) as Hall'; clear Hall.
  unfold master_inv. split; [reflexivity | split; [| split]].
  - intros g Hg.
    assert (Hin : In g (seq 0 (mp_world_size P))) by (apply in_seq; lia).
    specialize (Hall' g Hin). cbn beta in Hall'.
    destruct (check_gpu_ops P rank g gcs_init (mp_prog P g)) as [gend|] eqn:E; [| discriminate].
    exists gcs_init, gend, [].
    repeat split; try exact E; try reflexivity; cbn; intros; try lia; try contradiction; reflexivity.
  - intros g peer ch ep Hg Hp Ha. left. split; [reflexivity | exact Ha].
  - intros g ch ep r Hg Hr. left. exact Hr.
Qed.

Lemma master_inv_step : forall rank P st rem g op st' rem',
  master_inv rank P st rem ->
  cprog_step (mp_world_size P) (mp_buf_slots P) (st, rem) (g, op) (st', rem') ->
  master_inv rank P st' rem'.
Proof.
  intros rank P st rem g op st' rem' [Hflt [Hgcs [Hha Hhr]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg_lt Hrem_g Hcstep]; subst.
  destruct (Hgcs g Hg_lt) as [gcs0 [gend0 [pre0 [Hpre0 [Hchk0 [Hep0 [Hsc0 [Hacq0 [Hacle0 [Hpreacq0 Hex0]]]]]]]]]].
  rewrite Hrem_g in Hchk0.
  destruct (check_gpu_ops_head_info P rank g gcs0 op rest gend0 Hchk0) as [gcs1 [Hchk1 [Hex0' [Hex1 Hop]]]].
  assert (Hpeer_not_exited : forall peer, peer < mp_world_size P ->
    existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest) = true ->
    cs_exited st peer = false).
  { intros peer Hp Hexb.
    apply existsb_exists in Hexb as [[ch ep] [Hin Ha]].
    destruct (Hha g peer ch ep Hg_lt Hp Ha) as [[Hne _] | Hle]; [exact Hne |].
    destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hchk1 ch ep Hin) as [Hlt _].
    destruct op;
      try (destruct Hop as [_ [_ [H1 _]]]; rewrite H1, Hep0 in Hlt; lia);
      try (destruct Hop as [H1 _]; rewrite H1, Hep0 in Hlt; lia);
      try (destruct Hop as [_ [Hlt0 [_ [Hupd _]]]]; rewrite Hupd in Hlt;
           destruct (Nat.eqb_spec ch ch0); subst; [rewrite Hep0 in Hlt0; lia | rewrite Hep0 in Hlt; lia]);
      try (destruct Hop as [_ [_ [_ [H1 _]]]]; rewrite H1, Hep0 in Hlt; lia);
      try (destruct Hop as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1, Hep0 in Hlt; lia);
      try (destruct Hop as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1, Hep0 in Hlt; lia). }
  assert (Hhr_noop : forall (Hne_rel : forall sc ch ep, op <> CSysRelease sc ch ep),
    forall g0 ch0 ep0 r0, g0 < mp_world_size P ->
      has_release_ge_le_rank rank g0 ch0 ep0 r0 (mp_prog P g0) = true ->
      has_release_ge_le_rank rank g0 ch0 ep0 r0 (rem_upd rem g rest g0) = true \/ ep0 <= cs_sig st g0 ch0).
  { intros Hne_rel g0 ch0 ep0 r0 Hg0 Hr.
    destruct (Hhr g0 ch0 ep0 r0 Hg0 Hr) as [Hrem | Hle]; [| right; exact Hle].
    left. unfold rem_upd. destruct (Nat.eqb_spec g0 g) as [-> | _]; [| exact Hrem].
    rewrite Hrem_g in Hrem. destruct op; try exact Hrem. exfalso; eapply Hne_rel; reflexivity. }
  assert (Hha_noop : forall (Hother : op <> CExit /\ forall sc peer ch ep, op <> CSysAcquire sc peer ch ep),
    forall g0 p0 ch0 ep0, g0 < mp_world_size P -> p0 < mp_world_size P ->
      has_acquire_before_exit g0 ch0 ep0 (mp_prog P p0) = true ->
      (cs_exited st p0 = false /\ has_acquire_before_exit g0 ch0 ep0 (rem_upd rem g rest p0) = true) \/
      ep0 <= cs_sig st g0 ch0).
  { intros [Hne_ex Hne_acq] g0 p0 ch0 ep0 Hg0 Hp0 Ha.
    destruct (Hha g0 p0 ch0 ep0 Hg0 Hp0 Ha) as [[Hne Hrem] | Hle]; [| right; exact Hle].
    left. split; [exact Hne |]. unfold rem_upd. destruct (Nat.eqb_spec p0 g) as [-> | _]; [| exact Hrem].
    rewrite Hrem_g in Hrem. destruct op; try exact Hrem; [exfalso; eapply Hne_acq; reflexivity | contradiction]. }
  assert (Hgcs_noop : forall
      (Hne_acq : forall p ch ep, op <> CSysAcquire ScopeSys p ch ep)
      (Hsame_ep : forall ch', gcs_ep gcs1 ch' = gcs_ep gcs0 ch')
      (Hsame_acq : forall p c, gcs_acq gcs1 p c = gcs_acq gcs0 p c)
      (Hsame_ex : cs_exited st g = false -> gcs_exited gcs1 = cs_exited st g),
    cs_exited st g = false ->
    forall g0, g0 < mp_world_size P ->
      exists gcs gcs_end pre,
        mp_prog P g0 = pre ++ rem_upd rem g rest g0 /\
        check_gpu_ops P rank g0 gcs (rem_upd rem g rest g0) = Some gcs_end /\
        (forall ch, gcs_ep gcs ch = cs_sig st g0 ch) /\
        (forall ch, 0 < cs_sig st g0 ch -> cs_sig_scope st g0 ch = ScopeSys) /\
        (forall p ch, gcs_acq gcs p ch = cs_acq st g0 p ch) /\
        (forall p ch, cs_acq st g0 p ch <= cs_sig st p ch) /\
        (forall p ch ep, In (CSysAcquire ScopeSys p ch ep) pre -> ep <= cs_acq st g0 p ch) /\
        gcs_exited gcs = cs_exited st g0).
  { intros Hne_acq Hsep Hsaq Hsex Hng g0 Hg0. unfold rem_upd.
    destruct (Nat.eqb_spec g0 g) as [-> | _]; [| apply Hgcs; exact Hg0].
    exists gcs1, gend0, (pre0 ++ [op]).
    repeat split; try exact Hchk1; try exact Hsc0; try exact Hacle0.
    - rewrite <- app_assoc. cbn [app]. rewrite <- Hrem_g. exact Hpre0.
    - intro ch. rewrite Hsep. apply Hep0.
    - intros p ch. rewrite Hsaq. apply Hacq0.
    - intros p ch ep Hin. apply in_app_or in Hin as [Hin | [Heq | []]].
      + apply Hpreacq0; exact Hin.
      + exfalso. eapply Hne_acq; exact Heq.
    - apply Hsex; exact Hng. }
  inversion Hcstep; subst; unfold master_inv.
  - (* CLocalPhase *)
    destruct Hop as [_ [_ [Hsep Hsaq]]].
    split; [exact Hflt | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption] |
            split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CAsyncDrain *)
    destruct Hop as [Hsep Hsaq].
    split; [exact Hflt | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption] |
            split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CGpuSettle *)
    destruct Hop as [Hsep Hsaq].
    split; [exact Hflt | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption] |
            split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CSysRelease *)
    destruct Hop as [Hsc [Hlt0 [_ [Hsep Hsaq]]]].
    assert (Hsc_eq : sc = ScopeSys) by (apply scope_valid_is_sys; exact Hsc). subst sc.
    split; [exact Hflt | split; [| split]].
    + intros g0 Hg0. unfold rem_upd. destruct (Nat.eqb_spec g0 g) as [-> | Hneq].
      * exists gcs1, gend0, (pre0 ++ [CSysRelease ScopeSys ch ep]).
        repeat split; try exact Hchk1.
        -- rewrite <- app_assoc. cbn [app]. rewrite <- Hrem_g. exact Hpre0.
        -- intro ch'. cbn [cs_sig]. rewrite Hsep. unfold nat_upd2. rewrite Nat.eqb_refl; cbn [andb].
           destruct (Nat.eqb_spec ch' ch) as [-> | _]; [rewrite Hep0 in Hlt0; lia | apply Hep0].
        -- intros ch' Hpos. cbn [cs_sig cs_sig_scope] in *. unfold nat_upd2, scope_upd2 in *.
           rewrite Nat.eqb_refl in *; cbn [andb] in *.
           destruct (Nat.eqb_spec ch' ch); [reflexivity | apply Hsc0; exact Hpos].
        -- intros p ch'. rewrite Hsaq. apply Hacq0.
        -- intros p ch'. cbn [cs_sig cs_acq]. unfold nat_upd2.
           pose proof (Hacle0 p ch'). destruct (Nat.eqb_spec p g); destruct (Nat.eqb_spec ch' ch); subst; cbn [andb]; lia.
        -- intros p ch' ep' Hin. apply in_app_or in Hin as [Hin | [Heq | []]]; [apply Hpreacq0; exact Hin | discriminate].
        -- rewrite Hex1. symmetry; assumption.
      * destruct (Hgcs g0 Hg0) as [gc [ge [pr [Hpr [Hc [He [Hs [Ha [Hal [Hpa Hx]]]]]]]]]].
        exists gc, ge, pr. repeat split; try exact Hpr; try exact Hc; try exact Ha; try exact Hpa; try exact Hx.
        -- intro ch'. cbn [cs_sig]. unfold nat_upd2. destruct (Nat.eqb_spec g0 g); [congruence | apply He].
        -- intros ch' Hpos. cbn [cs_sig cs_sig_scope] in *. unfold nat_upd2, scope_upd2 in *.
           destruct (Nat.eqb_spec g0 g); [congruence | apply Hs; exact Hpos].
        -- intros p ch'. cbn [cs_sig cs_acq]. unfold nat_upd2.
           pose proof (Hal p ch'). destruct (Nat.eqb_spec p g); destruct (Nat.eqb_spec ch' ch); subst; cbn [andb]; lia.
    + intros g0 p0 ch0 ep0 Hg0 Hp0 Ha.
      destruct (Hha g0 p0 ch0 ep0 Hg0 Hp0 Ha) as [[Hne Hrem] | Hle].
      * left. split; [exact Hne |]. unfold rem_upd. destruct (Nat.eqb_spec p0 g) as [-> | _]; [| exact Hrem].
        rewrite Hrem_g in Hrem. exact Hrem.
      * right. cbn [cs_sig]. unfold nat_upd2. destruct (Nat.eqb_spec g0 g); destruct (Nat.eqb_spec ch0 ch); subst; cbn [andb]; lia.
    + intros g0 ch0 ep0 r0 Hg0 Hr.
      destruct (Hhr g0 ch0 ep0 r0 Hg0 Hr) as [Hrem | Hle].
      * unfold rem_upd. destruct (Nat.eqb_spec g0 g) as [-> | _]; [| left; exact Hrem].
        rewrite Hrem_g in Hrem. cbn [has_release_ge_le_rank scope_cross_gpu_validb] in Hrem.
        rewrite Bool.andb_true_l in Hrem.
        destruct ((ch =? ch0) && (ep0 <=? ep) && (rank g ch ep <=? r0)) eqn:Hhit; [| left; exact Hrem].
        repeat rewrite Bool.andb_true_iff in Hhit. destruct Hhit as [[Hch Hle] _].
        apply Nat.eqb_eq in Hch. apply Nat.leb_le in Hle. subst.
        right. cbn [cs_sig]. unfold nat_upd2. rewrite !Nat.eqb_refl. cbn [andb]. lia.
      * right. cbn [cs_sig]. unfold nat_upd2. destruct (Nat.eqb_spec g0 g); destruct (Nat.eqb_spec ch0 ch); subst; cbn [andb]; lia.
  - (* CSysAcquire *)
    destruct Hop as [_ [_ [_ [Hsep Hsaq]]]].
    split; [exact Hflt | split; [| split]].
    + intros g0 Hg0. unfold rem_upd. destruct (Nat.eqb_spec g0 g) as [-> | Hneq].
      * exists gcs1, gend0, (pre0 ++ [CSysAcquire sc peer ch ep]).
        repeat match goal with |- _ /\ _ => split end; try exact Hchk1; try exact Hsc0.
        -- rewrite <- app_assoc. cbn [app]. rewrite <- Hrem_g. exact Hpre0.
        -- intro ch'. rewrite Hsep. apply Hep0.
        -- intros p ch'. cbn [cs_acq]. rewrite Hsaq. unfold nat_upd3. rewrite Nat.eqb_refl; cbn [andb].
           destruct (Nat.eqb_spec p peer); destruct (Nat.eqb_spec ch' ch); subst; cbn [andb];
             [rewrite Hacq0; reflexivity | apply Hacq0 | apply Hacq0 | apply Hacq0].
        -- intros p ch'. cbn [cs_acq cs_sig]. unfold nat_upd3. rewrite Nat.eqb_refl; cbn [andb].
           destruct (Nat.eqb_spec p peer); destruct (Nat.eqb_spec ch' ch); subst; cbn [andb];
             [pose proof (Hacle0 peer ch); lia | apply Hacle0 | apply Hacle0 | apply Hacle0].
        -- intros p ch' ep' Hin. cbn [cs_acq]. unfold nat_upd3. rewrite Nat.eqb_refl; cbn [andb].
           apply in_app_or in Hin as [Hin | [Heq | []]].
           ++ pose proof (Hpreacq0 p ch' ep' Hin).
              destruct (Nat.eqb_spec p peer); destruct (Nat.eqb_spec ch' ch); subst; cbn [andb]; lia.
           ++ inversion Heq; subst. rewrite !Nat.eqb_refl. cbn [andb]. lia.
        -- rewrite Hex1. symmetry; assumption.
      * destruct (Hgcs g0 Hg0) as [gc [ge [pr [Hp [Hc [He [Hs [Ha [Hal [Hpa Hx]]]]]]]]]].
        exists gc, ge, pr. repeat match goal with |- _ /\ _ => split end;
          try exact Hp; try exact Hc; try exact He; try exact Hs; try exact Hx.
        -- intros p ch'. cbn [cs_acq]. unfold nat_upd3. destruct (Nat.eqb_spec g0 g); [congruence | apply Ha].
        -- intros p ch'. cbn [cs_acq cs_sig]. unfold nat_upd3. destruct (Nat.eqb_spec g0 g); [congruence | apply Hal].
        -- intros p ch' ep' Hin. cbn [cs_acq]. unfold nat_upd3.
           destruct (Nat.eqb_spec g0 g); [congruence | apply Hpa; exact Hin].
    + intros g0 p0 ch0 ep0 Hg0 Hp0 Ha.
      destruct (Hha g0 p0 ch0 ep0 Hg0 Hp0 Ha) as [[Hne Hrem] | Hle]; [| right; exact Hle].
      unfold rem_upd. destruct (Nat.eqb_spec p0 g) as [-> | _]; [| left; split; assumption].
      rewrite Hrem_g in Hrem. cbn [has_acquire_before_exit] in Hrem.
      destruct (scope_cross_gpu_validb sc && (peer =? g0) && (ch =? ch0) && (ep0 <=? ep)) eqn:Hhit.
      * repeat rewrite Bool.andb_true_iff in Hhit. destruct Hhit as [[[_ Hpg] Hch] Hle].
        apply Nat.eqb_eq in Hpg, Hch. apply Nat.leb_le in Hle. subst. right. cbn [cs_sig]. lia.
      * left. split; assumption.
    + apply Hhr_noop; discriminate.
  - (* CRemoteCopy *)
    destruct Hop as [_ [_ [_ [_ [_ [Hbr_here [Hsep Hsaq]]]]]]].
    split; [cbn; rewrite Hflt, (Hpeer_not_exited peer ltac:(assumption) Hbr_here); reflexivity
          | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption]
                  | split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CRemoteAdd *)
    destruct Hop as [_ [_ [_ [_ [_ [_ [Hbr_here [Hsep Hsaq]]]]]]]].
    split; [cbn; rewrite Hflt, (Hpeer_not_exited peer ltac:(assumption) Hbr_here); reflexivity
          | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption]
                  | split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CRemoteWrite *)
    destruct Hop as [_ [_ [_ [_ [_ [Hbr_here [Hsep Hsaq]]]]]]].
    split; [cbn; rewrite Hflt, (Hpeer_not_exited peer ltac:(assumption) Hbr_here); reflexivity
          | split; [apply Hgcs_noop; [discriminate | exact Hsep | exact Hsaq | intro Hx; rewrite Hex1, Hx; reflexivity | assumption]
                  | split; [apply Hha_noop; split; discriminate | apply Hhr_noop; discriminate]]].
  - (* CExit *)
    destruct Hop as [Hsep Hsaq].
    split; [exact Hflt | split; [| split]].
    + intros g0 Hg0. unfold rem_upd. destruct (Nat.eqb_spec g0 g) as [-> | Hneq].
      * exists gcs1, gend0, (pre0 ++ [CExit]).
        repeat split; try exact Hchk1; try exact Hsc0; try exact Hacle0.
        -- rewrite <- app_assoc. cbn [app]. rewrite <- Hrem_g. exact Hpre0.
        -- intro ch'. rewrite Hsep. apply Hep0.
        -- intros p ch'. rewrite Hsaq. apply Hacq0.
        -- intros p ch' ep' Hin. apply in_app_or in Hin as [Hin | [Heq | []]]; [apply Hpreacq0; exact Hin | discriminate].
        -- cbn [cs_exited]. unfold bool_upd1. rewrite Nat.eqb_refl. exact Hex1.
      * destruct (Hgcs g0 Hg0) as [gc [ge [pr [Hpr [Hc [He [Hs [Ha [Hal [Hpa Hx]]]]]]]]]].
        exists gc, ge, pr. repeat split; try exact Hpr; try exact Hc; try exact He; try exact Hs; try exact Ha; try exact Hal; try exact Hpa.
        cbn [cs_exited]. unfold bool_upd1. destruct (Nat.eqb_spec g0 g); [congruence | exact Hx].
    + intros g0 p0 ch0 ep0 Hg0 Hp0 Ha.
      destruct (Hha g0 p0 ch0 ep0 Hg0 Hp0 Ha) as [[Hne Hrem] | Hle]; [| right; exact Hle].
      destruct (Nat.eqb_spec p0 g) as [-> | Hneq].
      * rewrite Hrem_g in Hrem. cbn in Hrem. discriminate.
      * left. split; [cbn [cs_exited]; unfold bool_upd1; destruct (Nat.eqb_spec p0 g); [congruence | exact Hne]
                     | unfold rem_upd; destruct (Nat.eqb_spec p0 g); [congruence | exact Hrem]].
    + apply Hhr_noop; discriminate.
Qed.

Lemma master_inv_reachable : forall rank P m0 tr st rem,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  master_inv rank P st rem.
Proof.
  intros rank P m0 tr st rem Hok Hsteps.
  eapply cprog_steps_inv; [apply master_inv_init; exact Hok | apply master_inv_step | exact Hsteps].
Qed.

(** *** General Theorem 3a: Use-After-Exit Fault-Freedom Across ALL Interleavings *)
Theorem mgpu_protocol_fault_free : forall rank P m0 tr st rem,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  cs_fault st = false.
Proof.
  intros rank P m0 tr st rem Hok Hsteps.
  exact (proj1 (master_inv_reachable rank P m0 tr st rem Hok Hsteps)).
Qed.

(** *** General Theorem 3b: Cross-GPU Pull DRF-RA Race-Freedom Across ALL Interleavings *)
Lemma peer_writes_ordered_before_app : forall off acq l1 l2,
  peer_writes_ordered_before off acq (l1 ++ l2) = true ->
  peer_writes_ordered_before off acq l2 = true.
Proof.
  intros off acq l1. induction l1 as [|op r IH]; intros l2 H; [exact H |].
  cbn in H. apply Bool.andb_true_iff in H as [_ H2]. apply IH, H2.
Qed.

Theorem mgpu_protocol_drf_ra : forall rank P m0 tr st rem g peer peer_off op_g rest_g,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  g < mp_world_size P ->
  peer <> g ->
  rem g = op_g :: rest_g ->
  (op_g = CRemoteCopy peer peer_off (match op_g with CRemoteCopy _ _ d => d | _ => 0 end) \/
   exists lo doff, op_g = CRemoteAdd peer peer_off lo doff) ->
  Forall (fun op_p => op_writes_off peer_off op_p = false) (rem peer).
Proof.
  intros rank P m0 tr st rem g peer peer_off op_g rest_g Hok Hsteps Hg Hneq Hrg Hop.
  destruct (master_inv_reachable rank P m0 tr st rem Hok Hsteps) as [_ [Hgcs _]].
  destruct (Hgcs g Hg) as [gcsg [gendg [preg [_ [Hchkg [_ [_ [Hacqg [Hacleg _]]]]]]]]].
  rewrite Hrg in Hchkg.
  assert (Hpeer_lt_and_ord : peer < mp_world_size P /\
    peer_writes_ordered_before peer_off (gcs_acq gcsg peer) (mp_prog P peer) = true).
  { destruct Hop as [Heq | [lo [doff Heq]]].
    - destruct op_g; try discriminate. inversion Heq; subst.
      destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg) as [_ [_ [_ [_ [Hp [_ [_ [Hord _]]]]]]]].
      split; [exact Hp | apply Hord; exact Hneq].
    - subst op_g.
      destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg) as [_ [_ [_ [_ [Hp [_ [_ [_ [Hord _]]]]]]]]].
      split; [exact Hp | apply Hord; exact Hneq]. }
  destruct Hpeer_lt_and_ord as [Hp Hord].
  destruct (Hgcs peer Hp) as [gcsp [gendp [prep [Hprep [Hchkp [Hepp _]]]]]].
  rewrite Hprep in Hord.
  apply peer_writes_ordered_before_app in Hord.
  assert (Hwalk : forall gcs ops,
    check_gpu_ops P rank peer gcs ops = Some gendp ->
    (forall ch, cs_acq st g peer ch <= gcs_ep gcs ch) ->
    peer_writes_ordered_before peer_off (gcs_acq gcsg peer) ops = true ->
    Forall (fun op_p => op_writes_off peer_off op_p = false) ops).
  { intros gcs ops. revert gcs. induction ops as [|op_p r_p IH]; intros gcs Hc Hge Ho; [constructor |].
    cbn [peer_writes_ordered_before] in Ho.
    apply Bool.andb_true_iff in Ho as [Hhere Hrest].
    destruct (check_gpu_ops_head_info P rank peer gcs op_p r_p gendp Hc) as [gcs' [Hc' [_ [_ Hinfo']]]].
    constructor.
    - destruct (op_writes_off peer_off op_p) eqn:Hw; [| reflexivity].
      exfalso. apply existsb_exists in Hhere as [[ch ep] [Hin Hle]].
      apply Nat.leb_le in Hle.
      destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hc' ch ep Hin) as [Hlt _].
      assert (Hmon : gcs_ep gcs ch <= gcs_ep gcs' ch).
      { destruct op_p;
          try (destruct Hinfo' as [_ [_ [H1 _]]]; rewrite H1; lia);
          try (destruct Hinfo' as [H1 _]; rewrite H1; lia);
          try (destruct Hinfo' as [_ [Hlt0 [_ [H1 _]]]]; rewrite H1; destruct (Nat.eqb_spec ch ch0); subst; lia);
          try (destruct Hinfo' as [_ [_ [_ [H1 _]]]]; rewrite H1; lia);
          try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1; lia);
          try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1; lia). }
      rewrite Hacqg in Hle. specialize (Hge ch). lia.
    - eapply IH; [exact Hc' | | exact Hrest].
      intro ch. specialize (Hge ch).
      destruct op_p;
        try (destruct Hinfo' as [_ [_ [H1 _]]]; rewrite H1; exact Hge);
        try (destruct Hinfo' as [H1 _]; rewrite H1; exact Hge);
        try (destruct Hinfo' as [_ [Hlt0 [_ [H1 _]]]]; rewrite H1; destruct (Nat.eqb_spec ch ch0); subst; lia);
        try (destruct Hinfo' as [_ [_ [_ [H1 _]]]]; rewrite H1; exact Hge);
        try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1; exact Hge);
        try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1; exact Hge). }
  eapply Hwalk; [exact Hchkp | intro ch; rewrite Hepp; apply Hacleg | exact Hord].
Qed.

(** *** General Theorem 3c: Cross-GPU Push DRF-RA Race-Freedom Across ALL Interleavings *)
Lemma peer_no_touch_before_g_rel_app : forall g off acq_peer sig_g pre rem,
  (forall ch ep, In (CSysAcquire ScopeSys g ch ep) pre -> ep <= sig_g ch) ->
  peer_no_touch_before_g_rel g off acq_peer sig_g (pre ++ rem) = true ->
  peer_no_touch_before_g_rel g off acq_peer sig_g rem = true.
Proof.
  intros g off acq_peer sig_g pre. induction pre as [|op r IH]; intros rem Hpre Hnt; [exact Hnt |].
  destruct op as [reads writes stage is_async | | kind ch ep | sc ch ep | sc peer ch ep | peer po doff | peer po lo doff | peer lo doff | ];
    cbn [app peer_no_touch_before_g_rel] in Hnt.
  5: { destruct (scope_cross_gpu_validb sc && (peer =? g) && (sig_g ch <? ep)) eqn:Hhit.
       - exfalso. repeat rewrite Bool.andb_true_iff in Hhit. destruct Hhit as [[Hsc Hpg] Hlt].
         apply scope_valid_is_sys in Hsc. apply Nat.eqb_eq in Hpg. apply Nat.ltb_lt in Hlt. subst.
         pose proof (Hpre ch ep (or_introl eq_refl)). lia.
       - apply IH; [intros ch0 ep0 Hin; apply Hpre; right; exact Hin | exact Hnt]. }
  all: apply Bool.andb_true_iff in Hnt as [_ H2];
       apply IH; [intros ch0 ep0 Hin; apply Hpre; right; exact Hin | exact H2].
Qed.

Theorem mgpu_protocol_push_drf_ra : forall rank P m0 tr st rem g peer lo dst_off rest_g,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  g < mp_world_size P ->
  peer <> g ->
  rem g = CRemoteWrite peer lo dst_off :: rest_g ->
  no_touch_before_acquire g dst_off (cs_sig st g) (rem peer) /\
  (forall q, q < mp_world_size P -> q <> g ->
     Forall (fun op_q => op_remote_writes_target peer dst_off op_q = false) (rem q)).
Proof.
  intros rank P m0 tr st rem g peer lo dst_off rest_g Hok Hsteps Hg Hneq Hrg.
  destruct (master_inv_reachable rank P m0 tr st rem Hok Hsteps) as [_ [Hgcs _]].
  destruct (Hgcs g Hg) as [gcsg [gendg [preg [_ [Hchkg [Hepg [_ [Hacqg [Hacleg _]]]]]]]]].
  rewrite Hrg in Hchkg.
  destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg)
    as [_ [_ [_ [_ [Hp [_ [_ [Hpush _]]]]]]]].
  destruct (Hpush Hneq) as [Hnt Hwaw].
  split.
  - destruct (Hgcs peer Hp) as [gcsp [gendp [prep [Hprep [Hchkp [Hepp [_ [_ [Hacple [Hpreacqp _]]]]]]]]]].
    rewrite Hprep in Hnt.
    apply peer_no_touch_before_g_rel_app in Hnt.
    + assert (Hwalk : forall gcs ops,
        check_gpu_ops P rank peer gcs ops = Some gendp ->
        (forall ch, cs_acq st g peer ch <= gcs_ep gcs ch) ->
        peer_no_touch_before_g_rel g dst_off (gcs_acq gcsg peer) (gcs_ep gcsg) ops = true ->
        no_touch_before_acquire g dst_off (cs_sig st g) ops).
      { intros gcs ops. revert gcs. induction ops as [|op_p r_p IH]; intros gcs Hc Hge Ho; [exact I |].
        destruct (check_gpu_ops_head_info P rank peer gcs op_p r_p gendp Hc) as [gcs' [Hc' [_ [_ Hinfo']]]].
        destruct op_p as [reads writes stage is_async | | kind ch0 ep0 | sc0 ch0 ep0 | sc0 peer0 ch0 ep0 | peer0 po0 do0 | peer0 po0 lo0 do0 | peer0 lo0 do0 | ].
        1-4,6-9:
          cbn [peer_no_touch_before_g_rel] in Ho;
          apply Bool.andb_true_iff in Ho as [Hhere Hrest];
          cbn [no_touch_before_acquire]; split;
          [ destruct (op_touches_local_off dst_off _) eqn:Ht; [| reflexivity];
            exfalso; apply existsb_exists in Hhere as [[ch1 ep1] [Hin Hle]];
            apply Nat.leb_le in Hle;
            destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hc' ch1 ep1 Hin) as [Hlt _];
            assert (Hmon : gcs_ep gcs ch1 <= gcs_ep gcs' ch1) by
              (try (destruct Hinfo' as [_ [_ [H1 _]]]; rewrite H1; lia);
               try (destruct Hinfo' as [H1 _]; rewrite H1; lia);
               try (destruct Hinfo' as [_ [Hlt0 [_ [H1 _]]]]; rewrite H1; destruct (Nat.eqb_spec ch1 ch0); subst; lia);
               try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1; lia);
               try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1; lia));
            rewrite Hacqg in Hle; specialize (Hge ch1); lia
          | eapply IH; [exact Hc' | intro ch1; specialize (Hge ch1);
              try (destruct Hinfo' as [_ [_ [H1 _]]]; rewrite H1; exact Hge);
              try (destruct Hinfo' as [H1 _]; rewrite H1; exact Hge);
              try (destruct Hinfo' as [_ [Hlt0 [_ [H1 _]]]]; rewrite H1; destruct (Nat.eqb_spec ch1 ch0); subst; lia);
              try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1; exact Hge);
              try (destruct Hinfo' as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1; exact Hge)
            | exact Hrest] ].
        (* CSysAcquire case *)
        destruct Hinfo' as [Hsc [_ [_ [Hsep _]]]].
        apply scope_valid_is_sys in Hsc. subst sc0.
        cbn [peer_no_touch_before_g_rel scope_cross_gpu_validb andb] in Ho.
        cbn [no_touch_before_acquire].
        rewrite Hepg in Ho.
        destruct ((peer0 =? g) && (cs_sig st g ch0 <? ep0)); [exact I |].
        eapply IH; [exact Hc' | intro ch'; rewrite Hsep; apply Hge | exact Ho]. }
      eapply Hwalk; [exact Hchkp | intro ch; rewrite Hepp; apply Hacleg | exact Hnt].
    + intros ch ep Hin.
      pose proof (Hpreacqp g ch ep Hin) as H1.
      pose proof (Hacple g ch) as H2.
      rewrite Hepg. lia.
  - intros q Hq Hqg.
    assert (Hin_q : In q (seq 0 (mp_world_size P))) by (apply in_seq; lia).
    pose proof (proj1 (forallb_forall _ _) Hwaw q Hin_q) as Hfq. cbn beta in Hfq.
    destruct (Nat.eqb_spec q g); [congruence |].
    destruct (Hgcs q Hq) as [_ [_ [preq [Hpreq _]]]].
    rewrite Hpreq, forallb_app in Hfq.
    apply Bool.andb_true_iff in Hfq as [_ Hfq_rem].
    apply Forall_forall. intros op_q Hin_op.
    apply Bool.negb_true_iff. exact (proj1 (forallb_forall _ _) Hfq_rem op_q Hin_op).
Qed.

(** *** General Theorem 3c': Cross-GPU Mixed Push+Pull DRF-RA ([W >= 3]) Across ALL Interleavings *)
Lemma peer_push_writes_ordered_before_app : forall peer off acq l1 l2,
  peer_push_writes_ordered_before peer off acq (l1 ++ l2) = true ->
  peer_push_writes_ordered_before peer off acq l2 = true.
Proof.
  intros peer off acq l1. induction l1 as [|op r IH]; intros l2 H; [exact H |].
  cbn in H. apply Bool.andb_true_iff in H as [_ H2]. apply IH, H2.
Qed.

Lemma peer_no_remote_read_before_g_rel_app : forall g peer off acq_q sig_g pre rem,
  (forall ch ep, In (CSysAcquire ScopeSys g ch ep) pre -> ep <= sig_g ch) ->
  peer_no_remote_read_before_g_rel g peer off acq_q sig_g (pre ++ rem) = true ->
  peer_no_remote_read_before_g_rel g peer off acq_q sig_g rem = true.
Proof.
  intros g peer off acq_q sig_g pre. induction pre as [|op r IH]; intros rem Hpre Hnt; [exact Hnt |].
  destruct op as [reads writes stage is_async | | kind ch ep | sc ch ep | sc p0 ch ep | p0 po doff | p0 po lo doff | p0 lo doff | ];
    cbn [app peer_no_remote_read_before_g_rel] in Hnt.
  5: { destruct (scope_cross_gpu_validb sc && (p0 =? g) && (sig_g ch <? ep)) eqn:Hhit.
       - exfalso. repeat rewrite Bool.andb_true_iff in Hhit. destruct Hhit as [[Hsc Hpg] Hlt].
         apply scope_valid_is_sys in Hsc. apply Nat.eqb_eq in Hpg. apply Nat.ltb_lt in Hlt. subst.
         pose proof (Hpre ch ep (or_introl eq_refl)). lia.
       - apply IH; [intros ch0 ep0 Hin; apply Hpre; right; exact Hin | exact Hnt]. }
  all: apply Bool.andb_true_iff in Hnt as [_ H2];
       apply IH; [intros ch0 ep0 Hin; apply Hpre; right; exact Hin | exact H2].
Qed.

Lemma check_gpu_ops_head_ep_mono : forall P rank g st op rest st_end,
  check_gpu_ops P rank g st (op :: rest) = Some st_end ->
  exists st', check_gpu_ops P rank g st' rest = Some st_end /\
    forall ch, gcs_ep st ch <= gcs_ep st' ch.
Proof.
  intros P rank g st op rest st_end Hc.
  destruct (check_gpu_ops_head_info P rank g st op rest st_end Hc) as [st' [Hc' [_ [_ Hinfo]]]].
  exists st'. split; [exact Hc' | intro ch].
  destruct op;
    try (destruct Hinfo as [_ [_ [H1 _]]]; rewrite H1; lia);
    try (destruct Hinfo as [H1 _]; rewrite H1; lia);
    try (destruct Hinfo as [_ [Hlt0 [_ [H1 _]]]]; rewrite H1; destruct (Nat.eqb_spec ch ch0); subst; lia);
    try (destruct Hinfo as [_ [_ [_ [H1 _]]]]; rewrite H1; lia);
    try (destruct Hinfo as [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]; rewrite H1; lia);
    try (destruct Hinfo as [_ [_ [_ [_ [_ [_ [_ [H1 _]]]]]]]]; rewrite H1; lia).
Qed.

Theorem mgpu_protocol_mixed_push_pull_drf_ra : forall rank P m0 tr st rem g peer peer_off op_g rest_g,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  g < mp_world_size P ->
  rem g = op_g :: rest_g ->
  (op_remote_reads_target peer peer_off op_g = true ->
   forall q, q < mp_world_size P -> q <> g ->
     Forall (fun op_q => op_remote_writes_target peer peer_off op_q = false) (rem q)) /\
  (op_remote_writes_target peer peer_off op_g = true ->
   forall q, q < mp_world_size P -> q <> g ->
     no_remote_read_before_acquire g peer peer_off (cs_sig st g) (rem q)).
Proof.
  intros rank P m0 tr st rem g peer peer_off op_g rest_g Hok Hsteps Hg Hrg.
  destruct (master_inv_reachable rank P m0 tr st rem Hok Hsteps) as [_ [Hgcs _]].
  destruct (Hgcs g Hg) as [gcsg [gendg [preg [_ [Hchkg [Hepg [_ [Hacqg [Hacleg _]]]]]]]]].
  rewrite Hrg in Hchkg.
  split.
  - intros Hrr q Hq Hqg.
    assert (Hmix : peer_push_writes_ordered_before peer peer_off (gcs_acq gcsg q) (mp_prog P q) = true).
    { destruct op_g; cbn [op_remote_reads_target] in Hrr; try discriminate;
        apply Bool.andb_true_iff in Hrr as [Hp Hpo];
        apply Nat.eqb_eq in Hp, Hpo; subst.
      - destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg)
          as [_ [_ [_ [_ [_ [_ [_ [_ [Hord _]]]]]]]]].
        apply Hord; assumption.
      - destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg)
          as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hord _]]]]]]]]]].
        apply Hord; assumption. }
    destruct (Hgcs q Hq) as [gcsq [gendq [preq [Hpreq [Hchkq [Hepq _]]]]]].
    rewrite Hpreq in Hmix.
    apply peer_push_writes_ordered_before_app in Hmix.
    assert (Hwalk : forall gcs ops,
      check_gpu_ops P rank q gcs ops = Some gendq ->
      (forall ch, cs_acq st g q ch <= gcs_ep gcs ch) ->
      peer_push_writes_ordered_before peer peer_off (gcs_acq gcsg q) ops = true ->
      Forall (fun op_q => op_remote_writes_target peer peer_off op_q = false) ops).
    { intros gcs ops. revert gcs. induction ops as [|op_q r_q IH]; intros gcs Hc Hge Ho; [constructor |].
      cbn [peer_push_writes_ordered_before] in Ho.
      apply Bool.andb_true_iff in Ho as [Hhere Hrest].
      destruct (check_gpu_ops_head_ep_mono P rank q gcs op_q r_q gendq Hc) as [gcs' [Hc' Hmon]].
      constructor.
      - destruct (op_remote_writes_target peer peer_off op_q) eqn:Hw; [| reflexivity].
        exfalso. apply existsb_exists in Hhere as [[ch ep] [Hin Hle]].
        apply Nat.leb_le in Hle.
        destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hc' ch ep Hin) as [Hlt _].
        specialize (Hmon ch). specialize (Hge ch). rewrite Hacqg in Hle. lia.
      - eapply IH; [exact Hc' | intro ch; specialize (Hge ch); specialize (Hmon ch); lia | exact Hrest]. }
    eapply Hwalk; [exact Hchkq | intro ch; rewrite Hepq; apply Hacleg | exact Hmix].
  - intros Hrw q Hq Hqg.
    destruct op_g; cbn [op_remote_writes_target] in Hrw; try discriminate.
    apply Bool.andb_true_iff in Hrw as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
    destruct (check_gpu_ops_head_info P rank g gcsg _ rest_g gendg Hchkg)
      as [_ [_ [_ [_ [_ [_ [_ [_ [Hmix _]]]]]]]]].
    specialize (Hmix q Hq Hqg).
    destruct (Hgcs q Hq) as [gcsq [gendq [preq [Hpreq [Hchkq [Hepq [_ [_ [Hacple [Hpreacqq _]]]]]]]]]].
    rewrite Hpreq in Hmix.
    apply peer_no_remote_read_before_g_rel_app in Hmix.
    + assert (Hwalk : forall gcs ops,
        check_gpu_ops P rank q gcs ops = Some gendq ->
        (forall ch, cs_acq st g q ch <= gcs_ep gcs ch) ->
        peer_no_remote_read_before_g_rel g peer peer_off (gcs_acq gcsg q) (gcs_ep gcsg) ops = true ->
        no_remote_read_before_acquire g peer peer_off (cs_sig st g) ops).
      { intros gcs ops. revert gcs. induction ops as [|op_q r_q IH]; intros gcs Hc Hge Ho; [exact I |].
        destruct (check_gpu_ops_head_ep_mono P rank q gcs op_q r_q gendq Hc) as [gcs' [Hc' Hmon]].
        destruct (check_gpu_ops_head_info P rank q gcs op_q r_q gendq Hc) as [gcs'' [Hc'' [_ [_ Hinfo]]]].
        destruct op_q as [reads writes stage is_async | | kind ch0 ep0 | sc0 ch0 ep0 | sc0 p0 ch0 ep0 | p0 po0 do0 | p0 po0 lo0 do0 | p0 lo0 do0 | ].
        1-4,6-9:
          cbn [peer_no_remote_read_before_g_rel] in Ho;
          apply Bool.andb_true_iff in Ho as [Hhere Hrest];
          cbn [no_remote_read_before_acquire]; split;
          [ destruct (op_remote_reads_target peer peer_off _) eqn:Hr; [| reflexivity];
            exfalso; apply existsb_exists in Hhere as [[ch1 ep1] [Hin Hle]];
            apply Nat.leb_le in Hle;
            destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hc' ch1 ep1 Hin) as [Hlt _];
            specialize (Hmon ch1); specialize (Hge ch1); rewrite Hacqg in Hle; lia
          | eapply IH; [exact Hc' | intro ch1; specialize (Hge ch1); specialize (Hmon ch1); lia | exact Hrest] ].
        (* CSysAcquire case *)
        destruct Hinfo as [Hsc [_ [_ [Hsep _]]]].
        apply scope_valid_is_sys in Hsc. subst sc0.
        cbn [peer_no_remote_read_before_g_rel scope_cross_gpu_validb andb] in Ho.
        cbn [no_remote_read_before_acquire].
        rewrite Hepg in Ho.
        destruct ((p0 =? g) && (cs_sig st g ch0 <? ep0)); [exact I |].
        eapply IH; [exact Hc'' | intro ch'; rewrite Hsep; apply Hge | exact Ho]. }
      eapply Hwalk; [exact Hchkq | intro ch; rewrite Hepq; apply Hacleg | exact Hmix].
    + intros ch ep Hin.
      pose proof (Hpreacqq g ch ep Hin) as H1.
      pose proof (Hacple g ch) as H2.
      rewrite Hepg. lia.
Qed.

(** *** General Theorem 3c'': Complete Cross-GPU Conflict Ordering for Seam 3 *)
Lemma cprog_steps_split_at : forall W S cfg0 tr cfg2 k ev,
  cprog_steps W S cfg0 tr cfg2 ->
  nth_error tr k = Some ev ->
  exists tr1 tr2 cfg1 cfg1',
    tr = tr1 ++ [ev] ++ tr2 /\
    length tr1 = k /\
    cprog_steps W S cfg0 tr1 cfg1 /\
    cprog_step W S cfg1 ev cfg1' /\
    cprog_steps W S cfg1' tr2 cfg2.
Proof.
  intros W S cfg0 tr cfg2 k ev Hsteps. revert k.
  induction Hsteps as [cfg | cfg0 e cfg1 rest cfg2 Hstep Hrest IH]; intros [|k] Hnth; cbn in Hnth.
  - discriminate.
  - discriminate.
  - inversion Hnth; subst e.
    exists [], rest, cfg0, cfg1.
    split; [reflexivity | split; [reflexivity | split; [constructor | split; [exact Hstep | exact Hrest]]]].
  - destruct (IH k Hnth) as [tr1 [tr2 [c1 [c1' [Heq [Hlen [Hs1 [Hs2 Hs3]]]]]]]].
    exists (e :: tr1), tr2, c1, c1'.
    repeat split.
    + rewrite Heq. reflexivity.
    + cbn. lia.
    + eapply CPStepsCons; [exact Hstep | exact Hs1].
    + exact Hs2.
    + exact Hs3.
Qed.

Lemma cprog_steps_sig_monotone : forall W S st0 rem0 tr st1 rem1,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  forall g ch, cs_sig st0 g ch <= cs_sig st1 g ch.
Proof.
  intros W S st0 rem0 tr st1 rem1 Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st1, rem1) as c1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 E0 E1 g ch.
  - rewrite E0 in E1. inversion E1; subst. lia.
  - subst c0.
    assert (H1 : cs_sig st0 g ch <= cs_sig stm g ch).
    { inversion Hs as [? ? ? ? ? ? _ _ Hcs]; subst.
      inversion Hcs; subst; cbn [cs_sig]; try lia.
      unfold nat_upd2. destruct (Nat.eqb_spec g g0); destruct (Nat.eqb_spec ch ch0); subst; cbn; lia. }
    pose proof (IH stm remm st1 rem1 eq_refl E1 g ch). lia.
Qed.

Lemma cprog_steps_rem_step_in : forall W S st0 rem0 tr st1 rem1 g op st2 rem2,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  cprog_step W S (st1, rem1) (g, op) (st2, rem2) ->
  In op (rem0 g).
Proof.
  intros W S st0 rem0 tr st1 rem1 g op st2 rem2 Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st1, rem1) as c1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 E0 E1 Hlast.
  - rewrite E0 in E1. inversion E1; subst.
    inversion Hlast as [? ? ? ? rest' ? _ Hrem_g _]; subst. rewrite Hrem_g. left. reflexivity.
  - subst c0.
    specialize (IH stm remm st1 rem1 eq_refl E1 Hlast).
    inversion Hs as [? ? ? ? rest0 ? _ Hrem_g0 _]; subst. unfold rem_upd in IH.
    destruct (Nat.eqb_spec g g0) as [-> | _]; [rewrite Hrem_g0; right; exact IH | exact IH].
Qed.

Lemma cprog_steps_sys_scoped_preserve : forall W S st0 rem0 tr st1 rem1 g,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  ops_sys_scoped (rem0 g) ->
  ops_sys_scoped (rem1 g).
Proof.
  intros W S st0 rem0 tr st1 rem1 g Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st1, rem1) as c1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 E0 E1 Hsc.
  - rewrite E0 in E1. inversion E1; subst. exact Hsc.
  - subst c0. eapply IH; [reflexivity | exact E1 |].
    inversion Hs as [? ? ? ? rest0 ? _ Hrem_g0 _]; subst. unfold rem_upd.
    destruct (Nat.eqb_spec g g0) as [-> | _]; [| exact Hsc].
    rewrite Hrem_g0 in Hsc. inversion Hsc; assumption.
Qed.

Lemma cprog_steps_release_witness : forall W S st0 rem0 tr st1 rem1 g ch ep,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  ops_sys_scoped (rem0 g) ->
  cs_sig st0 g ch < ep ->
  ep <= cs_sig st1 g ch ->
  exists k ep_rel,
    k < length tr /\
    nth_error tr k = Some (g, CSysRelease ScopeSys ch ep_rel) /\
    ep <= ep_rel.
Proof.
  intros W S st0 rem0 tr st1 rem1 g ch ep Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st1, rem1) as c1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 E0 E1 Hsc Hlt Hle.
  - rewrite E0 in E1. inversion E1; subst. lia.
  - subst c0.
    assert (Hsc_m : ops_sys_scoped (remm g)).
    { eapply cprog_steps_sys_scoped_preserve; [eapply CPStepsCons; [exact Hs | apply CPStepsNil] | exact Hsc]. }
    destruct (Nat.lt_ge_cases (cs_sig stm g ch) ep) as [Hlt_m | Hge_m].
    + destruct (IH stm remm st1 rem1 eq_refl E1 Hsc_m Hlt_m Hle) as [k [ep_rel [Hk [Hnth Hep]]]].
      exists (Datatypes.S k), ep_rel. split; [cbn; lia | split; [exact Hnth | exact Hep]].
    + inversion Hs as [? ? ? ? rest0 ? _ Hrem_g Hcs]; subst.
      inversion Hcs; subst; cbn [cs_sig] in Hge_m; try lia.
      unfold nat_upd2 in Hge_m.
      destruct (Nat.eqb_spec g g0) as [-> | Hneg]; [| cbn [andb] in Hge_m; lia].
      destruct (Nat.eqb_spec ch ch0) as [-> | Hnec]; [| cbn [andb] in Hge_m; lia].
      cbn [andb] in Hge_m.
      rewrite Hrem_g in Hsc. inversion Hsc as [|? ? Hsc_hd _]; subst.
      exists 0, ep0. split; [cbn; lia | split; [reflexivity | lia]].
Qed.

Lemma cprog_steps_acquire_witness : forall W S st0 rem0 tr st1 rem1 g2 g1 ch ep,
  cprog_steps W S (st0, rem0) tr (st1, rem1) ->
  ops_sys_scoped (rem0 g2) ->
  cs_acq st0 g2 g1 ch < ep ->
  ep <= cs_acq st1 g2 g1 ch ->
  exists tr_l tr_r st_a rem_a st_a' rem_a' ep_acq,
    tr = tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r /\
    cprog_steps W S (st0, rem0) tr_l (st_a, rem_a) /\
    cprog_step W S (st_a, rem_a) (g2, CSysAcquire ScopeSys g1 ch ep_acq) (st_a', rem_a') /\
    cprog_steps W S (st_a', rem_a') tr_r (st1, rem1) /\
    ep <= ep_acq /\
    ep <= cs_sig st_a g1 ch.
Proof.
  intros W S st0 rem0 tr st1 rem1 g2 g1 ch ep Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st1, rem1) as c1 eqn:E1.
  revert st0 rem0 st1 rem1 E0 E1.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH]; intros st0 rem0 st1 rem1 E0 E1 Hsc Hlt Hle.
  - rewrite E0 in E1. inversion E1; subst. lia.
  - subst c0.
    assert (Hsc_m : ops_sys_scoped (remm g2)).
    { eapply cprog_steps_sys_scoped_preserve; [eapply CPStepsCons; [exact Hs | apply CPStepsNil] | exact Hsc]. }
    destruct (Nat.lt_ge_cases (cs_acq stm g2 g1 ch) ep) as [Hlt_m | Hge_m].
    + destruct (IH stm remm st1 rem1 eq_refl E1 Hsc_m Hlt_m Hle)
        as [tr_l [tr_r [st_a [rem_a [st_a' [rem_a' [ep_acq [Heq [Hs1 [Hs2 [Hs3 [Hep1 Hep2]]]]]]]]]]]].
      exists ((g0, op0) :: tr_l), tr_r, st_a, rem_a, st_a', rem_a', ep_acq.
      repeat split; try exact Hs2; try exact Hs3; try exact Hep1; try exact Hep2.
      * rewrite Heq. reflexivity.
      * eapply CPStepsCons; [exact Hs | exact Hs1].
    + inversion Hs as [? ? ? ? rest0 ? _ Hrem_g Hcs]; subst.
      inversion Hcs; subst; cbn [cs_acq] in Hge_m; try lia.
      unfold nat_upd3 in Hge_m.
      destruct (Nat.eqb_spec g2 g0) as [-> | Hneg]; [| cbn [andb] in Hge_m; lia].
      destruct (Nat.eqb_spec g1 peer) as [-> | Hnep]; [| cbn [andb] in Hge_m; lia].
      destruct (Nat.eqb_spec ch ch0) as [-> | Hnec]; [| cbn [andb] in Hge_m; lia].
      cbn [andb] in Hge_m.
      rewrite Hrem_g in Hsc. inversion Hsc as [|? ? Hsc_hd _]; subst.
      eexists [], rest, st0, rem0, _, _, ep0.
      split; [reflexivity | split; [constructor | split; [exact Hs | split; [exact Hr | lia]]]].
Qed.

Lemma cprog_steps_ordered_from_epoch : forall W S P m0 tr0 tr1 tr2 st1 rem1 st1' rem1' st2 rem2 st2' rem2' st3 rem3 g1 op1 g2 op2,
  cprog_steps W S (coarse_init m0, rem_init P) tr0 (st1, rem1) ->
  cprog_step W S (st1, rem1) (g1, op1) (st1', rem1') ->
  cprog_steps W S (st1', rem1') tr1 (st2, rem2) ->
  cprog_step W S (st2, rem2) (g2, op2) (st2', rem2') ->
  cprog_steps W S (st2', rem2') tr2 (st3, rem3) ->
  ops_sys_scoped (mp_prog P g1) ->
  ops_sys_scoped (mp_prog P g2) ->
  (exists ch ep, cs_sig st1' g1 ch < ep /\ ep <= cs_acq st2 g2 g1 ch) ->
  trace_cross_gpu_ordered (tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2)
    g1 g2 (length tr0) (length tr0 + 1 + length tr1).
Proof.
  intros W S P m0 tr0 tr1 tr2 st1 rem1 st1' rem1' st2 rem2 st2' rem2' st3 rem3 g1 op1 g2 op2
         H0 Hs1 H1 Hs2 H2 Hsc1 Hsc2 [ch [ep [Hsig_lt Hacq_le]]].
  assert (Hprefix : cprog_steps W S (coarse_init m0, rem_init P) (tr0 ++ [(g1, op1)] ++ tr1) (st2, rem2)).
  { eapply cprog_steps_app; [exact H0 | eapply CPStepsCons; [exact Hs1 | exact H1]]. }
  destruct (cprog_steps_acquire_witness W S (coarse_init m0) (rem_init P)
              (tr0 ++ [(g1, op1)] ++ tr1) st2 rem2 g2 g1 ch ep Hprefix Hsc2 ltac:(cbn; lia) Hacq_le)
    as [tr_l [tr_r [st_a [rem_a [st_a' [rem_a' [ep_acq [Heq_pref [Hsl [Hsa [Hsr [Hep_a Hsig_a]]]]]]]]]]]].
  assert (Hlen_l_gt : length tr0 < length tr_l).
  { destruct (Nat.lt_ge_cases (length tr0) (length tr_l)) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    (* Since length tr_l <= length tr0, tr_l is a prefix of tr0 ++ [(g1, op1)], so st_a precedes st1' *)
    assert (Htr_l_pref : exists tr_mid, tr0 ++ [(g1, op1)] = tr_l ++ tr_mid).
    { exists (skipn (length tr_l) (tr0 ++ [(g1, op1)])).
      rewrite <- (firstn_skipn (length tr_l) (tr0 ++ [(g1, op1)])) at 1.
      f_equal.
      assert (Hfirst : firstn (length tr_l) ((tr0 ++ [(g1, op1)]) ++ tr1) = tr_l).
      { rewrite <- app_assoc, Heq_pref, firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; rewrite app_nil_r; reflexivity. }
      rewrite firstn_app in Hfirst.
      replace (length tr_l - length (tr0 ++ [(g1, op1)])) with 0 in Hfirst by (rewrite length_app; cbn; lia).
      cbn [firstn] in Hfirst. rewrite app_nil_r in Hfirst. exact Hfirst. }
    destruct Htr_l_pref as [tr_mid Hmid].
    (* Deterministic replay: st_a reaches st1' via tr_mid *)
    assert (Hdet : forall c0 t1 c_a,
      cprog_steps W S c0 t1 c_a ->
      forall t2 c_c, cprog_steps W S c0 (t1 ++ t2) c_c ->
      cprog_steps W S c_a t2 c_c).
    { clear. intros c0 t1. revert c0. induction t1 as [|e t1 IH]; intros c0 c_a H1 t2 c_c H12.
      - inversion H1; subst. exact H12.
      - inversion H1 as [| ? ? c_m ? ? Hs_a Hr_a]; subst.
        inversion H12 as [| ? ? c_m' ? ? Hs_b Hr_b]; subst.
        assert (Heq_m : c_m = c_m').
        { inversion Hs_a as [? ? ? ? ra ? _ Hra Hca]; subst.
          inversion Hs_b as [? ? ? ? rb ? _ Hrb Hcb]; subst.
          rewrite Hra in Hrb. inversion Hrb; subst.
          f_equal.
          destruct Hca; inversion Hcb; subst; reflexivity. }
        subst c_m'. eapply IH; eassumption. }
    assert (Hto_st1' : cprog_steps W S (coarse_init m0, rem_init P) (tr_l ++ tr_mid) (st1', rem1')).
    { rewrite <- Hmid. eapply cprog_steps_app; [exact H0 | eapply CPStepsCons; [exact Hs1 | apply CPStepsNil]]. }
    pose proof (Hdet _ _ _ Hsl _ _ Hto_st1') as Ha_to_1'.
    pose proof (cprog_steps_sig_monotone _ _ _ _ _ _ _ Ha_to_1' g1 ch). lia. }
  (* Now length tr0 < length tr_l, so tr_l = tr0 ++ [(g1, op1)] ++ tr_mid_a *)
  assert (Hsplit_l : tr_l = tr0 ++ [(g1, op1)] ++ skipn (length tr0 + 1) tr_l).
  { set (n0 := length tr0 + 1).
    assert (Hfirst : firstn n0 tr_l = tr0 ++ [(g1, op1)]).
    { assert (H1' : firstn n0 (tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r) = firstn n0 tr_l).
      { rewrite firstn_app. replace (n0 - length tr_l) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
      rewrite <- H1', <- Heq_pref, app_assoc, firstn_app, firstn_all2 by (rewrite length_app; cbn; lia).
      replace (n0 - length (tr0 ++ [(g1, op1)])) with 0 by (rewrite length_app; cbn; lia).
      cbn [firstn]. rewrite app_nil_r. reflexivity. }
    rewrite app_assoc, <- Hfirst, firstn_skipn. reflexivity. }
  set (tr_mid_a := skipn (length tr0 + 1) tr_l) in *.
  assert (Hdet : forall c0 t1 c_a,
    cprog_steps W S c0 t1 c_a ->
    forall t2 c_c, cprog_steps W S c0 (t1 ++ t2) c_c ->
    cprog_steps W S c_a t2 c_c).
  { clear. intros c0 t1. revert c0. induction t1 as [|e t1 IH]; intros c0 c_a H1 t2 c_c H12.
    - inversion H1; subst. exact H12.
    - inversion H1 as [| ? ? c_m ? ? Hs_a Hr_a]; subst.
      inversion H12 as [| ? ? c_m' ? ? Hs_b Hr_b]; subst.
      assert (Heq_m : c_m = c_m').
      { inversion Hs_a as [? ? ? ? ra ? _ Hra Hca]; subst.
        inversion Hs_b as [? ? ? ? rb ? _ Hrb Hcb]; subst.
        rewrite Hra in Hrb. inversion Hrb; subst.
        f_equal.
        destruct Hca; inversion Hcb; subst; reflexivity. }
      subst c_m'. eapply IH; eassumption. }
  assert (H01 : cprog_steps W S (coarse_init m0, rem_init P) (tr0 ++ [(g1, op1)]) (st1', rem1')).
  { eapply cprog_steps_app; [exact H0 | eapply CPStepsCons; [exact Hs1 | apply CPStepsNil]]. }
  assert (Hsl' : cprog_steps W S (coarse_init m0, rem_init P) ((tr0 ++ [(g1, op1)]) ++ tr_mid_a) (st_a, rem_a)).
  { rewrite <- app_assoc. rewrite <- Hsplit_l. exact Hsl. }
  pose proof (Hdet _ _ _ H01 _ _ Hsl') as H1'_to_a.
  assert (Hsc1' : ops_sys_scoped (rem1' g1)).
  { eapply cprog_steps_sys_scoped_preserve; [exact H01 | exact Hsc1]. }
  destruct (cprog_steps_release_witness W S st1' rem1' tr_mid_a st_a rem_a g1 ch ep
              H1'_to_a Hsc1' Hsig_lt Hsig_a) as [k_rel_off [ep_rel [Hk_rel [Hnth_rel _]]]].
  assert (Hlen_l_eq : length tr_l = length tr0 + 1 + length tr_mid_a).
  { rewrite Hsplit_l, !length_app; cbn; lia. }
  assert (Hlen_pref : length tr_l < length tr0 + 1 + length tr1).
  { assert (Hl := f_equal (@length _) Heq_pref). rewrite !length_app in Hl; cbn [length] in Hl; lia. }
  exists (length tr0 + 1 + k_rel_off), (length tr_l), ch, ep_rel, ep_acq.
  repeat split; try lia.
  - assert (Htr_rew : tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2 =
                      (tr0 ++ [(g1, op1)] ++ tr_mid_a) ++
                      [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r ++ [(g2, op2)] ++ tr2).
    { rewrite <- Hsplit_l.
      assert (H2' : (tr0 ++ [(g1, op1)] ++ tr1) ++ [(g2, op2)] ++ tr2 =
                    (tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r) ++ [(g2, op2)] ++ tr2)
        by (rewrite Heq_pref; reflexivity).
      repeat rewrite <- app_assoc in H2'; repeat rewrite <- app_assoc; exact H2'. }
    rewrite Htr_rew.
    rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
    rewrite app_assoc, nth_error_app2 by (rewrite length_app; cbn; lia).
    replace (length tr0 + 1 + k_rel_off - length (tr0 ++ [(g1, op1)])) with k_rel_off
      by (rewrite length_app; cbn; lia).
    exact Hnth_rel.
  - assert (Htr_rew : tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2 =
                      tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r ++ [(g2, op2)] ++ tr2).
    { assert (H2' : (tr0 ++ [(g1, op1)] ++ tr1) ++ [(g2, op2)] ++ tr2 =
                    (tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r) ++ [(g2, op2)] ++ tr2)
        by (rewrite Heq_pref; reflexivity).
      repeat rewrite <- app_assoc in H2'; repeat rewrite <- app_assoc; exact H2'. }
    rewrite Htr_rew, nth_error_app2 by lia.
    rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma cprog_steps_no_touch_acquire_witness : forall W S st0 rem0 tr1 st2 rem2 g1 g2 off sig1 op2 rest2,
  cprog_steps W S (st0, rem0) tr1 (st2, rem2) ->
  rem2 g2 = op2 :: rest2 ->
  op_touches_local_off off op2 = true ->
  no_touch_before_acquire g1 off sig1 (rem0 g2) ->
  exists tr_l tr_r st_a rem_a st_a' rem_a' ch ep_acq,
    tr1 = tr_l ++ [(g2, CSysAcquire ScopeSys g1 ch ep_acq)] ++ tr_r /\
    cprog_steps W S (st0, rem0) tr_l (st_a, rem_a) /\
    cprog_step W S (st_a, rem_a) (g2, CSysAcquire ScopeSys g1 ch ep_acq) (st_a', rem_a') /\
    sig1 ch < ep_acq /\
    ep_acq <= cs_sig st_a g1 ch.
Proof.
  intros W S st0 rem0 tr1 st2 rem2 g1 g2 off sig1 op2 rest2 Hsteps.
  remember (st0, rem0) as c0 eqn:E0. remember (st2, rem2) as c2 eqn:E2.
  revert st0 rem0 st2 rem2 E0 E2.
  induction Hsteps as [c | c0 [g0 op0] [stm remm] rest c2 Hs Hr IH];
    intros st0 rem0 st2 rem2 E0 E2 Hrem2 Htouch Hnt.
  - rewrite E0 in E2. inversion E2; subst.
    rewrite Hrem2 in Hnt.
    destruct op2; cbn [op_touches_local_off] in Htouch; try discriminate;
      cbn [no_touch_before_acquire op_touches_local_off] in Hnt; destruct Hnt as [Hfalse _]; congruence.
  - subst c0.
    inversion Hs as [? ? ? ? rest0 ? _ Hrem0 Hcs]; subst.
    destruct (Nat.eqb_spec g2 g0) as [-> | Hneg].
    + rewrite Hrem0 in Hnt.
      destruct op0 as [reads writes stage is_async | | kind ch0 ep0 | sc0 ch0 ep0 | sc0 p0 ch0 ep0 | p0 po do0 | p0 po lo do0 | p0 lo do0 | ].
      5: { destruct sc0; cbn [no_touch_before_acquire] in Hnt.
           - destruct Hnt as [_ Hnt'].
             destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch) as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]].
             + unfold rem_upd. rewrite Nat.eqb_refl. exact Hnt'.
             + exists ((g0, CSysAcquire ScopeCta p0 ch0 ep0) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a.
               repeat split; try exact H2; try exact H3; try exact H4; [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption].
           - destruct Hnt as [_ Hnt'].
             destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch) as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]].
             + unfold rem_upd. rewrite Nat.eqb_refl. exact Hnt'.
             + exists ((g0, CSysAcquire ScopeCluster p0 ch0 ep0) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a.
               repeat split; try exact H2; try exact H3; try exact H4; [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption].
           - destruct Hnt as [_ Hnt'].
             destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch) as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]].
             + unfold rem_upd. rewrite Nat.eqb_refl. exact Hnt'.
             + exists ((g0, CSysAcquire ScopeGpu p0 ch0 ep0) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a.
               repeat split; try exact H2; try exact H3; try exact H4; [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption].
           - destruct ((p0 =? g1) && (sig1 ch0 <? ep0)) eqn:Hhit.
             + apply Bool.andb_true_iff in Hhit as [Hp0 Hlt0].
               apply Nat.eqb_eq in Hp0; apply Nat.ltb_lt in Hlt0; subst p0.
               inversion Hcs; subst.
               eexists [], rest, st0, rem0, _, _, ch0, ep0.
               split; [reflexivity | split; [constructor | split; [exact Hs | split; assumption]]].
             + destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch) as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]].
               * unfold rem_upd. rewrite Nat.eqb_refl. exact Hnt.
               * exists ((g0, CSysAcquire ScopeSys p0 ch0 ep0) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a.
                 repeat split; try exact H2; try exact H3; try exact H4; [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption]. }
      all:
        cbn [no_touch_before_acquire] in Hnt; destruct Hnt as [_ Hnt'];
        destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch)
          as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]];
        [ unfold rem_upd; rewrite Nat.eqb_refl; exact Hnt'
        | eexists ((g0, _) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a;
          repeat split; try exact H2; try exact H3; try exact H4;
          [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption] ].
    + destruct (IH stm (rem_upd rem0 g0 rest0) st2 rem2 eq_refl eq_refl Hrem2 Htouch)
        as [tr_l [tr_r [sa [ra [sa' [ra' [ch [ep_a [Heq [H1 [H2 [H3 H4]]]]]]]]]]]].
      * unfold rem_upd. destruct (Nat.eqb_spec g2 g0); [congruence | exact Hnt].
      * exists ((g0, op0) :: tr_l), tr_r, sa, ra, sa', ra', ch, ep_a.
        repeat split; try exact H2; try exact H3; try exact H4;
          [rewrite Heq; reflexivity | eapply CPStepsCons; eassumption].
Qed.

Lemma op_writes_payload_cases : forall g owner off op,
  op_writes_payload g owner off op = true ->
  (g = owner /\ op_writes_off off op = true) \/
  op_remote_writes_target owner off op = true.
Proof.
  intros g owner off op H.
  destruct op; cbn [op_writes_payload] in H; try discriminate;
    apply Bool.andb_true_iff in H as [Hg Ho].
  - apply Nat.eqb_eq in Hg. left. split; [exact Hg | exact Ho].
  - apply Nat.eqb_eq in Hg. left. split; [exact Hg | exact Ho].
  - apply Nat.eqb_eq in Hg. left. split; [exact Hg | exact Ho].
  - right. cbn [op_remote_writes_target]. rewrite Hg, Ho. reflexivity.
Qed.

Lemma op_reads_payload_cases : forall g owner off op,
  op_reads_payload g owner off op = true ->
  (g = owner /\ op_touches_local_off off op = true) \/
  op_remote_reads_target owner off op = true.
Proof.
  intros g owner off op H.
  destruct op; cbn [op_reads_payload] in H; try discriminate.
  - apply Bool.andb_true_iff in H as [Hg Ho]. apply Nat.eqb_eq in Hg.
    left. split; [exact Hg | cbn [op_touches_local_off]; rewrite Ho; reflexivity].
  - right. exact H.
  - apply Bool.orb_true_iff in H as [Hr | Hl].
    + right. exact Hr.
    + apply Bool.andb_true_iff in Hl as [Hg Ho]. apply Nat.eqb_eq in Hg.
      left. split; [exact Hg | cbn [op_touches_local_off]; rewrite Ho; reflexivity].
  - apply Bool.andb_true_iff in H as [Hg Ho]. apply Nat.eqb_eq in Hg.
    left. split; [exact Hg | exact Ho].
Qed.

Lemma op_writes_off_implies_touches : forall off op,
  op_writes_off off op = true -> op_touches_local_off off op = true.
Proof.
  intros off op H. destruct op; cbn in *; try discriminate;
    try (rewrite H; rewrite ?Bool.orb_true_r; reflexivity).
Qed.

Lemma check_gpu_ops_sys_scoped : forall P rank g st ops st_end,
  check_gpu_ops P rank g st ops = Some st_end ->
  ops_sys_scoped ops.
Proof.
  intros P rank g st ops. revert st.
  induction ops as [|op rest IH]; intros st st_end Hchk; [constructor |].
  destruct (check_gpu_ops_head_info P rank g st op rest st_end Hchk) as [st' [Hchk' [_ [_ Hinfo]]]].
  constructor; [| eapply IH; exact Hchk'].
  destruct op; try exact I;
    destruct Hinfo as [Hsv _]; apply scope_valid_is_sys; exact Hsv.
Qed.

Theorem mgpu_protocol_cross_gpu_conflict_ordered :
  forall rank P m0 tr st rem k1 k2 g1 op1 g2 op2 owner off,
    mgpu_protocol_ok rank P = true ->
    cprog_steps (mp_world_size P) (mp_buf_slots P)
      (coarse_init m0, rem_init P) tr (st, rem) ->
    k1 < k2 ->
    nth_error tr k1 = Some (g1, op1) ->
    nth_error tr k2 = Some (g2, op2) ->
    g1 <> g2 ->
    ops_payload_conflict g1 op1 g2 op2 owner off ->
    trace_cross_gpu_ordered tr g1 g2 k1 k2.
Proof.
  intros rank P m0 tr st rem k1 k2 g1 op1 g2 op2 owner off Hok Hsteps Hlt Hk1 Hk2 Hneq Hconf.
  destruct (cprog_steps_split_at _ _ _ _ _ _ _ Hsteps Hk1)
    as [tr0 [tr_after1 [[st1 rem1] [[st1' rem1'] [Htr1 [Hlen0 [H0 [Hs1 Hafter1]]]]]]]].
  assert (Hk2' : nth_error tr_after1 (k2 - (length tr0 + 1)) = Some (g2, op2)).
  { rewrite Htr1, app_assoc, nth_error_app2 in Hk2 by (rewrite length_app; cbn; lia).
    rewrite length_app in Hk2; cbn [length] in Hk2. exact Hk2. }
  destruct (cprog_steps_split_at _ _ _ _ _ _ _ Hafter1 Hk2')
    as [tr1 [tr2 [[st2 rem2] [[st2' rem2'] [Htr_a1 [Hlen1 [H1 [Hs2 H2]]]]]]]].
  assert (Htr_full : tr = tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2).
  { rewrite Htr1, Htr_a1. reflexivity. }
  assert (Hk1_eq : k1 = length tr0) by lia.
  assert (Hk2_eq : k2 = length tr0 + 1 + length tr1) by lia.
  subst k1 k2. rewrite Htr_full.
  inversion Hs1 as [? ? ? ? rest1 ? Hg1 Hrem1_g1 Hcs1]; subst.
  inversion Hs2 as [? ? ? ? rest2 ? Hg2 Hrem2_g2 Hcs2]; subst.
  assert (Hsteps_st1' : cprog_steps (mp_world_size P) (mp_buf_slots P)
                          (coarse_init m0, rem_init P) (tr0 ++ [(g1, op1)]) (st1', rem_upd rem1 g1 rest1)).
  { eapply cprog_steps_app; [exact H0 | eapply CPStepsCons; [exact Hs1 | apply CPStepsNil]]. }
  assert (Hsteps_st2 : cprog_steps (mp_world_size P) (mp_buf_slots P)
                         (coarse_init m0, rem_init P) (tr0 ++ [(g1, op1)] ++ tr1) (st2, rem2)).
  { eapply cprog_steps_app; [exact H0 | eapply CPStepsCons; [exact Hs1 | exact H1]]. }
  destruct (master_inv_reachable rank P m0 _ _ _ Hok H0) as [_ [Hgcs1 _]].
  destruct (master_inv_reachable rank P m0 _ _ _ Hok Hsteps_st1') as [_ [Hgcs1' _]].
  destruct (master_inv_reachable rank P m0 _ _ _ Hok Hsteps_st2) as [_ [Hgcs2 _]].
  destruct (Hgcs1 g1 Hg1) as [gcs1 [gend1 [pre1 [Hpre1 [Hchk1 [Hep1 [_ [_ [Hacle1 [Hpreacq1 _]]]]]]]]]].
  destruct (Hgcs1' g1 Hg1) as [gcs1' [gend1' [_ [_ [Hchk1' [Hep1' _]]]]]].
  destruct (Hgcs2 g2 Hg2) as [gcs2 [gend2 [pre2 [_ [Hchk2 [Hep2 [_ [Hacq2 _]]]]]]]].
  rewrite Hrem1_g1 in Hpre1, Hchk1.
  unfold rem_upd in Hchk1'. rewrite Nat.eqb_refl in Hchk1'.
  rewrite Hrem2_g2 in Hchk2.
  assert (Hsc_all : forall g, g < mp_world_size P -> ops_sys_scoped (mp_prog P g)).
  { intros g Hg.
    assert (Hok' := Hok). unfold mgpu_protocol_ok in Hok'.
    repeat rewrite Bool.andb_true_iff in Hok'. destruct Hok' as [[[[_ _] _] _] Hall].
    assert (Hin : In g (seq 0 (mp_world_size P))) by (apply in_seq; lia).
    pose proof (proj1 (forallb_forall _ _) Hall g Hin) as Hfg. cbn beta in Hfg.
    destruct (check_gpu_ops P rank g gcs_init (mp_prog P g)) as [ge|] eqn:E; [| discriminate].
    exact (check_gpu_ops_sys_scoped _ _ _ _ _ _ E). }
  assert (Hsc1 := Hsc_all g1 Hg1).
  assert (Hsc2 := Hsc_all g2 Hg2).
  assert (Hin_op2_rem1 : In op2 (rem1 g2)).
  { assert (H1_from_rem1 : In op2 (rem_upd rem1 g1 rest1 g2)).
    { eapply cprog_steps_rem_step_in; [exact H1 | exact Hs2]. }
    unfold rem_upd in H1_from_rem1. destruct (Nat.eqb_spec g2 g1); [congruence | exact H1_from_rem1]. }
  (* Helper to finish from an epoch witness in suffix_releases rest1 *)
  assert (Hfrom_suffix : forall ch ep,
    In (ch, ep) (suffix_releases rest1) ->
    ep <= gcs_acq gcs2 g1 ch ->
    trace_cross_gpu_ordered (tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2)
      g1 g2 (length tr0) (length tr0 + 1 + length tr1)).
  { intros ch ep Hin_suf Hle_ep.
    destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hchk1' ch ep Hin_suf) as [Hlt_ep _].
    rewrite Hep1' in Hlt_ep. rewrite Hacq2 in Hle_ep.
    eapply cprog_steps_ordered_from_epoch; eauto. }
  (* Helper for op1 local touch + op2 CRemoteWrite owner _ off *)
  assert (Htouch_then_push :
    g1 = owner ->
    op_touches_local_off off op1 = true ->
    op_remote_writes_target owner off op2 = true ->
    trace_cross_gpu_ordered (tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2)
      g1 g2 (length tr0) (length tr0 + 1 + length tr1)).
  { intros <- Htouch1 Hrw2.
    destruct op2; cbn [op_remote_writes_target] in Hrw2; try discriminate.
    apply Bool.andb_true_iff in Hrw2 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
    destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
      as [_ [_ [_ [_ [_ [_ [_ [Hpush _]]]]]]]].
    destruct (Hpush Hneq) as [Hnt _].
    rewrite Hpre1 in Hnt.
    apply peer_no_touch_before_g_rel_app in Hnt.
    - destruct op1; cbn [op_touches_local_off] in Htouch1; try discriminate;
        cbn [peer_no_touch_before_g_rel op_touches_local_off] in Hnt;
        apply Bool.andb_true_iff in Hnt as [Hhere _];
        rewrite Htouch1 in Hhere;
        apply existsb_exists in Hhere as [[ch ep] [Hin_suf Hle_ep]];
        apply Nat.leb_le in Hle_ep;
        eapply Hfrom_suffix; eassumption.
    - intros ch ep Hin_pre.
      pose proof (Hpreacq1 g2 ch ep Hin_pre) as H1a.
      pose proof (Hacle1 g2 ch) as H1b.
      assert (Hsig_m : cs_sig st1 g2 ch <= cs_sig st2 g2 ch).
      { eapply cprog_steps_sig_monotone. eapply CPStepsCons; [exact Hs1 | exact H1]. }
      rewrite Hep2. lia. }
  (* Helper for op1 CRemoteWrite owner _ off + op2 remote read of (owner, off) *)
  assert (Hpush_then_pull :
    op_remote_writes_target owner off op1 = true ->
    op_remote_reads_target owner off op2 = true ->
    trace_cross_gpu_ordered (tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2)
      g1 g2 (length tr0) (length tr0 + 1 + length tr1)).
  { intros Hrw1 Hrr2.
    assert (Hord : peer_push_writes_ordered_before owner off (gcs_acq gcs2 g1) (mp_prog P g1) = true).
    { destruct op2; cbn [op_remote_reads_target] in Hrr2; try discriminate;
        apply Bool.andb_true_iff in Hrr2 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
      - destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
          as [_ [_ [_ [_ [_ [_ [_ [_ [Hmix _]]]]]]]]].
        apply Hmix; assumption.
      - destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
          as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hmix _]]]]]]]]]].
        apply Hmix; assumption. }
    rewrite Hpre1 in Hord.
    apply peer_push_writes_ordered_before_app in Hord.
    cbn [peer_push_writes_ordered_before] in Hord.
    apply Bool.andb_true_iff in Hord as [Hhere _].
    rewrite Hrw1 in Hhere.
    apply existsb_exists in Hhere as [[ch ep] [Hin_suf Hle_ep]].
    apply Nat.leb_le in Hle_ep.
    eapply Hfrom_suffix; eassumption. }
  (* Helper for op1 CRemoteWrite owner _ off + op2 local touch on owner *)
  assert (Hpush_then_touch :
    op_remote_writes_target owner off op1 = true ->
    g2 = owner ->
    op_touches_local_off off op2 = true ->
    trace_cross_gpu_ordered (tr0 ++ [(g1, op1)] ++ tr1 ++ [(g2, op2)] ++ tr2)
      g1 g2 (length tr0) (length tr0 + 1 + length tr1)).
  { intros Hrw1 <- Htouch2.
    destruct op1; cbn [op_remote_writes_target] in Hrw1; try discriminate.
    apply Bool.andb_true_iff in Hrw1 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
    destruct (mgpu_protocol_push_drf_ra rank P m0 tr0 st1 rem1 g1 g2 local_off off rest1
                Hok H0 Hg1 ltac:(congruence) Hrem1_g1) as [Hnt _].
    assert (Hnt' : no_touch_before_acquire g1 off (cs_sig st1' g1) (rem_upd rem1 g1 rest1 g2)).
    { unfold rem_upd. destruct (Nat.eqb_spec g2 g1); [congruence |].
      inversion Hcs1; subst; exact Hnt. }
    destruct (cprog_steps_no_touch_acquire_witness _ _ _ _ _ _ _ _ _ _ _ _ _ H1 Hrem2_g2 Htouch2 Hnt')
      as [tr_l [tr_r [st_a [rem_a [st_a' [rem_a' [ch [ep_acq [Heq1 [Hsl [Hsa [Hsig_lt Hsig_a]]]]]]]]]]]].
    assert (Hsc1' : ops_sys_scoped (rem_upd rem1 g1 rest1 g1)).
    { eapply cprog_steps_sys_scoped_preserve; [exact Hsteps_st1' | exact Hsc1]. }
    destruct (cprog_steps_release_witness _ _ _ _ _ _ _ _ _ _ Hsl Hsc1' Hsig_lt Hsig_a)
      as [k_rel_off [ep_rel [Hk_rel [Hnth_rel _]]]].
    exists (length tr0 + 1 + k_rel_off), (length tr0 + 1 + length tr_l), ch, ep_rel, ep_acq.
    assert (Hlen_tr1 : length tr1 = length tr_l + 1 + length tr_r).
    { rewrite Heq1, !length_app; cbn; lia. }
    repeat split; try lia.
    - rewrite Heq1, !app_assoc.
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app2 by (rewrite !length_app; cbn; lia).
      replace (length tr0 + 1 + k_rel_off - length (tr0 ++ [(g1, CRemoteWrite g2 local_off off)])) with k_rel_off
        by (rewrite length_app; cbn; lia).
      exact Hnth_rel.
    - rewrite Heq1, !app_assoc.
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app1 by (rewrite !length_app; cbn; lia).
      rewrite nth_error_app2 by (rewrite !length_app; cbn; lia).
      replace (length tr0 + 1 + length tr_l - length ((tr0 ++ [(g1, CRemoteWrite g2 local_off off)]) ++ tr_l)) with 0
        by (rewrite !length_app; cbn; lia).
      reflexivity. }
  (* Now dispatch all cases of ops_payload_conflict! *)
  destruct Hconf as [[Hw1 [Hr2 | Hw2]] | [Hr1 Hw2]].
  - apply op_writes_payload_cases in Hw1 as [[<- Hw1] | Hrw1];
      apply op_reads_payload_cases in Hr2 as [[Heq2 Hr2] | Hrr2].
    + exfalso; congruence.
    + (* W1 + R2': owner local write -> peer remote read *)
      assert (Hord : peer_writes_ordered_before off (gcs_acq gcs2 g1) (mp_prog P g1) = true).
      { destruct op2; cbn [op_remote_reads_target] in Hrr2; try discriminate;
          apply Bool.andb_true_iff in Hrr2 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
        - destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
            as [_ [_ [_ [_ [_ [_ [_ [Hord _]]]]]]]].
          apply Hord; exact Hneq.
        - destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
            as [_ [_ [_ [_ [_ [_ [_ [_ [Hord _]]]]]]]]].
          apply Hord; exact Hneq. }
      rewrite Hpre1 in Hord.
      apply peer_writes_ordered_before_app in Hord.
      cbn [peer_writes_ordered_before] in Hord.
      apply Bool.andb_true_iff in Hord as [Hhere _].
      rewrite Hw1 in Hhere.
      apply existsb_exists in Hhere as [[ch ep] [Hin_suf Hle_ep]].
      apply Nat.leb_le in Hle_ep.
      eapply Hfrom_suffix; eassumption.
    + (* W2 + R1': push -> owner local read *)
      eapply Hpush_then_touch; eassumption.
    + (* W2 + R2': push -> other peer remote read *)
      eapply Hpush_then_pull; eassumption.
  - apply op_writes_payload_cases in Hw1 as [[<- Hw1] | Hrw1];
      apply op_writes_payload_cases in Hw2 as [[Heq2 Hw2] | Hrw2].
    + exfalso; congruence.
    + (* W1 + W2': owner local write -> peer push *)
      eapply Htouch_then_push; [reflexivity | apply op_writes_off_implies_touches; exact Hw1 | exact Hrw2].
    + (* W2 + W1': push -> owner local write *)
      eapply Hpush_then_touch; [exact Hrw1 | exact Heq2 | apply op_writes_off_implies_touches; exact Hw2].
    + (* W2 + W2': push WAW — impossible! *)
      exfalso.
      destruct (Nat.eq_dec owner g1) as [-> | Hown1].
      * (* owner = g1 <> g2, so g2's push WAW check forbids g1 from having CRemoteWrite g1 _ off *)
        destruct op2; cbn [op_remote_writes_target] in Hrw2; try discriminate.
        apply Bool.andb_true_iff in Hrw2 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
        destruct (check_gpu_ops_head_info P rank g2 gcs2 _ rest2 gend2 Hchk2)
          as [_ [_ [_ [_ [_ [_ [_ [Hpush _]]]]]]]].
        destruct (Hpush Hneq) as [_ Hwaw].
        assert (Hin_g1 : In g1 (seq 0 (mp_world_size P))) by (apply in_seq; lia).
        pose proof (proj1 (forallb_forall _ _) Hwaw g1 Hin_g1) as Hfg1. cbn beta in Hfg1.
        destruct (Nat.eqb_spec g1 g2); [congruence |].
        rewrite Hpre1 in Hfg1.
        assert (Hin_op1 : In op1 (pre1 ++ op1 :: rest1)) by (apply in_or_app; right; left; reflexivity).
        pose proof (proj1 (forallb_forall _ _) Hfg1 op1 Hin_op1) as Hneg. cbn beta in Hneg.
        rewrite Hrw1 in Hneg. discriminate.
      * destruct op1; cbn [op_remote_writes_target] in Hrw1; try discriminate.
        apply Bool.andb_true_iff in Hrw1 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
        destruct (mgpu_protocol_push_drf_ra rank P m0 tr0 st1 rem1 g1 owner local_off off rest1
                    Hok H0 Hg1 Hown1 Hrem1_g1) as [_ Hwaw].
        specialize (Hwaw g2 Hg2 ltac:(congruence)).
        rewrite Forall_forall in Hwaw.
        specialize (Hwaw op2 Hin_op2_rem1). congruence.
  - apply op_reads_payload_cases in Hr1 as [[<- Hr1] | Hrr1];
      apply op_writes_payload_cases in Hw2 as [[Heq2 Hw2] | Hrw2].
    + exfalso; congruence.
    + (* R1 + W2': owner local read -> peer push *)
      eapply Htouch_then_push; [reflexivity | exact Hr1 | exact Hrw2].
    + (* R2 + W1': peer remote read -> owner local write — impossible by ps_drf_ra! *)
      exfalso. subst owner.
      assert (Hnop : Forall (fun op_p => op_writes_off off op_p = false) (rem1 g2)).
      { destruct op1; cbn [op_remote_reads_target] in Hrr1; try discriminate;
          apply Bool.andb_true_iff in Hrr1 as [Hp Hpo]; apply Nat.eqb_eq in Hp, Hpo; subst.
        - eapply mgpu_protocol_drf_ra; [exact Hok | exact H0 | exact Hg1 | congruence | exact Hrem1_g1 | left; reflexivity].
        - eapply mgpu_protocol_drf_ra; [exact Hok | exact H0 | exact Hg1 | congruence | exact Hrem1_g1 | right; eexists _, _; reflexivity]. }
      rewrite Forall_forall in Hnop. specialize (Hnop op2 Hin_op2_rem1). congruence.
    + (* R2 + W2': peer remote read -> other peer push — impossible by mgpu_protocol_mixed_push_pull_drf_ra! *)
      exfalso.
      destruct (mgpu_protocol_mixed_push_pull_drf_ra rank P m0 tr0 st1 rem1 g1 owner off op1 rest1
                  Hok H0 Hg1 Hrem1_g1) as [Hpull _].
      specialize (Hpull Hrr1 g2 Hg2 ltac:(congruence)).
      rewrite Forall_forall in Hpull. specialize (Hpull op2 Hin_op2_rem1). congruence.
Qed.

(** *** General Theorem 3d: Universal Deadlock-Freedom & Termination Across ALL Interleavings *)
Lemma dec_exists_lt : forall (W : nat) (P : nat -> Prop),
  (forall g, P g \/ ~ P g) ->
  (exists g, g < W /\ P g) \/ (forall g, g < W -> ~ P g).
Proof.
  intros W P Hdec. induction W as [|W IH]; [right; intros; lia |].
  destruct IH as [[g [Hg Hp]] | Hnone].
  - left. exists g. split; [lia | exact Hp].
  - destruct (Hdec W) as [Hw | Hnw].
    + left. exists W. split; [lia | exact Hw].
    + right. intros g Hg. destruct (Nat.eq_dec g W) as [-> | Hneq]; [exact Hnw | apply Hnone; lia].
Qed.

Lemma find_min_lt : forall (f : nat -> nat) (W : nat) (P : nat -> Prop),
  (forall g, P g \/ ~ P g) ->
  (exists g, g < W /\ P g) ->
  exists g_min, g_min < W /\ P g_min /\
    forall g, g < W -> P g -> f g_min <= f g.
Proof.
  intros f W. induction W as [|W IH]; intros P Hdec [g [Hg Hp]]; [lia |].
  destruct (dec_exists_lt W P Hdec) as [Hex | Hnone].
  - destruct (IH P Hdec Hex) as [gm [Hgm [Hpm Hmin]]].
    destruct (Hdec W) as [Hw | Hnw].
    + destruct (Nat.leb_spec (f gm) (f W)).
      * exists gm. repeat split; [lia | exact Hpm |].
        intros g0 Hg0 Hp0. destruct (Nat.eq_dec g0 W) as [-> | Hneq]; [lia | apply Hmin; lia || exact Hp0].
      * exists W. repeat split; [lia | exact Hw |].
        intros g0 Hg0 Hp0. destruct (Nat.eq_dec g0 W) as [-> | Hneq]; [lia | pose proof (Hmin g0 ltac:(lia) Hp0); lia].
    + exists gm. repeat split; [lia | exact Hpm |].
      intros g0 Hg0 Hp0. destruct (Nat.eq_dec g0 W) as [-> | Hneq]; [contradiction | apply Hmin; lia || exact Hp0].
  - assert (HgW : g = W) by (destruct (Nat.eq_dec g W); [assumption | exfalso; apply (Hnone g ltac:(lia) Hp)]).
    subst g. exists W. repeat split; [lia | exact Hp |].
    intros g0 Hg0 Hp0. destruct (Nat.eq_dec g0 W) as [-> | Hneq]; [lia | exfalso; apply (Hnone g0 ltac:(lia) Hp0)].
Qed.

Definition head_wait_rank (rank : nat -> nat -> nat -> nat) (rem : nat -> list coarse_op) (g : nat) : nat :=
  match rem g with
  | CSysAcquire _ peer ch ep :: _ => rank peer ch ep
  | _ => 0
  end.

Theorem mgpu_protocol_deadlock_free : forall rank P m0 tr st rem,
  mgpu_protocol_ok rank P = true ->
  cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st, rem) ->
  protocol_done (mp_world_size P) rem \/
  exists g op st' rem', cprog_step (mp_world_size P) (mp_buf_slots P) (st, rem) (g, op) (st', rem').
Proof.
  intros rank P m0 tr st rem Hok Hsteps.
  destruct (master_inv_reachable rank P m0 tr st rem Hok Hsteps) as [_ [Hgcs [_ Hhr]]].
  assert (Hdec_unfin : forall g, rem g <> [] \/ ~ (rem g <> [])).
  { intro g. destruct (rem g); [right; intro H; apply H; reflexivity | left; discriminate]. }
  assert (Hdec_nonacq : forall g,
    (match rem g with [] | CSysAcquire _ _ _ _ :: _ => False | _ :: _ => True end) \/
    ~ (match rem g with [] | CSysAcquire _ _ _ _ :: _ => False | _ :: _ => True end)).
  { intro g. destruct (rem g) as [|op _]; [right; tauto | destruct op; try (left; exact I); right; tauto]. }
  destruct (dec_exists_lt (mp_world_size P) (fun g => rem g <> []) Hdec_unfin)
    as [Hunfin | Hall_done];
    [| left; intros g Hg; destruct (rem g) eqn:E; [reflexivity | exfalso; eapply Hall_done; [exact Hg | rewrite E; discriminate]]].
  right.
  destruct (dec_exists_lt (mp_world_size P)
              (fun g => match rem g with [] | CSysAcquire _ _ _ _ :: _ => False | _ :: _ => True end)
              Hdec_nonacq)
    as [[g [Hg Hnonacq]] | Hall_acq].
  - destruct (rem g) as [|op rest] eqn:Erem; [contradiction |].
    destruct (Hgcs g Hg) as [gcs [gend [_ [_ [Hchk [_ [_ [_ [_ [_ Hex]]]]]]]]]].
    rewrite Erem in Hchk.
    destruct op; try contradiction;
      destruct (check_gpu_ops_head_info P rank g gcs _ rest gend Hchk) as [st_next [_ [Hex0 [_ Hinfo]]]];
      assert (Hne : cs_exited st g = false) by congruence.
    + destruct Hinfo as [Hr [Hw _]]. eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepLocalPhase; assumption].
    + eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepAsyncDrain; assumption].
    + eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepGpuSettle; assumption].
    + eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepSysRelease; assumption].
    + destruct Hinfo as [Hp [Hpo [Hdo _]]]. eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteCopy; assumption].
    + destruct Hinfo as [Hp [Hpo [Hlo [Hdo _]]]]. eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteAdd; assumption].
    + destruct Hinfo as [Hp [Hlo [Hdo _]]]. eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepRemoteWrite; assumption].
    + eexists g, _, _, _. eapply CProgStep; [exact Hg | exact Erem | apply CStepExit; assumption].
  - destruct (find_min_lt (head_wait_rank rank rem) (mp_world_size P) (fun g => rem g <> []) Hdec_unfin Hunfin)
      as [gm [Hgm [Hne_gm Hmin]]].
    destruct (rem gm) as [|op_m rest_m] eqn:Em; [contradiction |].
    destruct op_m; try (exfalso; apply (Hall_acq gm Hgm); rewrite Em; exact I).
    destruct (Hgcs gm Hgm) as [gcsm [gendm [_ [_ [Hchkm [_ [_ [_ [_ [_ Hexm]]]]]]]]]].
    rewrite Em in Hchkm.
    destruct (check_gpu_ops_head_info P rank gm gcsm _ rest_m gendm Hchkm)
      as [st_m [_ [Hexm0 [_ [Hsc [Hp [Hhr_p _]]]]]]].
    assert (Hsc_eq : sc = ScopeSys) by (apply scope_valid_is_sys; exact Hsc). subst sc.
    assert (Hready : ep <= cs_sig st peer ch).
    { destruct (Hhr peer ch ep (rank peer ch ep) Hp Hhr_p) as [Hin_rem | Hle]; [| exact Hle].
      exfalso.
      destruct (rem peer) as [|op_p rest_p] eqn:Ep; [cbn in Hin_rem; discriminate |].
      destruct op_p as [| | | | sc0 peer0 ch0 ep0 | | | |]; try (apply (Hall_acq peer Hp); rewrite Ep; exact I).
      destruct (Hgcs peer Hp) as [gcsp [gendp [_ [_ [Hchkp _]]]]].
      rewrite Ep in Hchkp.
      apply has_release_ge_le_rank_in_suffix in Hin_rem as [ep' [Hle_ep [Hrk_ep Hin_suf]]].
      cbn [suffix_releases] in Hin_suf.
      cbn [check_gpu_ops] in Hchkp.
      destruct (gcs_exited gcsp); [discriminate |].
      destruct (scope_cross_gpu_validb sc0 && (peer0 <? mp_world_size P) && (ch0 <? mp_num_channels P) &&
                (0 <? ep0) && has_release_ge_le_rank rank peer0 ch0 ep0 (rank peer0 ch0 ep0) (mp_prog P peer0));
        [| discriminate].
      destruct (check_gpu_ops_monotonic_releases _ _ _ _ _ _ Hchkp ch ep' Hin_suf) as [_ Hrk_ge].
      cbn [gcs_rank] in Hrk_ge.
      pose proof (Hmin peer Hp ltac:(rewrite Ep; discriminate)) as Hle_min.
      unfold head_wait_rank in Hle_min. rewrite Em, Ep in Hle_min. lia. }
    destruct (Hgcs peer Hp) as [gp [gep [prep [_ [_ [_ [Hsc_p _]]]]]]].
    assert (Hpos_sig : 0 < cs_sig st peer ch).
    { cbn [check_gpu_ops] in Hchkm. rewrite Hexm0 in Hchkm.
      destruct (scope_cross_gpu_validb ScopeSys && (peer <? mp_world_size P) && (ch <? mp_num_channels P) &&
                (0 <? ep) && has_release_ge_le_rank rank peer ch ep (rank peer ch ep) (mp_prog P peer)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[_ Hpos] _].
      apply Nat.ltb_lt in Hpos. lia. }
    eexists gm, (CSysAcquire ScopeSys peer ch ep), _, _.
    eapply CProgStep; [exact Hgm | exact Em |].
    apply CStepSysAcquire; try assumption; try congruence.
    rewrite (Hsc_p ch Hpos_sig). apply sys_scope_morally_strong.
Qed.

Fixpoint total_rem_len (W : nat) (rem : nat -> list coarse_op) : nat :=
  match W with
  | 0 => 0
  | S W' => length (rem W') + total_rem_len W' rem
  end.

Lemma total_rem_len_other : forall k g rest rem,
  k <= g -> total_rem_len k (rem_upd rem g rest) = total_rem_len k rem.
Proof.
  intros k. induction k as [|k IH]; intros g rest rem Hle; cbn; [reflexivity |].
  unfold rem_upd at 1. destruct (Nat.eqb_spec k g); [lia |].
  f_equal. apply IH; lia.
Qed.

Lemma total_rem_len_step : forall W g rest rem,
  g < W ->
  (exists op, rem g = op :: rest) ->
  S (total_rem_len W (rem_upd rem g rest)) = total_rem_len W rem.
Proof.
  intros W. induction W as [|W IH]; intros g rest rem Hg [op Hop]; [lia |].
  cbn [total_rem_len]. unfold rem_upd at 1.
  destruct (Nat.eqb_spec W g) as [-> | Hneq].
  - rewrite Hop, total_rem_len_other by lia. cbn [length]. lia.
  - pose proof (IH g rest rem ltac:(lia) (ex_intro _ op Hop)). lia.
Qed.

(** *** General Theorem 3e: Every Accepted Protocol Terminates (Non-Vacuity Guarantee!) *)
Theorem mgpu_protocol_terminates : forall rank P m0,
  mgpu_protocol_ok rank P = true ->
  exists tr st_fin rem_fin,
    cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr (st_fin, rem_fin) /\
    protocol_done (mp_world_size P) rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros rank P m0 Hok.
  assert (Hgen : forall n st rem tr0,
    total_rem_len (mp_world_size P) rem <= n ->
    cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P) tr0 (st, rem) ->
    exists tr1 st_fin rem_fin,
      cprog_steps (mp_world_size P) (mp_buf_slots P) (st, rem) tr1 (st_fin, rem_fin) /\
      protocol_done (mp_world_size P) rem_fin /\
      cs_fault st_fin = false).
  { induction n as [|n IH]; intros st rem tr0 Hlen Hreach.
    - destruct (mgpu_protocol_deadlock_free rank P m0 tr0 st rem Hok Hreach) as [Hdone | [g [op [st' [rem' Hs]]]]].
      + exists [], st, rem. repeat split; [apply CPStepsNil | exact Hdone | eapply mgpu_protocol_fault_free; eassumption].
      + inversion Hs as [? ? ? ? rest ? Hg_lt Hrem_g Hcstep]; subst.
        pose proof (total_rem_len_step (mp_world_size P) g rest rem Hg_lt (ex_intro _ op Hrem_g)). lia.
    - destruct (mgpu_protocol_deadlock_free rank P m0 tr0 st rem Hok Hreach) as [Hdone | [g [op [st' [rem' Hs]]]]].
      + exists [], st, rem. repeat split; [apply CPStepsNil | exact Hdone | eapply mgpu_protocol_fault_free; eassumption].
      + inversion Hs as [? ? ? ? rest ? Hg_lt Hrem_g Hcstep]; subst.
        pose proof (total_rem_len_step (mp_world_size P) g rest rem Hg_lt (ex_intro _ op Hrem_g)) as Hdrop.
        assert (Hreach' : cprog_steps (mp_world_size P) (mp_buf_slots P) (coarse_init m0, rem_init P)
                            (tr0 ++ [(g, op)]) (st', rem_upd rem g rest)).
        { eapply cprog_steps_app; [exact Hreach | eapply CPStepsCons; [exact Hs | apply CPStepsNil]]. }
        destruct (IH st' (rem_upd rem g rest) (tr0 ++ [(g, op)]) ltac:(lia) Hreach')
          as [tr1 [st_fin [rem_fin [Hrest [Hdone Hflt]]]]].
        exists ((g, op) :: tr1), st_fin, rem_fin. repeat split; [eapply CPStepsCons; eassumption | exact Hdone | exact Hflt]. }
  destruct (Hgen (total_rem_len (mp_world_size P) (rem_init P)) (coarse_init m0) (rem_init P) []
              (Nat.le_refl _) (CPStepsNil _ _ _)) as [tr [st_fin [rem_fin Hres]]].
  exists tr, st_fin, rem_fin. exact Hres.
Qed.

(** *** General Theorem 3f (Real Bridge Theorem!):
        Any protocol accepted by [mgpu_protocol_ok rank P = true] satisfies
        ALL semantic hardware-premise preconditions [protocol_semantic_ok P]. *)
Lemma check_gpu_ops_semantic_invariants : forall P rank g st ops st_end,
  check_gpu_ops P rank g st ops = Some st_end ->
  ops_sys_scoped ops /\
  ops_settled_from (gcs_settled_ch st) ops /\
  ops_proxy_drained_from (gcs_dirty_async st) ops /\
  ops_monotone_epochs_from (gcs_ep st) ops.
Proof.
  intros P rank g st ops. revert st.
  induction ops as [|op rest IH]; intros st st_end Hchk.
  - cbn [check_gpu_ops] in Hchk.
    destruct (gcs_exited st && negb (gcs_dirty_async st)) eqn:Hok; [| discriminate].
    apply Bool.andb_true_iff in Hok as [_ Hnd]. apply Bool.negb_true_iff in Hnd.
    split; [constructor | split; [exact I | split; [exact Hnd | exact I]]].
  - cbn [check_gpu_ops] in Hchk. destruct (gcs_exited st); [discriminate |].
    destruct op.
    + destruct (forallb (fun o => o <? mp_buf_slots P) reads &&
                forallb (fun o => o <? mp_buf_slots P) writes &&
                (if is_async then true else negb (gcs_dirty_async st))) eqn:Ho; [| discriminate].
      apply Bool.andb_true_iff in Ho as [_ Hp].
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      cbn [gcs_dirty_async gcs_settled_ch gcs_ep] in Hset, Hpr, Hmon.
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [| exact Hmon]]].
      destruct is_async; cbn [ops_proxy_drained_from].
      * rewrite Bool.orb_true_r in Hpr. exact Hpr.
      * apply Bool.negb_true_iff in Hp. rewrite Hp in *. exact (conj eq_refl Hpr).
    + destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact Hpr | exact Hmon]]].
    + destruct ((ch <? mp_num_channels P) && (0 <? ep) && negb (gcs_dirty_async st)) eqn:Ho; [| discriminate].
      apply Bool.andb_true_iff in Ho as [_ Hnd]. apply Bool.negb_true_iff in Hnd.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact (conj Hnd Hpr) | exact Hmon]]].
    + destruct (scope_cross_gpu_validb sc && (ch <? mp_num_channels P) && gcs_settled_ch st ch &&
                negb (gcs_dirty_async st) && (gcs_ep st ch <? ep) && (gcs_rank st <=? rank g ch ep)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[[Hsv _] Hst] Hnd] Hlt] _].
      apply scope_valid_is_sys in Hsv. apply Bool.negb_true_iff in Hnd. apply Nat.ltb_lt in Hlt.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact Hsv | exact Hsc] | split; [exact (conj Hst Hset)
                    | split; [exact (conj Hnd Hpr) | exact (conj Hlt Hmon)]]].
    + destruct (scope_cross_gpu_validb sc && (peer <? mp_world_size P) && (ch <? mp_num_channels P) &&
                (0 <? ep) && has_release_ge_le_rank rank peer ch ep (rank peer ch ep) (mp_prog P peer)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[Hsv _] _] _] _].
      apply scope_valid_is_sys in Hsv.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact Hsv | exact Hsc] | split; [exact Hset | split; [exact Hpr | exact Hmon]]].
    + destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
                negb (gcs_dirty_async st) &&
                (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
                forallb (fun q =>
                  if q =? g then true
                  else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                  (seq 0 (mp_world_size P)) &&
                existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[_ Hnd] _] _] _].
      apply Bool.negb_true_iff in Hnd.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact (conj Hnd Hpr) | exact Hmon]]].
    + destruct ((peer <? mp_world_size P) && (peer_off <? mp_buf_slots P) && (local_off <? mp_buf_slots P) &&
                (dst_off <? mp_buf_slots P) && negb (gcs_dirty_async st) &&
                (if peer =? g then true else peer_writes_ordered_before peer_off (gcs_acq st peer) (mp_prog P peer)) &&
                forallb (fun q =>
                  if q =? g then true
                  else peer_push_writes_ordered_before peer peer_off (gcs_acq st q) (mp_prog P q))
                  (seq 0 (mp_world_size P)) &&
                existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[_ Hnd] _] _] _].
      apply Bool.negb_true_iff in Hnd.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact (conj Hnd Hpr) | exact Hmon]]].
    + destruct ((peer <? mp_world_size P) && (local_off <? mp_buf_slots P) && (dst_off <? mp_buf_slots P) &&
                negb (gcs_dirty_async st) &&
                (if peer =? g then true
                 else peer_no_touch_before_g_rel g dst_off (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) &&
                      forallb (fun q =>
                        if q =? g then true
                        else forallb (fun op0 => negb (op_remote_writes_target peer dst_off op0))
                                     (mp_prog P q))
                        (seq 0 (mp_world_size P))) &&
                forallb (fun q =>
                  if q =? g then true
                  else peer_no_remote_read_before_g_rel g peer dst_off (gcs_acq st q) (gcs_ep st) (mp_prog P q))
                  (seq 0 (mp_world_size P)) &&
                existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer)) (suffix_releases rest)) eqn:Ho;
        [| discriminate].
      repeat rewrite Bool.andb_true_iff in Ho. destruct Ho as [[[[_ Hnd] _] _] _].
      apply Bool.negb_true_iff in Hnd.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact (conj Hnd Hpr) | exact Hmon]]].
    + destruct (negb (gcs_dirty_async st)) eqn:Hnd; [| discriminate].
      apply Bool.negb_true_iff in Hnd.
      destruct (IH _ _ Hchk) as [Hsc [Hset [Hpr Hmon]]].
      split; [constructor; [exact I | exact Hsc] | split; [exact Hset | split; [exact (conj Hnd Hpr) | exact Hmon]]].
Qed.

Theorem mgpu_protocol_ok_implies_semantic_ok : forall rank P,
  mgpu_protocol_ok rank P = true ->
  protocol_semantic_ok P.
Proof.
  intros rank P Hok.
  assert (Hok' := Hok).
  unfold mgpu_protocol_ok in Hok'.
  repeat rewrite Bool.andb_true_iff in Hok'.
  destruct Hok' as [[[[HW HS] HC] Hlen] Hall].
  apply Nat.leb_le in HW, HS, HC. apply Nat.eqb_eq in Hlen.
  assert (Hper : forall g, g < mp_world_size P ->
    exists st_end, check_gpu_ops P rank g gcs_init (mp_prog P g) = Some st_end).
  { intros g Hg.
    assert (Hin : In g (seq 0 (mp_world_size P))) by (apply in_seq; lia).
    pose proof (proj1 (forallb_forall _ _) Hall g Hin) as Hfg. cbn beta in Hfg.
    destruct (check_gpu_ops P rank g gcs_init (mp_prog P g)) as [st_end|];
      [exists st_end; reflexivity | discriminate]. }
  constructor.
  - repeat split; assumption.
  - intros g Hg. destruct (Hper g Hg) as [se Hse]. exact (proj1 (check_gpu_ops_semantic_invariants _ _ _ _ _ _ Hse)).
  - intros g Hg. destruct (Hper g Hg) as [se Hse]. exact (proj1 (proj2 (check_gpu_ops_semantic_invariants _ _ _ _ _ _ Hse))).
  - intros g Hg. destruct (Hper g Hg) as [se Hse]. exact (proj1 (proj2 (proj2 (check_gpu_ops_semantic_invariants _ _ _ _ _ _ Hse)))).
  - intros g Hg. destruct (Hper g Hg) as [se Hse]. exact (proj2 (proj2 (proj2 (check_gpu_ops_semantic_invariants _ _ _ _ _ _ Hse)))).
  - intros m0 tr st rem Hsteps. eapply mgpu_protocol_fault_free; eassumption.
  - intros m0 tr st rem g peer peer_off op_g rest_g Hsteps Hg Hneq Hrg Hop.
    eapply mgpu_protocol_drf_ra; eassumption.
  - intros m0 tr st rem g peer lo dst_off rest_g Hsteps Hg Hneq Hrg.
    eapply mgpu_protocol_push_drf_ra; eassumption.
  - intros m0 tr st rem g peer peer_off op_g rest_g Hsteps Hg Hrg.
    eapply mgpu_protocol_mixed_push_pull_drf_ra; eassumption.
  - intros m0 tr st rem k1 k2 g1 op1 g2 op2 owner off Hsteps Hlt Hk1 Hk2 Hneq Hconf.
    eapply mgpu_protocol_cross_gpu_conflict_ordered; eassumption.
Qed.

(** ** 4. Shared List-Sum & Checker Helpers *)

Fixpoint list_sum (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | x :: rest => x + list_sum rest
  end.

Lemma list_sum_app : forall l1 l2, list_sum (l1 ++ l2) = list_sum l1 + list_sum l2.
Proof.
  induction l1 as [|x r IH]; intros l2; cbn; [reflexivity | rewrite IH; lia].
Qed.

Lemma seq_S_end : forall a n, seq a (S n) = seq a n ++ [a + n].
Proof.
  intros a n. revert a. induction n as [|n IH]; intro a; [cbn; f_equal; lia |].
  change (seq a (S (S n))) with (a :: seq (S a) (S n)).
  change (seq a (S n)) with (a :: seq (S a) n).
  cbn [app]. f_equal. rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma list_sum_map_seq_S : forall f n,
  list_sum (map f (seq 0 (S n))) = list_sum (map f (seq 0 n)) + f n.
Proof.
  intros f n. rewrite seq_S_end, map_app, list_sum_app. cbn. lia.
Qed.

Lemma seq_split_head : forall k W, k < W -> seq k (W - k) = k :: seq (S k) (W - S k).
Proof.
  intros k W Hlt. replace (W - k) with (S (W - S k)) by lia. reflexivity.
Qed.

Lemma has_acquire_before_exit_app : forall g ch ep l1 l2,
  Forall (fun op => op <> CExit) l1 ->
  has_acquire_before_exit g ch ep (l1 ++ l2) =
  orb (has_acquire_before_exit g ch ep l1) (has_acquire_before_exit g ch ep l2).
Proof.
  intros g ch ep l1. induction l1 as [|op r IH]; intros l2 Hno; cbn; [reflexivity |].
  inversion Hno as [| ? ? Hne Hrest]; subst.
  destruct op; try (apply IH; exact Hrest); [| contradiction].
  destruct (scope_cross_gpu_validb sc && (peer =? g) && (ch0 =? ch) && (ep <=? ep0));
    [reflexivity | apply IH; exact Hrest].
Qed.

Lemma has_acquire_in_seq : forall g ch ep start len,
  start <= g < start + len ->
  has_acquire_before_exit g ch ep (map (fun p => CSysAcquire ScopeSys p ch ep) (seq start len)) = true.
Proof.
  intros g ch ep start len. revert start.
  induction len as [|len IH]; intros start Hg; [lia |].
  cbn. destruct (Nat.eqb_spec start g) as [-> | Hneq];
    [rewrite !Nat.eqb_refl, Nat.leb_refl; reflexivity | cbn; apply IH; lia].
Qed.

Lemma has_release_ge_le_rank_app : forall rank peer ch ep r l1 l2,
  has_release_ge_le_rank rank peer ch ep r (l1 ++ l2) =
  orb (has_release_ge_le_rank rank peer ch ep r l1) (has_release_ge_le_rank rank peer ch ep r l2).
Proof.
  intros rank peer ch ep r l1. induction l1 as [|op rest IH]; intros l2; cbn; [reflexivity |].
  destruct op; try apply IH.
  destruct (scope_cross_gpu_validb sc && (ch0 =? ch) && (ep <=? ep0) && (rank peer ch0 ep0 <=? r));
    [reflexivity | apply IH].
Qed.

Lemma suffix_releases_app : forall l1 l2,
  suffix_releases (l1 ++ l2) = suffix_releases l1 ++ suffix_releases l2.
Proof.
  induction l1 as [|op r IH]; intros l2; cbn; [reflexivity |].
  destruct op; try apply IH.
  destruct (scope_cross_gpu_validb sc); cbn; [f_equal; apply IH | apply IH].
Qed.

Lemma peer_writes_ordered_before_app_intro : forall off acq l1 l2,
  (forall op, In op l1 -> op_writes_off off op = true ->
     existsb (fun '(ch, ep) => ep <=? acq ch) (suffix_releases l2) = true) ->
  peer_writes_ordered_before off acq l2 = true ->
  peer_writes_ordered_before off acq (l1 ++ l2) = true.
Proof.
  intros off acq l1. induction l1 as [|op r IH]; intros l2 Hall H2; cbn; [exact H2 |].
  apply Bool.andb_true_iff. split.
  - destruct (op_writes_off off op) eqn:Hw; [| reflexivity].
    rewrite suffix_releases_app, existsb_app, (Hall op (or_introl eq_refl) Hw), Bool.orb_true_r. reflexivity.
  - apply IH; [intros op0 Hin; apply Hall; right; exact Hin | exact H2].
Qed.

Lemma peer_writes_ordered_before_no_writes : forall off acq l,
  Forall (fun op => op_writes_off off op = false) l ->
  peer_writes_ordered_before off acq l = true.
Proof.
  intros off acq l H. induction H; cbn; [reflexivity | rewrite H; exact IHForall].
Qed.

Lemma peer_no_touch_before_g_rel_app_no_touch : forall g off acq sig l1 l2,
  Forall (fun op => op_touches_local_off off op = false) l1 ->
  peer_no_touch_before_g_rel g off acq sig l2 = true ->
  peer_no_touch_before_g_rel g off acq sig (l1 ++ l2) = true.
Proof.
  intros g off acq sig l1. induction l1 as [|op r IH]; intros l2 Hnt H2; [exact H2 |].
  inversion Hnt as [| ? ? Hop Hrest]; subst.
  destruct op; cbn [app peer_no_touch_before_g_rel];
    try (rewrite Hop; apply IH; assumption).
  destruct (scope_cross_gpu_validb sc && (peer =? g) && (sig ch <? ep));
    [reflexivity | apply IH; assumption].
Qed.

Lemma peer_push_writes_ordered_before_no_writes : forall peer off acq l,
  Forall (fun op => op_remote_writes_target peer off op = false) l ->
  peer_push_writes_ordered_before peer off acq l = true.
Proof.
  intros peer off acq l H. induction H; cbn; [reflexivity | rewrite H; exact IHForall].
Qed.

Lemma peer_no_remote_read_before_g_rel_no_reads : forall g peer off acq sig l,
  Forall (fun op => op_remote_reads_target peer off op = false) l ->
  peer_no_remote_read_before_g_rel g peer off acq sig l = true.
Proof.
  intros g peer off acq sig l H. induction H; [reflexivity |].
  destruct x; cbn [peer_no_remote_read_before_g_rel];
    try (rewrite H; exact IHForall).
  destruct (scope_cross_gpu_validb sc && (peer0 =? g) && (sig ch <? ep));
    [reflexivity | exact IHForall].
Qed.

Lemma forallb_lt_seq : forall start len bound,
  start + len <= bound ->
  forallb (fun o => o <? bound) (seq start len) = true.
Proof.
  intros start len bound Hle. apply forallb_forall. intros o Ho.
  apply in_seq in Ho. apply Nat.ltb_lt. lia.
Qed.

Lemma check_ts_acquires : forall P rank g ch ep r_peer start len set0 ep0 rk acq rest,
  start + len <= mp_world_size P -> ch < mp_num_channels P -> 0 < ep ->
  (forall p, start <= p < start + len ->
     rank p ch ep = r_peer /\
     has_release_ge_le_rank rank p ch ep r_peer (mp_prog P p) = true) ->
  exists rk' acq',
    rk' = (if len =? 0 then rk else Nat.max rk (S r_peer)) /\
    (forall p c, acq' p c =
       if (start <=? p) && (p <? start + len) && (c =? ch) then Nat.max (acq p ch) ep else acq p c) /\
    check_gpu_ops P rank g (mk_gpu_check_state false set0 ep0 rk acq false)
      (map (fun p => CSysAcquire ScopeSys p ch ep) (seq start len) ++ rest) =
    check_gpu_ops P rank g (mk_gpu_check_state false set0 ep0 rk' acq' false) rest.
Proof.
  intros P rank g ch ep r_peer start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq rest Hle Hch Hep Hpeer.
  - exists rk, acq. split; [reflexivity | split; [intros p c; destruct (Nat.leb_spec start p); destruct (Nat.ltb_spec p (start + 0)); cbn; try lia; reflexivity | reflexivity]].
  - cbn [seq map app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq scope_cross_gpu_validb andb].
    destruct (Nat.ltb_spec start (mp_world_size P)); [| lia].
    destruct (Nat.ltb_spec ch (mp_num_channels P)); [| lia].
    destruct (Nat.ltb_spec 0 ep); [| lia].
    destruct (Hpeer start ltac:(lia)) as [Hrk Hrel].
    rewrite Hrk, Hrel. cbn [andb].
    destruct (IH (S start) set0 ep0 (Nat.max rk (S r_peer))
                (nat_upd2 acq start ch (Nat.max (acq start ch) ep)) rest ltac:(lia) Hch Hep
                (fun p Hp => Hpeer p ltac:(lia))) as [rk' [acq' [Hrk' [Hacq' Heq]]]].
    exists rk', acq'. split; [destruct len; cbn in Hrk' |- *; lia | split; [| exact Heq]].
    intros p c. rewrite Hacq'. unfold nat_upd2.
    destruct (Nat.eqb_spec p start) as [-> | Hneq]; destruct (Nat.eqb_spec c ch) as [-> | Hnec].
    + destruct (Nat.leb_spec (S start) start); [lia |].
      destruct (Nat.leb_spec start start); [| lia].
      destruct (Nat.ltb_spec start (start + S len)); [cbn; reflexivity | lia].
    + destruct (Nat.leb_spec (S start) start); [lia |].
      destruct (Nat.leb_spec start start); [| lia].
      destruct (Nat.ltb_spec start (start + S len)); [cbn; destruct (Nat.eqb_spec c ch); [congruence | reflexivity] | lia].
    + destruct (Nat.leb_spec (S start) p); destruct (Nat.ltb_spec p (S start + len));
        destruct (Nat.leb_spec start p); destruct (Nat.ltb_spec p (start + S len)); cbn; try lia; reflexivity.
    + destruct (Nat.leb_spec (S start) p); destruct (Nat.ltb_spec p (S start + len));
        destruct (Nat.leb_spec start p); destruct (Nat.ltb_spec p (start + S len)); cbn;
        destruct (Nat.eqb_spec c ch); try congruence; reflexivity.
Qed.

Lemma check_ts_remote_adds : forall P rank g off lo doff start len set0 ep rk acq rest,
  start + len <= mp_world_size P -> off < mp_buf_slots P -> lo < mp_buf_slots P -> doff < mp_buf_slots P ->
  (forall p, start <= p < start + len ->
     (p <> g -> peer_writes_ordered_before off (acq p) (mp_prog P p) = true) /\
     (forall q, q < mp_world_size P -> q <> g ->
        peer_push_writes_ordered_before p off (acq q) (mp_prog P q) = true) /\
     existsb (fun '(ch, e) => has_acquire_before_exit g ch e (mp_prog P p)) (suffix_releases rest) = true) ->
  check_gpu_ops P rank g (mk_gpu_check_state false set0 ep rk acq false)
    (map (fun p => CRemoteAdd p off lo doff) (seq start len) ++ rest) =
  check_gpu_ops P rank g
    (mk_gpu_check_state false (if len =? 0 then set0 else fun _ => false) ep rk acq false) rest.
Proof.
  intros P rank g off lo doff start len. revert start.
  induction len as [|len IH]; intros start set0 ep rk acq rest Hle Ho Hlo Hdo Hpeer; [reflexivity |].
  cbn [seq map app check_gpu_ops gcs_exited gcs_dirty_async gcs_ep gcs_rank gcs_acq negb andb].
  destruct (Nat.ltb_spec start (mp_world_size P)); [| lia].
  destruct (Nat.ltb_spec off (mp_buf_slots P)); [| lia].
  destruct (Nat.ltb_spec lo (mp_buf_slots P)); [| lia].
  destruct (Nat.ltb_spec doff (mp_buf_slots P)); [| lia].
  destruct (Hpeer start ltac:(lia)) as [Hdrf [Hmix Hbr]].
  rewrite suffix_releases_app, existsb_app, Hbr, Bool.orb_true_r.
  assert (Hd : (if start =? g then true else peer_writes_ordered_before off (acq start) (mp_prog P start)) = true)
    by (destruct (Nat.eqb_spec start g); [reflexivity | apply Hdrf; exact n]).
  assert (Hm : forallb (fun q => if q =? g then true else peer_push_writes_ordered_before start off (acq q) (mp_prog P q))
                       (seq 0 (mp_world_size P)) = true).
  { apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g); [reflexivity | apply Hmix; lia]. }
  rewrite Hd, Hm. cbn [andb].
  rewrite IH by (try lia; intros p Hp; apply Hpeer; lia).
  destruct len; reflexivity.
Qed.

Lemma check_ts_remote_copies_list : forall P rank g f l set0 ep rk acq rest,
  Forall (fun c => c < mp_world_size P /\ f c < mp_buf_slots P /\
    (c <> g -> peer_writes_ordered_before (f c) (acq c) (mp_prog P c) = true) /\
    (forall q, q < mp_world_size P -> q <> g ->
       peer_push_writes_ordered_before c (f c) (acq q) (mp_prog P q) = true) /\
    existsb (fun '(ch, e) => has_acquire_before_exit g ch e (mp_prog P c)) (suffix_releases rest) = true) l ->
  check_gpu_ops P rank g (mk_gpu_check_state false set0 ep rk acq false)
    (map (fun c => CRemoteCopy c (f c) (f c)) l ++ rest) =
  check_gpu_ops P rank g
    (mk_gpu_check_state false (match l with [] => set0 | _ => fun _ => false end) ep rk acq false) rest.
Proof.
  intros P rank g f l. induction l as [|c r IH]; intros set0 ep rk acq rest Hall; [reflexivity |].
  inversion Hall as [| ? ? [Hc [Hf [Hdrf [Hmix Hbr]]]] Hrest]; subst.
  cbn [map app check_gpu_ops gcs_exited gcs_dirty_async gcs_ep gcs_rank gcs_acq negb andb].
  destruct (Nat.ltb_spec c (mp_world_size P)); [| lia].
  destruct (Nat.ltb_spec (f c) (mp_buf_slots P)); [| lia].
  rewrite suffix_releases_app, existsb_app, Hbr, Bool.orb_true_r.
  assert (Hd : (if c =? g then true else peer_writes_ordered_before (f c) (acq c) (mp_prog P c)) = true)
    by (destruct (Nat.eqb_spec c g); [reflexivity | apply Hdrf; exact n]).
  assert (Hm : forallb (fun q => if q =? g then true else peer_push_writes_ordered_before c (f c) (acq q) (mp_prog P q))
                       (seq 0 (mp_world_size P)) = true).
  { apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g); [reflexivity | apply Hmix; lia]. }
  rewrite Hd, Hm. cbn [andb].
  rewrite IH by exact Hrest. destruct r; reflexivity.
Qed.

Lemma nat_upd2_max_ge : forall f g t ep p t0,
  f p t0 <= nat_upd2 f g t (Nat.max (f g t) ep) p t0.
Proof.
  intros f g t ep p t0. unfold nat_upd2.
  destruct (Nat.eqb_spec p g); destruct (Nat.eqb_spec t0 t); subst; cbn [andb]; lia.
Qed.

Definition pc_upd {A : Type} (f : nat -> A) (g : nat) (v : A) : nat -> A :=
  fun q => if q =? g then v else f q.

Ltac solve_sym_neq :=
  let H := fresh "Heq" in
  intro H; apply sym_addr_injective in H; [destruct H; lia | lia | lia].

Ltac split_and := repeat match goal with |- _ /\ _ => split end.

(** ** 5. Twelve Executable Negative Controls (All 9 Original + 2 Push-DRF-RA + 1 W>=3 Mixed Push+Pull!) *)

(** Neg 1: [ScopeGpu] across GPUs is rejected for ALL rank functions. *)
Definition bad_gpu_scope_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [[CWriteLocal 0 10 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeGpu 0 1; CSysAcquire ScopeGpu 1 0 1; CExit];
     [CWriteLocal 0 20 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeGpu 0 1; CSysAcquire ScopeGpu 0 0 1; CExit]].

Theorem neg_gpu_scope_rejected : forall rank, mgpu_protocol_ok rank bad_gpu_scope_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 2: Releasing without [CGpuSettle] is rejected for ALL rank functions. *)
Definition bad_unsettled_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [[CWriteLocal 0 10 false; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit];
     [CWriteLocal 0 20 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 0 0 1; CExit]].

Theorem neg_unsettled_release_rejected : forall rank, mgpu_protocol_ok rank bad_unsettled_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 3: Releasing after async TMA write without [CAsyncDrain] is rejected for ALL rank functions. *)
Definition bad_unfenced_async_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [[CWriteLocal 0 42 true; CGpuSettle SettleCta 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit];
     [CWriteLocal 0 20 false; CGpuSettle SettleCta 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 0 0 1; CExit]].

Theorem neg_missing_proxy_fence_rejected : forall rank, mgpu_protocol_ok rank bad_unfenced_async_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 4: Reusing epoch 1 on the same channel (ABA hazard) is rejected for ALL rank functions. *)
Definition bad_aba_epoch_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [[CWriteLocal 0 10 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1;
      CWriteLocal 0 11 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit];
     [CWriteLocal 0 20 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit]].

Theorem neg_aba_epoch_reuse_rejected : forall rank, mgpu_protocol_ok rank bad_aba_epoch_proto = false.
Proof.
  intros rank. unfold mgpu_protocol_ok, bad_aba_epoch_proto; cbn.
  destruct (0 <=? rank 0 0 1); reflexivity.
Qed.

(** Neg 5: Missing collective exit bracket after remote read is rejected for ALL rank functions. *)
Definition bad_no_exit_bracket_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [[CWriteLocal 0 10 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit];
     [CSysAcquire ScopeSys 0 0 1; CRemoteCopy 0 0 0; CExit]].

Theorem neg_missing_exit_bracket_rejected : forall rank, mgpu_protocol_ok rank bad_no_exit_bracket_proto = false.
Proof.
  intros rank. unfold mgpu_protocol_ok, bad_no_exit_bracket_proto; cbn.
  rewrite Nat.leb_refl; reflexivity.
Qed.

(** Neg 6: Step-0 cyclic acquire/release deadlock is rejected for ALL rank functions. *)
Definition bad_cyclic_deadlock_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 1 1
    [[CSysAcquire ScopeSys 1 0 1; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit];
     [CSysAcquire ScopeSys 0 0 1; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit]].

Theorem neg_cyclic_deadlock_rejected : forall rank, mgpu_protocol_ok rank bad_cyclic_deadlock_proto = false.
Proof.
  intros rank. unfold mgpu_protocol_ok, bad_cyclic_deadlock_proto.
  cbn -[Nat.leb].
  rewrite !Nat.leb_refl. cbn -[Nat.leb].
  destruct (Nat.leb_spec (S (rank 1 0 1)) (rank 0 0 1)); [| reflexivity].
  destruct (Nat.leb_spec (S (rank 0 0 1)) (rank 1 0 1)); [lia | reflexivity].
Qed.

(** Neg 7: Cross-GPU pull RW race (remote copy before acquiring peer) is rejected for ALL rank functions. *)
Definition bad_cross_gpu_rw_race_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 1 1
    [[CWriteLocal 0 42 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit];
     [CRemoteCopy 0 0 0;      CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 0 0 1; CExit]].

Theorem neg_cross_gpu_rw_race_rejected : forall rank, mgpu_protocol_ok rank bad_cross_gpu_rw_race_proto = false.
Proof.
  intros rank. unfold mgpu_protocol_ok, bad_cross_gpu_rw_race_proto; cbn.
  rewrite !Nat.leb_refl; reflexivity.
Qed.

(** Neg 8: Sync local phase after unfenced async phase before [CAsyncDrain] is rejected. *)
Definition bad_sync_after_async_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 1 1
    [[CWriteLocal 0 1 true; CWriteLocal 0 2 false; CAsyncDrain; CGpuSettle SettleCta 0 1; CSysRelease ScopeSys 0 1; CExit];
     [CWriteLocal 0 0 false; CGpuSettle SettleCta 0 1; CSysRelease ScopeSys 0 1; CExit]].

Theorem neg_sync_write_after_unfenced_async_rejected : forall rank,
  mgpu_protocol_ok rank bad_sync_after_async_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 9: Settling channel 0 and releasing channel 1 is rejected. *)
Definition bad_wrong_channel_settle_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 1 2
    [[CWriteLocal 0 10 false; CGpuSettle SettleCta 0 1; CSysRelease ScopeSys 1 1; CExit];
     [CWriteLocal 0 20 false; CGpuSettle SettleCta 1 1; CSysRelease ScopeSys 1 1; CExit]].

Theorem neg_wrong_channel_settle_rejected : forall rank,
  mgpu_protocol_ok rank bad_wrong_channel_settle_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 10: Push peer-touch race — GPU 0 pushes [CRemoteWrite 1 0 0] while GPU 1 writes
    local slot 0 BEFORE acquiring GPU 0's release (and without GPU 0 acquiring GPU 1 first). *)
Definition bad_push_peer_touch_race_proto : mgpu_protocol :=
  mk_mgpu_protocol 2 1 1
    [[CRemoteWrite 1 0 0;    CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit];
     [CWriteLocal 0 99 false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 0 0 1; CExit]].

Theorem neg_push_peer_touch_race_rejected : forall rank,
  mgpu_protocol_ok rank bad_push_peer_touch_race_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 11: Push WAW race — BOTH GPU 0 and GPU 1 push [CRemoteWrite 2 0 0] to the same
    destination slot [(2, 0)] on GPU 2. *)
Definition bad_push_waw_race_proto : mgpu_protocol :=
  mk_mgpu_protocol 3 1 1
    [[CRemoteWrite 2 0 0; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 2 0 1; CExit];
     [CRemoteWrite 2 0 0; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 2 0 1; CExit];
     [CSysAcquire ScopeSys 0 0 1; CSysAcquire ScopeSys 1 0 1; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit]].

Theorem neg_push_waw_race_rejected : forall rank,
  mgpu_protocol_ok rank bad_push_waw_race_proto = false.
Proof. intros rank. reflexivity. Qed.

(** Neg 12: [W >= 3] mixed push+pull race — GPU 0 pushes [CRemoteWrite 1 0 0] and
    GPU 2 pulls [CRemoteCopy 1 0 0] targeting the same peer slot [(1, 0)] with NO
    synchronization between GPU 0 and GPU 2. *)
Definition bad_w3_mixed_push_pull_proto : mgpu_protocol :=
  mk_mgpu_protocol 3 1 1
    [[CRemoteWrite 1 0 0; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit];
     [CSysAcquire ScopeSys 0 0 1; CSysAcquire ScopeSys 2 0 1; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CExit];
     [CRemoteCopy 1 0 0; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys 1 0 1; CExit]].

Theorem neg_w3_mixed_push_pull_race_rejected : forall rank,
  mgpu_protocol_ok rank bad_w3_mixed_push_pull_proto = false.
Proof. intros rank. reflexivity. Qed.
