(** * Minimal-TCB Multi-GPU Coarse Sync-Point Machine (Layer 0 Spec)

    ISA-agnostic coarse operational semantics for multi-GPU collectives.
    Interleaves ONLY collective synchronization points and atomic local phases
    ([CLocalPhase]), keeping single-GPU intra-phase thread/CTA schedules out
    of cross-GPU verification.

    Design mirrors KCert's [PtxClusterDsmem.v] (~187 lines):
    - Symmetric peer global addressing ([sym_addr])
    - Coarse sync-point state machine ([coarse_state], [coarse_step], [cprog_step])
    - Framing by construction: [CLocalPhase] reads ONLY GPU [g]'s own offsets in
      [reads] and writes ONLY GPU [g]'s own offsets in [writes]
    - Explicit [CAsyncDrain] (Hopper [commit_group] + [wait_group 0] + [fence.proxy.async])
      and [CGpuSettle kind ch ep] ([SettleCta] vs [SettleGrid])
    - Semantic protocol obligations ([protocol_semantic_ok], [protocol_no_async])
      with ZERO mention of any static checker or rank witness; derived checkers
      and internal fine-grained validation models live in Layer 1
      ([src/analyses/collective/]).

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNat Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease.
Import ListNotations.

(** ** 1. Symmetric Global Addressing & Map Updates *)

Definition sym_addr (buf_slots gpu off : nat) : nat :=
  gpu * buf_slots + off.

Lemma sym_addr_injective : forall S g1 o1 g2 o2,
  o1 < S -> o2 < S ->
  sym_addr S g1 o1 = sym_addr S g2 o2 ->
  g1 = g2 /\ o1 = o2.
Proof.
  intros S g1 o1 g2 o2 H1 H2 Heq.
  unfold sym_addr in Heq.
  assert (Hdiv : (g1 * S + o1) / S = (g2 * S + o2) / S) by (f_equal; exact Heq).
  assert (Hmod : (g1 * S + o1) mod S = (g2 * S + o2) mod S) by (f_equal; exact Heq).
  assert (HS : S <> 0) by lia.
  rewrite Nat.div_add_l, Nat.div_small in Hdiv by lia.
  rewrite Nat.div_add_l, Nat.div_small in Hdiv by lia.
  rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small in Hmod by lia.
  rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small in Hmod by lia.
  lia.
Qed.

Definition mem_upd (m : nat -> nat) (a v : nat) : nat -> nat :=
  fun x => if x =? a then v else m x.

Definition nat_upd1 (f : nat -> nat) (k v : nat) : nat -> nat :=
  fun x => if x =? k then v else f x.

Definition nat_upd2 (f : nat -> nat -> nat) (k1 k2 v : nat) : nat -> nat -> nat :=
  fun x1 x2 => if (x1 =? k1) && (x2 =? k2) then v else f x1 x2.

Definition nat_upd3 (f : nat -> nat -> nat -> nat) (k1 k2 k3 v : nat) : nat -> nat -> nat -> nat :=
  fun x1 x2 x3 => if (x1 =? k1) && (x2 =? k2) && (x3 =? k3) then v else f x1 x2 x3.

Definition bool_upd1 (f : nat -> bool) (k : nat) (v : bool) : nat -> bool :=
  fun x => if x =? k then v else f x.

Definition scope_upd2 (f : nat -> nat -> sync_scope) (k1 k2 : nat) (v : sync_scope)
    : nat -> nat -> sync_scope :=
  fun x1 x2 => if (x1 =? k1) && (x2 =? k2) then v else f x1 x2.

(** ** 2. Scoped Agents (Bridging Directly to [ScopedAcquireRelease]) *)

Definition gpu_agent (g cta tid : nat) : scoped_thread :=
  {| st_gpu := N.of_nat g; st_cluster := 0%N; st_cta := N.of_nat cta; st_tid := N.of_nat tid |}.

Lemma sys_scope_morally_strong : forall g1 c1 t1 g2 c2 t2,
  morally_strong ScopeSys ScopeSys (gpu_agent g1 c1 t1) (gpu_agent g2 c2 t2).
Proof.
  intros; unfold morally_strong, threads_in_scope; cbn; split; exact I.
Qed.

Lemma non_sys_scope_not_morally_strong_cross_gpu : forall sc1 sc2 g1 c1 t1 g2 c2 t2,
  g1 <> g2 ->
  (sc1 <> ScopeSys \/ sc2 <> ScopeSys) ->
  ~ morally_strong sc1 sc2 (gpu_agent g1 c1 t1) (gpu_agent g2 c2 t2).
Proof.
  intros sc1 sc2 g1 c1 t1 g2 c2 t2 Hneq Hns [H1 H2].
  unfold threads_in_scope, gpu_agent in H1, H2; cbn in H1, H2.
  destruct Hns as [H | H]; [destruct sc1 | destruct sc2];
    try contradiction; try lia;
    destruct H1 as [? _] || destruct H2 as [? _] || idtac; lia.
Qed.

(** ** 3. Coarse Sync-Point Operations & Framed Local Phases *)

Inductive settle_scope : Type :=
| SettleCta   (* single-CTA intra-block barrier ([bar.sync 0]) *)
| SettleGrid. (* whole-GPU cooperative grid settlement ([GridBarrier]) *)

Inductive coarse_op : Type :=
| CLocalPhase (reads writes : list nat)
              (stage : (nat -> nat) -> nat -> nat)
              (is_async : bool)
| CAsyncDrain (* Hopper: per-CTA [cp.async.bulk.commit_group] + [wait_group 0] + [fence.proxy.async] *)
| CGpuSettle (kind : settle_scope) (ch ep : nat)
| CSysRelease (sc : sync_scope) (ch ep : nat)
| CSysAcquire (sc : sync_scope) (peer ch ep : nat)
| CRemoteCopy (peer peer_off dst_off : nat)
| CRemoteAdd (peer peer_off local_off dst_off : nat)
| CRemoteWrite (peer local_off dst_off : nat) (* NVLink P2P / NVSHMEM push: local[local_off] -> peer[dst_off] *)
| CExit.

(** Convenient shorthand for a single-slot constant local write. *)
Definition CWriteLocal (off val : nat) (is_async : bool) : coarse_op :=
  CLocalPhase [] [off] (fun _ _ => val) is_async.

(** Apply a local phase's computed output view [out_view] to GPU [g]'s own
    offsets [writes], leaving every other GPU's memory untouched by construction. *)
Fixpoint apply_local_writes (S g : nat) (out_view : nat -> nat)
    (writes : list nat) (m : nat -> nat) : nat -> nat :=
  match writes with
  | [] => m
  | off :: rest =>
      apply_local_writes S g out_view rest (mem_upd m (sym_addr S g off) (out_view off))
  end.

Definition op_writes_off (off : nat) (op : coarse_op) : bool :=
  match op with
  | CLocalPhase _ writes _ _ => existsb (Nat.eqb off) writes
  | CRemoteCopy _ _ dst_off => dst_off =? off
  | CRemoteAdd _ _ _ dst_off => dst_off =? off
  | CRemoteWrite _ _ _ | CAsyncDrain | CGpuSettle _ _ _
  | CSysRelease _ _ _ | CSysAcquire _ _ _ _ | CExit => false
  end.

Definition op_touches_local_off (off : nat) (op : coarse_op) : bool :=
  match op with
  | CLocalPhase reads writes _ _ => existsb (Nat.eqb off) reads || existsb (Nat.eqb off) writes
  | CRemoteCopy _ _ dst_off => dst_off =? off
  | CRemoteAdd _ _ local_off dst_off => (local_off =? off) || (dst_off =? off)
  | CRemoteWrite _ local_off _ => local_off =? off
  | CAsyncDrain | CGpuSettle _ _ _ | CSysRelease _ _ _ | CSysAcquire _ _ _ _ | CExit => false
  end.

Definition op_remote_writes_target (peer dst_off : nat) (op : coarse_op) : bool :=
  match op with
  | CRemoteWrite p _ d => (p =? peer) && (d =? dst_off)
  | _ => false
  end.

Definition op_remote_reads_target (peer off : nat) (op : coarse_op) : bool :=
  match op with
  | CRemoteCopy p po _ | CRemoteAdd p po _ _ => (p =? peer) && (po =? off)
  | _ => false
  end.

Definition op_reads_payload (g owner off : nat) (op : coarse_op) : bool :=
  match op with
  | CLocalPhase reads _ _ _ => (g =? owner) && existsb (Nat.eqb off) reads
  | CRemoteCopy p po _ => (p =? owner) && (po =? off)
  | CRemoteAdd p po lo _ => ((p =? owner) && (po =? off)) || ((g =? owner) && (lo =? off))
  | CRemoteWrite _ lo _ => (g =? owner) && (lo =? off)
  | _ => false
  end.

Definition op_writes_payload (g owner off : nat) (op : coarse_op) : bool :=
  match op with
  | CLocalPhase _ writes _ _ => (g =? owner) && existsb (Nat.eqb off) writes
  | CRemoteCopy _ _ dst_off => (g =? owner) && (dst_off =? off)
  | CRemoteAdd _ _ _ dst_off => (g =? owner) && (dst_off =? off)
  | CRemoteWrite p _ dst_off => (p =? owner) && (dst_off =? off)
  | _ => false
  end.

Definition ops_payload_conflict (g1 : nat) (op1 : coarse_op)
    (g2 : nat) (op2 : coarse_op) (owner off : nat) : Prop :=
  (op_writes_payload g1 owner off op1 = true /\
   (op_reads_payload g2 owner off op2 = true \/ op_writes_payload g2 owner off op2 = true)) \/
  (op_reads_payload g1 owner off op1 = true /\
   op_writes_payload g2 owner off op2 = true).

(** ** 4. Coarse Sync-Point State Machine *)

Record coarse_state : Type := mk_coarse_state {
  cs_mem : nat -> nat;
  cs_sig : nat -> nat -> nat;
  cs_sig_scope : nat -> nat -> sync_scope;
  cs_acq : nat -> nat -> nat -> nat;
  cs_exited : nat -> bool;
  cs_fault : bool
}.

Definition coarse_init (m0 : nat -> nat) : coarse_state :=
  mk_coarse_state m0 (fun _ _ => 0) (fun _ _ => ScopeCta)
                  (fun _ _ _ => 0) (fun _ => false) false.

Inductive coarse_step (W S : nat) : coarse_state -> nat -> coarse_op -> coarse_state -> Prop :=
| CStepLocalPhase : forall st g reads writes stage is_async,
    g < W -> cs_exited st g = false ->
    Forall (fun o => o < S) reads ->
    Forall (fun o => o < S) writes ->
    let local_view := fun o => if existsb (Nat.eqb o) reads
                               then cs_mem st (sym_addr S g o) else 0 in
    coarse_step W S st g (CLocalPhase reads writes stage is_async)
      (mk_coarse_state
         (apply_local_writes S g (stage local_view) writes (cs_mem st))
         (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) (cs_fault st))
| CStepAsyncDrain : forall st g,
    g < W -> cs_exited st g = false ->
    coarse_step W S st g CAsyncDrain st
| CStepGpuSettle : forall st g kind ch ep,
    g < W -> cs_exited st g = false ->
    coarse_step W S st g (CGpuSettle kind ch ep) st
| CStepSysRelease : forall st g sc ch ep,
    g < W -> cs_exited st g = false ->
    coarse_step W S st g (CSysRelease sc ch ep)
      (mk_coarse_state (cs_mem st)
         (nat_upd2 (cs_sig st) g ch (Nat.max (cs_sig st g ch) ep))
         (scope_upd2 (cs_sig_scope st) g ch sc)
         (cs_acq st) (cs_exited st) (cs_fault st))
| CStepSysAcquire : forall st g sc peer ch ep,
    g < W -> peer < W -> cs_exited st g = false ->
    ep <= cs_sig st peer ch ->
    morally_strong (cs_sig_scope st peer ch) sc (gpu_agent peer 0 0) (gpu_agent g 0 0) ->
    coarse_step W S st g (CSysAcquire sc peer ch ep)
      (mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st)
         (nat_upd3 (cs_acq st) g peer ch (Nat.max (cs_acq st g peer ch) ep))
         (cs_exited st) (cs_fault st))
| CStepRemoteCopy : forall st g peer peer_off dst_off,
    g < W -> peer < W -> peer_off < S -> dst_off < S ->
    cs_exited st g = false ->
    coarse_step W S st g (CRemoteCopy peer peer_off dst_off)
      (mk_coarse_state
         (mem_upd (cs_mem st) (sym_addr S g dst_off) (cs_mem st (sym_addr S peer peer_off)))
         (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
         (cs_fault st || cs_exited st peer))
| CStepRemoteAdd : forall st g peer peer_off local_off dst_off,
    g < W -> peer < W -> peer_off < S -> local_off < S -> dst_off < S ->
    cs_exited st g = false ->
    coarse_step W S st g (CRemoteAdd peer peer_off local_off dst_off)
      (mk_coarse_state
         (mem_upd (cs_mem st) (sym_addr S g dst_off)
                  (cs_mem st (sym_addr S g local_off) + cs_mem st (sym_addr S peer peer_off)))
         (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
         (cs_fault st || cs_exited st peer))
| CStepRemoteWrite : forall st g peer local_off dst_off,
    g < W -> peer < W -> local_off < S -> dst_off < S ->
    cs_exited st g = false ->
    coarse_step W S st g (CRemoteWrite peer local_off dst_off)
      (mk_coarse_state
         (mem_upd (cs_mem st) (sym_addr S peer dst_off) (cs_mem st (sym_addr S g local_off)))
         (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st)
         (cs_fault st || cs_exited st peer))
| CStepExit : forall st g,
    g < W -> cs_exited st g = false ->
    coarse_step W S st g CExit
      (mk_coarse_state (cs_mem st) (cs_sig st) (cs_sig_scope st) (cs_acq st)
         (bool_upd1 (cs_exited st) g true) (cs_fault st)).

Inductive coarse_steps (W S : nat) : coarse_state -> list (nat * coarse_op) -> coarse_state -> Prop :=
| CStepsNil : forall st, coarse_steps W S st [] st
| CStepsCons : forall st0 g op st1 tr st2,
    coarse_step W S st0 g op st1 ->
    coarse_steps W S st1 tr st2 ->
    coarse_steps W S st0 ((g, op) :: tr) st2.

(** ** 5. Interleaved Program Execution *)

Record mgpu_protocol : Type := mk_mgpu_protocol {
  mp_world_size : nat;
  mp_buf_slots : nat;
  mp_num_channels : nat;
  mp_progs : list (list coarse_op)
}.

Definition mp_prog (P : mgpu_protocol) (g : nat) : list coarse_op :=
  nth g (mp_progs P) [].

Definition rem_init (P : mgpu_protocol) : nat -> list coarse_op :=
  fun g => mp_prog P g.

Definition rem_upd (rem : nat -> list coarse_op) (g : nat) (l : list coarse_op) : nat -> list coarse_op :=
  fun q => if q =? g then l else rem q.

Definition protocol_done (W : nat) (rem : nat -> list coarse_op) : Prop :=
  forall g, g < W -> rem g = [].

Inductive cprog_step (W S : nat) :
    (coarse_state * (nat -> list coarse_op)) -> (nat * coarse_op) ->
    (coarse_state * (nat -> list coarse_op)) -> Prop :=
| CProgStep : forall st rem g op rest st',
    g < W ->
    rem g = op :: rest ->
    coarse_step W S st g op st' ->
    cprog_step W S (st, rem) (g, op) (st', rem_upd rem g rest).

Inductive cprog_steps (W S : nat) :
    (coarse_state * (nat -> list coarse_op)) -> list (nat * coarse_op) ->
    (coarse_state * (nat -> list coarse_op)) -> Prop :=
| CPStepsNil : forall cfg, cprog_steps W S cfg [] cfg
| CPStepsCons : forall cfg0 ev cfg1 tr cfg2,
    cprog_step W S cfg0 ev cfg1 ->
    cprog_steps W S cfg1 tr cfg2 ->
    cprog_steps W S cfg0 (ev :: tr) cfg2.

(** ** 6. Semantic Protocol Obligations (Zero Mention of Any Static Checker)

    Hardware conformance premises in [PtxMultiGpuPremises.v] are gated ONLY on
    these ISA-level semantic properties, never on an opaque boolean checker.
    Layer 1 proves that [mgpu_protocol_ok rank P = true] implies [protocol_semantic_ok P]. *)

Definition ops_no_async (ops : list coarse_op) : Prop :=
  Forall (fun op => match op with CLocalPhase _ _ _ true => False | _ => True end) ops.

Definition protocol_no_async (P : mgpu_protocol) : Prop :=
  forall g, g < mp_world_size P -> ops_no_async (mp_prog P g).

Definition ops_sys_scoped (ops : list coarse_op) : Prop :=
  Forall (fun op =>
    match op with
    | CSysRelease sc _ _ | CSysAcquire sc _ _ _ => sc = ScopeSys
    | _ => True
    end) ops.

Fixpoint ops_settled_from (settled : nat -> bool) (ops : list coarse_op) : Prop :=
  match ops with
  | [] => True
  | CLocalPhase _ _ _ _ :: rest
  | CRemoteCopy _ _ _ :: rest
  | CRemoteAdd _ _ _ _ :: rest
  | CRemoteWrite _ _ _ :: rest => ops_settled_from (fun _ => false) rest
  | CGpuSettle _ ch _ :: rest => ops_settled_from (bool_upd1 settled ch true) rest
  | CSysRelease _ ch _ :: rest => settled ch = true /\ ops_settled_from settled rest
  | _ :: rest => ops_settled_from settled rest
  end.

Fixpoint ops_proxy_drained_from (dirty : bool) (ops : list coarse_op) : Prop :=
  match ops with
  | [] => dirty = false
  | CLocalPhase _ _ _ true :: rest => ops_proxy_drained_from true rest
  | CAsyncDrain :: rest => ops_proxy_drained_from false rest
  | CSysAcquire _ _ _ _ :: rest => ops_proxy_drained_from dirty rest
  | _ :: rest => dirty = false /\ ops_proxy_drained_from false rest
  end.

Fixpoint ops_monotone_epochs_from (ep : nat -> nat) (ops : list coarse_op) : Prop :=
  match ops with
  | [] => True
  | CSysRelease _ ch e :: rest =>
      ep ch < e /\ ops_monotone_epochs_from (nat_upd1 ep ch e) rest
  | _ :: rest => ops_monotone_epochs_from ep rest
  end.

Fixpoint no_touch_before_acquire (g off : nat) (sig_g : nat -> nat) (ops : list coarse_op) : Prop :=
  match ops with
  | [] => True
  | CSysAcquire ScopeSys peer ch ep :: rest =>
      if (peer =? g) && (sig_g ch <? ep) then True
      else no_touch_before_acquire g off sig_g rest
  | op :: rest =>
      op_touches_local_off off op = false /\ no_touch_before_acquire g off sig_g rest
  end.

Fixpoint no_remote_read_before_acquire (g peer off : nat) (sig_g : nat -> nat)
    (ops : list coarse_op) : Prop :=
  match ops with
  | [] => True
  | CSysAcquire ScopeSys p ch ep :: rest =>
      if (p =? g) && (sig_g ch <? ep) then True
      else no_remote_read_before_acquire g peer off sig_g rest
  | op :: rest =>
      op_remote_reads_target peer off op = false /\
      no_remote_read_before_acquire g peer off sig_g rest
  end.

Definition trace_cross_gpu_ordered (tr : list (nat * coarse_op)) (g1 g2 k1 k2 : nat) : Prop :=
  exists k_rel k_acq ch ep_rel ep_acq,
    k1 < k_rel /\ k_rel < k_acq /\ k_acq < k2 /\
    nth_error tr k_rel = Some (g1, CSysRelease ScopeSys ch ep_rel) /\
    nth_error tr k_acq = Some (g2, CSysAcquire ScopeSys g1 ch ep_acq).

Record protocol_semantic_ok (P : mgpu_protocol) : Prop := mk_protocol_semantic_ok {
  ps_dims_ok :
    1 <= mp_world_size P /\ 1 <= mp_buf_slots P /\ 1 <= mp_num_channels P /\
    length (mp_progs P) = mp_world_size P;
  ps_sys_scoped :
    forall g, g < mp_world_size P -> ops_sys_scoped (mp_prog P g);
  ps_settled :
    forall g, g < mp_world_size P -> ops_settled_from (fun _ => true) (mp_prog P g);
  ps_proxy_drained :
    forall g, g < mp_world_size P -> ops_proxy_drained_from false (mp_prog P g);
  ps_monotone_epochs :
    forall g, g < mp_world_size P -> ops_monotone_epochs_from (fun _ => 0) (mp_prog P g);
  ps_exit_safe :
    forall m0 tr st rem,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st, rem) ->
      cs_fault st = false;
  ps_drf_ra :
    forall m0 tr st rem g peer peer_off op_g rest_g,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st, rem) ->
      g < mp_world_size P -> peer <> g -> rem g = op_g :: rest_g ->
      (op_g = CRemoteCopy peer peer_off (match op_g with CRemoteCopy _ _ d => d | _ => 0 end) \/
       exists lo doff, op_g = CRemoteAdd peer peer_off lo doff) ->
      Forall (fun op_p => op_writes_off peer_off op_p = false) (rem peer);
  ps_push_drf_ra :
    forall m0 tr st rem g peer lo dst_off rest_g,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st, rem) ->
      g < mp_world_size P -> peer <> g ->
      rem g = CRemoteWrite peer lo dst_off :: rest_g ->
      no_touch_before_acquire g dst_off (cs_sig st g) (rem peer) /\
      (forall q, q < mp_world_size P -> q <> g ->
         Forall (fun op_q => op_remote_writes_target peer dst_off op_q = false) (rem q));
  ps_mixed_push_pull_drf_ra :
    forall m0 tr st rem g peer peer_off op_g rest_g,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st, rem) ->
      g < mp_world_size P -> rem g = op_g :: rest_g ->
      (op_remote_reads_target peer peer_off op_g = true ->
       forall q, q < mp_world_size P -> q <> g ->
         Forall (fun op_q => op_remote_writes_target peer peer_off op_q = false) (rem q)) /\
      (op_remote_writes_target peer peer_off op_g = true ->
       forall q, q < mp_world_size P -> q <> g ->
         no_remote_read_before_acquire g peer peer_off (cs_sig st g) (rem q));
  ps_cross_gpu_conflict_ordered :
    forall m0 tr st rem k1 k2 g1 op1 g2 op2 owner off,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st, rem) ->
      k1 < k2 ->
      nth_error tr k1 = Some (g1, op1) ->
      nth_error tr k2 = Some (g2, op2) ->
      g1 <> g2 ->
      ops_payload_conflict g1 op1 g2 op2 owner off ->
      trace_cross_gpu_ordered tr g1 g2 k1 k2
}.
