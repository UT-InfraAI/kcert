(** * Decidable Phase-Separated Atomic & TMA Reduce Protocol Checker
    Verifies staged GPU kernels using phase-separated atomic reductions and
    Hopper TMA Reduce epilogues:
    - Atomic split-K GEMM ([atom.global.add.{f32,s32}] + grid-exit fence),
    - Stream-K partial accumulation across CTAs,
    - Backward scatter-add into gradient reduction buffers,
    - Hopper TMA Reduce epilogues ([fence.proxy.async.shared::cta],
      [cp.reduce.async.bulk.tensor], [cp.async.bulk.wait_group.read 0] before
      shared-memory reuse, [cp.async.bulk.wait_group 0] before global epoch
      close, grid-exit fence).

    Proves universal soundness ([atomic_reduce_protocol_sound],
    [Closed under the global context]): if [atomic_reduce_protocol_ok arch caps p = true],
    then for EVERY branch and loop execution of [p]:
    1. No protocol error is ever raised,
    2. No regular read or write aliases any active reduction target before the
       closing barrier/fence, and no shared-memory write overwrites a buffer
       while async TMA Reduce reads are in flight ([ps_pending_tma_read = 0]),
    3. Every atomic / TMA reduce targets an active reduction region using its
       single designated compatible reduction operator with valid bounds,
       alignment, box extents ([4 <= box_d0 <= 256], [box_d0 * 4 <= size]),
       and target capability,
    4. Every TMA reduce is preceded by [fence.proxy.async.shared::cta] and
       drained by [cp.async.bulk.wait_group 0] before closing the global epoch,
    5. All reduction regions are closed and all TMA read and global bulk groups
       are drained at exit. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith
  NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AtomicReduction.
From Kcert.Spec.target Require Import Capabilities PtxAtomics.
From Kcert.Analyses.staged Require Import AtomicReductionTheory PtxAtomicsTheory.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

(** ** 1. Memory-domain equality and region compatibility helpers *)

Definition memory_domain_eqb (d1 d2 : memory_domain) : bool :=
  match d1, d2 with
  | GlobalDomain, GlobalDomain => true
  | WorkgroupDomain b1, WorkgroupDomain b2 => N.eqb b1 b2
  | PrivateDomain b1 t1, PrivateDomain b2 t2 => N.eqb b1 b2 && N.eqb t1 t2
  | _, _ => false
  end.

Lemma memory_domain_eqb_spec : forall d1 d2,
  memory_domain_eqb d1 d2 = true <-> d1 = d2.
Proof.
  intros [|b1|b1 t1] [|b2|b2 t2]; cbn; split; intro H;
    try reflexivity; try discriminate.
  - apply N.eqb_eq in H. subst. reflexivity.
  - inversion H. apply N.eqb_refl.
  - apply Bool.andb_true_iff in H as [Hb Ht].
    apply N.eqb_eq in Hb. apply N.eqb_eq in Ht. subst. reflexivity.
  - inversion H. rewrite !N.eqb_refl. reflexivity.
Qed.

Definition reduction_region_eqb (r1 r2 : reduction_region) : bool :=
  Nat.eqb (rr_alloc r1) (rr_alloc r2) &&
  Z.eqb (rr_offset r1) (rr_offset r2) &&
  Z.eqb (rr_length r1) (rr_length r2) &&
  atomic_op_eqb (rr_op r1) (rr_op r2) &&
  memory_domain_eqb (rr_scope r1) (rr_scope r2).

Lemma reduction_region_eqb_spec : forall r1 r2,
  reduction_region_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [a1 o1 l1 op1 s1] [a2 o2 l2 op2 s2].
  unfold reduction_region_eqb; cbn.
  rewrite !Bool.andb_true_iff, Nat.eqb_eq, !Z.eqb_eq, atomic_op_eqb_spec, memory_domain_eqb_spec.
  split; [intros [[[[-> ->] ->] ->] ->]; reflexivity | intro H; inversion H; repeat split].
Qed.

Fixpoint region_list_eqb (rs1 rs2 : list reduction_region) : bool :=
  match rs1, rs2 with
  | [], [] => true
  | r1 :: t1, r2 :: t2 => reduction_region_eqb r1 r2 && region_list_eqb t1 t2
  | _, _ => false
  end.

Lemma region_list_eqb_spec : forall rs1 rs2,
  region_list_eqb rs1 rs2 = true <-> rs1 = rs2.
Proof.
  induction rs1 as [|r1 t1 IH]; intros [|r2 t2]; cbn; split; intro H;
    try reflexivity; try discriminate.
  - apply Bool.andb_true_iff in H as [Hr Ht].
    apply reduction_region_eqb_spec in Hr.
    apply IH in Ht. subst. reflexivity.
  - inversion H; subst.
    apply Bool.andb_true_iff; split;
      [apply reduction_region_eqb_spec; reflexivity | apply IH; reflexivity].
Qed.

Definition reduction_region_validb (r : reduction_region) : bool :=
  (0 <=? rr_offset r) &&
  (0 <? rr_length r) &&
  (rr_offset r mod 4 =? 0) &&
  (rr_length r mod 4 =? 0) &&
  atomic_op_is_reduction (rr_op r).

(** Region [r1] does not overlap [r2] in byte addresses. *)
Definition regions_disjointb (r1 r2 : reduction_region) : bool :=
  negb (addr_overlaps_regionb (rr_alloc r1) (rr_offset r1) (rr_length r1) r2).

Definition region_disjoint_from_listb (r : reduction_region) (rs : list reduction_region) : bool :=
  forallb (regions_disjointb r) rs.

(** Find the unique active reduction region containing a byte range [(alloc, off, size)]. *)
Definition range_in_regionb (alloc : nat) (off size : Z) (r : reduction_region) : bool :=
  Nat.eqb alloc (rr_alloc r) &&
  (0 <? size) &&
  (rr_offset r <=? off) &&
  (off + size <=? rr_offset r + rr_length r).

Definition range_in_region (alloc : nat) (off size : Z) (r : reduction_region) : Prop :=
  alloc = rr_alloc r /\
  0 < size /\
  rr_offset r <= off /\
  off + size <= rr_offset r + rr_length r.

Lemma range_in_regionb_spec : forall alloc off size r,
  range_in_regionb alloc off size r = true <-> range_in_region alloc off size r.
Proof.
  intros. unfold range_in_regionb, range_in_region.
  rewrite !Bool.andb_true_iff, Nat.eqb_eq, Z.ltb_lt, !Z.leb_le. tauto.
Qed.

Fixpoint find_active_region (alloc : nat) (off size : Z)
    (active : list reduction_region) : option reduction_region :=
  match active with
  | [] => None
  | r :: rest =>
      if range_in_regionb alloc off size r then Some r
      else find_active_region alloc off size rest
  end.

Lemma find_active_region_some : forall alloc off size active r,
  find_active_region alloc off size active = Some r ->
  In r active /\ range_in_region alloc off size r.
Proof.
  induction active as [|h rest IH]; intros r H; cbn in H; [discriminate|].
  destruct (range_in_regionb alloc off size h) eqn:E.
  - inversion H; subst. split; [left; reflexivity | apply range_in_regionb_spec; exact E].
  - destruct (IH r H) as [Hin Hrng]. split; [right; exact Hin | exact Hrng].
Qed.

(** ** 2. Staged Atomic & TMA Reduce Kernel IR *)

Inductive staged_reduce_stmt :=
| SrNop
| SrOpenReduction (r : reduction_region)
| SrRegularRead (alloc : nat) (off size : Z)
| SrRegularWrite (dom : memory_domain) (alloc : nat) (off size : Z)
| SrAtomicUpdate (sp : ptx_atomic_space) (sc : ptx_atomic_scope)
                 (alloc : nat) (base off alloc_size : Z) (op : atomic_op)
| SrFenceProxyAsync
| SrTmaReduce (alloc : nat) (global_base global_stride smem_addr off size box_d0 : Z)
              (op : atomic_op)
| SrBulkWaitGroupRead0
| SrBulkWaitGroup0
| SrFenceClose (scope : memory_domain)
| SrSeq (s1 s2 : staged_reduce_stmt)
| SrIf (s_then s_else : staged_reduce_stmt)
| SrFor (body : staged_reduce_stmt).

(** ** 3. Protocol state, operational step semantics, and recorded safety trace *)

Record protocol_state := {
  ps_active : list reduction_region;
  ps_proxy_clean : bool;
  ps_pending_tma_read : nat;   (* in-flight TMA shared-memory reads; cleared by wait_group.read 0 or wait_group 0 *)
  ps_pending_tma_global : nat; (* in-flight TMA global reductions; cleared ONLY by wait_group 0 *)
}.

Definition protocol_state_init : protocol_state :=
  {| ps_active := [];
     ps_proxy_clean := true;
     ps_pending_tma_read := 0%nat;
     ps_pending_tma_global := 0%nat |}.

Definition protocol_state_eqb (s1 s2 : protocol_state) : bool :=
  region_list_eqb (ps_active s1) (ps_active s2) &&
  Bool.eqb (ps_proxy_clean s1) (ps_proxy_clean s2) &&
  Nat.eqb (ps_pending_tma_read s1) (ps_pending_tma_read s2) &&
  Nat.eqb (ps_pending_tma_global s1) (ps_pending_tma_global s2).

Lemma protocol_state_eqb_spec : forall s1 s2,
  protocol_state_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [a1 p1 r1 g1] [a2 p2 r2 g2]. unfold protocol_state_eqb; cbn.
  rewrite !Bool.andb_true_iff, region_list_eqb_spec, Bool.eqb_true_iff, !Nat.eqb_eq.
  split; [intros [[[-> ->] ->] ->]; reflexivity | intro H; inversion H; repeat split].
Qed.

(** Recorded protocol events for stating universal trace invariants. *)
Inductive protocol_trace_event :=
| PevRegularRead (active : list reduction_region) (alloc : nat) (off size : Z)
| PevRegularWrite (active : list reduction_region) (dom : memory_domain)
                  (alloc : nat) (off size : Z) (pending_tma_read : nat)
| PevAtomicUpdate (active : list reduction_region) (sp : ptx_atomic_space)
                  (sc : ptx_atomic_scope) (alloc : nat) (off : Z) (op : atomic_op)
                  (pending_tma_read : nat)
| PevTmaReduce (active : list reduction_region) (alloc : nat) (off size box_d0 : Z)
               (op : atomic_op) (proxy_clean : bool)
| PevFenceClose (scope : memory_domain) (pending_tma_global : nat).

Definition is_shared_domain (d : memory_domain) : bool :=
  match d with WorkgroupDomain _ => true | _ => false end.

Definition no_active_shared_regionb (rs : list reduction_region) : bool :=
  forallb (fun r => negb (is_shared_domain (rr_scope r))) rs.

(** Safety invariant satisfied by every primitive event in a valid trace. *)
Definition trace_event_safe (arch : string) (caps : target_capabilities)
    (ev : protocol_trace_event) : Prop :=
  match ev with
  | PevRegularRead active alloc off size =>
      0 < size /\ reduction_region_disjoint alloc off size active
  | PevRegularWrite active dom alloc off size pending_tma_read =>
      0 < size /\
      reduction_region_disjoint alloc off size active /\
      (is_shared_domain dom = true -> pending_tma_read = 0%nat)
  | PevAtomicUpdate active sp sc alloc off op pending_tma_read =>
      ptx_atom_arch_supportedb arch = true /\
      ptx_atom_scope_validb sp sc = true /\
      off mod 4 = 0 /\
      (sp = PtxShared -> pending_tma_read = 0%nat) /\
      exists r, In r active /\
        word_in_region alloc off r /\
        rr_offset r <= off /\
        off + 4 <= rr_offset r + rr_length r /\
        op = rr_op r /\
        ptx_space_matches_domain sp (rr_scope r) = true
  | PevTmaReduce active alloc off size box_d0 op proxy_clean =>
      ptx_tma_reduce_cap_okb caps arch = true /\
      ptx_tma_reduce_op_supportedb op = true /\
      proxy_clean = true /\
      (forall r0, In r0 active -> is_shared_domain (rr_scope r0) = false) /\
      off mod 16 = 0 /\
      4 <= box_d0 <= 256 /\
      (box_d0 * 4) mod 16 = 0 /\
      box_d0 * 4 <= size /\
      size mod 4 = 0 /\
      exists r, In r active /\
        range_in_region alloc off size r /\
        off + box_d0 * 4 <= rr_offset r + rr_length r /\
        op = rr_op r /\
        rr_scope r = GlobalDomain
  | PevFenceClose scope pending_tma_global =>
      scope = GlobalDomain -> pending_tma_global = 0%nat
  end.

Inductive protocol_error :=
| ErrInvalidRegion
| ErrRegionOverlap
| ErrRegularAliasesReduction
| ErrSmemWriteDuringTmaRead
| ErrAtomicTargetInvalid
| ErrTmaReduceInvalid
| ErrTmaPendingAtGlobalFence
| ErrUnclosedAtExit.

(** Single-step primitive protocol check and transition. *)
Definition step_primitive (arch : string) (caps : target_capabilities)
    (stmt : staged_reduce_stmt) (st : protocol_state)
    : sum protocol_error (protocol_state * list protocol_trace_event) :=
  match stmt with
  | SrNop => inr (st, [])
  | SrOpenReduction r =>
      if reduction_region_validb r then
        if region_disjoint_from_listb r (ps_active st) then
          inr ({| ps_active := r :: ps_active st;
                  ps_proxy_clean := ps_proxy_clean st;
                  ps_pending_tma_read := ps_pending_tma_read st;
                  ps_pending_tma_global := ps_pending_tma_global st |}, [])
        else inl ErrRegionOverlap
      else inl ErrInvalidRegion
  | SrRegularRead alloc off size =>
      if (0 <? size) && reduction_region_disjointb alloc off size (ps_active st) then
        inr (st, [PevRegularRead (ps_active st) alloc off size])
      else inl ErrRegularAliasesReduction
  | SrRegularWrite dom alloc off size =>
      if (0 <? size) && reduction_region_disjointb alloc off size (ps_active st) then
        if is_shared_domain dom && negb (Nat.eqb (ps_pending_tma_read st) 0%nat) then
          inl ErrSmemWriteDuringTmaRead
        else
          let clean' := if is_shared_domain dom then false else ps_proxy_clean st in
          inr ({| ps_active := ps_active st;
                  ps_proxy_clean := clean';
                  ps_pending_tma_read := ps_pending_tma_read st;
                  ps_pending_tma_global := ps_pending_tma_global st |},
               [PevRegularWrite (ps_active st) dom alloc off size (ps_pending_tma_read st)])
      else inl ErrRegularAliasesReduction
  | SrAtomicUpdate sp sc alloc base off alloc_size op =>
      match find_active_region alloc off 4 (ps_active st) with
      | None => inl ErrAtomicTargetInvalid
      | Some r =>
          let inst := {|
            pai_space := sp; pai_scope := sc; pai_sem := SemRelaxed;
            pai_op := op; pai_alloc := alloc; pai_base := base;
            pai_offset := off; pai_alloc_size := alloc_size;
            pai_domain := rr_scope r |} in
          if ptx_atom_inst_validb arch inst &&
             ptx_atom_targets_regionb inst r &&
             atomic_op_is_reduction op then
            if ptx_atomic_space_eqb sp PtxShared &&
               negb (Nat.eqb (ps_pending_tma_read st) 0%nat) then
              inl ErrSmemWriteDuringTmaRead
            else
              let clean' :=
                if ptx_atomic_space_eqb sp PtxShared then false else ps_proxy_clean st in
              inr ({| ps_active := ps_active st;
                      ps_proxy_clean := clean';
                      ps_pending_tma_read := ps_pending_tma_read st;
                      ps_pending_tma_global := ps_pending_tma_global st |},
                   [PevAtomicUpdate (ps_active st) sp sc alloc off op (ps_pending_tma_read st)])
          else inl ErrAtomicTargetInvalid
      end
  | SrFenceProxyAsync =>
      inr ({| ps_active := ps_active st;
              ps_proxy_clean := true;
              ps_pending_tma_read := ps_pending_tma_read st;
              ps_pending_tma_global := ps_pending_tma_global st |}, [])
  | SrTmaReduce alloc gbase gstride smem off size box_d0 op =>
      match find_active_region alloc off size (ps_active st) with
      | None => inl ErrTmaReduceInvalid
      | Some r =>
          if ptx_tma_reduce_cap_okb caps arch &&
             ptx_tma_reduce_op_supportedb op &&
             atomic_op_eqb op (rr_op r) &&
             memory_domain_eqb (rr_scope r) GlobalDomain &&
             (0 <=? gbase) && (gbase mod 16 =? 0) &&
             (0 <? gstride) && (gstride mod 16 =? 0) &&
             (0 <=? smem) && (smem mod 16 =? 0) &&
             (off mod 16 =? 0) &&
             (4 <=? box_d0) && (box_d0 <=? 256) &&
             ((box_d0 * 4) mod 16 =? 0) &&
             (box_d0 * 4 <=? size) && (size mod 4 =? 0) &&
             no_active_shared_regionb (ps_active st) &&
             ps_proxy_clean st then
            inr ({| ps_active := ps_active st;
                    ps_proxy_clean := ps_proxy_clean st;
                    ps_pending_tma_read := S (ps_pending_tma_read st);
                    ps_pending_tma_global := S (ps_pending_tma_global st) |},
                 [PevTmaReduce (ps_active st) alloc off size box_d0 op (ps_proxy_clean st)])
          else inl ErrTmaReduceInvalid
      end
  | SrBulkWaitGroupRead0 =>
      inr ({| ps_active := ps_active st;
              ps_proxy_clean := ps_proxy_clean st;
              ps_pending_tma_read := 0%nat;
              ps_pending_tma_global := ps_pending_tma_global st |}, [])
  | SrBulkWaitGroup0 =>
      inr ({| ps_active := ps_active st;
              ps_proxy_clean := ps_proxy_clean st;
              ps_pending_tma_read := 0%nat;
              ps_pending_tma_global := 0%nat |}, [])
  | SrFenceClose scope =>
      if memory_domain_eqb scope GlobalDomain &&
         negb (Nat.eqb (ps_pending_tma_global st) 0%nat) then
        inl ErrTmaPendingAtGlobalFence
      else
        let remaining := filter (fun r => negb (memory_domain_eqb (rr_scope r) scope))
                                (ps_active st) in
        inr ({| ps_active := remaining;
                ps_proxy_clean := ps_proxy_clean st;
                ps_pending_tma_read := ps_pending_tma_read st;
                ps_pending_tma_global := ps_pending_tma_global st |},
             [PevFenceClose scope (ps_pending_tma_global st)])
  | SrSeq _ _ | SrIf _ _ | SrFor _ => inr (st, [])
  end.

(** Non-deterministic execution outcomes for arbitrary branches and arbitrary
    loop trip counts [n >= 0]. *)
Inductive exec_outcome :=
| ExecOk (st' : protocol_state) (trace : list protocol_trace_event)
| ExecErr (err : protocol_error).

Inductive exec_stmt (arch : string) (caps : target_capabilities)
    : staged_reduce_stmt -> protocol_state -> exec_outcome -> Prop :=
| ExecPrimOk : forall s st st' tr,
    match s with SrSeq _ _ | SrIf _ _ | SrFor _ => False | _ => True end ->
    step_primitive arch caps s st = inr (st', tr) ->
    exec_stmt arch caps s st (ExecOk st' tr)
| ExecPrimErr : forall s st err,
    match s with SrSeq _ _ | SrIf _ _ | SrFor _ => False | _ => True end ->
    step_primitive arch caps s st = inl err ->
    exec_stmt arch caps s st (ExecErr err)
| ExecSeqOk : forall s1 s2 st st1 tr1 st2 tr2,
    exec_stmt arch caps s1 st (ExecOk st1 tr1) ->
    exec_stmt arch caps s2 st1 (ExecOk st2 tr2) ->
    exec_stmt arch caps (SrSeq s1 s2) st (ExecOk st2 (tr1 ++ tr2))
| ExecSeqErr1 : forall s1 s2 st err,
    exec_stmt arch caps s1 st (ExecErr err) ->
    exec_stmt arch caps (SrSeq s1 s2) st (ExecErr err)
| ExecSeqErr2 : forall s1 s2 st st1 tr1 err,
    exec_stmt arch caps s1 st (ExecOk st1 tr1) ->
    exec_stmt arch caps s2 st1 (ExecErr err) ->
    exec_stmt arch caps (SrSeq s1 s2) st (ExecErr err)
| ExecIfThen : forall s1 s2 st out,
    exec_stmt arch caps s1 st out ->
    exec_stmt arch caps (SrIf s1 s2) st out
| ExecIfElse : forall s1 s2 st out,
    exec_stmt arch caps s2 st out ->
    exec_stmt arch caps (SrIf s1 s2) st out
| ExecForZero : forall body st,
    exec_stmt arch caps (SrFor body) st (ExecOk st [])
| ExecForStepOk : forall body st st1 tr1 st2 tr2,
    exec_stmt arch caps body st (ExecOk st1 tr1) ->
    exec_stmt arch caps (SrFor body) st1 (ExecOk st2 tr2) ->
    exec_stmt arch caps (SrFor body) st (ExecOk st2 (tr1 ++ tr2))
| ExecForStepErr1 : forall body st err,
    exec_stmt arch caps body st (ExecErr err) ->
    exec_stmt arch caps (SrFor body) st (ExecErr err)
| ExecForStepErr2 : forall body st st1 tr1 err,
    exec_stmt arch caps body st (ExecOk st1 tr1) ->
    exec_stmt arch caps (SrFor body) st1 (ExecErr err) ->
    exec_stmt arch caps (SrFor body) st (ExecErr err).

(** ** 4. Decidable static protocol checker *)

Fixpoint check_reduce_stmt (arch : string) (caps : target_capabilities)
    (stmt : staged_reduce_stmt) (st : protocol_state) : option protocol_state :=
  match stmt with
  | SrSeq s1 s2 =>
      match check_reduce_stmt arch caps s1 st with
      | Some st1 => check_reduce_stmt arch caps s2 st1
      | None => None
      end
  | SrIf s1 s2 =>
      match check_reduce_stmt arch caps s1 st, check_reduce_stmt arch caps s2 st with
      | Some st1, Some st2 => if protocol_state_eqb st1 st2 then Some st1 else None
      | _, _ => None
      end
  | SrFor body =>
      match check_reduce_stmt arch caps body st with
      | Some st1 => if protocol_state_eqb st1 st then Some st else None
      | None => None
      end
  | prim =>
      match step_primitive arch caps prim st with
      | inr (st', _) => Some st'
      | inl _ => None
      end
  end.

Definition protocol_exit_cleanb (st : protocol_state) : bool :=
  match ps_active st with
  | [] => Nat.eqb (ps_pending_tma_read st) 0%nat &&
          Nat.eqb (ps_pending_tma_global st) 0%nat
  | _ => false
  end.

(** Top-level decidable protocol checker for a staged kernel [p]. *)
Definition atomic_reduce_protocol_ok (arch : string) (caps : target_capabilities)
    (p : staged_reduce_stmt) : bool :=
  match check_reduce_stmt arch caps p protocol_state_init with
  | Some st_end => protocol_exit_cleanb st_end
  | None => false
  end.

(** ** 5. Soundness proof *)

Lemma step_primitive_trace_safe : forall arch caps s st st' tr,
  step_primitive arch caps s st = inr (st', tr) ->
  Forall (trace_event_safe arch caps) tr.
Proof.
  intros arch caps s st st' tr Hstep.
  destruct s; cbn in Hstep;
    try (inversion Hstep; subst; constructor).
  - (* SrOpenReduction *)
    destruct (reduction_region_validb r); [|discriminate].
    destruct (region_disjoint_from_listb r (ps_active st)); [|discriminate].
    inversion Hstep; subst; constructor.
  - (* SrRegularRead *)
    destruct ((0 <? size) && reduction_region_disjointb alloc off size (ps_active st)) eqn:E;
      [|discriminate].
    inversion Hstep; subst.
    apply Bool.andb_true_iff in E as [Hsz Hdisj].
    apply Z.ltb_lt in Hsz. apply reduction_region_disjointb_spec in Hdisj.
    constructor; [split; assumption | constructor].
  - (* SrRegularWrite *)
    destruct ((0 <? size) && reduction_region_disjointb alloc off size (ps_active st)) eqn:E;
      [|discriminate].
    destruct (is_shared_domain dom && negb (Nat.eqb (ps_pending_tma_read st) 0%nat)) eqn:Esmem;
      [discriminate|].
    inversion Hstep; subst.
    apply Bool.andb_true_iff in E as [Hsz Hdisj].
    apply Z.ltb_lt in Hsz. apply reduction_region_disjointb_spec in Hdisj.
    constructor; [|constructor].
    split; [exact Hsz | split; [exact Hdisj |]].
    intro Hsh. rewrite Hsh in Esmem. cbn in Esmem.
    rewrite Bool.negb_false_iff, Nat.eqb_eq in Esmem. exact Esmem.
  - (* SrAtomicUpdate *)
    destruct (find_active_region alloc off 4 (ps_active st)) as [r|] eqn:Hfind;
      [|discriminate].
    destruct (ptx_atom_inst_validb arch _ && ptx_atom_targets_regionb _ r &&
              atomic_op_is_reduction op) eqn:E; [|discriminate].
    destruct (ptx_atomic_space_eqb sp PtxShared &&
              negb (Nat.eqb (ps_pending_tma_read st) 0%nat)) eqn:Esmem; [discriminate|].
    inversion Hstep; subst.
    apply Bool.andb_true_iff in E as [E1 _].
    apply Bool.andb_true_iff in E1 as [Hv Htgt].
    apply ptx_atom_inst_validb_spec in Hv.
    destruct Hv as [Harch [_ [Hsc [_ [_ [_ [_ Hoff4]]]]]]].
    apply ptx_atom_targets_regionb_spec in Htgt as [Hword [Hop Hsp]].
    apply find_active_region_some in Hfind as [Hrin [_ [_ [Hlo Hhi]]]].
    cbn in *.
    constructor; [|constructor].
    split; [exact Harch | split; [exact Hsc | split; [exact Hoff4 | split]]].
    + intro Hsp_sh. subst sp. cbn in Esmem.
      rewrite Bool.negb_false_iff, Nat.eqb_eq in Esmem. exact Esmem.
    + exists r. split; [exact Hrin | split; [exact Hword | split; [exact Hlo | split; [exact Hhi | split; [exact Hop | exact Hsp]]]]].
  - (* SrTmaReduce *)
    destruct (find_active_region alloc off size (ps_active st)) as [r|] eqn:Hfind;
      [|discriminate].
    destruct (ptx_tma_reduce_cap_okb caps arch &&
              ptx_tma_reduce_op_supportedb op &&
              atomic_op_eqb op (rr_op r) &&
              memory_domain_eqb (rr_scope r) GlobalDomain &&
              (0 <=? global_base) && (global_base mod 16 =? 0) &&
              (0 <? global_stride) && (global_stride mod 16 =? 0) &&
              (0 <=? smem_addr) && (smem_addr mod 16 =? 0) &&
              (off mod 16 =? 0) &&
              (4 <=? box_d0) && (box_d0 <=? 256) &&
              ((box_d0 * 4) mod 16 =? 0) &&
              (box_d0 * 4 <=? size) && (size mod 4 =? 0) &&
              no_active_shared_regionb (ps_active st) &&
              ps_proxy_clean st) eqn:E; [|discriminate].
    inversion Hstep; subst.
    rewrite !Bool.andb_true_iff in E.
    destruct E as [[[[[[[[[[[[[[[[[Hcap Hop_sup] Hop_eq] Hdom] _] _] _] _] _] _] Hoff16] Hd0_lo] Hd0_hi] Hd0_mod] Hsz_ge] Hsz4] Hnosh] Hclean].
    apply atomic_op_eqb_spec in Hop_eq.
    apply memory_domain_eqb_spec in Hdom.
    apply Z.eqb_eq in Hoff16.
    apply Z.leb_le in Hd0_lo.
    apply Z.leb_le in Hd0_hi.
    apply Z.eqb_eq in Hd0_mod.
    apply Z.leb_le in Hsz_ge.
    apply Z.eqb_eq in Hsz4.
    apply find_active_region_some in Hfind as [Hrin Hrng].
    destruct Hrng as [Ha [Hsz_pos [Hlo Hhi]]].
    assert (Hnosh_prop : forall r0, In r0 (ps_active st) -> is_shared_domain (rr_scope r0) = false).
    { intros r0 Hr0. unfold no_active_shared_regionb in Hnosh.
      rewrite forallb_forall in Hnosh. specialize (Hnosh r0 Hr0).
      rewrite Bool.negb_true_iff in Hnosh. exact Hnosh. }
    constructor; [|constructor].
    split; [exact Hcap | split; [exact Hop_sup | split; [exact Hclean |
      split; [exact Hnosh_prop |
      split; [exact Hoff16 | split; [split; assumption |
      split; [exact Hd0_mod | split; [exact Hsz_ge | split; [exact Hsz4 |]]]]]]]]].
    exists r. repeat split; try assumption; try lia.
  - (* SrFenceClose *)
    destruct (memory_domain_eqb scope GlobalDomain &&
              negb (Nat.eqb (ps_pending_tma_global st) 0%nat)) eqn:E; [discriminate|].
    inversion Hstep; subst.
    constructor; [|constructor].
    cbn. intro Hglob. subst scope. cbn in E.
    rewrite Bool.negb_false_iff, Nat.eqb_eq in E. exact E.
Qed.

Lemma check_reduce_stmt_sound : forall arch caps s st st_chk out,
  check_reduce_stmt arch caps s st = Some st_chk ->
  exec_stmt arch caps s st out ->
  exists tr, out = ExecOk st_chk tr /\ Forall (trace_event_safe arch caps) tr.
Proof.
  intros arch caps s st st_chk out Hchk Hexec.
  revert st_chk Hchk.
  induction Hexec; intros st_chk Hchk.
  - (* ExecPrimOk *)
    destruct s; try contradiction; cbn [check_reduce_stmt] in Hchk; rewrite H0 in Hchk;
      inversion Hchk; subst; exists tr;
      (split; [reflexivity | eapply step_primitive_trace_safe; exact H0]).
  - (* ExecPrimErr *)
    destruct s; try contradiction; cbn [check_reduce_stmt] in Hchk; rewrite H0 in Hchk; discriminate.
  - (* ExecSeqOk *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps s1 st) as [st1'|] eqn:E1; [|discriminate].
    destruct (IHHexec1 st1' eq_refl) as [tr1' [Heq1 Hsafe1]].
    inversion Heq1; subst st1' tr1'.
    destruct (IHHexec2 st_chk Hchk) as [tr2' [Heq2 Hsafe2]].
    inversion Heq2; subst st_chk tr2'.
    exists (tr1 ++ tr2). split; [reflexivity | apply Forall_app; split; assumption].
  - (* ExecSeqErr1 *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps s1 st) as [st1'|] eqn:E1; [|discriminate].
    destruct (IHHexec st1' eq_refl) as [tr1 [Hbad _]]. discriminate.
  - (* ExecSeqErr2 *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps s1 st) as [st1'|] eqn:E1; [|discriminate].
    destruct (IHHexec1 st1' eq_refl) as [tr1' [Heq1 _]].
    inversion Heq1; subst st1'.
    destruct (IHHexec2 st_chk Hchk) as [tr2 [Hbad _]]. discriminate.
  - (* ExecIfThen *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps s1 st) as [st1|] eqn:E1; [|discriminate].
    destruct (check_reduce_stmt arch caps s2 st) as [st2|] eqn:E2; [|discriminate].
    destruct (protocol_state_eqb st1 st2) eqn:Eeq; [|discriminate].
    inversion Hchk; subst st_chk.
    apply IHHexec. reflexivity.
  - (* ExecIfElse *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps s1 st) as [st1|] eqn:E1; [|discriminate].
    destruct (check_reduce_stmt arch caps s2 st) as [st2|] eqn:E2; [|discriminate].
    destruct (protocol_state_eqb st1 st2) eqn:Eeq; [|discriminate].
    apply protocol_state_eqb_spec in Eeq.
    inversion Hchk; subst st_chk st1.
    apply IHHexec. reflexivity.
  - (* ExecForZero *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps body st) as [st1|] eqn:Eb; [|discriminate].
    destruct (protocol_state_eqb st1 st) eqn:Eeq; [|discriminate].
    inversion Hchk; subst st_chk.
    exists []. split; [reflexivity | constructor].
  - (* ExecForStepOk *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps body st) as [st1'|] eqn:Eb; [|discriminate].
    destruct (protocol_state_eqb st1' st) eqn:Eeq; [|discriminate].
    apply protocol_state_eqb_spec in Eeq. subst st1'.
    inversion Hchk; subst st_chk.
    destruct (IHHexec1 st eq_refl) as [tr1' [Heq1 Hsafe1]].
    inversion Heq1; subst st1 tr1'.
    assert (Hchk_loop : check_reduce_stmt arch caps (SrFor body) st = Some st).
    { cbn. rewrite Eb.
      assert (Hrefl : protocol_state_eqb st st = true) by (apply protocol_state_eqb_spec; reflexivity).
      rewrite Hrefl. reflexivity. }
    destruct (IHHexec2 st Hchk_loop) as [tr2' [Heq2 Hsafe2]].
    inversion Heq2; subst st2 tr2'.
    exists (tr1 ++ tr2). split; [reflexivity | apply Forall_app; split; assumption].
  - (* ExecForStepErr1 *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps body st) as [st1'|] eqn:Eb; [|discriminate].
    destruct (protocol_state_eqb st1' st) eqn:Eeq; [|discriminate].
    destruct (IHHexec st1' eq_refl) as [tr1 [Hbad _]]. discriminate.
  - (* ExecForStepErr2 *)
    cbn in Hchk.
    destruct (check_reduce_stmt arch caps body st) as [st1'|] eqn:Eb; [|discriminate].
    destruct (protocol_state_eqb st1' st) eqn:Eeq; [|discriminate].
    apply protocol_state_eqb_spec in Eeq. subst st1'.
    destruct (IHHexec1 st eq_refl) as [tr1' [Heq1 _]].
    inversion Heq1; subst st1.
    assert (Hchk_loop : check_reduce_stmt arch caps (SrFor body) st = Some st).
    { cbn. rewrite Eb.
      assert (Hrefl : protocol_state_eqb st st = true) by (apply protocol_state_eqb_spec; reflexivity).
      rewrite Hrefl. reflexivity. }
    destruct (IHHexec2 st Hchk_loop) as [tr2 [Hbad _]]. discriminate.
Qed.

(** Universal Soundness Theorem for the Staged Atomic & TMA Reduce Protocol Checker:
    If [atomic_reduce_protocol_ok arch caps p = true], then for EVERY execution
    outcome [out] of [p] (across any branch choices and any loop trip counts):
    1. [out] is [ExecOk st_end tr] (never [ExecErr]),
    2. Every regular read/write in [tr] is disjoint from all active reduction
       regions at that step, and every shared-memory write occurs only when
       [ps_pending_tma_read = 0],
    3. Every atomic / TMA reduce targets an active reduction region with its
       single compatible operator, valid bounds, valid alignment, valid box
       dimensions/footprint, and valid target capability,
    4. Every TMA reduce occurs with a clean async proxy fence and is drained
       by [SrBulkWaitGroup0] before any global closing fence,
    5. At exit, [ps_active st_end = []], [ps_pending_tma_read st_end = 0], and
       [ps_pending_tma_global st_end = 0]. *)
Theorem atomic_reduce_protocol_sound :
  forall arch caps p out,
    atomic_reduce_protocol_ok arch caps p = true ->
    exec_stmt arch caps p protocol_state_init out ->
    exists st_end tr,
      out = ExecOk st_end tr /\
      ps_active st_end = [] /\
      ps_pending_tma_read st_end = 0%nat /\
      ps_pending_tma_global st_end = 0%nat /\
      Forall (trace_event_safe arch caps) tr.
Proof.
  intros arch caps p out Hok Hexec.
  unfold atomic_reduce_protocol_ok in Hok.
  destruct (check_reduce_stmt arch caps p protocol_state_init) as [st_end|] eqn:Hchk;
    [|discriminate].
  destruct (check_reduce_stmt_sound arch caps p protocol_state_init st_end out Hchk Hexec)
    as [tr [Hout Hsafe]].
  unfold protocol_exit_cleanb in Hok.
  destruct (ps_active st_end) eqn:Hact; [|discriminate].
  apply Bool.andb_true_iff in Hok as [Hrd Hgl].
  apply Nat.eqb_eq in Hrd. apply Nat.eqb_eq in Hgl.
  exists st_end, tr. repeat split; assumption.
Qed.

(** ** 6. Executable verification of canonical staged kernels and negative controls *)

Definition sm80_caps : target_capabilities :=
  no_target_capabilities "sm_80"%string.

Definition sm90a_tma_caps : target_capabilities :=
  {| capability_architecture := "sm_90a"%string;
     capability_dp4a := true;
     capability_readonly_cache := true;
     capability_ordered_shared_tree := true;
     capability_tf32_mma_m16n8k8 := true;
     capability_f16_mma_m16n8k16 := true;
     capability_bf16_mma_m16n8k16 := true;
     capability_bf16_wgmma := true;
     capability_fp8_wgmma := true;
     capability_mma_policy_profiles := [];
     capability_wgmma := true;
     capability_tma_bulk_tensor := true;
     capability_mbarrier := true;
     capability_clusters := true;
     capability_stmatrix := true;
     capability_redux_sync := true;
     capability_fp16_wgmma := true;
     capability_native_optin_workgroup_bytes := 232448 |}.

(** 1) Atomic split-K GEMM (FP32 global accumulation into buffer 2, inputs 0 and 1). *)
Definition splitk_out_region : reduction_region :=
  {| rr_alloc := 2%nat; rr_offset := 0; rr_length := 4096;
     rr_op := AtomAddF32; rr_scope := GlobalDomain |}.

Definition example_splitk_gemm_f32 : staged_reduce_stmt :=
  SrSeq (SrOpenReduction splitk_out_region)
  (SrSeq (SrFor (SrSeq (SrRegularRead 0%nat 0 256)
                (SrSeq (SrRegularRead 1%nat 0 256)
                       (SrAtomicUpdate PtxGlobal ScopeGpu 2%nat 0 64 4096 AtomAddF32))))
  (SrSeq (SrFenceClose GlobalDomain)
         (SrRegularRead 2%nat 64 4))).

Theorem example_splitk_gemm_f32_ok :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps example_splitk_gemm_f32 = true.
Proof. reflexivity. Qed.

(** 2) Stream-K partial accumulation (signed 32-bit exact integer reduction + fence). *)
Definition streamk_tile_region : reduction_region :=
  {| rr_alloc := 3%nat; rr_offset := 0; rr_length := 1024;
     rr_op := AtomAddI32; rr_scope := GlobalDomain |}.

Definition example_streamk_partial_s32 : staged_reduce_stmt :=
  SrSeq (SrOpenReduction streamk_tile_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 10%nat 0 256)
  (SrSeq (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 0 1024 AtomAddI32)
  (SrSeq (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 4 1024 AtomAddI32)
  (SrSeq (SrFenceClose GlobalDomain)
         (SrRegularRead 3%nat 0 8))))).

Theorem example_streamk_partial_s32_ok :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps example_streamk_partial_s32 = true.
Proof. reflexivity. Qed.

(** 3) Backward scatter-add with conditional index guard into grad buffer 4. *)
Definition scatter_grad_region : reduction_region :=
  {| rr_alloc := 4%nat; rr_offset := 0; rr_length := 8192;
     rr_op := AtomAddF32; rr_scope := GlobalDomain |}.

Definition example_backward_scatter_add : staged_reduce_stmt :=
  SrSeq (SrOpenReduction scatter_grad_region)
  (SrSeq (SrRegularRead 5%nat 0 128)
  (SrSeq (SrIf (SrAtomicUpdate PtxGlobal ScopeGpu 4%nat 0 128 8192 AtomAddF32)
               SrNop)
  (SrSeq (SrFenceClose GlobalDomain)
         (SrRegularRead 4%nat 128 4)))).

Theorem example_backward_scatter_add_ok :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps example_backward_scatter_add = true.
Proof. reflexivity. Qed.

(** 4) Hopper TMA Reduce epilogue ([sm_90a]): smem staging -> proxy fence ->
       [cp.reduce.async.bulk.tensor] -> [wait_group 0] -> grid-exit fence. *)
Definition hopper_tma_out_region : reduction_region :=
  {| rr_alloc := 6%nat; rr_offset := 0; rr_length := 16384;
     rr_op := AtomAddF32; rr_scope := GlobalDomain |}.

Definition example_hopper_tma_reduce_epilogue : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
  (SrSeq (SrFenceClose GlobalDomain)
         (SrRegularRead 6%nat 0 64)))))).

Theorem example_hopper_tma_reduce_epilogue_ok :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps example_hopper_tma_reduce_epilogue = true.
Proof. reflexivity. Qed.

(** 5) Hopper two-epoch pipelined TMA Reduce epilogue using [wait_group.read 0]
       to safely reuse shared memory while epoch 1's global write is in flight,
       followed by [wait_group 0] before closing the global epoch. *)
Definition example_hopper_tma_reduce_two_epoch_pipelined : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroupRead0
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
  (SrSeq (SrFenceClose GlobalDomain)
         (SrRegularRead 6%nat 0 64)))))))))).

Theorem example_hopper_tma_reduce_two_epoch_pipelined_ok :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    example_hopper_tma_reduce_two_epoch_pipelined = true.
Proof. reflexivity. Qed.

(** Negative control 1: regular read overlapping active reduction buffer before fence. *)
Definition neg_regular_read_during_reduction : staged_reduce_stmt :=
  SrSeq (SrOpenReduction streamk_tile_region)
  (SrSeq (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 0 1024 AtomAddI32)
  (SrSeq (SrRegularRead 3%nat 0 4)
         (SrFenceClose GlobalDomain))).

Theorem neg_regular_read_during_reduction_rejected :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps neg_regular_read_during_reduction = false.
Proof. reflexivity. Qed.

(** Negative control 2: incompatible atomic operator mixing (Max on Add region). *)
Definition neg_incompatible_op_mixing : staged_reduce_stmt :=
  SrSeq (SrOpenReduction streamk_tile_region)
  (SrSeq (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 0 1024 AtomAddI32)
  (SrSeq (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 0 1024 AtomMaxI32)
         (SrFenceClose GlobalDomain))).

Theorem neg_incompatible_op_mixing_rejected :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps neg_incompatible_op_mixing = false.
Proof. reflexivity. Qed.

(** Negative control 3: Hopper TMA Reduce missing [cp.async.bulk.wait_group 0]. *)
Definition neg_tma_reduce_without_wait_group : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
         (SrFenceClose GlobalDomain)))).

Theorem neg_tma_reduce_without_wait_group_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps neg_tma_reduce_without_wait_group = false.
Proof. reflexivity. Qed.

(** Negative control 4: Hopper TMA Reduce missing [fence.proxy.async.shared::cta]. *)
Definition neg_tma_reduce_without_proxy_fence : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain)))).

Theorem neg_tma_reduce_without_proxy_fence_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps neg_tma_reduce_without_proxy_fence = false.
Proof. reflexivity. Qed.

(** Negative control 5: Hopper TMA Reduce attempted on [sm_80]. *)
Theorem neg_tma_reduce_on_sm80_rejected :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps example_hopper_tma_reduce_epilogue = false.
Proof. reflexivity. Qed.

(** Negative control 6: Unclosed reduction epoch at kernel exit. *)
Definition neg_unclosed_reduction_epoch : staged_reduce_stmt :=
  SrSeq (SrOpenReduction streamk_tile_region)
        (SrAtomicUpdate PtxGlobal ScopeGpu 3%nat 0 0 1024 AtomAddI32).

Theorem neg_unclosed_reduction_epoch_rejected :
  atomic_reduce_protocol_ok "sm_80"%string sm80_caps neg_unclosed_reduction_epoch = false.
Proof. reflexivity. Qed.

(** Negative control 7: Shared-memory overwrite while async TMA Reduce read is
    still in flight (missing [cp.async.bulk.wait_group.read 0] before reuse). *)
Definition neg_smem_overwrite_during_tma_read : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain)))))).

Theorem neg_smem_overwrite_during_tma_read_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_smem_overwrite_during_tma_read = false.
Proof. reflexivity. Qed.

(** Negative control 8: [cp.async.bulk.wait_group.read 0] alone does not drain
    in-flight TMA global writes before [SrFenceClose GlobalDomain]. *)
Definition neg_tma_wait_read_without_global_wait : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroupRead0
         (SrFenceClose GlobalDomain))))).

Theorem neg_tma_wait_read_without_global_wait_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_tma_wait_read_without_global_wait = false.
Proof. reflexivity. Qed.

(** Negative control 9: Undersized TMA footprint ([size = 1] with [box_d0 = 64]). *)
Definition neg_tma_reduce_undersized_footprint : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1 64 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain))))).

Theorem neg_tma_reduce_undersized_footprint_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_tma_reduce_undersized_footprint = false.
Proof. reflexivity. Qed.

(** Negative control 10: Oversized TMA box dimension ([box_d0 = 260 > 256]). *)
Definition neg_tma_reduce_oversized_box : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 2048)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 1040 0 0 2048 260 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain))))).

Theorem neg_tma_reduce_oversized_box_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_tma_reduce_oversized_box = false.
Proof. reflexivity. Qed.

Definition smem_red_region : reduction_region :=
  {| rr_alloc := 20%nat; rr_offset := 0; rr_length := 1024;
     rr_op := AtomAddI32; rr_scope := WorkgroupDomain 0%N |}.

(** Negative control 11: [atom.shared] mutating shared memory while an async
    TMA Reduce read is in flight (must wait on [cp.async.bulk.wait_group.read 0]). *)
Definition neg_shared_atomic_during_tma_read : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrRegularWrite (WorkgroupDomain 0%N) 20%nat 0 1024)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq (SrOpenReduction smem_red_region)
  (SrSeq (SrAtomicUpdate PtxShared ScopeCta 20%nat 0 0 1024 AtomAddI32)
  (SrSeq (SrFenceClose (WorkgroupDomain 0%N))
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain)))))))).

Theorem neg_shared_atomic_during_tma_read_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_shared_atomic_during_tma_read = false.
Proof. reflexivity. Qed.

(** Negative control 12: [atom.shared] writes shared memory on the generic proxy
    without issuing [fence.proxy.async.shared::cta] before [SrTmaReduce]. *)
Definition neg_shared_atomic_without_proxy_fence : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrOpenReduction smem_red_region)
  (SrSeq (SrAtomicUpdate PtxShared ScopeCta 20%nat 0 0 1024 AtomAddI32)
  (SrSeq (SrFenceClose (WorkgroupDomain 0%N))
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
         (SrFenceClose GlobalDomain)))))).

Theorem neg_shared_atomic_without_proxy_fence_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_shared_atomic_without_proxy_fence = false.
Proof. reflexivity. Qed.

(** Negative control 13: [SrTmaReduce] issued while a shared-memory reduction
    region is still open (missing closing [bar.sync] before TMA reads SMEM). *)
Definition neg_tma_reduce_with_open_shared_region : staged_reduce_stmt :=
  SrSeq (SrOpenReduction hopper_tma_out_region)
  (SrSeq (SrOpenReduction smem_red_region)
  (SrSeq (SrAtomicUpdate PtxShared ScopeCta 20%nat 0 0 1024 AtomAddI32)
  (SrSeq SrFenceProxyAsync
  (SrSeq (SrTmaReduce 6%nat 0 256 0 0 1024 16 AtomAddF32)
  (SrSeq SrBulkWaitGroup0
  (SrSeq (SrFenceClose (WorkgroupDomain 0%N))
         (SrFenceClose GlobalDomain))))))).

Theorem neg_tma_reduce_with_open_shared_region_rejected :
  atomic_reduce_protocol_ok "sm_90a"%string sm90a_tma_caps
    neg_tma_reduce_with_open_shared_region = false.
Proof. reflexivity. Qed.
