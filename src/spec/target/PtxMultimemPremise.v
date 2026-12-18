(** * Deferred Multi-GPU NVSwitch [multimem] (P_M3) & Multi-Node RDMA/IBGDA (P_M4) Premises

    Layer 0 ([Kcert.Spec]) target-premise module intentionally isolated from
    [PtxMultiGpuPremises.v] so non-NVLS and non-RDMA collective kernels never
    import [P_M3] or [P_M4].

    Zero custom axioms. Zero Admitted. Every hardware assumption is an explicit
    [Prop] parameter:
    - [P_M3] ([multimem_nvls_conformance]): Hopper/Blackwell NVSwitch SHARP
      [multimem.ld_reduce] and [multimem.st] over [W] ranks with explicit
      format tag ([MmF32 | MmBF16 | MmF16 | MmS32]), explicit [f16] [65504]
      no-overflow guard, explicit FTZ/underflow error term, and
      [CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1] contract precondition.
    - [P_M4] ([ibgda_rdma_proxy_conformance]): Multi-node GPUDirect Async /
      InfiniBand RDMA [put_nbi] + [signal] + [quiet] proxy ordering, modeling
      [ProxyRdma] as a distinct memory proxy from [ProxyGeneric] and
      [ProxyTmaAsync] that requires [RdmaQuiet] ([rdma_quiet] +
      [fence.acq_rel.sys]) before a remote rank's [.sys] acquire observes
      RDMA-pushed payload.

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Arith.PeanoNat ZArith.BinInt QArith.QArith QArith.Qabs
                           Lists.List Bool.Bool Lia Lqa.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
Import ListNotations.

Local Open Scope Q_scope.

(** ** 1. P_M3: Hopper/Blackwell NVSwitch [multimem] Premise *)

Inductive multimem_format : Type :=
| MmF32  (* binary32: max finite ~3.40e38, u = 2^-24, FTZ min normal = 2^-126 *)
| MmBF16 (* bfloat16: max finite ~3.39e38, u = 2^-8,  FTZ min normal = 2^-126 *)
| MmF16  (* binary16: max finite = 65504,  u = 2^-11, FTZ min normal = 2^-14  *)
| MmS32. (* 32-bit signed integer reduction: exact within [-2^31, 2^31 - 1]   *)

Definition mm_f16_max_finite : Q := 65504 # 1.

Definition mm_format_max_finite (fmt : multimem_format) : Q :=
  match fmt with
  | MmF16  => mm_f16_max_finite
  | MmBF16 => 338953138925153547590470800371487866880%Z # 1
  | MmF32  => 340282346638528859811704183484516925440%Z # 1
  | MmS32  => 2147483647%Z # 1
  end.

(** Unit roundoff [u_fmt] per [multimem.ld_reduce] format. *)
Definition mm_unit_roundoff (fmt : multimem_format) : Q :=
  match fmt with
  | MmF32  => 1 # 16777216
  | MmBF16 => 1 # 256
  | MmF16  => 1 # 2048
  | MmS32  => 0 # 1
  end.

(** Subnormal flush-to-zero (FTZ) underflow ceiling per reduction step. *)
Definition mm_ftz_underflow_term (fmt : multimem_format) : Q :=
  match fmt with
  | MmF32  => 1 # 85070591730234615865843651857942052864
  | MmBF16 => 1 # 85070591730234615865843651857942052864
  | MmF16  => 1 # 16384
  | MmS32  => 0 # 1
  end.

Fixpoint q_sum (xs : list Q) : Q :=
  match xs with
  | [] => 0 # 1
  | x :: rest => x + q_sum rest
  end.

Fixpoint q_sum_abs (xs : list Q) : Q :=
  match xs with
  | [] => 0 # 1
  | x :: rest => Qabs x + q_sum_abs rest
  end.

Lemma q_abs_sum_le_sum_abs : forall xs,
  Qabs (q_sum xs) <= q_sum_abs xs.
Proof.
  induction xs as [| x rest IH]; simpl.
  - cbn. lra.
  - eapply Qle_trans.
    + apply Qabs_triangle.
    + lra.
Qed.

Lemma q_sum_abs_nonneg : forall xs,
  0 <= q_sum_abs xs.
Proof.
  induction xs as [| x rest IH]; simpl.
  - lra.
  - pose proof (Qabs_nonneg x). lra.
Qed.

(** Order-independent Higham reduction factor [gamma(W - 1) = (W - 1)*u / (1 - (W - 1)*u)]
    plus explicit FTZ/underflow term [(2 * W) * eta_ftz] covering input and
    intermediate subnormal flushes in NVSwitch SHARP reduction trees. *)
Definition mm_higham_gamma (fmt : multimem_format) (W : nat) : Q :=
  let k := (Z.of_nat (W - 1)) # 1 in
  let u := mm_unit_roundoff fmt in
  (k * u) / ((1 # 1) - k * u).

Definition mm_ftz_bound (fmt : multimem_format) (W : nat) : Q :=
  ((Z.of_nat (2 * W)) # 1) * mm_ftz_underflow_term fmt.

Definition mm_reduction_envelope (fmt : multimem_format) (W : nat) (xs : list Q) : Q :=
  mm_higham_gamma fmt W * q_sum_abs xs + mm_ftz_bound fmt W.

(** Explicit no-overflow guard for binary16 ([MmF16]): worst-case magnitude
    after arbitrary-tree rounding and FTZ perturbation stays [<= 65504]. *)
Definition mm_f16_no_overflow_guard (W : nat) (xs : list Q) : Prop :=
  ((Z.of_nat (W - 1)) # 1) * mm_unit_roundoff MmF16 < (1 # 1) /\
  q_sum_abs xs + mm_reduction_envelope MmF16 W xs <= mm_f16_max_finite.

Definition mm_format_no_overflow_guard (fmt : multimem_format) (W : nat) (xs : list Q) : Prop :=
  match fmt with
  | MmF16 => mm_f16_no_overflow_guard W xs
  | _ =>
      ((Z.of_nat (W - 1)) # 1) * mm_unit_roundoff fmt < (1 # 1) /\
      q_sum_abs xs + mm_reduction_envelope fmt W xs <= mm_format_max_finite fmt
  end.

(** Structural zero-axiom lemma: whenever [mm_f16_no_overflow_guard W xs] holds,
    any reduction output [y] within [mm_reduction_envelope MmF16 W xs] of the
    exact mathematical sum [q_sum xs] has magnitude at most [65504], ruling out
    binary16 overflow to [+/-Inf]. *)
Theorem multimem_f16_guard_excludes_overflow : forall W xs y,
  mm_f16_no_overflow_guard W xs ->
  Qabs (y - q_sum xs) <= mm_reduction_envelope MmF16 W xs ->
  Qabs y <= mm_f16_max_finite.
Proof.
  intros W xs y [_ Hguard] Herr.
  assert (Hsplit : y == q_sum xs + (y - q_sum xs)) by ring.
  assert (Habs_eq : Qabs y == Qabs (q_sum xs + (y - q_sum xs)))
    by (apply Qabs_wd; exact Hsplit).
  pose proof (Qabs_triangle (q_sum xs) (y - q_sum xs)) as Htri.
  pose proof (q_abs_sum_le_sum_abs xs) as Hsum.
  lra.
Qed.

(** Runtime contract precondition for NVSwitch multicast ([CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1]). *)
Record multimem_nvls_contract : Type := mk_multimem_nvls_contract {
  mn_world_size : nat;
  mn_multicast_attr : nat;        (* CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, must be 1 *)
  mn_mc_handle_bound : Prop;      (* cuMulticastAddDevice succeeded for all ranks g < W *)
  mn_mc_va_mapped : Prop;         (* cuMemMap multicast VA range mapped on all ranks g < W *)
  mn_mc_aligned_16b : Prop;       (* 16-byte vector alignment on multicast VA *)
  mn_format : multimem_format
}.

Definition multimem_nvls_contract_ok (C : multimem_nvls_contract) : Prop :=
  (1 <= mn_world_size C)%nat /\
  mn_multicast_attr C = 1%nat /\
  mn_mc_handle_bound C /\
  mn_mc_va_mapped C /\
  mn_mc_aligned_16b C.

(** Abstract hardware interface for NVSwitch [multimem.ld_reduce] and [multimem.st]:
    - [hw_ld_reduce C rank_vals y]: rank-independent SHARP reduction of [rank_vals]
      across all [W] ranks observes value [y].
    - [hw_mc_store C src_val rank_obs]: [multimem.st] broadcasts [src_val] to every
      bound rank [g < W] once ordered by a [.sys] release/acquire pair. *)
Definition multimem_nvls_conformance
    (hw_ld_reduce : multimem_nvls_contract -> list Q -> Q -> Prop)
    (hw_mc_store  : multimem_nvls_contract -> Q -> (nat -> Q) -> Prop) : Prop :=
  (forall C xs y,
     multimem_nvls_contract_ok C ->
     length xs = mn_world_size C ->
     mm_format_no_overflow_guard (mn_format C) (mn_world_size C) xs ->
     hw_ld_reduce C xs y ->
     Qabs (y - q_sum xs) <= mm_reduction_envelope (mn_format C) (mn_world_size C) xs) /\
  (forall C v obs,
     multimem_nvls_contract_ok C ->
     hw_mc_store C v obs ->
     forall g, (g < mn_world_size C)%nat -> obs g == v).

Theorem multimem_nvls_f16_reduce_bounded :
  forall hw_ld_reduce hw_mc_store C xs y,
    multimem_nvls_conformance hw_ld_reduce hw_mc_store ->
    multimem_nvls_contract_ok C ->
    mn_format C = MmF16 ->
    length xs = mn_world_size C ->
    mm_f16_no_overflow_guard (mn_world_size C) xs ->
    hw_ld_reduce C xs y ->
    Qabs y <= mm_f16_max_finite.
Proof.
  intros hw_ld_reduce hw_mc_store C xs y [Hred _] Hc Hfmt Hlen Hguard Hobs.
  apply (multimem_f16_guard_excludes_overflow (mn_world_size C) xs y Hguard).
  specialize (Hred C xs y Hc Hlen).
  rewrite Hfmt in Hred.
  apply Hred; assumption.
Qed.

Local Close Scope Q_scope.
Local Open Scope nat_scope.

(** ** 2. P_M4: Multi-Node GPUDirect Async / InfiniBand RDMA Proxy Premise *)

(** Explicit proxy taxonomy: NIC/IBGDA RDMA ([ProxyRdma]) is distinct from both
    the GPU generic proxy ([ProxyGeneric]) and the Hopper TMA async proxy
    ([ProxyTmaAsync]). Draining [ProxyTmaAsync] or issuing a generic-proxy fence
    does NOT drain [ProxyRdma]. *)
Inductive multi_node_proxy : Type :=
| ProxyGeneric
| ProxyTmaAsync
| ProxyRdma.

Lemma rdma_proxy_distinct :
  ProxyRdma <> ProxyGeneric /\ ProxyRdma <> ProxyTmaAsync.
Proof.
  split; discriminate.
Qed.

(** Coarse operational model of multi-node IBGDA / RDMA non-blocking put,
    NIC quiet/fence, remote signal, and remote [.sys] acquire. *)
Record rdma_inflight_put : Type := mk_rdma_inflight_put {
  rp_src : nat;
  rp_dst : nat;
  rp_off : nat;
  rp_val : nat
}.

Inductive ibgda_op : Type :=
| IbgdaPutNbi (dst off val : nat)       (* non-blocking RDMA put into [ProxyRdma] *)
| IbgdaQuiet                            (* [rdma_quiet] + [fence.acq_rel.sys]: drains [ProxyRdma] *)
| IbgdaSignal (dst ch ep : nat)         (* RDMA/atomic signal write to remote rank *)
| IbgdaSysAcquire (sc : sync_scope) (peer ch ep : nat). (* remote [.sys] acquire *)

Record ibgda_state : Type := mk_ibgda_state {
  is_mem : nat -> nat -> nat;           (* committed GPU memory: rank -> off -> val *)
  is_inflight : list rdma_inflight_put; (* pending [ProxyRdma] puts not yet quieted *)
  is_sig : nat -> nat -> nat -> nat;    (* dst -> src -> ch -> epoch *)
  is_sig_quiet : nat -> nat -> nat -> bool; (* whether [src] quieted [ProxyRdma] before signaling *)
  is_rdma_dirty : nat -> bool;          (* [src] has un-quieted [ProxyRdma] puts *)
  is_acq : nat -> nat -> nat -> nat     (* dst -> src -> ch -> acquired epoch *)
}.

Definition ibgda_init (m0 : nat -> nat -> nat) : ibgda_state :=
  mk_ibgda_state m0 [] (fun _ _ _ => 0) (fun _ _ _ => true) (fun _ => false) (fun _ _ _ => 0).

Definition ibgda_mem_upd (m : nat -> nat -> nat) (r off val : nat) : nat -> nat -> nat :=
  fun r' o' => if (r' =? r) && (o' =? off) then val else m r' o'.

Fixpoint drain_src_puts (src : nat) (puts : list rdma_inflight_put)
    (m : nat -> nat -> nat) : (nat -> nat -> nat) * list rdma_inflight_put :=
  match puts with
  | [] => (m, [])
  | p :: rest =>
      let '(m', rest') := drain_src_puts src rest m in
      if rp_src p =? src
      then (ibgda_mem_upd m' (rp_dst p) (rp_off p) (rp_val p), rest')
      else (m', p :: rest')
  end.

Inductive ibgda_step (W : nat) : ibgda_state -> nat -> ibgda_op -> ibgda_state -> Prop :=
| IStepPutNbi : forall st src dst off val,
    src < W -> dst < W ->
    ibgda_step W st src (IbgdaPutNbi dst off val)
      (mk_ibgda_state
         (is_mem st)
         (mk_rdma_inflight_put src dst off val :: is_inflight st)
         (is_sig st)
         (is_sig_quiet st)
         (bool_upd1 (is_rdma_dirty st) src true)
         (is_acq st))
| IStepQuiet : forall st src m' rem',
    src < W ->
    drain_src_puts src (is_inflight st) (is_mem st) = (m', rem') ->
    ibgda_step W st src IbgdaQuiet
      (mk_ibgda_state
         m' rem'
         (is_sig st)
         (is_sig_quiet st)
         (bool_upd1 (is_rdma_dirty st) src false)
         (is_acq st))
| IStepSignal : forall st src dst ch ep,
    src < W -> dst < W ->
    ibgda_step W st src (IbgdaSignal dst ch ep)
      (mk_ibgda_state
         (is_mem st)
         (is_inflight st)
         (nat_upd3 (is_sig st) dst src ch (Nat.max (is_sig st dst src ch) ep))
         (fun d s c =>
            if (d =? dst) && (s =? src) && (c =? ch)
            then negb (is_rdma_dirty st src)
            else is_sig_quiet st d s c)
         (is_rdma_dirty st)
         (is_acq st))
| IStepSysAcquire : forall st dst sc peer ch ep,
    dst < W -> peer < W ->
    sc = ScopeSys ->
    ep <= is_sig st dst peer ch ->
    ibgda_step W st dst (IbgdaSysAcquire sc peer ch ep)
      (mk_ibgda_state
         (is_mem st)
         (is_inflight st)
         (is_sig st)
         (is_sig_quiet st)
         (is_rdma_dirty st)
         (nat_upd3 (is_acq st) dst peer ch (Nat.max (is_acq st dst peer ch) ep))).

Inductive ibgda_steps (W : nat) :
    ibgda_state -> list (nat * ibgda_op) -> ibgda_state -> Prop :=
| IStepsNil : forall st, ibgda_steps W st [] st
| IStepsCons : forall st0 r op st1 tr st2,
    ibgda_step W st0 r op st1 ->
    ibgda_steps W st1 tr st2 ->
    ibgda_steps W st0 ((r, op) :: tr) st2.

(** Per-rank discipline requiring [IbgdaQuiet] before every [IbgdaSignal]
    whenever [ProxyRdma] is dirty, and [.sys] scope on every acquire. *)
Fixpoint ibgda_ops_quiet_disciplined (dirty : bool) (ops : list ibgda_op) : Prop :=
  match ops with
  | [] => dirty = false
  | IbgdaPutNbi _ _ _ :: rest => ibgda_ops_quiet_disciplined true rest
  | IbgdaQuiet :: rest => ibgda_ops_quiet_disciplined false rest
  | IbgdaSignal _ _ _ :: rest => dirty = false /\ ibgda_ops_quiet_disciplined false rest
  | IbgdaSysAcquire sc _ _ _ :: rest => sc = ScopeSys /\ ibgda_ops_quiet_disciplined dirty rest
  end.

Definition no_inflight_from (src : nat) (puts : list rdma_inflight_put) : Prop :=
  Forall (fun p => rp_src p <> src) puts.

Lemma drain_src_puts_clears_src : forall src puts m m' rem',
  drain_src_puts src puts m = (m', rem') ->
  no_inflight_from src rem'.
Proof.
  induction puts as [| p rest IH]; intros m m' rem' Hdr; simpl in Hdr.
  - inversion Hdr; subst; constructor.
  - destruct (drain_src_puts src rest m) as [m1 r1] eqn:Heq.
    destruct (rp_src p =? src) eqn:Hsrc.
    + inversion Hdr; subst. eapply IH; eauto.
    + inversion Hdr; subst. constructor.
      * apply Nat.eqb_neq in Hsrc. exact Hsrc.
      * eapply IH; eauto.
Qed.

Lemma drain_src_puts_commits_head : forall src dst off val rest m m' rem',
  drain_src_puts src (mk_rdma_inflight_put src dst off val :: rest) m = (m', rem') ->
  m' dst off = val.
Proof.
  intros src dst off val rest m m' rem' Hdr.
  simpl in Hdr.
  destruct (drain_src_puts src rest m) as [m1 r1].
  rewrite Nat.eqb_refl in Hdr.
  inversion Hdr; subst.
  unfold ibgda_mem_upd.
  rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma drain_src_puts_preserves_other_dest : forall src puts m m' rem' dst off,
  Forall (fun p => rp_src p = src -> rp_dst p <> dst \/ rp_off p <> off) puts ->
  drain_src_puts src puts m = (m', rem') ->
  m' dst off = m dst off.
Proof.
  induction puts as [| p rest IH]; intros m m' rem' dst off Hfa Hdr; simpl in Hdr.
  - inversion Hdr; subst; reflexivity.
  - inversion Hfa as [| ? ? Hp Hrest]; subst.
    destruct (drain_src_puts src rest m) as [m1 r1] eqn:Heq.
    destruct (rp_src p =? src) eqn:Hsrc.
    + inversion Hdr; subst.
      apply Nat.eqb_eq in Hsrc.
      specialize (Hp Hsrc).
      unfold ibgda_mem_upd.
      destruct Hp as [Hne | Hne].
      * destruct (dst =? rp_dst p) eqn:Hd.
        { apply Nat.eqb_eq in Hd. exfalso. apply Hne. symmetry. exact Hd. }
        { simpl. eapply IH; eauto. }
      * destruct (dst =? rp_dst p) eqn:Hd; simpl.
        { destruct (off =? rp_off p) eqn:Ho.
          - apply Nat.eqb_eq in Ho. exfalso. apply Hne. symmetry. exact Ho.
          - eapply IH; eauto. }
        { eapply IH; eauto. }
    + inversion Hdr; subst. eapply IH; eauto.
Qed.

(** Structural zero-axiom theorem ([ibgda_quiet_orders_put_before_signal]):
    If rank [src] executes [IbgdaPutNbi dst off val], followed by [IbgdaQuiet],
    followed by [IbgdaSignal dst ch ep], and remote rank [dst] executes
    [IbgdaSysAcquire ScopeSys src ch ep], then:
    1. No un-drained [ProxyRdma] put from [src] remains in flight;
    2. The signal carries [is_sig_quiet = true]; and
    3. Remote rank [dst] observes [val] in committed memory [is_mem st_fin dst off]. *)
Theorem ibgda_quiet_orders_put_before_signal :
  forall W m0 src dst ch ep off val st1 st2 st3 st4,
    src < W -> dst < W ->
    ibgda_step W (ibgda_init m0) src (IbgdaPutNbi dst off val) st1 ->
    ibgda_step W st1 src IbgdaQuiet st2 ->
    ibgda_step W st2 src (IbgdaSignal dst ch ep) st3 ->
    ibgda_step W st3 dst (IbgdaSysAcquire ScopeSys src ch ep) st4 ->
    no_inflight_from src (is_inflight st4) /\
    is_sig_quiet st4 dst src ch = true /\
    is_mem st4 dst off = val.
Proof.
  intros W m0 src dst ch ep off val st1 st2 st3 st4 Hsrc Hdst H1 H2 H3 H4.
  inversion H1; subst; clear H1.
  inversion H2 as [| ? ? ? ? ? Hdr | |]; subst; clear H2.
  simpl in Hdr.
  rewrite Nat.eqb_refl in Hdr.
  inversion Hdr; subst; clear Hdr.
  inversion H3; subst; clear H3.
  inversion H4; subst; clear H4.
  simpl.
  repeat split.
  - constructor.
  - unfold bool_upd1. rewrite !Nat.eqb_refl. reflexivity.
  - unfold ibgda_mem_upd. rewrite !Nat.eqb_refl. reflexivity.
Qed.

(** Negative structural separation: omitting [IbgdaQuiet] between [IbgdaPutNbi]
    and [IbgdaSignal] leaves the put in [is_inflight], marks [is_sig_quiet = false],
    and leaves [dst]'s committed memory holding the stale initial value [m0 dst off]. *)
Theorem ibgda_missing_quiet_leaves_put_uncommitted :
  forall W m0 src dst ch ep off val st1 st2 st3,
    src < W -> dst < W ->
    ibgda_step W (ibgda_init m0) src (IbgdaPutNbi dst off val) st1 ->
    ibgda_step W st1 src (IbgdaSignal dst ch ep) st2 ->
    ibgda_step W st2 dst (IbgdaSysAcquire ScopeSys src ch ep) st3 ->
    is_inflight st3 = [mk_rdma_inflight_put src dst off val] /\
    is_sig_quiet st3 dst src ch = false /\
    is_mem st3 dst off = m0 dst off.
Proof.
  intros W m0 src dst ch ep off val st1 st2 st3 Hsrc Hdst H1 H2 H3.
  inversion H1; subst; clear H1.
  inversion H2; subst; clear H2.
  inversion H3; subst; clear H3.
  simpl.
  repeat split.
  unfold bool_upd1. rewrite !Nat.eqb_refl. reflexivity.
Qed.

(** Multi-node RDMA / IBGDA runtime contract and hardware conformance premise ([P_M4]). *)
Record ibgda_launch_contract : Type := mk_ibgda_launch_contract {
  il_world_size : nat;
  il_num_channels : nat;
  il_gdr_registered : Prop;       (* symmetric heap registered as GPUDirect RDMA MR with valid rkey *)
  il_qp_connected : Prop;         (* RC/DC InfiniBand QPs connected across all rank pairs *)
  il_nic_cq_mapped : Prop;        (* GPU-accessible NIC doorbell & CQ mapped for [rdma_quiet] *)
  il_signal_disjoint : Prop       (* RDMA signal slots disjoint from payload buffers *)
}.

Definition ibgda_launch_contract_ok (L : ibgda_launch_contract) : Prop :=
  1 <= il_world_size L /\
  1 <= il_num_channels L /\
  il_gdr_registered L /\
  il_qp_connected L /\
  il_nic_cq_mapped L /\
  il_signal_disjoint L.

(** [P_M4]: Multi-node GPUDirect Async / InfiniBand RDMA proxy conformance.
    Whenever the multi-node launch contract holds and every rank's IBGDA
    sequence enforces [ibgda_ops_quiet_disciplined] ([IbgdaQuiet] before every
    [IbgdaSignal], [.sys] scope on every acquire), any completed multi-node
    RDMA hardware observation agrees with a quiet-ordered [ibgda_steps] trace. *)
Definition ibgda_rdma_proxy_conformance
    (rdma_device : ibgda_launch_contract -> (nat -> nat -> nat) ->
                   (nat -> list ibgda_op) -> (nat -> nat -> nat) -> Prop) : Prop :=
  forall L m0 progs m_final,
    ibgda_launch_contract_ok L ->
    (forall r, r < il_world_size L -> ibgda_ops_quiet_disciplined false (progs r)) ->
    rdma_device L m0 progs m_final ->
    exists tr st_fin,
      ibgda_steps (il_world_size L) (ibgda_init m0) tr st_fin /\
      is_inflight st_fin = [] /\
      (forall r off, r < il_world_size L -> m_final r off = is_mem st_fin r off).
