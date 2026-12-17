(** * Multi-GPU PTX Hardware Conformance Premises (Layer 0 Target Spec)

    Zero custom axioms. Every hardware assumption is an explicit [Prop]
    parameter, split cleanly at the PTX/CUDA ISA boundary and paired with
    non-vacuity ([_satisfiable], [_rejected_free]) and refutability
    ([_refutes], [_orthogonal_refutes]) theorems in
    [src/analyses/collective/MultiGpuPremiseAudit.v].

    Structure mirrors KCert's [GridBarrier.v] (safety premise P1 vs. runtime
    co-residency P2) and [PtxEpochBridge.v] (profile-clause split for
    [a100@v0] vs. [h100@v0]):
    - [P_M2] ([multigpu_signal_contract]): runtime launch contract (alignment,
      signal/payload disjointness, P2P accessibility, cross-launch monotonic
      generation or host-synced zero-init). Co-residency across [W] GPUs is
      explicitly excluded from safety and enforced by [runtime/launch/multigpu.py].
    - [P_M1] ([nvlink_sys_conformance_clause]): split into two orthogonal
      hardware clauses:
        1. [ClauseGenericSys] ([a100_nvlink_sync_conformance]): generic-proxy
           [st.release.sys.global] / [ld.acquire.sys.global] + intra-GPU
           settlement ([bar.sync 0] / [GridBarrier]).
        2. [ClauseTmaAsyncSys] (Hopper [h100_nvlink_sync_conformance] adds this):
           per-CTA Hopper TMA GMEM store completion ([cp.async.bulk.commit_group]
           + [cp.async.bulk.wait_group 0] + [fence.proxy.async]) before
           intra-GPU settlement and [st.release.sys.global].
      Premises are gated strictly on semantic [protocol_semantic_ok P], NEVER
      on an opaque boolean checker, and NEVER assume [cs_fault = false] in the
      conclusion (fault-freedom and DRF-RA are proved in Layer 1).

    Note: [P_M3] (Hopper/Blackwell NVSwitch SHARP [multimem]) is intentionally
    deferred to a separate [PtxMultimemPremise.v] after live NVSwitch sweeps.

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Arith.PeanoNat ZArith.BinInt Lia.
From Kcert.Spec.machine Require Import CollectiveSyncModel.

(** ** 1. P_M2: Multi-GPU Runtime Launch & Cross-Launch Signal-Buffer Contract *)

Record multigpu_launch_info : Type := mk_multigpu_launch_info {
  ml_world_size : nat;
  ml_buf_slots : nat;
  ml_num_channels : nat;
  ml_signal_base : nat -> Z;
  ml_payload_base : nat -> Z;
  ml_payload_bytes : Z;
  ml_signal_aligned : Prop;       (* 4B/8B aligned, 128B-separated *)
  ml_signal_disjoint : Prop;      (* signal buffers disjoint from payload on all ranks *)
  ml_p2p_accessible : Prop;       (* CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED *)
  ml_launch_gen : nat;            (* monotonic launch generation, or 0 after host sync *)
  ml_max_ep_per_launch : nat;     (* upper bound E on channel epochs per launch *)
  ml_signal_init_bound : nat -> nat -> nat (* signal value observed at launch start *)
}.

Definition multigpu_signal_contract (L : multigpu_launch_info) : Prop :=
  1 <= ml_world_size L /\
  1 <= ml_buf_slots L /\
  1 <= ml_num_channels L /\
  ml_signal_aligned L /\
  ml_signal_disjoint L /\
  ml_p2p_accessible L /\
  (forall g ch, g < ml_world_size L -> ch < ml_num_channels L ->
     ml_signal_init_bound L g ch <= ml_launch_gen L * ml_max_ep_per_launch L).

(** Premise-free cross-launch anti-ABA arithmetic (mirrors [GridBarrier.grid_generation_prefix]):
    if launch [k] shifts every protocol epoch [1 <= ep <= E] by [k * E], then
    no leftover signal [<= k * E] from any earlier launch [< k] can ever satisfy
    an acquire in launch [k], and all releases of launch [k] stay within
    [(k + 1) * E] for launch [k + 1]. *)
Definition shifted_epoch (launch_gen max_ep ep : nat) : nat :=
  launch_gen * max_ep + ep.

Theorem launch_gen_epoch_separation : forall L g ch ep,
  multigpu_signal_contract L ->
  g < ml_world_size L ->
  ch < ml_num_channels L ->
  1 <= ep <= ml_max_ep_per_launch L ->
  ml_signal_init_bound L g ch < shifted_epoch (ml_launch_gen L) (ml_max_ep_per_launch L) ep /\
  shifted_epoch (ml_launch_gen L) (ml_max_ep_per_launch L) ep <=
    S (ml_launch_gen L) * ml_max_ep_per_launch L.
Proof.
  intros L g ch ep [_ [_ [_ [_ [_ [_ Hinit]]]]]] Hg Hch Hep.
  specialize (Hinit g ch Hg Hch).
  unfold shifted_epoch. cbn [Nat.mul]. lia.
Qed.

(** ** 2. P_M1: Profile-Split NVLink [.sys] Hardware Conformance Premises *)

Inductive nvlink_proxy_clause : Type :=
| ClauseGenericSys  (* generic-proxy [.sys] release/acquire + intra-GPU settlement (A100 & H100) *)
| ClauseTmaAsyncSys (* Hopper TMA GMEM store: [commit_group] + [wait_group 0] + [fence.proxy.async] *).

Definition protocol_matches_clause (c : nvlink_proxy_clause) (P : mgpu_protocol) : Prop :=
  match c with
  | ClauseGenericSys => protocol_no_async P
  | ClauseTmaAsyncSys => True
  end.

(** Hardware conformance for clause [c]: whenever a launch satisfies
    [multigpu_signal_contract L] and a protocol satisfies the semantic
    obligations [protocol_semantic_ok P] and clause [c], any completed device
    observation [device L m0 P m_final] agrees on every symmetric payload slot
    with some completed coarse sync-point trace of [P]. *)
Definition nvlink_sys_conformance_clause
    (c : nvlink_proxy_clause)
    (device : multigpu_launch_info -> (nat -> nat) -> mgpu_protocol -> (nat -> nat) -> Prop) : Prop :=
  forall L m0 P m_final,
    ml_world_size L = mp_world_size P ->
    ml_buf_slots L = mp_buf_slots P ->
    ml_num_channels L = mp_num_channels P ->
    multigpu_signal_contract L ->
    protocol_semantic_ok P ->
    protocol_matches_clause c P ->
    device L m0 P m_final ->
    exists tr st_fin rem_fin,
      cprog_steps (mp_world_size P) (mp_buf_slots P)
        (coarse_init m0, rem_init P) tr (st_fin, rem_fin) /\
      protocol_done (mp_world_size P) rem_fin /\
      (forall g off, g < mp_world_size P -> off < mp_buf_slots P ->
         m_final (sym_addr (mp_buf_slots P) g off) =
         cs_mem st_fin (sym_addr (mp_buf_slots P) g off)).

(** Profile instances (mirroring [PtxEpochBridge.a100_ptx_epoch_bridge] / [h100_ptx_epoch_bridge]): *)
Definition a100_nvlink_sync_conformance
    (device : multigpu_launch_info -> (nat -> nat) -> mgpu_protocol -> (nat -> nat) -> Prop) : Prop :=
  nvlink_sys_conformance_clause ClauseGenericSys device.

Definition h100_nvlink_sync_conformance
    (device : multigpu_launch_info -> (nat -> nat) -> mgpu_protocol -> (nat -> nat) -> Prop) : Prop :=
  nvlink_sys_conformance_clause ClauseGenericSys device /\
  nvlink_sys_conformance_clause ClauseTmaAsyncSys device.
