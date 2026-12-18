(** * Multi-GPU target capability profiles (Layer 0 Target Spec)

    Composes cleanly with [Kcert.Spec.target.Capabilities] without modifying
    [target_capabilities] (leaving single-GPU profiles untouched).
    Declares multi-GPU communication and synchronization capabilities:
    - NVLink peer-to-peer memory access ([capability_p2p_nvlink])
    - System-scope atomic/release-acquire ordering ([capability_sys_atomics])
    - NVSwitch SHARP multimem multicast/reduction ([capability_multimem_nvls])
    - InfiniBand GPU-Direct Async RDMA ([capability_ibgda_rdma])
    - Maximum NVLink clique size ([capability_max_nvlink_clique])

    As in [Capabilities.v], a capability is a selection gate rather than a
    device-conformance proof; hardware conformance stays an explicit premise
    in [PtxMultiGpuPremises.v].

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Capabilities.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities.
From Kcert.Spec.profiles.h100_v0 Require Import Capabilities.
Import ListNotations.
Open Scope string_scope.

Record multigpu_capabilities := {
  mgpu_base : target_capabilities;
  capability_p2p_nvlink : bool;
  capability_sys_atomics : bool;
  capability_multimem_nvls : bool;
  capability_ibgda_rdma : bool;
  capability_max_nvlink_clique : nat;
}.

(** Conservative declaration: no single-GPU or multi-GPU capabilities and clique size 0. *)
Definition no_multigpu_capabilities (architecture : string) : multigpu_capabilities :=
  {| mgpu_base := no_target_capabilities architecture;
     capability_p2p_nvlink := false;
     capability_sys_atomics := false;
     capability_multimem_nvls := false;
     capability_ibgda_rdma := false;
     capability_max_nvlink_clique := 0%nat |}.

(** Selection gate matching [Capabilities.capability_selectedb]: holds when the
    multi-GPU capability flag is set and the base declaration matches [architecture]. *)
Definition mgpu_capability_selectedb
    (capability : multigpu_capabilities -> bool)
    (caps : multigpu_capabilities)
    (architecture : string) : bool :=
  capability caps && String.eqb architecture (capability_architecture (mgpu_base caps)).

(** World-size clique gate: [1 <= world_size <= capability_max_nvlink_clique caps]. *)
Definition mgpu_clique_supportedb (caps : multigpu_capabilities) (world_size : nat) : bool :=
  (1 <=? world_size)%nat && (world_size <=? capability_max_nvlink_clique caps)%nat.

Theorem mgpu_capability_selectedb_spec : forall capability caps architecture,
  mgpu_capability_selectedb capability caps architecture = true <->
  capability caps = true /\ architecture = capability_architecture (mgpu_base caps).
Proof.
  intros capability caps architecture.
  unfold mgpu_capability_selectedb.
  rewrite Bool.andb_true_iff, String.eqb_eq. tauto.
Qed.

Theorem mgpu_clique_supportedb_spec : forall caps world_size,
  mgpu_clique_supportedb caps world_size = true <->
  (1 <= world_size /\ world_size <= capability_max_nvlink_clique caps)%nat.
Proof.
  intros caps world_size.
  unfold mgpu_clique_supportedb.
  rewrite Bool.andb_true_iff, !Nat.leb_le. tauto.
Qed.

Definition all_multigpu_capability_flags : list (multigpu_capabilities -> bool) :=
  [capability_p2p_nvlink;
   capability_sys_atomics;
   capability_multimem_nvls;
   capability_ibgda_rdma].

(** ** Concrete Multi-GPU Target Profile Declarations *)

(** A100 SXM NVLink (sm_80): P2P NVLink + [.sys] atomics, up to 8 GPUs per NVLink clique. *)
Definition a100_nvlink_v0_capabilities : multigpu_capabilities :=
  {| mgpu_base := a100_target_capabilities;
     capability_p2p_nvlink := true;
     capability_sys_atomics := true;
     capability_multimem_nvls := false;
     capability_ibgda_rdma := false;
     capability_max_nvlink_clique := 8%nat |}.

(** H100 SXM NVLink + NVSwitch SHARP (sm_90a): P2P NVLink + [.sys] atomics + multimem NVLS,
    up to 8 GPUs per NVLink clique. *)
Definition h100_nvlink_v0_capabilities : multigpu_capabilities :=
  {| mgpu_base := h100_target_capabilities;
     capability_p2p_nvlink := true;
     capability_sys_atomics := true;
     capability_multimem_nvls := true;
     capability_ibgda_rdma := false;
     capability_max_nvlink_clique := 8%nat |}.

(** GH200 NDR InfiniBand (sm_90a): [.sys] atomics + IBGDA RDMA (no intra-node NVLink clique). *)
Definition gh200_ndr_v0_capabilities : multigpu_capabilities :=
  {| mgpu_base := h100_target_capabilities;
     capability_p2p_nvlink := false;
     capability_sys_atomics := true;
     capability_multimem_nvls := false;
     capability_ibgda_rdma := true;
     capability_max_nvlink_clique := 1%nat |}.

(** ** Zero-Axiom Capability Gate Theorems *)

Theorem no_multigpu_capabilities_select_nothing : forall architecture capability selected,
  In capability all_multigpu_capability_flags ->
  mgpu_capability_selectedb capability (no_multigpu_capabilities architecture) selected = false /\
  forall world_size, mgpu_clique_supportedb (no_multigpu_capabilities architecture) world_size = false.
Proof.
  intros architecture capability selected Member.
  split.
  - repeat (destruct Member as [<- | Member]; [reflexivity |]); destruct Member.
  - intros world_size. unfold mgpu_clique_supportedb; cbn.
    destruct world_size; reflexivity.
Qed.

Theorem a100_nvlink_selects_p2p_not_multimem : forall architecture,
  mgpu_capability_selectedb capability_p2p_nvlink a100_nvlink_v0_capabilities architecture =
    String.eqb architecture "sm_80" /\
  mgpu_capability_selectedb capability_sys_atomics a100_nvlink_v0_capabilities architecture =
    String.eqb architecture "sm_80" /\
  mgpu_capability_selectedb capability_multimem_nvls a100_nvlink_v0_capabilities architecture = false /\
  mgpu_capability_selectedb capability_ibgda_rdma a100_nvlink_v0_capabilities architecture = false /\
  mgpu_clique_supportedb a100_nvlink_v0_capabilities 8%nat = true.
Proof.
  intro architecture. repeat split; reflexivity.
Qed.

Theorem h100_nvlink_selects_multimem : forall architecture,
  mgpu_capability_selectedb capability_p2p_nvlink h100_nvlink_v0_capabilities architecture =
    String.eqb architecture "sm_90a" /\
  mgpu_capability_selectedb capability_sys_atomics h100_nvlink_v0_capabilities architecture =
    String.eqb architecture "sm_90a" /\
  mgpu_capability_selectedb capability_multimem_nvls h100_nvlink_v0_capabilities architecture =
    String.eqb architecture "sm_90a" /\
  mgpu_capability_selectedb capability_ibgda_rdma h100_nvlink_v0_capabilities architecture = false /\
  mgpu_clique_supportedb h100_nvlink_v0_capabilities 8%nat = true.
Proof.
  intro architecture. repeat split; reflexivity.
Qed.

Theorem gh200_ndr_selects_ibgda : forall architecture,
  mgpu_capability_selectedb capability_sys_atomics gh200_ndr_v0_capabilities architecture =
    String.eqb architecture "sm_90a" /\
  mgpu_capability_selectedb capability_ibgda_rdma gh200_ndr_v0_capabilities architecture =
    String.eqb architecture "sm_90a" /\
  mgpu_capability_selectedb capability_p2p_nvlink gh200_ndr_v0_capabilities architecture = false /\
  mgpu_capability_selectedb capability_multimem_nvls gh200_ndr_v0_capabilities architecture = false /\
  mgpu_clique_supportedb gh200_ndr_v0_capabilities 1%nat = true /\
  mgpu_clique_supportedb gh200_ndr_v0_capabilities 2%nat = false.
Proof.
  intro architecture. repeat split; reflexivity.
Qed.
