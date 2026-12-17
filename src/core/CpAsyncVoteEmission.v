(** * Proved General [S >= 2] [cp.async] Ring & Warp Vote/Compaction Emission Certificates

    Certifies [Kcert.Emit.CpAsyncVotePrinter] against:
    1. [CpAsyncTileProtocol.cp_async_ring_program_conforms] &
       [CpAsyncTileProtocol.cp_async_tile_zero_fill_exact]: every emitted
       [S >= 2] [cp.async] ring pipeline has well-formed descriptors, zero
       SMEM WW/RAW/WAR races, exact [src-size] hardware zero-fill padding, and
       exact conformance on any [cp_async_tile_conformance] device.
    2. [WarpVoteTheory.warp_stream_compaction_bijective] &
       [WarpVoteTheory.warp_stream_compaction_device]: every emitted warp
       stream-compaction kernel assigns strictly increasing, collision-free,
       dense output slots [[0 .. popc(ballot) - 1]] to active lanes.

    Zero custom axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline Capabilities PtxCpAsyncTile PtxWarpVote.
From Kcert.Analyses.staged Require Import CpAsyncTileProtocol.
From Kcert.Analyses.integer Require Import WarpVoteTheory.
From Kcert.Emit Require Import NormalizedPrinter CpAsyncVotePrinter.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. [S >= 2] [cp.async] ring pipeline emission certificate *)

Definition cp_async_ring_cfg (cop : cp_async_cache_op) (chunks_per_tile g_len_bytes : nat)
    : tile_copy_cfg :=
  mk_tile_copy_cfg cop 16 chunks_per_tile (Z.of_nat g_len_bytes).

Definition cp_async_ring_emit (target : baseline_target) (entry : string)
    (cop : cp_async_cache_op) (stages n_tiles chunks_per_tile g_len_bytes : nat)
    : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_cp_async_ring_kernel arch entry cop stages n_tiles chunks_per_tile g_len_bytes.

Lemma cp_async_ring_cfg_wf : forall cop chunks_per_tile g_len_bytes,
  (1 <= chunks_per_tile)%nat ->
  tile_copy_cfg_wf (cp_async_ring_cfg cop chunks_per_tile g_len_bytes).
Proof.
  intros cop chunks_per_tile g_len_bytes Hch.
  unfold tile_copy_cfg_wf, cp_async_ring_cfg; cbn.
  split; [destruct cop; cbn; auto | split; [exact Hch | lia]].
Qed.

Theorem cp_async_ring_emit_proved_sound :
  forall arch entry cop stages n_tiles chunks_per_tile g_len_bytes text device gmem smem0,
    print_cp_async_ring_kernel arch entry cop stages n_tiles chunks_per_tile g_len_bytes = Some text ->
    cp_async_tile_conformance device ->
    let cfg := cp_async_ring_cfg cop chunks_per_tile g_len_bytes in
    let prog := lower_ring_program (cp_async_ring_program cfg stages n_tiles) in
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    (2 <= stages)%nat /\
    (forall d, In (CpAsyncIssue d) prog -> cp_async_desc_wf d) /\
    cp_async_no_ww_race prog /\
    (exists st_final,
       ring_exec gmem (cp_async_ring_program cfg stages n_tiles) (ring_init smem0) = RingOk st_final /\
       device gmem prog smem0 = Some (rs_smem st_final)) /\
    (forall stage tile_idx off,
       0 <= off < tile_bytes cfg ->
       apply_cp_async_group gmem (tile_descs cfg stage tile_idx) smem0 stage off =
       sync_padded_load gmem (tcc_g_len cfg) (Z.of_nat tile_idx * tile_bytes cfg + off)).
Proof.
  intros arch entry cop stages n_tiles chunks_per_tile g_len_bytes text device gmem smem0 Hem Hconf.
  unfold print_cp_async_ring_kernel in Hem.
  destruct (cp_async_ring_params_okb arch entry stages n_tiles chunks_per_tile g_len_bytes) eqn:Hok;
    [|discriminate].
  unfold cp_async_ring_params_okb, cp_async_vote_arch_okb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq, !Nat.leb_le, !Nat.ltb_lt in Hok.
  destruct Hok as [[[[[[[Harch _] Hs2] _] _] Hch] _] _].
  assert (Hwf : tile_copy_cfg_wf (cp_async_ring_cfg cop chunks_per_tile g_len_bytes)).
  { apply cp_async_ring_cfg_wf; lia. }
  destruct (cp_async_ring_program_conforms device (cp_async_ring_cfg cop chunks_per_tile g_len_bytes)
              gmem stages n_tiles smem0 Hconf Hwf Hs2)
    as [Hdwf [Hww Hexec]].
  cbv zeta in *.
  split; [exact Harch|].
  split; [exact Hs2|].
  split; [exact Hdwf|].
  split; [exact Hww|].
  split; [exact Hexec|].
  intros stage tile_idx off Hoff.
  exact (proj1 (cp_async_tile_zero_fill_exact _ gmem stage tile_idx smem0 Hwf) off Hoff).
Qed.

Theorem cp_async_ring_emit_refuses_single_stage :
  forall arch entry cop n_tiles chunks_per_tile g_len_bytes,
    print_cp_async_ring_kernel arch entry cop 1%nat n_tiles chunks_per_tile g_len_bytes = None.
Proof.
  intros; unfold print_cp_async_ring_kernel, cp_async_ring_params_okb.
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

(** ** 2. Warp stream compaction emission certificate *)

Definition warp_compact_emit (target : baseline_target) (entry : string)
    (n_warps : nat) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_warp_compact_kernel arch entry n_warps.

Theorem warp_compact_emit_proved_sound :
  forall arch entry n_warps text device preds words,
    print_warp_compact_kernel arch entry n_warps = Some text ->
    warp_vote_conformance device ->
    let cnt := popc_b32 (vote_ballot_eval preds) in
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    (0 < n_warps)%nat /\
    (forall l, (l < 32)%nat -> preds l = true -> (warp_compact_slot preds l < cnt)%nat) /\
    (forall l1 l2, (l1 < l2)%nat -> (l2 < 32)%nat ->
      preds l1 = true -> preds l2 = true ->
      (warp_compact_slot preds l1 < warp_compact_slot preds l2)%nat) /\
    (forall l1 l2, (l1 < 32)%nat -> (l2 < 32)%nat ->
      preds l1 = true -> preds l2 = true ->
      warp_compact_slot preds l1 = warp_compact_slot preds l2 -> l1 = l2) /\
    (forall s, (s < cnt)%nat ->
      exists l, (l < 32)%nat /\ preds l = true /\ warp_compact_slot preds l = s) /\
    (forall lane mask, (lane < 32)%nat ->
      device (warp_vote_full_call VoteBallot preds words) lane = Some mask ->
      popc_b32 (Z.land mask (lanemask_lt lane)) = warp_compact_slot preds lane /\
      popc_b32 mask = List.length (filter preds (seq 0 32))).
Proof.
  intros arch entry n_warps text device preds words Hem Hconf.
  unfold print_warp_compact_kernel in Hem.
  destruct (warp_compact_params_okb arch entry n_warps) eqn:Hok; [|discriminate].
  unfold warp_compact_params_okb, cp_async_vote_arch_okb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq, Nat.ltb_lt in Hok.
  destruct Hok as [[Harch _] Hw].
  destruct (warp_stream_compaction_bijective preds) as (Hlt & Hmono & Hinj & Hsurj).
  cbv zeta in *.
  split; [exact Harch|].
  split; [exact Hw|].
  split; [exact Hlt|].
  split; [exact Hmono|].
  split; [exact Hinj|].
  split; [exact Hsurj|].
  intros lane mask Hl Hdev.
  exact (warp_stream_compaction_device device Hconf preds words lane mask Hl Hdev).
Qed.
