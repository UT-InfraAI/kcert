(** * The butterfly shuffle premises of shfl.sync (#1701)

    The full-warp claim. In a one-dimensional thread block whose size is a
    positive multiple of 32, lane [l] of warp [w] is the thread
    [%tid.x = 32 w + l]. When all 32 lanes of a warp execute the same dynamic
    instance of [shfl.sync.bfly.b32 d, a, delta, 31, 0xffffffff] with [delta]
    one of 1, 2, 4, 8 and 16, the instruction completes and lane [l] receives
    the word that lane [l xor delta] holds in [a]. The same dynamic instance
    may be reached after arbitrary prior lane divergence (for example, after a
    lane-divergent loop); lanes that arrive early wait until every active lane
    in the member mask reaches the instruction.

    The partial-warp claim ([ptx_shfl_sync_bfly_partial], G2). In a
    one-dimensional thread block of exactly [2^k] threads with [1 <= k <= 4]
    (so lanes [0 .. 2^k - 1] exist and no other lanes or warps are launched in
    the block), when all [2^k] lanes execute the same dynamic instance of
    [shfl.sync.bfly.b32 d, a, delta, 31, 2^(2^k) - 1] with [delta] in
    [1, 2, ..., 2^(k-1)], every partner [l xor delta] is strictly below [2^k]
    (active and within clamp 31), the instruction completes, and lane [l]
    receives the word that lane [l xor delta] holds in [a].

    Neither premise claims anything about other modes ([idx], [up], [down]),
    other clamps (the vector GroupNorm prints 4127), blocks larger than 32 with
    partial masks, masks naming absent lanes, deltas [>= 2^k] in partial mode,
    a warp with missing or exited lanes, or a call that only some active lanes
    reach. Neither claims any memory ordering.

    The device is a parameter of the statements that use the premises, never an
    axiom. Litmus: docs/validation/ptx_shfl_sync/. On one A100 and one GH200
    every lane got the claimed full-warp word (2026-12-08). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
Import ListNotations.

(** One dynamic instance in one warp. [shc_present l]: lane [l] executes it. *)
Record shfl_call := {
  shc_present:nat->bool; shc_mask:Z; shc_clamp:Z; shc_delta:nat; shc_words:nat->Z
}.
(** The word a lane receives; [None] when the call hangs or the word is unpredictable. *)
Definition shfl_device := shfl_call->nat->option Z.
Definition shfl_deltas : list nat := [16;8;4;2;1].
Definition shfl_full_call delta words : shfl_call :=
  {|shc_present:=fun lane=>Nat.ltb lane 32;shc_mask:=4294967295;shc_clamp:=31;shc_delta:=delta;shc_words:=words|}.
Definition ptx_shfl_sync_bfly (device:shfl_device) : Prop := forall delta words lane,
  In delta shfl_deltas -> lane<32 -> device (shfl_full_call delta words) lane=Some (words (Nat.lxor lane delta)).
(** The a100@v0 instance (profile a100-ptx-shfl-sync-bfly/v1), approved with the warp programs of #1701 on 2026-12-08. *)
Definition a100_ptx_shfl_sync_bfly device : Prop := ptx_shfl_sync_bfly device.
(** The h100@v0 instance (profile h100-ptx-shfl-sync-bfly/v1), approved on 2026-12-08 once the GH200 litmus passed. *)
Definition h100_ptx_shfl_sync_bfly device : Prop := ptx_shfl_sync_bfly device.

(** One-dimensional block of [2^k] threads, [k] in [1..4]: lanes [0 .. 2^k - 1] exist, the rest are never launched. *)
Definition shfl_partial_mask (k:nat) : Z := Z.ones (Z.of_nat (2^k)).
Definition shfl_partial_call (k delta:nat) (words:nat->Z) : shfl_call :=
  {|shc_present:=fun lane=>Nat.ltb lane (2^k);shc_mask:=shfl_partial_mask k;shc_clamp:=31;
    shc_delta:=delta;shc_words:=words|}.
Definition shfl_partial_deltas (k:nat) : list nat := map (fun i=>2^i) (seq 0 k).
Definition ptx_shfl_sync_bfly_partial (device:shfl_device) : Prop := forall k delta words lane,
  1<=k<=4 -> In delta (shfl_partial_deltas k) -> lane<2^k ->
  device (shfl_partial_call k delta words) lane=Some (words (Nat.lxor lane delta)).
(** The a100@v0 partial-warp instance (profile a100-ptx-shfl-sync-bfly-partial/v1). *)
Definition a100_ptx_shfl_sync_bfly_partial device : Prop := ptx_shfl_sync_bfly_partial device.
(** The h100@v0 partial-warp instance (profile h100-ptx-shfl-sync-bfly-partial/v1). *)
Definition h100_ptx_shfl_sync_bfly_partial device : Prop := ptx_shfl_sync_bfly_partial device.

Lemma shfl_partial_lane_xor : forall k delta lane,
  1<=k<=4 -> In delta (shfl_partial_deltas k) -> lane<2^k -> Nat.lxor lane delta<2^k.
Proof.
  intros k delta lane K Delta Lane.
  assert (Check:forallb (fun k=>forallb (fun lane=>forallb (fun delta=>Nat.ltb (Nat.lxor lane delta) (2^k))
    (shfl_partial_deltas k)) (seq 0 (2^k))) [1;2;3;4]=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in Check.
  assert (Kin:In k [1;2;3;4]) by (cbn;lia).
  specialize (Check k Kin);rewrite forallb_forall in Check.
  specialize (Check lane ltac:(apply in_seq;lia));rewrite forallb_forall in Check.
  apply Nat.ltb_lt,Check,Delta.
Qed.
