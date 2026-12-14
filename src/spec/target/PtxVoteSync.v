(** * The warp-vote premise of vote.sync (KCert #1702, P7; APPROVED 2026-12-08)

    The claim. When all 32 lanes of a warp execute [vote.sync.all.pred p, q, 0xffffffff] (MLIR
    [nvvm.vote.sync all %full, %q -> i1] with [%full = -1]), every lane obtains the conjunction of the 32 lanes'
    predicates [q].

    The vote is warp-scoped. Two warps of one role can obtain different results, so a vote alone never decides a
    branch for more than its warp. The staged printer only uses it as the word a warp's lane 0 stores in a flag bank
    ([NvvmVoteStore], analyses/staged/NvvmOps.v). That every lane of the warp executes the instruction is not part of
    the premise: the epoch machine rejects a vote by an elected thread ([act_wf] of [ActVoteStore]), and the role
    layout consists of whole warps.

    [device pred l v] is the observation "in some execution all 32 lanes of a warp executed the instruction, lane [i]
    with predicate [pred i], and lane [l] obtained [v]". It is a parameter of the theorems that use the premise, never
    an axiom. The consumer is [vote_decision_spec] (analyses/staged/AsyncVoteFlag.v).

    Status: APPROVED by the maintainer, 2026-12-08 (#1702). Validated by litmus on A100 and GH200. Record:
    docs/validation/vote_flag. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.

(** ** The premise *)
Definition vote_sync_device := (nat -> bool) -> nat -> bool -> Prop.
Definition ptx_vote_sync_all (device : vote_sync_device) : Prop :=
  forall pred l v, l < 32 -> device pred l v -> v = forallb pred (seq 0 32).
(** The h100@v0 instance: APPROVED 2026-12-08 (#1702). *)
Definition h100_ptx_vote_sync_all (device : vote_sync_device) : Prop := ptx_vote_sync_all device.
(** The a100@v0 instance: APPROVED 2026-12-08 (#1702). *)
Definition a100_ptx_vote_sync_all (device : vote_sync_device) : Prop := ptx_vote_sync_all device.

(** ** Facts of the model *)
Theorem ptx_vote_sync_true : forall device, ptx_vote_sync_all device ->
  forall pred l v, l < 32 -> device pred l v -> (v = true <-> forall i, i < 32 -> pred i = true).
Proof.
  intros device Premise pred l v Hl Hd. rewrite (Premise pred l v Hl Hd), forallb_forall. split.
  - intros H i Hi. apply H, in_seq. split; [apply Nat.le_0_l|exact Hi].
  - intros H i Hi. apply in_seq in Hi as [_ Hi]. exact (H i Hi).
Qed.
