(** * Zero-synchronization schedule and launch plan of [attention.online_softmax] (#1686, #1701 Wave 5).
    Verified kernel emission lives in [core/OnlineSoftmaxNwpEmission.v]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import OnlineSoftmaxSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Record os_schedule := { os_steps:nat; os_lanes:nat; os_warps:nat; os_rounds:nat }.
Definition os_lane_count s := 2^os_rounds s.
Definition os_block s := os_warps s*os_lane_count s.
Definition os_columns s := os_block s*os_lanes s.
Definition os_scheduleb width s :=
  ((1<=?os_steps s) && (1<=?os_lanes s) && (os_lanes s<=?64) && (1<=?os_warps s) && (os_warps s<=?32) &&
  (os_rounds s<=?5) && (Nat.eqb (os_warps s) 1 || Nat.eqb (os_rounds s) 5) &&
  Nat.eqb (os_steps s*os_columns s) width)%nat.
Definition os_shared_bytes s := if Nat.eqb (os_warps s) 1 then 0 else 8*os_warps s.

Theorem os_schedule_fits : forall width s,os_scheduleb width s=true ->
  os_block s<=1024 /\ os_shared_bytes s<=256 /\ width=os_steps s*(os_warps s*os_lane_count s*os_lanes s) /\
  (os_warps s=1 \/ os_lane_count s=32).
Proof.
  intros width s Checked;unfold os_scheduleb in Checked;repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[[_ _] _] _] Warps] Rounds] Full] Width].
  apply Nat.leb_le in Warps,Rounds;apply Nat.eqb_eq in Width.
  assert (Lanes:os_lane_count s<=32) by (change 32 with (2^5);apply Nat.pow_le_mono_r;lia).
  split;[unfold os_block;nia|split;[unfold os_shared_bytes;destruct (Nat.eqb (os_warps s) 1);lia|]].
  split;[symmetry;exact Width|].
  apply orb_true_iff in Full as [One|Five];apply Nat.eqb_eq in One||apply Nat.eqb_eq in Five;[left;exact One|right].
  unfold os_lane_count;rewrite Five;reflexivity.
Qed.

Definition os_entry plan := match os_tail_kind (os_tail_form plan) with
  | OsSoftmax=>"online_softmax_row" | OsLse=>"online_logsumexp_row" | OsLogSoftmax=>"online_log_softmax_row" end.
Definition os_arguments plan := [PipelineArgument (os_input plan);PipelineArgument (os_output plan);os_outer plan].
