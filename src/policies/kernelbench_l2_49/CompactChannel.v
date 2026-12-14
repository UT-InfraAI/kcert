(** Exact channel pairing and butterfly order of the #49 closing kernel.
    Each warp owns one position and lane [j] pairs channels [j] and
    [j+32] before the five full-warp XOR exchanges. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR ExecutionOutcome FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory OrderedWarpRow.
From Kcert.Spec.numerics Require Import HalfProductFma PolicyOperations PolicySelection.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution.
From Kcert.Analyses.warprow Require Import WarpRowTree.
Import ListNotations.

Open Scope nat_scope.

Definition l49_pair (operation : Z -> Z -> Z) (leaves : nat -> Z) lane :=
  operation (leaves lane) (leaves (lane + 32)).

Lemma l49_zip_halves : forall count start offset (op:Z->Z->Z) (leaves:nat->Z),
  map (fun '(a,b)=>op a b)
      (combine (map leaves (seq start count)) (map leaves (seq (start+offset) count))) =
  map (fun lane=>op (leaves lane) (leaves (lane+offset))) (seq start count).
Proof.
  induction count as [|count IH];intros start offset op leaves;cbn [seq map combine];[reflexivity|].
  replace (S (start+offset)) with (S start+offset) by lia. now rewrite IH.
Qed.

Lemma l49_fold_halves_map : forall width op leaves,
  vcr_word_halves op (map leaves (seq 0 (width+width))) =
    map (fun lane=>op (leaves lane) (leaves (lane+width))) (seq 0 width).
Proof.
  intros width op leaves. unfold vcr_word_halves. rewrite length_map,length_seq.
  replace ((width+width)/2) with width by (apply Nat.div_unique with (r:=0);lia).
  rewrite (seq_app width width 0),map_app,firstn_app,skipn_app,length_map,length_seq,Nat.sub_diag.
  rewrite firstn_all2 by (rewrite length_map,length_seq;lia).
  rewrite skipn_all2 by (rewrite length_map,length_seq;lia).
  cbn [firstn skipn app Nat.add]. rewrite app_nil_r. exact (l49_zip_halves width 0 width op leaves).
Qed.

Lemma l49_serial_halves_steps : forall op leaves levels n,
  n<=levels ->
  Nat.iter n (vcr_word_halves op) (map leaves (seq 0 (2^levels))) =
    map (warp_row_node_value levels op leaves n) (seq 0 (2^(levels-n))).
Proof.
  intros op leaves levels n. induction n as [|n IH];intro Range.
  - cbn [Nat.iter warp_row_node_value]. now rewrite Nat.sub_0_r.
  - rewrite Nat.iter_succ,IH by lia.
    replace (levels-n) with (S (levels-S n)) by lia.
    rewrite Nat.pow_succ_r' at 1.
    replace (2*2^(levels-S n)) with (2^(levels-S n)+2^(levels-S n)) by lia.
    rewrite l49_fold_halves_map. reflexivity.
Qed.

Theorem l49_serial_halves_root : forall op leaves,
  Nat.iter 6 (vcr_word_halves op) (map leaves (seq 0 64)) =
    [warp_row_root 5 op (l49_pair op leaves)].
Proof.
  intros op leaves. change 64 with (2^6) at 1.
  rewrite l49_serial_halves_steps by lia. reflexivity.
Qed.

Section SerialPixelTree.
Variable cfg:byte_memory_config.
Variable program:list structured_instruction.
Variable final:runtime_environment.
Hypothesis executed:exists fuel context initial memory remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).

Theorem l49_decoded_maximum : forall ids logits code result rest,
  (exists prefix,program=prefix++code) ->
  Forall2 (vcr_read_finite final) ids (map logits (seq 0 64)) ->
  vcr_reduce 6 vcr_max ids code=Some (result,rest) ->
  (exists used,code=used++rest) /\
  vcr_read_finite final result (warp_row_root 5 policy_max_step (l49_pair policy_max_step logits)).
Proof.
  intros ids logits code result rest Prefix Inputs Match.
  destruct (vcr_checked_max_fold cfg program final executed 6 ids _ code result rest Prefix Inputs Match)
    as (used & value & Consumed & Value & Computed).
  rewrite l49_serial_halves_root in Computed. injection Computed as <-.
  split;[now exists used|exact Value].
Qed.

Theorem l49_decoded_sum : forall ids terms code result rest,
  (exists prefix,program=prefix++code) ->
  Forall2 (vcr_read_word final) ids (map terms (seq 0 64)) ->
  vcr_reduce 6 (vcr_fp_op ComputeAdd) ids code=Some (result,rest) ->
  (exists used,code=used++rest) /\
  vcr_read_word final result (warp_row_root 5 policy_add (l49_pair policy_add terms)).
Proof.
  intros ids terms code result rest Prefix Inputs Match.
  destruct (vcr_checked_add_fold cfg program final executed 6 ids _ code result rest Prefix Inputs Match)
    as (used & value & Consumed & Value & Computed).
  rewrite l49_serial_halves_root in Computed. injection Computed as <-.
  split;[now exists used|exact Value].
Qed.
End SerialPixelTree.

Fixpoint l49_xor_value (operation : Z -> Z -> Z) leaves level lane : Z :=
  match level with
  | O => leaves lane
  | S earlier =>
      operation (l49_xor_value operation leaves earlier lane)
        (l49_xor_value operation leaves earlier (warp_row_peer 5 earlier lane))
  end.

Lemma l49_add_commutative : forall left right, policy_add left right = policy_add right left.
Proof.
  intros. unfold policy_add, policy_binary.
  now rewrite compute_add_commutative.
Qed.

Lemma l49_xor_oriented :
  forall operation leaves level lane,
  (forall left right, operation left right = operation right left) ->
  level <= 5 -> lane < 32 ->
  l49_xor_value operation leaves level lane =
    warp_row_lane_value 5 operation leaves level lane.
Proof.
  intros operation leaves level. induction level as [|level IH]; intros lane Comm Level Lane.
  - simpl. symmetry. now apply warp_row_lane_value_initial.
  - cbn [l49_xor_value].
    assert (Peer : warp_row_peer 5 level lane < 32).
    { change (warp_row_peer 5 level lane < warp_row_width 5).
      apply warp_row_peer_in_segment; [lia|lia|exact Lane]. }
    rewrite !IH by (assumption || lia).
    rewrite <- (warp_row_combine_level 5 operation leaves level lane) by (lia || exact Lane).
    unfold warp_row_combine.
    destruct (warp_row_high 5 level lane); [apply Comm|reflexivity].
Qed.

Definition l49_sum_word exponentials :=
  warp_row_root 5 policy_add (l49_pair policy_add exponentials).

Theorem l49_xor_sum :
  forall exponentials lane, lane < 32 ->
  l49_xor_value policy_add (l49_pair policy_add exponentials) 5 lane =
  l49_sum_word exponentials.
Proof.
  intros. rewrite l49_xor_oriented by (try apply l49_add_commutative; lia).
  apply warp_row_all_lanes_root.
Qed.

Lemma l49_channel_owner :
  forall channel, channel < 64 ->
  channel mod 32 < 32 /\ channel / 32 < 2 /\
  channel = channel mod 32 + 32 * (channel / 32).
Proof.
  intros. repeat split.
  - apply Nat.mod_upper_bound. lia.
  - apply Nat.Div0.div_lt_upper_bound. lia.
  - rewrite Nat.add_comm. apply Nat.div_mod_eq.
Qed.
