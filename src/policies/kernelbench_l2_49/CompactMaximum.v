(** The candidate's lane pairing covers all channels. The XOR maximum
    can choose either side of a tie. The computed real shift is therefore
    a maximum attained by an input word, independently of that choice. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia Reals.Reals Lra ZArith.ZArith.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicySelection PolicySoftmaxWords.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel.
Import ListNotations.

Fixpoint l49_tree_channels level lane :=
  match level with
  | O => [lane; (lane+32)%nat]
  | S previous =>
      l49_tree_channels previous lane ++
      l49_tree_channels previous (lane + warp_row_offset 5 previous)%nat
  end.

Lemma l49_tree_channels_checked :
  let inputs := l49_tree_channels 5 0 in
  forallb (fun channel => channel <? 64)%nat inputs = true /\
  forallb (fun channel => existsb (Nat.eqb channel) inputs) (seq 0 64) = true.
Proof. vm_compute. split; reflexivity. Qed.

Lemma l49_tree_channels_iff : forall channel,
  In channel (l49_tree_channels 5 0) <-> (channel < 64)%nat.
Proof.
  intros channel. destruct l49_tree_channels_checked as [Only Every].
  split.
  - intro Member. apply Nat.ltb_lt. now apply forallb_forall with (x := channel) in Only.
  - intro Range. apply forallb_forall with (x := channel) in Every; [|apply in_seq; lia].
    apply existsb_exists in Every as [element [Member Equal]].
    apply Nat.eqb_eq in Equal. now subst.
Qed.

Open Scope R_scope.

Lemma l49_maximum_choice : forall left right,
  policy_max_step left right = left \/ policy_max_step left right = right.
Proof.
  intros. unfold policy_max_step.
  repeat match goal with |- context [if ?choice then _ else _] => destruct choice end; auto.
Qed.

Definition l49_word_at_most (total value : Z) :=
  fp32_word_real value <= fp32_word_real total.

Lemma l49_maximum_node :
  forall logits level lane,
  (forall channel, In channel (l49_tree_channels level lane) ->
    policy_finite (logits channel)) ->
  let total := warp_row_node_value 5 policy_max_step (l49_pair policy_max_step logits) level lane in
  policy_finite total /\
  (exists best, In best (l49_tree_channels level lane) /\ total = logits best) /\
  (forall channel, In channel (l49_tree_channels level lane) ->
                   l49_word_at_most total (logits channel)).
Proof.
  intros logits level. induction level as [|level IH]; intros lane Finite total.
  - cbn [l49_tree_channels] in Finite.
    unfold total. cbn [warp_row_node_value l49_pair].
    destruct (policy_max_step_finite (logits lane) (logits (lane+32)%nat)
      ltac:(apply Finite; now left) ltac:(apply Finite; now right; left)) as [Out Val].
    split; [exact Out|]. split.
    + destruct (l49_maximum_choice (logits lane) (logits (lane+32)%nat)) as [Pick | Pick].
      * exists lane. split; [now left|exact Pick].
      * exists (lane+32)%nat. split; [now right; left|exact Pick].
    + intros channel Member. unfold l49_word_at_most.
      change (fp32_word_real (logits channel) <=
              fp32_word_real (policy_max_step (logits lane) (logits (lane+32)%nat))).
      rewrite Val. cbn [l49_tree_channels] in Member.
      destruct Member as [<-|[<-|[]]]; [apply Rmax_l|apply Rmax_r].
  - cbn [l49_tree_channels] in Finite.
    set (peer := (lane + warp_row_offset 5 level)%nat) in *.
    destruct (IH lane ltac:(intros c C; apply Finite, in_or_app; auto))
      as [Left [LeftBest LeftMax]].
    destruct (IH peer ltac:(intros c C; apply Finite, in_or_app; auto))
      as [Right [RightBest RightMax]].
    cbv zeta in Left, LeftBest, LeftMax, Right, RightBest, RightMax.
    unfold total. cbn [warp_row_node_value l49_tree_channels]. fold peer.
    set (left := warp_row_node_value 5 policy_max_step (l49_pair policy_max_step logits) level lane) in *.
    set (right := warp_row_node_value 5 policy_max_step (l49_pair policy_max_step logits) level peer) in *.
    destruct (policy_max_step_finite left right Left Right) as [Out Val].
    split; [exact Out|]. split.
    + destruct (l49_maximum_choice left right) as [Pick | Pick].
      * destruct LeftBest as [best [Member Equal]]. exists best.
        split; [apply in_or_app; now left|etransitivity; eassumption].
      * destruct RightBest as [best [Member Equal]]. exists best.
        split; [apply in_or_app; now right|etransitivity; eassumption].
    + intros channel Member. apply in_app_or in Member as [C|C];
        unfold l49_word_at_most; rewrite Val.
      * eapply Rle_trans; [apply LeftMax; exact C|apply Rmax_l].
      * eapply Rle_trans; [apply RightMax; exact C|apply Rmax_r].
Qed.

Theorem l49_channel_maximum :
  forall logits spread,
  (forall channel, (channel < 64)%nat -> policy_finite (logits channel)) ->
  (forall left right, (left < 64)%nat -> (right < 64)%nat ->
    fp32_word_real (logits left) - fp32_word_real (logits right) <= spread) ->
  policy_row_max 64 logits (warp_row_root 5 policy_max_step (l49_pair policy_max_step logits)) spread.
Proof.
  intros logits spread Finite Range.
  destruct (l49_maximum_node logits 5 0 ltac:(intros c C; apply Finite, l49_tree_channels_iff; exact C))
    as [Out [[best [Best Equal]] Upper]].
  cbv zeta in Out, Equal, Upper.
  apply l49_tree_channels_iff in Best.
  split; [exact Out|]. split.
  - exists best. split; [exact Best|]. now unfold warp_row_root; rewrite Equal.
  - intros c C. split; [now apply Finite|]. split.
    + apply Upper, l49_tree_channels_iff. exact C.
    + unfold warp_row_root. rewrite Equal. now apply Range.
Qed.

Definition l49_finite_max_combine (combine:Z->Z->Z) :=
  forall left right, policy_finite left -> policy_finite right ->
  policy_finite (combine left right) /\
  fp32_word_real (combine left right)=Rmax (fp32_word_real left) (fp32_word_real right).

Lemma l49_xor_max_level :
  forall combine leaves reference level lane,
  l49_finite_max_combine combine ->
  (forall j, (j<32)%nat -> policy_finite (leaves j) /\ policy_finite (reference j) /\
    fp32_word_real (leaves j)=fp32_word_real (reference j)) ->
  (level<=5)%nat -> (lane<32)%nat ->
  let direct:=l49_xor_value combine leaves level lane in
  let oriented:=warp_row_lane_value 5 policy_max_step reference level lane in
  policy_finite direct /\ policy_finite oriented /\ fp32_word_real direct=fp32_word_real oriented.
Proof.
  intros combine leaves reference level. induction level as [|level IH];
    intros lane Combine Leaves Levels Lane direct oriented.
  - unfold direct,oriented. cbn [l49_xor_value].
    rewrite warp_row_lane_value_initial by exact Lane. apply Leaves,Lane.
  - set (peer:=warp_row_peer 5 level lane).
    assert (Peer : (peer<32)%nat).
    { unfold peer. change (warp_row_peer 5 level lane<warp_row_width 5)%nat.
      apply warp_row_peer_in_segment; [lia|lia|exact Lane]. }
    destruct (IH lane Combine Leaves ltac:(lia) Lane) as [LF [OLF LR]].
    destruct (IH peer Combine Leaves ltac:(lia) Peer) as [RF [ORF RR]].
    cbv zeta in LF,OLF,LR,RF,ORF,RR.
    unfold direct,oriented. cbn [l49_xor_value]. fold peer.
    rewrite <- (warp_row_combine_level 5 policy_max_step reference level lane) by (lia || exact Lane).
    fold peer. destruct (Combine _ _ LF RF) as [Direct Value]. unfold warp_row_combine.
    destruct (warp_row_high 5 level lane).
    + destruct (policy_max_step_finite _ _ ORF OLF) as [Model ModelValue].
      split; [exact Direct|]. split; [exact Model|].
      rewrite Value,ModelValue,LR,RR. apply Rmax_comm.
    + destruct (policy_max_step_finite _ _ OLF ORF) as [Model ModelValue].
      split; [exact Direct|]. split; [exact Model|]. now rewrite Value,ModelValue,LR,RR.
Qed.

Theorem l49_xor_channel_maximum_by : forall combine logits spread lane,
  l49_finite_max_combine combine -> (lane<32)%nat ->
  (forall channel, (channel<64)%nat -> policy_finite (logits channel)) ->
  (forall left right, (left<64)%nat -> (right<64)%nat ->
    fp32_word_real (logits left)-fp32_word_real (logits right)<=spread) ->
  policy_row_max 64 logits (l49_xor_value combine (l49_pair combine logits) 5 lane) spread.
Proof.
  intros combine logits spread lane Combine Lane Finite Spread.
  assert (Leaves : forall j, (j<32)%nat ->
    policy_finite (l49_pair combine logits j) /\ policy_finite (l49_pair policy_max_step logits j) /\
    fp32_word_real (l49_pair combine logits j)=fp32_word_real (l49_pair policy_max_step logits j)).
  { intros j J. unfold l49_pair.
    assert (L : policy_finite (logits j)) by (apply Finite;lia).
    assert (R : policy_finite (logits (j+32)%nat)) by (apply Finite;lia).
    destruct (Combine _ _ L R) as [DO DR].
    destruct (policy_max_step_finite _ _ L R) as [RO RR]. split; [exact DO|]. split; [exact RO|congruence]. }
  destruct (l49_xor_max_level _ _ _ 5 lane Combine Leaves ltac:(lia) Lane) as [Real [Oriented Match]].
  cbv zeta in Real,Match. rewrite warp_row_all_lanes_root in Match.
  destruct (l49_channel_maximum logits spread Finite Spread) as [Model [Attained Terms]].
  split; [exact Real|]. rewrite Match. split; assumption.
Qed.

Theorem l49_xor_channel_maximum : forall logits spread lane,
  (lane<32)%nat ->
  (forall channel, (channel<64)%nat -> policy_finite (logits channel)) ->
  (forall left right, (left<64)%nat -> (right<64)%nat ->
    fp32_word_real (logits left)-fp32_word_real (logits right)<=spread) ->
  policy_row_max 64 logits (l49_xor_value policy_max_step (l49_pair policy_max_step logits) 5 lane) spread.
Proof. intros. now apply l49_xor_channel_maximum_by; [exact policy_max_step_finite|..]. Qed.
