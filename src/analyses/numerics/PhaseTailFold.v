(** Exact FP32 word relation for the phase-order tail. Each slot owns a
    strided subsequence of one live plane. Adjacent lanes read adjacent
    local ranks. The final fold consumes slot p*lanes+j in increasing order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith Lia.
From Kcert.Spec.numerics Require Import PolicyChains PolicyOperations PolicySoftmaxWords.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
Import ListNotations.
Open Scope nat_scope.

Definition pt_reads lanes steps slot : list (nat*nat) :=
  map (fun k => (slot / lanes, k*lanes + slot mod lanes)) (seq 0 steps).

Definition pt_partial lanes steps (term:nat->nat->Z) slot :=
  policy_add_fold (fun k => term (slot / lanes) (k*lanes + slot mod lanes)) steps.
Definition pt_partials planes lanes steps term :=
  map (pt_partial lanes steps term) (seq 0 (planes*lanes)).
Definition pt_sum planes lanes steps term :=
  policy_add_fold (pt_partial lanes steps term) (planes*lanes).

(** Replay visits the recorded reads from left to right. The checker compares
    every reported partial and independently replays the final accumulation. *)
Definition pt_replay (words:list Z) := fold_left policy_add words 0%Z.
Definition pt_replay_slot lanes steps (term:nat->nat->Z) slot :=
  pt_replay (map (fun pu => term (fst pu) (snd pu)) (pt_reads lanes steps slot)).
Definition pt_check planes lanes steps term (partials:list Z) total :=
  let expected := map (pt_replay_slot lanes steps term) (seq 0 (planes*lanes)) in
  if list_eq_dec Z.eq_dec partials expected then Z.eqb total (pt_replay partials) else false.

Lemma pt_replay_fold : forall f n, pt_replay (map f (seq 0 n))=policy_add_fold f n.
Proof.
  intros f n. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, map_app. unfold pt_replay in *. rewrite fold_left_app, IH.
  now rewrite Nat.add_0_l.
Qed.

Lemma pt_replay_slot_exact : forall lanes steps term slot,
  pt_replay_slot lanes steps term slot=pt_partial lanes steps term slot.
Proof.
  intros. unfold pt_replay_slot, pt_reads, pt_partial. rewrite map_map. apply pt_replay_fold.
Qed.

Theorem pt_check_spec : forall planes lanes steps term partials total,
  pt_check planes lanes steps term partials total=true <->
  partials=pt_partials planes lanes steps term /\ total=pt_sum planes lanes steps term.
Proof.
  intros. unfold pt_check.
  assert (Same:map (pt_replay_slot lanes steps term) (seq 0 (planes*lanes)) =
               pt_partials planes lanes steps term).
  { apply map_ext. apply pt_replay_slot_exact. }
  rewrite Same. destruct (list_eq_dec _ _ _) as [->|Different].
  - unfold pt_partials,pt_sum. rewrite pt_replay_fold, Z.eqb_eq. tauto.
  - split; [discriminate|tauto].
Qed.

Theorem pt_check_sound : forall (planes lanes steps:nat) (term:nat->nat->Z)
  (partials:list Z) (total:Z), pt_check planes lanes steps term partials total=true ->
  partials=pt_partials planes lanes steps term /\ total=pt_sum planes lanes steps term.
Proof. intros. now apply pt_check_spec. Qed.

(** Every site has a unique (slot,iteration), including the boundary between
    two phases. Lanes/steps may be zero only for an empty domain. *)
Theorem pt_read_iff : forall planes lanes steps slot p u,
  slot<planes*lanes ->
  (In (p,u) (pt_reads lanes steps slot) <->
   p<planes /\ u<steps*lanes /\ slot=p*lanes+u mod lanes).
Proof.
  intros planes lanes steps slot p u Slot.
  assert (L:0<lanes) by nia.
  pose proof (Nat.div_mod_eq slot lanes) as Split.
  pose proof (Nat.mod_upper_bound slot lanes ltac:(lia)) as Low.
  unfold pt_reads. rewrite in_map_iff. split.
  - intros [k [Pair K]]. injection Pair as <- <-. apply in_seq in K.
    destruct (pt_divmod k lanes (slot mod lanes) Low) as [_ Rem]. rewrite Rem.
    repeat split; [apply Nat.Div0.div_lt_upper_bound;nia|apply pt_digit_bound;lia|nia].
  - intros [P [U At]]. exists (u/lanes).
    pose proof (Nat.mod_upper_bound u lanes ltac:(lia)) as R.
    destruct (pt_divmod p lanes (u mod lanes) R) as [Q M].
    rewrite At,Q,M. split.
    + f_equal. pose proof (Nat.div_mod_eq u lanes). nia.
    + apply in_seq. split; [lia|]. apply Nat.Div0.div_lt_upper_bound; nia.
Qed.

(** Interpreting the strided packet theorem in its virtual row order permits
    reuse of the existing packet error bound at depth planes*lanes + steps. *)
Definition pt_packet_term {A:Type} planes lanes (term:nat->nat->A) i :=
  let slots := planes*lanes in let slot := i mod slots in
  term (slot / lanes) ((i / slots)*lanes + slot mod lanes).

Lemma pt_add_fold_ext : forall n f g,
  (forall i,i<n -> f i=g i) -> policy_add_fold f n=policy_add_fold g n.
Proof.
  intros n f g Eq. rewrite <-!pt_replay_fold. f_equal. apply map_ext_in.
  intros i I. apply in_seq in I. apply Eq. lia.
Qed.

Theorem pt_packet_exact : forall planes lanes steps term,
  pt_sum planes lanes steps term =
  policy_packet_sum (pt_packet_term planes lanes term) (planes*lanes) steps.
Proof.
  intros. unfold pt_sum,policy_packet_sum. apply pt_add_fold_ext.
  intros slot Slot. unfold pt_partial. apply pt_add_fold_ext. intros k K.
  unfold pt_packet_term. rewrite (Nat.add_comm slot).
  destruct (pt_divmod k (planes*lanes) slot Slot) as [Q M]. now rewrite Q,M.
Qed.

Lemma pt_sum_ext : forall planes lanes steps f g,
  (forall p u,p<planes -> u<steps*lanes -> f p u=g p u) ->
  pt_sum planes lanes steps f=pt_sum planes lanes steps g.
Proof.
  intros planes lanes steps f g Same. apply pt_add_fold_ext. intros slot S.
  apply pt_add_fold_ext. intros k K. apply Same.
  - apply Nat.Div0.div_lt_upper_bound; nia.
  - apply pt_digit_bound; [assumption|apply Nat.mod_upper_bound;nia].
Qed.

Theorem pt_gather_packet : forall live size offset row read lanes steps (f:Z->Z),
  pt_volume live=steps*lanes ->
  pt_sum 8 lanes steps (fun p u=>f (pt_load live size offset row read p u)) =
  policy_packet_sum (fun i=>f (pt_gather live size offset row read
    (pt_packet_term 8 lanes (pt_logical live) i))) (8*lanes) steps.
Proof.
  intros. transitivity (pt_sum 8 lanes steps
    (fun p u=>f (pt_gather live size offset row read (pt_logical live p u)))).
  - apply pt_sum_ext. intros p u P U. rewrite pt_load_gather by lia. reflexivity.
  - apply pt_packet_exact.
Qed.
