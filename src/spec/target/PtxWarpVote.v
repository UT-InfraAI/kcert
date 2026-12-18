(** * PTX Warp Vote, Ballot, Match & Bit-Manipulation Spec (PTX ISA 7.0+, sm_80 & sm_90a)

    Minimal TCB ISA specification and conditional hardware conformance premises
    for warp-wide collective vote/match instructions and 32-bit bit operations:
    - [vote.sync.{all,any,ballot}.b32] with full warp mask [0xffffffff],
    - [match.any.sync.b32] returning the 32-bit lane equivalence bitmask,
    - [popc.b32], [clz.b32], [brev.b32], and special register [%lanemask_lt].

    All derived bijectivity, partition, stream-compaction, and bit-op proofs
    live in [Kcert.Analyses.integer.WarpVoteTheory]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** ** 32-bit word truncation and lane masks *)

Definition warp_full_mask : Z := 4294967295.
Definition u32_mod : Z := 4294967296.

Definition u32_trunc (w : Z) : Z := w mod u32_mod.

Definition lanemask_lt (lane : nat) : Z :=
  Z.shiftl 1 (Z.of_nat lane) - 1.

(** ** Warp vote, ballot, and match.any semantics *)

Definition vote_all_eval (pred : nat -> bool) : bool :=
  forallb pred (seq 0 32).

Definition vote_any_eval (pred : nat -> bool) : bool :=
  existsb pred (seq 0 32).

Fixpoint vote_ballot_prefix (pred : nat -> bool) (n : nat) : Z :=
  match n with
  | O => 0
  | S n' =>
      if pred n' then Z.lor (vote_ballot_prefix pred n') (Z.shiftl 1 (Z.of_nat n'))
      else vote_ballot_prefix pred n'
  end.

Definition vote_ballot_eval (pred : nat -> bool) : Z :=
  vote_ballot_prefix pred 32.

Definition match_any_eval (words : nat -> Z) (lane : nat) : Z :=
  vote_ballot_eval (fun i => Z.eqb (u32_trunc (words i)) (u32_trunc (words lane))).

(** ** 32-bit bit-manipulation instructions ([popc.b32], [clz.b32], [brev.b32]) *)

Fixpoint popc_bits (w : Z) (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S n' => ((if Z.testbit w (Z.of_nat n') then 1 else 0) + popc_bits w n')%nat
  end.

Definition popc_b32 (w : Z) : nat := popc_bits w 32.

Fixpoint clz_bits (w : Z) (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S n' => if Z.testbit w (Z.of_nat n') then 0%nat else S (clz_bits w n')
  end.

Definition clz_b32 (w : Z) : nat := clz_bits w 32.

Definition brev_b32 (w : Z) : Z :=
  vote_ballot_eval (fun i => Z.testbit w (31 - Z.of_nat i)).

(** ** Conditional hardware conformance premises (zero axioms) *)

Inductive warp_vote_op : Type :=
| VoteAll | VoteAny | VoteBallot | MatchAny.

Record warp_vote_call : Type := mk_warp_vote_call {
  wvc_present : nat -> bool; wvc_mask : Z; wvc_op : warp_vote_op;
  wvc_preds : nat -> bool; wvc_words : nat -> Z
}.

Definition warp_vote_device : Type := warp_vote_call -> nat -> option Z.

Definition warp_vote_eval (op : warp_vote_op) (preds : nat -> bool)
    (words : nat -> Z) (lane : nat) : Z :=
  match op with
  | VoteAll    => if vote_all_eval preds then 1 else 0
  | VoteAny    => if vote_any_eval preds then 1 else 0
  | VoteBallot => vote_ballot_eval preds
  | MatchAny   => match_any_eval words lane
  end.

Definition warp_vote_full_call (op : warp_vote_op) (preds : nat -> bool)
    (words : nat -> Z) : warp_vote_call :=
  mk_warp_vote_call (fun lane => Nat.ltb lane 32) warp_full_mask op preds words.

Definition warp_vote_conformance (device : warp_vote_device) : Prop :=
  forall op preds words lane,
    (lane < 32)%nat ->
    device (warp_vote_full_call op preds words) lane =
    Some (warp_vote_eval op preds words lane).

(** The a100@v0 (sm_80) conditional device premise for warp vote/ballot/match. *)
Definition a100_warp_vote_conformance (device : warp_vote_device) : Prop :=
  warp_vote_conformance device.

(** The h100@v0 (sm_90a) conditional device premise for warp vote/ballot/match. *)
Definition h100_warp_vote_conformance (device : warp_vote_device) : Prop :=
  warp_vote_conformance device.
