(** Zero-synchronization source gate and separation lemmas for the #49 compact
    volume channel finish (#1701 Wave 5).
    Verified finish kernel emission lives in [core/CompactVolumeChannelNwpEmission.v]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes NormalizedTypes NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition vcc_exchange_offsets : list nat := [16%nat; 8%nat; 4%nat; 2%nat; 1%nat].

Definition vcc_batch_siteb identity (site:nat*nat*Z) :=
  let '(position,id,upper):=site in
  Nat.eqb position 10 && Nat.eqb identity id && (0<?upper) && (upper<=?17).

Definition vcc_source_gateb bits flags sites function :=
  match nth_error (function_parameters function) 10 with
  | Some (identity,NormalizedIndex)=>
    Z.eqb bits 64 && forallb (fun position=>nth position flags false) (seq 0 10) &&
    existsb (vcc_batch_siteb identity) sites && vcr_match function
  | _=>false end.

Lemma vcc_source_gate_sound : forall bits flags sites function,
  vcc_source_gateb bits flags sites function=true ->
  bits=64 /\ (forall position,(position<10)%nat -> nth position flags false=true) /\ vcr_match function=true /\
  exists identity upper, nth_error (function_parameters function) 10=Some (identity,NormalizedIndex) /\
    In (10%nat,identity,upper) sites /\ 0<upper<=17.
Proof.
  intros bits flags sites function Gate. unfold vcc_source_gateb in Gate.
  destruct (nth_error (function_parameters function) 10) as [[identity ty]|] eqn:Arg; [|discriminate].
  destruct ty;try discriminate.
  repeat rewrite andb_true_iff in Gate.
  destruct Gate as [[[Bits Noalias] Activity] Graph].
  apply Z.eqb_eq in Bits. split; [exact Bits|]. split.
  { intros position Position.
    exact (proj1 (@forallb_forall nat (fun p=>nth p flags false) (seq 0 10)) Noalias position
      ltac:(apply in_seq;lia)). }
  split; [exact Graph|].
  apply existsb_exists in Activity as [[[position id] upper] [In Check]].
  unfold vcc_batch_siteb in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[[Position Id] Positive] Capacity].
  apply Nat.eqb_eq in Position,Id. apply Z.ltb_lt in Positive. apply Z.leb_le in Capacity.
  subst position id. exists identity,upper. repeat split;assumption || reflexivity.
Qed.

Lemma vcc_source_gate_separation : forall cfg signature schema values entries sites function,
  input_contract_valid Index64 cfg signature schema values entries ->
  vcc_source_gateb 64 (native_noalias_mask signature schema) sites function=true ->
  forall position,(position<10)%nat -> native_noalias_argument values position.
Proof.
  intros cfg signature schema values entries sites function Contract Checked position Position.
  destruct (vcc_source_gate_sound _ _ _ _ Checked) as [_ [Separated _]].
  specialize (Separated _ Position).
  eapply native_noalias_mask_sound; [exact Contract|].
  destruct (nth_error (native_noalias_mask signature schema) position) as [flag|] eqn:Flag.
  - apply nth_error_nth with (d:=false) in Flag. congruence.
  - apply nth_error_None in Flag. rewrite nth_overflow in Separated by exact Flag. discriminate.
Qed.
