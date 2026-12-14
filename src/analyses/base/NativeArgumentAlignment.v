(** * Native pointer alignment derived only from the immutable caller schema.
    A marked pointer argument has a buffer requirement whose alignment is a
    power of two. Every valid caller maps that view at an aligned address.
    Only alignments larger than the view's element storage size are marked:
    the element size is already the natural ABI alignment, and the emitted
    pointer-to-integer assumption would otherwise block readonly-load
    inference downstream without adding information. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation.
Import ListNotations.
Open Scope Z_scope.

Definition native_alignment_powerb alignment := (1<?alignment) && (Z.land alignment (alignment-1)=?0).
Definition native_alignment_requirementb position requirement :=
  Nat.eqb (buffer_argument requirement) position && native_alignment_powerb (buffer_alignment requirement).
Definition native_pointer_element_bytes ty : Z := match ty with
  | MemrefType constraints | FloatingMemrefType _ constraints=>Z.of_nat (storage_bytes (constraint_element constraints))
  | _=>0 end.
Definition native_alignment_informativeb signature position alignment :=
  match nth_error signature position with
  | Some ty=>native_pointer_element_bytes ty <? alignment | None=>false end.
Definition native_argument_alignment signature schema position : option Z :=
  if native_pointer_positionb signature position then
    match find (native_alignment_requirementb position) (contract_buffers schema) with
    | Some requirement=>if native_alignment_informativeb signature position (buffer_alignment requirement)
        then Some (buffer_alignment requirement) else None
    | None=>None end
  else None.
Definition native_alignment_mask signature schema :=
  map (native_argument_alignment signature schema) (seq 0 (List.length signature)).

Definition native_aligned_argument bindings values position alignment : Prop :=
  exists view,argument_view values position=Some view /\ view_mapping_aligned bindings view alignment.

Theorem native_argument_alignment_sound : forall iw cfg signature schema values entries position alignment,
  input_contract_valid iw cfg signature schema values entries ->
  native_argument_alignment signature schema position=Some alignment ->
  1<alignment /\ native_aligned_argument (listed_bindings entries) values position alignment.
Proof.
  intros iw cfg signature schema values entries position alignment Contract Marked.
  destruct Contract as [_ [_ [_ [_ [_ [Buffers _]]]]]].
  unfold native_argument_alignment in Marked.
  destruct (native_pointer_positionb signature position);[|discriminate].
  destruct (find (native_alignment_requirementb position) (contract_buffers schema)) as [requirement|] eqn:Found;[|discriminate].
  destruct (native_alignment_informativeb signature position (buffer_alignment requirement));[|discriminate].
  injection Marked as <-.
  destruct (find_some _ _ Found) as [Member Selected].
  unfold native_alignment_requirementb,native_alignment_powerb in Selected.
  rewrite !Bool.andb_true_iff,Nat.eqb_eq,Z.ltb_lt in Selected;destruct Selected as [Argument [Above _]].
  rewrite Forall_forall in Buffers;destruct (Buffers requirement Member) as [view [allocation [View [_ [_ [_ [Mapped _]]]]]]].
  split;[exact Above|exists view;rewrite <-Argument;split;assumption].
Qed.

Theorem native_alignment_mask_lookup : forall signature schema position alignment,
  nth_error (native_alignment_mask signature schema) position=Some (Some alignment) ->
  native_argument_alignment signature schema position=Some alignment.
Proof.
  intros signature schema position alignment Marked.
  unfold native_alignment_mask in Marked;rewrite nth_error_map in Marked.
  destruct (nth_error (seq 0 (List.length signature)) position) as [actual|] eqn:Found;[|discriminate].
  assert (Bound:(position<List.length signature)%nat).
  { assert (Exists:nth_error (seq 0 (List.length signature)) position<>None) by congruence.
    apply nth_error_Some in Exists;rewrite length_seq in Exists;exact Exists. }
  rewrite nth_error_seq in Found;apply Nat.ltb_lt in Bound;rewrite Bound in Found;cbn in Found;inversion Found;subst.
  cbn in Marked;inversion Marked;reflexivity.
Qed.

Theorem native_alignment_mask_sound : forall iw cfg signature schema values entries position alignment,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error (native_alignment_mask signature schema) position=Some (Some alignment) ->
  1<alignment /\ native_aligned_argument (listed_bindings entries) values position alignment.
Proof.
  intros;eapply native_argument_alignment_sound;[eassumption|apply native_alignment_mask_lookup;assumption].
Qed.

Theorem native_alignment_mask_length : forall signature schema,
  List.length (native_alignment_mask signature schema)=List.length signature.
Proof. intros;unfold native_alignment_mask;rewrite length_map,length_seq;reflexivity. Qed.
