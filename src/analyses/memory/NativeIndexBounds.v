(** * Native index predicates derived from existing nonnegative caller clauses.
    Missing or unsupported clauses omit a promise. Caller domains are unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments base.InputFacts memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Definition native_index_positionb signature position := match nth_error signature position with
  | Some (ScalarType Index)=>true | _=>false end.
Lemma native_index_position_type : forall signature position,
  native_index_positionb signature position=true -> nth_error signature position=Some (ScalarType Index).
Proof.
  intros signature position Checked;unfold native_index_positionb in Checked.
  destruct (nth_error signature position) as [ty|] eqn:Found;[|discriminate].
  destruct ty as [scalar|constraints|format|format constraints];try discriminate.
  destruct scalar;try discriminate;reflexivity.
Qed.
Definition native_index_upper iw signature schema position :=
  if native_index_positionb signature position then
    match find_scalar_requirement (contract_scalars schema) position with
    | Some requirement=>if (0<=?scalar_lower requirement) &&
        (scalar_lower requirement<=?scalar_upper requirement) &&
        (scalar_upper requirement+1<?scalar_half iw Index) then Some (scalar_upper requirement+1) else None
    | None=>None end
  else None.
Lemma native_index_upper_type : forall iw signature schema position upper,
  native_index_upper iw signature schema position=Some upper ->
  nth_error signature position=Some (ScalarType Index).
Proof.
  intros;unfold native_index_upper in H.
  destruct (native_index_positionb signature position) eqn:Typed;[|discriminate].
  apply native_index_position_type;exact Typed.
Qed.
Theorem native_index_upper_sound : forall iw cfg signature schema values entries position upper,
  input_contract_valid iw cfg signature schema values entries ->
  native_index_upper iw signature schema position=Some upper ->
  exists bits,nth_error values position=Some (ScalarBinding (Bits Index bits)) /\
    value_well_formed iw (Bits Index bits) /\ 0<=bits<upper /\ 0<upper<scalar_half iw Index.
Proof.
  intros iw cfg signature schema values entries position upper Contract Checked.
  unfold native_index_upper in Checked.
  destruct (native_index_positionb signature position) eqn:IndexType;[|discriminate].
  apply native_index_position_type in IndexType.
  destruct (find_scalar_requirement (contract_scalars schema) position) as [requirement|] eqn:Requirement;[|discriminate].
  destruct ((0<=?scalar_lower requirement) && (scalar_lower requirement<=?scalar_upper requirement) &&
    (scalar_upper requirement+1<?scalar_half iw Index)) eqn:Bounds;[|discriminate].
  inversion Checked;subst upper.
  repeat rewrite Bool.andb_true_iff in Bounds;destruct Bounds as [[Lower Ordered] Upper].
  apply Z.leb_le in Lower,Ordered;apply Z.ltb_lt in Upper.
  destruct (checked_argument_bound _ _ _ _ _ _ _ _ Contract Requirement) as [number [Number Range]].
  destruct (nth_error values position) as [value|] eqn:Binding.
  2:{ unfold argument_integer in Number;rewrite Binding in Number;discriminate. }
  destruct (input_contract_integer_argument _ _ _ _ _ _ _ _ _ Contract IndexType Binding) as [bits [Value WellFormed]].
  subst value;unfold argument_integer in Number;rewrite Binding in Number.
  rewrite (proj2 (value_wfb_spec _ _) WellFormed) in Number;inversion Number;subst number.
  assert (Canonical:signed_bits iw Index bits=bits).
  { apply signed_nonnegative_canonical;[exact WellFormed|lia]. }
  rewrite Canonical in Range;exists bits;split;[reflexivity|].
  split;[exact WellFormed|];split;lia.
Qed.
Theorem native_index_upper_unsigned_predicate : forall iw cfg signature schema values entries position upper,
  input_contract_valid iw cfg signature schema values entries ->
  native_index_upper iw signature schema position=Some upper ->
  exists bits,nth_error values position=Some (ScalarBinding (Bits Index bits)) /\ (bits<?upper)=true.
Proof.
  intros;destruct (native_index_upper_sound _ _ _ _ _ _ _ _ H H0) as [bits [Binding [_ [Range _]]]].
  exists bits;split;[exact Binding|apply Z.ltb_lt;lia].
Qed.

Definition native_index_bound_mask iw signature schema :=
  map (native_index_upper iw signature schema) (seq 0 (List.length signature)).
Lemma native_index_bound_mask_lookup : forall iw signature schema position upper,
  nth_error (native_index_bound_mask iw signature schema) position=Some (Some upper) ->
  native_index_upper iw signature schema position=Some upper.
Proof.
  intros iw signature schema position upper Marked.
  unfold native_index_bound_mask in Marked;rewrite nth_error_map in Marked.
  destruct (nth_error (seq 0 (List.length signature)) position) as [actual|] eqn:Found;[|discriminate].
  assert (Exists:nth_error (seq 0 (List.length signature)) position<>None) by congruence.
  apply nth_error_Some in Exists;rewrite length_seq in Exists;apply Nat.ltb_lt in Exists.
  rewrite nth_error_seq,Exists in Found;cbn in Found;inversion Found;subst.
  cbn in Marked;inversion Marked;reflexivity.
Qed.
Theorem native_index_bound_mask_sound : forall iw cfg signature schema values entries position upper,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error (native_index_bound_mask iw signature schema) position=Some (Some upper) ->
  exists bits,nth_error values position=Some (ScalarBinding (Bits Index bits)) /\
    value_well_formed iw (Bits Index bits) /\ 0<=bits<upper /\ 0<upper<scalar_half iw Index.
Proof.
  intros;eapply native_index_upper_sound;[exact H|eapply native_index_bound_mask_lookup;exact H0].
Qed.
Theorem native_index_bound_mask_length : forall iw signature schema,
  List.length (native_index_bound_mask iw signature schema)=List.length signature.
Proof. intros;unfold native_index_bound_mask;rewrite length_map,length_seq;reflexivity. Qed.
