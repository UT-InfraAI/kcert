(** * Native pointer promises derived only from the immutable caller schema.
    A marked argument is explicitly separated from every other pointer argument.
    This analysis adds no caller condition and uses no concrete witness. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.

Definition native_pointer_typeb ty := match ty with
  | MemrefType _ | FloatingMemrefType _ _=>true | _=>false end.
Definition native_pointer_positionb signature position := match nth_error signature position with
  | Some ty=>native_pointer_typeb ty | None=>false end.
Definition native_pointer_positions signature :=
  filter (native_pointer_positionb signature) (seq 0 (List.length signature)).
Definition native_contract_separatesb schema first second :=
  existsb (fun pair=>
    (Nat.eqb (fst pair) first && Nat.eqb (snd pair) second) ||
    (Nat.eqb (fst pair) second && Nat.eqb (snd pair) first)) (contract_separations schema).
Definition native_argument_noaliasb signature schema position :=
  native_pointer_positionb signature position &&
  forallb (fun other=>Nat.eqb position other || native_contract_separatesb schema position other)
    (native_pointer_positions signature).
Definition native_noalias_mask signature schema :=
  map (native_argument_noaliasb signature schema) (seq 0 (List.length signature)).

Lemma native_pointer_positions_complete : forall signature position,
  native_pointer_positionb signature position=true -> In position (native_pointer_positions signature).
Proof.
  intros signature position Pointer;unfold native_pointer_positions;apply filter_In;split;[|exact Pointer].
  apply in_seq;split;[lia|].
  unfold native_pointer_positionb in Pointer.
  destruct (nth_error signature position) eqn:Found;[|discriminate].
  apply nth_error_Some;congruence.
Qed.

Lemma native_contract_separates_sound : forall schema values first second,
  Forall (argument_separation values) (contract_separations schema) ->
  native_contract_separatesb schema first second=true -> argument_separation values (first,second).
Proof.
  intros schema values first second Separations Checked.
  unfold native_contract_separatesb in Checked;apply existsb_exists in Checked as [[left right] [Member Checked]].
  rewrite Forall_forall in Separations;specialize (Separations (left,right) Member).
  cbn in Checked;apply Bool.orb_true_iff in Checked as [Forward|Reverse];
    apply Bool.andb_true_iff in Forward as [Left Right] || apply Bool.andb_true_iff in Reverse as [Right Left];
    apply Nat.eqb_eq in Left,Right;subst.
  - exact Separations.
  - destruct Separations as [a [b [A [B Different]]]];exists b,a;cbn;repeat split;try assumption;congruence.
Qed.

Lemma runtime_argument_pointer_exists : forall iw signature values position,
  runtime_arguments_valid iw signature values -> native_pointer_positionb signature position=true ->
  exists view,argument_view values position=Some view.
Proof.
  intros iw signature values position Typed;revert position.
  induction Typed as [|ty value signature values Head Tail IH];intros [|position] Pointer;
    cbn [native_pointer_positionb nth_error] in Pointer;try discriminate.
  - destruct ty,value;cbn [native_pointer_typeb runtime_binding_check] in Pointer,Head;
      try discriminate; eexists;reflexivity.
  - apply IH;exact Pointer.
Qed.

Lemma runtime_argument_view_pointer : forall iw signature values position view,
  runtime_arguments_valid iw signature values -> argument_view values position=Some view ->
  native_pointer_positionb signature position=true.
Proof.
  intros iw signature values position view Typed;revert position view.
  induction Typed as [|ty value signature values Head Tail IH];intros [|position] view Found;
    cbn [argument_view nth_error] in Found;try discriminate.
  - destruct value,ty;cbn [runtime_binding_check] in Head;try discriminate;
      cbn [native_pointer_positionb native_pointer_typeb];reflexivity.
  - eapply IH;exact Found.
Qed.

Definition native_noalias_argument values position : Prop :=
  (exists view,argument_view values position=Some view) /\
  forall other first second,position<>other ->
    argument_view values position=Some first -> argument_view values other=Some second ->
    view_allocation first<>view_allocation second.

Theorem native_argument_noalias_sound : forall iw cfg signature schema values entries position,
  input_contract_valid iw cfg signature schema values entries ->
  native_argument_noaliasb signature schema position=true -> native_noalias_argument values position.
Proof.
  intros iw cfg signature schema values entries position Contract Checked.
  destruct Contract as [Typed [_ [_ [_ [_ [_ Separations]]]]]].
  unfold native_argument_noaliasb in Checked;apply Bool.andb_true_iff in Checked as [Pointer Others].
  split;[eapply runtime_argument_pointer_exists;eassumption|].
  intros other first second Different First Second.
  assert (Member:In other (native_pointer_positions signature)).
  { apply native_pointer_positions_complete;eapply runtime_argument_view_pointer;eassumption. }
  rewrite forallb_forall in Others;specialize (Others other Member).
  apply Bool.orb_true_iff in Others as [Equal|Separated].
  - apply Nat.eqb_eq in Equal;contradiction.
  - destruct (native_contract_separates_sound schema values position other Separations Separated)
      as [a [b [A [B Apart]]]].
    cbn in A,B;rewrite First in A;rewrite Second in B;inversion A;inversion B;subst;exact Apart.
Qed.

Theorem native_noalias_mask_sound : forall iw cfg signature schema values entries position,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error (native_noalias_mask signature schema) position=Some true ->
  native_noalias_argument values position.
Proof.
  intros iw cfg signature schema values entries position Contract Marked.
  unfold native_noalias_mask in Marked;rewrite nth_error_map in Marked.
  destruct (nth_error (seq 0 (List.length signature)) position) as [actual|] eqn:Found;[|discriminate].
  assert (Bound:(position<List.length signature)%nat).
  { assert (Exists:nth_error (seq 0 (List.length signature)) position<>None) by congruence.
    apply nth_error_Some in Exists;rewrite length_seq in Exists;exact Exists. }
  rewrite nth_error_seq in Found;apply Nat.ltb_lt in Bound;rewrite Bound in Found;cbn in Found;inversion Found;subst.
  cbn in Marked;inversion Marked;eapply native_argument_noalias_sound;eassumption.
Qed.

Theorem native_noalias_mask_length : forall signature schema,
  List.length (native_noalias_mask signature schema)=List.length signature.
Proof. intros;unfold native_noalias_mask;rewrite map_length,seq_length;reflexivity. Qed.

Theorem native_noalias_complete_allocation_ranges : forall iw cfg signature schema values entries position other first second a b,
  input_contract_valid iw cfg signature schema values entries ->
  native_argument_noaliasb signature schema position=true -> position<>other ->
  argument_view values position=Some first -> argument_view values other=Some second ->
  listed_memory entries (view_allocation first)=Some a -> listed_memory entries (view_allocation second)=Some b ->
  allocation_live a=true -> allocation_live b=true -> allocation_domain a=allocation_domain b ->
  (allocation_base a+allocation_size a<=allocation_base b \/ allocation_base b+allocation_size b<=allocation_base a)%Z.
Proof.
  intros iw cfg signature schema values entries position other first second a b Contract Marked Different First Second A B AliveA AliveB Domain.
  destruct (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Marked) as [_ Apart].
  eapply (input_contract_memory_disjoint _ _ _ _ _ _ Contract);[eapply Apart;eassumption|exact A|exact B|exact AliveA|exact AliveB|exact Domain].
Qed.

(** Canonical mappings include both physical and virtual complete allocation
    ranges. The native promise is not limited to observed output cells. *)
Theorem native_noalias_canonical_mappings : forall iw cfg signature schema values entries position other first second p q,
  input_contract_valid iw cfg signature schema values entries ->
  native_argument_noaliasb signature schema position=true -> position<>other ->
  argument_view values position=Some first -> argument_view values other=Some second ->
  lookup_mapping (view_allocation first) (listed_bindings entries)=Some p ->
  lookup_mapping (view_allocation second) (listed_bindings entries)=Some q ->
  mapping_pair_disjoint (listed_memory entries) p q.
Proof.
  intros iw cfg signature schema values entries position other first second p q Contract Marked Different First Second P Q.
  destruct (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Marked) as [_ Apart].
  destruct (lookup_mapping_in _ _ _ P) as [MemberP IdP].
  destruct (lookup_mapping_in _ _ _ Q) as [MemberQ IdQ].
  destruct Contract as [_ [_ [[_ [_ Pairs]] _]]].
  eapply mappings_pairwise_separate;[exact Pairs|exact MemberP|exact MemberQ|].
  rewrite IdP,IdQ;eapply Apart;eassumption.
Qed.
