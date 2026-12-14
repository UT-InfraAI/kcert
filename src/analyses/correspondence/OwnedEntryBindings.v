(** * Static entry typing for compiler-owned attributions.
    The reservation identity is chosen at invocation entry. Its identity does
    not change the declaration's runtime type. Caller bindings remain intact. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Memref TypedStorage TypedMemref StaticScratch StaticAttributions
  KernelArguments LaunchContext ThreadStep Interleaving Barrier Invocation AttributedInvocation NormalizedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractInitialization.
Import ListNotations.

Definition entry_test_reservation : scratch_reservation :=
  {|scratch_identity:=0;scratch_owner_id:=BlockScratch 0;scratch_abstract_base:=0;
    scratch_virtual_base:=0;scratch_byte_size:=0|}.

Lemma attribution_runtime_check_reservation_independent : forall iw ty declaration first second,
  runtime_binding_check iw ty (attribution_binding declaration first)=
  runtime_binding_check iw ty (attribution_binding declaration second).
Proof.
  intros iw [scalar|constraints|format|format constraints] declaration first second;
  unfold attribution_binding;destruct(attribution_format declaration);cbn [runtime_binding_check];try reflexivity;
  unfold eval_memref_cast;cbv [attribution_descriptor descriptor_shape_check descriptor_layout_check typed_view_check
    view_element view_space view_extents view_strides view_offset typed_view_kind typed_view_layout];
  repeat match goal with |-context[if ?condition then _ else _]=>destruct condition end;reflexivity.
Qed.

Definition owned_entry_types kernel :=
  skipn (List.length(decoded_function_parameters kernel))
    (decoded_argument_types(decoded_function_region kernel)).
Definition owned_entry_pair_check iw (pair:static_attribution*runtime_type) :=
  runtime_binding_check iw (snd pair)(attribution_binding(fst pair)entry_test_reservation).
Definition owned_entry_signature_check iw kernel :=
  list_equalb Nat.eqb (decoded_argument_ids(decoded_function_region kernel))
    (map fst(decoded_function_parameters kernel)++map attribution_identity(decoded_function_attributions kernel)) &&
  list_equalb runtime_type_eqb (decoded_argument_types(decoded_function_region kernel))
    (map snd(decoded_function_parameters kernel)++owned_entry_types kernel) &&
  Nat.eqb(List.length(decoded_function_attributions kernel))(List.length(owned_entry_types kernel)) &&
  forallb(owned_entry_pair_check iw)(combine(decoded_function_attributions kernel)(owned_entry_types kernel)).

Theorem owned_entry_signature_check_sound : forall iw kernel,
  owned_entry_signature_check iw kernel=true ->
  decoded_argument_ids(decoded_function_region kernel)=
    map fst(decoded_function_parameters kernel)++map attribution_identity(decoded_function_attributions kernel) /\
  decoded_argument_types(decoded_function_region kernel)=
    map snd(decoded_function_parameters kernel)++owned_entry_types kernel /\
  Forall2(fun declaration ty=>forall reservation,
    runtime_binding_check iw ty(attribution_binding declaration reservation)=true)
    (decoded_function_attributions kernel)(owned_entry_types kernel).
Proof.
  intros iw kernel Check;unfold owned_entry_signature_check in Check;
  rewrite !Bool.andb_true_iff in Check;destruct Check as [[[Ids Types] Length] Bindings].
  apply (list_equalb_spec _ _ Nat.eqb_eq) in Ids.
  apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Types.
  apply Nat.eqb_eq in Length;split;[exact Ids|];split;[exact Types|].
  clear Ids Types.
  remember(decoded_function_attributions kernel)as declarations.
  remember(owned_entry_types kernel)as types;clear Heqdeclarations Heqtypes.
  revert types Length Bindings;induction declarations as [|declaration rest IH];
    intros [|ty tail] Length Bindings;cbn in *;try discriminate;[constructor|].
  apply Bool.andb_true_iff in Bindings as [Head Tail];constructor.
  - intros reservation;rewrite(attribution_runtime_check_reservation_independent iw ty declaration reservation entry_test_reservation);
    exact Head.
  - apply IH;[congruence|exact Tail].
Qed.

Lemma check_entry_environment_append : forall iw left_ids right_ids left_types right_types env,
  List.length left_ids=List.length left_types ->
  check_entry_environment iw (left_ids++right_ids)(left_types++right_types)env=
  check_entry_environment iw left_ids left_types env && check_entry_environment iw right_ids right_types env.
Proof.
  intros iw left_ids;induction left_ids as [|id ids IH];intros right_ids [|ty types] right_types env Length;
    cbn in Length;try discriminate;cbn [check_entry_environment app];try reflexivity.
  destruct(env id);[rewrite IH by congruence;apply Bool.andb_assoc|reflexivity].
Qed.

Lemma check_entry_environment_existing_frame : forall iw ids types first second,
  (forall id binding,first id=Some binding ->second id=Some binding) ->
  check_entry_environment iw ids types first=true ->check_entry_environment iw ids types second=true.
Proof.
  intros iw ids;induction ids as [|id ids IH];intros [|ty types] first second Frame Check;
    cbn [check_entry_environment] in *;try discriminate;try reflexivity.
  destruct(first id)as[binding|]eqn:Value;[|discriminate];rewrite(Frame _ _ Value);
    apply Bool.andb_true_iff in Check as [Typed Rest];rewrite Typed;cbn;apply IH with(first:=first);assumption.
Qed.

Lemma bound_attributions_entry_checked : forall iw declarations types env instances owner next,
  NoDup(map attribution_identity declarations) ->
  Forall2(fun declaration ty=>forall reservation,
    runtime_binding_check iw ty(attribution_binding declaration reservation)=true)declarations types ->
  bind_attributions env declarations instances owner=Returned next ->
  check_entry_environment iw(map attribution_identity declarations)types next=true.
Proof.
  intros iw declarations types env instances owner next Unique Typed Bound;
  apply check_entry_environment_spec.
  revert env next Unique Bound;
  induction Typed as [|declaration ty rest tail Head Tail IH];intros env next Unique Bound;cbn;[constructor|].
  constructor.
  - destruct(bind_attributions_exact _ _ _ _ _ Unique Bound declaration(or_introl eq_refl))as[instance[Lookup Value]].
    exists(attribution_binding declaration(instance_reservation instance));split;[exact Value|apply Head].
  - inversion Unique as[|id ids Notin RestUnique];subst.
    destruct(lookup_instance instances(attribution_key declaration owner))as[instance|]eqn:Lookup;[|cbn[bind_attributions]in Bound;rewrite Lookup in Bound;discriminate].
    cbn[bind_attributions]in Bound;rewrite Lookup in Bound;
    destruct(bind_fresh env(attribution_identity declaration)(attribution_binding declaration(instance_reservation instance)))
      as[middle|r| |r|r]eqn:Fresh;cbn[bind_execution]in Bound;try discriminate.
    apply IH with(env:=middle);assumption.
Qed.

Theorem attributed_invocation_entry_bindings_checked : forall iw cfg schema settings capabilities kernel contexts values caller instances initial,
  launch_index_width(settings_limits settings)=iw ->settings_memory settings=cfg ->
  input_contract_valid iw cfg(map snd(decoded_function_parameters kernel))schema values caller ->
  NoDup(map fst(decoded_function_parameters kernel)) ->owned_entry_signature_check iw kernel=true ->
  initialize_attributed_invocation settings capabilities(decoded_body(decoded_function_region kernel))contexts
    (decoded_function_parameters kernel)values caller(decoded_function_attributions kernel)instances=Returned initial ->
  initial_bindings_check iw kernel initial=true.
Proof.
  intros iw cfg schema settings capabilities kernel contexts values caller instances initial Index Memory Contract Unique Signature Initialized.
  destruct(owned_entry_signature_check_sound _ _ Signature)as[Ids[Types ScratchTypes]].
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[Coverage[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
  apply check_attribution_coverage_spec in Coverage;destruct Coverage as[[AttributionIds _]_].
  pose proof(contract_entry_environment_checked _ _ _ _ _ _ _ Contract Unique Attached)as Entry.
  pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
  destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers _].
  pose proof(initialize_barriers_pool _ _ _ _ _ _ Barriers)as Pool.
  unfold initial_bindings_check;rewrite Pool;apply forallb_forall;intros thread Hin.
  apply in_map_iff in Hin as[participant[<- Hin]].
  unfold initial_thread_binding_check;cbn[start_collective start_thread thread_state collective_thread seed_body seed_environment initial_thread_control].
  rewrite Ids,Types,check_entry_environment_append by (rewrite !length_map;reflexivity);apply Bool.andb_true_iff;split.
  - eapply check_entry_environment_existing_frame;[|exact Entry].
    intros id binding Value;eapply attributed_invocation_argument_framing;eassumption.
  - rewrite Forall_forall in Bindings;eapply bound_attributions_entry_checked;
      [exact AttributionIds|exact ScratchTypes|exact(Bindings participant Hin)].
Qed.
