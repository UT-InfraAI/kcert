(** * Actual local i1 validity extension followed by the two owned stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.IterationFootprints publication.PublicationBindingFrame publication.ValidityPublicationValue publication.BlockPublicationLedger.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication vector.LanePublicationControl.
Import ListNotations.
Definition boolean_local_types:=[FloatingType Binary32;ScalarType(Integer W1)].
Theorem boolean_local_results_actual_words : forall iw values,
  Forall2(defined_runtime_value iw)boolean_local_types values ->exists partial flag,
  values=[FloatingBinding(FloatBits Binary32 partial);ScalarBinding(Bits(Integer W1)flag)] /\
  floating_raw_valid Binary32 partial /\value_well_formed iw(Bits(Integer W1)flag).
Proof.
  intros iw values Values;unfold boolean_local_types in Values;inversion Values as [|ty first types rest First Rest];subst;
    inversion Rest as [|ty second types tail Second Tail];subst;inversion Tail;subst.
  destruct first as [scalar|view|[format raw|format]|format view];cbn [defined_runtime_value]in First;try contradiction.
  destruct second as [[actual flag|actual]|other_view|floating|other_format other_view];cbn [defined_runtime_value]in Second;try contradiction.
  destruct First as [Format Raw],Second as [Actual Valid];subst format actual;exists raw,flag;auto.
Qed.
Theorem actual_boolean_extension_and_two_owned_publications : forall iw cfg context memory partial_view flag_view extent lane partial flag
  partial_source partial_value flag_source flag_value validity_value index_id barrier following env,
  check_execution_context iw context=Returned tt ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  view_allocation partial_view<>view_allocation flag_view ->(0<=lane<extent)%Z ->
  floating_raw_valid Binary32 partial ->value_well_formed iw(Bits(Integer W1)flag) ->env flag_value=None ->
  publication_bindings partial_source flag_source index_id partial_view flag_view lane env ->
  env partial_value=Some(FloatingBinding(FloatBits Binary32 partial)) ->env validity_value=Some(ScalarBinding(Bits(Integer W1)flag)) ->
  exists local final,
  thread_execution iw cfg context(ThreadRunning ReturnExit[]
    (RegionDo(validity_word_instruction flag_value validity_value)
      (two_word_publication_region partial_source partial_value flag_source flag_value index_id barrier following))env FinishThread)memory
    (publication_barrier_control barrier following local)final /\
  memory_initialized_extension memory final /\
  published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane /\
  local flag_value=Some(ScalarBinding(Bits(Integer W32)flag)) /\(flag=0%Z \/flag=1%Z).
Proof.
  intros iw cfg context memory partial_view flag_view extent lane partial flag partial_source partial_value flag_source flag_value validity_value
    index_id barrier following env Context PartialAccess FlagAccess Distinct Range Raw Flag Fresh Bindings PartialValue ValidityValue.
  destruct(actual_bound_validity_word_step iw cfg context memory ReturnExit[] flag_value validity_value
    (two_word_publication_region partial_source partial_value flag_source flag_value index_id barrier following)env FinishThread flag
    Context ValidityValue Flag Fresh)as [local[Extended[FlagValue[Frame[Boolean Wide]]]]].
  assert(NextBindings:publication_bindings partial_source flag_source index_id partial_view flag_view lane local).
  { eapply publication_bindings_stable;[exact Frame|exact Bindings]. }
  destruct NextBindings as [PartialSource[FlagSource Tid]].
  assert(NextPartial:local partial_value=Some(FloatingBinding(FloatBits Binary32 partial)))by(eapply Frame;exact PartialValue).
  destruct(actual_dense_two_word_publication iw cfg context memory partial_view flag_view extent lane partial flag ReturnExit[]
    partial_source partial_value flag_source flag_value index_id(RegionDo(BarrierInstruction barrier[])following)local FinishThread
    Context PartialAccess FlagAccess Distinct Range Raw Wide PartialSource NextPartial FlagSource FlagValue Tid)
    as [middle[final[first[second[FirstStep[FirstEvent[SecondStep[SecondEvent Result]]]]]]]].
  destruct Result as [Memory[_[_[_[_[_[_[PartialReady FlagReady]]]]]]]].
  exists local,final;split.
  - econstructor;[exact Extended|];econstructor;[exact FirstStep|];econstructor;[exact SecondStep|constructor].
  - auto.
Qed.
