(** * Typed actual local-loop residuals publish both scratch words.
    A compiler checked readonly suffix supplies values. Exact environment frames
    retain the actual physical lane and owned descriptors through ResumeLoop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.Wf_nat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence ThreadRank AccessEvents Trace.
From Kcert.Analyses Require Import admission.OwnedBlockLocalAdmission admission.ValueSuffixControlAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety execution.StructuredControlFrame publication.PublicationBindingFrame publication.BlockPublicationLedger publication.BlockWordPublication collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication publication.OwnedPublicationEventScope.
Import ListNotations.
Open Scope Z_scope.
Definition two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following :=
  RegionDo(StoreInstruction partial_source partial_result[index_id])
    (RegionDo(StoreInstruction flag_source flag_result[index_id])
      (RegionDo(BarrierInstruction barrier[])following)).
Definition flag_publication_region flag_source flag_result index_id barrier following :=
  RegionDo(StoreInstruction flag_source flag_result[index_id])(RegionDo(BarrierInstruction barrier[])following).
Definition publication_barrier_control barrier following env :=
  ThreadRunning ReturnExit [](RegionDo(BarrierInstruction barrier[])following)env FinishThread.
Inductive lane_publication_control iw scope cfg context base
  (sink:checked_value_suffix iw cfg context base)root (partial_source partial_result flag_source flag_result index_id:nat)
  partial_view flag_view lane barrier following : byte_memory->thread_control->Prop :=
| LanePublicationReadonly : forall memory control,
    admitted_readonly_suffix_control iw scope cfg context base sink control ->
    structured_control_frame root(publication_bindings partial_source flag_source index_id partial_view flag_view lane)control ->
    lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
      partial_view flag_view lane barrier following memory control
| LanePublicationFlag : forall memory env flag,
    publication_bindings partial_source flag_source index_id partial_view flag_view lane env ->
    env flag_result=Some(ScalarBinding(Bits(Integer W32)flag)) ->value_well_formed iw(Bits(Integer W32)flag) ->
    published_lane_word iw cfg memory(view_allocation partial_view)lane ->
    lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
      partial_view flag_view lane barrier following memory
      (ThreadRunning ReturnExit [](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread)
| LanePublicationBarrier : forall memory env,
    published_lane_word iw cfg memory(view_allocation partial_view)lane ->
    published_lane_word iw cfg memory(view_allocation flag_view)lane ->
    lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
      partial_view flag_view lane barrier following memory(publication_barrier_control barrier following env).
Lemma actual_lookup_two_words : forall env first second raw flag,
  lookup_bindings env[first;second]=Returned[FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W32)flag)] ->
  env first=Some(FloatingBinding(FloatBits Binary32 raw)) /\env second=Some(ScalarBinding(Bits(Integer W32)flag)).
Proof.
  intros env first second raw flag Lookup;cbn [lookup_bindings]in Lookup.
  destruct(env first)as [a|]eqn:First;[|discriminate];cbn [bind_execution]in Lookup.
  destruct(env second)as [b|]eqn:Second;[|discriminate];cbn [bind_execution lookup_bindings]in Lookup.
  inversion Lookup;subst;auto.
Qed.
Theorem lane_publication_actual_progress : forall iw scope cfg context base
  (sink:checked_value_suffix iw cfg context base)root partial_source partial_result flag_source flag_result index_id
  partial_view flag_view lane barrier following memory control extent,
  scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
  suffix_types _ _ _ _ sink=phase_local_types ->suffix_ids _ _ _ _ sink=[partial_result;flag_result] ->
  suffix_region _ _ _ _ sink=two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  view_allocation partial_view<>view_allocation flag_view ->0<=lane<extent ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->
  (forall env,control<>publication_barrier_control barrier following env) ->
  exists active final,step_thread iw cfg context control memory=Returned(active,final) /\
    memory_initialized_extension memory final /\
    lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
      partial_view flag_view lane barrier following final active.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control extent Scope Context Extension Types Ids Suffix PartialAccess FlagAccess
    Distinct Range Capability NotBarrier.
  destruct Capability as [memory control [Typed Shape] Frame|memory env flag Bindings Flag FlagValid Published|memory env Partial Flag].
  - destruct Typed as [env Models|expected facts types region env rest Tree Models Rest|
      expected types facts env alias_operands alias_results alias_types alias_following alias_result_facts rest OperandTypes Copy Following Models Rest].
    + destruct(checked_value_suffix_ready_values _ _ _ _ sink env Models)as [values[Lookup Defined]].
      rewrite Types in Defined;destruct(phase_local_results_have_actual_store_words _ _ Defined)
        as [raw[flag[Values[Raw[RawValid FlagValid]]]]];subst values.
      rewrite Ids in Lookup;destruct(actual_lookup_two_words _ _ _ _ _ Lookup)as [PartialValue FlagValue].
      destruct(publication_binding_frame_current _ _ _ _ _ _ _ _ _ _ _ _ Frame)as [PartialSource[FlagSource BoundIndex]].
      rewrite Suffix.
      destruct(actual_dense_bound_fp32_publication iw cfg context memory partial_view extent lane raw ReturnExit []
        partial_source partial_result index_id(flag_publication_region flag_source flag_result index_id barrier following)env FinishThread
        Context PartialAccess Range Raw PartialSource PartialValue BoundIndex)
        as [final[event[Step[Event[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
      exists(ThreadRunning ReturnExit [](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread),final;
        split;[exact Step|];split;[exact Memory|].
      eapply LanePublicationFlag;[unfold publication_bindings;auto|exact FlagValue|exact FlagValid|exact Ready].
    + assert(NotReady:forall local,ThreadRunning expected types region env rest<>
        ThreadRunning ReturnExit [](suffix_region _ _ _ _ sink)local FinishThread).
      { intros local E;inversion E;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
      assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink(ThreadRunning expected types region env rest)).
      { constructor;[econstructor;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension NotReady)as [active[Step Next]].
      exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
      eapply LanePublicationReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
    + assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink
       (ThreadRunning YieldExit alias_types(RegionEnd YieldExit alias_operands)env
        (ResumeBranch(suffix_value_parent expected types alias_results alias_following env)rest))).
      { constructor;[eapply SuffixValueControlAlias;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension
       ltac:(intros local Equal;discriminate))as[active[Step Next]].
      exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
      eapply LanePublicationReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
  - destruct Bindings as [PartialSource[FlagSource BoundIndex]].
    destruct(actual_dense_bound_i32_publication iw cfg context memory flag_view extent lane flag ReturnExit [] flag_source flag_result
      index_id(RegionDo(BarrierInstruction barrier[])following)env FinishThread Context FlagAccess Range FlagValid FlagSource Flag BoundIndex)
      as [final[event[Step[Event[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
    destruct(thread_store_event_changes_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step Event)as [_ Effect].
    assert(PartialReady:published_lane_word iw cfg final(view_allocation partial_view)lane).
    { destruct Published as [raw[Word Valid]];exists raw;split;[|exact Valid].
      eapply actual_write_frames_initialized_word;[exact Effect|exact Word|left;rewrite Allocation;exact Distinct]. }
    exists(publication_barrier_control barrier following env),final;split;[exact Step|];split;[exact Memory|].
    constructor;assumption.
  - exfalso;apply(NotBarrier env);reflexivity.
Qed.
Theorem actual_barrier_control_has_both_publications : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result index_id partial_view flag_view lane barrier following memory env,
  suffix_region _ _ _ _ sink=two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory(publication_barrier_control barrier following env) ->
  published_lane_word iw cfg memory(view_allocation partial_view)lane /\
  published_lane_word iw cfg memory(view_allocation flag_view)lane.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id partial_view flag_view
    lane barrier following memory env Suffix Cap.
  unfold publication_barrier_control in Cap. inversion Cap;subst;try discriminate;try auto.
  destruct H as [_ Shape].
  inversion Shape;subst.
  - rewrite Suffix in H1;discriminate.
  - cbn [ReadonlyRegion.readonly_regionb ReadonlyRegion.readonly_instructionb]in H0;discriminate.
Qed.
Theorem actual_other_dense_write_preserves_lane_capability : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result index_id partial_view flag_view lane barrier following memory control final event other_lane,
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->
  write_event_effect cfg memory final event ->event_width event=Store32 ->event_offset event=4*other_lane ->
  (event_allocation event=view_allocation partial_view ->other_lane<>lane) ->
  (event_allocation event=view_allocation flag_view ->other_lane<>lane) ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following final control.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id partial_view flag_view
    lane barrier following memory control final event other_lane Cap Effect Width Offset PartialLane FlagLane.
  assert(Frame:forall view,
    (event_allocation event=view_allocation view ->other_lane<>lane) ->
    published_lane_word iw cfg memory(view_allocation view)lane ->published_lane_word iw cfg final(view_allocation view)lane).
  { intros view Different [raw[Ready Valid]];exists raw;split;[|exact Valid].
    destruct(Nat.eq_dec(event_allocation event)(view_allocation view))as [Equal|Unequal].
    - eapply actual_lane_word_write_preserves_other_lane;[exact Effect|exact Width|exact Offset|exact Ready|apply Different;exact Equal].
    - eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|left;congruence]. }
  destruct Cap.
  - constructor;assumption.
  - eapply LanePublicationFlag;try eassumption;eapply Frame;eassumption.
  - constructor;eapply Frame;eassumption.
Qed.
Theorem actual_other_owner_dense_write_preserves_lane_capability : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result index_id partial_view flag_view lane barrier following memory control final event extent,
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->
  lane=Z.of_N(context_thread(execution_access_context context)) ->
  write_event_effect cfg memory final event ->event_valid iw cfg memory event ->dense_lane_publication_event event ->
  event_owner event<>execution_access_context context ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following final control.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id partial_view flag_view
    lane barrier following memory control final event extent Cap PartialAccess FlagAccess PartialSpace FlagSpace Lane Effect Valid Dense Different.
  destruct Dense as [Domain[Mode[Width Offset]]].
  assert(Shape:dense_lane_publication_event event)by(unfold dense_lane_publication_event;auto).
  eapply actual_other_dense_write_preserves_lane_capability;[exact Cap|exact Effect|exact Width|exact Offset| |].
  - intros Id Equal;apply(other_dense_owner_separates_publication_lane _ _ _ _ _ _ _ PartialAccess PartialSpace Valid Shape Different Id).
    apply N2Z.inj;rewrite <-Lane;exact Equal.
  - intros Id Equal;apply(other_dense_owner_separates_publication_lane _ _ _ _ _ _ _ FlagAccess FlagSpace Valid Shape Different Id).
    apply N2Z.inj;rewrite <-Lane;exact Equal.
Qed.
Theorem lane_publication_control_positive : forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
  partial_view flag_view lane barrier following memory control,
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->control_positive control.
Proof.
  intros;destruct H;[eapply suffix_value_control_positive;exact(readonly_suffix_typed _ _ _ _ _ _ _ H)|exact I|exact I].
Qed.
Theorem lane_publication_boundary_case : forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
  partial_view flag_view lane barrier following memory control,
  suffix_region _ _ _ _ sink=two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->
  (exists env,control=publication_barrier_control barrier following env) \/
  (forall env,control<>publication_barrier_control barrier following env).
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id partial_view flag_view lane
    barrier following memory control Suffix Cap;destruct Cap.
  - right;intros env Equal;subst control;destruct H as [_ Shape];unfold publication_barrier_control in Shape;
      inversion Shape;subst.
    + rewrite Suffix in H1;discriminate.
    + cbn [ReadonlyRegion.readonly_regionb ReadonlyRegion.readonly_instructionb]in H0;discriminate.
  - right;intros other Equal;unfold flag_publication_region,publication_barrier_control in Equal;discriminate.
  - left;exists env;reflexivity.
Qed.
Theorem lane_publication_total_to_actual_barrier : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result index_id partial_view flag_view lane barrier following extent,
  scope context ->check_execution_context iw context=Returned tt ->
  suffix_types _ _ _ _ sink=phase_local_types ->suffix_ids _ _ _ _ sink=[partial_result;flag_result] ->
  suffix_region _ _ _ _ sink=two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following ->
  view_allocation partial_view<>view_allocation flag_view ->0<=lane<extent ->
  forall memory control,
  memory_initialized_extension base memory ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
    partial_view flag_view lane barrier following memory control ->
  exists env final,thread_execution iw cfg context control memory(publication_barrier_control barrier following env)final /\
    memory_initialized_extension memory final /\
    published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id partial_view flag_view lane
    barrier following extent Scope Context Types Ids Suffix Different Range.
  assert(Total:forall bound memory control,thread_variant iw control=bound ->
    memory_initialized_extension base memory ->
    dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
    dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
    lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result index_id
      partial_view flag_view lane barrier following memory control ->
    exists env final,thread_execution iw cfg context control memory(publication_barrier_control barrier following env)final /\
      memory_initialized_extension memory final /\
      published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane).
  { intro bound;induction bound using lt_wf_ind;intros memory control Rank Extension PartialAccess FlagAccess Cap.
    destruct(lane_publication_boundary_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix Cap)as [[env Equal]|NotBarrier].
    - subst control;destruct(actual_barrier_control_has_both_publications _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix Cap)as [Partial Flag].
      exists env,memory;split;[constructor|];split;[apply memory_initialized_extension_refl|auto].
    - destruct(lane_publication_actual_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Scope Context Extension Types Ids Suffix PartialAccess FlagAccess Different Range Cap NotBarrier)
        as [active[written[Step[Memory Next]]]].
      pose proof(step_thread_variant_decreases _ _ _ _ _ _ _(lane_publication_control_positive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap)Step)as Decrease.
      rewrite Rank in Decrease.
      destruct(H _ Decrease written active eq_refl
        (memory_initialized_extension_trans _ _ _ Extension Memory)
        (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ PartialAccess Memory)
        (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ FlagAccess Memory)Next)
        as [env[final[Execution[Extended[Partial Flag]]]]].
      exists env,final;split;[econstructor;eassumption|];split;[eapply memory_initialized_extension_trans;eassumption|auto]. }
  intros;eapply Total;eassumption||reflexivity.
Qed.
