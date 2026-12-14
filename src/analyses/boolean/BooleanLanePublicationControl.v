(** * Actual f32/i1 local residual, cast and owned publication protocol. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence ThreadRank AccessEvents Trace.
From Kcert.Analyses Require Import admission.OwnedBlockLocalAdmission admission.ValueSuffixControlAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety execution.StructuredControlFrame publication.PublicationBindingFrame publication.ValidityPublicationValue publication.BlockPublicationLedger publication.BlockWordPublication collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.OwnedLanePublication publication.OwnedPublicationEventScope vector.LanePublicationControl boolean.BooleanLanePublication.
Import ListNotations.
Open Scope Z_scope.
Definition boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following :=
  RegionDo(validity_word_instruction flag_result validity_result)
    (two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following).
Inductive boolean_lane_publication_control iw scope cfg context base
  (sink:checked_value_suffix iw cfg context base)root (partial_source partial_result flag_source flag_result validity_result index_id:nat)
  partial_view flag_view lane barrier following:byte_memory->thread_control->Prop :=
| BooleanPublicationReadonly:forall memory control,
    admitted_readonly_suffix_control iw scope cfg context base sink control ->
    structured_control_frame root(publication_bindings partial_source flag_source index_id partial_view flag_view lane)control ->
    boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
      partial_view flag_view lane barrier following memory control
| BooleanPublicationPartial:forall memory env raw flag,
    publication_bindings partial_source flag_source index_id partial_view flag_view lane env ->
    env partial_result=Some(FloatingBinding(FloatBits Binary32 raw)) ->floating_raw_valid Binary32 raw ->
    env flag_result=Some(ScalarBinding(Bits(Integer W32)flag)) ->value_well_formed iw(Bits(Integer W32)flag) ->
    boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
      partial_view flag_view lane barrier following memory
      (ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread)
| BooleanPublicationFlag:forall memory env flag,
    publication_bindings partial_source flag_source index_id partial_view flag_view lane env ->
    env flag_result=Some(ScalarBinding(Bits(Integer W32)flag)) ->value_well_formed iw(Bits(Integer W32)flag) ->
    published_lane_word iw cfg memory(view_allocation partial_view)lane ->
    boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
      partial_view flag_view lane barrier following memory
      (ThreadRunning ReturnExit[](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread)
| BooleanPublicationBarrier:forall memory env,
    published_lane_word iw cfg memory(view_allocation partial_view)lane ->
    published_lane_word iw cfg memory(view_allocation flag_view)lane ->
    boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
      partial_view flag_view lane barrier following memory(publication_barrier_control barrier following env).
Lemma actual_lookup_boolean_words : forall env first second raw flag,
  lookup_bindings env[first;second]=Returned[FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)] ->
  env first=Some(FloatingBinding(FloatBits Binary32 raw)) /\env second=Some(ScalarBinding(Bits(Integer W1)flag)).
Proof.
  intros env first second raw flag Lookup;cbn [lookup_bindings]in Lookup.
  destruct(env first)as [a|]eqn:First;[|discriminate];cbn [bind_execution]in Lookup.
  destruct(env second)as [b|]eqn:Second;[|discriminate];cbn [bind_execution lookup_bindings]in Lookup.
  inversion Lookup;subst;auto.
Qed.
Theorem boolean_publication_actual_progress : forall iw scope cfg context base
  (sink:checked_value_suffix iw cfg context base)root (partial_source partial_result flag_source flag_result validity_result index_id:nat)
  partial_view flag_view lane barrier following memory control extent,
  scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
  suffix_types _ _ _ _ sink=boolean_local_types ->suffix_ids _ _ _ _ sink=[partial_result;validity_result] ->
  suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
  admission_lookup(suffix_result_facts _ _ _ _ sink)flag_result=None ->
  dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
  dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
  view_allocation partial_view<>view_allocation flag_view ->0<=lane<extent ->
  boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following memory control ->
  (forall env,control<>publication_barrier_control barrier following env) ->
  exists active final,step_thread iw cfg context control memory=Returned(active,final) /\
    memory_initialized_extension memory final /\
    boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
      partial_view flag_view lane barrier following final active.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following memory control extent Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess
    Different Range Cap NotBarrier.
  destruct Cap as [memory control [Typed Shape]Frame|memory env raw flag Bindings Partial Raw Flag Wide|memory env flag Bindings Flag Wide Published|memory env Partial Flag].
  - destruct Typed as [env Models|expected facts types region env rest Tree Models Rest|
      expected types facts env alias_operands alias_results alias_types alias_following alias_result_facts rest OperandTypes Copy Following Models Rest].
    + destruct(checked_value_suffix_ready_values _ _ _ _ sink env Models)as [values[Lookup Defined]].
      rewrite Types in Defined;destruct(boolean_local_results_actual_words _ _ Defined)as [raw[flag[Values[Raw Valid]]]];subst values.
      rewrite Ids in Lookup;destruct(actual_lookup_boolean_words _ _ _ _ _ Lookup)as [Partial Flag].
      assert(Fresh:env flag_result=None)by(eapply modeled_validity_word_freshness;[exact Models|exact Absent]).
      destruct(publication_binding_frame_current _ _ _ _ _ _ _ _ _ _ _ _ Frame)as [PartialSource[FlagSource Tid]].
      rewrite Suffix;unfold boolean_publication_region.
      destruct(actual_bound_validity_word_step iw cfg context memory ReturnExit[] flag_result validity_result
        (two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread flag
        Context Flag Valid Fresh)as [local[Step[FlagValue[Stable[Boolean Wide]]]]].
      exists(ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)local FinishThread),memory.
      split;[exact Step|];split;[apply memory_initialized_extension_refl|].
      eapply BooleanPublicationPartial.
      * eapply publication_bindings_stable;[exact Stable|unfold publication_bindings;auto].
      * eapply Stable;exact Partial.
      * exact Raw.
      * exact FlagValue.
      * exact Wide.
    + assert(NotReady:forall local,ThreadRunning expected types region env rest<>
        ThreadRunning ReturnExit[](suffix_region _ _ _ _ sink)local FinishThread).
      { intros local Equal;inversion Equal;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
      assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink(ThreadRunning expected types region env rest)).
      { constructor;[econstructor;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension NotReady)as [active[Step Next]].
      exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
      eapply BooleanPublicationReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
    + assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink
       (ThreadRunning YieldExit alias_types(RegionEnd YieldExit alias_operands)env
        (ResumeBranch(suffix_value_parent expected types alias_results alias_following env)rest))).
      { constructor;[eapply SuffixValueControlAlias;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension
       ltac:(intros local Equal;discriminate))as[active[Step Next]].
      exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
      eapply BooleanPublicationReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
  - destruct Bindings as [PartialSource[FlagSource Tid]].
    destruct(actual_dense_bound_fp32_publication iw cfg context memory partial_view extent lane raw ReturnExit[]
      partial_source partial_result index_id(flag_publication_region flag_source flag_result index_id barrier following)env FinishThread
      Context PartialAccess Range Raw PartialSource Partial Tid)as [final[event[Step[Access[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
    exists(ThreadRunning ReturnExit[](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread),final;
      split;[exact Step|];split;[exact Memory|];eapply BooleanPublicationFlag;[unfold publication_bindings;auto|exact Flag|exact Wide|exact Ready].
  - destruct Bindings as [PartialSource[FlagSource Tid]].
    destruct(actual_dense_bound_i32_publication iw cfg context memory flag_view extent lane flag ReturnExit[] flag_source flag_result
      index_id(RegionDo(BarrierInstruction barrier[])following)env FinishThread Context FlagAccess Range Wide FlagSource Flag Tid)
      as [final[event[Step[Access[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
    destruct(thread_store_event_changes_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step Access)as [_ Effect].
    assert(PartialReady:published_lane_word iw cfg final(view_allocation partial_view)lane).
    { destruct Published as [raw[ReadyWord Valid]];exists raw;split;[|exact Valid].
      eapply actual_write_frames_initialized_word;[exact Effect|exact ReadyWord|left;rewrite Allocation;exact Different]. }
    exists(publication_barrier_control barrier following env),final;split;[exact Step|];split;[exact Memory|];constructor;assumption.
  - exfalso;apply(NotBarrier env);reflexivity.
Qed.
Theorem boolean_barrier_control_has_both_publications : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory env,
  suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
  boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following memory(publication_barrier_control barrier following env) ->
  published_lane_word iw cfg memory(view_allocation partial_view)lane /\published_lane_word iw cfg memory(view_allocation flag_view)lane.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view
    lane barrier following memory env Suffix Cap;unfold publication_barrier_control in Cap;inversion Cap;subst;try discriminate;try auto.
  destruct H as [_ Shape];inversion Shape;subst.
  - rewrite Suffix in H1;discriminate.
  - cbn [ReadonlyRegion.readonly_regionb ReadonlyRegion.readonly_instructionb]in H0;discriminate.
Qed.
Theorem boolean_publication_control_positive : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control,
  boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following memory control ->control_positive control.
Proof. intros;destruct H;[eapply suffix_value_control_positive;exact(readonly_suffix_typed _ _ _ _ _ _ _ H)|exact I|exact I|exact I]. Qed.
Theorem other_write_preserves_boolean_publication_control : forall iw scope cfg context base sink root
  partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control final event,
  boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following memory control ->write_event_effect cfg memory final event ->
  (event_allocation event<>view_allocation partial_view \/
    event_offset event+Z.of_nat(length(event_bytes event))<=4*lane \/4*lane+4<=event_offset event) ->
  (event_allocation event<>view_allocation flag_view \/
    event_offset event+Z.of_nat(length(event_bytes event))<=4*lane \/4*lane+4<=event_offset event) ->
  boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
    partial_view flag_view lane barrier following final control.
Proof.
  intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view
    lane barrier following memory control final event Cap Effect PartialSeparation FlagSeparation.
  assert(Frame:forall view,(event_allocation event<>view_allocation view \/
    event_offset event+Z.of_nat(length(event_bytes event))<=4*lane \/4*lane+4<=event_offset event) ->
    published_lane_word iw cfg memory(view_allocation view)lane ->published_lane_word iw cfg final(view_allocation view)lane).
  { intros view Separation [raw[Ready Valid]];exists raw;split;[|exact Valid].
    eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|].
    destruct Separation as [Different|[Before|After]];[left;congruence|right;right|right;left];assumption. }
  destruct Cap.
  - constructor;assumption.
  - eapply BooleanPublicationPartial;eassumption.
  - eapply BooleanPublicationFlag;try eassumption;eapply Frame;eassumption.
  - constructor;eapply Frame;eassumption.
Qed.

Theorem boolean_publication_boundary_case :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control,
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->
 (exists env,control=publication_barrier_control barrier following env) \/(forall env,control<>publication_barrier_control barrier following env).
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control Suffix Cap;destruct Cap.
 - right;intros env Equal;subst control;destruct H as[_ Shape];unfold publication_barrier_control in Shape;inversion Shape;subst.
   + rewrite Suffix in H1;discriminate.
   + cbn [ReadonlyRegion.readonly_regionb ReadonlyRegion.readonly_instructionb]in H0;discriminate.
 - right;intros other Equal;unfold two_word_publication_region,publication_barrier_control in Equal;discriminate.
 - right;intros other Equal;unfold flag_publication_region,publication_barrier_control in Equal;discriminate.
 - left;exists env;reflexivity.
Qed.
Theorem boolean_publication_total_to_actual_barrier :forall iw scope cfg context base sink root
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following extent,
 scope context ->check_execution_context iw context=Returned tt ->
 suffix_types _ _ _ _ sink=boolean_local_types ->suffix_ids _ _ _ _ sink=[partial_result;validity_result] ->
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 admission_lookup(suffix_result_facts _ _ _ _ sink)flag_result=None ->
 view_allocation partial_view<>view_allocation flag_view ->0<=lane<extent ->
 forall memory control,memory_initialized_extension base memory ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->
 exists env final,thread_execution iw cfg context control memory(publication_barrier_control barrier following env)final /\
 memory_initialized_extension memory final /\published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following extent Scope Context Types Ids Suffix Absent Different Range.
 assert(Total:forall bound memory control,thread_variant iw control=bound ->memory_initialized_extension base memory ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->
 exists env final,thread_execution iw cfg context control memory(publication_barrier_control barrier following env)final /\
 memory_initialized_extension memory final /\published_lane_word iw cfg final(view_allocation partial_view)lane /\published_lane_word iw cfg final(view_allocation flag_view)lane).
 { intro bound;induction bound using lt_wf_ind;intros memory control Rank Extension PartialAccess FlagAccess Cap.
   destruct(boolean_publication_boundary_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix Cap)as[[env Equal]|NotBarrier].
   - subst control;destruct(boolean_barrier_control_has_both_publications _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix Cap)as[Partial Flag].
     exists env,memory;split;[constructor|];split;[apply memory_initialized_extension_refl|auto].
   - destruct(boolean_publication_actual_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Cap NotBarrier)as[active[written[Step[Memory Next]]]].
     pose proof(step_thread_variant_decreases _ _ _ _ _ _ _
       (boolean_publication_control_positive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap)Step)as Decrease;rewrite Rank in Decrease.
     destruct(H _ Decrease written active eq_refl(memory_initialized_extension_trans _ _ _ Extension Memory)
       (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ PartialAccess Memory)
       (dense_owned_word_access_initialized_extension _ _ _ _ _ _ _ FlagAccess Memory)Next)as[env[final[Execution[Extended[Partial Flag]]]]].
     exists env,final;split;[econstructor;eassumption|];split;[eapply memory_initialized_extension_trans;eassumption|auto]. }
 intros;eapply Total;eassumption||reflexivity.
Qed.
Theorem other_dense_write_preserves_boolean_publication_control :forall iw scope cfg context base sink root
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control final event other_lane,
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->write_event_effect cfg memory final event ->
 event_width event=Store32 ->event_offset event=4*other_lane ->
 (event_allocation event=view_allocation partial_view ->other_lane<>lane) ->
 (event_allocation event=view_allocation flag_view ->other_lane<>lane) ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final control.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control final event other_lane Cap Effect Width Offset PartialLane FlagLane.
 assert(Frame:forall view,(event_allocation event=view_allocation view ->other_lane<>lane) ->
 published_lane_word iw cfg memory(view_allocation view)lane ->published_lane_word iw cfg final(view_allocation view)lane).
 { intros view Different[raw[Ready Valid]];exists raw;split;[|exact Valid].
   destruct(Nat.eq_dec(event_allocation event)(view_allocation view))as[Same|Unequal].
   - eapply actual_lane_word_write_preserves_other_lane;[exact Effect|exact Width|exact Offset|exact Ready|apply Different;exact Same].
   - eapply actual_write_frames_initialized_word;[exact Effect|exact Ready|left;congruence]. }
 destruct Cap.
 - constructor;assumption.
 - eapply BooleanPublicationPartial;eassumption.
 - eapply BooleanPublicationFlag;try eassumption;eapply Frame;eassumption.
 - constructor;eapply Frame;eassumption.
Qed.
Theorem other_owner_write_preserves_boolean_publication_control :forall iw scope cfg context base sink root
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control final event extent,
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->
 lane=Z.of_N(context_thread(execution_access_context context)) ->write_event_effect cfg memory final event ->event_valid iw cfg memory event ->
 (dense_lane_publication_event event /\event_owner event<>execution_access_context context) \/event_domain event=GlobalDomain ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final control.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control final event extent Cap PartialAccess FlagAccess PartialSpace FlagSpace Lane Effect Valid Event.
 destruct Event as[[Dense Different]|Global].
 - destruct Dense as[Domain[Mode[Width Offset]]];assert(Dense:dense_lane_publication_event event)by(unfold dense_lane_publication_event;auto).
   eapply other_dense_write_preserves_boolean_publication_control;[exact Cap|exact Effect|exact Width|exact Offset| |].
   + intros Id Equal;apply(other_dense_owner_separates_publication_lane _ _ _ _ _ _ _ PartialAccess PartialSpace Valid Dense Different Id).
     apply N2Z.inj;rewrite <-Lane;exact Equal.
   + intros Id Equal;apply(other_dense_owner_separates_publication_lane _ _ _ _ _ _ _ FlagAccess FlagSpace Valid Dense Different Id).
     apply N2Z.inj;rewrite <-Lane;exact Equal.
 - assert(Separated:forall view,dense_owned_word_access iw cfg(execution_access_context context)memory view extent ->
     view_space view=WorkgroupSpace ->event_allocation event<>view_allocation view).
   { intros view Access Space Equal;destruct(dense_workgroup_access_allocation _ _ _ _ _ _ Access Space)as[allocation[Lookup Domain]].
     destruct Valid as[actual[Known[ActualDomain _]]];rewrite Equal,Lookup in Known;inversion Known;subst actual;congruence. }
   eapply other_write_preserves_boolean_publication_control;[exact Cap|exact Effect|left;eapply Separated;[exact PartialAccess|exact PartialSpace]|left;eapply Separated;[exact FlagAccess|exact FlagSpace]].
Qed.

Theorem boolean_publication_actual_write_is_dense :forall iw scope cfg context base sink root
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control event extent,
 check_execution_context iw context=Returned tt ->
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->0<=lane<extent ->
 lane=Z.of_N(context_thread(execution_access_context context)) ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control ->thread_access iw cfg context control memory=Returned(Some event) ->
 event_mode event=WriteAccess ->dense_lane_publication_event event.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control event extent Context Suffix PartialAccess FlagAccess PartialSpace FlagSpace Range Lane Cap Access Write.
 destruct Cap as[memory control [Typed Shape]Frame|memory env raw flag Bindings Partial Raw Flag Wide|memory env flag Bindings Flag Wide Published|memory env Partial Flag].
 - destruct Typed as[env Models|expected facts types region env rest Tree Models Rest|].
   + rewrite Suffix in Access;unfold boolean_publication_region in Access;cbn [thread_access validity_word_instruction]in Access;discriminate.
   + assert(NotReady:forall local,ThreadRunning expected types region env rest<>ThreadRunning ReturnExit[](suffix_region _ _ _ _ sink)local FinishThread).
     { intros local Equal;inversion Equal;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
     assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink(ThreadRunning expected types region env rest)).
     { constructor;[econstructor;eassumption|exact Shape]. }
     pose proof(admitted_readonly_suffix_access_read _ _ _ _ _ _ _ _ _ Current NotReady Access)as Read;congruence.
   + cbn[thread_access]in Access;discriminate.
 - destruct Bindings as[PartialSource[FlagSource Tid]].
   destruct(actual_dense_bound_fp32_publication iw cfg context memory partial_view extent lane raw ReturnExit[]
     partial_source partial_result index_id(flag_publication_region flag_source flag_result index_id barrier following)env FinishThread
     Context PartialAccess Range Raw PartialSource Partial Tid)as[final[actual[Step[Event[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
   change(thread_access iw cfg context(ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread)memory=Returned(Some actual))in Event.
   rewrite Access in Event;inversion Event;subst actual.
   eapply actual_dense_publication_event_scope;[exact PartialAccess|exact PartialSpace|exact(proj1(thread_access_valid _ _ _ _ _ _ Access))|
     exact Allocation|exact Owner|exact Write|exact Width|exact Offset|exact Lane].
 - destruct Bindings as[PartialSource[FlagSource Tid]].
   destruct(actual_dense_bound_i32_publication iw cfg context memory flag_view extent lane flag ReturnExit[] flag_source flag_result index_id
     (RegionDo(BarrierInstruction barrier[])following)env FinishThread Context FlagAccess Range Wide FlagSource Flag Tid)
     as[final[actual[Step[Event[Memory[Owner[Allocation[Width[Offset Ready]]]]]]]]].
   change(thread_access iw cfg context(ThreadRunning ReturnExit[](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread)memory=Returned(Some actual))in Event.
   rewrite Access in Event;inversion Event;subst actual.
   eapply actual_dense_publication_event_scope;[exact FlagAccess|exact FlagSpace|exact(proj1(thread_access_valid _ _ _ _ _ _ Access))|
     exact Allocation|exact Owner|exact Write|exact Width|exact Offset|exact Lane].
 - unfold publication_barrier_control in Access;cbn [thread_access]in Access;discriminate.
Qed.
