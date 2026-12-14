(** * Replay actual typed accesses from preserved headers and recorded read bytes *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeTypes StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier
  AccessEvents Trace Ordering StableReads MemoryEquivalence AddressBinding ReferenceVisibility EventCommutation OperationalMemory.
Import ListNotations.
Lemma eval_byte_load_from_event : forall iw cfg memory event,
  event_valid iw cfg memory event -> read_event_effect iw cfg memory event ->
  eval_byte_load iw cfg (event_owner event) memory (event_allocation event) (event_offset event) (event_width event)=Returned (event_value event).
Proof.
  intros iw cfg memory event [a [Ha [Hd [Hb [Hv [Haccess Hrest]]]]]] [Hmode [b [Hlookup [Hbytes Hvalue]]]].
  rewrite Ha in Hlookup. inversion Hlookup;subst b. rewrite Hmode in Haccess.
  unfold eval_byte_load. rewrite Ha,(proj2 (allocation_validb_spec cfg a) Hv),
    (proj2 (byte_access_check_spec cfg (event_owner event) ReadAccess a (event_offset event) (event_width event)) Haccess),Hbytes.
  cbn. rewrite Hvalue. reflexivity.
Qed.
Lemma record_load_from_event : forall iw cfg memory event,
  event_valid iw cfg memory event -> read_event_effect iw cfg memory event ->
  record_load cfg (event_owner event) memory (event_allocation event) (event_offset event) (event_width event) (event_value event)=Returned event.
Proof.
  intros iw cfg memory [owner mode id domain base offset width value bytes]
    [a [Ha [Hd [Hb [Hv [Haccess Hrest]]]]]] [Hmode [b [Hlookup [Hbytes Hvalue]]]].
  cbn in Ha,Hd,Hb,Hmode,Hlookup,Hbytes. rewrite Ha in Hlookup. inversion Hlookup;subst b.
  unfold record_load;cbn. rewrite Ha,Hbytes. cbn. unfold access_event;cbn. subst mode domain base. reflexivity.
Qed.
Lemma eval_byte_store_from_event : forall iw cfg source after memory event,
  write_event_effect cfg source after event -> event_valid iw cfg memory event ->
  eval_byte_store iw cfg (event_owner event) memory (event_allocation event) (event_offset event) (event_width event) (event_value event)=
    Returned (apply_event_write memory event).
Proof.
  intros iw cfg source after memory event [Hmode [old [bits [Hold [Hvalue [Hbytes Hafter]]]]]]
    [a [Ha [Hd [Hb [Hv [Haccess [Htype [Hwf Hrest]]]]]]]].
  rewrite Hmode in Haccess. unfold eval_byte_store. rewrite Hvalue.
  assert (Hwf' : value_wfb iw (Bits (storage_type (event_width event)) bits)=true).
  { apply value_wfb_spec. rewrite <- Hvalue. exact Hwf. }
  rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),Hwf'. cbn.
  rewrite Ha,(proj2 (allocation_validb_spec cfg a) Hv),
    (proj2 (byte_access_check_spec cfg (event_owner event) WriteAccess a (event_offset event) (event_width event)) Haccess).
  unfold apply_event_write. rewrite Ha,Hbytes. reflexivity.
Qed.
Lemma record_store_from_event : forall iw cfg source after memory event,
  write_event_effect cfg source after event -> event_valid iw cfg memory event ->
  record_store cfg (event_owner event) memory (event_allocation event) (event_offset event) (event_width event) (event_value event)=Returned event.
Proof.
  intros iw cfg source after memory [owner mode id domain base offset width value bytes]
    [Hmode [old [bits [Hold [Hvalue [Hbytes Hafter]]]]]] [a [Ha [Hd [Hb Hrest]]]].
  cbn in Hmode,Hvalue,Hbytes,Ha,Hd,Hb. unfold record_store;cbn. rewrite Ha,Hvalue.
  cbn. unfold access_event;cbn. subst mode domain base value bytes. reflexivity.
Qed.
Theorem traced_memref_load_replay : forall iw cfg context source memory descriptor args value event,
  traced_memref_load iw cfg context source descriptor args=Returned (value,event) ->
  memory_headers_equal source memory -> read_event_effect iw cfg memory event ->
  traced_memref_load iw cfg context memory descriptor args=Returned (value,event).
Proof.
  intros iw cfg context source memory descriptor args value event H Hheaders Hread.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ H) as [Hvalid [_ [Howner [Hid [Hwidth [Hvalue Hresolve]]]]]].
  assert (Hvalid_new : event_valid iw cfg memory event) by (eapply event_valid_headers_equal;eassumption).
  pose proof (traced_memref_load_result _ _ _ _ _ _ _ _ H) as Hload.
  unfold eval_memref_load in Hload. destruct (admit_descriptor iw cfg source descriptor) as [[]|r| |r|r] eqn:Hadmit;cbn in Hload;try discriminate.
  assert (Hadmit_new : admit_descriptor iw cfg memory descriptor=Returned tt).
  { rewrite <- (admit_descriptor_headers iw cfg source memory descriptor Hheaders). exact Hadmit. }
  unfold traced_memref_load,eval_memref_load. rewrite Hadmit_new,Hresolve. cbn.
  pose proof (eval_byte_load_from_event iw cfg memory event Hvalid_new Hread) as Eload.
  pose proof (record_load_from_event iw cfg memory event Hvalid_new Hread) as Erecord.
  rewrite Howner,Hid,Hwidth,Hvalue in Eload,Erecord. rewrite Eload. cbn. rewrite Erecord. reflexivity.
Qed.
Theorem traced_memref_store_replay : forall iw cfg context source after memory descriptor args value event,
  traced_memref_store iw cfg context source descriptor args value=Returned (after,event) -> memory_headers_equal source memory ->
  traced_memref_store iw cfg context memory descriptor args value=Returned (apply_event_write memory event,event).
Proof.
  intros iw cfg context source after memory descriptor args value event H Hheaders.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ H) as [Hvalid [Hwrite [Howner [Hid [Hwidth [Hvalue Hresolve]]]]]].
  assert (Hvalid_new : event_valid iw cfg memory event) by (eapply event_valid_headers_equal;eassumption).
  pose proof (traced_memref_store_result _ _ _ _ _ _ _ _ _ H) as Hstore.
  unfold eval_memref_store in Hstore. destruct (admit_descriptor iw cfg source descriptor) as [[]|r| |r|r] eqn:Hadmit;cbn in Hstore;try discriminate.
  assert (Hadmit_new : admit_descriptor iw cfg memory descriptor=Returned tt).
  { rewrite <- (admit_descriptor_headers iw cfg source memory descriptor Hheaders). exact Hadmit. }
  unfold traced_memref_store,eval_memref_store. rewrite Hadmit_new,Hresolve. cbn.
  pose proof (eval_byte_store_from_event iw cfg source after memory event Hwrite Hvalid_new) as Estore.
  pose proof (record_store_from_event iw cfg source after memory event Hwrite Hvalid_new) as Erecord.
  rewrite Howner,Hid,Hwidth,Hvalue in Estore,Erecord. rewrite Estore. cbn. rewrite Erecord. reflexivity.
Qed.
Theorem traced_runtime_memref_load_replay : forall iw cfg context source memory binding args value event,
  traced_runtime_memref_load iw cfg context source binding args=Returned (value,event) ->
  memory_headers_equal source memory -> read_event_effect iw cfg memory event ->
  traced_runtime_memref_load iw cfg context memory binding args=Returned (value,event).
Proof.
  intros iw cfg context source memory binding args value event H Hheaders Hread.
  unfold traced_runtime_memref_load in H|-*.
  destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_view_layout binding) as [view|];[|discriminate].
  destruct (traced_memref_load _ _ _ _ _ _) as [[container base]|r| |r|r] eqn:E;cbn [bind_execution] in H;try discriminate.
  destruct (runtime_load_value _ _) as [result|r| |r|r] eqn:Ev;cbn [bind_execution] in H;try discriminate.
  inversion H;subst;rewrite (traced_memref_load_replay _ _ _ _ _ _ _ _ _ E Hheaders Hread).
  cbn [bind_execution];rewrite Ev;reflexivity.
Qed.
Theorem traced_runtime_memref_store_replay : forall iw cfg context source after memory binding args value event,
  traced_runtime_memref_store iw cfg context source binding args value=Returned (after,event) ->
  memory_headers_equal source memory ->
  traced_runtime_memref_store iw cfg context memory binding args value=Returned (apply_event_write memory event,event).
Proof.
  intros;unfold traced_runtime_memref_store in H|-*.
  destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_view_layout binding) as [view|];[|discriminate].
  destruct (runtime_store_value _ _) as [container|r| |r|r] eqn:E;cbn [bind_execution] in H|-*;try discriminate.
  eapply traced_memref_store_replay;eassumption.
Qed.
Definition memoryfree_instruction instruction := match instruction with
  | LoadInstruction _ _ _ | StoreInstruction _ _ _ | IfInstruction _ _ _ _ _ | ForInstruction _ _ _ _ _ _ _ _ _=>false
  | _=>true end.
Lemma memoryfree_instruction_primitive : forall instruction,
  memoryfree_instruction instruction=true -> primitive_instruction instruction=true.
Proof. intros [];cbn;intros;reflexivity || discriminate. Qed.
Theorem memoryfree_instruction_transport : forall iw cfg context fuel run instruction env source memory local after,
  memoryfree_instruction instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env source=Returned (local,after) ->
  after=source /\ eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory).
Proof.
  intros iw cfg context fuel run instruction env source memory local after Hi H.
  unfold eval_instruction_in_context in H|-*.
  destruct (check_execution_context _ _) as [[]|r| |r|r];cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar bind_binding_result] in H|-*;try discriminate.
  destruct instruction;cbn in Hi;try discriminate;
  cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar bind_binding_result] in H|-*;try discriminate.
  - destruct (lookup_scalars _ _) as [args|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_scalar _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
  - destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn in H|-*;try discriminate.
    destruct (lookup_scalar _ _) as [dimension_value|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_runtime_memref_dim _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
  - apply bind_binding_result_transport. exact H.
  - apply bind_binding_result_transport. exact H.
  - destruct context as [owner|limits physical];[discriminate|].
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
  - destruct (lookup_bindings _ _) as [args|r| |r|r];cbn -[eval_floating eval_floating_in] in H|-*;try discriminate.
    destruct (eval_floating_in _ _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate;inversion H;subst;auto.
Qed.
Theorem memoryfree_step_transport : forall iw cfg context expected types instruction following env continuation source memory next after,
  step_thread iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) source=Returned (next,after) ->
  memoryfree_instruction instruction=true ->
  after=source /\ step_thread iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory=Returned (next,memory) /\
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory=Returned None.
Proof.
  intros iw cfg context expected types instruction following env continuation source memory next after H Hi.
  assert (Ec : check_execution_context iw context=Returned tt).
  { unfold step_thread in H. destruct (check_execution_context iw context) as [[]|r| |r|r];[reflexivity| | | |];cbn in H;discriminate. }
  pose proof (memoryfree_instruction_primitive instruction Hi) as Hp.
  rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation source 0 no_nested_runner Hp Ec) in H.
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local written]|r| |r|r] eqn:E;cbn in H;try discriminate. inversion H;subst next after.
  destruct (memoryfree_instruction_transport iw cfg context 0 no_nested_runner instruction env source memory local written Hi E) as [Ewritten Enew].
  split;[exact Ewritten|]. split.
  - rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory 0 no_nested_runner Hp Ec),Enew. reflexivity.
  - destruct instruction;cbn in Hi;try discriminate;reflexivity.
Qed.
Definition read_observation_holds iw cfg memory observation := match observation with
  | None=>True | Some event=>event_mode event=ReadAccess -> read_event_effect iw cfg memory event end.
Theorem step_thread_replay : forall iw cfg context control source memory next after observation,
  memory_headers_equal source memory -> step_thread iw cfg context control source=Returned (next,after) ->
  thread_access iw cfg context control source=Returned observation -> read_observation_holds iw cfg memory observation ->
  exists final,step_thread iw cfg context control memory=Returned (next,final) /\ thread_access iw cfg context control memory=Returned observation.
Proof.
  intros iw cfg context [expected types region env continuation|] source memory next after observation Hheaders H Hobs Hread.
  - destruct region as [kind ids|instruction following].
    + cbn [thread_access] in Hobs. inversion Hobs;subst observation.
      destruct (control_step_transport iw cfg context expected types (RegionEnd kind ids) env continuation source memory next after I H) as [_ Enew].
      exists memory. auto.
    + destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source_id ty|id source_id offsets sizes steps ty|
        id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name].
      all: try (cbn [thread_access] in Hobs;inversion Hobs;subst observation;
        destruct (memoryfree_step_transport _ _ _ _ _ _ _ _ _ _ memory _ _ H eq_refl) as [_ [Enew Eobs]];exists memory;auto).
      * unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:Ec;cbn -[eval_instruction_in_context] in H;try discriminate.
        unfold eval_instruction_in_context in H. rewrite Ec in H. cbn -[lookup_runtime_view lookup_scalars eval_runtime_memref_load] in H.
        destruct (lookup_runtime_view env view) as [descriptor|r| |r|r] eqn:Ed;cbn -[lookup_scalars eval_runtime_memref_load] in H;try discriminate.
        destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Ea;cbn -[eval_runtime_memref_load] in H;try discriminate.
        destruct (eval_runtime_memref_load _ _ _ _ _ _) as [datum|r| |r|r] eqn:Ev;cbn in H;try discriminate.
        destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:Eb;cbn in H;try discriminate. inversion H;subst next after.
        destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Ev) as [event Et].
        cbn [thread_access] in Hobs. rewrite Ed in Hobs;cbn in Hobs. rewrite Ea in Hobs;cbn in Hobs. rewrite Et in Hobs. inversion Hobs;subst observation.
        destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ Et) as [_ [[Hmode _] _]].
        assert (Etrace := traced_runtime_memref_load_replay _ _ _ _ _ _ _ _ _ Et Hheaders (Hread Hmode)).
        pose proof (traced_runtime_load_result _ _ _ _ _ _ _ _ Etrace) as Eload.
        exists memory. split.
        -- unfold step_thread. rewrite Ec. cbn -[eval_instruction_in_context]. unfold eval_instruction_in_context. rewrite Ec.
           cbn -[lookup_runtime_view lookup_scalars eval_runtime_memref_load]. rewrite Ed. cbn -[lookup_scalars eval_runtime_memref_load]. rewrite Ea. cbn -[eval_runtime_memref_load]. rewrite Eload. cbn -[bind_fresh]. rewrite Eb. reflexivity.
        -- cbn [thread_access]. rewrite Ed. cbn. rewrite Ea. cbn. rewrite Etrace. reflexivity.
      * unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:Ec;cbn -[eval_instruction_in_context] in H;try discriminate.
        unfold eval_instruction_in_context in H. rewrite Ec in H. cbn -[lookup_runtime_view lookup_binding lookup_scalars eval_runtime_memref_store] in H.
        destruct (lookup_runtime_view env view) as [descriptor|r| |r|r] eqn:Ed;cbn -[lookup_binding lookup_scalars eval_runtime_memref_store] in H;try discriminate.
        destruct (lookup_binding env value) as [datum|r| |r|r] eqn:Ev;cbn -[lookup_scalars eval_runtime_memref_store] in H;try discriminate.
        destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Ea;cbn -[eval_runtime_memref_store] in H;try discriminate.
        destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [written|r| |r|r] eqn:Es;cbn in H;try discriminate. inversion H;subst next after.
        destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Es) as [event Et].
        cbn [thread_access] in Hobs. rewrite Ed in Hobs;cbn in Hobs. rewrite Ev in Hobs;cbn in Hobs. rewrite Ea in Hobs;cbn in Hobs. rewrite Et in Hobs. inversion Hobs;subst observation.
        assert (Etrace := traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Et Hheaders).
        pose proof (traced_runtime_store_result _ _ _ _ _ _ _ _ _ Etrace) as Estore.
        exists (apply_event_write memory event). split.
        -- unfold step_thread. rewrite Ec. cbn -[eval_instruction_in_context]. unfold eval_instruction_in_context. rewrite Ec.
           cbn -[lookup_runtime_view lookup_binding lookup_scalars eval_runtime_memref_store]. rewrite Ed. cbn -[lookup_binding lookup_scalars eval_runtime_memref_store]. rewrite Ev.
           cbn -[lookup_scalars eval_runtime_memref_store]. rewrite Ea. cbn -[eval_runtime_memref_store]. rewrite Estore. reflexivity.
        -- cbn [thread_access]. rewrite Ed. cbn. rewrite Ev. cbn. rewrite Ea. cbn. rewrite Etrace. reflexivity.
      * cbn [thread_access] in Hobs. inversion Hobs;subst observation.
        destruct (control_step_transport iw cfg context expected types (RegionDo (IfInstruction condition results nested_types yes no) following)
          env continuation source memory next after eq_refl H) as [_ Enew]. exists memory. auto.
      * cbn [thread_access] in Hobs. inversion Hobs;subst observation.
        destruct (control_step_transport iw cfg context expected types (RegionDo (ForInstruction lower upper step induction arguments initial results nested_types body) following)
          env continuation source memory next after eq_refl H) as [_ Enew]. exists memory. auto.
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r];cbn in H;discriminate.
Qed.
Theorem step_collective_thread_replay : forall settings capabilities thread source memory next after observation,
  memory_headers_equal source memory -> step_collective_thread settings capabilities thread source=Returned (next,after) ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)))
    (thread_state (collective_thread thread)) source=Returned observation ->
  read_observation_holds (launch_index_width (settings_limits settings)) (settings_memory settings) memory observation ->
  exists final,step_collective_thread settings capabilities thread memory=Returned (next,final) /\
    thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)))
      (thread_state (collective_thread thread)) memory=Returned observation.
Proof.
  intros settings capabilities [[context control] generation wait] source memory next after observation Hheaders H Hobs Hread.
  unfold step_collective_thread in H|-*;cbn -[check_bound_launch_context step_thread] in H|-*.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];cbn -[step_thread] in H|-*;try discriminate.
  destruct wait as [wait|];[discriminate|].
  destruct control as [expected types region env continuation|].
  - destruct region as [kind ids|instruction following];cbn -[step_thread] in H|-*.
    + destruct (step_thread _ _ _ _ source) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate.
      inversion H;subst next after. destruct (step_thread_replay _ _ _ _ _ memory _ _ _ Hheaders E Hobs Hread) as [final [Enew Eobs]].
      rewrite Enew. exists final. auto.
    + destruct instruction;cbn -[step_thread] in H|-*.
      all: try (destruct (step_thread _ _ _ _ source) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate;
        inversion H;subst next after;destruct (step_thread_replay _ _ _ _ _ memory _ _ _ Hheaders E Hobs Hread) as [final [Enew Eobs]];
        rewrite Enew;exists final;auto).
      destruct (barrier_capabilities_check _ && barrier_declaration_check _);[|discriminate].
      destruct operands;[|discriminate]. inversion H;subst next after.
      cbn [thread_access] in Hobs. inversion Hobs;subst observation. exists memory. auto.
  - destruct (step_thread _ _ _ _ source) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate.
    inversion H;subst next after. destruct (step_thread_replay _ _ _ _ _ memory _ _ _ Hheaders E Hobs Hread) as [final [Enew Eobs]].
    rewrite Enew. exists final. auto.
Qed.
Theorem collective_step_headers : forall settings capabilities thread memory next after observation,
  step_collective_thread settings capabilities thread memory=Returned (next,after) ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)))
    (thread_state (collective_thread thread)) memory=Returned observation -> memory_headers_equal memory after.
Proof.
  intros. destruct observation as [event|].
  - destruct (collective_access_effect _ _ _ _ _ _ _ H H0) as [[E _]|Hwrite];[subst after;intros id;reflexivity|].
    eapply write_event_headers_equal;exact Hwrite.
  - pose proof (collective_silent_memory _ _ _ _ _ _ H H0) as E. subst after. intros id;reflexivity.
Qed.
Theorem collective_observation_read : forall settings capabilities thread memory next after event,
  step_collective_thread settings capabilities thread memory=Returned (next,after) ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)))
    (thread_state (collective_thread thread)) memory=Returned (Some event) -> event_mode event=ReadAccess ->
  read_event_effect (launch_index_width (settings_limits settings)) (settings_memory settings) memory event.
Proof.
  intros. destruct (collective_access_effect _ _ _ _ _ _ _ H H0) as [[_ Hr]|Hw];[exact Hr|].
  destruct Hw as [Hmode _]. congruence.
Qed.
