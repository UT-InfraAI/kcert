(** * Access and publication traces over the reference collective machine
    Event erasure gives exactly the uninstrumented execution outcomes.
    Trace order is observation order, without an implicit happens-before law. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingOps ExecutionOutcome StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition thread_access (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
    (control : thread_control) (memory : byte_memory) : execution_outcome (option byte_access_event) :=
  match control with
  | ThreadRunning _ _ (RegionDo (LoadInstruction _ view indices) _) env _ =>
      bind_execution (lookup_runtime_view env view) (fun d =>
        bind_execution (lookup_scalars env indices) (fun args =>
          bind_execution (traced_runtime_memref_load iw cfg (execution_access_context context) memory d args)
            (fun '(_, event) => Returned (Some event))))
  | ThreadRunning _ _ (RegionDo (StoreInstruction view value indices) _) env _ =>
      bind_execution (lookup_runtime_view env view) (fun d =>
        bind_execution (lookup_binding env value) (fun v =>
          bind_execution (lookup_scalars env indices) (fun args =>
            bind_execution (traced_runtime_memref_store iw cfg (execution_access_context context) memory d args v)
              (fun '(_, event) => Returned (Some event)))))
  | _ => Returned None end.

Lemma traced_load_exists : forall iw cfg ctx m d args v,
  eval_memref_load iw cfg ctx m d args = Returned v ->
  exists e, traced_memref_load iw cfg ctx m d args = Returned (v,e).
Proof.
  intros. pose proof (traced_memref_load_erasure iw cfg ctx m d args) as E.
  rewrite H in E. unfold erase_access in E.
  destruct (traced_memref_load _ _ _ _ _ _) as [[value e]|r| |r|r] eqn:Et; cbn in E; try discriminate.
  inversion E; subst. exists e. reflexivity.
Qed.
Lemma traced_store_exists : forall iw cfg ctx m d args v next,
  eval_memref_store iw cfg ctx m d args v = Returned next ->
  exists e, traced_memref_store iw cfg ctx m d args v = Returned (next,e).
Proof.
  intros. pose proof (traced_memref_store_erasure iw cfg ctx m d args v) as E.
  rewrite H in E. unfold erase_access in E.
  destruct (traced_memref_store _ _ _ _ _ _ _) as [[value e]|r| |r|r] eqn:Et; cbn in E; try discriminate.
  inversion E; subst. exists e. reflexivity.
Qed.

Theorem step_thread_access_exists : forall iw cfg context control memory next m',
  step_thread iw cfg context control memory = Returned (next,m') ->
  exists event, thread_access iw cfg context control memory = Returned event.
Proof.
  intros iw cfg context control memory next m' H.
  destruct control as [expected types region env k|]; [|eexists; reflexivity].
  destruct region as [kind ids|i following]; [eexists; reflexivity|].
  destruct i; try (eexists; reflexivity).
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
    unfold eval_instruction_in_context in H. destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_runtime_view env view) as [d|r| |r|r] eqn:Ed; cbn in H; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Ea; cbn in H; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r] eqn:Ev; cbn in H; try discriminate.
    destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Ev) as [e Ee].
    cbn [thread_access]. rewrite Ed. cbn. rewrite Ea. cbn. rewrite Ee. eexists. reflexivity.
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
    unfold eval_instruction_in_context in H. destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_runtime_view env view) as [d|r| |r|r] eqn:Ed; cbn in H; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r] eqn:Ev; cbn in H; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Ea; cbn in H; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [after|r| |r|r] eqn:Em; cbn in H; try discriminate.
    destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Em) as [e Ee].
    cbn [thread_access]. rewrite Ed. cbn. rewrite Ev. cbn. rewrite Ea. cbn. rewrite Ee. eexists. reflexivity.
Qed.

Theorem thread_access_valid : forall iw cfg context control memory e,
  thread_access iw cfg context control memory = Returned (Some e) ->
  event_valid iw cfg memory e /\ event_owner e = execution_access_context context.
Proof.
  intros iw cfg context [expected types region env k|] memory e H; [|discriminate].
  destruct region as [kind ids|i following]; [discriminate|]. destruct i; cbn [thread_access] in H; try discriminate.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in H; try discriminate.
    destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[v event]|r| |r|r] eqn:E; cbn in H; try discriminate.
    inversion H; subst. destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ E) as [Hv [_ [Ho _]]]. auto.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_binding _ _) as [v|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in H; try discriminate.
    destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[after event]|r| |r|r] eqn:E; cbn in H; try discriminate.
    inversion H; subst. destruct (traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ E) as [Hv [_ Ho]]. auto.
Qed.

Theorem thread_load_event_binds_value : forall iw cfg context expected types id view indices following env k memory next m' e,
  step_thread iw cfg context (ThreadRunning expected types (RegionDo (LoadInstruction id view indices) following) env k) memory = Returned (next,m') ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo (LoadInstruction id view indices) following) env k) memory = Returned (Some e) ->
  exists local, next = ThreadRunning expected types following local k /\
    exists source value, local id = Some value /\
    lookup_runtime_view env view=Returned source /\ runtime_load_value source (event_value e)=Returned value /\
    m' = memory /\ read_event_effect iw cfg memory e.
Proof.
  intros. unfold step_thread in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (lookup_runtime_view _ _) as [d|r| |r|r] eqn:Ed; cbn in H; try discriminate.
  destruct (lookup_scalars _ _) as [args|r| |r|r] eqn:Ea; cbn in H; try discriminate.
  destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r] eqn:Ev; cbn in H; try discriminate.
  destruct (bind_fresh _ _ _) as [local|r| |r|r] eqn:El; cbn in H; try discriminate.
  inversion H; subst next m'.
  cbn [thread_access] in H0. rewrite Ed in H0. cbn in H0. rewrite Ea in H0. cbn in H0.
  destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r] eqn:E; cbn in H0; try discriminate.
  inversion H0; subst event. pose proof (traced_runtime_load_result _ _ _ _ _ _ _ _ E) as Er.
  rewrite Ev in Er. inversion Er; subst value.
  destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ E) as [_ [He [_ Hvalue]]].
  exists local. split;[reflexivity|]. exists d,v. split;[eapply bind_fresh_lookup;exact El|].
  split;[reflexivity|]. split;[exact Hvalue|]. split;[reflexivity|exact He].
Qed.

Theorem thread_store_event_changes_memory : forall iw cfg context expected types view value indices following env k memory next m' e,
  step_thread iw cfg context (ThreadRunning expected types (RegionDo (StoreInstruction view value indices) following) env k) memory = Returned (next,m') ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo (StoreInstruction view value indices) following) env k) memory = Returned (Some e) ->
  next = ThreadRunning expected types following env k /\ write_event_effect cfg memory m' e.
Proof.
  intros. unfold step_thread in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (lookup_runtime_view _ _) as [d|r| |r|r] eqn:Ed; cbn in H; try discriminate.
  destruct (lookup_binding _ _) as [v|r| |r|r] eqn:Ev; cbn in H; try discriminate.
  destruct (lookup_scalars _ _) as [args|r| |r|r] eqn:Ea; cbn in H; try discriminate.
  destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [after|r| |r|r] eqn:Em; cbn in H; try discriminate.
  inversion H; subst next m'.
  cbn [thread_access] in H0. rewrite Ed in H0. cbn in H0. rewrite Ev in H0. cbn in H0. rewrite Ea in H0. cbn in H0.
  destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[m event]|r| |r|r] eqn:E; cbn in H0; try discriminate.
  inversion H0; subst event. pose proof (traced_runtime_store_result _ _ _ _ _ _ _ _ _ E) as Er.
  rewrite Em in Er. inversion Er; subst m.
  destruct (traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ E) as [_ [He _]]. auto.
Qed.

Theorem thread_access_effect : forall iw cfg context control memory next m' e,
  step_thread iw cfg context control memory = Returned (next,m') ->
  thread_access iw cfg context control memory = Returned (Some e) ->
  (m' = memory /\ read_event_effect iw cfg memory e) \/ write_event_effect cfg memory m' e.
Proof.
  intros iw cfg context [expected types region env k|] memory next m' e H He; [|discriminate].
  destruct region as [kind ids|i following]; [discriminate|]. destruct i; try discriminate.
  - edestruct thread_load_event_binds_value as [local [_ [source [value [_ [_ [_ [Em Er]]]]]]]]; [exact H|exact He|auto].
  - edestruct thread_store_event_changes_memory as [_ Ew]; [exact H|exact He|auto].
Qed.

Definition readonly_instruction (i : structured_instruction) :=
  match i with ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _ | DimInstruction _ _ _ |
    CastInstruction _ _ _ | SubViewInstruction _ _ _ _ _ _ |
    GpuIdentityInstruction _ _ _ | BarrierInstruction _ _ | UnsupportedInstruction _ => true | _ => false end.
Lemma readonly_instruction_memory : forall iw cfg context fuel run i env memory local m',
  readonly_instruction i = true ->
  eval_instruction_in_context iw cfg context fuel run i env memory = Returned (local,m') -> m' = memory.
Proof.
  intros iw cfg context fuel run i env memory local m' Hi H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar bind_binding_result] in H; try discriminate.
  destruct i; cbn in Hi; try discriminate; cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar bind_binding_result] in H; try discriminate.
  - destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in H; try discriminate.
    destruct (ScalarSemantics.eval_scalar _ _ _) as [v|r| |r|r]; cbn in H; try discriminate.
    destruct (bind_fresh _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in H; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r]; cbn in H; try discriminate.
    destruct (bind_fresh _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
  - destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn in H; try discriminate.
    destruct (lookup_scalar _ _) as [dim|r| |r|r]; cbn in H; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _) as [v|r| |r|r]; cbn in H; try discriminate.
    destruct (bind_fresh _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
  - eapply bind_binding_result_memory;exact H.
  - eapply bind_binding_result_memory;exact H.
  - destruct context as [owner|limits physical]; [discriminate|].
    destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in H; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _) as [v|r| |r|r]; cbn in H; try discriminate.
    destruct (bind_fresh _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
  - destruct (lookup_bindings _ _) as [args|r| |r|r];cbn in H;try discriminate.
    destruct (eval_floating_in _ _ _ _) as [value|r| |r|r];cbn in H;try discriminate.
    destruct (bind_fresh _ _ _);cbn in H;try discriminate;inversion H;reflexivity.
Qed.

Theorem thread_silent_memory : forall iw cfg context control memory next m',
  step_thread iw cfg context control memory = Returned (next,m') ->
  thread_access iw cfg context control memory = Returned None -> m' = memory.
Proof.
  intros iw cfg context [expected types region env k|] memory next m' H He.
  - destruct region as [kind ids|i following].
    + eapply step_thread_control_keeps_memory; [|exact H]. exact I.
    + destruct i.
      all: try (eapply step_thread_control_keeps_memory; [|exact H]; reflexivity).
      all: try (cbn [thread_access] in He;
        destruct (lookup_runtime_view _ _) as [d|r| |r|r]; cbn in He; try discriminate;
        destruct (lookup_binding _ _) as [v|r| |r|r]; cbn in He; try discriminate;
        destruct (lookup_scalars _ _) as [args|r| |r|r]; cbn in He; try discriminate;
        destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[after event]|r| |r|r]; discriminate).
      all: unfold step_thread in H;
        destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn -[eval_instruction_in_context] in H; try discriminate;
        destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local after]|r| |r|r] eqn:E;
        cbn in H; try discriminate; inversion H; subst;
        eapply readonly_instruction_memory; [|exact E]; reflexivity.
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r]; discriminate.
Qed.

Theorem collective_access_effect : forall settings capabilities t memory next m' e,
  step_collective_thread settings capabilities t memory = Returned (next,m') ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread t)))
    (thread_state (collective_thread t)) memory = Returned (Some e) ->
  (m' = memory /\ read_event_effect (launch_index_width (settings_limits settings)) (settings_memory settings) memory e) \/
    write_event_effect (settings_memory settings) memory m' e.
Proof.
  intros settings capabilities t memory next m' e H He.
  destruct (thread_state (collective_thread t)) as [expected types region env k|] eqn:Et;
    [|discriminate]. destruct region as [kind ids|i following]; [discriminate|].
  destruct i; try discriminate.
  all: unfold step_collective_thread in H;
    destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate;
    destruct (collective_wait t); [discriminate|]; rewrite Et in H;
    destruct (step_thread _ _ _ _ _) as [[c m]|r| |r|r] eqn:E; cbn in H; try discriminate;
    inversion H; subst; eapply thread_access_effect; eassumption.
Qed.

Theorem collective_silent_memory : forall settings capabilities t memory next m',
  step_collective_thread settings capabilities t memory = Returned (next,m') ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread t)))
    (thread_state (collective_thread t)) memory = Returned None -> m' = memory.
Proof.
  intros settings capabilities t memory next m' H He. unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (collective_wait t); [discriminate|].
  destruct (thread_state (collective_thread t)) as [expected types region env k|] eqn:Et;
    [destruct region as [kind ids|i following]; [|destruct i]|].
  all: try (destruct (step_thread _ _ _ _ _) as [[c m]|r| |r|r] eqn:E;
    cbn in H; try discriminate; inversion H; subst; eapply thread_silent_memory; eassumption).
  destruct (barrier_capabilities_check _ && barrier_declaration_check _); [|discriminate].
  destruct operands; [|discriminate]. inversion H. reflexivity.
Qed.

Inductive machine_event := MemoryEvent (access : byte_access_event) | PublicationEvent (publication : barrier_publication).
Definition action_events (action : barrier_action) (s next : barrier_state) : execution_outcome (list machine_event) :=
  match action with
  | AdvanceThread index =>
      match nth_error (collective_threads s) index with
      | Some t => bind_execution (thread_access (launch_index_width (settings_limits (collective_settings s)))
          (settings_memory (collective_settings s))
          (PhysicalContext (settings_limits (collective_settings s)) (thread_context (collective_thread t)))
          (thread_state (collective_thread t)) (collective_memory s))
          (fun e => Returned (match e with Some access => [MemoryEvent access] | None => [] end))
      | None => Unsupported "missing successful transition participant" end
  | ReleaseBlock _ => match collective_publications next with
      | p :: _ => Returned [PublicationEvent p]
      | [] => Unsupported "missing successful release publication" end end.
Definition traced_action (action : barrier_action) (s : barrier_state) : execution_outcome (barrier_state * list machine_event) :=
  bind_execution (collective_action action s) (fun next =>
    bind_execution (action_events action s next) (fun events => Returned (next,events))).
Definition erase_trace {A} (o : execution_outcome (A * list machine_event)) : execution_outcome A :=
  bind_execution o (fun '(value, _) => Returned value).

Lemma collective_access_exists : forall settings capabilities t memory next m',
  step_collective_thread settings capabilities t memory = Returned (next,m') ->
  exists e, thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread t)))
    (thread_state (collective_thread t)) memory = Returned e.
Proof.
  intros. unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (collective_wait t); [discriminate|].
  destruct (thread_state (collective_thread t)) as [expected types region env k|] eqn:Et;
    [destruct region as [kind ids|i following]; [|destruct i]|]; try (eexists; reflexivity).
  all: destruct (step_thread _ _ _ _ _) as [[c m]|r| |r|r] eqn:E; cbn in H; try discriminate;
    eapply step_thread_access_exists; exact E.
Qed.
Theorem action_events_exist : forall action s next,
  collective_action action s = Returned next -> exists events, action_events action s next = Returned events.
Proof.
  intros [index|index] s next H.
  - cbn [collective_action] in H. unfold advance_collective in H.
    destruct (nth_error _ _) as [t|] eqn:Et; [|discriminate].
    destruct (step_collective_thread _ _ _ _) as [[c m]|r| |r|r] eqn:E; cbn in H; try discriminate.
    destruct (collective_access_exists _ _ _ _ _ _ E) as [e Ee].
    cbn [action_events]. rewrite Et. cbn. rewrite Ee. eexists. reflexivity.
  - cbn [collective_action] in H. destruct (release_block_publication _ _ _ H) as [p [Ep _]].
    cbn [action_events]. rewrite Ep. eexists. reflexivity.
Qed.
Theorem traced_action_erasure : forall action s,
  erase_trace (traced_action action s) = collective_action action s.
Proof.
  intros. unfold erase_trace, traced_action.
  destruct (collective_action _ _) as [next|r| |r|r] eqn:E; cbn; try reflexivity.
  destruct (action_events_exist _ _ _ E) as [events Ee]. rewrite Ee. reflexivity.
Qed.

Theorem traced_memory_action_faithful : forall action s next e,
  traced_action action s = Returned (next,[MemoryEvent e]) ->
  event_valid (launch_index_width (settings_limits (collective_settings s)))
    (settings_memory (collective_settings s)) (collective_memory s) e /\
  ((collective_memory next = collective_memory s /\
      read_event_effect (launch_index_width (settings_limits (collective_settings s)))
        (settings_memory (collective_settings s)) (collective_memory s) e) \/
    write_event_effect (settings_memory (collective_settings s)) (collective_memory s) (collective_memory next) e).
Proof.
  intros [index|index] s next e H; unfold traced_action in H; cbn [collective_action] in H.
  - destruct (advance_collective _ _) as [after|r| |r|r] eqn:Ea; cbn in H; try discriminate.
    unfold advance_collective in Ea. destruct (nth_error _ _) as [t|] eqn:Et; [|discriminate].
    destruct (step_collective_thread _ _ _ _) as [[c m]|r| |r|r] eqn:E; cbn in Ea; try discriminate.
    inversion Ea; subst after.
    cbn [action_events] in H. try rewrite Et in H. cbn in H.
    destruct (thread_access _ _ _ _ _) as [[access|]|r| |r|r] eqn:He; cbn in H; try discriminate.
    inversion H; subst next access. split.
    + destruct (thread_access_valid _ _ _ _ _ _ He) as [Hv _]. exact Hv.
    + eapply collective_access_effect; eassumption.
  - destruct (release_block _ _) as [after|r| |r|r]; cbn in H; try discriminate.
    cbn [action_events] in H. destruct (collective_publications after); discriminate.
Qed.
Theorem traced_publication_action_faithful : forall action s next p,
  traced_action action s = Returned (next,[PublicationEvent p]) ->
  exists index, action = ReleaseBlock index /\ release_block index s = Returned next /\
    collective_publications next = p :: collective_publications s /\ collective_memory next = collective_memory s.
Proof.
  intros [index|index] s next p H; unfold traced_action in H; cbn [collective_action] in H.
  - destruct (advance_collective _ _) as [after|r| |r|r]; cbn in H; try discriminate.
    cbn [action_events] in H. destruct (nth_error _ _); [|discriminate].
    destruct (thread_access _ _ _ _ _) as [[access|]|r| |r|r]; discriminate.
  - destruct (release_block _ _) as [after|r| |r|r] eqn:E; cbn in H; try discriminate.
    destruct (release_block_publication _ _ _ E) as [pub [Ep _]].
    cbn [action_events] in H. rewrite Ep in H. inversion H; subst after pub.
    exists index. split; [reflexivity|]. split; [exact E|]. split; [exact Ep|].
    destruct (release_block_contexts_memory _ _ _ E) as [_ [_ [_ Em]]]. exact Em.
Qed.
Theorem traced_silent_action_memory : forall action s next,
  traced_action action s = Returned (next,[]) -> collective_memory next = collective_memory s.
Proof.
  intros [index|index] s next H; unfold traced_action in H; cbn [collective_action] in H.
  - destruct (advance_collective _ _) as [after|r| |r|r] eqn:Ea; cbn in H; try discriminate.
    unfold advance_collective in Ea. destruct (nth_error _ _) as [t|] eqn:Et; [|discriminate].
    destruct (step_collective_thread _ _ _ _) as [[c m]|r| |r|r] eqn:E; cbn in Ea; try discriminate.
    inversion Ea; subst after. cbn [action_events] in H. try rewrite Et in H. cbn in H.
    destruct (thread_access _ _ _ _ _) as [[access|]|r| |r|r] eqn:He; cbn in H; try discriminate.
    inversion H; subst next. eapply collective_silent_memory; eassumption.
  - destruct (release_block _ _) as [after|r| |r|r]; cbn in H; try discriminate.
    cbn [action_events] in H. destruct (collective_publications after); discriminate.
Qed.

Inductive reference_event_step (iw : index_width) (cfg : byte_memory_config)
    : byte_memory -> machine_event -> byte_memory -> Prop :=
  | ReferenceRead : forall memory e,
      event_valid iw cfg memory e -> read_event_effect iw cfg memory e ->
      reference_event_step iw cfg memory (MemoryEvent e) memory
  | ReferenceWrite : forall memory next e,
      event_valid iw cfg memory e -> write_event_effect cfg memory next e ->
      reference_event_step iw cfg memory (MemoryEvent e) next
  | ReferencePublication : forall memory p,
      reference_event_step iw cfg memory (PublicationEvent p) memory.
Inductive reference_trace (iw : index_width) (cfg : byte_memory_config)
    : byte_memory -> list machine_event -> byte_memory -> Prop :=
  | ReferenceEmpty : forall memory, reference_trace iw cfg memory [] memory
  | ReferenceMore : forall memory middle next event rest,
      reference_event_step iw cfg memory event middle -> reference_trace iw cfg middle rest next ->
      reference_trace iw cfg memory (event :: rest) next.

Lemma traced_action_shape : forall action s next events,
  traced_action action s = Returned (next,events) ->
  events = [] \/ (exists e, events = [MemoryEvent e]) \/ (exists p, events = [PublicationEvent p]).
Proof.
  intros [index|index] s next events H; unfold traced_action in H; cbn [collective_action] in H.
  - destruct (advance_collective _ _) as [after|r| |r|r]; cbn in H; try discriminate.
    cbn [action_events] in H. destruct (nth_error _ _); [|discriminate].
    destruct (thread_access _ _ _ _ _) as [[e|]|r| |r|r]; cbn in H; try discriminate;
      inversion H; subst; eauto.
  - destruct (release_block _ _) as [after|r| |r|r]; cbn in H; try discriminate.
    cbn [action_events] in H. destruct (collective_publications after) as [|p rest]; [discriminate|].
    inversion H; subst. eauto.
Qed.
Theorem traced_action_reference_memory : forall action s next events,
  traced_action action s = Returned (next,events) ->
  reference_trace (launch_index_width (settings_limits (collective_settings s))) (settings_memory (collective_settings s))
    (collective_memory s) events (collective_memory next).
Proof.
  intros. destruct (traced_action_shape _ _ _ _ H) as [Ee|[[e Ee]|[p Ee]]]; subst events.
  - rewrite (traced_silent_action_memory _ _ _ H). constructor.
  - destruct (traced_memory_action_faithful _ _ _ _ H) as [Hv [[Em Hr]|Hw]].
    + rewrite Em. econstructor; [apply ReferenceRead; assumption|constructor].
    + econstructor; [eapply ReferenceWrite; [exact Hv|exact Hw]|constructor].
  - destruct (traced_publication_action_faithful _ _ _ _ H) as [index [_ [_ [_ Em]]]].
    rewrite Em. econstructor; [constructor|constructor].
Qed.
Lemma traced_action_settings : forall action s next events,
  traced_action action s = Returned (next,events) -> collective_settings next = collective_settings s.
Proof.
  intros. pose proof (traced_action_erasure action s) as E. rewrite H in E.
  assert (Er : collective_action action s = Returned next) by exact (eq_sym E).
  destruct action; cbn in Er.
  - destruct (advance_collective_local _ _ _ Er) as [Es _]. exact Es.
  - destruct (release_block_contexts_memory _ _ _ Er) as [Es _]. exact Es.
Qed.
Lemma reference_trace_append : forall iw cfg first second memory middle next,
  reference_trace iw cfg memory first middle -> reference_trace iw cfg middle second next ->
  reference_trace iw cfg memory (first ++ second) next.
Proof. intros iw cfg first second memory middle next H. induction H; cbn; intros; [assumption|econstructor; eauto]. Qed.

Fixpoint run_trace (schedule : list barrier_action) (s : barrier_state)
    : execution_outcome (barrier_state * list machine_event) :=
  match schedule with [] => Returned (s,[])
  | action :: rest => bind_execution (traced_action action s) (fun '(middle,events) =>
      bind_execution (run_trace rest middle) (fun '(next,later) => Returned (next,events ++ later))) end.
Theorem run_trace_erasure : forall schedule s,
  erase_trace (run_trace schedule s) = run_barrier_schedule schedule s.
Proof.
  induction schedule as [|action rest IH]; intros s; [reflexivity|]. cbn [run_trace run_barrier_schedule].
  pose proof (traced_action_erasure action s) as E. unfold erase_trace in E.
  destruct (traced_action _ _) as [[middle events]|r| |r|r] eqn:Et; cbn in E; rewrite <- E; cbn;
    try reflexivity.
  specialize (IH middle). unfold erase_trace in *.
  destruct (run_trace rest middle) as [[next later]|r| |r|r]; cbn in *; exact IH.
Qed.
Theorem run_trace_reference_memory : forall schedule s next events,
  run_trace schedule s = Returned (next,events) ->
  reference_trace (launch_index_width (settings_limits (collective_settings s))) (settings_memory (collective_settings s))
    (collective_memory s) events (collective_memory next).
Proof.
  induction schedule as [|action rest IH]; intros s next events H; cbn in H.
  - inversion H; subst. constructor.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:Ea; cbn in H; try discriminate.
    destruct (run_trace rest middle) as [[after later]|r| |r|r] eqn:Er; cbn in H; try discriminate.
    inversion H; subst. pose proof (IH _ _ _ Er) as Hr.
    rewrite (traced_action_settings _ _ _ _ Ea) in Hr.
    eapply reference_trace_append; [eapply traced_action_reference_memory; exact Ea|exact Hr].
Qed.
Theorem run_trace_append : forall first second s,
  run_trace (first ++ second) s = bind_execution (run_trace first s) (fun '(middle,events) =>
    bind_execution (run_trace second middle) (fun '(next,later) => Returned (next,events ++ later))).
Proof.
  induction first as [|action first IH]; intros second s; cbn.
  - destruct (run_trace second s) as [[next later]|r| |r|r]; reflexivity.
  -
  rewrite bind_execution_associative. destruct (traced_action _ _) as [[middle events]|r| |r|r]; cbn; try reflexivity.
  rewrite IH, !bind_execution_associative.
  destruct (run_trace first middle) as [[next prefix]|r| |r|r]; cbn; try reflexivity.
  destruct (run_trace second next) as [[final later]|r| |r|r]; cbn; try reflexivity.
  rewrite app_assoc. reflexivity.
Qed.

Definition execute_trace (schedule : list barrier_action) (s : barrier_state) :=
  bind_execution (run_trace schedule s) (fun '(next,events) =>
    if forallb (fun t => thread_finishedb (collective_thread t) &&
      match collective_wait t with None => true | _ => false end) (collective_threads next)
    then Returned (next,events) else Exhausted).
Theorem execute_trace_erasure : forall schedule s,
  erase_trace (execute_trace schedule s) = execute_barrier_schedule schedule s.
Proof.
  intros. unfold execute_trace, execute_barrier_schedule.
  pose proof (run_trace_erasure schedule s) as E. unfold erase_trace in *.
  destruct (run_trace schedule s) as [[next events]|r| |r|r]; cbn in E; rewrite <- E; cbn; try reflexivity.
  destruct (forallb _ _); reflexivity.
Qed.
Theorem execute_trace_valid_complete : forall schedule s next events,
  collective_valid s -> execute_trace schedule s = Returned (next,events) -> collective_valid next /\
  Forall (fun t => thread_state (collective_thread t) = ThreadFinished /\ collective_wait t = None) (collective_threads next).
Proof.
  intros. pose proof (execute_trace_erasure schedule s) as E. rewrite H0 in E.
  assert (Ee : execute_barrier_schedule schedule s = Returned next) by exact (eq_sym E).
  destruct (execute_barrier_schedule_complete _ _ _ Ee) as [Er Hf].
  split; [eapply run_barrier_schedule_valid; eassumption|exact Hf].
Qed.
