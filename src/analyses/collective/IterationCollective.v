(** * Collective ownership and actual-access independence.
    Residual admission and ownership are separate preserved invariants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality AddressBinding LaunchContext ThreadStep Interleaving Barrier
  FixedViews AccessEvents Trace Ordering OperationalCommutation BlockCommutation Progress CollectiveRank OperationalFork PhaseAdmission SingleThread.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationIndependence execution.IterationControl prefix.PurePrefix affine.GridStride admission.MappedCollectiveAdmission base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Definition iteration_participant_owned settings parameters values prefix initial lower upper step induction body owner stride thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    iteration_control_owned (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      parameters values prefix initial lower upper step induction body (owner context) stride control.
Definition iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state :=
  Forall (iteration_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride)
    (collective_threads state).

Theorem iteration_collective_step_preserves : forall parameters values prefix initial lower upper step induction body owner stride
    footprints base state action next events,
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  parameter_environment parameters values initial ->
  0<stride<scalar_half (launch_index_width (settings_limits (collective_settings state))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt -> 0<=owner context<stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings state)))
      (PhysicalContext (settings_limits (collective_settings state)) context) prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index (owner context))) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  mapped_collective_admitted base state ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state ->
  traced_action action state=Returned (next,events) ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride next.
Proof.
  intros parameters values prefix initial lower upper step induction body owner stride footprints base state [index|index] next events
    Hprefix Hbody Hinitial Hstride Howners Hmapping [Hmemory Hadmitted] Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:iteration_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    assert (Ha:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hadmitted);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext Hcontrol]]]].
    destruct Ha as [actual [old [Eactual [Hactual [Hold Hviews]]]]].
    rewrite Ethread in Eactual;inversion Eactual;subst actual old thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold iteration_collective_owned;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|].
    eapply iteration_control_step_preserves;[eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hbody|exact Hinitial|
      apply Howners;exact Hcontext|exact Hstride| |exact Hcontrol|exact Ethreadstep].
    intros env Eenv;apply (Hmapping context env Hcontext Eenv).
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:iteration_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.

Lemma initialized_extension_headers_equal : forall original memory,
  memory_initialized_extension original memory -> memory_headers_equal original memory.
Proof.
  intros original memory H id;specialize (H id);destruct (original id),(memory id);try contradiction;[|reflexivity].
  cbn;destruct H as [E Hcells];rewrite E;reflexivity.
Qed.

Theorem iteration_owned_access_matches : forall settings parameters schema values entries prefix initial lower upper step induction body
    owner stride footprints thread memory event,
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries ->
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  iteration_participant_owned settings parameters values prefix initial lower upper step induction body owner stride thread ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread)))
    (thread_state (collective_thread thread)) memory=Returned (Some event) ->
  exists context round footprint,
    thread_context (collective_thread thread)=context /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=round /\ In footprint footprints /\ iteration_event_matches values (owner context+round*stride) footprint event.
Proof.
  intros settings parameters schema values entries prefix initial lower upper step induction body owner stride footprints thread memory event
    Hi Hprefix Hbody Howned E.
  destruct Howned as [context [control [Ethread [Hcontext Hcontrol]]]];subst thread.
  cbn [single_thread collective_thread thread_context thread_state] in E.
  destruct (iteration_owned_access_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix Hcontrol E)
    as [round [local [instruction [following [continuation [Hround [Henv [Hmember Econtrol]]]]]]]];subst control.
  destruct (region_iteration_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hbody Hmember Henv E)
    as [footprint [Hfoot Hmatch]].
  exists context,round,footprint;split;[reflexivity|];split;[exact Hcontext|];split;[exact Hround|];auto.
Qed.

Theorem iteration_owned_events_nonconflicting : forall settings parameters schema values entries prefix initial lower upper step induction body
    owner stride footprints first second first_memory second_memory a b,
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries ->
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  iteration_footprints_independent parameters schema footprints -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits settings) (settings_shape settings) first=Returned tt ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  iteration_participant_owned settings parameters values prefix initial lower upper step induction body owner stride first ->
  iteration_participant_owned settings parameters values prefix initial lower upper step induction body owner stride second ->
  collective_access settings first first_memory=Returned (Some a) -> collective_access settings second second_memory=Returned (Some b) ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  event_owner a<>event_owner b -> ~byte_conflict a b.
Proof.
  intros settings parameters schema values entries prefix initial lower upper step induction body owner stride footprints first second
    first_memory second_memory a b Hi Hprefix Hbody Hindependent Hstride Hrange Hinjective Hfirst Hsecond Ea Eb Hma Hmb Howners.
  destruct (iteration_owned_access_matches settings parameters schema values entries prefix initial lower upper step induction body owner stride footprints first first_memory a Hi Hprefix Hbody Hfirst Ea)
    as [ca [ra [fa [Eca [Hca [Hra [Hfa Hmatcha]]]]]]].
  destruct (iteration_owned_access_matches settings parameters schema values entries prefix initial lower upper step induction body owner stride footprints second second_memory b Hi Hprefix Hbody Hsecond Eb)
    as [cb [rb [fb [Ecb [Hcb [Hrb [Hfb Hmatchb]]]]]]].
  assert (Eoa:event_owner a=physical_access_context ca).
  { pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Ea)) as E;rewrite Eca in E;exact E. }
  assert (Eob:event_owner b=physical_access_context cb).
  { pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eb)) as E;rewrite Ecb in E;exact E. }
  assert (Howner:owner ca<>owner cb).
  { intros E;apply Howners;rewrite Eoa,Eob;apply Hinjective;assumption. }
  assert (Hindices:owner ca+ra*stride<>owner cb+rb*stride).
  { apply (grid_stride_distinct_owners stride (owner ca) ra (owner cb) rb (owner ca+ra*stride) (owner cb+rb*stride));[exact Hstride| | |exact Howner].
    - unfold grid_stride_iteration;split;[apply Hrange;exact Hca|];split;[exact Hra|reflexivity].
    - unfold grid_stride_iteration;split;[apply Hrange;exact Hcb|];split;[exact Hrb|reflexivity]. }
  apply (Hindependent _ _ _ _ _ _ _ _ _ _ Hi Hfa Hfb Hindices Hmatcha Hmatchb).
  - eapply iteration_access_within_caller;[exact Hma|exact Ea].
  - eapply iteration_access_within_caller;[exact Hmb|exact Eb].
Qed.

Lemma collective_distinct_nth_owners : forall threads first second a b,
  NoDup (collective_owners threads) -> nth_error threads first=Some a -> nth_error threads second=Some b ->
  first<>second -> physical_access_context (thread_context (collective_thread a))<>
    physical_access_context (thread_context (collective_thread b)).
Proof.
  induction threads as [|thread rest IH];intros [|first] [|second] a b Hdup Ea Eb Hindices Eowners;cbn in Ea,Eb;try discriminate.
  - contradiction Hindices;reflexivity.
  - inversion Ea;subst a;unfold collective_owners,pool_owners in Hdup,IH;rewrite map_map in Hdup,IH;cbn in Hdup;inversion Hdup as [|head tail Hnotin Hrest];subst.
    apply Hnotin;rewrite Eowners;apply in_map_iff;exists b;split;[reflexivity|eapply nth_error_In;exact Eb].
  - inversion Eb;subst b;unfold collective_owners,pool_owners in Hdup,IH;rewrite map_map in Hdup,IH;cbn in Hdup;inversion Hdup as [|head tail Hnotin Hrest];subst.
    apply Hnotin;rewrite <-Eowners;apply in_map_iff;exists a;split;[reflexivity|eapply nth_error_In;exact Ea].
  - unfold collective_owners,pool_owners in Hdup,IH;rewrite map_map in Hdup,IH;cbn in Hdup;inversion Hdup as [|head tail Hnotin Hrest];subst.
    eapply (IH first second a b);[exact Hrest|exact Ea|exact Eb|congruence|exact Eowners].
Qed.

Lemma traced_advance_memory_origin : forall index state next events event,
  traced_action (AdvanceThread index) state=Returned (next,events) -> In (MemoryEvent event) events ->
  exists thread,nth_error (collective_threads state) index=Some thread /\
    collective_access (collective_settings state) thread (collective_memory state)=Returned (Some event).
Proof.
  intros index state next events event E Hin.
  destruct (traced_advance_origin _ _ _ _ E) as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
  subst events;destruct observation as [actual|];cbn in Hin;[|contradiction].
  destruct Hin as [Eevent|Hfalse];[inversion Eevent;subst actual|contradiction].
  exists thread;split;assumption.
Qed.

Theorem iteration_collective_frontier : forall parameters schema values entries prefix initial lower upper step induction body owner stride
    footprints state,
  input_contract_valid (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    (map snd parameters) schema values entries ->
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  iteration_footprints_independent parameters schema footprints -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  memory_headers_equal (listed_memory entries) (collective_memory state) -> collective_valid state ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state ->
  frontier_nonconflicting state.
Proof.
  intros parameters schema values entries prefix initial lower upper step induction body owner stride footprints state
    Hi Hprefix Hbody Hindependent Hstride Hrange Hinjective Hmemory Hvalid Howned first second left right first_events second_events
    Hindices Efirst Esecond a b Ha Hb.
  destruct (traced_advance_memory_origin _ _ _ _ _ Efirst Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Esecond Hb) as [tb [Etb Eab]].
  assert (Hta:iteration_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride ta).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Eta. }
  assert (Htb:iteration_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride tb).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Etb. }
  eapply iteration_owned_events_nonconflicting;[exact Hi|exact Hprefix|exact Hbody|exact Hindependent|exact Hstride|exact Hrange|
    exact Hinjective|exact Hta|exact Htb|exact Eaa|exact Eab|exact Hmemory|exact Hmemory|].
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eaa)) as Eoa.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eab)) as Eob.
  rewrite Eoa,Eob;cbn [execution_access_context].
  eapply collective_distinct_nth_owners;[exact (proj2 (proj2 (proj2 (proj1 Hvalid))))|exact Eta|exact Etb|exact Hindices].
Qed.

Lemma reachable_collective_settings : forall initial state,
  reachable_collective initial state -> collective_settings state=collective_settings initial.
Proof. intros initial state H;induction H;[reflexivity|rewrite (traced_action_settings _ _ _ _ H0);exact IHreachable_collective]. Qed.

Lemma traced_action_memory_origin : forall action state next events event,
  traced_action action state=Returned (next,events) -> In (MemoryEvent event) events ->
  exists index thread,nth_error (collective_threads state) index=Some thread /\
    collective_access (collective_settings state) thread (collective_memory state)=Returned (Some event).
Proof.
  intros [index|index] state next events event E Hin.
  - destruct (traced_advance_memory_origin _ _ _ _ _ E Hin) as [thread H];exists index,thread;exact H.
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ew [Eg [Er [En Ee]]]]]]].
    subst events;cbn in Hin;destruct Hin as [Eevent|Hfalse];[discriminate|contradiction].
Qed.

Lemma run_trace_memory_origin : forall schedule initial state final events event,
  reachable_collective initial state -> run_trace schedule state=Returned (final,events) -> In (MemoryEvent event) events ->
  exists before index thread,reachable_collective initial before /\ nth_error (collective_threads before) index=Some thread /\
    collective_access (collective_settings before) thread (collective_memory before)=Returned (Some event).
Proof.
  induction schedule as [|action rest IH];intros initial state final events event Hr E Hin;cbn [run_trace] in E.
  - inversion E;subst;contradiction.
  - destruct (traced_action action state) as [[middle first]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    destruct (run_trace rest middle) as [[after later]|r| |r|r] eqn:Erest;cbn [bind_execution] in E;try discriminate.
    inversion E;subst after events;apply in_app_or in Hin as [Hfirst|Hlater].
    + destruct (traced_action_memory_origin _ _ _ _ _ Estep Hfirst) as [index [thread Hthread]].
      exists state,index,thread;split;[exact Hr|exact Hthread].
    + apply (IH initial middle final later event);[eapply ReachAction;eassumption|exact Erest|exact Hlater].
Qed.

Theorem iteration_collective_phase_order : forall parameters schema values entries prefix initial lower upper step induction body owner stride
    footprints launch schedule final events,
  input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries ->
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  iteration_footprints_independent parameters schema footprints -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  (forall state,reachable_collective launch state -> memory_headers_equal (listed_memory entries) (collective_memory state) /\
    iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state) ->
  run_trace schedule launch=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros parameters schema values entries prefix initial lower upper step induction body owner stride footprints launch schedule final events
    Hi Hprefix Hbody Hindependent Hstride Hrange Hinjective Hinvariant E i j a b Hlt Ea Eb Hconflict.
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Ea))
    as [sa [ia [ta [Hra [Eta Eaa]]]]].
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Eb))
    as [sb [ib [tb [Hrb [Etb Eab]]]]].
  destruct (Hinvariant sa Hra) as [Hma Hoa];destruct (Hinvariant sb Hrb) as [Hmb Hob].
  assert (Hta:iteration_participant_owned (collective_settings sa) parameters values prefix initial lower upper step induction body owner stride ta).
  { apply (proj1 (Forall_forall _ _) Hoa);eapply nth_error_In;exact Eta. }
  assert (Htb:iteration_participant_owned (collective_settings sb) parameters values prefix initial lower upper step induction body owner stride tb).
  { apply (proj1 (Forall_forall _ _) Hob);eapply nth_error_In;exact Etb. }
  pose proof (reachable_collective_settings _ _ Hra) as Esa;pose proof (reachable_collective_settings _ _ Hrb) as Esb.
  rewrite Esa in Hta,Eaa;rewrite Esb in Htb,Eab.
  destruct (owner_eqb (event_owner a) (event_owner b)) eqn:Eowners.
  - apply owner_eqb_spec in Eowners;eapply ProgramOrder;eassumption.
  - exfalso;apply (iteration_owned_events_nonconflicting (collective_settings launch) parameters schema values entries prefix initial
      lower upper step induction body owner stride footprints ta tb (collective_memory sa) (collective_memory sb) a b
      Hi Hprefix Hbody Hindependent Hstride Hrange Hinjective Hta Htb Eaa Eab Hma Hmb);[|exact Hconflict].
    intros Eeq;apply owner_eqb_spec in Eeq;rewrite Eeq in Eowners;discriminate.
Qed.

Theorem iteration_initial_launch_owned : forall settings capabilities contexts parameters values prefix initial lower upper step induction body owner stride memory,
  check_launch_contexts settings contexts=Returned tt ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride
    (initial_launch_state settings capabilities contexts
      (iteration_prefix_region prefix lower upper step induction body) initial memory).
Proof.
  intros settings capabilities contexts parameters values prefix initial lower upper step induction body owner stride memory Hcontexts.
  unfold iteration_collective_owned;cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hin;apply in_map_iff in Hin as [context [<- Hcontext]].
  exists context,(initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) (checked_contexts_bound _ _ Hcontexts) context Hcontext).
  - eapply (IterationOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ [] prefix initial);reflexivity.
Qed.

Theorem iteration_collective_reachable : forall parameters values prefix initial lower upper step induction body owner stride footprints base launch,
  forallb pure_prefix_instruction prefix=true -> region_iteration_footprints parameters induction body=Some footprints ->
  parameter_environment parameters values initial ->
  0<stride<scalar_half (launch_index_width (settings_limits (collective_settings launch))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt -> 0<=owner context<stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings launch)))
      (PhysicalContext (settings_limits (collective_settings launch)) context) prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index (owner context))) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  (forall state,reachable_collective launch state -> mapped_collective_admitted base state) ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride launch ->
  forall state,reachable_collective launch state ->
    iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state.
Proof.
  intros parameters values prefix initial lower upper step induction body owner stride footprints base launch
    Hprefix Hbody Hinitial Hstride Howners Hmapping Hadmitted Hlaunch state Hreachable.
  induction Hreachable;[exact Hlaunch|].
  eapply iteration_collective_step_preserves;[exact Hprefix|exact Hbody|exact Hinitial| | | |apply Hadmitted;exact Hreachable|
    exact IHHreachable|exact H].
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Hstride.
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Howners.
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Hmapping.
Qed.
