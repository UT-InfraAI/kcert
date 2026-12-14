(** * Complete typed scratch environments and lifetime for internal invocations *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier Visibility.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AddressBinding TraceAdmission
  FiniteMemory KernelArguments Invocation StaticScratch StaticAttributions LaunchCoverage.
Import ListNotations.
Open Scope string_scope.
Definition invocation_reservations instances := map instance_reservation instances.
Definition invocation_entries caller instances := extended_entries caller (invocation_reservations instances).
Definition invocation_owners contexts := map physical_access_context contexts.
Fixpoint attributed_participants contexts arguments declarations instances : execution_outcome (list kernel_participant) :=
  match contexts with [] => Returned [] | context::rest =>
    bind_execution (bind_attributions (argument_environment arguments) declarations instances (physical_access_context context))
      (fun env => bind_execution (attributed_participants rest arguments declarations instances) (fun participants =>
        Returned ({|participant_context:=context;participant_environment:=env|}::participants))) end.
Theorem attributed_participants_contexts : forall contexts arguments declarations instances participants,
  attributed_participants contexts arguments declarations instances=Returned participants ->
  map participant_context participants=contexts.
Proof.
  induction contexts as [|context rest IH];intros arguments declarations instances participants H;cbn in H.
  - inversion H;reflexivity.
  - destruct (bind_attributions _ _ _ _) as [env|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (attributed_participants rest _ _ _) as [tail|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst. cbn. rewrite (IH _ _ _ _ Et). reflexivity.
Qed.
Theorem attributed_participants_bindings : forall contexts arguments declarations instances participants,
  attributed_participants contexts arguments declarations instances=Returned participants ->
  Forall (fun participant => bind_attributions (argument_environment arguments) declarations instances
    (physical_access_context (participant_context participant))=Returned (participant_environment participant)) participants.
Proof.
  induction contexts as [|context rest IH];intros arguments declarations instances participants H;cbn in H.
  - inversion H;constructor.
  - destruct (bind_attributions _ _ _ _) as [env|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (attributed_participants rest _ _ _) as [tail|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst. constructor;[exact E|eapply IH;exact Et].
Qed.
Definition initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances :=
  let iw := launch_index_width (settings_limits settings) in let cfg := settings_memory settings in
  if caller_globalsb caller && check_finite_memory cfg caller &&
     check_scratch_extension cfg caller (invocation_reservations instances) &&
     check_attribution_coverage iw cfg declarations instances (invocation_owners contexts) then
    bind_execution (attach_arguments parameters values) (fun arguments =>
      if check_arguments iw cfg (listed_memory caller) arguments then
        bind_execution (attributed_participants contexts arguments declarations instances) (fun participants =>
          initialize_full_launch settings capabilities body participants (listed_memory (invocation_entries caller instances)))
      else Unsupported "kernel argument type, value, or identity")
  else Unsupported "caller or static scratch contract".
Theorem attributed_invocation_origin : forall settings capabilities body contexts parameters values caller declarations instances initial,
  initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial ->
  caller_globalsb caller=true /\ check_finite_memory (settings_memory settings) caller=true /\
  check_scratch_extension (settings_memory settings) caller (invocation_reservations instances)=true /\
  check_attribution_coverage (launch_index_width (settings_limits settings)) (settings_memory settings)
    declarations instances (invocation_owners contexts)=true /\ exists arguments participants,
  attach_arguments parameters values=Returned arguments /\
  check_arguments (launch_index_width (settings_limits settings)) (settings_memory settings) (listed_memory caller) arguments=true /\
  attributed_participants contexts arguments declarations instances=Returned participants /\
  initialize_full_launch settings capabilities body participants (listed_memory (invocation_entries caller instances))=Returned initial.
Proof.
  intros settings capabilities body contexts parameters values caller declarations instances initial H.
  unfold initialize_attributed_invocation in H.
  destruct (caller_globalsb _ && check_finite_memory _ _ && check_scratch_extension _ _ _ && check_attribution_coverage _ _ _ _ _) eqn:Ec;[|discriminate].
  rewrite !Bool.andb_true_iff in Ec. destruct Ec as [[[Hg Hm] Hs] Ha].
  destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Ea;cbn in H;try discriminate.
  destruct (check_arguments _ _ _ _) eqn:Ev;[|discriminate].
  destruct (attributed_participants _ _ _ _) as [participants|r| |r|r] eqn:Ep;cbn in H;try discriminate.
  split;[exact Hg|]. split;[exact Hm|]. split;[exact Hs|]. split;[exact Ha|].
  exists arguments,participants. repeat split;assumption.
Qed.
Theorem attributed_invocation_sound : forall settings capabilities body contexts parameters values caller declarations instances initial,
  initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial ->
  launch_pool_complete initial /\ collective_settings initial=settings /\
  collective_memory initial=listed_memory (invocation_entries caller instances) /\
  bindings_cover (collective_memory initial) (listed_bindings (invocation_entries caller instances)) /\
  allocations_disjoint (collective_memory initial).
Proof.
  intros. destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ H) as [_ [_ [Hs [_ [arguments [participants [_ [_ [_ Hi]]]]]]]]].
  pose proof (initialize_full_launch_sound _ _ _ _ _ _ Hi) as Hv.
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hi) as [_ [Es [Em _]]].
  destruct (check_finite_memory_sound _ _ Hs) as [_ [_ [Hcover Hseparate]]].
  split;[exact Hv|]. split;[exact Es|]. split;[exact Em|]. rewrite Em. split;assumption.
Qed.
Theorem attributed_invocation_argument_framing : forall contexts arguments declarations instances participants participant id binding,
  attributed_participants contexts arguments declarations instances=Returned participants -> In participant participants ->
  argument_environment arguments id=Some binding -> participant_environment participant id=Some binding.
Proof.
  intros. pose proof (attributed_participants_bindings _ _ _ _ _ H) as Hbindings.
  rewrite Forall_forall in Hbindings. specialize (Hbindings participant H0).
  eapply bind_attributions_keeps_existing;eassumption.
Qed.
Theorem attributed_invocation_threads : forall settings capabilities body contexts parameters values caller declarations instances initial,
  initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial ->
  exists arguments participants,
  arguments_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (listed_memory caller) arguments /\
  argument_signature arguments=parameters /\ map argument_binding arguments=values /\
  map participant_context participants=contexts /\
  Forall (fun participant => bind_attributions (argument_environment arguments) declarations instances
    (physical_access_context (participant_context participant))=Returned (participant_environment participant)) participants /\
  collective_threads initial=map (fun participant => start_collective (start_thread
    {|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|})) participants.
Proof.
  intros. destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ H) as [_ [_ [_ [_ [arguments [participants [Ha [Hv [Hp Hi]]]]]]]]].
  destruct (attach_arguments_exact _ _ _ Ha) as [Hs Hvalues].
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hi) as [Hb _].
  exists arguments,participants. split;[apply check_arguments_spec;exact Hv|]. split;[exact Hs|]. split;[exact Hvalues|].
  split;[eapply attributed_participants_contexts;exact Hp|]. split;[eapply attributed_participants_bindings;exact Hp|].
  eapply initialize_barriers_pool;exact Hb.
Qed.
Theorem attributed_participant_layouts : forall iw cfg contexts arguments declarations instances participants owner participant attribution,
  check_attribution_coverage iw cfg declarations instances (invocation_owners contexts)=true ->
  attributed_participants contexts arguments declarations instances=Returned participants -> In participant participants ->
  owner=physical_access_context (participant_context participant) -> In attribution declarations -> exists instance,
    lookup_instance instances (attribution_key attribution owner)=Some instance /\
    participant_environment participant (attribution_identity attribution)=Some (attribution_binding attribution (instance_reservation instance)) /\
    attribution_valid iw cfg attribution (instance_reservation instance) /\
    scratch_domain (scratch_owner_id (instance_reservation instance))=attribution_domain attribution owner.
Proof.
  intros iw cfg contexts arguments declarations instances participants owner participant attribution Hcheck Hp Hin Eowner Ha.
  pose proof Hcheck as Hcoverage. apply check_attribution_coverage_spec in Hcoverage.
  destruct Hcoverage as [[Hids _] _]. pose proof (attributed_participants_bindings _ _ _ _ _ Hp) as Hb.
  rewrite Forall_forall in Hb. specialize (Hb participant Hin). rewrite <- Eowner in Hb.
  destruct (bind_attributions_exact _ _ _ _ _ Hids Hb _ Ha) as [instance [Hl He]].
  exists instance. split;[exact Hl|]. split;[exact He|]. eapply covered_instance_declared_layout;eassumption.
Qed.
Definition retire_invocation s instances := with_collective s (collective_threads s)
  (retire_scratch (collective_memory s) (invocation_reservations instances)) (collective_publications s).
Lemma retire_invocation_preserves_launch : forall s instances,
  launch_pool_complete s -> launch_pool_complete (retire_invocation s instances).
Proof. intros s instances H. exact H. Qed.
Definition execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule :=
  bind_execution (initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances)
    (fun initial => bind_execution (execute_trace schedule initial) (fun '(next,events) =>
      if check_finite_trace (launch_index_width (settings_limits settings)) (settings_memory settings)
        (invocation_entries caller instances) events
      then Returned (retire_invocation next instances,events) else Unsupported "invocation byte trace")).
Theorem checked_attributed_invocation_origin : forall settings capabilities body contexts parameters values caller declarations instances schedule next events,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) ->
  exists initial finished,
    initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial /\
    execute_trace schedule initial=Returned (finished,events) /\
    check_finite_trace (launch_index_width (settings_limits settings)) (settings_memory settings) (invocation_entries caller instances) events=true /\
    next=retire_invocation finished instances.
Proof.
  intros. unfold execute_attributed_invocation in H.
  destruct (initialize_attributed_invocation _ _ _ _ _ _ _ _ _) as [initial|r| |r|r] eqn:Ei;cbn in H;try discriminate.
  destruct (execute_trace _ _) as [[finished trace]|r| |r|r] eqn:Et;cbn in H;try discriminate.
  destruct (check_finite_trace _ _ _ _) eqn:Ec;[|discriminate]. inversion H;subst. exists initial,finished. auto.
Qed.
Theorem execute_trace_run_origin : forall schedule initial finished events,
  execute_trace schedule initial=Returned (finished,events) -> run_trace schedule initial=Returned (finished,events).
Proof.
  intros. unfold execute_trace in H. destruct (run_trace _ _) as [[next trace]|r| |r|r] eqn:E;cbn in H;try discriminate.
  destruct (forallb _ _);[|discriminate]. inversion H;subst. reflexivity.
Qed.
Theorem checked_attributed_invocation_complete : forall settings capabilities body contexts parameters values caller declarations instances schedule next events,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) ->
  launch_pool_complete next /\
  Forall (fun thread => thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads next).
Proof.
  intros. destruct (checked_attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ H) as [initial [finished [Hi [Ht [_ En]]]]].
  subst next. destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Hi) as [Hcomplete _].
  pose proof (execute_trace_run_origin _ _ _ _ Ht) as Hr.
  pose proof (execute_trace_valid_complete _ _ _ _ (proj1 Hcomplete) Ht) as [_ Hfinished].
  split;[apply retire_invocation_preserves_launch;eapply run_trace_preserves_full_launch;eassumption|exact Hfinished].
Qed.
Theorem checked_attributed_invocation_reference_trace : forall settings capabilities body contexts parameters values caller declarations instances schedule next events,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) ->
  exists finished, next=retire_invocation finished instances /\
    reference_trace (launch_index_width (settings_limits settings)) (settings_memory settings)
      (listed_memory (invocation_entries caller instances)) events (collective_memory finished).
Proof.
  intros. destruct (checked_attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ H) as [initial [finished [Hi [Ht [_ En]]]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Hi) as [_ [Es [Em _]]].
  exists finished. split;[exact En|]. pose proof (run_trace_reference_memory _ _ _ _ (execute_trace_run_origin _ _ _ _ Ht)) as Hr.
  rewrite Es,Em in Hr. exact Hr.
Qed.
Theorem checked_attributed_invocation_retirement : forall settings capabilities body contexts parameters values caller declarations instances schedule next events reservation,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) ->
  In reservation (invocation_reservations instances) ->
  exists allocation, collective_memory next (scratch_identity reservation)=Some (retire_allocation allocation) /\
    allocation_live allocation=true /\ allocation_domain allocation=scratch_domain (scratch_owner_id reservation) /\
    allocation_base allocation=scratch_abstract_base reservation /\ allocation_size allocation=scratch_byte_size reservation.
Proof.
  intros. destruct (checked_attributed_invocation_reference_trace _ _ _ _ _ _ _ _ _ _ _ _ H) as [finished [En Hr]].
  destruct (checked_attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ H) as [initial [finished' [Hi _]]].
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hi) as [_ [_ [Hs _]]].
  destruct (checked_scratch_live_through_trace _ _ _ _ _ _ _ Hs H0 Hr) as [allocation [E [Hl [Hd [Hb Hz]]]]].
  exists allocation. split;[|auto]. rewrite En. cbn. unfold retire_scratch.
  assert (Er : existsb (fun r => Nat.eqb (scratch_identity reservation) (scratch_identity r)) (invocation_reservations instances)=true).
  { apply existsb_exists. exists reservation. split;[exact H0|apply Nat.eqb_refl]. }
  rewrite Er,E. reflexivity.
Qed.
Theorem checked_attributed_invocation_caller_frame : forall settings capabilities body contexts parameters values caller declarations instances schedule next events entry,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) -> In entry caller ->
  exists initial finished,
    initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial /\
    execute_trace schedule initial=Returned (finished,events) /\
    collective_memory next (entry_identity entry)=collective_memory finished (entry_identity entry).
Proof.
  intros. destruct (checked_attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ H) as [initial [finished [Hi [Ht [_ En]]]]].
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hi) as [_ [_ [Hs _]]].
  exists initial,finished. split;[exact Hi|]. split;[exact Ht|]. rewrite En. cbn. eapply scratch_retirement_frames_caller;eassumption.
Qed.
Theorem checked_attributed_invocation_visibility_witness : forall contract settings capabilities body contexts parameters values caller declarations instances schedule next events,
  execute_attributed_invocation settings capabilities body contexts parameters values caller declarations instances schedule=Returned (next,events) ->
  exists sources, admitted_visibility contract (listed_memory (invocation_entries caller instances)) events sources.
Proof.
  intros. destruct (checked_attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ H) as [initial [finished [_ [_ [Hcheck _]]]]].
  unfold check_finite_trace in Hcheck. apply Bool.andb_true_iff in Hcheck as [_ Htrace].
  eapply checked_trace_target_witness;exact Htrace.
Qed.
