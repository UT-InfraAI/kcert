(** * Grouped ownership connected to actual native-model byte accesses.
    Caller provenance covers arbitrary read indices. Affine store provenance
    covers output positions in each owner's row. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality AddressBinding LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace Ordering SingleThread OperationalCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationFootprints execution.IterationControl collective.IterationCollective prefix.PurePrefix memory.IndexProvenance affine.AffineAccessFootprints execution.StructuredFootprints admission.ArgumentAdmission execution.ParameterFactFrame mapping.OutputFoldAccess memory.GroupedIndexOwnership memory.GroupedAccessPlan collective.GroupedCollectiveOwnership.
Import ListNotations.
Open Scope Z_scope.

Theorem grouped_owned_access_frame : forall iw cfg context parameters values prefix initial lower upper step induction body
    owner stride control memory event,
  forallb pure_prefix_instruction prefix=true ->
  iteration_control_owned iw context parameters values prefix initial lower upper step induction body owner stride control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists round parent bound local instruction following,
    0<=round /\ parameter_environment parameters values parent /\ iteration_environment parameters values induction (owner+round*stride) local /\
    iteration_instruction_in instruction body /\
    control=ThreadRunning YieldExit [] (RegionDo instruction following) local
      (ResumeLoop (iteration_resume parent induction body (owner+round*stride) bound stride) FinishThread).
Proof.
  intros iw cfg context parameters values prefix initial lower upper step induction body owner stride control memory event
    Hprefix Howned E.
  destruct Howned as [done remaining env Ep Eenv|parent suffix local round bound Hr Hp Hsuffix Hlocal|env|].
  - destruct remaining as [|instruction rest].
    + unfold iteration_prefix_region,iteration_loop_region in E;cbn [fold_right thread_access] in E;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hrest];cbn in Hrest.
        apply Bool.andb_true_iff in Hrest;exact (proj1 Hrest). }
      unfold iteration_prefix_region in E;cbn [fold_right thread_access] in E.
      destruct instruction;cbn in Hpure,E;try discriminate.
  - destruct suffix as [kind ids|instruction following];[cbn [thread_access] in E;discriminate|].
    exists round,parent,bound,local,instruction,following.
    split;[exact Hr|];split;[exact Hp|];split;[exact Hlocal|];split;[eapply iteration_suffix_member;exact Hsuffix|reflexivity].
  - cbn [thread_access] in E;discriminate.
  - cbn [thread_access] in E;discriminate.
Qed.
Lemma iteration_member_structured : forall instruction body,
  iteration_instruction_in instruction body -> In instruction (structured_instructions body).
Proof.
  intros instruction body;induction body as [kind ids|head following IH];cbn;intros H;[contradiction|].
  destruct H as [->|H];[left;reflexivity|right;apply in_or_app;right;apply IH;exact H].
Qed.
Lemma grouped_caller_event : forall iw cfg parameters schema values entries body footprints instruction following context expected types env rest memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries -> caller_region_footprints parameters body=Some footprints ->
  iteration_instruction_in instruction body -> parameter_environment parameters values env ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ caller_event_matches values footprint event.
Proof.
  intros iw cfg parameters schema values entries body footprints instruction following context expected types env rest memory event
    Hi Hquery Hmember Henv E.
  destruct (caller_instructions_footprints_member parameters (structured_instructions body) footprints instruction Hquery
    (iteration_member_structured _ _ Hmember)) as [local [Elocal Hin]].
  destruct (caller_instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Elocal Henv E) as [footprint [Hfoot Hmatch]].
  exists footprint;split;[apply Hin;exact Hfoot|exact Hmatch].
Qed.
Lemma actual_write_store_instruction : forall iw cfg context expected types instruction following env rest memory event,
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  event_mode event=WriteAccess -> exists view value indices,instruction=StoreInstruction view value indices.
Proof.
  intros iw cfg context expected types instruction following env rest memory event E Hwrite.
  destruct instruction;cbn [thread_access] in E;try discriminate.
  - destruct (lookup_runtime_view _ _) as [binding|r| |r|r];cbn [bind_execution] in E;try discriminate.
    destruct (lookup_scalars _ _) as [arguments|r| |r|r];cbn [bind_execution] in E;try discriminate.
    destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value actual]|r| |r|r] eqn:Eevent;
      cbn [bind_execution] in E;try discriminate;inversion E;subst actual.
    destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [Etrace Evalue]]]].
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as [_ [[Hmode Hmode_rest] Hremaining]];congruence.
  - eexists _,_,_;reflexivity.
Qed.
Theorem grouped_participant_access_origins : forall settings parameters schema values entries facts prefix initial lower upper step induction body owner stride plan
    thread memory event,
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits settings)) (settings_memory settings) schema 0 parameters=Some facts ->
  forallb pure_prefix_instruction prefix=true -> check_grouped_access_plan parameters induction prefix body=Some plan ->
  grouped_capacity_check (launch_index_width (settings_limits settings)) facts upper plan=true ->
  grouped_participant_owned settings parameters values prefix initial lower upper step induction body owner stride thread ->
  collective_access settings thread memory=Returned (Some event) ->
  exists context round,
    thread_context (collective_thread thread)=context /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\ 0<=round /\
    (exists footprint,In footprint (grouped_plan_callers plan) /\ caller_event_matches values footprint event) /\
    (event_mode event=WriteAccess -> exists footprint,In footprint (grouped_plan_writes plan) /\
      iteration_event_matches values (affine_value (affine_access_expression footprint) (owner context+round*stride) 0)
        (affine_access_slot footprint) event).
Proof.
  intros settings parameters schema values entries facts prefix initial lower upper step induction body owner stride plan thread memory event
    Hi Ederive Hprefix Hplan Hcapacity Howned E.
  destruct Howned as [context [control [Et [Hcontext [Hcontrol Hindices]]]]];subst thread.
  change (thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) control memory=Returned (Some event)) in E.
  destruct (grouped_owned_access_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix Hcontrol E)
    as [round [parent [high [local [instruction [following [Hr [Hparent [Hlocal [Hmember Ec]]]]]]]]]];subst control.
  destruct (checked_grouped_access_plan _ _ _ _ _ Hplan) as [Hbody [Hwidth [Hwrites [Hcallers Hpositions]]]].
  destruct (grouped_caller_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hcallers Hmember (proj1 Hlocal) E)
    as [caller [Hcaller Hmatch]].
  exists context,round;split;[reflexivity|];split;[exact Hcontext|];split;[exact Hr|];split.
  - exists caller;auto.
  - intros Hwrite.
    destruct (actual_write_store_instruction _ _ _ _ _ _ _ _ _ _ _ E Hwrite) as [view [value [indices ->]]].
    destruct (grouped_active_affine_facts _ _ _ _ _ _ _ _ _ _ _ _ _ Hindices)
      as [done [row [Ebody [Erow [Hrow [Hcache Hfacts]]]]]].
    assert (Er:row=owner context+round*stride).
    { rewrite Erow;cbn [iteration_resume loop_next_index];ring. }
    subst row;rewrite Er in Hfacts,Hrow.
    cbn [iteration_resume loop_upper loop_parent resume_environment] in Hrow,Hcache.
    assert (Hcap:high*grouped_plan_width plan<=scalar_modulus (launch_index_width (settings_limits settings)) Index).
    { eapply grouped_cached_capacity with (ctx:=execution_access_context (PhysicalContext (settings_limits settings) context));[exact Hcapacity| |exact Hcache|lia].
      eapply caller_parameter_facts_frame;[exact Hi|exact Ederive|exact Hparent]. }
    eapply output_fold_store_event_at_prefix;[exact Hi|exact Ebody|exact Hwrites|exact (proj1 Hlocal)|exact Hfacts| |exact E].
    intros footprint Hin;eapply grouped_write_range;[exact Hplan|exact Hin|exact Hrow|exact Hcap].
Qed.
