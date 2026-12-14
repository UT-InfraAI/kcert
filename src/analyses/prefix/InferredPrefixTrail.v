(** A completed prefix retains its remaining actual memory observations.
    Replaying one step removes the same observation from the reference trail. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace
 MemoryEquivalence MemoryTotality AddressBinding OperationalMemory OperationalReplay OperationalCommutation EventCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl execution.StructuredControlFrame collective.CollectiveInitializationFrame scheduling.ThreadFragmentContext collective.FragmentInternalProgress collective.IterationCollective.
From Kcert.Analyses Require Import scheduling.InferredThreadReplay prefix.InferredPrefixCursor.
Import ListNotations.

Inductive observed_thread_path iw cfg context:thread_control->byte_memory->thread_control->byte_memory->list byte_access_event->Prop:=
 |ObservedThreadDone:forall control memory,observed_thread_path iw cfg context control memory control memory[]
 |ObservedThreadStep:forall control memory next after final last observation events,
 step_thread iw cfg context control memory=Returned(next,after)->thread_access iw cfg context control memory=Returned observation->
 observed_thread_path iw cfg context next after final last events->
 observed_thread_path iw cfg context control memory final last(match observation with Some event=>event::events|None=>events end).

Theorem complete_prefix_has_observed_path:forall iw cfg context control memory final last,
 thread_execution iw cfg context control memory final last->exists events,observed_thread_path iw cfg context control memory final last events.
Proof.
 intros iw cfg context control memory final last Execution;induction Execution.
 - exists[];constructor.
 - destruct IHExecution as[events Path].
   destruct(step_thread_access_exists _ _ _ _ _ _ _ H)as[observation Access].
   eexists;econstructor;[exact H|exact Access|exact Path].
Qed.
Theorem observed_thread_path_reference:forall iw cfg context control memory final last events,
 observed_thread_path iw cfg context control memory final last events->reference_trace iw cfg memory(map MemoryEvent events)last.
Proof.
 intros iw cfg context control memory final last events Path;induction Path;[constructor|].
 destruct observation as[event|].
 - cbn[map];econstructor;[|exact IHPath].
   pose proof(proj1(thread_access_valid _ _ _ _ _ _ H0))as Valid.
   destruct(thread_access_effect _ _ _ _ _ _ _ _ H H0)as[[Same Read]|Write].
   + subst after;eapply ReferenceRead;[exact Valid|exact Read].
   + eapply ReferenceWrite;[exact Valid|exact Write].
 - pose proof(thread_silent_memory _ _ _ _ _ _ _ H H0)as Same;subst;exact IHPath.
Qed.
Theorem observed_thread_path_execution:forall iw cfg context control memory final last events,
 observed_thread_path iw cfg context control memory final last events->thread_execution iw cfg context control memory final last.
Proof.
 intros iw cfg context control memory final last events Path;induction Path;[constructor|econstructor;[exact H|exact IHPath]].
Qed.
Lemma observed_finished_path:forall iw cfg context memory final last events,
 observed_thread_path iw cfg context ThreadFinished memory final last events->events=[]/\final=ThreadFinished/\last=memory.
Proof.
 intros iw cfg context memory final last events Path;inversion Path;subst;[auto|].
 exfalso;eapply finished_thread_no_transition;eassumption.
Qed.
Lemma observed_prefix_boundary:forall iw cfg context control memory final last events,
 final<>ThreadFinished->fragment_internalb control=false->observed_thread_path iw cfg context control memory final last events->
 events=[]/\control=final.
Proof.
 intros iw cfg context control memory final last events Live Internal Path;inversion Path;subst;[auto|].
 pose proof(noninternal_step_finishes _ _ _ _ _ _ _ Internal H)as Equal;subst next.
 destruct(observed_finished_path _ _ _ _ _ _ _ H1)as[Empty[Finished Same]];contradiction.
Qed.
Definition write_trail events:=filter(fun event=>match event_mode event with WriteAccess=>true|ReadAccess=>false end)events.
Theorem reference_trace_write_projection:forall iw cfg events memory final,
 reference_trace iw cfg memory(map MemoryEvent events)final->reference_trace iw cfg memory(map MemoryEvent(write_trail events))final.
Proof.
 intros iw cfg events;induction events as[|event events IH];intros memory final Trace;[exact Trace|].
 destruct(reference_trace_cons_inv _ _ _ _ _ _ Trace)as[middle[Head Tail]].
 unfold write_trail;cbn[filter];destruct(event_mode event)eqn:Mode.
 - inversion Head as[m r Valid Read|m next w Valid Write|];subst.
   + apply IH;exact Tail.
   + destruct Write as[Write Rest];congruence.
 - cbn[map];econstructor;[exact Head|apply IH;exact Tail].
Qed.

Section Trail.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable initial:byte_memory.
Variable terminal:thread_control.
Let reads:=region_read_view_ids root.
Let writes:=inferred_parameter_write_ids parameters root.
Let P:=inferred_write_environment parameters values owned.
Inductive inferred_prefix_trail:list byte_access_event->thread_control->Prop:=
 |InferredPrefixTrail:forall events control reference final,
 inferred_prefix_memory root origin initial reference->structured_control_frame root P control->
 observed_thread_path iw cfg context control reference terminal final events->inferred_prefix_trail events control.
Hypothesis Contract:input_contract_valid iw cfg(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters reads=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema reads writes=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial.

Theorem inferred_prefix_trail_initial:forall events final,
 P origin->observed_thread_path iw cfg context(ThreadRunning YieldExit[]root origin FinishThread)initial terminal final events->
 inferred_prefix_trail events(ThreadRunning YieldExit[]root origin FinishThread).
Proof.
 intros events final Environment Path;econstructor;[| |exact Path].
 - split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
 - split;[constructor|split;[exact Environment|exact I]].
Qed.
Theorem inferred_prefix_trail_at_boundary:forall events control,
 terminal<>ThreadFinished->inferred_prefix_trail events control->fragment_internalb control=false->events=[]/\control=terminal.
Proof.
 intros events control Live Trail Internal;inversion Trail as[recorded active reference final Memory Frame Path];subst.
 eapply observed_prefix_boundary;[exact Live|exact Internal|exact Path].
Qed.
Theorem inferred_prefix_trail_cursor:forall events control,
 inferred_prefix_trail events control->exists remaining,
 inferred_prefix_cursor parameters values owned root origin iw cfg context initial terminal remaining control.
Proof.
 intros events control Trail;inversion Trail as[recorded active reference final Memory Frame Path];subst.
 destruct(thread_execution_finite_steps _ _ _ _ _ _ _(observed_thread_path_execution _ _ _ _ _ _ _ _ Path))as[count Run].
 exists count;econstructor;[exact Memory|exact Frame|exact Run].
Qed.
Theorem inferred_prefix_trail_enabled:forall events control memory,
 inferred_prefix_trail events control->control<>terminal->inferred_prefix_memory root origin initial memory->
 exists next after observation rest,step_thread iw cfg context control memory=Returned(next,after)/\
 thread_access iw cfg context control memory=Returned observation/\
 events=match observation with Some event=>event::rest|None=>rest end/\
 inferred_prefix_trail rest next/\inferred_prefix_memory root origin initial after.
Proof.
 intros events control memory Trail Different[Initialized Inputs].
 inversion Trail as[recorded active reference final[ReferenceInitialized ReferenceInputs]Frame Path];subst.
 inversion Path as[|active before next written last end_memory observation rest ReferenceStep ReferenceAccess Tail];subst;[contradiction|].
 assert(Headers:memory_headers_equal reference memory).
 { pose proof(initialized_extension_headers_equal _ _ ReferenceInitialized)as A.
   pose proof(initialized_extension_headers_equal _ _ Initialized)as B;intro id;rewrite <-(A id);apply B. }
 assert(Reads:fixed_views_memory_agree reads origin reference memory).
 { eapply fixed_views_memory_agree_trans;[exact ReferenceInputs|apply fixed_views_memory_agree_sym;exact Inputs]. }
 destruct(inferred_thread_step_replay _ _ _ _ _ _ _ _ _ _ _ _ _ Parameters Direct Frame Reads Headers ReferenceStep)
 as[after[recorded[Execute[Access ActualAccess]]]].
 rewrite ReferenceAccess in Access;injection Access as <-.
 destruct(inferred_thread_step_frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Contract Parameters Direct Separate Origin Frame Caller ReferenceInitialized ReferenceStep)
 as[NextInitialized NextInputs].
 destruct(inferred_thread_step_frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Contract Parameters Direct Separate Origin Frame Caller Initialized Execute)
 as[AfterInitialized AfterInputs].
 exists next,after,observation,rest;split;[exact Execute|];split;[exact ActualAccess|];split;[reflexivity|];split.
 - econstructor;[split;[exact NextInitialized|eapply fixed_views_memory_agree_trans;[exact NextInputs|exact ReferenceInputs]]| |exact Tail].
   eapply structured_control_step_frame;[apply inferred_write_environment_frame|eapply thread_step_checked_context;exact ReferenceStep|exact Frame|exact ReferenceStep].
 - split;[exact AfterInitialized|eapply fixed_views_memory_agree_trans;[exact AfterInputs|exact Inputs]].
Qed.
Theorem inferred_prefix_trail_follows_actual_step:forall events control memory next after observation,
 inferred_prefix_trail events control->control<>terminal->inferred_prefix_memory root origin initial memory->
 step_thread iw cfg context control memory=Returned(next,after)->thread_access iw cfg context control memory=Returned observation->
 exists rest,events=match observation with Some event=>event::rest|None=>rest end/\
 inferred_prefix_trail rest next/\inferred_prefix_memory root origin initial after.
Proof.
 intros events control memory next after observation Trail Different Memory Step Access.
 destruct(inferred_prefix_trail_enabled _ _ _ Trail Different Memory)as[active[final[recorded[rest[Run[Observe[Events[Next Final]]]]]]]].
 rewrite Step in Run;injection Run as <- <-;rewrite Access in Observe;injection Observe as <-;exists rest;auto.
Qed.
Theorem inferred_prefix_trail_writes_step:forall events control memory next after observation,
 inferred_prefix_trail events control->control<>terminal->inferred_prefix_memory root origin initial memory->
 step_thread iw cfg context control memory=Returned(next,after)->thread_access iw cfg context control memory=Returned observation->
 exists rest,write_trail events=match observation with
 |Some event=>match event_mode event with WriteAccess=>event::write_trail rest|ReadAccess=>write_trail rest end
 |None=>write_trail rest end/\inferred_prefix_trail rest next/\inferred_prefix_memory root origin initial after.
Proof.
 intros events control memory next after observation Trail Different Memory Step Access.
 destruct(inferred_prefix_trail_follows_actual_step _ _ _ _ _ _ Trail Different Memory Step Access)as[rest[Events[Next Final]]].
 exists rest;split;[rewrite Events;destruct observation as[event|];[unfold write_trail;cbn[filter];destruct(event_mode event);reflexivity|reflexivity]|auto].
Qed.
End Trail.
