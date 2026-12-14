(** Completed local prefix witnesses initialize delayed publication queues.
    The source-derived local fusion law supplies the actual paths. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace MemoryEquivalence Interleaving.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail execution.PendingWriteFrame scheduling.PendingOwnerQueue.
Import ListNotations.
Record prefix_initialization_entry:={
 prefix_execution_context:thread_execution_context;
 prefix_initial_control:thread_control;
 prefix_terminal_control:thread_control
}.
Definition prefix_entry_owner entry:=execution_access_context(prefix_execution_context entry).
Inductive observed_prefix_initialization iw cfg:
 list prefix_initialization_entry->byte_memory->byte_memory->list(list byte_access_event)->Prop:=
| PrefixInitializationEmpty:forall memory,observed_prefix_initialization iw cfg[]memory memory[]
| PrefixInitializationCons:forall entry entries memory middle final events trails,
 observed_thread_path iw cfg(prefix_execution_context entry)(prefix_initial_control entry)memory(prefix_terminal_control entry)middle events->
 observed_prefix_initialization iw cfg entries middle final trails->
 observed_prefix_initialization iw cfg(entry::entries)memory final(events::trails).
Definition initial_pending_publications trails:=concat(map write_trail trails).

Theorem observed_path_access_owner:forall iw cfg context control memory terminal final events,
 observed_thread_path iw cfg context control memory terminal final events->
 Forall(fun event=>event_owner event=execution_access_context context)events.
Proof.
 intros iw cfg context control memory terminal final events Path;induction Path;[constructor|].
 destruct observation as[event|];[constructor;[exact(proj2(thread_access_valid _ _ _ _ _ _ H0))|exact IHPath]|exact IHPath].
Qed.
Lemma write_trail_modes:forall events,Forall(fun event=>event_mode event=WriteAccess)(write_trail events).
Proof.
 intro events;unfold write_trail;apply Forall_forall;intros event Member;apply filter_In in Member as[Member Mode];destruct(event_mode event);discriminate||reflexivity.
Qed.
Theorem prefix_initialization_reference:forall iw cfg entries memory final trails,
 observed_prefix_initialization iw cfg entries memory final trails->
 reference_trace iw cfg memory(map MemoryEvent(initial_pending_publications trails))final.
Proof.
 intros iw cfg entries memory final trails Initialized;induction Initialized;[constructor|].
 cbn[initial_pending_publications map concat];rewrite map_app.
 eapply reference_trace_append;[eapply reference_trace_write_projection;eapply observed_thread_path_reference;exact H|exact IHInitialized].
Qed.
Theorem prefix_initialization_pending_frame:forall iw cfg entries memory final trails,
 observed_prefix_initialization iw cfg entries memory final trails->
 pending_write_frame iw cfg(initial_pending_publications trails)memory final.
Proof.
 intros iw cfg entries memory final trails Initialized;split.
 - unfold initial_pending_publications;apply Forall_forall;intros event Member.
   apply in_concat in Member as[events[Selected Member]];apply in_map_iff in Selected as[trail[<- Selected]].
   exact(proj1(Forall_forall _ _)(write_trail_modes trail)event Member).
 - exists final;split;[eapply prefix_initialization_reference;exact Initialized|apply byte_memory_equiv_refl].
Qed.
Theorem prefix_initialization_owners:forall iw cfg entries memory final trails,
 observed_prefix_initialization iw cfg entries memory final trails->
 Forall2(fun entry events=>Forall(fun event=>event_owner event=prefix_entry_owner entry)events)entries trails.
Proof.
 intros iw cfg entries memory final trails Initialized;induction Initialized;constructor;[|exact IHInitialized].
 eapply observed_path_access_owner;exact H.
Qed.
Lemma pending_owner_queue_app:forall owner first second,
 pending_owner_queue owner(first++second)=pending_owner_queue owner first++pending_owner_queue owner second.
Proof. intros;apply filter_app. Qed.
Lemma pending_owner_queue_owned:forall owner events,
 Forall(fun event=>event_owner event=owner)events->pending_owner_queue owner(write_trail events)=write_trail events.
Proof.
 intros owner events Owned;unfold pending_owner_queue.
 assert(Keep:forall selected,Forall(fun event=>owner_eqb owner(event_owner event)=true)selected->
  filter(fun event=>owner_eqb owner(event_owner event))selected=selected).
 { intros selected All;induction All;[reflexivity|cbn[filter];rewrite H,IHAll;reflexivity]. }
 apply Keep;apply Forall_forall;intros event Member;apply filter_In in Member as[Member Mode].
 apply owner_eqb_spec;symmetry;apply(proj1(Forall_forall _ _)Owned event Member).
Qed.
Lemma initial_pending_owner_present:forall entries trails owner,
 Forall2(fun entry events=>Forall(fun event=>event_owner event=prefix_entry_owner entry)events)entries trails->
 ~In owner(map prefix_entry_owner entries)->pending_owner_queue owner(initial_pending_publications trails)=[].
Proof.
 intros entries trails owner Owners;induction Owners;intros Absent;[reflexivity|].
 cbn[initial_pending_publications map concat];rewrite pending_owner_queue_app.
 rewrite pending_owner_queue_none.
 - change(pending_owner_queue owner(initial_pending_publications l')=[]).
   apply IHOwners;intro Member;apply Absent;right;exact Member.
 - intros event Member;unfold write_trail in Member;apply filter_In in Member as[Member Mode].
   pose proof(proj1(Forall_forall _ _)H event Member)as Own;intro Equal;apply Absent;left;congruence.
Qed.
Theorem distinct_prefix_initialization_queues_with_prefix:forall entries trails,
 Forall2(fun entry events=>Forall(fun event=>event_owner event=prefix_entry_owner entry)events)entries trails->
 NoDup(map prefix_entry_owner entries)->forall prefix,
 Forall(fun event=>~In(event_owner event)(map prefix_entry_owner entries))prefix->
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(prefix++initial_pending_publications trails)=write_trail events)entries trails.
Proof.
 intros entries trails Owners;induction Owners;intros Distinct prefix Outside;[constructor|].
 inversion Distinct as[|owner owners Absent Tail];subst;constructor.
 - rewrite pending_owner_queue_app.
   rewrite(pending_owner_queue_none prefix(prefix_entry_owner x)).
   + cbn[initial_pending_publications map concat];rewrite pending_owner_queue_app,(pending_owner_queue_owned _ _ H).
     change(write_trail y++pending_owner_queue(prefix_entry_owner x)(initial_pending_publications l')=write_trail y).
     rewrite(initial_pending_owner_present _ _ _ Owners Absent),app_nil_r;reflexivity.
   + intros event Member Equal;apply(proj1(Forall_forall _ _)Outside event Member);left;congruence.
 - replace(prefix++initial_pending_publications(y::l'))with((prefix++write_trail y)++initial_pending_publications l')
    by(cbn[initial_pending_publications map concat];symmetry;apply app_assoc).
   apply IHOwners;[exact Tail|].
   apply Forall_app;split.
   + apply Forall_forall;intros event Member Inside;apply(proj1(Forall_forall _ _)Outside event Member);right;exact Inside.
   + apply Forall_forall;intros event Member Inside;apply Absent.
     unfold write_trail in Member;apply filter_In in Member as[Member Mode].
     pose proof(proj1(Forall_forall _ _)H event Member)as Own;rewrite<-Own;exact Inside.
Qed.
Theorem distinct_prefix_initialization_queues:forall iw cfg entries memory final trails,
 observed_prefix_initialization iw cfg entries memory final trails->NoDup(map prefix_entry_owner entries)->
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications trails)=write_trail events)entries trails.
Proof.
 intros iw cfg entries memory final trails Initialized Distinct.
 eapply distinct_prefix_initialization_queues_with_prefix with(prefix:=[]);
 [eapply prefix_initialization_owners;exact Initialized|exact Distinct|constructor].
Qed.

From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames memory.InferredWriteOrigins prefix.InferredPrefixCursor execution.StructuredControlFrame execution.IterationControl.
Section InferredInitialization.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable initial:byte_memory.
Hypothesis Contract:input_contract_valid iw cfg(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters(region_read_view_ids root)=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial.
Hypothesis Environment:inferred_write_environment parameters values owned origin.
Definition inferred_initialization_entry entry:Prop:=
 prefix_initial_control entry=ThreadRunning YieldExit[]root origin FinishThread.
Definition initialized_entry_trail entry events:Prop:=
 inferred_prefix_trail parameters values owned root origin iw cfg(prefix_execution_context entry)initial
  (prefix_terminal_control entry)events(prefix_initial_control entry).
Theorem inferred_prefix_initialization_trails:forall plans memory final trails,
 observed_prefix_initialization iw cfg plans memory final trails->
 Forall inferred_initialization_entry plans->inferred_prefix_memory root origin initial memory->
 Forall2 initialized_entry_trail plans trails/\inferred_prefix_memory root origin initial final.
Proof.
 intros plans memory final trails Initialized;induction Initialized;intros Shapes Memory;[split;[constructor|exact Memory]|].
 inversion Shapes as[|entry0 rest Shape RestShapes];subst.
 assert(Frame:structured_control_frame root(inferred_write_environment parameters values owned)(prefix_initial_control entry)).
 { unfold inferred_initialization_entry in Shape;rewrite Shape;split;[constructor|split;[exact Environment|exact I]]. }
 assert(Trail:initialized_entry_trail entry events).
 { unfold initialized_entry_trail;econstructor;[exact Memory|exact Frame|exact H]. }
 destruct(thread_execution_finite_steps _ _ _ _ _ _ _(observed_thread_path_execution _ _ _ _ _ _ _ _ H))as[count Run].
 assert(Cursor:inferred_prefix_cursor parameters values owned root origin iw cfg(prefix_execution_context entry)initial
  (prefix_terminal_control entry)(count+0)(prefix_initial_control entry)).
 { rewrite Nat.add_0_r;econstructor;[exact Memory|exact Frame|exact Run]. }
 pose proof(proj2(inferred_prefix_cursor_follows_actual_prefix parameters schema values entries owned root origin iw cfg
  (prefix_execution_context entry)initial(prefix_terminal_control entry)Contract Parameters Direct Separate Origin Caller
  count 0(prefix_initial_control entry)memory(prefix_terminal_control entry)middle Cursor Memory Run))as Middle.
 destruct(IHInitialized RestShapes Middle)as[Later Last];split;[constructor;assumption|exact Last].
Qed.
Theorem inferred_complete_prefix_initialization:forall plans memory final trails,
 observed_prefix_initialization iw cfg plans memory final trails->
 Forall inferred_initialization_entry plans->NoDup(map prefix_entry_owner plans)->
 inferred_prefix_memory root origin initial memory->
 pending_write_frame iw cfg(initial_pending_publications trails)memory final/\
 Forall2 initialized_entry_trail plans trails/\
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications trails)=write_trail events)plans trails/\
 inferred_prefix_memory root origin initial final.
Proof.
 intros plans memory final trails Initialized Shapes Distinct Memory.
 destruct(inferred_prefix_initialization_trails _ _ _ _ Initialized Shapes Memory)as[Trails Final].
 split;[eapply prefix_initialization_pending_frame;exact Initialized|];split;[exact Trails|];split;
 [eapply distinct_prefix_initialization_queues;[exact Initialized|exact Distinct]|exact Final].
Qed.
End InferredInitialization.
