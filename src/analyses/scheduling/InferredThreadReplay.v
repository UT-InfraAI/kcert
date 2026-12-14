(** A completed thread prefix supplies progress while peers change memory.
    Finite source checks retain input reads; headers retain store legality. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace
 MemoryEquivalence MemoryTotality AddressBinding OperationalMemory OperationalReplay.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl execution.StructuredControlFrame execution.StructuredInputReadEvents readonly.ReadonlyAllocationLocalTransport collective.CollectiveInitializationFrame.
Import ListNotations.

Theorem parameter_environments_agree_on_reads:forall parameters values views first second,
 direct_read_view_parametersb parameters views=true->parameter_environment parameters values first->parameter_environment parameters values second->
 forall id,In id views->first id=second id.
Proof.
 intros parameters values views first second Direct First Second id Member.
 unfold direct_read_view_parametersb in Direct;apply forallb_forall with(x:=id)in Direct;[|exact Member].
 destruct(find_read_view_parameter parameters id)as[position|]eqn:Found;[|discriminate].
 destruct(find_read_view_parameter_sound _ _ _ Found)as[ty[Position Memref]].
 destruct(First _ _ _ Position)as[a[A EnvA]],(Second _ _ _ Position)as[b[B EnvB]].
 rewrite A in B;injection B as Equal;subst b;congruence.
Qed.
Theorem fixed_views_agreement_under_equal_bindings:forall views first second before after,
 (forall id,In id views->first id=second id)->fixed_views_memory_agree views first before after->
 fixed_views_memory_agree views second before after.
Proof. intros views first second before after Equal Frame id binding view Member Known Layout;apply(Frame id binding view Member);[rewrite Equal;assumption|exact Layout]. Qed.

Lemma read_event_one_allocation:forall iw cfg first second event,
 one_allocation_agreement first second(event_allocation event)->read_event_effect iw cfg first event->read_event_effect iw cfg second event.
Proof.
 intros iw cfg first second event Agree[Read[allocation[Known[Bytes Value]]]].
 unfold one_allocation_agreement in Agree;rewrite Known in Agree.
 destruct(second(event_allocation event))as[actual|]eqn:Now;[|contradiction].
 destruct Agree as[Header Cells];split;[exact Read|];exists actual;split;[exact Now|];split;[|exact Value].
 rewrite <-(read_bytes_extensional(storage_bytes(event_width event))(allocation_cells allocation)(allocation_cells actual)(event_offset event)
 ltac:(intros address Range;apply Cells));exact Bytes.
Qed.

Lemma structured_part_inferred_read_views:forall child root,
 structured_region_part child root->incl(region_read_view_ids child)(region_read_view_ids root).
Proof.
 intros child root Part;induction Part;intros view Member;cbn[region_read_view_ids];try exact Member.
 - apply in_or_app;right;apply IHPart;exact Member.
 - apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;right;apply IHPart;exact Member.
Qed.

Theorem inferred_thread_read_observation:forall parameters values owned root origin iw cfg context control first second event,
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 structured_control_frame root(inferred_write_environment parameters values owned)control->
 fixed_views_memory_agree(region_read_view_ids root)origin first second->
 thread_access iw cfg context control first=Returned(Some event)->event_mode event=ReadAccess->
 read_event_effect iw cfg second event.
Proof.
 intros parameters values owned root origin iw cfg context control first second event Parameters Direct Frame Memory Access Read.
 destruct control as[expected types region environment rest|];[|discriminate].
 destruct Frame as[Part[[Local Owned]Parents]];destruct region as[kind ids|instruction following];[discriminate|].
 destruct instruction;cbn[thread_access]in Access;try discriminate.
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason]eqn:View;cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)first binding args)as[[value recorded]|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[descriptor[container[Layout[Recorded Converted]]]].
   destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Recorded)as[_[Effect[_[Identity Other]]]].
   assert(Member:In view(region_read_view_ids root)).
   { eapply structured_part_inferred_read_views;[exact Part|cbn[region_read_view_ids];left;reflexivity]. }
   assert(Known:environment view=Some binding).
   { unfold lookup_runtime_view in View;destruct(environment view)as[held|]eqn:Known;cbn[bind_execution]in View;try discriminate;
     destruct held;try discriminate;injection View as Same;subst binding;reflexivity. }
   eapply read_event_one_allocation;[rewrite Identity|exact Effect].
   apply(Memory view binding descriptor Member);[rewrite(parameter_environments_agree_on_reads _ _ _ _ _ Direct Parameters Local _ Member);exact Known|exact Layout].
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_binding environment value)as[stored|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_store iw cfg(execution_access_context context)first binding args stored)as[[final recorded]|reason| |reason|reason]eqn:Store;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Store)as[_[[Mode Effect]Other]];congruence.
Qed.

Theorem inferred_thread_step_replay:forall parameters values owned root origin iw cfg context control first second next final,
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 structured_control_frame root(inferred_write_environment parameters values owned)control->
 fixed_views_memory_agree(region_read_view_ids root)origin first second->memory_headers_equal first second->
 step_thread iw cfg context control first=Returned(next,final)->
 exists after observation,step_thread iw cfg context control second=Returned(next,after)/\
 thread_access iw cfg context control first=Returned observation/\thread_access iw cfg context control second=Returned observation.
Proof.
 intros parameters values owned root origin iw cfg context control first second next final Parameters Direct Frame Memory Headers Step.
 destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[observation Access].
 assert(Read:read_observation_holds iw cfg second observation).
 { destruct observation as[event|];[|exact I];intro Mode;eapply inferred_thread_read_observation;eassumption. }
 destruct(step_thread_replay _ _ _ _ _ _ _ _ _ Headers Step Access Read)as[after[Execute Recorded]].
 exists after,observation;auto.
Qed.

Theorem inferred_thread_step_frames:forall parameters schema values entries owned root origin iw cfg context initial control memory next final,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->
 structured_control_frame root(inferred_write_environment parameters values owned)control->
 caller_allocations_present entries initial->memory_initialized_extension initial memory->
 step_thread iw cfg context control memory=Returned(next,final)->
 memory_initialized_extension initial final/\fixed_views_memory_agree(region_read_view_ids root)origin final memory.
Proof.
 intros parameters schema values entries owned root origin iw cfg context initial control memory next final
 Contract Parameters Direct Separate Origin Frame Caller Initialized Step.
 destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[observation Access].
 destruct observation as[event|].
 - destruct(thread_access_effect _ _ _ _ _ _ _ _ Step Access)as[[Same Effect]|Effect].
   + subst final;split;[exact Initialized|apply fixed_views_memory_agree_refl].
   + assert(Valid:event_valid iw cfg memory event)by(exact(proj1(thread_access_valid _ _ _ _ _ _ Access))).
     assert(Role:inferred_write_event_origin parameters values(inferred_parameter_write_ids parameters root)event).
     { eapply checked_nested_thread_store_origin;[exact Origin|exact Frame|exact Access|exact(proj1 Effect)]. }
     split;[eapply memory_initialized_extension_trans;[exact Initialized|eapply actual_write_effect_initialized_extension;exact Effect]|].
     intros id binding view Member Known Layout.
     destruct(checked_parameter_read_view _ _ _ _ _ _ _ _ _ Contract Parameters Direct Member)
      as[actual[descriptor[Binding[Descriptor[Global[Admit[allocation[Allocation Live]]]]]]]].
     rewrite Known in Binding;injection Binding as Same;subst actual;rewrite Layout in Descriptor;injection Descriptor as Same;subst descriptor.
     destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[original[Original[_[Space Rest]]]]].
     assert(Domain:allocation_domain original=GlobalDomain).
     { rewrite Global in Space;destruct(allocation_domain original);cbn in Space;congruence. }
     destruct(initialized_extension_keeps_global _ _ _ _ Initialized(Caller _ _ Original)Domain)as[before[Before BeforeDomain]].
     assert(Kept:final(view_allocation view)=memory(view_allocation view)).
     { eapply inferred_reference_trace_keeps_read_allocation with(events:=[MemoryEvent event]);
       [exact Contract|exact Parameters|exact Separate|exact Member|exact Known|exact Layout|
        constructor;[intro Write;exact Role|constructor]|
        econstructor;[eapply ReferenceWrite;[exact Valid|exact Effect]|constructor]|exact Before|exact BeforeDomain]. }
     unfold one_allocation_agreement;rewrite Kept,Before;apply allocation_equiv_refl.
 - pose proof(thread_silent_memory _ _ _ _ _ _ _ Step Access)as Same;subst final;split;[exact Initialized|apply fixed_views_memory_agree_refl].
Qed.
