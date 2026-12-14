(** Checked direct caller reads do not conflict with any checked program write. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref LaunchContext ThreadStep AccessEvents Trace EventCommutation Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl execution.StructuredControlFrame scheduling.InferredThreadReplay base.InputFacts collective.BlockPhaseConflicts.
Import ListNotations.
Definition inferred_read_event_origin parameters values reads event:=
 event_mode event=ReadAccess/\event_domain event=GlobalDomain/\
 exists environment id binding view,parameter_environment parameters values environment/\In id reads/\
 environment id=Some binding/\runtime_view_layout binding=Some view/\event_allocation event=view_allocation view.
Lemma direct_global_load_event:forall iw cfg context memory view args value event,
 view_space view=GlobalSpace->traced_memref_load iw cfg context memory view args=Returned(value,event)->event_domain event=GlobalDomain.
Proof.
 intros iw cfg context memory view args value event Global Trace.
 pose proof(traced_memref_load_result _ _ _ _ _ _ _ _ Trace)as Eval;unfold eval_memref_load in Eval.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Admit;cbn[bind_execution]in Eval;try discriminate.
 destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[allocation[Known[_[Space Rest]]]]].
 assert(Domain:allocation_domain allocation=GlobalDomain).
 { rewrite Global in Space;destruct(allocation_domain allocation);cbn in Space;congruence. }
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Trace)as[Valid[_[_[Identity RestEvent]]]].
 destruct Valid as[actual[Actual[EventDomain RestValid]]].
 rewrite Identity,Known in Actual;injection Actual as Same;subst actual;congruence.
Qed.
Theorem checked_traced_read_event_origin:forall iw cfg parameters schema values entries reads environment id binding memory context args value event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values environment->
 direct_read_view_parametersb parameters reads=true->In id reads->environment id=Some binding->
 traced_runtime_memref_load iw cfg context memory binding args=Returned(value,event)->
 inferred_read_event_origin parameters values reads event.
Proof.
 intros iw cfg parameters schema values entries reads environment id binding memory context args value event Contract Parameters Direct Member Known Load.
 destruct(checked_parameter_read_view _ _ _ _ _ _ _ _ _ Contract Parameters Direct Member)
 as[held[view[Binding[Layout[Global Valid]]]]];rewrite Known in Binding;injection Binding as Same;subst held.
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[descriptor[container[Descriptor[Recorded Converted]]]].
 rewrite Layout in Descriptor;injection Descriptor as Same;subst descriptor.
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Recorded)as[_[[Mode Read][_ [Identity Rest]]]].
 split;[exact Mode|];split;[eapply direct_global_load_event;[exact Global|exact Recorded]|].
 exists environment,id,binding,view;repeat split;assumption.
Qed.
Theorem checked_nested_thread_read_event_origin:forall parameters schema values entries owned root iw cfg context control memory event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 structured_control_frame root(inferred_write_environment parameters values owned)control->
 thread_access iw cfg context control memory=Returned(Some event)->event_mode event=ReadAccess->
 inferred_read_event_origin parameters values(region_read_view_ids root)event.
Proof.
 intros parameters schema values entries owned root iw cfg context control memory event Contract Direct Frame Access Read.
 destruct control as[expected types region environment rest|];[|discriminate].
 destruct Frame as[Part[[Parameters Owned]Parents]];destruct region as[kind ids|instruction following];[discriminate|].
 destruct instruction;cbn[thread_access]in Access;try discriminate.
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason]eqn:View;cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory binding args)as[[value recorded]|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   assert(Known:environment view=Some binding).
   { unfold lookup_runtime_view in View;destruct(environment view)as[held|]eqn:Known;cbn[bind_execution]in View;try discriminate;
     destruct held;try discriminate;injection View as Same;subst binding;reflexivity. }
   eapply checked_traced_read_event_origin;[exact Contract|exact Parameters|exact Direct| |exact Known|exact Load].
   eapply structured_part_inferred_read_views;[exact Part|cbn[region_read_view_ids];left;reflexivity].
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_binding environment value)as[stored|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory binding args stored)as[[final recorded]|reason| |reason|reason]eqn:Store;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Store)as[_[[Mode Effect]Other]];congruence.
Qed.
Theorem inferred_read_event_avoids_checked_write:forall iw cfg parameters schema values entries reads writes first second,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 inferred_read_write_separationb parameters schema reads writes=true->
 inferred_read_event_origin parameters values reads first->
 inferred_write_event_origin parameters values writes second->
 event_within_memory(listed_memory entries)first->
 (event_domain second=GlobalDomain->event_within_memory(listed_memory entries)second)->~byte_conflict first second.
Proof.
 intros iw cfg parameters schema values entries reads writes first second Contract Separate[Read[Global
 [environment[id[binding[view[Parameters[Member[Known[Layout Identity]]]]]]]]]]Write First Second Conflict.
 destruct Conflict as[Domain[Overlap Modes]].
 assert(Different:view_allocation view<>event_allocation second).
 { eapply checked_inferred_write_origin_avoids_read;
   [exact Contract|exact Parameters|exact Separate|exact Member|exact Known|exact Layout|exact Write|congruence]. }
 eapply separated_allocation_events_do_not_conflict;
 [eapply input_contract_memory_disjoint;exact Contract|rewrite Identity;exact Different|exact First|apply Second;congruence|].
 split;[exact Domain|split;assumption].
Qed.
