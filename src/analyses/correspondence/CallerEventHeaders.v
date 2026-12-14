(** Actual caller access ranges follow the original checked allocation headers. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref AccessEvents MemoryEquivalence MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames base.InputFacts collective.BlockPhaseConflicts base.ContractArguments.
From Kcert.Analyses Require Import execution.InferredReadEvents.
Import ListNotations.
Theorem initialized_caller_event_within_original:forall entries initial current event,
 caller_allocations_present entries initial->memory_initialized_extension initial current->event_within_memory current event->
 (exists allocation,listed_memory entries(event_allocation event)=Some allocation)->event_within_memory(listed_memory entries)event.
Proof.
 intros entries initial current event Caller Extension[actual[Actual[Live[Domain[Base[Lower Upper]]]]]][original Known].
 specialize(Extension(event_allocation event));rewrite(Caller _ _ Known),Actual in Extension;destruct Extension as[Header Cells].
 destruct original as[od ob os ol or ow oc],actual as[ad ab az al ar aw ac];unfold allocation_header in Header;cbn in Header.
 inversion Header;subst;exists{|allocation_domain:=ad;allocation_base:=ab;allocation_size:=az;allocation_live:=al;
 allocation_readable:=ar;allocation_writable:=aw;allocation_cells:=oc|};repeat split;assumption.
Qed.
Theorem contract_argument_view_allocation_exists:forall iw cfg signature schema values entries position view,
 input_contract_valid iw cfg signature schema values entries->argument_view values position=Some view->
 exists allocation,listed_memory entries(view_allocation view)=Some allocation.
Proof.
 intros iw cfg signature schema values entries position view Contract Argument;unfold argument_view in Argument.
 destruct(nth_error values position)as[binding|]eqn:Value;[|discriminate].
 pose proof(input_contract_caller_binding _ _ _ _ _ _ _ _ Contract Value)as Valid.
 destruct binding;try discriminate;injection Argument as Same;subst view;destruct Valid as[_[_[allocation[Known Live]]]];eauto.
Qed.
Theorem inferred_read_event_within_original:forall iw cfg parameters schema values entries reads initial current event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->direct_read_view_parametersb parameters reads=true->
 caller_allocations_present entries initial->memory_initialized_extension initial current->event_valid iw cfg current event->
 inferred_read_event_origin parameters values reads event->event_within_memory(listed_memory entries)event.
Proof.
 intros iw cfg parameters schema values entries reads initial current event Contract Direct Caller Initialized Valid
 [Read[Global[environment[id[binding[view[Parameters[Member[Known[Layout Identity]]]]]]]]]].
 eapply initialized_caller_event_within_original;[exact Caller|exact Initialized|eapply valid_event_within_memory;exact Valid|].
 rewrite Identity.
 destruct(checked_parameter_read_view _ _ _ _ _ _ _ _ _ Contract Parameters Direct Member)
 as[actual[descriptor[Binding[Descriptor[Space[Admit[allocation[Present Live]]]]]]]].
 rewrite Known in Binding;injection Binding as Same;subst actual;rewrite Layout in Descriptor;injection Descriptor as Same;subst descriptor;eauto.
Qed.
Theorem inferred_write_event_within_original:forall iw cfg parameters schema values entries writes initial current event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->caller_allocations_present entries initial->
 memory_initialized_extension initial current->event_valid iw cfg current event->
 inferred_write_event_origin parameters values writes event->event_domain event=GlobalDomain->event_within_memory(listed_memory entries)event.
Proof.
 intros iw cfg parameters schema values entries writes initial current event Contract Caller Initialized Valid Origin Global.
 destruct Origin as[Other|[id[position[view[Member[Found[Argument Identity]]]]]]];[contradiction|].
 eapply initialized_caller_event_within_original;[exact Caller|exact Initialized|eapply valid_event_within_memory;exact Valid|].
 rewrite Identity;eapply contract_argument_view_allocation_exists;eassumption.
Qed.
Theorem checked_original_caller_read_write_nonconflicting:forall iw cfg parameters schema values entries reads writes
 initial first_memory second_memory first second,
 input_contract_valid iw cfg(map snd parameters)schema values entries->direct_read_view_parametersb parameters reads=true->
 inferred_read_write_separationb parameters schema reads writes=true->caller_allocations_present entries initial->
 memory_initialized_extension initial first_memory->memory_initialized_extension initial second_memory->
 event_valid iw cfg first_memory first->event_valid iw cfg second_memory second->
 inferred_read_event_origin parameters values reads first->inferred_write_event_origin parameters values writes second->~Ordering.byte_conflict first second.
Proof.
 intros iw cfg parameters schema values entries reads writes initial first_memory second_memory first second
 Contract Direct Separate Caller FirstInit SecondInit FirstValid SecondValid Read Write.
 eapply inferred_read_event_avoids_checked_write;[exact Contract|exact Separate|exact Read|exact Write| |].
 - eapply inferred_read_event_within_original;[exact Contract|exact Direct|exact Caller|exact FirstInit|exact FirstValid|exact Read].
 - intro Global;eapply inferred_write_event_within_original;[exact Contract|exact Caller|exact SecondInit|exact SecondValid|exact Write|exact Global].
Qed.
