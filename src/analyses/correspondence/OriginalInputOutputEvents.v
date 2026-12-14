(** Original input/output event classes are derived from immutable caller
    arguments and existing checked separation. Native scratch is permitted. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering AddressBinding FiniteMemory
 MemoryEquivalence OperationalMemory ReferenceVisibility.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import memory.DirectParameterReadFraming base.InputFacts execution.IterationControl execution.IterationFootprints execution.IterationIndependence readonly.ReadonlyPrefixReadSetTransport memory.NumericalOutputStore collective.BlockPhaseConflicts prefix.PrefixExecution.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import correspondence.OwnedOriginalEntryAgreement.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses Require Import correspondence.OriginalPrefixCallerProjection.
Import ListNotations.

Definition original_input_allocation_ids parameters values instructions:=
 flat_map(fun id=>match find_iteration_view parameters id with
 |Some(position,_,_)=>match argument_view values position with Some view=>[view_allocation view]|None=>[]end
 |None=>[]end)(readonly_prefix_views instructions).

Lemma original_input_allocation_origin:forall parameters values instructions allocation,
 In allocation(original_input_allocation_ids parameters values instructions)->
 exists id position width extent view,In id(readonly_prefix_views instructions) /\
 find_iteration_view parameters id=Some(position,width,extent) /\
 argument_view values position=Some view /\allocation=view_allocation view.
Proof.
 intros parameters values instructions allocation Member;unfold original_input_allocation_ids in Member;
 apply in_flat_map in Member as[id[ViewMember AllocationMember]].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|contradiction].
 destruct(argument_view values position)as[view|]eqn:Argument;[|contradiction].
 destruct AllocationMember as[<-|[]];exists id,position,width,extent,view;auto.
Qed.

Theorem checked_original_input_output_allocations_separated:forall iw cfg signature schema values entries parameters output output_view instructions,
 input_contract_valid iw cfg signature schema values entries ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 ~In(view_allocation output_view)(original_input_allocation_ids parameters values instructions).
Proof.
 intros iw cfg signature schema values entries parameters output output_view instructions Contract Output Checked Member.
 destruct(original_input_allocation_origin _ _ _ _ Member)as[id[position[width[extent[view[ViewMember[Found[Argument Equal]]]]]]]].
 unfold direct_parameter_reads_separatedb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact ViewMember].
 rewrite Found in Checked;apply iteration_separation_check_sound in Checked as[Forward|Reverse].
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Forward)as[first[second[A[B Different]]]].
   cbn in A,B;rewrite Argument in A;inversion A;subst first;rewrite Output in B;inversion B;subst second;congruence.
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Reverse)as[first[second[A[B Different]]]].
   cbn in A,B;rewrite Output in A;inversion A;subst first;rewrite Argument in B;inversion B;subst second;congruence.
Qed.

Lemma caller_argument_view_valid:forall iw cfg signature schema values entries position view,
 input_contract_valid iw cfg signature schema values entries ->argument_view values position=Some view ->
 caller_view_valid iw cfg(listed_memory entries)view.
Proof.
 intros iw cfg signature schema values entries position view Contract Argument.
 destruct Contract as[_[_[_[Callers _]]]];unfold argument_view in Argument.
 destruct(nth_error values position)as[binding|]eqn:Value;[|discriminate].
 apply Forall_forall with(x:=binding)in Callers;[|eapply nth_error_In;exact Value].
 destruct binding;try discriminate;inversion Argument;subst view;exact Callers.
Qed.
Lemma caller_argument_allocation_member:forall iw cfg signature schema values entries position view,
 input_contract_valid iw cfg signature schema values entries ->argument_view values position=Some view ->
 existsb(fun entry=>Nat.eqb(view_allocation view)(entry_identity entry))entries=true.
Proof.
 intros iw cfg signature schema values entries position view Contract Argument.
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Argument)as[_[_[allocation[Known Live]]]].
 destruct(lookup_allocation_entry _ _ _ Known)as[entry[Member[Identity Object]]].
 apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity].
Qed.
Theorem original_input_allocations_are_caller:forall iw cfg signature schema values entries parameters instructions allocation,
 input_contract_valid iw cfg signature schema values entries ->
 In allocation(original_input_allocation_ids parameters values instructions)->
 existsb(fun entry=>Nat.eqb allocation(entry_identity entry))entries=true.
Proof.
 intros iw cfg signature schema values entries parameters instructions allocation Contract Member.
 destruct(original_input_allocation_origin _ _ _ _ Member)as[id[position[width[extent[view[ViewMember[Found[Argument Equal]]]]]]]].
 subst allocation;eapply caller_argument_allocation_member;eassumption.
Qed.

Lemma checked_original_load_input_member:forall parameters values environment instructions id binding args value event iw cfg context memory,
 parameter_environment parameters values environment ->direct_parameter_loadsb parameters instructions=true ->
 In id(readonly_prefix_views instructions)->environment id=Some binding ->
 traced_runtime_memref_load iw cfg context memory binding args=Returned(value,event)->
 In(event_allocation event)(original_input_allocation_ids parameters values instructions).
Proof.
 intros parameters values environment instructions id binding args value event iw cfg context memory Parameters Checked Member Known Load.
 unfold direct_parameter_loadsb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[view[container[Layout[Recorded Converted]]]].
 pose proof(parameter_environment_argument_view _ _ _ _ _ _ _ _ _ Parameters Found Known Layout)as Argument.
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Recorded)as[_[_[_[Allocation _]]]].
 unfold original_input_allocation_ids;apply in_flat_map;exists id;split;[exact Member|].
 rewrite Found,Argument;cbn;rewrite Allocation;auto.
Qed.
Theorem checked_original_load_input_event:forall iw cfg signature schema values entries parameters environment instructions id binding args value event context memory,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 direct_parameter_loadsb parameters instructions=true ->In id(readonly_prefix_views instructions)->environment id=Some binding ->
 traced_runtime_memref_load iw cfg context memory binding args=Returned(value,event)->
 global_read_event event /\In(event_allocation event)(original_input_allocation_ids parameters values instructions).
Proof.
 intros iw cfg signature schema values entries parameters environment instructions id binding args value event context memory Contract Parameters Checked Member Known Load.
 split.
 - split.
   + destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[view[container[Layout[Recorded Converted]]]].
     eapply global_view_successful_load_event;[|exact Recorded].
     exact(checked_direct_parameter_global_views _ _ _ _ _ _ _ _ _ Contract Parameters Checked id binding view Member Known Layout).
   + destruct(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)as[_[[Mode Rest] _]];exact Mode.
 - eapply checked_original_load_input_member;eassumption.
Qed.

Definition one_allocation_header_agreement (first second:byte_memory) id:=match first id,second id with
 |Some a,Some b=>allocation_header a=allocation_header b|None,None=>True|_,_=>False end.
Lemma event_valid_one_allocation_header:forall iw cfg first second event,
 one_allocation_header_agreement first second(event_allocation event)->event_valid iw cfg first event ->event_valid iw cfg second event.
Proof.
 intros iw cfg first second event Header[a[Known Rest]].
 unfold one_allocation_header_agreement in Header;rewrite Known in Header.
 destruct(second(event_allocation event))as[b|]eqn:Target;[|contradiction].
 destruct a as[ad ab az al ar aw ac],b as[bd bb bz bl br bw bc].
 cbn in Header;inversion Header;subst;exists{|allocation_domain:=bd;allocation_base:=bb;allocation_size:=bz;
 allocation_live:=bl;allocation_readable:=br;allocation_writable:=bw;allocation_cells:=bc|};split;[exact Target|exact Rest].
Qed.
Lemma caller_event_valid_on_original_headers:forall iw cfg entries native initial event,
 existsb(fun entry=>Nat.eqb(event_allocation event)(entry_identity entry))entries=true ->
 memory_headers_equiv initial(owned_caller_projection entries native)->
 event_valid iw cfg native event ->event_valid iw cfg initial event.
Proof.
 intros iw cfg entries native initial event Caller Headers Valid.
 eapply event_valid_one_allocation_header;[|exact Valid].
 specialize(Headers(event_allocation event));unfold owned_caller_projection in Headers;rewrite Caller in Headers.
 unfold memory_headers_equiv,one_allocation_header_agreement in *;destruct(initial(event_allocation event)),(native(event_allocation event));try contradiction;
 [symmetry;exact Headers|exact I].
Qed.

Lemma runtime_store_event_layout:forall iw cfg context memory binding args value final event view,
 runtime_view_layout binding=Some view ->
 traced_runtime_memref_store iw cfg context memory binding args value=Returned(final,event)->
 event_allocation event=view_allocation view /\event_width event=view_element view /\event_mode event=WriteAccess.
Proof.
 intros iw cfg context memory binding args value final event view Layout Store.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[actual[container[Actual[Converted Recorded]]]].
 rewrite Layout in Actual;inversion Actual;subst actual.
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Recorded)as[_[[Mode Effect][_ [Allocation[Width Rest]]]]];auto.
Qed.
Lemma global_view_successful_store_event:forall iw cfg context memory view args value final event,
 view_space view=GlobalSpace ->traced_memref_store iw cfg context memory view args value=Returned(final,event)->event_domain event=GlobalDomain.
Proof.
 intros iw cfg context memory view args value final event Global Trace.
 pose proof(traced_memref_store_result _ _ _ _ _ _ _ _ _ Trace)as Eval.
 unfold eval_memref_store in Eval.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Descriptor;cbn[bind_execution]in Eval;try discriminate.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[allocation[Known[_[Space Rest]]]]].
 assert(Domain:allocation_domain allocation=GlobalDomain).
 { rewrite Global in Space;destruct(allocation_domain allocation);cbn in Space;congruence. }
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Trace)as[Valid[_[_[Identity RestEvent]]]].
 destruct Valid as[actual[Actual[EventDomain RestValid]]];rewrite Identity,Known in Actual;inversion Actual;subst actual;now rewrite EventDomain.
Qed.
Theorem original_runtime_output_store_event:forall iw cfg signature schema values entries output view binding args value final event context memory,
 input_contract_valid iw cfg signature schema values entries ->argument_view values output=Some view ->
 runtime_view_layout binding=Some view ->view_element view=Store16 ->
 traced_runtime_memref_store iw cfg context memory binding args value=Returned(final,event)->
 event_domain event=GlobalDomain /\event_mode event=WriteAccess /\event_allocation event=view_allocation view /\event_width event=Store16.
Proof.
 intros iw cfg signature schema values entries output view binding args value final event context memory Contract Output Layout Width Store.
 destruct(runtime_store_event_layout _ _ _ _ _ _ _ _ _ _ Layout Store)as[Allocation[StoredWidth Mode]].
 split.
 - destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[actual[container[Actual[Converted Recorded]]]].
   rewrite Layout in Actual;inversion Actual;subst actual;eapply global_view_successful_store_event;[|exact Recorded].
   exact(proj1(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output)).
 - repeat split;congruence.
Qed.

Theorem checked_original_input_output_events_nonconflicting:forall iw cfg signature schema values entries parameters environment instructions
 output output_view id read_binding read_args read_value read_event read_context read_memory
 write_binding write_args write_value write_event write_context write_memory write_final,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 argument_view values output=Some output_view ->direct_parameter_reads_separatedb parameters schema output instructions=true ->
 In id(readonly_prefix_views instructions)->environment id=Some read_binding ->
 traced_runtime_memref_load iw cfg read_context read_memory read_binding read_args=Returned(read_value,read_event)->
 runtime_view_layout write_binding=Some output_view ->
 traced_runtime_memref_store iw cfg write_context write_memory write_binding write_args write_value=Returned(write_final,write_event)->
 memory_headers_equiv(listed_memory entries)(owned_caller_projection entries read_memory)->
 memory_headers_equiv(listed_memory entries)(owned_caller_projection entries write_memory)->
 ~byte_conflict read_event write_event.
Proof.
 intros iw cfg signature schema values entries parameters environment instructions output output_view id read_binding read_args read_value read_event
 read_context read_memory write_binding write_args write_value write_event write_context write_memory write_final
 Contract Parameters Output Separated Member Known Read Layout Store ReadHeaders WriteHeaders.
 pose proof(separated_direct_loads_are_direct _ _ _ _ Separated)as Direct.
 pose proof(checked_original_load_input_member _ _ _ _ _ _ _ _ _ _ _ _ _ Parameters Direct Member Known Read)as InputMember.
 pose proof(original_input_allocations_are_caller _ _ _ _ _ _ _ _ _ Contract InputMember)as ReadCaller.
 destruct(runtime_store_event_layout _ _ _ _ _ _ _ _ _ _ Layout Store)as[OutputAllocation[Width Mode]].
 assert(WriteCaller:existsb(fun entry=>Nat.eqb(event_allocation write_event)(entry_identity entry))entries=true).
 { rewrite OutputAllocation;eapply caller_argument_allocation_member;eassumption. }
 destruct(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Read)as[ReadValid RestRead].
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Store)as[WriteValid RestWrite].
 assert(OriginalRead:event_valid iw cfg(listed_memory entries)read_event).
 { exact(caller_event_valid_on_original_headers iw cfg entries read_memory(listed_memory entries)read_event ReadCaller ReadHeaders ReadValid). }
 assert(OriginalWrite:event_valid iw cfg(listed_memory entries)write_event).
 { exact(caller_event_valid_on_original_headers iw cfg entries write_memory(listed_memory entries)write_event WriteCaller WriteHeaders WriteValid). }
 eapply separated_allocation_events_do_not_conflict.
 - eapply input_contract_memory_disjoint;exact Contract.
 - intro Equal;apply(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Contract Output Separated).
   rewrite <-OutputAllocation,<-Equal;exact InputMember.
 - eapply valid_event_within_memory;exact OriginalRead.
 - eapply valid_event_within_memory;exact OriginalWrite.
Qed.

Lemma direct_parameter_view_original_input_member:forall parameters values environment instructions id binding view,
 parameter_environment parameters values environment ->direct_parameter_loadsb parameters instructions=true ->
 In id(readonly_prefix_views instructions)->environment id=Some binding ->runtime_view_layout binding=Some view ->
 In(view_allocation view)(original_input_allocation_ids parameters values instructions).
Proof.
 intros parameters values environment instructions id binding view Parameters Checked Member Known Layout.
 unfold direct_parameter_loadsb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 pose proof(parameter_environment_argument_view _ _ _ _ _ _ _ _ _ Parameters Found Known Layout)as Argument.
 unfold original_input_allocation_ids;apply in_flat_map;exists id;split;[exact Member|].
 rewrite Found,Argument;cbn;auto.
Qed.
Theorem checked_original_load_allocations_preserved_by_output_store:forall iw cfg signature schema values entries parameters environment instructions
 output output_view memory output_binding output_args output_value final event write_context,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 argument_view values output=Some output_view ->direct_parameter_reads_separatedb parameters schema output instructions=true ->
 runtime_view_layout output_binding=Some output_view ->
 traced_runtime_memref_store iw cfg write_context memory output_binding output_args output_value=Returned(final,event)->
 prefix_load_allocations_agree instructions environment memory final.
Proof.
 intros iw cfg signature schema values entries parameters environment instructions output output_view memory output_binding output_args output_value
 final event write_context Contract Parameters Output Checked Layout Store id binding view Member Known ViewLayout.
 pose proof(separated_direct_loads_are_direct _ _ _ _ Checked)as Direct.
 pose proof(direct_parameter_view_original_input_member _ _ _ _ _ _ _ Parameters Direct Member Known ViewLayout)as Input.
 pose proof(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Contract Output Checked)as Separate.
 destruct(runtime_store_event_layout _ _ _ _ _ _ _ _ _ _ Layout Store)as[Allocation Rest].
 assert(Different:view_allocation view<>event_allocation event).
 { intro Equal;apply Separate;rewrite <-Allocation,<-Equal;exact Input. }
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Store)as[_[Effect Owner]].
 destruct Effect as[Mode[old[bits[Old[Bits[Bytes Next]]]]]].
 unfold one_allocation_agreement;rewrite Next;unfold replace_allocation.
 rewrite(proj2(Nat.eqb_neq _ _)Different);destruct(memory(view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.
Theorem checked_original_prefix_preserved_after_output_store:forall iw cfg signature schema values entries parameters environment instructions
 output output_view memory output_binding output_args output_value final event write_context
 fuel source_context remaining local prefix_final,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 argument_view values output=Some output_view ->direct_parameter_reads_separatedb parameters schema output instructions=true ->
 readonly_prefix_checkb instructions=true ->runtime_view_layout output_binding=Some output_view ->
 traced_runtime_memref_store iw cfg write_context memory output_binding output_args output_value=Returned(final,event)->
 eval_instruction_prefix fuel iw cfg source_context instructions environment memory=Returned(remaining,(local,prefix_final))->
 prefix_final=memory /\eval_instruction_prefix fuel iw cfg source_context instructions environment final=Returned(remaining,(local,final)).
Proof.
 intros iw cfg signature schema values entries parameters environment instructions output output_view memory output_binding output_args output_value final event
 write_context fuel source_context remaining local prefix_final Contract Parameters Output Separated Checked Layout Store Execute.
 eapply checked_readonly_prefix_allocation_transport;[exact Checked| |exact Execute].
 eapply checked_original_load_allocations_preserved_by_output_store;eassumption.
Qed.

Lemma original_caller_headers_from_budget:forall order slots budget entries source native,
 memory_headers_equiv(listed_memory entries)source ->
 budgeted_memory_observation order slots budget source(owned_caller_projection entries native)->
 memory_headers_equiv(listed_memory entries)(owned_caller_projection entries native).
Proof.
 intros order slots budget entries source native Original Observation.
 eapply memory_headers_equiv_trans;[exact Original|eapply budgeted_observation_headers;exact Observation].
Qed.
Theorem checked_original_input_output_budget_events_nonconflicting:forall iw cfg signature schema values entries parameters environment instructions
 output output_view id read_binding read_args read_value read_event read_context read_memory
 write_binding write_args write_value write_event write_context write_memory write_final
 order read_slots read_budget read_source write_slots write_budget write_source,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 argument_view values output=Some output_view ->direct_parameter_reads_separatedb parameters schema output instructions=true ->
 In id(readonly_prefix_views instructions)->environment id=Some read_binding ->
 traced_runtime_memref_load iw cfg read_context read_memory read_binding read_args=Returned(read_value,read_event)->
 runtime_view_layout write_binding=Some output_view ->
 traced_runtime_memref_store iw cfg write_context write_memory write_binding write_args write_value=Returned(write_final,write_event)->
 memory_headers_equiv(listed_memory entries)read_source ->memory_headers_equiv(listed_memory entries)write_source ->
 budgeted_memory_observation order read_slots read_budget read_source(owned_caller_projection entries read_memory)->
 budgeted_memory_observation order write_slots write_budget write_source(owned_caller_projection entries write_memory)->
 ~byte_conflict read_event write_event.
Proof.
 intros iw cfg signature schema values entries parameters environment instructions output output_view id read_binding read_args read_value read_event
 read_context read_memory write_binding write_args write_value write_event write_context write_memory write_final order read_slots read_budget read_source
 write_slots write_budget write_source Contract Parameters Output Separated Member Known Read Layout Store ReadSourceHeaders WriteSourceHeaders ReadBudget WriteBudget.
 eapply checked_original_input_output_events_nonconflicting;try eassumption.
 - eapply original_caller_headers_from_budget;[exact ReadSourceHeaders|exact ReadBudget].
 - eapply original_caller_headers_from_budget;[exact WriteSourceHeaders|exact WriteBudget].
Qed.
