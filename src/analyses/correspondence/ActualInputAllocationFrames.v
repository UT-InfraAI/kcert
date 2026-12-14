(** Exact immutable input values follow from actual source frames, owned
    initialization, and all-reachable event roles. Scratch/output bytes may change. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory Invocation NormalizedInvocation
 AccessEvents Interleaving Barrier Trace Progress Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents readonly.ReadonlyAllocationLocalTransport collective.BlockPoolConflicts memory.DirectParameterReadFraming correspondence.OwnedProtocolReadStability correspondence.CallerProjectionTraceFrames.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport correspondence.ActualReachableInputAllocations.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma output_only_frame_preserves_other_allocation:forall slots output first second id,
 memory_headers_equiv first second->memory_framing slots first second->
 (forall slot,In slot slots->output_allocation slot=output)->id<>output->
 one_allocation_agreement first second id.
Proof.
 intros slots output first second id Headers Frame Slots Different.
 specialize(Headers id);unfold one_allocation_agreement;
 destruct(first id)as[a|]eqn:A, (second id)as[b|]eqn:B;try contradiction;[|exact I].
 split;[exact Headers|];intro address;specialize(Frame id address).
 assert(Outside:~floating_output_byte slots id address).
 { intros[slot[Member[Allocation Range]]];apply Different;rewrite <-Allocation;apply Slots;exact Member. }
 specialize(Frame Outside);rewrite A,B in Frame;exact Frame.
Qed.

Theorem checked_original_source_frame_preserves_inputs:forall iw cfg signature schema values entries parameters instructions output output_view
 slots source_memory,
 input_contract_valid iw cfg signature schema values entries->argument_view values output=Some output_view->
 direct_parameter_reads_separatedb parameters schema output instructions=true->
 memory_headers_equiv(listed_memory entries)source_memory->memory_framing slots(listed_memory entries)source_memory->
 (forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 input_allocations_agree(original_input_allocation_ids parameters values instructions)(listed_memory entries)source_memory.
Proof.
 intros iw cfg signature schema values entries parameters instructions output output_view slots source_memory Contract Output Separated Headers Frame Slots id Member.
 eapply output_only_frame_preserves_other_allocation;[exact Headers|exact Frame|exact Slots|].
 intro Equal;apply(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Contract Output Separated).
 rewrite <-Equal;exact Member.
Qed.

Theorem actual_owned_initial_preserves_caller_allocation:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial id,
 initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 existsb(fun entry=>Nat.eqb id(entry_identity entry))caller=true->
 collective_memory initial id=listed_memory caller id.
Proof.
 intros settings declarations caller realization capabilities body parameters values initial id Initialized Member.
 pose proof(initialize_owned_invocation_caller_projection _ _ _ _ _ _ _ _ _ id Initialized)as Projection.
 unfold owned_caller_projection in Projection;rewrite Member in Projection;exact Projection.
Qed.

Theorem actual_owned_reachable_preserves_original_inputs:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial schema instructions output output_view slot current,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 caller_globalsb caller=true->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 argument_view values output=Some output_view->direct_parameter_reads_separatedb parameters schema output instructions=true->
 (forall state,reachable_collective initial state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters values instructions)(view_allocation output_view)slot state event)->
 reachable_collective initial current->
 input_allocations_agree(original_input_allocation_ids parameters values instructions)(listed_memory caller)(collective_memory current).
Proof.
 intros settings declarations caller realization capabilities body parameters values initial schema instructions output output_view slot current
 Contract Globals Initialized Output Separated Roles Reach id Member.
 pose proof(original_input_allocations_are_caller _ _ _ _ _ _ _ _ _ Contract Member)as Caller.
 pose proof(actual_owned_initial_preserves_caller_allocation _ _ _ _ _ _ _ _ _ _ Initialized Caller)as Initial.
 destruct(original_input_allocation_origin _ _ _ _ Member)as(view_id&position&width&extent&view&ViewMember&Found&Argument&Identity).
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Argument)as[_[_[allocation[Known Rest]]]].
 rewrite <-Identity in Known.
 assert(Present:collective_memory initial id=Some allocation)by(rewrite Initial;exact Known).
 assert(Global:allocation_domain allocation=GlobalDomain)by(eapply checked_caller_global;eassumption).
 pose proof(checked_original_input_output_allocations_separated _ _ _ _ _ _ _ _ _ _ Contract Output Separated)as Separate.
 pose proof(actual_owned_reachable_preserves_input_allocation _ _ _ _ Roles _ _ _ Reach Present Global Member Separate)as Preserved.
 unfold one_allocation_agreement;rewrite Preserved,Initial;destruct(listed_memory caller id);[apply allocation_equiv_refl|exact I].
Qed.

Theorem actual_owned_source_and_reachable_inputs_agree:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial schema instructions output output_view slot current
 source_memory slots,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 caller_globalsb caller=true->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 argument_view values output=Some output_view->direct_parameter_reads_separatedb parameters schema output instructions=true->
 (forall state,reachable_collective initial state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters values instructions)(view_allocation output_view)slot state event)->
 reachable_collective initial current->
 memory_headers_equiv(listed_memory caller)source_memory->memory_framing slots(listed_memory caller)source_memory->
 (forall output_slot,In output_slot slots->output_allocation output_slot=view_allocation output_view)->
 input_allocations_agree(original_input_allocation_ids parameters values instructions)source_memory(collective_memory current).
Proof.
 intros settings declarations caller realization capabilities body parameters values initial schema instructions output output_view slot current source_memory slots
 Contract Globals Initialized Output Separated Roles Reach Headers Frame Slots.
 pose proof(checked_original_source_frame_preserves_inputs _ _ _ _ _ _ _ _ _ _ _ _ Contract Output Separated Headers Frame Slots)as Source.
 assert(Candidate:input_allocations_agree(original_input_allocation_ids parameters values instructions)(listed_memory caller)(collective_memory current)).
 { eapply actual_owned_reachable_preserves_original_inputs;[exact Contract|exact Globals|exact Initialized|exact Output|exact Separated|exact Roles|exact Reach]. }
 intros id Member;eapply one_allocation_agreement_trans;[apply one_allocation_agreement_sym;apply Source;exact Member|apply Candidate;exact Member].
Qed.

End OutputProfile.
