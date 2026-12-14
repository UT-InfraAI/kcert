(** Trace observations distinguish silent prefixes from matched memory operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import execution.BoundedStructured coalesce.CoalescedIRRewrite coalesce.CoalescedObservationBindings coalesce.CoalescedScratchSteps coalesce.CoalescedCallerSteps coalesce.CoalescedMemoryHeads coalesce.CoalescedMappedEvents.
Import ListNotations.
Definition coalesced_observations_mapped groups callers keys first second:=match first,second with
 |None,None=>True|Some old,Some new=>coalesced_event_mapping groups callers keys old new|_,_=>False end.
Lemma coalesced_nonmemory_access_silent:forall iw cfg context expected types instruction following environment rest memory,
 coalesced_memory_instruction instruction=false->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo instruction following)environment rest)memory=Returned None.
Proof. intros;destruct instruction;cbn[coalesced_memory_instruction]in H;discriminate||reflexivity. Qed.
Theorem coalesced_memory_rewrite_core:forall groups original roots setup fresh instruction prefix core next,
 bounded_structured_instruction setup instruction->coalesced_memory_instruction instruction=true->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],next)->
 coalesced_memory_instruction core=true.
Proof.
 intros groups original roots setup fresh instruction prefix core next Bounded Memory Rewrite.
 destruct instruction;cbn[coalesced_memory_instruction]in Memory;try discriminate.
 - destruct(in_dec Nat.eq_dec view roots)as[Root|Caller].
   + destruct(coalesced_scratch_load_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
     as[index[Indices[Items Rest]]];apply app_inj_tail in Items as[Prefix Core];subst core;reflexivity.
   + assert(Checked:coalesced_caller_primitiveb roots(LoadInstruction result view indices)=true).
     { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
     destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Checked Bounded Rewrite)as[Items Rest].
     change(prefix++[core]=[]++[LoadInstruction result view indices])in Items;apply app_inj_tail in Items as[Prefix Core];subst core;reflexivity.
 - destruct(in_dec Nat.eq_dec view roots)as[Root|Caller].
   + destruct(coalesced_scratch_store_rewrite_shape _ _ _ _ _ _ _ _ _ _ Root Bounded Rewrite)
     as[index[Indices[Items Rest]]];apply app_inj_tail in Items as[Prefix Core];subst core;reflexivity.
   + assert(Checked:coalesced_caller_primitiveb roots(StoreInstruction view value indices)=true).
     { cbn[coalesced_caller_primitiveb];destruct(coalesced_scratch_id roots view)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity]. }
     destruct(coalesced_caller_rewrite_shape _ _ _ _ _ _ _ _ Checked Bounded Rewrite)as[Items Rest].
     change(prefix++[core]=[]++[StoreInstruction view value indices])in Items;apply app_inj_tail in Items as[Prefix Core];subst core;reflexivity.
Qed.
