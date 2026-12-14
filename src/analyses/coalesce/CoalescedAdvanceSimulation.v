(** Thread-local simulation lifts to actual canonical-pool advances. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence.
Import ListNotations.
Section Simulation.
Variable limits:Launch.launch_limits.
Variable groups:BinNums.Z.
Variable original:Launch.launch_shape.
Variable pair:nat->barrier_thread->barrier_thread->Prop.
Variable memory_relation:byte_memory->byte_memory->Prop.
Let related:=coalesced_pools_related groups original pair.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Definition coalesced_local_advance source target index first next final_memory:=
 (final_memory=collective_memory target /\pair index first next) \/
 exists after after_memory,
 step_collective_thread(collective_settings source)(collective_capabilities source)first(collective_memory source)=Returned(after,after_memory) /\
 pair index after next /\memory_relation after_memory final_memory.

Theorem coalesced_advance_simulated:forall source target index final,
 related(collective_threads source)(collective_threads target)->
 memory_relation(collective_memory source)(collective_memory target)->
 (forall first second next final_memory,
 nth_error(collective_threads source)(coalesced_source_index groups original index)=Some first->
 nth_error(collective_threads target)index=Some second->pair index first second->
 step_collective_thread(collective_settings target)(collective_capabilities target)second(collective_memory target)=Returned(next,final_memory)->
 coalesced_local_advance source target index first next final_memory)->
 advance_collective index target=Returned final->exists schedule after,
 (schedule=[] \/schedule=[AdvanceThread(coalesced_source_index groups original index)]) /\
 run_barrier_schedule schedule source=Returned after /\related(collective_threads after)(collective_threads final) /\
 memory_relation(collective_memory after)(collective_memory final) /\
 collective_settings after=collective_settings source /\collective_capabilities after=collective_capabilities source /\
 collective_publications after=collective_publications source /\collective_publications final=collective_publications target.
Proof.
 intros source target index final Related Memory Simulate Advance;unfold advance_collective in Advance.
 destruct(nth_error(collective_threads target)index)as[second|]eqn:Second;[|discriminate].
 destruct(step_collective_thread(collective_settings target)(collective_capabilities target)second(collective_memory target))
 as[[next final_memory]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Advance;try discriminate;inversion Advance;subst final.
 destruct(coalesced_pool_source_lookup limits groups original pair Checked _ _ _ _ Related Second)as[first[First Pair]].
 pose proof(step_collective_context _ _ _ _ _ _ Step)as NextContext.
 destruct(Simulate first second next final_memory First eq_refl Pair Step)as[[Same Next]|[after[after_memory[Source[Next NextMemory]]]]].
 - exists[],source;split;[now left|];split;[reflexivity|];cbn[with_collective collective_threads collective_memory collective_publications].
   split;[eapply coalesced_pool_stutter_update;[exact Related|exact First|exact Second|exact NextContext|exact Next]|].
   rewrite Same;auto.
 - exists[AdvanceThread(coalesced_source_index groups original index)],
   (with_collective source(replace_collective(coalesced_source_index groups original index)after(collective_threads source))after_memory(collective_publications source)).
   split;[now right|];split.
   + cbn[run_barrier_schedule collective_action];unfold advance_collective;rewrite First,Source;reflexivity.
   + cbn[with_collective collective_threads collective_memory collective_publications];split.
     * eapply coalesced_pool_paired_update;[exact Checked|exact Related|exact First|exact Second| |exact NextContext|exact Next].
       eapply step_collective_context;exact Source.
     * auto.
Qed.
End Simulation.
