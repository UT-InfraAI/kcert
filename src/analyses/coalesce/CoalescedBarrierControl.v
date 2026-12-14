(** Translated structured control gives identical barrier occurrences and resumes. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl execution.BoundedStructured.
Import ListNotations.
Section Control.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let controls:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Theorem coalesced_translated_active_loop_indices:forall first second,
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry first second->
 active_loop_indices first=active_loop_indices second.
Proof.
 intros first second Related;induction Related;cbn[active_loop_indices];try assumption;[reflexivity|].
 rewrite H4,H6,IHRelated;reflexivity.
Qed.
Definition coalesced_translated_waits(first second:barrier_wait):Prop:=
 wait_occurrence first=wait_occurrence second /\controls(wait_resume first)(wait_resume second).
Lemma coalesced_barrier_rewrite_shape:forall fresh operation operands following changed,
 coalesced_region_translation groups original setup roots fresh(RegionDo(BarrierInstruction operation operands)following)changed->
 exists tail,changed=RegionDo(BarrierInstruction operation operands)tail /\
 coalesced_region_translation groups original setup roots fresh following tail.
Proof.
 intros fresh operation operands following changed[last[Rewrite Bounded]].
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[next[tail[Head[Tail Changed]]]]].
 cbn[coalesced_rewrite_instruction]in Head;destruct(coalesced_scalar_ids roots operands);[|discriminate];inversion Head;subst items next changed.
 exists tail;split;[reflexivity|exists last;split;[exact Tail|apply bounded_structured_do in Bounded;tauto]].
Qed.
Theorem coalesced_barrier_waits_translation:forall fresh expected types operation operands following changed first second rest next generation,
 coalesced_region_translation groups original setup roots fresh(RegionDo(BarrierInstruction operation operands)following)changed->
 environments fresh first second->coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 exists tail,changed=RegionDo(BarrierInstruction operation operands)tail /\
 coalesced_translated_waits
 {|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=active_loop_indices rest;occurrence_generation:=generation|};
 wait_resume:=ThreadRunning expected types following first rest|}
 {|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=active_loop_indices next;occurrence_generation:=generation|};
 wait_resume:=ThreadRunning expected types tail second next|}.
Proof.
 intros fresh expected types operation operands following changed first second rest next generation Regions Related Rest.
 destruct(coalesced_barrier_rewrite_shape fresh operation operands following changed Regions)as[tail[Changed Tail]].
 exists tail;split;[exact Changed|];split.
 - cbn[wait_occurrence];rewrite(coalesced_translated_active_loop_indices _ _ Rest);reflexivity.
 - cbn[wait_resume];eapply CoalescedReadyRunning;[exact Tail|exact Related|exact Rest].
Qed.
Theorem coalesced_barrier_arrival_exact:forall fresh old_settings new_settings capabilities old_context new_context expected types operation following changed
 first second rest next generation old_memory new_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo(BarrierInstruction operation[])following)changed->
 environments fresh first second->coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 check_bound_launch_context(settings_limits old_settings)(settings_shape old_settings)old_context=Returned tt->
 check_bound_launch_context(settings_limits new_settings)(settings_shape new_settings)new_context=Returned tt->
 barrier_capabilities_check capabilities&&barrier_declaration_check operation=true->
 exists old_after new_after old_wait new_wait,
 step_collective_thread old_settings capabilities
 {|collective_thread:={|thread_context:=old_context;thread_state:=ThreadRunning expected types(RegionDo(BarrierInstruction operation[])following)first rest|};
 collective_generation:=generation;collective_wait:=None|}old_memory=Returned(old_after,old_memory) /\
 step_collective_thread new_settings capabilities
 {|collective_thread:={|thread_context:=new_context;thread_state:=ThreadRunning expected types changed second next|};
 collective_generation:=generation;collective_wait:=None|}new_memory=Returned(new_after,new_memory) /\
 collective_wait old_after=Some old_wait /\collective_wait new_after=Some new_wait /\
 collective_generation old_after=generation /\collective_generation new_after=generation /\
 coalesced_translated_waits old_wait new_wait.
Proof.
 intros fresh old_settings new_settings capabilities old_context new_context expected types operation following changed first second rest next generation old_memory new_memory
 Regions Related Rest Old New Barrier.
 destruct(coalesced_barrier_waits_translation fresh expected types operation[]following changed first second rest next generation Regions Related Rest)as[tail[Changed Waits]];subst changed.
 unfold step_collective_thread;cbn[collective_thread thread_context collective_wait thread_state];rewrite Old,New;cbn[bind_execution];rewrite Barrier.
 do 4 eexists;repeat split;try reflexivity;exact(proj1 Waits)||exact(proj2 Waits).
Qed.
Theorem coalesced_barrier_release_controls:forall first second old_wait new_wait,
 collective_wait first=Some old_wait->collective_wait second=Some new_wait->
 collective_generation first=collective_generation second->coalesced_translated_waits old_wait new_wait->
 controls(thread_state(collective_thread(release_thread(block_of_thread first)first)))
 (thread_state(collective_thread(release_thread(block_of_thread second)second))) /\
 collective_generation(release_thread(block_of_thread first)first)=collective_generation(release_thread(block_of_thread second)second) /\
 collective_wait(release_thread(block_of_thread first)first)=None /\collective_wait(release_thread(block_of_thread second)second)=None.
Proof.
 intros first second old_wait new_wait Old New Generation[Occurrence Resumes].
 unfold release_thread;rewrite !N.eqb_refl,Old,New;cbn[collective_thread thread_state collective_generation collective_wait];split;[exact Resumes|];split;[now rewrite Generation|auto].
Qed.
End Control.
