(** Ordinary thread steps lift through the actual barrier-thread interpreter. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import prefix.PurePrefix.
From Kcert.Analyses Require Import coalesce.CoalescedThreadCoupling.
Definition coalesced_nonbarrier_control control:=match control with
 |ThreadRunning _ _(RegionDo(BarrierInstruction _ _)_)_ _=>False|_=>True end.
Definition coalesced_ordinary_thread_next thread control:=
 {|collective_thread:={|thread_context:=thread_context(collective_thread thread);thread_state:=control|};
 collective_generation:=collective_generation thread;collective_wait:=None|}.
Lemma coalesced_pure_nonbarrier:forall expected types instruction following env rest,
 pure_prefix_instruction instruction=true->coalesced_nonbarrier_control(ThreadRunning expected types(RegionDo instruction following)env rest).
Proof. intros;destruct instruction;cbn[pure_prefix_instruction]in H;try discriminate;exact I. Qed.
Theorem coalesced_ordinary_collective_step:forall settings capabilities thread memory control final,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread thread))=Returned tt->
 collective_wait thread=None->coalesced_nonbarrier_control(thread_state(collective_thread thread))->
 step_thread(Launch.launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)(thread_context(collective_thread thread)))(thread_state(collective_thread thread))memory=Returned(control,final)->
 step_collective_thread settings capabilities thread memory=Returned(coalesced_ordinary_thread_next thread control,final).
Proof.
 intros settings capabilities thread memory control final Context Waiting Ordinary Step.
 unfold step_collective_thread;rewrite Context;cbn[bind_execution];rewrite Waiting.
 destruct(thread_state(collective_thread thread))as[expected types region env rest|]eqn:Shape;
 [destruct region as[kind values|instruction following];[|destruct instruction]|];
 cbn[coalesced_nonbarrier_control]in Ordinary;try contradiction;rewrite Step;reflexivity.
Qed.
Theorem coalesced_ordinary_collective_step_origin:forall settings capabilities thread memory next final,
 coalesced_nonbarrier_control(thread_state(collective_thread thread))->
 step_collective_thread settings capabilities thread memory=Returned(next,final)->exists control,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread thread))=Returned tt /\
 collective_wait thread=None /\
 step_thread(Launch.launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)(thread_context(collective_thread thread)))(thread_state(collective_thread thread))memory=Returned(control,final) /\
 next=coalesced_ordinary_thread_next thread control.
Proof.
 intros settings capabilities thread memory next final Ordinary Step;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[unit|reason| |reason|reason]eqn:Context;
 cbn[bind_execution]in Step;try discriminate;destruct unit.
 destruct(collective_wait thread)as[wait|]eqn:Waiting;[discriminate|].
 destruct(thread_state(collective_thread thread))as[expected types region env rest|]eqn:Shape;
 [destruct region as[kind values|instruction following];[|destruct instruction]|];
 cbn[coalesced_nonbarrier_control]in Ordinary;try contradiction.
 all:match type of Step with context[step_thread ?iw ?cfg ?context ?active ?memory]=>
 destruct(step_thread iw cfg context active memory)as[[control stored]|reason| |reason|reason]eqn:Actual;
 cbn[bind_execution]in Step;try discriminate;inversion Step;subst next final;exists control;auto end.
Qed.
Theorem coalesced_ordinary_threads_coupled:forall limits groups original physical setup roots source_entry parent_entry first second old_control new_control,
 coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry old_control new_control->
 collective_generation first=collective_generation second->
 coalesced_coupled_threads limits groups original physical setup roots source_entry parent_entry
 (coalesced_ordinary_thread_next first old_control)(coalesced_ordinary_thread_next second new_control).
Proof. intros;split;[exact H|split;[exact H0|exact I]]. Qed.
