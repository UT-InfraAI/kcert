(** Ready controls and explicit setup/address stuttering states for the pool invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.BoundedStructured prefix.PurePrefix prefix.PurePrefixCorrespondence coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedSetupRelation coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedObservationBindings readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedMacroProgress coalesce.CoalescedMacroFrame coalesce.CoalescedBarrierControl coalesce.CoalescedBarrierReadiness coalesce.CoalescedBarrierBlocks coalesce.CoalescedBarrierPool.
Import ListNotations.
Section Coupling.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let ready:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let continuations:=coalesced_translated_continuations groups original physical setup roots source_entry parent_entry.
Let regions:=coalesced_region_translation groups original setup roots.
Let context:=PhysicalContext limits physical.
Let iw:=launch_index_width limits.
Definition coalesced_setup_control first second:=exists body changed,
 first=initial_thread_control body source_entry /\regions(setup+3)%nat body changed /\
 environments_agree_on(coalesced_observation_ids roots setup)source_entry parent_entry /\environment_absent_above setup parent_entry /\
 coalesced_macro_history iw context(coalesced_setup_prefix groups setup)changed parent_entry ReturnExit[]FinishThread second.
Definition coalesced_address_control first second:=exists fresh instruction following tail next_fresh prefix core expected types env actual rest next,
 first=ThreadRunning expected types(RegionDo instruction following)env rest /\
 primitive_instruction instruction=true /\bounded_structured_instruction setup instruction /\
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],next_fresh) /\
 forallb pure_prefix_instruction prefix=true /\forallb(fresh_pure_instructionb fresh)prefix=true /\
 regions next_fresh following tail /\environments fresh env actual /\continuations rest next /\
 coalesced_macro_history iw context prefix(RegionDo core tail)actual expected types next second.
Inductive coalesced_coupled_controls:thread_control->thread_control->Prop:=
 |CoalescedCoupledReady:forall first second,ready first second->coalesced_coupled_controls first second
 |CoalescedCoupledSetup:forall first second,coalesced_setup_control first second->coalesced_coupled_controls first second
 |CoalescedCoupledAddress:forall first second,coalesced_address_control first second->coalesced_coupled_controls first second.
Theorem coalesced_coupled_finished:forall first second,
 coalesced_coupled_controls first second->(first=ThreadFinished<->second=ThreadFinished).
Proof.
 intros first second Related;destruct Related as[first second Ready|first second Setup|first second Address].
 - inversion Ready;split;intro;reflexivity||discriminate.
 - destruct Setup as(body &changed &First &Regions &Agree &Scope &History).
   destruct History as(done &remaining &env &Syntax &Pure &Execute &Shape);subst first second;split;discriminate.
 - destruct Address as(fresh &instruction &following &tail &next_fresh &prefix &core &expected &types &env &actual &rest &next &First &Primitive &Bounded &Rewrite &Pure &Fresh &Regions &Environments &Rest &History).
   destruct History as(done &remaining &local &Syntax &Remaining &Execute &Shape);subst first second;split;discriminate.
Qed.
Theorem coalesced_setup_control_initial:forall body changed,
 regions(setup+3)%nat body changed->environments_agree_on(coalesced_observation_ids roots setup)source_entry parent_entry->
 environment_absent_above setup parent_entry->
 coalesced_setup_control(initial_thread_control body source_entry)
 (initial_thread_control(coalesced_ir_instructions(coalesced_setup_prefix groups setup)changed)parent_entry).
Proof.
 intros body changed Regions Agree Scope;exists body,changed;split;[reflexivity|];split;[exact Regions|];split;[exact Agree|];split;[exact Scope|].
 apply coalesced_macro_history_initial;apply coalesced_setup_pure.
Qed.
Lemma coalesced_setup_control_exact:forall body changed control,
 regions(setup+3)%nat body changed->coalesced_setup_control(initial_thread_control body source_entry)control->
 environments_agree_on(coalesced_observation_ids roots setup)source_entry parent_entry /\environment_absent_above setup parent_entry /\
 coalesced_macro_history iw context(coalesced_setup_prefix groups setup)changed parent_entry ReturnExit[]FinishThread control.
Proof.
 intros body changed control Compiled[before[tail[First[Regions[Agree[Scope History]]]]]].
 unfold initial_thread_control in First;inversion First;subst before.
 assert(Same:tail=changed).
 { destruct Compiled as[last[Rewrite Bound]],Regions as[finish[Other BoundOther]];congruence. }
 subst tail;auto.
Qed.
Theorem coalesced_setup_control_boundary:forall body changed env,
 CoalescedLaunch.checked_coalesced_launch limits groups original->context_launch physical=CoalescedLaunch.coalesced_launch groups original->
 check_execution_context iw context=Returned tt->identities_below setup roots->regions(setup+3)%nat body changed->
 coalesced_setup_control(initial_thread_control body source_entry)(ThreadRunning ReturnExit[]changed env FinishThread)->
 ready(initial_thread_control body source_entry)(ThreadRunning ReturnExit[]changed env FinishThread).
Proof.
 intros body changed env Checked Shape Context Roots Regions Setup.
 destruct(coalesced_setup_control_exact _ _ _ Regions Setup)as[Agree[Scope History]].
 pose proof(coalesced_macro_history_boundary iw context(coalesced_setup_prefix groups setup)changed parent_entry ReturnExit[]FinishThread env History)as Boundary.
 destruct(coalesced_setup_environment_relation limits groups original physical setup roots source_entry parent_entry Checked Shape Context Roots Agree Scope)
 as[after[Execute Related]].
 change(eval_pure_prefix iw context(coalesced_setup_prefix groups setup)parent_entry=Returned after)in Execute.
 rewrite Boundary in Execute;inversion Execute;subst after.
 eapply CoalescedReadyRunning;[exact Regions|exact Related|constructor].
Qed.
Theorem coalesced_setup_control_stutter:forall cfg body changed control memory after final,
 check_execution_context iw context=Returned tt->regions(setup+3)%nat body changed->
 coalesced_setup_control(initial_thread_control body source_entry)control->
 (forall env,control<>ThreadRunning ReturnExit[]changed env FinishThread)->
 step_thread iw cfg context control memory=Returned(after,final)->final=memory /\
 coalesced_setup_control(initial_thread_control body source_entry)after.
Proof.
 intros cfg body changed control memory after final Context Regions Setup Inside Step.
 destruct(coalesced_setup_control_exact _ _ _ Regions Setup)as[Agree[Scope History]].
 destruct(coalesced_macro_history_step _ _ _ _ _ _ _ _ _ _ _ _ _ Context History Inside Step)as[Memory Next].
 split;[exact Memory|exists body,changed;repeat split;assumption||reflexivity].
Qed.
Theorem coalesced_address_history_stutter:forall cfg fresh instruction following tail next_fresh prefix core expected types env actual rest next control memory after final,
 check_execution_context iw context=Returned tt->
 primitive_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],next_fresh)->
 forallb pure_prefix_instruction prefix=true->forallb(fresh_pure_instructionb fresh)prefix=true->
 regions next_fresh following tail->environments fresh env actual->continuations rest next->
 coalesced_macro_history iw context prefix(RegionDo core tail)actual expected types next control->
 (forall local,control<>ThreadRunning expected types(RegionDo core tail)local next)->
 step_thread iw cfg context control memory=Returned(after,final)->final=memory /\
 coalesced_address_control(ThreadRunning expected types(RegionDo instruction following)env rest)after.
Proof.
 intros cfg fresh instruction following tail next_fresh prefix core expected types env actual rest next control memory after final
 Context Primitive Bounded Rewrite Pure Fresh Regions Environments Rest History Inside Step.
 destruct(coalesced_macro_history_step _ _ _ _ _ _ _ _ _ _ _ _ _ Context History Inside Step)as[Memory Next].
 split;[exact Memory|exists fresh,instruction,following,tail,next_fresh,prefix,core,expected,types,env,actual,rest,next].
 split;[reflexivity|];split;[exact Primitive|];split;[exact Bounded|];split;[exact Rewrite|];split;[exact Pure|];split;[exact Fresh|];split;[exact Regions|];split;[exact Environments|];split;[exact Rest|exact Next].
Qed.
Definition coalesced_coupled_threads(first second:barrier_thread):Prop:=
 coalesced_coupled_controls(thread_state(collective_thread first))(thread_state(collective_thread second)) /\
 collective_generation first=collective_generation second /\
 match collective_wait first,collective_wait second with
 |None,None=>True|Some old,Some new=>coalesced_translated_waits groups original physical setup roots source_entry parent_entry old new|_,_=>False end.
Theorem coalesced_coupled_threads_finished:forall first second,
 coalesced_coupled_threads first second->
 ((thread_state(collective_thread first)=ThreadFinished /\collective_wait first=None)<->
 (thread_state(collective_thread second)=ThreadFinished /\collective_wait second=None)).
Proof.
 intros first second[Controls[Generation Waits]].
 pose proof(coalesced_coupled_finished _ _ Controls)as Finished.
 destruct(collective_wait first)as[old|]eqn:Old,(collective_wait second)as[new|]eqn:New;try contradiction.
 - split;intros[Complete Impossible];discriminate.
 - split;intros[Complete Empty];split;try reflexivity;apply Finished;exact Complete.
Qed.
Theorem coalesced_coupled_threads_barrier_pair:forall first second,
 coalesced_coupled_threads first second->
 thread_context(collective_thread first)=CoalescedLaunch.coalesced_virtual_context groups original(thread_context(collective_thread second))->
 context_launch(thread_context(collective_thread second))=CoalescedLaunch.coalesced_launch groups original->
 launch_context_valid limits(thread_context(collective_thread second))->
 coalesced_barrier_pair limits groups original first second.
Proof.
 intros first second[Controls[Generation Waits]]Contexts Shape Valid;constructor;try assumption.
 destruct(collective_wait first)as[old|]eqn:Old,(collective_wait second)as[new|]eqn:New;try contradiction;cbn[option_map];[now rewrite(proj1 Waits)|reflexivity].
Qed.
Theorem coalesced_coupled_threads_merged_release:forall first second parent,
 CoalescedLaunch.checked_coalesced_launch limits groups original->coalesced_barrier_pair limits groups original first second->
 coalesced_coupled_threads first second->
 coalesced_coupled_threads(coalesced_release_sequence(coalesced_child_blocks groups parent)first)(release_thread parent second).
Proof.
 intros first second parent Checked Pair Related;pose proof Related as[Controls[Generation Waits]].
 pose proof(coalesced_paired_block_selection limits groups original first second parent Checked Pair)as Selected.
 destruct(collective_wait first)as[old|]eqn:Old,(collective_wait second)as[new|]eqn:New;try contradiction.
 - rewrite coalesced_release_sequence_classification,Selected.
   destruct(N.eqb(block_of_thread second)parent)eqn:Parent.
   + apply N.eqb_eq in Parent;subst parent.
     destruct(coalesced_barrier_release_controls _ _ _ _ _ _ _ _ _ _ _ Old New Generation Waits)
     as[Resumes[NextGeneration[OldNone NewNone]]].
     split;[constructor;exact Resumes|];split;[exact NextGeneration|rewrite OldNone,NewNone;exact I].
   + rewrite Barrier.release_thread_other_block by(apply N.eqb_neq;exact Parent);exact Related.
 - rewrite(coalesced_release_sequence_unwaiting _ _ Old),(coalesced_release_thread_unwaiting _ _ New);exact Related.
Qed.
End Coupling.
