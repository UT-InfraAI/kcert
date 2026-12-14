(** Local exact rewrites compose through unchanged code and void scopes.
    Paths retain the actual write observations of the admitted source. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.ThreadFragmentContext prefix.StructuredPrefixThreads readonly.ReadonlyRegion readonly.ReadonlyObservedPaths scheduling.GuardedObservedPaths execution.ScopedRegionApplication fusion.FusedSourceCompletion rewrite.LocalReplacement contextual.ContextualAdmission.
Import ListNotations.
Definition observed_instruction_replacement iw cfg context(P:runtime_environment->byte_memory->Prop)source candidate:Prop:=
 forall fuel env memory local final,P env memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)source env memory=Returned(local,final)->
 exists source_events candidate_events,write_trail candidate_events=write_trail source_events/\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo source following)env rest)memory(ThreadRunning expected types following local rest)final source_events)/\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo candidate following)env rest)memory(ThreadRunning expected types following local rest)final candidate_events).
Definition observed_region_replacement iw cfg context expected(P:runtime_environment->byte_memory->Prop)source candidate:Prop:=
 forall fuel env memory final,P env memory->
 eval_region_in_context fuel iw cfg context expected[]source env memory=Returned([],final)->
 exists local source_events candidate_events,write_trail candidate_events=write_trail source_events/\
 observed_thread_path iw cfg context(ThreadRunning expected[]source env FinishThread)memory
 (ThreadRunning expected[](RegionEnd expected[])local FinishThread)final source_events/\
 observed_thread_path iw cfg context(ThreadRunning expected[]candidate env FinishThread)memory
 (ThreadRunning expected[](RegionEnd expected[])local FinishThread)final candidate_events.
Theorem completed_instruction_events:forall fuel iw cfg context instruction env memory local final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 exists events,forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo instruction following)env rest)memory(ThreadRunning expected types following local rest)final events.
Proof.
 intros fuel iw cfg context instruction env memory local final Context Run.
 pose proof(actual_instruction_thread_execution fuel iw cfg context YieldExit[]instruction(RegionEnd YieldExit[])env memory
 FinishThread local final Context Run)as Execution.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ Execution)as[events Path].
 exists events;intros expected types following rest.
 exact(observed_path_fragment _ _ _ _ _ _ _ _ Path ltac:(discriminate)
 {|fragment_outer_exit:=expected;fragment_outer_types:=types;fragment_outer_suffix:=following;fragment_outer_continuation:=rest|}).
Qed.
Theorem observed_instruction_replacement_same:forall iw cfg context P instruction,
 check_execution_context iw context=Returned tt->observed_instruction_replacement iw cfg context P instruction instruction.
Proof.
 intros iw cfg context P instruction Context fuel env memory local final Env Run.
 destruct(completed_instruction_events _ _ _ _ _ _ _ _ _ Context Run)as[events Path].
 exists events,events;repeat split;assumption||reflexivity.
Qed.
Theorem observed_region_replacement_same:forall iw cfg context expected P body,
 fragment_void_rootb expected body=true->observed_region_replacement iw cfg context expected P body body.
Proof.
 intros iw cfg context expected P body Void fuel env memory final Env Run.
 assert(Execution:thread_execution iw cfg context(ThreadRunning expected[]body env FinishThread)memory ThreadFinished final).
 { eapply eval_region_thread_execution;[exact Run|reflexivity]. }
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ Execution)as[events Path].
 destruct(observed_void_completion_cut expected iw cfg context _ _ _ _ Path
 ltac:(split;[reflexivity|split;[reflexivity|exact Void]])ltac:(discriminate))as[local Cut].
 exists local,events,events;repeat split;assumption||reflexivity.
Qed.
Theorem observed_region_replacement_cons:forall iw cfg context expected P Q source candidate following after,
 check_execution_context iw context=Returned tt->
 observed_instruction_replacement iw cfg context P source candidate->
 (forall fuel env memory local final,P env memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)source env memory=Returned(local,final)->Q local final)->
 observed_region_replacement iw cfg context expected Q following after->
 observed_region_replacement iw cfg context expected P(RegionDo source following)(RegionDo candidate after).
Proof.
 intros iw cfg context expected P Q source candidate following after Context Head Post Tail fuel env memory final Env Run.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Run)as[remaining[local[state[First Rest]]]].
 destruct(Head _ _ _ _ _ Env First)as[before[replaced[HeadWrites[Source Candidate]]]].
 destruct(Tail _ _ _ _ (Post _ _ _ _ _ Env First)Rest)as[terminal[source_events[candidate_events[Writes[Old New]]]]].
 exists terminal,(before++source_events),(replaced++candidate_events);split.
 - unfold write_trail in *;rewrite !filter_app,HeadWrites,Writes;reflexivity.
 - split;eapply observed_path_append;[apply Source|exact Old|apply Candidate|exact New].
Qed.
Theorem completed_void_if_selected:forall fuel iw cfg context condition(selected:bool)yes no env memory local final,
 check_execution_context iw context=Returned tt->
 lookup_scalar env condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition[][]yes no)env memory=Returned(local,final)->
 local=env/\eval_region_in_context fuel iw cfg context YieldExit[](if selected then yes else no)env memory=Returned([],final).
Proof.
 intros fuel iw cfg context condition selected yes no env memory local final Context Condition Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute;
 rewrite Condition in Execute;cbn[bind_execution]in Execute.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute.
 assert(Check:scalar_arguments_check iw[Integer W1][Bits(Integer W1)(if selected then 1 else 0)%Z]=true)by(destruct selected,iw;reflexivity).
 rewrite Check in Execute;destruct selected;cbn[Z.eqb bind_execution]in Execute|-*.
 all:match type of Execute with context[eval_region_in_context ?fuel ?iw ?cfg ?context YieldExit[]?body ?env ?memory]=>
 destruct(eval_region_in_context fuel iw cfg context YieldExit[]body env memory)
 as[[values state]|reason| |reason|reason]eqn:Body;cbn[check_runtime_region_result check_typed_region_result bind_execution]in Execute;try discriminate end.
 all:destruct values as[|value values];cbn[runtime_arguments_check bind_execution bind_runtime_values]in Execute;try discriminate.
 all:injection Execute as <- <-;auto.
Qed.
Theorem observed_instruction_replacement_void_if:forall iw cfg context P condition yes no newyes newno,
 check_execution_context iw context=Returned tt->
 (forall env memory,P env memory->exists selected:bool,lookup_scalar env condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z))->
 fragment_void_rootb YieldExit yes=true->fragment_void_rootb YieldExit no=true->
 fragment_void_rootb YieldExit newyes=true->fragment_void_rootb YieldExit newno=true->
 observed_region_replacement iw cfg context YieldExit(fun env memory=>P env memory/\lookup_scalar env condition=Returned(Bits(Integer W1)1%Z))yes newyes->
 observed_region_replacement iw cfg context YieldExit(fun env memory=>P env memory/\lookup_scalar env condition=Returned(Bits(Integer W1)0%Z))no newno->
 observed_instruction_replacement iw cfg context P(IfInstruction condition[][]yes no)(IfInstruction condition[][]newyes newno).
Proof.
 intros iw cfg context P condition yes no newyes newno Context Boolean Yes No NewYes NewNo First Second fuel env memory local final Env Run.
 destruct(Boolean env memory Env)as[selected Condition].
 destruct(completed_void_if_selected _ _ _ _ _ _ _ _ _ _ _ _ Context Condition Run)as[Equal Body];subst local.
 assert(Paths:exists terminal source_events candidate_events,write_trail candidate_events=write_trail source_events/\
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](if selected then yes else no)env FinishThread)memory
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])terminal FinishThread)final source_events/\
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](if selected then newyes else newno)env FinishThread)memory
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])terminal FinishThread)final candidate_events).
 { destruct selected;[exact(First fuel env memory final(conj Env Condition)Body)|exact(Second fuel env memory final(conj Env Condition)Body)]. }
 destruct Paths as[terminal[source_events[candidate_events[Writes[Old New]]]]].
 assert(Return:observed_thread_path iw cfg context(ThreadRunning YieldExit[](RegionEnd YieldExit[])terminal FinishThread)final ThreadFinished final[]).
 { eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
 exists source_events,candidate_events;split;[exact Writes|split];intros expected types following rest.
 - eapply observed_void_branch_complete with(selected:=selected);[exact Context|exact Condition|destruct selected;assumption|].
   rewrite<-(app_nil_r source_events);eapply observed_path_append;[exact Old|exact Return].
 - eapply observed_void_branch_complete with(selected:=selected);[exact Context|exact Condition|destruct selected;assumption|].
   rewrite<-(app_nil_r candidate_events);eapply observed_path_append;[exact New|exact Return].
Qed.
Theorem observed_readonly_local_replacement:forall iw scope facts source candidate
 (checked:checked_local_replacement iw scope facts source candidate)cfg context base,
 scope context->check_execution_context iw context=Returned tt->
 readonly_instructionb source=true->readonly_instructionb candidate=true->
 observed_instruction_replacement iw cfg context
 (fun env memory=>admission_environment_models iw cfg(execution_access_context context)base facts env/\memory_initialized_extension base memory)source candidate.
Proof.
 intros iw scope facts source candidate checked cfg context base Scope Context OldRead NewRead fuel env memory local final[Models Extension]Run.
 assert(Memory:final=memory).
 { eapply readonly_instruction_memory;[exact OldRead| |exact Run];intros;eapply readonly_region_memory;eassumption. }
 subst final.
 pose(target_fuel:=N.to_nat(contextual_instruction_budget _ _ _ _(replacement_admission _ _ _ _ _ checked))).
 assert(Target:eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)candidate env memory=Returned(local,memory)).
 { eapply replacement_evaluation;[exact Scope|exact Context|exact Models|exact Extension|apply Nat.le_refl|exact Run]. }
 destruct(completed_readonly_instruction_events _ _ _ _ _ _ _ _ Context OldRead Run)as[source_events[SourceWrites Source]].
 destruct(completed_readonly_instruction_events _ _ _ _ _ _ _ _ Context NewRead Target)as[candidate_events[CandidateWrites Candidate]].
 exists source_events,candidate_events;split;[congruence|split;assumption].
Qed.
