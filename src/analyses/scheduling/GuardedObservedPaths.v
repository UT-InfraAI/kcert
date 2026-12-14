(** Guards and private scopes retain exact memory events and caller bindings. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.ThreadFragmentContext execution.VoidScopeControl scheduling.SilentThreadPath execution.ScopedRegionApplication execution.StructuredInstructionChain prefix.PurePrefix.
Import ListNotations.
Lemma fragment_void_root_fold:forall instructions kind tail,
 fragment_void_rootb kind tail=true->fragment_void_rootb kind(fold_right RegionDo tail instructions)=true.
Proof. induction instructions;intros kind tail Check;cbn[fold_right fragment_void_rootb];auto. Qed.

Theorem guarded_scope_entry_observed:forall iw cfg context expected types condition(selected:bool)yes no following env rest memory,
 check_execution_context iw context=Returned tt->
 lookup_scalar env condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z)->
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(IfInstruction condition[][]yes no)following)env rest)memory
 (ThreadRunning YieldExit[](if selected then yes else no)env(ResumeBranch(void_scope_parent expected types following env)rest))memory[].
Proof.
 intros iw cfg context expected types condition selected yes no following env rest memory Context Condition.
 eapply ObservedThreadStep with(observation:=None)(events:=[]);[|reflexivity|constructor].
 unfold step_thread;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold begin_branch;destruct selected,iw;reflexivity.
Qed.

Theorem observed_void_branch_complete:forall iw cfg context condition(selected:bool)yes no env memory final events,
 check_execution_context iw context=Returned tt->
 lookup_scalar env condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z)->
 fragment_void_rootb YieldExit(if selected then yes else no)=true->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](if selected then yes else no)env FinishThread)memory
 ThreadFinished final events->forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(IfInstruction condition[][]yes no)following)env rest)memory
 (ThreadRunning expected types following env rest)final events.
Proof.
 intros iw cfg context condition selected yes no env memory final events Context Condition Void Body expected types following rest.
 destruct(observed_void_completion_cut YieldExit iw cfg context _ _ _ _ Body
  ltac:(split;[reflexivity|split;[reflexivity|exact Void]])ltac:(discriminate))as[local Cut].
 set(frame:={|fragment_outer_exit:=YieldExit;fragment_outer_types:=@nil runtime_type;
  fragment_outer_suffix:=RegionEnd YieldExit[];
  fragment_outer_continuation:=ResumeBranch(void_scope_parent expected types following env)rest|}).
 pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Cut ltac:(discriminate)frame)as Embedded.
 assert(Start:fragment_control frame(ThreadRunning YieldExit[](if selected then yes else no)env FinishThread)=
  ThreadRunning YieldExit[](if selected then yes else no)env(ResumeBranch(void_scope_parent expected types following env)rest)).
 { change(ThreadRunning YieldExit[](fragment_replace_end(RegionEnd YieldExit[])(if selected then yes else no))env
  (ResumeBranch(void_scope_parent expected types following env)rest)=
  ThreadRunning YieldExit[](if selected then yes else no)env(ResumeBranch(void_scope_parent expected types following env)rest)).
  rewrite(fragment_void_root_suffix _ _ Void);reflexivity. }
 rewrite Start in Embedded.
 eapply observed_path_append with(before:=[])(after:=events).
 - eapply guarded_scope_entry_observed with(selected:=selected);assumption.
 - rewrite<- (app_nil_r events).
   eapply observed_path_append;[exact Embedded|].
   apply silent_path_observed with(count:=1%nat);apply void_scope_exit_path;exact Context.
Qed.

Theorem pure_guarded_prefix_events:forall iw cfg context truth condition(selected:bool)setup yes no env prepared memory final events,
 check_execution_context iw context=Returned tt->lookup_scalar env truth=Returned(Bits(Integer W1)1%Z)->
 forallb pure_prefix_instruction setup=true->eval_pure_prefix iw context setup env=Returned prepared->
 lookup_scalar prepared condition=Returned(Bits(Integer W1)(if selected then 1 else 0)%Z)->
 fragment_void_rootb YieldExit(if selected then yes else no)=true->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](if selected then yes else no)prepared FinishThread)memory
 ThreadFinished final events->forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope truth
  (fold_right RegionDo(RegionDo(IfInstruction condition[][]yes no)(RegionEnd YieldExit[]))setup))following)env rest)memory
 (ThreadRunning expected types following env rest)final events.
Proof.
 intros iw cfg context truth condition selected setup yes no env prepared memory final events Context Truth Pure Setup Condition Void Body expected types following rest.
 assert(Selected:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](RegionDo(IfInstruction condition[][]yes no)(RegionEnd YieldExit[]))prepared FinishThread)memory
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])prepared FinishThread)final events).
 { eapply observed_void_branch_complete with(selected:=selected);[exact Context|exact Condition|exact Void|exact Body]. }
 assert(Return:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])prepared FinishThread)final ThreadFinished final[]).
 { eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
 assert(Complete:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](fold_right RegionDo(RegionDo(IfInstruction condition[][]yes no)(RegionEnd YieldExit[]))setup)env FinishThread)memory
  ThreadFinished final events).
 { eapply observed_path_append with(before:=[])(after:=events).
   - apply silent_path_observed with(count:=length setup);eapply pure_prefix_silent_path;eassumption.
   - rewrite<- (app_nil_r events);eapply observed_path_append;[exact Selected|exact Return]. }
 unfold private_void_scope;eapply observed_void_branch_complete with(selected:=true);
 [exact Context|exact Truth| |exact Complete].
 apply fragment_void_root_fold;reflexivity.
Qed.
