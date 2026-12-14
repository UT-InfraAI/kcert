(** Actual readonly prefixes have no publication events, including nested loops. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import readonly.ReadonlyRegion execution.StructuredControlFrame mapping.OutputFoldAccess prefix.InferredPrefixTrail prefix.InferredPrefixCursor scheduling.ScopedObservedPaths prefix.StructuredPrefixThreads scheduling.ThreadFragmentContext.
From Kcert.Analyses Require Import execution.StructuredInstructionChain.
Import ListNotations.

Theorem readonly_observed_path_modes:forall iw cfg context first memory final last events,
 observed_thread_path iw cfg context first memory final last events->forall root,
 readonly_regionb root=true->structured_control_frame root(fun _=>True)first->
 Forall(fun event=>event_mode event=ReadAccess)events.
Proof.
 intros iw cfg context first memory final last events Path;induction Path;intros root Read Frame;[constructor|].
 assert(Context:check_execution_context iw context=Returned tt)by(eapply thread_step_checked_context;exact H).
 assert(Next:structured_control_frame root(fun _=>True)next).
 { eapply structured_control_step_frame with(root:=root)(P:=fun _=>True)(iw:=iw)(cfg:=cfg)(context:=context);[intros before extended Existing Truth;exact I|exact Context|exact Frame|exact H]. }
 destruct observation as[event|];[constructor;[eapply readonly_control_access_mode with(root:=root);[exact Read|exact Frame|exact H0]|apply IHPath with(root:=root);assumption]|].
 apply IHPath with(root:=root);assumption.
Qed.

Theorem readonly_observed_path_writes:forall iw cfg context first memory final last events root,
 observed_thread_path iw cfg context first memory final last events->
 readonly_regionb root=true->structured_control_frame root(fun _=>True)first->write_trail events=[].
Proof.
 intros iw cfg context first memory final last events root Path Read Frame.
 pose proof(readonly_observed_path_modes _ _ _ _ _ _ _ _ Path root Read Frame)as Modes.
 clear Path;induction Modes;[reflexivity|unfold write_trail in *;cbn[filter];rewrite H;exact IHModes].
Qed.
Theorem completed_readonly_instruction_events:forall fuel iw cfg context instruction env memory local,
 check_execution_context iw context=Returned tt->readonly_instructionb instruction=true->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,memory)->
 exists events,write_trail events=[]/\forall expected types following rest,
 observed_thread_path iw cfg context(ThreadRunning expected types(RegionDo instruction following)env rest)memory
 (ThreadRunning expected types following local rest)memory events.
Proof.
 intros fuel iw cfg context instruction env memory local Context Read Run.
 pose proof(actual_instruction_thread_execution fuel iw cfg context YieldExit[]instruction(RegionEnd YieldExit[])env memory
  FinishThread local memory Context Run)as Execution.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ Execution)as[events Path].
 exists events;split.
 - eapply readonly_observed_path_writes with(root:=RegionDo instruction(RegionEnd YieldExit[]));[exact Path| |].
   + change(readonly_instructionb instruction&&true=true);rewrite Read;reflexivity.
   + split;[constructor|split;exact I].
 - intros expected types following rest.
   pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Path ltac:(discriminate)
   {|fragment_outer_exit:=expected;fragment_outer_types:=types;fragment_outer_suffix:=following;fragment_outer_continuation:=rest|})as Embedded.
   exact Embedded.
Qed.

Theorem completed_readonly_prefix_events:forall fuel iw cfg context instructions env memory local,
 check_execution_context iw context=Returned tt->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])instructions)=true->
 completed_instruction_chain fuel iw cfg context instructions env memory local memory->
 exists events,write_trail events=[]/\forall expected types following rest,
 observed_thread_path iw cfg context(ThreadRunning expected types(fold_right RegionDo following instructions)env rest)memory
 (ThreadRunning expected types following local rest)memory events.
Proof.
 intros fuel iw cfg context instructions env memory local Context Read Run.
 pose proof(completed_instruction_chain_thread_execution fuel iw cfg context instructions env memory local memory
  YieldExit[](RegionEnd YieldExit[])FinishThread Context Run)as Execution.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ Execution)as[events Path].
 exists events;split.
 - eapply readonly_observed_path_writes;[exact Path|exact Read|].
   split;[constructor|split;exact I].
 - intros expected types following rest.
   pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Path ltac:(discriminate)
   {|fragment_outer_exit:=expected;fragment_outer_types:=types;fragment_outer_suffix:=following;fragment_outer_continuation:=rest|})as Embedded.
   change(observed_thread_path iw cfg context
    (ThreadRunning expected types(fragment_replace_end following(fold_right RegionDo(RegionEnd YieldExit[])instructions))env rest)memory
    (ThreadRunning expected types following local rest)memory events)in Embedded.
   rewrite fragment_replace_end_prefix in Embedded;exact Embedded.
Qed.
