(** A source-derived completed prefix remains resumable under peer writes.
    A cursor retains the exact control and a decreasing reference suffix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace
 MemoryEquivalence MemoryTotality AddressBinding OperationalMemory OperationalReplay.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl execution.StructuredControlFrame collective.CollectiveInitializationFrame scheduling.ThreadFragmentContext collective.FragmentInternalProgress collective.IterationCollective.
From Kcert.Analyses Require Import scheduling.InferredThreadReplay.
Import ListNotations.

Lemma thread_step_checked_context:forall iw cfg context control memory next final,
 step_thread iw cfg context control memory=Returned(next,final)->check_execution_context iw context=Returned tt.
Proof.
 intros iw cfg context control memory next final Run;unfold step_thread in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;[reflexivity|discriminate|discriminate|discriminate|discriminate].
Qed.
Lemma noninternal_step_finishes:forall iw cfg context control memory next final,
 fragment_internalb control=false->step_thread iw cfg context control memory=Returned(next,final)->next=ThreadFinished.
Proof.
 intros iw cfg context[expected types body environment rest|]memory next final Internal Run.
 - destruct rest,body;cbn[fragment_internalb]in Internal;try discriminate.
   unfold step_thread in Run;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct(exit_eqb _ _);[|discriminate].
   destruct(lookup_bindings _ _)as[yielded|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct(runtime_arguments_check _ _ _);[|discriminate].
   destruct yielded;cbn[resume_continuation]in Run;[injection Run as <- <-;reflexivity|discriminate].
 - exfalso;eapply finished_thread_no_transition;exact Run.
Qed.

Section Cursor.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable initial:byte_memory.
Variable terminal:thread_control.
Let reads:=region_read_view_ids root.
Let writes:=inferred_parameter_write_ids parameters root.
Let P:=inferred_write_environment parameters values owned.
Definition inferred_prefix_memory(memory:byte_memory):Prop:=
 memory_initialized_extension initial memory/\fixed_views_memory_agree reads origin memory initial.
Inductive inferred_prefix_cursor:nat->thread_control->Prop:=
 |InferredPrefixCursor:forall remaining control reference final,
 inferred_prefix_memory reference->structured_control_frame root P control->
 run_thread_steps remaining iw cfg context control reference=Returned(terminal,final)->
 inferred_prefix_cursor remaining control.

Hypothesis Contract:input_contract_valid iw cfg(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters reads=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema reads writes=true.
Hypothesis Origin:inferred_write_origin_checkb parameters owned root=true.
Hypothesis Caller:caller_allocations_present entries initial.

Theorem inferred_prefix_cursor_initial:forall count final,
 P origin->run_thread_steps count iw cfg context(ThreadRunning YieldExit[]root origin FinishThread)initial=Returned(terminal,final)->
 inferred_prefix_cursor count(ThreadRunning YieldExit[]root origin FinishThread).
Proof.
 intros count final Environment Run;econstructor;[| |exact Run].
 - split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
 - split;[constructor|split;[exact Environment|exact I]].
Qed.
Theorem inferred_prefix_cursor_zero:forall control,
 inferred_prefix_cursor 0 control->control=terminal.
Proof. intros control Cursor;inversion Cursor as[count active reference final Inv Frame Run];subst;cbn[run_thread_steps]in Run;injection Run as Equal Memory;exact Equal. Qed.

Theorem inferred_prefix_cursor_step:forall count control memory,
 inferred_prefix_cursor(S count)control->inferred_prefix_memory memory->
 exists next final observation,step_thread iw cfg context control memory=Returned(next,final)/\
 thread_access iw cfg context control memory=Returned observation/\
 inferred_prefix_cursor count next/\inferred_prefix_memory final.
Proof.
 intros count control memory Cursor[Initialized Frame].
 inversion Cursor as[remaining active reference reference_final[ReferenceInitialized ReferenceFrame]Control Run];subst.
 cbn[run_thread_steps]in Run.
 destruct(step_thread iw cfg context control reference)as[[next after]|reason| |reason|reason]eqn:ReferenceStep;
 cbn[bind_execution]in Run;try discriminate.
 assert(Headers:memory_headers_equal reference memory).
 { pose proof(initialized_extension_headers_equal _ _ ReferenceInitialized)as Left.
   pose proof(initialized_extension_headers_equal _ _ Initialized)as Right.
   intro id;rewrite <-(Left id);apply Right. }
 assert(Inputs:fixed_views_memory_agree reads origin reference memory).
 { eapply fixed_views_memory_agree_trans;[exact ReferenceFrame|apply fixed_views_memory_agree_sym;exact Frame]. }
 destruct(inferred_thread_step_replay _ _ _ _ _ _ _ _ _ _ _ _ _ Parameters Direct Control Inputs Headers ReferenceStep)
 as[final[observation[Step[Observed Recorded]]]].
 destruct(inferred_thread_step_frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Contract Parameters Direct Separate Origin Control Caller ReferenceInitialized ReferenceStep)
 as[NextInitialized NextFrame].
 destruct(inferred_thread_step_frames _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Contract Parameters Direct Separate Origin Control Caller Initialized Step)
 as[FinalInitialized FinalFrame].
 exists next,final,observation;split;[exact Step|];split;[exact Recorded|];split.
 - econstructor;[split;[exact NextInitialized|eapply fixed_views_memory_agree_trans;[exact NextFrame|exact ReferenceFrame]]| |exact Run].
   eapply structured_control_step_frame;
   [apply inferred_write_environment_frame|eapply thread_step_checked_context;exact ReferenceStep|exact Control|exact ReferenceStep].
 - split;[exact FinalInitialized|eapply fixed_views_memory_agree_trans;[exact FinalFrame|exact Frame]].
Qed.

Theorem inferred_prefix_cursor_enabled:forall remaining control memory,
 inferred_prefix_cursor remaining control->control<>terminal->inferred_prefix_memory memory->
 exists next final,step_thread iw cfg context control memory=Returned(next,final).
Proof.
 intros[|remaining]control memory Cursor Different Memory.
 - exfalso;apply Different;eapply inferred_prefix_cursor_zero;exact Cursor.
 - destruct(inferred_prefix_cursor_step _ _ _ Cursor Memory)as[next[final[observation[Run Rest]]]];exists next,final;exact Run.
Qed.
Theorem inferred_prefix_cursor_follows_actual_step:forall count control memory next final,
 inferred_prefix_cursor(S count)control->inferred_prefix_memory memory->
 step_thread iw cfg context control memory=Returned(next,final)->
 inferred_prefix_cursor count next/\inferred_prefix_memory final.
Proof.
 intros count control memory next final Cursor Memory Step.
 destruct(inferred_prefix_cursor_step _ _ _ Cursor Memory)as[active[after[observation[Run[Access[Next Final]]]]]].
 rewrite Step in Run;injection Run as Equal MemoryEqual;subst;auto.
Qed.
Theorem inferred_prefix_cursor_follows_actual_prefix:forall steps remaining control memory next final,
 inferred_prefix_cursor(steps+remaining)control->inferred_prefix_memory memory->
 run_thread_steps steps iw cfg context control memory=Returned(next,final)->
 inferred_prefix_cursor remaining next/\inferred_prefix_memory final.
Proof.
 induction steps as[|steps IH];intros remaining control memory next final Cursor Memory Run.
 - cbn[run_thread_steps]in Run;injection Run as <- <-;auto.
 - cbn[run_thread_steps]in Run.
   destruct(step_thread iw cfg context control memory)as[[active after]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   destruct(inferred_prefix_cursor_follows_actual_step _ _ _ _ _ Cursor Memory Step)as[Next Final].
   eapply IH;[exact Next|exact Final|exact Run].
Qed.

Theorem inferred_prefix_cursor_boundary:forall count control,
 terminal<>ThreadFinished->inferred_prefix_cursor count control->fragment_internalb control=false->control=terminal/\count=0%nat.
Proof.
 intros[|count]control Live Cursor Internal.
 - split;[eapply inferred_prefix_cursor_zero;exact Cursor|reflexivity].
 - inversion Cursor as[remaining active reference reference_final Inv Frame Run];subst.
   cbn[run_thread_steps]in Run.
   destruct(step_thread iw cfg context control reference)as[[next memory]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   pose proof(noninternal_step_finishes _ _ _ _ _ _ _ Internal Step)as Equal;subst next.
   destruct(finished_thread_steps _ _ _ _ _ _ _ Run)as[Count[Finished Memory]];contradiction.
Qed.
Theorem inferred_prefix_cursor_complete:forall remaining control memory,
 inferred_prefix_cursor remaining control->inferred_prefix_memory memory->
 exists final,run_thread_steps remaining iw cfg context control memory=Returned(terminal,final)/\inferred_prefix_memory final.
Proof.
 induction remaining as[|remaining IH];intros control memory Cursor Memory.
 - pose proof(inferred_prefix_cursor_zero _ Cursor)as Equal;subst;exists memory;auto.
 - destruct(inferred_prefix_cursor_step _ _ _ Cursor Memory)as[next[after[observation[Step[Access[Next Final]]]]]].
   destruct(IH _ _ Next Final)as[final[Run Frame]].
   exists final;split;[cbn[run_thread_steps];rewrite Step;cbn[bind_execution];exact Run|exact Frame].
Qed.
Theorem inferred_prefix_cursor_complete_in_fragment:forall remaining control memory frame,
 terminal<>ThreadFinished->inferred_prefix_cursor remaining control->inferred_prefix_memory memory->
 exists final,thread_execution iw cfg context(fragment_control frame control)memory(fragment_control frame terminal)final/\inferred_prefix_memory final.
Proof.
 induction remaining as[|remaining IH];intros control memory frame Live Cursor Memory.
 - pose proof(inferred_prefix_cursor_zero _ Cursor)as Equal;subst;exists memory;split;[constructor|exact Memory].
 - assert(Internal:fragment_internalb control=true).
   { destruct(fragment_internalb control)eqn:Checked;[reflexivity|].
     destruct(inferred_prefix_cursor_boundary _ _ Live Cursor Checked)as[Equal Count];discriminate. }
   destruct(inferred_prefix_cursor_step _ _ _ Cursor Memory)as[next[after[observation[Step[Access[Next Final]]]]]].
   destruct(IH _ _ frame Live Next Final)as[final[Run Frame]].
   exists final;split;[|exact Frame];eapply thread_execution_step;[|exact Run].
   rewrite(fragment_step _ _ _ _ _ _ Internal),Step;reflexivity.
Qed.

Theorem inferred_prefix_cursor_fragment_enabled:forall remaining control memory frame,
 inferred_prefix_cursor remaining control->control<>terminal->fragment_internalb control=true->inferred_prefix_memory memory->
 exists next final,step_thread iw cfg context(fragment_control frame control)memory=Returned(fragment_control frame next,final).
Proof.
 intros remaining control memory frame Cursor Different Internal Memory.
 destruct(inferred_prefix_cursor_enabled _ _ _ Cursor Different Memory)as[next[final Run]].
 exists next,final;rewrite(fragment_step _ _ _ _ _ _ Internal),Run;reflexivity.
Qed.
End Cursor.
