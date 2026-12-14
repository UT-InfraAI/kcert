(** Scheduling windows retain a proved pending pure step after an early read. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep ThreadRank ByteMemory LaunchContext Barrier Trace PhaseAdmission.
From Kcert.Analyses Require Import base.EnvironmentAgreement readonly.ReadonlyScheduling memory.LoadScheduling prefix.PurePrefix scheduling.ScheduledControl.
Import ListNotations.
Inductive scheduled_controls iw context:thread_control->thread_control->Prop:=
 |ScheduledReady:forall first second,scheduled_ready first second->scheduled_controls iw context first second
 |ScheduledPending:forall source expected types first following env local rest,
  pure_prefix_instruction first=true->eval_pure_instruction iw context first env=Returned local->
  scheduled_ready source(ThreadRunning expected types following local rest)->
  scheduled_controls iw context source(ThreadRunning expected types(RegionDo first following)env rest).
Lemma scheduled_continuations_positive:forall first second,scheduled_continuations first second->
 continuation_positive first->continuation_positive second.
Proof.
 intros first second Related;induction Related;cbn[continuation_positive];auto.
 inversion H;subst;cbn[loop_step];intros[Positive Rest];split;[exact Positive|apply IHRelated;exact Rest].
Qed.
Lemma scheduled_continuations_indices:forall first second,scheduled_continuations first second->active_loop_indices first=active_loop_indices second.
Proof. intros first second Related;induction Related;cbn[active_loop_indices];try assumption;try reflexivity.
 inversion H;subst;cbn[loop_next_index loop_step];rewrite IHRelated;reflexivity. Qed.
Lemma scheduled_controls_finished:forall iw context first second,scheduled_controls iw context first second->(first=ThreadFinished<->second=ThreadFinished).
Proof. intros iw context first second Related;destruct Related;[inversion H;subst|inversion H1;subst];split;intros;congruence. Qed.
Lemma scheduled_controls_positive:forall iw context first second,scheduled_controls iw context first second->control_positive first->control_positive second.
Proof.
 intros iw context first second Related;destruct Related.
 - inversion H;subst;[exact(fun _=>I)|];cbn[control_positive];eapply scheduled_continuations_positive;eassumption.
 - inversion H1;subst;cbn[control_positive];eapply scheduled_continuations_positive;eassumption.
Qed.
Lemma scheduled_controls_indices:forall iw context first second,scheduled_controls iw context first second->
 match first,second with ThreadRunning _ _ _ _ rest,ThreadRunning _ _ _ _ next=>active_loop_indices rest=active_loop_indices next|_,_=>True end.
Proof. intros iw context first second Related;destruct Related;[inversion H;subst|inversion H1;subst];try exact I;
 eapply scheduled_continuations_indices;eassumption. Qed.
Lemma scheduled_controls_layouts:forall iw context first second,
 scheduled_controls iw context first second->
 (match first with ThreadRunning _ _ _ env _=>forall id descriptor,env id=Some(MemrefBinding descriptor)->descriptor_injective descriptor|_=>True end)->
 (match second with ThreadRunning _ _ _ env _=>forall id descriptor,env id=Some(MemrefBinding descriptor)->descriptor_injective descriptor|_=>True end).
Proof.
 intros iw context first second Related;destruct Related.
 - inversion H;subst;[exact(fun _=>I)|];intros Layouts id descriptor Bound;apply(Layouts id);rewrite H1;exact Bound.
 - inversion H1 as[|e ts b c a z k q Regions Envs Continuations];subst;intros Layouts id descriptor Bound;apply(Layouts id);rewrite Envs.
   eapply pure_instruction_preserves_existing;[exact H0|exact Bound].
Qed.
Lemma scheduled_pending_step:forall iw context first second cfg memory,
 scheduled_controls iw context first second->~scheduled_ready first second->
 exists after,step_thread iw cfg context second memory=Returned(after,memory)/\scheduled_ready first after/\thread_access iw cfg context second memory=Returned None.
Proof.
 intros iw context first second cfg memory Related NotReady;destruct Related;[contradiction|].
 assert(Primitive:primitive_instruction first=true)by(destruct first;cbn[pure_prefix_instruction]in H;try discriminate;reflexivity).
 assert(Context:check_execution_context iw context=Returned tt).
 { unfold eval_pure_instruction in H0;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
 exists(ThreadRunning expected types following local rest);split.
 - rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context).
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ H),H0;reflexivity.
 - split;[exact H1|];destruct first;cbn[pure_prefix_instruction]in H;try discriminate;reflexivity.
Qed.
Lemma scheduled_instruction_agreement:forall iw cfg context instruction env other memory local final,
 environments_agree env other->eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned(local,final)->
 exists changed,eval_instruction_in_context iw cfg context 0 no_nested_runner instruction other memory=Returned(changed,final)/\environments_agree local changed.
Proof.
 intros;eapply(agreeing_instruction_complete iw cfg context 0 no_nested_runner no_nested_runner);[exact H| |exact H0].
 unfold agreeing_region_runners,no_nested_runner;intros;discriminate.
Qed.
Theorem scheduled_regular_step:forall iw cfg context expected types first second following next env other rest later after memory final,
 scheduled_instructions first second->scheduled_regions following next->environments_agree env other->scheduled_continuations rest later->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo first following)env rest)memory=Returned(after,final)->
 exists changed,step_thread iw cfg context(ThreadRunning expected types(RegionDo second next)other later)memory=Returned(changed,final)/\scheduled_ready after changed.
Proof.
 intros iw cfg context expected types first second following next env other rest later after memory final Instructions Following Agree Rest Step.
 inversion Instructions;subst.
 - assert(Context:check_execution_context iw context=Returned tt).
   { unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
   rewrite(step_thread_primitive_correspondence iw cfg context expected types second following env rest memory 0 no_nested_runner H Context)in Step.
   rewrite(step_thread_primitive_correspondence iw cfg context expected types second next other later memory 0 no_nested_runner H Context).
   destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner second env memory)as[[local stored]|r| |r|r]eqn:Execute;
   cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
   destruct(scheduled_instruction_agreement _ _ _ _ _ _ _ _ _ Agree Execute)as[actual[Actual Envs]].
   rewrite Actual;cbn[bind_execution];eexists;split;[reflexivity|constructor;assumption].
 - unfold step_thread in Step|-*;destruct(check_execution_context _ _)as[[]|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   rewrite <-(agree_lookup_scalar _ _ _ Agree);destruct(lookup_scalar env condition)as[value|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   destruct(begin_branch _ _ _ _ _ _ _ _)as[control|r| |r|r]eqn:Begin;cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
   destruct(scheduled_begin_branch iw
    {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
    {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=other|} types0 yes no changed_yes changed_no value env other rest later after
    ltac:(constructor;assumption)H H0 Agree Rest Begin)as[changed[Changed Ready]].
   rewrite Changed;eexists;split;[reflexivity|exact Ready].
 - unfold step_thread in Step|-*;destruct(check_execution_context _ _)as[[]|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   rewrite <-(agree_lookup_scalar _ _ _ Agree);destruct(lookup_scalar env lower)as[lo|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   rewrite <-(agree_lookup_scalar _ _ _ Agree);destruct(lookup_scalar env upper)as[hi|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   rewrite <-(agree_lookup_scalar _ _ _ Agree);destruct(lookup_scalar env step)as[delta|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   rewrite <-(agree_lookup_bindings _ _ _ Agree);destruct(lookup_bindings env initial)as[values|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
   destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[control|r| |r|r]eqn:Begin;cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
   destruct(scheduled_begin_loop iw
    {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
    {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=other|} induction arguments types0 body changed lo hi delta values rest later after
    ltac:(constructor;assumption)H Rest Begin)as[actual[Actual Ready]].
   rewrite Actual;eexists;split;[reflexivity|exact Ready].
Qed.
Theorem scheduled_end_step:forall iw cfg context expected types kind ids env other rest later after memory final,
 environments_agree env other->scheduled_continuations rest later->
 step_thread iw cfg context(ThreadRunning expected types(RegionEnd kind ids)env rest)memory=Returned(after,final)->
 exists changed,step_thread iw cfg context(ThreadRunning expected types(RegionEnd kind ids)other later)memory=Returned(changed,final)/\scheduled_ready after changed.
Proof.
 intros iw cfg context expected types kind ids env other rest later after memory final Agree Rest Step.
 unfold step_thread in Step|-*;destruct(check_execution_context _ _)as[[]|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(exit_eqb _ _);[|discriminate];rewrite <-(agree_lookup_bindings _ _ _ Agree).
 destruct(lookup_bindings env ids)as[values|r| |r|r];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(runtime_arguments_check _ _ _);[|discriminate];destruct(resume_continuation _ _ _)as[control|r| |r|r]eqn:Resume;
 cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
 destruct(scheduled_resume_continuation _ _ _ _ _ Rest Resume)as[actual[Actual Ready]].
 rewrite Actual;eexists;split;[reflexivity|exact Ready].
Qed.
Theorem scheduled_pair_commutes:forall iw cfg context first second following next expected types env other rest later memory middle local final,
 silent_crossing_check first second=true->scheduled_regions following next->environments_agree env other->scheduled_continuations rest later->
 eval_instruction_in_context iw cfg context 0 no_nested_runner first env memory=Returned(middle,memory)->
 eval_instruction_in_context iw cfg context 0 no_nested_runner second middle memory=Returned(local,final)->
 final=memory/\exists loaded completed,
 eval_instruction_in_context iw cfg context 0 no_nested_runner second other memory=Returned(loaded,memory)/\
 eval_pure_instruction iw context first loaded=Returned completed/\
 scheduled_ready(ThreadRunning expected types following local rest)(ThreadRunning expected types next completed later).
Proof.
 intros iw cfg context first second following next expected types env other rest later memory middle local final Check Following Agree Rest First Second.
 apply andb_true_iff in Check as[Pure Independent].
 destruct(readonly_instructions_commute _ _ _ _ _ _ _ _ _ _ _ _ _ Independent First Second)as[Memory[early[complete[Early[Complete Same]]]]];subst final.
 destruct(scheduled_instruction_agreement _ _ _ _ _ _ _ _ _ Agree Early)as[loaded[Loaded LoadedSame]].
 destruct(scheduled_instruction_agreement _ _ _ _ _ _ _ _ _ LoadedSame Complete)as[completed[Completed CompletedSame]].
 rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure)in Completed.
 destruct(eval_pure_instruction _ _ _ _)as[actual|r| |r|r]eqn:PureRun;cbn[bind_execution]in Completed;try discriminate;inversion Completed;subst actual.
 split;[reflexivity|];exists loaded,completed;split;[exact Loaded|];split;[exact PureRun|constructor;[exact Following| |exact Rest]].
 intros id;rewrite(Same id);exact(CompletedSame id).
Qed.
Fixpoint run_scheduled_thread_steps count iw cfg context control memory:=match count with
 |O=>Returned(control,memory)
 |S rest=>bind_execution(step_thread iw cfg context control memory)(fun '(next,stored)=>run_scheduled_thread_steps rest iw cfg context next stored)end.
Definition scheduled_window_enabled iw cfg context control memory:=match control with
 |ThreadRunning _ _ (RegionDo first(RegionDo second _))env _=>silent_crossing_check first second=true->
 exists middle local,eval_instruction_in_context iw cfg context 0 no_nested_runner first env memory=Returned(middle,memory)/\
 eval_instruction_in_context iw cfg context 0 no_nested_runner second middle memory=Returned(local,memory)
 |_=>True end.
Definition scheduled_pair_head control:=match control with
 |ThreadRunning _ _ (RegionDo first(RegionDo second _))_ _=>silent_crossing_check first second=true|_=>False end.
Theorem scheduled_controls_advance:forall iw cfg context source target memory,
 scheduled_controls iw context source target->target<>ThreadFinished->
 (source<>ThreadFinished->exists next stored,step_thread iw cfg context source memory=Returned(next,stored))->
 scheduled_window_enabled iw cfg context source memory->
 exists count after changed final,(count<=2)%nat/\((count<=1)%nat\/scheduled_pair_head source)/\run_scheduled_thread_steps count iw cfg context source memory=Returned(after,final)/\
 step_thread iw cfg context target memory=Returned(changed,final)/\scheduled_controls iw context after changed.
Proof.
 intros iw cfg context source target memory Coupled Runnable Available Window.
 destruct Coupled as[source target Ready|source expected types first following env local rest Pure PureRun Ready].
 - assert(SourceRunning:source<>ThreadFinished)by(intro Finished;inversion Ready;subst;congruence).
   destruct(Available SourceRunning)as[after[final Step]].
   inversion Ready as[|expected types body changed env other rest later Regions Agree Rest];subst;[contradiction|].
   inversion Regions;subst.
   + destruct(scheduled_end_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agree Rest Step)as[actual[Actual Next]].
     exists 1%nat,after,actual,final;split;[lia|];split;[left;lia|];split;[cbn[run_scheduled_thread_steps];rewrite Step;reflexivity|];split;[exact Actual|constructor;exact Next].
   + destruct(scheduled_regular_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 Agree Rest Step)as[actual[Actual Next]].
     exists 1%nat,after,actual,final;split;[lia|];split;[left;lia|];split;[cbn[run_scheduled_thread_steps];rewrite Step;reflexivity|];split;[exact Actual|constructor;exact Next].
   + destruct(Window H)as[middle[local[First Second]]].
     destruct(scheduled_pair_commutes iw cfg context first second following next expected types env other rest later memory middle local memory H H0 Agree Rest First Second)
      as[Memory[loaded[completed[Load[PureRun Next]]]]].
     assert(Context:check_execution_context iw context=Returned tt).
     { unfold eval_instruction_in_context in First;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
     pose proof(proj1(andb_true_iff _ _)H)as[Pure Independent].
     destruct(readonly_independence_primitives _ _ Independent)as[FirstPrimitive SecondPrimitive].
     exists 2%nat,(ThreadRunning expected types following local rest),
      (ThreadRunning expected types(RegionDo first next)loaded later),memory;split;[lia|];split;[right;exact H|];split.
     * cbn[run_scheduled_thread_steps].
       rewrite(step_thread_primitive_correspondence iw cfg context expected types first(RegionDo second following)env rest memory 0 no_nested_runner FirstPrimitive Context),First;cbn[bind_execution].
       rewrite(step_thread_primitive_correspondence iw cfg context expected types second following middle rest memory 0 no_nested_runner SecondPrimitive Context),Second;reflexivity.
     * split.
       -- rewrite(step_thread_primitive_correspondence iw cfg context expected types second(RegionDo first next)other later memory 0 no_nested_runner SecondPrimitive Context),Load;reflexivity.
       -- eapply ScheduledPending;[exact Pure|exact PureRun|exact Next].
 - exists 0%nat,source,(ThreadRunning expected types following local rest),memory;split;[lia|];split;[left;lia|];split;[reflexivity|];split;[|constructor;exact Ready].
   assert(Primitive:primitive_instruction first=true)by(destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity).
   assert(Context:check_execution_context iw context=Returned tt).
   { unfold eval_pure_instruction in PureRun;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
   rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context).
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure),PureRun;reflexivity.
Qed.
