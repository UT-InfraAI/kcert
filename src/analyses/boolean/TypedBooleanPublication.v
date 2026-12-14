(** * Checked publication retains the post-barrier entry environment.
    The typed sink supplies actual loop results. The checked cast adds the
    encoded flag, and both actual stores retain that complete environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Arith.Arith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence AccessEvents Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission readonly.ReadonlyRegion readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety admission.ValueSuffixControlAdmission execution.StructuredControlFrame publication.PublicationBindingFrame publication.ValidityPublicationValue memory.StoreScheduling collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import boolean.BooleanLanePublicationControl boolean.BooleanLanePublication vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Definition flag_publication_control flag_source flag_result index_id barrier following env :=
 ThreadRunning ReturnExit[](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread.
Inductive typed_boolean_publication_control iw scope cfg context base(sink:checked_value_suffix iw cfg context base)root
 partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following final_facts
 :byte_memory->thread_control->Prop :=
| TypedBooleanReadonly:forall memory control,
 admitted_readonly_suffix_control iw scope cfg context base sink control ->
 structured_control_frame root(publication_bindings partial_source flag_source index_id partial_view flag_view lane)control ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory control
| TypedBooleanPartial:forall memory env,
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory
 (ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread) ->
 admission_environment_models iw cfg(execution_access_context context)base final_facts env ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory
 (ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread)
| TypedBooleanFlag:forall memory env,
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory(flag_publication_control flag_source flag_result index_id barrier following env) ->
 admission_environment_models iw cfg(execution_access_context context)base final_facts env ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory(flag_publication_control flag_source flag_result index_id barrier following env)
| TypedBooleanBarrier:forall memory env,
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory(publication_barrier_control barrier following env) ->
 admission_environment_models iw cfg(execution_access_context context)base final_facts env ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory(publication_barrier_control barrier following env).
Theorem typed_boolean_publication_base :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory control,
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory control ->
 boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control.
Proof. intros;destruct H;[constructor;assumption|assumption|assumption|assumption]. Qed.
Lemma actual_store_step_keeps_environment :forall iw cfg context expected types source value indices following env rest memory active final,
 check_execution_context iw context=Returned tt ->
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source value indices)following)env rest)memory=Returned(active,final) ->
 active=ThreadRunning expected types following env rest.
Proof.
 intros iw cfg context expected types source value indices following env rest memory active final Context Step.
 rewrite(step_thread_primitive_correspondence iw cfg context expected types(StoreInstruction source value indices)following env rest memory 0 no_nested_runner eq_refl Context)in Step.
 destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner(StoreInstruction source value indices)env memory)
 as[[local written]|reason| |reason|reason]eqn:Execute;cbn[bind_execution]in Step;try discriminate.
 pose proof(completed_store_environment _ _ _ _ _ _ _ _ _ _ _ _ Execute)as Same;subst local;inversion Step;reflexivity.
Qed.
Theorem typed_boolean_publication_progress :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control extent
 (cast:contextual_instruction_admission iw scope(suffix_result_facts _ _ _ _ sink)(validity_word_instruction flag_result validity_result)),
 scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
 suffix_types _ _ _ _ sink=boolean_local_types ->suffix_ids _ _ _ _ sink=[partial_result;validity_result] ->
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 admission_lookup(suffix_result_facts _ _ _ _ sink)flag_result=None ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=lane<extent)%Z ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following(contextual_instruction_next _ _ _ _ cast)memory control ->
 (forall env,control<>publication_barrier_control barrier following env) ->
 exists active final,step_thread iw cfg context control memory=Returned(active,final) /\memory_initialized_extension memory final /\
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following(contextual_instruction_next _ _ _ _ cast)final active.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control extent cast Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Cap NotBarrier.
 destruct Cap as[memory control [Typed Shape]Frame|memory env Base Models|memory env Base Models|memory env Base Models].
 - destruct Typed as[env Models|expected facts types region env rest Tree Models Rest|
    expected types facts env alias_operands alias_results alias_types alias_following alias_result_facts rest OperandTypes Copy Following Models Rest].
   + destruct(contextual_instruction_total _ _ _ _ cast cfg context base env memory
      (N.to_nat(contextual_instruction_budget _ _ _ _ cast))Scope Context Models Extension(Nat.le_refl _))
      as[local[written[Execute[NextModels NextMemory]]]].
     assert(Same:written=memory)by(eapply readonly_primitive_memory with(instruction:=validity_word_instruction flag_result validity_result);[reflexivity|exact Execute]);subst written.
     assert(Step:step_thread iw cfg context(ThreadRunning ReturnExit[](suffix_region _ _ _ _ sink)env FinishThread)memory=
      Returned(ThreadRunning ReturnExit[](two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)local FinishThread,memory)).
     { rewrite Suffix;unfold boolean_publication_region.
       rewrite(step_thread_primitive_correspondence iw cfg context ReturnExit[](validity_word_instruction flag_result validity_result)
       (two_word_publication_region partial_source partial_result flag_source flag_result index_id barrier following)env FinishThread memory
       (N.to_nat(contextual_instruction_budget _ _ _ _ cast))
       (eval_region_in_context(N.to_nat(contextual_instruction_budget _ _ _ _ cast))iw cfg context)eq_refl Context),Execute;reflexivity. }
     assert(Old:boolean_lane_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
       partial_view flag_view lane barrier following memory(ThreadRunning ReturnExit[](suffix_region _ _ _ _ sink)env FinishThread)).
     { constructor;[constructor;[constructor;exact Models|exact Shape]|exact Frame]. }
     destruct(boolean_publication_actual_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Old NotBarrier)as[active[final[Actual[Initialized Next]]]].
     rewrite Step in Actual;injection Actual as Active Final;subst active final.
     eexists;exists memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|];eapply TypedBooleanPartial;[exact Next|exact NextModels].
   + assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink(ThreadRunning expected types region env rest)).
     { constructor;[econstructor;eassumption|exact Shape]. }
     assert(NotReady:forall local,ThreadRunning expected types region env rest<>ThreadRunning ReturnExit[](suffix_region _ _ _ _ sink)local FinishThread).
     { intros local Equal;inversion Equal;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
     destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension NotReady)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
     eapply TypedBooleanReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
   + assert(Current:admitted_readonly_suffix_control iw scope cfg context base sink
      (ThreadRunning YieldExit alias_types(RegionEnd YieldExit alias_operands)env
       (ResumeBranch(suffix_value_parent expected types alias_results alias_following env)rest))).
     { constructor;[eapply SuffixValueControlAlias;eassumption|exact Shape]. }
     destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Current Extension
      ltac:(intros local Equal;discriminate))as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[apply memory_initialized_extension_refl|].
     eapply TypedBooleanReadonly;[exact Next|];eapply actual_publication_binding_frame_step;eassumption.
 - destruct(boolean_publication_actual_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Base NotBarrier)as[active[final[Step[Initialized Next]]]].
   pose proof(actual_store_step_keeps_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Step)as Active.
   unfold two_word_publication_region in Active;subst active.
   exists(ThreadRunning ReturnExit[](flag_publication_region flag_source flag_result index_id barrier following)env FinishThread),final;
   split;[exact Step|];split;[exact Initialized|];eapply TypedBooleanFlag;[exact Next|exact Models].
 - destruct(boolean_publication_actual_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Base NotBarrier)as[active[final[Step[Initialized Next]]]].
   pose proof(actual_store_step_keeps_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Step)as Active.
   unfold flag_publication_control,flag_publication_region in Active;subst active.
   exists(publication_barrier_control barrier following env),final;split;[exact Step|];split;[exact Initialized|];constructor;assumption.
 - exfalso;apply(NotBarrier env);reflexivity.
Qed.
Theorem typed_boolean_barrier_environment :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory env,
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory(publication_barrier_control barrier following env) ->
 admission_environment_models iw cfg(execution_access_context context)base final_facts env.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following final_facts memory env Suffix Cap.
 inversion Cap;subst;try discriminate;try assumption.
 destruct H as[_ Shape];unfold publication_barrier_control in Shape;inversion Shape;subst.
 - match goal with E:suffix_region _ _ _ _ sink = _ |- _ => rewrite Suffix in E;discriminate end.
 - match goal with R:ReadonlyRegion.readonly_regionb _ = true |- _ => cbn[ReadonlyRegion.readonly_regionb ReadonlyRegion.readonly_instructionb]in R;discriminate end.
Qed.
Theorem typed_boolean_publication_progress_preserves :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following memory control extent
 (cast:contextual_instruction_admission iw scope(suffix_result_facts _ _ _ _ sink)(validity_word_instruction flag_result validity_result))active final,
 scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
 suffix_types _ _ _ _ sink=boolean_local_types ->suffix_ids _ _ _ _ sink=[partial_result;validity_result] ->
 suffix_region _ _ _ _ sink=boolean_publication_region partial_source partial_result flag_source flag_result validity_result index_id barrier following ->
 admission_lookup(suffix_result_facts _ _ _ _ sink)flag_result=None ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=lane<extent)%Z ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following(contextual_instruction_next _ _ _ _ cast)memory control ->
 (forall env,control<>publication_barrier_control barrier following env) ->
 step_thread iw cfg context control memory=Returned(active,final) ->memory_initialized_extension memory final /\
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following(contextual_instruction_next _ _ _ _ cast)final active.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following memory control extent cast active final
 Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Cap NotBarrier Step.
 destruct(typed_boolean_publication_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cast
 Scope Context Extension Types Ids Suffix Absent PartialAccess FlagAccess Different Range Cap NotBarrier)as[next[written[Actual[Initialized Next]]]].
 rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem other_owner_write_preserves_typed_boolean_publication :forall iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory control final event extent,
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts memory control ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 view_space partial_view=WorkgroupSpace ->view_space flag_view=WorkgroupSpace ->
 lane=Z.of_N(context_thread(execution_access_context context)) ->write_event_effect cfg memory final event ->event_valid iw cfg memory event ->
 (dense_lane_publication_event event /\event_owner event<>execution_access_context context) \/event_domain event=GlobalDomain ->
 typed_boolean_publication_control iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id
 partial_view flag_view lane barrier following final_facts final control.
Proof.
 intros iw scope cfg context base sink root partial_source partial_result flag_source flag_result validity_result index_id partial_view flag_view lane barrier following final_facts memory control final event extent
 Cap PartialAccess FlagAccess PartialSpace FlagSpace Lane Effect Valid Event.
 destruct Cap;[eapply TypedBooleanReadonly;eassumption| | |].
 all:econstructor;[eapply other_owner_write_preserves_boolean_publication_control;[eassumption|exact PartialAccess|exact FlagAccess|exact PartialSpace|exact FlagSpace|exact Lane|exact Effect|exact Valid|exact Event]|eassumption].
Qed.
