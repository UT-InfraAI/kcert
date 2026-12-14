(** The finite post certificate supplies a complete actual active leader run. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValuePrefix correspondence.OwnedPostDispatch base.CheckedVoidDispatch prefix.PrimitivePrefixControl prefix.PurePrefixCorrespondence prefix.PrefixExecution publication.PublicationBindingFrame correspondence.CanonicalPostSyntax correspondence.CanonicalPostFactory correspondence.CanonicalOutputTotality correspondence.ActualActiveCanonicalGuard admission.PrimitivePrefixAdmissionControl execution.IterationFootprints contextual.ContextualValueControlAdmission readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_active_canonical_post_constructs_leader_run:forall iw shape facts roles parameters prefix region
 (checked:checked_canonical_post iw shape facts roles parameters prefix region)cfg context memory initial batch batch_upper column column_upper,
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)memory(canonical_post_upgraded_facts facts roles)initial->
 initial(canonical_tid_id roles)=Some(ScalarBinding(Bits Index 0))->initial(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0))->
 initial(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->initial(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 initial(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->initial(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper))->
 batch<batch_upper->column<column_upper->
 let dispatch:=canonical_dispatch _ _ _ _ _ _ _ checked in
 exists guard_fuel remaining local final fuel,
 eval_instruction_prefix guard_fuel iw cfg context(postrelease_prefix _ _ _ _ dispatch)initial memory=Returned(remaining,(local,memory)) /\
 existing_bindings_preserved initial local /\
 admission_environment_models iw cfg(execution_access_context context)memory
 (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch))local /\
 thread_execution iw cfg context(ThreadRunning ReturnExit[]region initial FinishThread)memory
 (ThreadRunning YieldExit[](postrelease_yes _ _ _ _ dispatch)local
 (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)local)FinishThread))memory /\
 eval_region_in_context fuel iw cfg context YieldExit[](postrelease_yes _ _ _ _ dispatch)local memory=Returned([],final).
Proof.
 intros iw shape facts roles parameters prefix region checked cfg context memory initial batch batch_upper column column_upper
 Scope Context Models Tid Zero Batch BatchUpper Column ColumnUpper BatchLess ColumnLess dispatch.
 unfold dispatch in *.
 set(certificate:=postrelease_prefix_certificate _ _ _ _ dispatch).
 set(guard_fuel:=N.to_nat(contextual_prefix_budget _ _ _ _ certificate)).
 destruct(contextual_prefix_total _ _ _ _ certificate cfg context memory initial memory guard_fuel
 Scope Context Models(memory_initialized_extension_refl memory)ltac:(reflexivity))
 as(remaining&local&guard_memory&Execute&LocalModels&Initialized).
 assert(Memory:guard_memory=memory).
 { eapply readonly_prefix_memory;[exact(postrelease_readonly _ _ _ _ dispatch)|exact Execute]. }
 subst guard_memory.
 unfold certificate,dispatch in Execute.
 assert(True:lookup_scalar local(postrelease_condition _ _ _ _ dispatch)=Returned(Bits(Integer W1)1)).
 { unfold dispatch.
   rewrite(canonical_condition_syntax _ _ _ _ _ _ _ checked).
   rewrite(canonical_guard_syntax _ _ _ _ _ _ _ checked)in Execute.
   eapply actual_canonical_guard_prefix_selects_active_leader;eassumption. }
 destruct(actual_checked_void_branch_entry iw(launch_context_scope shape)cfg context memory
 (contextual_prefix_facts _ _ _ _ certificate)local memory(postrelease_condition _ _ _ _ dispatch)
 (postrelease_yes _ _ _ _ dispatch)(postrelease_no _ _ _ _ dispatch)(postrelease_following _ _ _ _ dispatch)FinishThread
 Scope Context LocalModels(postrelease_condition_checked _ _ _ _ dispatch)(postrelease_yes_tree _ _ _ _ dispatch)
 (postrelease_no_tree _ _ _ _ dispatch)(postrelease_following_tree _ _ _ _ dispatch)(ContextualValueContinuationFinish _ _ _ _ _))
 as(bits&active&Lookup&Active&Step&Typed).
 rewrite True in Lookup;injection Lookup as Same;subst bits.
 cbn[Z.eqb]in Active;subst active.
 set(fuel:=canonical_leader_region_budget _ _ _ _ _ _ _ checked).
 destruct(actual_canonical_leader_ordinary_evaluation_total _ _ _ _ _ _ _ checked cfg context memory local memory fuel
 Scope Context LocalModels(memory_initialized_extension_refl memory)ltac:(reflexivity))as(final&Run&Extension).
 exists guard_fuel,remaining,local,final,fuel;split;[exact Execute|];split.
 - intros id value Known;eapply instruction_prefix_preserves_existing;[exact Execute|exact Known].
 - split;[exact LocalModels|];split;[|exact Run].
   rewrite(postrelease_syntax _ _ _ _ dispatch)at 1;eapply thread_execution_trans.
   + eapply actual_primitive_prefix_control;[exact(postrelease_primitive _ _ _ _ dispatch)|exact Context|exact Execute].
   + eapply thread_execution_once;exact Step.
Qed.
