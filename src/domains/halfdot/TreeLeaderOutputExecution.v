(** The finite canonical region derives actual leader, lazy fallback, and half-result traces. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StaticStructured StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace execution.StructuredBindingFrame execution.RuntimeResultReadFrames readonly.ReadonlyPrefixReadSetTransport execution.IterationControl execution.IterationFootprints prefix.PrefixExecution prefix.ScalarPrefixProvenance halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads PublishedLeaderFold LeaderDecodedSyntax LeaderDecodedLoop LeaderDecodedFor LeaderGuardedDispatch.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotTailExecution.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Domains.halfdot Require Import OriginalFallbackExecution.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Domains.halfdot Require Import TreeOutputSyntax PublishedReductionTree PublishedReductionFastExecution.
From Kcert.Analyses Require Import halfdot.ReductionPlanExecution.
Definition tree_selected_output_region ids original program(flag:bool):=
 if flag then published_tree_fast_region program(output_fast_half_id ids)else canonical_output_fallback ids original.
Definition tree_selected_output_trace iw ids original following
 (base:checked_canonical_output_syntax ids original following(canonical_output_leader ids original following))program(published:list(runtime_binding*bool))(flag:bool)half:=
 if flag then exists sum,eval_partial_reduction_plan iw(map fst published)(published_tree_plan program)=Returned sum/\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half
 else exists samples result,half_dot_fold_trace iw
 (half_dot_suffix(output_original_form _ _(output_checked_original _ _ _ _ base)))local_fp32_zero samples result/\
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned half.
From Kcert.Domains.halfdot Require Import ActualRegionPrefixBoundary.
Theorem actual_tree_output_with_selected_parent_and_prefix:forall ids original following
 (checked:checked_canonical_output_syntax ids original following(canonical_output_leader ids original following))
 fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final,
 compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes=Some program->
 length published=lanes->check_execution_context iw context=Returned tt->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view(Z.of_nat(length published))->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view(Z.of_nat(length published))->
 Z.of_nat(length published)<scalar_half iw Index ->leader_slots_from iw cfg memory partial_view flag_view 0 published ->
 parent(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id(output_leader_ids ids))=Some(MemrefBinding flag_view)->
 lookup_scalar parent(output_lower_id ids)=Returned(Bits Index 0)->
 lookup_scalar parent(output_upper_id ids)=Returned(Bits Index(Z.of_nat(length published)))->
 lookup_scalar parent(output_stride_id ids)=Returned(Bits Index 1)->
 parent(output_zero_id ids)=Some local_fp32_zero ->parent(output_one_word_id ids)=Some(leader_flag_binding true)->
 lookup_scalar parent(output_original_upper _ _(output_checked_original _ _ _ _ checked))=Returned(Bits Index count)->
 eval_region_in_context fuel iw cfg context YieldExit[](tree_output_leader ids original following program)parent memory=Returned([],final)->
 exists sum flag half selected_parent after remaining,
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view(Z.of_nat(length published))0 local_fp32_zero true published sum flag /\
 tree_selected_output_trace iw ids original following checked program published flag half /\
 eval_region_in_context remaining iw cfg context YieldExit[FloatingType Binary16]
  (tree_selected_output_region ids original program flag) selected_parent memory=Returned([half],memory) /\
 existing_bindings_preserved parent selected_parent /\
 (forall id,~In id[output_leader_result_id ids;output_leader_flag_id ids;output_condition_id ids]->selected_parent id=parent id) /\
 after(output_half_id ids)=Some half /\
 eval_region_in_context remaining iw cfg context YieldExit[]following after memory=Returned([],final) /\
 existing_bindings_preserved parent after /\
 (forall continuation,thread_execution iw cfg context
 (ThreadRunning YieldExit[](tree_output_leader ids original following program)parent continuation)memory
 (ThreadRunning YieldExit[]following after continuation)memory).
Proof.
 intros ids original following checked fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final
 Compiled Length Context PA FA Range Slots PV FV Lower Upper Stride Zero One Count Run.
 unfold tree_output_leader in Run.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Run)as(leader_fuel&leader_env&leader_memory&Fuel&Leader&Following).
 assert(Initial:lookup_bindings parent[output_zero_id ids;output_one_word_id ids]=Returned[local_fp32_zero;leader_flag_binding true]).
 { cbn[lookup_bindings];rewrite Zero,One;reflexivity. }
 destruct(actual_decoded_leader_for_complete_trace iw cfg context leader_fuel parent memory
 (output_lower_id ids)(output_upper_id ids)(output_stride_id ids)(output_zero_id ids)(output_one_word_id ids)
 (output_leader_result_id ids)(output_leader_flag_id ids)(output_leader_ids ids)
 partial_view flag_view published local_fp32_zero true leader_env leader_memory PA FA Range Slots PV FV Lower Upper Stride Initial Leader)
 as(sum&flag&LeaderMemory&BindLeader&Trace).
 subst leader_memory.
 destruct(actual_bind_runtime_pair_lookups _ _ _ _ _ _ BindLeader)as[Sum Flag].
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Following)as(test_fuel&test_env&test_memory&TestFuel&Test&Next).
 assert(LeaderOne:leader_env(output_one_word_id ids)=Some(leader_flag_binding true)).
 { eapply bind_runtime_values_preserves_existing;[exact BindLeader|exact One]. }
 unfold canonical_output_test in Test.
 destruct(actual_leader_collective_flag_test _ _ _ _ _ _ _ _ _ _ _ _ _ Flag LeaderOne Test)as[Condition TestMemory].
 subst test_memory.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Next)as(choice_fuel&after&choice_memory&ChoiceFuel&Choice&Postfix).
 unfold tree_output_choice in Choice.
 destruct(actual_leader_guarded_if_dispatch iw cfg context choice_fuel test_env memory(output_condition_id ids)[output_half_id ids][FloatingType Binary16]
 (published_tree_fast_region program(output_fast_half_id ids))(canonical_output_fallback ids original)flag after choice_memory Condition Choice)as[values[Branch BindChoice]].
 assert(TestFrame:existing_bindings_preserved parent test_env).
 { intros id value Known;eapply structured_instruction_preserves_existing;[exact Test|].
   eapply bind_runtime_values_preserves_existing;[exact BindLeader|exact Known]. }
 assert(TestOutside:forall id,~In id[output_leader_result_id ids;output_leader_flag_id ids;output_condition_id ids]->test_env id=parent id).
 { intros id Excluded.
   rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Test id ltac:(cbn[instruction_result_ids];intro Inside;apply Excluded;cbn in Inside;cbn;tauto)).
   eapply bind_runtime_values_outside_ids;[exact BindLeader|intro Inside;apply Excluded;cbn in *;tauto]. }
 assert(TestSum:test_env(output_leader_result_id ids)=Some sum).
 { eapply structured_instruction_preserves_existing;[exact Test|exact Sum]. }
 destruct flag.
 - cbn[leader_selected_branch]in Branch.
   assert(TreeView:test_env(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view)).
   { apply TestFrame;exact PV. }
   assert(Extent:Z.of_nat(length published)<=scalar_modulus iw Index).
   { pose proof(index_half_below_modulus iw);lia. }
   destruct(actual_published_tree_fast_output published iw cfg context(leader_partial_view_id(output_leader_ids ids))partial_view flag_view
    (Z.of_nat(length published))fresh lanes program(output_fast_half_id ids)test_env memory choice_fuel values choice_memory
    Compiled Length Context TreeView PA Slots ltac:(rewrite<-Length;lia)Extent Branch)
   as(tree_sum&half&Values&Memory&Plan&Tree&Truncate).
   subst values choice_memory;exists sum,true,half,test_env,after,choice_fuel;split;[exact Trace|];split.
   + exists tree_sum;split;assumption.
   +
     split;[exact Branch|];split;[exact TestFrame|];split;[exact TestOutside|].
     split;[eapply actual_bind_runtime_single_lookup;exact BindChoice|];split;[exact Postfix|].
     split.
     { intros id value Known;eapply bind_runtime_values_preserves_existing;[exact BindChoice|apply TestFrame;exact Known]. }
     intros continuation;unfold tree_output_leader.
     eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Leader]|].
     eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Test]|].
     eapply actual_successful_instruction_reaches_tail;[exact Context|exact Choice].
 - cbn[leader_selected_branch]in Branch.
   assert(FallbackLower:lookup_scalar test_env(output_original_lower _ _(output_checked_original _ _ _ _ checked))=Returned(Bits Index 0)).
   { rewrite(output_lower_agrees _ _ _ _ checked);apply lookup_scalar_actual_binding in Lower.
     unfold lookup_scalar;rewrite(TestFrame _ _ Lower);reflexivity. }
   assert(FallbackUpper:lookup_scalar test_env(output_original_upper _ _(output_checked_original _ _ _ _ checked))=Returned(Bits Index count)).
   { apply lookup_scalar_actual_binding in Count;unfold lookup_scalar;rewrite(TestFrame _ _ Count);reflexivity. }
   assert(FallbackStride:lookup_scalar test_env(output_original_stride _ _(output_checked_original _ _ _ _ checked))=Returned(Bits Index 1)).
   { rewrite(output_stride_agrees _ _ _ _ checked);apply lookup_scalar_actual_binding in Stride.
     unfold lookup_scalar;rewrite(TestFrame _ _ Stride);reflexivity. }
   assert(FallbackSeed:lookup_bindings test_env[output_original_seed _ _(output_checked_original _ _ _ _ checked)]=Returned[local_fp32_zero]).
   { rewrite(output_seed_agrees _ _ _ _ checked);cbn[lookup_bindings];rewrite(TestFrame _ _ Zero);reflexivity. }
   destruct(actual_canonical_fallback_original_fold_and_truncation ids original(output_checked_original _ _ _ _ checked)
    iw cfg context choice_fuel test_env memory 0 count 1 local_fp32_zero values choice_memory
    FallbackLower FallbackUpper FallbackStride FallbackSeed Branch)as(samples&result&half&Values&Memory&Fold&Truncate).
   subst values choice_memory;exists sum,false,half,test_env,after,choice_fuel;split;[exact Trace|];split.
   + exists samples,result;split;assumption.
   + split;[exact Branch|];split;[exact TestFrame|];split;[exact TestOutside|].
     split;[eapply actual_bind_runtime_single_lookup;exact BindChoice|];split;[exact Postfix|].
     split.
     { intros id value Known;eapply bind_runtime_values_preserves_existing;[exact BindChoice|apply TestFrame;exact Known]. }
     intros continuation;unfold tree_output_leader.
     eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Leader]|].
     eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Test]|].
     eapply actual_successful_instruction_reaches_tail;[exact Context|exact Choice].
Qed.

Theorem actual_tree_output_with_selected_parent:forall ids original following
 (checked:checked_canonical_output_syntax ids original following(canonical_output_leader ids original following))
 fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final,
 compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes=Some program->
 length published=lanes->check_execution_context iw context=Returned tt->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view(Z.of_nat(length published))->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view(Z.of_nat(length published))->
 Z.of_nat(length published)<scalar_half iw Index ->leader_slots_from iw cfg memory partial_view flag_view 0 published ->
 parent(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id(output_leader_ids ids))=Some(MemrefBinding flag_view)->
 lookup_scalar parent(output_lower_id ids)=Returned(Bits Index 0)->
 lookup_scalar parent(output_upper_id ids)=Returned(Bits Index(Z.of_nat(length published)))->
 lookup_scalar parent(output_stride_id ids)=Returned(Bits Index 1)->
 parent(output_zero_id ids)=Some local_fp32_zero ->parent(output_one_word_id ids)=Some(leader_flag_binding true)->
 lookup_scalar parent(output_original_upper _ _(output_checked_original _ _ _ _ checked))=Returned(Bits Index count)->
 eval_region_in_context fuel iw cfg context YieldExit[](tree_output_leader ids original following program)parent memory=Returned([],final)->
 exists sum flag half selected_parent after remaining,
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view(Z.of_nat(length published))0 local_fp32_zero true published sum flag /\
 tree_selected_output_trace iw ids original following checked program published flag half /\
 eval_region_in_context remaining iw cfg context YieldExit[FloatingType Binary16]
  (tree_selected_output_region ids original program flag) selected_parent memory=Returned([half],memory) /\
 existing_bindings_preserved parent selected_parent /\
 (forall id,~In id[output_leader_result_id ids;output_leader_flag_id ids;output_condition_id ids]->selected_parent id=parent id) /\
 after(output_half_id ids)=Some half /\
 eval_region_in_context remaining iw cfg context YieldExit[]following after memory=Returned([],final) /\
 existing_bindings_preserved parent after.
Proof.
 intros ids original following checked fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final
 Compiled Length Context PA FA Range Slots PV FV Lower Upper Stride Zero One Count Run.

 destruct(actual_tree_output_with_selected_parent_and_prefix ids original following checked fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final
 Compiled Length Context PA FA Range Slots PV FV Lower Upper Stride Zero One Count Run)
 as(sum&flag&half&selected_parent&after&remaining&Leader&Selected&Branch&SelectedFrame&Outside&Half&Following&AfterFrame&Prefix).
 exists sum,flag,half,selected_parent,after,remaining;tauto.
Qed.
