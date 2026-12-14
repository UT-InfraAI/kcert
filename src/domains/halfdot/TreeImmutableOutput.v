(** The actual chosen canonical post region is bound to immutable original
    operand observations. The fallback is the original ordered computation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames execution.IterationFootprints execution.IterationControl prefix.ScalarPrefixProvenance halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax LeaderDecodedLoop PublishedLeaderFold LeaderExactFallback.
From Kcert.Analyses Require Import admission.AdmissionCertificate.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch publication.OwnedPublishedWordArray.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import OriginalFallbackOperandIdentity.
From Kcert.Domains.halfdot Require Import CanonicalImmutableFallback.
From Kcert.Domains.halfdot Require Import CanonicalLeaderOutputExecution.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Domains.halfdot Require Import TreeOutputSyntax TreeLeaderOutputExecution PublishedReductionTree.
From Kcert.Analyses Require Import halfdot.ReductionPlanExecution.
From Kcert.Domains.halfdot Require Import CanonicalImmutableOutput.
Definition tree_output_ordered_syntax ids original following actual lanes fresh
 (checked:checked_tree_output_syntax ids original following actual lanes fresh):
 checked_canonical_output_syntax ids original following(canonical_output_leader ids original following).
Proof.
 refine(@Build_checked_canonical_output_syntax ids original following(canonical_output_leader ids original following)
 (tree_output_original _ _ _ _ _ _ checked) _ _ _ eq_refl).
 - exact(tree_output_lower _ _ _ _ _ _ checked).
 - exact(tree_output_stride _ _ _ _ _ _ checked).
 - exact(tree_output_seed _ _ _ _ _ _ checked).
Defined.
Record checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh := {
 tree_immutable_syntax:checked_tree_output_syntax ids original following actual lanes fresh;
 tree_immutable_transport:checked_original_fallback_transport iw facts
 (output_original_induction _ _(tree_output_original _ _ _ _ _ _ tree_immutable_syntax))
 (output_original_carry _ _(tree_output_original _ _ _ _ _ _ tree_immutable_syntax))upper
 (output_original_form _ _(tree_output_original _ _ _ _ _ _ tree_immutable_syntax))parameters schema output;
 tree_immutable_excluded:result_ids_disjointb(original_operand_entry_ids(output_original_form _ _(tree_output_original _ _ _ _ _ _ tree_immutable_syntax)))
 [output_leader_result_id ids;output_leader_flag_id ids;output_condition_id ids]=true
}.
Definition certify_tree_immutable_output(rules:list admission_rule)iw facts upper parameters schema output ids original following actual lanes fresh:
 option(checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh).
Proof.
 destruct(certify_tree_output_syntax ids original following actual lanes fresh)as[syntax|];[|exact None].
 destruct(certify_original_fallback_transport rules iw facts
 (output_original_induction _ _(tree_output_original _ _ _ _ _ _ syntax))
 (output_original_carry _ _(tree_output_original _ _ _ _ _ _ syntax))upper
 (output_original_form _ _(tree_output_original _ _ _ _ _ _ syntax))parameters schema output)as[transport|];[|exact None].
 destruct(result_ids_disjointb(original_operand_entry_ids(output_original_form _ _(tree_output_original _ _ _ _ _ _ syntax)))
 [output_leader_result_id ids;output_leader_flag_id ids;output_condition_id ids])eqn:Excluded;[|exact None].
 exact(Some{|tree_immutable_syntax:=syntax;tree_immutable_transport:=transport;tree_immutable_excluded:=Excluded|}).
Defined.
Definition tree_immutable_ordered_shadow iw facts upper parameters schema output ids original following actual lanes fresh
 (checked:checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh):
 checked_canonical_immutable_output iw facts upper parameters schema output ids original following(canonical_output_leader ids original following).
Proof.
 refine(@Build_checked_canonical_immutable_output iw facts upper parameters schema output ids original following(canonical_output_leader ids original following)
 (tree_output_ordered_syntax _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked)) _ _).
 - exact(tree_immutable_transport _ _ _ _ _ _ _ _ _ _ _ _ checked).
 - exact(tree_immutable_excluded _ _ _ _ _ _ _ _ _ _ _ _ checked).
Defined.
Theorem actual_checked_tree_immutable_output:forall iw facts upper parameters schema output ids original following actual lanes fresh
 (checked:checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh)
 ,
 let shadow:=tree_immutable_ordered_shadow _ _ _ _ _ _ _ _ _ _ _ _ checked in
 let syntax:=immutable_output_syntax _ _ _ _ _ _ _ _ _ _ shadow in
 let source:=output_checked_original _ _ _ _ syntax in
 let program:=tree_output_program _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked)in
 forall cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result reference
 context fuel parent memory partial_view flag_view published count final output_view slots,
 length published=lanes->
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)source_memory facts source_parent->
 0<=count<scalar_half iw Index->count<=upper->
 environments_agree_on(original_operand_entry_ids(output_original_form _ _ source))source_parent parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries memory)->memory_framing slots source_memory(owned_caller_projection entries memory)->
 collect_original_half_dot_operand_prefixes(Z.to_nat count)
 (output_original_form _ _ source)source_fuel iw cfg source_context source_parent
 (output_original_induction _ _ source)
 (output_original_carry _ _ source)0 source_memory=Returned source_samples->
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ source))local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned reference->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view(Z.of_nat(length published))->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view(Z.of_nat(length published))->
 Z.of_nat(length published)<scalar_half iw Index->leader_slots_from iw cfg memory partial_view flag_view 0 published->
 parent(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id(output_leader_ids ids))=Some(MemrefBinding flag_view)->
 lookup_scalar parent(output_lower_id ids)=Returned(Bits Index 0)->
 lookup_scalar parent(output_upper_id ids)=Returned(Bits Index(Z.of_nat(length published)))->
 lookup_scalar parent(output_stride_id ids)=Returned(Bits Index 1)->parent(output_zero_id ids)=Some local_fp32_zero->
 parent(output_one_word_id ids)=Some(leader_flag_binding true)->
 lookup_scalar parent(output_original_upper _ _ source)=Returned(Bits Index count)->
 eval_region_in_context fuel iw cfg context YieldExit[]actual parent memory=Returned([],final)->
 exists sum flag half after remaining,
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view(Z.of_nat(length published))0 local_fp32_zero true published sum flag /\
 (if flag then exists tree_sum,eval_partial_reduction_plan iw(map fst published)(published_tree_plan program)=Returned tree_sum/\
 eval_floating iw(FloatTruncate NearestEven)[tree_sum]=Returned half else half=reference) /\
 after(output_half_id ids)=Some half /\
 eval_region_in_context remaining iw cfg context YieldExit[]following after memory=Returned([],final) /\
 existing_bindings_preserved parent after.
Proof.
 intros iw facts upper parameters schema output ids original following actual lanes fresh checked shadow syntax source program cfg signature values entries
 source_parent source_memory source_context source_fuel source_samples source_result reference context fuel parent memory partial_view flag_view published count final output_view slots
 Length Caller Parameters SourceContext Context Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Run.
 assert(Compiled:compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes=Some program).
 { exact(tree_output_compiled _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked)). }
 rewrite(tree_output_actual _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked))in Run.
 destruct(actual_tree_output_with_selected_parent ids original following syntax fresh lanes program iw cfg context fuel parent memory partial_view flag_view published count final
 Compiled Length Context PA FA Range Published PV FV Lower Upper Stride Zero One Count Run)
 as(sum&flag&half&selected_parent&after&remaining&Leader&Selected&Branch&SelectedFrame&Outside&Half&Following&AfterFrame).
 exists sum,flag,half,after,remaining;split;[exact Leader|];split;[|repeat split;assumption].
 destruct flag;[exact Selected|].
 assert(SelectedAgreement:environments_agree_on(original_operand_entry_ids(output_original_form _ _ source))source_parent selected_parent).
 { intros id Member;rewrite Outside.
   - apply Agree;exact Member.
   - eapply result_ids_disjointb_sound;[exact(immutable_output_leader_excluded _ _ _ _ _ _ _ _ _ _ shadow)|exact Member]. }
 assert(FallbackLower:lookup_scalar selected_parent(output_original_lower _ _ source)=Returned(Bits Index 0)).
 { unfold source;rewrite(output_lower_agrees _ _ _ _ syntax);apply lookup_scalar_actual_binding in Lower.
   unfold lookup_scalar;rewrite(SelectedFrame _ _ Lower);reflexivity. }
 assert(FallbackUpper:lookup_scalar selected_parent(output_original_upper _ _ source)=Returned(Bits Index count)).
 { apply lookup_scalar_actual_binding in Count;unfold lookup_scalar;rewrite(SelectedFrame _ _ Count);reflexivity. }
 assert(FallbackStride:lookup_scalar selected_parent(output_original_stride _ _ source)=Returned(Bits Index 1)).
 { unfold source;rewrite(output_stride_agrees _ _ _ _ syntax);apply lookup_scalar_actual_binding in Stride.
   unfold lookup_scalar;rewrite(SelectedFrame _ _ Stride);reflexivity. }
 assert(FallbackSeed:lookup_bindings selected_parent[output_original_seed _ _ source]=Returned[local_fp32_zero]).
 { unfold source;rewrite(output_seed_agrees _ _ _ _ syntax);cbn[lookup_bindings];rewrite(SelectedFrame _ _ Zero);reflexivity. }
 cbn[tree_selected_output_region]in Branch.
 destruct(actual_canonical_fallback_immutable_fold_and_truncation ids original source iw cfg signature schema values entries parameters facts upper output
 (immutable_output_transport _ _ _ _ _ _ _ _ _ _ shadow)source_parent selected_parent source_memory memory source_context context source_fuel remaining count source_samples[half]memory output_view slots
 Caller Parameters SourceContext Context Models CountRange CountUpper SelectedAgreement Output Slots Headers Frame Original
 FallbackLower FallbackUpper FallbackStride FallbackSeed Branch)
 as(fallback_sum&fallback_half&Values&Memory&FallbackFold&FallbackTruncate).
 inversion Values;subst fallback_half.
 eapply leader_complete_original_zero_fallback_exact;
 [exact(output_original_extended_distinct _ _ source)|apply checked_original_output_carry_product_distinct|exact SourceFold|exact FallbackFold|exact SourceTruncate|exact FallbackTruncate].
Qed.
