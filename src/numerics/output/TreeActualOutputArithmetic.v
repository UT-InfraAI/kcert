(** The actual emitted fast branch satisfies the retained stored-output budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR FloatingOps FloatingCompute FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace base.RoundedReductionTree halfdot.OriginalOperandReconstruction.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop PublishedReductionTree PublishedReductionFastExecution.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses.numerics Require Import LeaderTreeArithmetic FP32LocalArithmetic.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar HalfDotGuards FloatingArithmetic.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_published_tree_stored_output_relation:forall published iw cfg context view_id partial_view flag_view extent fresh lanes program result env memory fuel values final
 tail initial samples accumulator reference source_terms chunks,
 compile_published_tree view_id fresh lanes=Some program->length published=lanes->
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 partial_view)->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent->
 leader_slots_from iw cfg memory partial_view flag_view 0 published->
 Z.of_nat lanes<=extent->extent<=scalar_modulus iw Index->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
 (published_tree_fast_region program result)env memory=Returned(values,final)->
 half_dot_fold_trace iw tail initial samples accumulator->half_dot_terms half_binding_units samples=Some source_terms->
 float_binding_product_units initial=Some 0->source_terms<>[]->
 dot_trace_guardb Binary32 DotFP32(length samples)(half_dot_term_norm source_terms)=true->
 dot_trace_guardb Binary16 DotFP32(length samples)(half_dot_term_norm source_terms)=true->
 eval_floating iw(FloatTruncate NearestEven)[accumulator]=Returned reference->
 length chunks=lanes->Permutation source_terms(List.concat chunks)->
 Forall2(local_fp32_reduction_witness iw)chunks(map fst published)->
 dot_trace_guardb Binary32 DotFP32(length source_terms)(reduction_terms_norm source_terms)=true->
 dot_trace_guardb Binary16 DotFP32(length source_terms)(reduction_terms_norm source_terms)=true->
 exists reference_bits actual_bits,reference=FloatingBinding(FloatBits Binary16 reference_bits)/\
 values=[FloatingBinding(FloatBits Binary16 actual_bits)]/\final=memory/\
 floating_budget_equiv Binary16(dot_output_budget DotFP16(length samples)(half_dot_term_norm source_terms))reference_bits actual_bits.
Proof.
 intros published iw cfg context view_id partial_view flag_view extent fresh lanes program result env memory fuel values final
 tail initial samples accumulator reference source_terms chunks Compiled Length ExecutionContext View Access Slots Size Extent Run
 Source Terms Initial Nonempty SourceGuard SourceOut Original Chunks Order Witnesses Guard Out.
 destruct(actual_published_tree_fast_output published iw cfg context view_id partial_view flag_view extent fresh lanes program result env memory fuel values final
 Compiled Length ExecutionContext View Access Slots Size Extent Run)as[sum[half[Values[Memory[Plan[Tree Truncate]]]]]].
 destruct(balanced_leader_stored_output_relation iw lanes(published_tree_plan program)tail initial samples accumulator reference source_terms chunks(map fst published)sum half
 Source Terms Initial Nonempty SourceGuard SourceOut Original Plan Chunks Order Witnesses Tree Guard Out Truncate)
 as[reference_bits[actual_bits[Reference[Actual Budget]]]].
 exists reference_bits,actual_bits;split;[exact Reference|];split;[rewrite Values,Actual;reflexivity|];split;[exact Memory|exact Budget].
Qed.
