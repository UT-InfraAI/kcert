(** Actual generated fast output exposes its loaded tree and final conversion. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Domains.halfdot Require Import PublishedReductionTree.
From Kcert.Analyses Require Import halfdot.ReductionPlanExecution base.BalancedReductionPlan prefix.PrefixExecution.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution LeaderDecodedLoop.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Definition published_tree_fast_region program result :=
 fold_right RegionDo
 (RegionDo(FloatingInstruction result(FloatTruncate NearestEven)[published_tree_result program])
 (RegionEnd YieldExit[result]))(published_tree_instructions program).
Theorem actual_published_tree_fast_output:forall published iw cfg context view_id partial_view flag_view extent fresh lanes program result env memory fuel values final,
 compile_published_tree view_id fresh lanes=Some program->length published=lanes->
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 partial_view)->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent->
 leader_slots_from iw cfg memory partial_view flag_view 0 published->
 Z.of_nat lanes<=extent->extent<=scalar_modulus iw Index->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
 (published_tree_fast_region program result)env memory=Returned(values,final)->
 exists sum half,values=[half]/\final=memory/\
 balanced_reduction_plan lanes=Some(published_tree_plan program)/\
 eval_partial_reduction_plan iw(map fst published)(published_tree_plan program)=Returned sum/\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros published iw cfg context view_id partial_view flag_view extent fresh lanes program result env memory fuel values final
 Compiled Length Context View Access Slots Size Extent Run.
 unfold published_tree_fast_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Truncate]]]].
 destruct(compiled_published_tree_uses_released_slots published iw cfg context view_id partial_view flag_view extent fresh lanes program env memory fuel remaining local state
 Compiled Length Context View Access Slots Size Extent Prefix)as[Plan[sum[Tree[Binding Memory]]]];subst state.
 destruct(actual_truncate_yield_one _ _ _ _ _ _ _ _ _ _ _ Binding Truncate)as[half[Values[Memory Half]]].
 exists sum,half;repeat split;assumption.
Qed.
