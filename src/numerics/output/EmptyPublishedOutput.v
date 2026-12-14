(** Zero-length source dots keep their exact original output through every lane. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace halfdot.ActualLaneIndices halfdot.ActualHalfProductPartition halfdot.ImmutablePartitionCorrespondence.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling LeaderPartialArithmetic.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma actual_zero_count_lane_has_no_samples :forall lanes lane samples,
 actual_lane_complete_indices lanes 0 lane samples ->samples=[].
Proof.
 intros lanes lane samples[Indices[Bounds Stop]].
 destruct samples as[|[index[lhs[rhs product]]]rest];[reflexivity|].
 inversion Indices;subst index;inversion Bounds;cbn in *;exfalso;lia.
Qed.
Theorem actual_zero_count_all_lanes_have_no_samples :forall lanes samples,
 length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes 0 lane(nth lane samples[]))->Forall(fun lane=>lane=[])samples.
Proof.
 intros lanes samples Length Complete;apply Forall_forall;intros lane Member.
 destruct(In_nth _ _ [] Member)as[index[Bound At]];rewrite <-At.
 apply actual_zero_count_lane_has_no_samples with(lanes:=lanes)(lane:=index);apply Complete;rewrite <-Length;exact Bound.
Qed.
Theorem actual_zero_count_published_values {product_cap:half_product_cap} :forall iw samples published,
 Forall(fun lane=>lane=[])samples ->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 Forall(fun item=>item=(local_fp32_zero,true))published.
Proof.
 intros iw samples published Empty Traces;induction Traces;[constructor|].
 inversion Empty as[|head tail Equal Rest];subst x.
 unfold actual_local_published_trace in H;destruct y as[partial flag];cbn[fst snd]in H;inversion H;subst.
 constructor;[reflexivity|apply IHTraces;exact Rest].
Qed.
Lemma actual_leader_add_positive_zero :forall iw next,
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[local_fp32_zero;local_fp32_zero]=Returned next ->next=local_fp32_zero.
Proof. intros iw next Add;destruct iw;vm_compute in Add;injection Add;intros Equal;exact(eq_sym Equal). Qed.
Theorem actual_all_zero_leader_fold :forall iw partials result,
 Forall(fun partial=>partial=local_fp32_zero)partials ->leader_partial_fold iw local_fp32_zero partials result ->result=local_fp32_zero.
Proof.
 intros iw partials;induction partials as[|partial rest IH];intros result All Trace.
 - inversion Trace;reflexivity.
 - inversion All as[|head tail Equal Later];subst partial.
   inversion Trace as[|? ? next ? ? Add Following];subst.
   pose proof(actual_leader_add_positive_zero _ _ Add)as Zero;subst next;apply IH;assumption.
Qed.
Theorem actual_empty_published_output_is_original {product_cap:half_product_cap} :forall iw cfg owner memory partial_view flag_view lanes samples published result tail source_result original candidate,
 dense_owned_word_access iw cfg owner memory partial_view(Z.of_nat lanes)->
 dense_owned_word_access iw cfg owner memory flag_view(Z.of_nat lanes)->length samples=lanes ->
 (forall lane,(lane<lanes)%nat ->actual_lane_complete_indices lanes 0 lane(nth lane samples[]))->
 Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view(Z.of_nat lanes)0 local_fp32_zero true published result true ->
 half_dot_fold_trace iw tail local_fp32_zero[]source_result ->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned original ->
 eval_floating iw(FloatTruncate NearestEven)[result]=Returned candidate ->candidate=original.
Proof.
 intros iw cfg owner memory partial_view flag_view lanes samples published result tail source_result original candidate PA FA Length Complete Traces Published Source Original Candidate.
 pose proof(actual_zero_count_all_lanes_have_no_samples _ _ Length Complete)as Empty.
 pose proof((actual_zero_count_published_values (product_cap:=product_cap)) _ _ _ Empty Traces)as Values.
 destruct(actual_published_leader_folds _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Published)as[Fold Flags].
 assert(Partials:Forall(fun partial=>partial=local_fp32_zero)(map fst published)).
 { apply Forall_map;eapply Forall_impl;[|exact Values];intros[partial flag]Equal;inversion Equal;reflexivity. }
 pose proof(actual_all_zero_leader_fold _ _ _ Partials Fold)as Result;subst result.
 inversion Source;subst source_result;rewrite Original in Candidate;injection Candidate;auto.
Qed.
