(** The copied pure reduction keeps all scoped result bindings identical,
    including the integer output index as well as the FP16 value. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
From Kcert.Analyses.prefix Require Import ScopedPurePrefix.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Forms.distribute_carries Require Import IndependentCarryReduction.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_independent_reduction_bindings:forall bound source data(checked:checked_independent_reduction bound source data)
 source_fuel worker_fuel iw cfg source_context worker_context source_parent worker_parent source_memory worker_memory
 source_remaining worker_remaining source_after worker_after source_final worker_final,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 scoped_renamed_environment(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(fun id=>id)source_parent worker_parent->
 eval_instruction_prefix source_fuel iw cfg source_context(independent_reduction_prefix data)source_parent source_memory=
   Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context(independent_reduction_prefix data)worker_parent worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 scoped_renamed_environment(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(fun id=>id)source_after worker_after/\
 source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros bound source data checked source_fuel worker_fuel iw cfg source_context worker_context source_parent worker_parent source_memory worker_memory
   source_remaining worker_remaining source_after worker_after source_final worker_final SourceContext WorkerContext Entry Source Worker.
 eapply(actual_scoped_copied_pure_prefix_results(independent_reduction_prefix data)
   (fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))
   (RegionEnd YieldExit[independent_reduction_value data])(RegionEnd YieldExit[independent_reduction_value data]));
   [exact SourceContext|exact WorkerContext|exact(independent_reduction_pure _ _ _ checked)|
    exact(scoped_readonly_syntax _ _ _ _ _ _(independent_reduction_transport _ _ _ checked))|exact Entry|exact Source|exact Worker].
Qed.

Theorem parallel_writer_operands_name_member:forall instructions index left right tail,
 parallel_writer_operands index instructions=Some(left,right)->
 In index(structured_name_order(fold_right RegionDo tail instructions)).
Proof.
 induction instructions as[|instruction following IH];intros index left right tail Found;[discriminate|].
 destruct instruction;cbn[parallel_writer_operands]in Found;
   try(solve[cbn[fold_right structured_name_order];apply in_or_app;right;eapply IH;exact Found]).
 destruct operands as[|first[|second[|extra rest]]];
   try(solve[cbn[fold_right structured_name_order];apply in_or_app;right;eapply IH;exact Found]).
 destruct(Nat.eqb result index)eqn:Same.
 - apply Nat.eqb_eq in Same;subst index;cbn[fold_right structured_name_order instruction_name_order elementwise_instruction_ids];left;reflexivity.
 - cbn[fold_right structured_name_order];apply in_or_app;right;eapply IH;exact Found.
Qed.

Theorem independent_reduction_value_in_support:forall data,
 In(independent_reduction_value data)(inferred_scoped_support(independent_reduction_fragment data)).
Proof.
 intros data;unfold inferred_scoped_support;apply nodup_In.
 unfold independent_reduction_fragment;induction(independent_reduction_prefix data)as[|instruction following IH].
 - left;reflexivity.
 - cbn[fold_right structured_name_order];apply in_or_app;right;exact IH.
Qed.
Theorem independent_reduction_index_in_support:forall data index left right,
 independent_reduction_indices data=[index]->parallel_writer_operands index(independent_reduction_prefix data)=Some(left,right)->
 Forall(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(independent_reduction_indices data).
Proof.
 intros data index left right Indices Operands;rewrite Indices;constructor;[|constructor].
 unfold inferred_scoped_support;apply nodup_In;unfold independent_reduction_fragment.
 eapply parallel_writer_operands_name_member;exact Operands.
Qed.

End OutputProfile.
