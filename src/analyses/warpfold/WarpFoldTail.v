(** The explicit family trees and the lane-uniform epilogue. Each tree root
    is the decoded source-ordered tree of the lane folds, and the epilogue
    computes the same value from the roots and the output's own bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext OrderedSubgroup.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame
 ParallelCoordinateExecution IterationFootprints.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax.
Import ListNotations.

(** Declared hardware arithmetic is not pure (#370). *)
Definition wf_pureb instruction:=match instruction with ScalarInstruction _ _ _=>true
 |FloatingInstruction _ operation _=>negb(FloatingOps.floating_operation_hardware operation)|_=>false end.
Definition wf_family_ids(results:list nat)family:=firstn wf_lanes(skipn(wf_lanes*family)results).
Definition wf_root_words families(partials:nat->list Z):=
 map(fun family=>ordered_word_tree_eval warp_fold_add(fun _ lane=>nth family(partials lane)0%Z)(ordered_source_tree 5 0 0))
  (seq 0 families).

Record wf_tail_facts syntax families trees epilogue roots:Prop:={
 wft_split:wf_tail syntax=trees++epilogue;
 wft_trees:forallb wf_pureb trees=true;
 wft_epilogue:forallb wf_pureb epilogue=true;
 wft_roots_length:List.length roots=families;
 wft_family:forall family,(family<families)%nat->exists nodes,
  Forall(fun node=>In(ordered_node_instruction node)trees)nodes /\
  ordered_tree_rootb(wf_family_ids(wf_results syntax)family)nodes(nth family roots 0)=true;
 wft_roots_trees:forall id,In id roots->In id(runtime_prefix_result_ids trees);
 wft_support:forall id,In id(wf_segment_names epilogue)->
  In id(runtime_prefix_result_ids epilogue) \/In id roots \/
  (~In id(wf_results syntax) /\~In id(runtime_prefix_result_ids trees))}.

Lemma wf_pure_straight:forall instructions,forallb wf_pureb instructions=true->forallb warp_fold_straightb instructions=true.
Proof.
 induction instructions as[|instruction rest IH];intros Pure;[reflexivity|].
 cbn in Pure|-*;apply Bool.andb_true_iff in Pure as[Head Tail];rewrite IH by exact Tail.
 destruct instruction;cbn in Head|-*;try discriminate;reflexivity.
Qed.
Lemma wf_pure_prefix:forall instructions,forallb wf_pureb instructions=true->forallb pure_prefix_instruction instructions=true.
Proof.
 induction instructions as[|instruction rest IH];intros Pure;[reflexivity|].
 cbn in Pure|-*;apply Bool.andb_true_iff in Pure as[Head Tail];rewrite IH by exact Tail.
 destruct instruction;cbn in Head|-*;try discriminate;rewrite ?Head;reflexivity.
Qed.
Lemma wf_pure_readonly:forall instructions,forallb wf_pureb instructions=true->Forall readonly_instruction instructions.
Proof.
 induction instructions as[|instruction rest IH];intros Pure;constructor;cbn in Pure;apply Bool.andb_true_iff in Pure as[Head Tail];
 [destruct instruction;cbn in Head|-*;try discriminate;exact I|apply IH;exact Tail].
Qed.
Theorem wf_pure_prefix_eval:forall instructions fuel iw cfg context env memory remaining local final,
 forallb pure_prefix_instruction instructions=true->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 eval_pure_prefix iw context instructions env=Returned local.
Proof.
 induction instructions as[|instruction rest IH];intros fuel iw cfg context env memory remaining local final Pure Run;
 cbn[eval_instruction_prefix]in Run.
 - injection Run as _ <- _;reflexivity.
 - cbn in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   rewrite(pure_instruction_memory_independent iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory Head)in Run.
   cbn[eval_pure_prefix].
   destruct(eval_pure_instruction iw context instruction env)as[middle|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run|-*;
    try discriminate.
   eapply IH;eassumption.
Qed.
Lemma wf_leaf_bindings:forall env ids input,
 List.length ids=32%nat->(forall lane,(lane<32)%nat->env(nth lane ids 0)=Some(warp_fold_decode(input 0%nat lane)))->
 Forall(warp_fold_tree_binding env input)(ordered_tree_leaves ids).
Proof.
 intros env ids input Length Bound;unfold ordered_tree_leaves;apply Forall_forall;intros[id tree]Member.
 apply In_nth_error in Member as[position At].
 rewrite warp_fold_nth_error_combine in At.
 destruct(nth_error ids position)as[actual|]eqn:Id;[|discriminate].
 destruct(nth_error(map(OrderedWordLeaf 0)(seq 0 32))position)as[leaf|]eqn:Leaf;[|discriminate].
 injection At as <- <-.
 rewrite nth_error_map in Leaf.
 assert(Position:(position<32)%nat)by(rewrite <-Length;apply nth_error_Some;rewrite Id;discriminate).
 assert(SeqAt:nth_error(seq 0 32)position=Some position).
 { rewrite(nth_error_nth'(seq 0 32)0%nat)by(rewrite length_seq;exact Position);rewrite seq_nth by exact Position;reflexivity. }
 rewrite SeqAt in Leaf;cbn in Leaf;injection Leaf as <-.
 unfold warp_fold_tree_binding;cbn[fst snd ordered_word_tree_eval].
 assert(Same:nth position ids 0=actual)by(apply nth_error_nth;exact Id).
 rewrite <-Same;apply Bound;exact Position.
Qed.

