(** The first sum tree and the explicit mean division between the two
    LayerNorm folds. The generic ordered-tree proof supplies the exact FP32
    sum; no reassociation law is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
 RuntimeStructured StructuredIR StaticStructured FloatingValue FloatingOps NormalizedOrderedTree RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext OrderedWarpRow.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldKernelWrites.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowLayerNormWords.
Import ListNotations.
Open Scope Z_scope.

Definition rln_mean_code nodes sum_root mean width :=
 map ordered_node_instruction nodes++[FloatingInstruction mean rln_divide_operation[sum_root;width]].

Theorem rln_mid_execution : forall cfg context levels nodes sum_root mean width ids env fuel memory remaining final_env final
 (leaves:nat->Z) width_word,
 check_execution_context Index64 context=Returned tt ->
 (forall lane,(lane<warp_row_width levels)%nat -> env(nth lane ids 0%nat)=Some(warp_fold_decode(leaves lane))) ->
 env width=Some(warp_fold_decode width_word) ->
 wr_tree_rootb levels ids nodes sum_root=true ->
 eval_instruction_prefix fuel Index64 cfg context(rln_mean_code nodes sum_root mean width)env memory=
  Returned(remaining,(final_env,final)) ->
 final=memory /\
 (forall id value,env id=Some value -> final_env id=Some value) /\
 (forall id,In id(runtime_prefix_result_ids(rln_mean_code nodes sum_root mean width)) -> env id=None) /\
 final_env sum_root=Some(warp_fold_decode(warp_row_root levels wr_add_word leaves)) /\
 final_env mean=Some(warp_fold_decode(rln_divide_word(warp_row_root levels wr_add_word leaves)width_word)).
Proof.
 intros cfg context levels nodes sum_root mean width ids env fuel memory remaining final_env final leaves width_word
  Context Leaves Width Tree Run.
 assert(Straight:forallb warp_fold_straightb(rln_mean_code nodes sum_root mean width)=true).
 { unfold rln_mean_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[|reflexivity].
   apply forallb_forall;intros instruction Member;apply in_map_iff in Member as[node[<- _]];reflexivity. }
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Run)as[Final[Fresh[Kept _]]];subst final.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ env memory final_env memory
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ Facts]].
 rewrite Forall_forall in Facts.
 assert(Root:final_env sum_root=Some(warp_fold_decode(warp_row_root levels wr_add_word leaves))).
 { apply(wr_checked_root_binding wr_add_word wr_add_fact wr_add_sound levels ids nodes);
   [|apply Forall_forall|exact Tree].
   - intros lane Lane;apply Kept,Leaves,Lane.
   - intros node Member;apply(proj2(Facts(ordered_node_instruction node)
      ltac:(unfold rln_mean_code;apply in_or_app;left;apply in_map;exact Member))). }
 repeat split;try assumption.
 pose proof(proj2(Facts(FloatingInstruction mean rln_divide_operation[sum_root;width])
  ltac:(unfold rln_mean_code;apply in_or_app;right;left;reflexivity)))as Divide.
 unfold floating_instruction_fact in Divide;cbn[floating_operation_hardware rln_divide_operation]in Divide.
 destruct Divide as[args[value[Args[Eval Bound]]]].
 cbn[lookup_bindings]in Args;rewrite Root,(Kept _ _ Width)in Args;cbn[bind_execution]in Args;injection Args as <-.
 rewrite Bound;unfold rln_divide_word,rln_binary_word.
 rewrite(wr_eval_returned _ _ _ Eval);f_equal;symmetry;exact(wr_f32_round rln_divide_operation _ _ eq_refl Eval).
Qed.
