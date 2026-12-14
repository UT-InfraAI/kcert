(** Actual readonly anchor capture and exact shifted mean between lane folds.
    The anchor is loaded from the immutable input allocation, never postulated. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps NormalizedOrderedTree RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext OrderedWarpRow MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldKernelWrites WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowLayerNormWords.
Import ListNotations.
Open Scope Z_scope.

Record rlnh_anchor:={rha_index:nat;rha_add:scalar_operation;rha_base:nat;rha_zero:nat;rha_value:nat;rha_view:nat}.
Definition rlnh_anchor_code h:=
 [ScalarInstruction(rha_index h)(rha_add h)[rha_base h;rha_zero h];
  LoadInstruction(rha_value h)(rha_view h)[rha_index h]].
Definition rlnh_anchor_bind h parent base word:=bind_runtime_values parent[rha_index h;rha_value h]
 [ScalarBinding(Bits Index base);warp_fold_decode word].

Theorem rlnh_anchor_execution:forall cfg context h parent fuel memory remaining local final snapshot base view,
 check_execution_context Index64 context=Returned tt->
 scalar_instruction(rha_add h)=Binary Add->scalar_result(rha_add h)=Index->
 parent(rha_base h)=Some(ScalarBinding(Bits Index base))->
 parent(rha_zero h)=Some(ScalarBinding(Bits Index 0))->
 parent(rha_view h)=Some(FloatingMemrefBinding Binary32 view)->
 0<=base<4611686018427387904->one_allocation_agreement memory snapshot(view_allocation view)->
 eval_instruction_prefix fuel Index64 cfg context(rlnh_anchor_code h)parent memory=Returned(remaining,(local,final))->
 final=memory /\
 (forall id value,parent id=Some value->local id=Some value) /\
 (forall id,In id(runtime_prefix_result_ids(rlnh_anchor_code h))->parent id=None) /\
 rlnh_anchor_bind h parent base(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)base)=Returned local.
Proof.
 intros cfg context h parent fuel memory remaining local final snapshot base view Context Add Result Base Zero View Range Agree Run.
 pose proof Run as Actual.
 assert(Straight:forallb warp_fold_straightb(rlnh_anchor_code h)=true)by reflexivity.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Run)as[Final[Fresh[Kept _]]];subst final.
 split;[reflexivity|split;[exact Kept|split;[exact Fresh|]]].
 unfold rlnh_anchor_code in Actual;cbn[eval_instruction_prefix]in Actual;rewrite Context in Actual;cbn[bind_execution]in Actual.
 destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)
  (ScalarInstruction(rha_index h)(rha_add h)[rha_base h;rha_zero h])parent memory)
  as[[middle state]| | | |]eqn:First;cbn[bind_execution]in Actual;try discriminate.
 unfold eval_instruction_in_context in First;rewrite Context in First;cbn[bind_execution lookup_scalars]in First.
 rewrite Base,Zero in First;cbn[bind_execution]in First.
 destruct(eval_scalar Index64(rha_add h)[Bits Index base;Bits Index 0])as[value| | | |]eqn:Eval;cbn[bind_execution]in First;try discriminate.
 destruct(bind_fresh parent(rha_index h)(ScalarBinding value))as[entered| | | |]eqn:IndexBind;
  cbn[bind_execution]in First;try discriminate.
 injection First as <- <-.
 rewrite(wf_index_add_value _ _ _ _ Add Result Eval),Z.add_0_r,wrs_small in IndexBind by exact Range.
 destruct fuel as[|fuel];cbn[eval_instruction_prefix]in Actual;try rewrite Context in Actual;cbn[bind_execution]in Actual;[discriminate|].
 destruct(eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)
  (LoadInstruction(rha_value h)(rha_view h)[rha_index h])entered memory)
  as[[loaded state]| | | |]eqn:Second;cbn[bind_execution eval_instruction_prefix]in Actual;try discriminate.
 injection Actual as _ <- _.
 unfold eval_instruction_in_context in Second;rewrite Context in Second;cbn[bind_execution]in Second.
 unfold lookup_runtime_view in Second.
 rewrite(bind_fresh_preserves_known _ _ _ _ _ _ IndexBind View)in Second;cbn[bind_execution]in Second.
 cbn[lookup_scalars]in Second;rewrite(bind_fresh_lookup _ _ _ _ IndexBind)in Second;cbn[bind_execution]in Second.
 destruct(eval_runtime_memref_load Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)[Bits Index base])
  as[word| | | |]eqn:Load;cbn[bind_execution]in Second;try discriminate.
 destruct(bind_fresh entered(rha_value h)word)as[after| | | |]eqn:AnchorBind;cbn[bind_execution]in Second;try discriminate.
 injection Second as <- _.
 rewrite(runtime_load_one_allocation _ _ _ memory snapshot)in Load
  by(intros layout Layout;cbn in Layout;injection Layout as <-;exact Agree).
 unfold rlnh_anchor_bind;cbn[bind_runtime_values];rewrite IndexBind;cbn[bind_execution bind_runtime_values].
 unfold wrs_load_word;rewrite Load,(wrs_load_typed _ _ _ _ _ _ _ Load eq_refl),AnchorBind;reflexivity.
Qed.

Definition rlnh_mid_code nodes sum_root delta mean width anchor:=map ordered_node_instruction nodes++
 [FloatingInstruction delta rln_divide_operation[sum_root;width];FloatingInstruction mean wr_add_operation[anchor;delta]].
Theorem rlnh_mid_execution:forall cfg context levels nodes sum_root delta mean width anchor ids env fuel memory remaining final_env final
 (leaves:nat->Z) width_word anchor_word,
 check_execution_context Index64 context=Returned tt->
 (forall lane,(lane<warp_row_width levels)%nat->env(nth lane ids 0%nat)=Some(warp_fold_decode(leaves lane)))->
 env width=Some(warp_fold_decode width_word)->env anchor=Some(warp_fold_decode anchor_word)->
 wr_tree_rootb levels ids nodes sum_root=true->
 eval_instruction_prefix fuel Index64 cfg context(rlnh_mid_code nodes sum_root delta mean width anchor)env memory=
  Returned(remaining,(final_env,final))->
 final=memory /\(forall id value,env id=Some value->final_env id=Some value) /\
 (forall id,In id(runtime_prefix_result_ids(rlnh_mid_code nodes sum_root delta mean width anchor))->env id=None) /\
 final_env delta=Some(warp_fold_decode(rln_divide_word(warp_row_root levels wr_add_word leaves)width_word)) /\
 final_env mean=Some(warp_fold_decode(wr_add_word anchor_word(rln_divide_word(warp_row_root levels wr_add_word leaves)width_word))).
Proof.
 intros cfg context levels nodes sum_root delta mean width anchor ids env fuel memory remaining final_env final leaves width_word anchor_word
  Context Leaves Width Anchor Tree Run.
 assert(Straight:forallb warp_fold_straightb(rlnh_mid_code nodes sum_root delta mean width anchor)=true).
 { unfold rlnh_mid_code;rewrite forallb_app;apply Bool.andb_true_iff;split;[|reflexivity].
   apply forallb_forall;intros instruction Member;apply in_map_iff in Member as[node[<- _]];reflexivity. }
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Run)as[Final[Fresh[Kept _]]];subst final.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ env memory final_env memory
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ Facts]].
 rewrite Forall_forall in Facts.
 assert(Root:final_env sum_root=Some(warp_fold_decode(warp_row_root levels wr_add_word leaves))).
 { apply(wr_checked_root_binding wr_add_word wr_add_fact wr_add_sound levels ids nodes);[|apply Forall_forall|exact Tree].
   - intros lane Lane;apply Kept,Leaves,Lane.
   - intros node Member;apply(proj2(Facts(ordered_node_instruction node)
     ltac:(unfold rlnh_mid_code;apply in_or_app;left;apply in_map;exact Member))). }
 pose proof(proj2(Facts(FloatingInstruction delta rln_divide_operation[sum_root;width])
  ltac:(unfold rlnh_mid_code;apply in_or_app;right;left;reflexivity)))as Divide.
 unfold floating_instruction_fact in Divide;cbn[floating_operation_hardware rln_divide_operation]in Divide.
 destruct Divide as[args[value[Args[Eval Bound]]]].
 cbn[lookup_bindings]in Args;rewrite Root,(Kept _ _ Width)in Args;cbn[bind_execution]in Args;injection Args as <-.
 assert(Delta:final_env delta=Some(warp_fold_decode(rln_divide_word(warp_row_root levels wr_add_word leaves)width_word))).
 { rewrite Bound;unfold rln_divide_word,rln_binary_word;rewrite(wr_eval_returned _ _ _ Eval).
   f_equal;symmetry;exact(wr_f32_round rln_divide_operation _ _ eq_refl Eval). }
 split;[reflexivity|split;[exact Kept|split;[exact Fresh|split;[exact Delta|]]]].
 apply(wr_add_sound final_env{|ordered_node_result:=mean;ordered_node_left:=anchor;ordered_node_right:=delta|});
  [|apply Kept;exact Anchor|exact Delta].
 apply(proj2(Facts(FloatingInstruction mean wr_add_operation[anchor;delta])
  ltac:(unfold rlnh_mid_code;apply in_or_app;right;right;left;reflexivity))).
Qed.
