(** The first shifted phase: actual readonly anchor load, the captured-anchor
    lane folds and the oriented mean tree. Both the residual mean and its
    rounded absolute mean are exposed; the later variance order is separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryEquivalence OrderedWarpRow.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame ParallelCoordinateExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowSingleFold WarpRowLayerNormWords
 WarpRowLayerNormShiftedFold WarpRowLayerNormShiftedTail.
Import ListNotations.
Open Scope Z_scope.

Section Phase.
Variable levels:nat.
Variable first:warp_fold_syntax.
Variable shared:wrs_shared.
Variable comps:list wrs_component.
Variable anchor:rlnh_anchor.
Variable nodes:list ordered_float_node.
Variable sum_root delta mean width:nat.
Variable width_word:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation mid:=(rlnh_mid_code nodes sum_root delta mean width(rha_value anchor)).
Record rlnh_phase_facts:Prop:={
 rhp_fold:rlnh_fold_facts(rha_value anchor)first shared comps;
 rhp_lanes:List.length comps=lanes;
 rhp_results:List.length(wf_results first)=lanes;
 rhp_tree:wr_tree_rootb levels(wf_results first)nodes sum_root=true;
 rhp_anchor_base:rha_base anchor=ws_base shared;
 rhp_anchor_zero:rha_zero anchor=wf_zero first;
 rhp_anchor_view:rha_view anchor=ws_view shared;
 rhp_anchor_add:scalar_instruction(rha_add anchor)=Binary Add /\scalar_result(rha_add anchor)=Index;
 rhp_initial:List.length(wf_initial first)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial first)0%nat=nth 0(wf_initial first)0%nat}.
Hypothesis facts:rlnh_phase_facts.
Definition rlnh_phase_code:=rlnh_anchor_code anchor++wf_fold_instruction first::mid.
Definition rlnh_phase_leaves snapshot binding base pitch count seed lane:=
 rlnh_lane_words cfg context snapshot binding base pitch(wrs_load_word cfg context snapshot binding base)lane count seed.
Definition rlnh_phase_delta snapshot binding base pitch count seed:=
 rln_divide_word(warp_row_root levels wr_add_word(rlnh_phase_leaves snapshot binding base pitch count seed))width_word.

Theorem rlnh_first_phase_execution:forall parent fuel memory remaining local final snapshot count pitch base view seed,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero first)=Some(ScalarBinding(Bits Index 0))->parent(wf_one first)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count first)=Some(ScalarBinding(Bits Index count))->0<=count<4611686018427387904->
 parent(ws_pitch shared)=Some(ScalarBinding(Bits Index pitch))->parent(ws_base shared)=Some(ScalarBinding(Bits Index base))->
 parent(ws_view shared)=Some(FloatingMemrefBinding Binary32 view)->parent width=Some(warp_fold_decode width_word)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 parent(nth 0(wf_initial first)0%nat)=Some seed->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat lanes<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation view)->
 eval_instruction_prefix fuel Index64 cfg context rlnh_phase_code parent memory=Returned(remaining,(local,final))->
 final=memory /\exists entered,
 rlnh_anchor_bind anchor parent base(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)base)=Returned entered /\
 (forall id value,parent id=Some value->local id=Some value) /\
 (forall id value,entered id=Some value->local id=Some value) /\
 (forall id,~In id(wf_results first)->~In id(runtime_prefix_result_ids mid)->local id=entered id) /\
 (forall id,In id(wf_results first) \/In id(runtime_prefix_result_ids mid)->entered id=None) /\
 local(rha_value anchor)=Some(warp_fold_decode(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)base)) /\
 local delta=Some(warp_fold_decode(rlnh_phase_delta snapshot(FloatingMemrefBinding Binary32 view)base pitch(Z.to_nat count)(warp_fold_encode seed))) /\
 local mean=Some(warp_fold_decode(wr_add_word(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)base)
  (rlnh_phase_delta snapshot(FloatingMemrefBinding Binary32 view)base pitch(Z.to_nat count)(warp_fold_encode seed)))).
Proof.
 intros parent fuel memory remaining local final snapshot count pitch base view seed Context Zero One Count CountRange Pitch Base View Width
  Columns Seed BaseLow PitchLow Range Agree Run.
 unfold rlnh_phase_code in Run.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)as[f1[entered[m1[AnchorRun Rest]]]].
 destruct(rhp_anchor_add facts)as[Add Result].
 destruct(rlnh_anchor_execution cfg context anchor parent fuel memory f1 entered m1 snapshot base view Context Add Result
  ltac:(rewrite(rhp_anchor_base facts);exact Base)ltac:(rewrite(rhp_anchor_zero facts);exact Zero)
  ltac:(rewrite(rhp_anchor_view facts);exact View)ltac:(nia)Agree AnchorRun)
  as[Memory[AnchorKept[AnchorFresh AnchorBind]]];subst m1.
 set(anchor_word:=wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)base).
 assert(AnchorBound:entered(rha_value anchor)=Some(warp_fold_decode anchor_word))
  by exact(warp_fold_bind_lookup _ _ _ _ AnchorBind 1 _ _ eq_refl eq_refl).
 cbn[eval_instruction_prefix]in Rest;rewrite Context in Rest;cbn[bind_execution]in Rest.
 destruct f1 as[|f1];[discriminate|].
 destruct(eval_instruction_in_context Index64 cfg context f1(eval_region_in_context f1 Index64 cfg context)(wf_fold_instruction first)
  entered memory)as[[after_fold m2]| | | |]eqn:First;cbn[bind_execution]in Rest;try discriminate.
 pose proof(rhp_fold facts)as Fold.
 destruct(rlnh_fold_run(rha_value anchor)first shared comps cfg context snapshot Fold entered f1 memory after_fold m2 count base pitch
  anchor_word view seed Context(AnchorKept _ _ Zero)(AnchorKept _ _ One)(AnchorKept _ _ Count)CountRange
  (AnchorKept _ _ Pitch)(AnchorKept _ _ Base)(AnchorKept _ _ View)
  ltac:(intros lane Lane;apply AnchorKept,Columns;rewrite <-(rhp_lanes facts);exact Lane)AnchorBound
  BaseLow PitchLow ltac:(rewrite(rhp_lanes facts);exact Range)Agree
  ltac:(rewrite(rhp_lanes facts);exact(proj1(rhp_initial facts)))
  ltac:(rewrite(rhp_lanes facts);exact(proj2(rhp_initial facts)))(AnchorKept _ _ Seed)First)
  as[Memory[out[Bind[Typed[Length Words]]]]];subst m2.
 rewrite(rhp_lanes facts)in Words.
 rewrite(rlnhf_types _ _ _ _ Fold),(rhp_lanes facts)in Typed.
 set(leaves:=rlnh_phase_leaves snapshot(FloatingMemrefBinding Binary32 view)base pitch(Z.to_nat count)(warp_fold_encode seed)).
 assert(Leaves:forall lane,(lane<lanes)%nat->after_fold(nth lane(wf_results first)0%nat)=Some(warp_fold_decode(leaves lane))).
 { intros lane Lane.
   rewrite(warp_fold_bind_lookup _ _ _ _ Bind lane _(nth lane out(ScalarBinding(Poison Index))))
    by(apply nth_error_nth';rewrite ?(rhp_results facts),?Length,?(rhp_lanes facts);lia).
   unfold leaves,rlnh_phase_leaves;fold anchor_word;rewrite <-Words by exact Lane.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,Length,(rhp_lanes facts);lia).
   rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
   apply wrs_nth_typed;[rewrite Length,(rhp_lanes facts);exact Typed|rewrite Length,(rhp_lanes facts);lia]. }
 assert(KeptFold:forall id value,entered id=Some value->after_fold id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 destruct(rlnh_mid_execution cfg context levels nodes sum_root delta mean width(rha_value anchor)(wf_results first)after_fold f1 memory
  remaining local final leaves width_word anchor_word Context Leaves(KeptFold _ _(AnchorKept _ _ Width))
  (KeptFold _ _ AnchorBound)(rhp_tree facts)Rest)as[Final[MidKept[MidFresh[Delta Mean]]]];subst final.
 split;[reflexivity|exists entered;split;[exact AnchorBind|split]].
 - intros id value Known;apply MidKept,KeptFold,AnchorKept;exact Known.
 - split;[intros id value Known;apply MidKept,KeptFold;exact Known|split].
   + intros id NotFirst NotMid;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Rest id NotMid).
     apply(warp_fold_bind_outside _ _ _ _ Bind id NotFirst).
   + split.
     * destruct(warp_fold_bind_success_facts _ _ _ _ Bind)as[_[Unbound _]].
       intros id[FirstMember|MidMember];[apply Unbound;exact FirstMember|].
       pose proof(MidFresh id MidMember)as Free;destruct(entered id)as[value|]eqn:Known;[|reflexivity].
       rewrite(KeptFold _ _ Known)in Free;discriminate.
     * split;[apply MidKept,KeptFold;exact AnchorBound|split;[exact Delta|exact Mean]].
Qed.
End Phase.
