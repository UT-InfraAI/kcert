(** Exact source event for the two centered-variance LayerNorm folds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence OrderedWarpRow.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormTail WarpRowLayerNormFinish.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable levels:nat.
Variable main first:warp_fold_syntax.
Variable max_nodes:list ordered_float_node.
Variable rawsum_root width_id:nat.
Variable width_word:Z.
Variable max_root:nat.
Variable shared1 shared2:wrs_shared.
Variable comps1 comps2:list wrs_component.
Variable sum_nodes:list ordered_float_node.
Variable sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:wrs_head.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation mid:=(rln_mean_code max_nodes rawsum_root max_root width_id).
Notation root_ids:=(runtime_prefix_result_ids(wf_root main)).

Record rlns_source_facts:Prop:={
 rlnsf_prefix:wf_column_prefix main=wf_fold_instruction first::mid;
 rlnsf_zero:wf_zero first=wf_zero main;
 rlnsf_one:wf_one first=wf_one main;
 rlnsf_fold1:rlnf_fold_facts RlnSum wr_multiply_operation 0 first shared1 comps1;
 rlnsf_fold2:rlnf_fold_facts RlnSquares wr_multiply_operation max_root main shared2 comps2;
 rlnsf_lanes1:List.length comps1=lanes;
 rlnsf_lanes2:List.length comps2=lanes;
 rlnsf_results1:List.length(wf_results first)=lanes;
 rlnsf_max_tree:wr_tree_rootb levels(wf_results first)max_nodes rawsum_root=true;
 rlnsf_tail:rlnt_tail_facts levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main);
 rlnsf_initial1:List.length(wf_initial first)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial first)0%nat=nth 0(wf_initial first)0%nat;
 rlnsf_initial2:List.length(wf_initial main)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial main)0%nat=nth 0(wf_initial main)0%nat;
 rlnsf_index:wf_index main=wh_index head;
 rlnsf_head_base:wh_base head=ws_base shared1;
 rlnsf_head_column:wh_column head=wf_column main;
 rlnsf_head_view:wh_view head=ws_view shared1;
 rlnsf_shared_view:ws_view shared2=ws_view shared1;
 rlnsf_shared_base:ws_base shared2=ws_base shared1;
 rlnsf_rest_views:forall id,In id(readonly_prefix_views rest)->~In id(wf_results first) /\~In id(runtime_prefix_result_ids mid) /\
  ~In id(wf_results main) /\~In id(runtime_prefix_result_ids(wf_tail main))}.
Hypothesis facts:rlns_source_facts.

(** The closed-form words of a row. *)
Definition rlns_first_leaves snapshot binding base pitch count seed lane:=
 rlnf_lane_words RlnSum wr_multiply_operation cfg context snapshot binding base pitch 0 lane count seed.
Definition rlns_row_max snapshot binding base pitch count seed:=
 rln_divide_word(warp_row_root levels wr_add_word(rlns_first_leaves snapshot binding base pitch count seed))width_word.
Definition rlns_square_leaves snapshot binding base pitch count seed maximum lane:=
 rlnf_lane_words RlnSquares wr_multiply_operation cfg context snapshot binding base pitch maximum lane count seed.
Definition rlns_row_sum snapshot binding base pitch count seed maximum:=
 warp_row_root levels wr_add_word(rlns_square_leaves snapshot binding base pitch count seed maximum).
Definition rlns_row_words root snapshot binding base pitch count seed1 seed2:=
 let maximum:=rlns_row_max snapshot binding base pitch count seed1 in
 let total:=rlns_row_sum snapshot binding base pitch count seed2 maximum in
 maximum::total::wr_finish_words max_root sum_root finish context root[maximum;total].
Definition rlns_element_word snapshot binding maximum address:=
 rlnt_difference maximum(wrs_load_word cfg context snapshot binding address).
Definition rlns_output_payload root snapshot parent binding base pitch count seed1 seed2 address:=
 let words:=rlns_row_words root snapshot binding base pitch count seed1 seed2 in
 rlnt_rest_value max_root sum_root finish rest head(wf_value main)cfg context snapshot parent
  (words++[rlns_element_word snapshot binding(nth 0 words 0)address]).

Theorem rlns_event_store_payload:forall root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2,
 check_execution_context Index64 context=Returned tt->
 parent width_id=Some(warp_fold_decode width_word)->
 parent(wf_zero main)=Some(ScalarBinding(Bits Index 0))->parent(wf_one main)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count first)=Some(ScalarBinding(Bits Index count))->parent(wf_count main)=Some(ScalarBinding(Bits Index count))->
 0<=count<4611686018427387904->
 parent(ws_pitch shared1)=Some(ScalarBinding(Bits Index pitch))->parent(ws_pitch shared2)=Some(ScalarBinding(Bits Index pitch))->
 parent(ws_base shared1)=Some(ScalarBinding(Bits Index base))->parent(wf_column main)=Some(ScalarBinding(Bits Index column))->
 parent(ws_view shared1)=Some(FloatingMemrefBinding Binary32 xview)->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps1 wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 (forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps2 wrs_default_component))=Some(ScalarBinding(Bits Index(Z.of_nat lane))))->
 parent(nth 0(wf_initial first)0%nat)=Some seed1->parent(nth 0(wf_initial main)0%nat)=Some seed2->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat lanes<4611686018427387904->0<=column->base+column<4611686018427387904->
 one_allocation_agreement memory snapshot(view_allocation xview)->
 (forall id binding view,In id(readonly_prefix_views rest)->parent id=Some binding->runtime_view_layout binding=Some view->
  one_allocation_agreement memory snapshot(view_allocation view))->
 (forall id value,root id=Some value->parent id=Some value)->
 (forall id,In id root_ids->root id<>None)->
 parent(wf_view main)=Some(FloatingMemrefBinding Binary32 yview)->view_element yview=Store32->view_offset yview=0->view_strides yview=[1]->
 eval_region_in_context fuel Index64 cfg context YieldExit[](wf_column_region main)parent memory=Returned([],after)->
 exists allocation,memory(view_allocation yview)=Some allocation /\
 after=subgroup_output_memory memory(view_allocation yview)allocation
  (write_bytes(allocation_cells allocation)(4*(base+column))
   (rlns_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column))).
Proof.
 intros root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2 Context WidthWord Zero One Count1 Count2 CountRange
  Pitch1 Pitch2 Base Column XView Columns1 Columns2 Seed1 Seed2 BaseLow PitchLow Range ColumnLow Address XAgree RestAgree RootKept RootBound
  YView Width Offset Strides Run.
 pose proof(rlnsf_fold1 facts)as Fold1;pose proof(rlnsf_fold2 facts)as Fold2.
 unfold wf_column_region in Run;rewrite(rlnsf_prefix facts)in Run;cbn[fold_right]in Run.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)as[rest1[local1[state1[_[First After1]]]]].
 rewrite <-(rlnsf_lanes1 facts)in Columns1.
 destruct(rlnf_fold_run RlnSum wr_multiply_operation 0 first shared1 comps1 cfg context snapshot Fold1 parent rest1 memory local1 state1 count base pitch
  0 xview seed1 Context ltac:(rewrite(rlnsf_zero facts);exact Zero)ltac:(rewrite(rlnsf_one facts);exact One)Count1 CountRange Pitch1 Base XView
  Columns1 ltac:(discriminate)BaseLow PitchLow ltac:(rewrite(rlnsf_lanes1 facts);exact Range)XAgree
  ltac:(rewrite(rlnsf_lanes1 facts);exact(proj1(rlnsf_initial1 facts)))
  ltac:(rewrite(rlnsf_lanes1 facts);exact(proj2(rlnsf_initial1 facts)))Seed1 First)
  as[State1[out1[Bind1[Typed1[Length1 Words1]]]]];subst state1.
 rewrite(rlnsf_lanes1 facts)in Columns1,Words1.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After1)as[rest2[env_mid[state2[MidRun After2]]]].
 set(leaves:=rlns_first_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed1)).
 destruct(warp_fold_bind_success_facts _ _ _ _ Bind1)as[_[Results1Unbound Results1Length]].
 rewrite(rlnff_types _ _ _ _ _ _ Fold1),(rlnsf_lanes1 facts)in Typed1.
 assert(Leaves:forall lane,(lane<lanes)%nat->local1(nth lane(wf_results first)0%nat)=Some(warp_fold_decode(leaves lane))).
 { intros lane Lane.
   rewrite(warp_fold_bind_lookup _ _ _ _ Bind1 lane _(nth lane out1(ScalarBinding(Poison Index))))
    by(apply nth_error_nth';rewrite ?(rlnsf_results1 facts),?Length1,?(rlnsf_lanes1 facts);lia).
   unfold leaves,rlns_first_leaves;rewrite <-Words1 by exact Lane.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,Length1,(rlnsf_lanes1 facts);lia).
   rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
   apply wrs_nth_typed;[rewrite Length1,(rlnsf_lanes1 facts);exact Typed1|rewrite Length1,(rlnsf_lanes1 facts);lia]. }
 destruct(rln_mid_execution cfg context levels max_nodes rawsum_root max_root width_id(wf_results first)local1 rest1 memory rest2
  env_mid state2 leaves width_word Context Leaves
  ltac:(eapply bind_runtime_values_preserves_existing;[exact Bind1|exact WidthWord])
  (rlnsf_max_tree facts)MidRun)as[State2[MidKept[MidFresh[RawSumMid MaxMid]]]];subst state2.
 set(maximum:=rln_divide_word(warp_row_root levels wr_add_word leaves)width_word)in MaxMid.
 assert(ParentMid:forall id value,parent id=Some value->env_mid id=Some value)
  by(intros;apply MidKept;eapply bind_runtime_values_preserves_existing;eassumption).
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After2)as[rest3[local2[state3[_[Second After3]]]]].
 rewrite <-(rlnsf_lanes2 facts)in Columns2.
 rewrite <-(rlnsf_shared_view facts)in XView;rewrite <-(rlnsf_shared_base facts)in Base.
 destruct(rlnf_fold_run RlnSquares wr_multiply_operation max_root main shared2 comps2 cfg context snapshot Fold2 env_mid rest3 memory local2 state3 count
  base pitch maximum xview seed2 Context(ParentMid _ _ Zero)(ParentMid _ _ One)(ParentMid _ _ Count2)CountRange(ParentMid _ _ Pitch2)
  (ParentMid _ _ Base)(ParentMid _ _ XView)ltac:(intros lane Lane;apply ParentMid,Columns2,Lane)ltac:(intros _;exact MaxMid)
  BaseLow PitchLow ltac:(rewrite(rlnsf_lanes2 facts);exact Range)XAgree
  ltac:(rewrite(rlnsf_lanes2 facts);exact(proj1(rlnsf_initial2 facts)))
  ltac:(rewrite(rlnsf_lanes2 facts);exact(proj2(rlnsf_initial2 facts)))(ParentMid _ _ Seed2)Second)
  as[State3[out2[Bind2[Typed2[Length2 Words2]]]]];subst state3.
 rewrite(rlnsf_lanes2 facts)in Words2.
 rewrite(rlnff_types _ _ _ _ _ _ Fold2),(rlnsf_lanes2 facts)in Typed2.
 rewrite(rlnsf_shared_view facts)in XView;rewrite(rlnsf_shared_base facts)in Base.
 unfold wf_after_fold in After3.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After3)as[tailfuel[env_tail[tailmemory[TailRun StoreRun]]]].
 pose proof(rlnsf_tail facts)as Tail.
 assert(MidSame:forall id,~In id(wf_results first)->~In id(runtime_prefix_result_ids mid)->env_mid id=parent id).
 { intros id NotFirst NotMid;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ MidRun id NotMid).
   apply(warp_fold_bind_outside _ _ _ _ Bind1 id NotFirst). }
 assert(ParentFresh:forall id,In id(wf_results first) \/In id(runtime_prefix_result_ids mid)->parent id=None).
 { intros id[Inside|Inside];[apply Results1Unbound,Inside|].
   pose proof(MidFresh id Inside)as Unbound;destruct(parent id)as[v|]eqn:V;[|reflexivity].
   rewrite(bind_runtime_values_preserves_existing _ _ _ _ Bind1 _ _ V)in Unbound;discriminate. }
 destruct(rlnt_tail_execution levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main)Tail cfg context parent env_mid root out2 local2
  (rlns_square_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed2)maximum)
  rest3 memory snapshot tailfuel env_tail tailmemory maximum base column xview Context Bind2
  Typed2
  ltac:(intros lane Lane;unfold rlns_square_leaves;rewrite <-Words2 by exact Lane;unfold warp_fold_encodes;
   rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map,Length2,(rlnsf_lanes2 facts);lia);
   rewrite map_nth;reflexivity)
  RootKept RootBound(fun id value Known=>ParentMid id value Known)MidSame ParentFresh MaxMid
  ltac:(rewrite(rlnsf_head_base facts);exact Base)ltac:(rewrite(rlnsf_head_column facts);exact Column)
  ltac:(rewrite(rlnsf_head_view facts);exact XView)ltac:(lia)XAgree(rlnsf_rest_views facts)RestAgree TailRun)
  as[TailMemory[IndexValue[payload[payload_env[PayloadBind[PayloadRun Agree]]]]]];subst tailmemory.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)as[storefuel[env_store[storememory[_[Store Yield]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield)as[_ AfterMemory];subst after.
 assert(Kept:forall id value,parent id=Some value->env_tail id=Some value).
 { intros id value Known;eapply instruction_prefix_preserves_existing;[exact TailRun|].
   eapply bind_runtime_values_preserves_existing;[exact Bind2|apply ParentMid,Known]. }
 rewrite <-(rlnsf_index facts)in IndexValue.
 assert(ViewValue:env_tail(wf_view main)=Some(FloatingMemrefBinding Binary32 yview))by(apply Kept;exact YView).
 unfold eval_instruction_in_context in Store.
 rewrite Context in Store;cbn[bind_execution wf_store]in Store.
 unfold lookup_runtime_view in Store;rewrite ViewValue in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding env_tail(wf_value main))as[binding|reason| |reason|reason]eqn:Stored;cbn[bind_execution]in Store;try discriminate.
 cbn[lookup_scalars]in Store;rewrite IndexValue in Store;cbn[bind_execution]in Store.
 destruct(eval_runtime_memref_store Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 yview)
  [Bits Index(base+column)]binding)as[written|reason| |reason|reason]eqn:Written;cbn[bind_execution]in Store;try discriminate.
 injection Store as _ <-.
 destruct(subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Written)as[raw[allocation[Raw[_[Present Final]]]]].
 exists allocation;split;[exact Present|rewrite Final].
 f_equal;f_equal.
 unfold rlns_output_payload,rlns_row_words,rlns_row_max,rlns_row_sum;fold leaves maximum;cbn[nth].
 unfold rlnt_rest_value,rlns_element_word;cbv zeta;cbn[app].
 cbv zeta in PayloadBind;rewrite PayloadBind,PayloadRun.
 unfold lookup_binding in Stored.
 rewrite(Agree _(rlntf_value levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main)Tail))in Stored.
 destruct(payload_env(wf_value main))as[[scalar|other_view|[format other|format]|format other_view]|];
 try discriminate;injection Stored as Same;subst binding;try discriminate.
 injection Raw as Format Value;subst;reflexivity.
Qed.
End Event.
