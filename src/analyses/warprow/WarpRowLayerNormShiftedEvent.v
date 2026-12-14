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
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormTail WarpRowLayerNormFinish WarpRowLayerNormShiftedFold WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPhase.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable levels:nat.
Variable main first:warp_fold_syntax.
Variable max_nodes:list ordered_float_node.
Variable rawsum_root width_id:nat.
Variable width_word:Z.
Variable max_root:nat.
Variable anchor:rlnh_anchor.
Variable delta:nat.
Variable shared1 shared2:wrs_shared.
Variable comps1 comps2:list wrs_component.
Variable sum_nodes:list ordered_float_node.
Variable sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:wrs_head.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation mid:=(rlnh_mid_code max_nodes rawsum_root delta max_root width_id(rha_value anchor)).
Notation phase:=(rlnh_phase_code first anchor max_nodes rawsum_root delta max_root width_id).
Notation root_ids:=(runtime_prefix_result_ids(wf_root main)).

Record rlnhs_source_facts:Prop:={
 rlnhsf_prefix:wf_column_prefix main=phase;
 rlnhsf_zero:wf_zero first=wf_zero main;
 rlnhsf_one:wf_one first=wf_one main;
 rlnhsf_phase:rlnh_phase_facts levels first shared1 comps1 anchor max_nodes rawsum_root;
 rlnhsf_fold2:rlnf_fold_facts RlnSquares wr_multiply_operation max_root main shared2 comps2;
 rlnhsf_lanes1:List.length comps1=lanes;
 rlnhsf_lanes2:List.length comps2=lanes;
 rlnhsf_results1:List.length(wf_results first)=lanes;
 rlnhsf_max_tree:wr_tree_rootb levels(wf_results first)max_nodes rawsum_root=true;
 rlnhsf_tail:rlnt_tail_facts levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main);
 rlnhsf_initial1:List.length(wf_initial first)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial first)0%nat=nth 0(wf_initial first)0%nat;
 rlnhsf_initial2:List.length(wf_initial main)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial main)0%nat=nth 0(wf_initial main)0%nat;
 rlnhsf_index:wf_index main=wh_index head;
 rlnhsf_head_base:wh_base head=ws_base shared1;
 rlnhsf_head_column:wh_column head=wf_column main;
 rlnhsf_head_view:wh_view head=ws_view shared1;
 rlnhsf_shared_view:ws_view shared2=ws_view shared1;
 rlnhsf_shared_base:ws_base shared2=ws_base shared1;
 rlnhsf_rest_views:forall id,In id(readonly_prefix_views rest)->~In id[rha_index anchor;rha_value anchor] /\
  ~In id(wf_results first) /\~In id(runtime_prefix_result_ids mid) /\
  ~In id(wf_results main) /\~In id(runtime_prefix_result_ids(wf_tail main))}.
Hypothesis facts:rlnhs_source_facts.

(** The closed-form words of a row. *)
Definition rlnhs_first_leaves snapshot binding base pitch count seed lane:=
 rlnh_phase_leaves cfg context snapshot binding base pitch count seed lane.
Definition rlnhs_row_max snapshot binding base pitch count seed:=
 wr_add_word(wrs_load_word cfg context snapshot binding base)
  (rln_divide_word(warp_row_root levels wr_add_word(rlnhs_first_leaves snapshot binding base pitch count seed))width_word).
Definition rlnhs_square_leaves snapshot binding base pitch count seed maximum lane:=
 rlnf_lane_words RlnSquares wr_multiply_operation cfg context snapshot binding base pitch maximum lane count seed.
Definition rlnhs_row_sum snapshot binding base pitch count seed maximum:=
 warp_row_root levels wr_add_word(rlnhs_square_leaves snapshot binding base pitch count seed maximum).
Definition rlnhs_row_words root snapshot binding base pitch count seed1 seed2:=
 let maximum:=rlnhs_row_max snapshot binding base pitch count seed1 in
 let total:=rlnhs_row_sum snapshot binding base pitch count seed2 maximum in
 maximum::total::wr_finish_words max_root sum_root finish context root[maximum;total].
Definition rlnhs_element_word snapshot binding maximum address:=
 rlnt_difference maximum(wrs_load_word cfg context snapshot binding address).
Definition rlnhs_entered snapshot parent binding base:=match
 rlnh_anchor_bind anchor parent base(wrs_load_word cfg context snapshot binding base)with
 |Returned entered=>entered|_=>fun _=>None end.
Definition rlnhs_output_payload root snapshot parent binding base pitch count seed1 seed2 address:=
 let words:=rlnhs_row_words root snapshot binding base pitch count seed1 seed2 in
 rlnt_rest_value max_root sum_root finish rest head(wf_value main)cfg context snapshot(rlnhs_entered snapshot parent binding base)
  (words++[rlnhs_element_word snapshot binding(nth 0 words 0)address]).

Theorem rlnhs_event_store_payload:forall root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2,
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
   (rlnhs_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column))).
Proof.
 intros root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2 Context WidthWord Zero One Count1 Count2 CountRange
  Pitch1 Pitch2 Base Column XView Columns1 Columns2 Seed1 Seed2 BaseLow PitchLow Range ColumnLow Address XAgree RestAgree RootKept RootBound
  YView Width Offset Strides Run.
 pose proof(rlnhsf_phase facts)as Phase;pose proof(rlnhsf_fold2 facts)as Fold2.
 unfold wf_column_region in Run;rewrite(rlnhsf_prefix facts)in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[rest2[env_mid[state2[PhaseRun After2]]]].
 destruct(rlnh_first_phase_execution levels first shared1 comps1 anchor max_nodes rawsum_root delta max_root width_id width_word
  cfg context Phase parent fuel memory rest2 env_mid state2 snapshot count pitch base xview seed1 Context
  ltac:(rewrite(rlnhsf_zero facts);exact Zero)ltac:(rewrite(rlnhsf_one facts);exact One)Count1 CountRange Pitch1 Base XView WidthWord
  Columns1 Seed1 BaseLow PitchLow Range XAgree PhaseRun)
  as[State2[entered[AnchorBind[OriginalMid[ParentMid[MidSame[ParentFresh[AnchorMid[DeltaMid MaxMid]]]]]]]]];subst state2.
 set(leaves:=rlnhs_first_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed1)).
 set(maximum:=wr_add_word(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 xview)base)
  (rln_divide_word(warp_row_root levels wr_add_word leaves)width_word))in MaxMid.
 assert(AnchorKept:forall id value,parent id=Some value->entered id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(EnteredViews:forall id,In id(readonly_prefix_views rest)->entered id=parent id).
 { intros id Member;apply(warp_fold_bind_outside _ _ _ _ AnchorBind id).
   exact(proj1(rlnhsf_rest_views facts id Member)). }
 assert(TailViews:forall id,In id(readonly_prefix_views rest)->~In id(wf_results first) /\~In id(runtime_prefix_result_ids mid) /\
  ~In id(wf_results main) /\~In id(runtime_prefix_result_ids(wf_tail main))).
 { intros id Member;exact(proj2(rlnhsf_rest_views facts id Member)). }
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After2)as[rest3[local2[state3[_[Second After3]]]]].
 rewrite <-(rlnhsf_lanes2 facts)in Columns2.
 rewrite <-(rlnhsf_shared_view facts)in XView;rewrite <-(rlnhsf_shared_base facts)in Base.
 destruct(rlnf_fold_run RlnSquares wr_multiply_operation max_root main shared2 comps2 cfg context snapshot Fold2 env_mid rest3 memory local2 state3 count
  base pitch maximum xview seed2 Context(OriginalMid _ _ Zero)(OriginalMid _ _ One)(OriginalMid _ _ Count2)CountRange(OriginalMid _ _ Pitch2)
  (OriginalMid _ _ Base)(OriginalMid _ _ XView)ltac:(intros lane Lane;apply OriginalMid,Columns2,Lane)ltac:(intros _;exact MaxMid)
  BaseLow PitchLow ltac:(rewrite(rlnhsf_lanes2 facts);exact Range)XAgree
  ltac:(rewrite(rlnhsf_lanes2 facts);exact(proj1(rlnhsf_initial2 facts)))
  ltac:(rewrite(rlnhsf_lanes2 facts);exact(proj2(rlnhsf_initial2 facts)))(OriginalMid _ _ Seed2)Second)
  as[State3[out2[Bind2[Typed2[Length2 Words2]]]]];subst state3.
 rewrite(rlnhsf_lanes2 facts)in Words2.
 rewrite(rlnff_types _ _ _ _ _ _ Fold2),(rlnhsf_lanes2 facts)in Typed2.
 rewrite(rlnhsf_shared_view facts)in XView;rewrite(rlnhsf_shared_base facts)in Base.
 unfold wf_after_fold in After3.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After3)as[tailfuel[env_tail[tailmemory[TailRun StoreRun]]]].
 pose proof(rlnhsf_tail facts)as Tail.
 destruct(rlnt_tail_execution levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main)Tail cfg context entered env_mid root out2 local2
  (rlnhs_square_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed2)maximum)
  rest3 memory snapshot tailfuel env_tail tailmemory maximum base column xview Context Bind2
  Typed2
  ltac:(intros lane Lane;unfold rlnhs_square_leaves;rewrite <-Words2 by exact Lane;unfold warp_fold_encodes;
   rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map,Length2,(rlnhsf_lanes2 facts);lia);
   rewrite map_nth;reflexivity)
  ltac:(intros id value Known;apply AnchorKept,RootKept;exact Known)RootBound ParentMid MidSame ParentFresh MaxMid
  ltac:(rewrite(rlnhsf_head_base facts);apply AnchorKept;exact Base)ltac:(rewrite(rlnhsf_head_column facts);apply AnchorKept;exact Column)
  ltac:(rewrite(rlnhsf_head_view facts);apply AnchorKept;exact XView)ltac:(lia)XAgree TailViews ltac:(intros id binding view Member Known Layout;apply(RestAgree id binding view Member);[rewrite <-EnteredViews by exact Member;exact Known|exact Layout])TailRun)
  as[TailMemory[IndexValue[payload[payload_env[PayloadBind[PayloadRun Agree]]]]]];subst tailmemory.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)as[storefuel[env_store[storememory[_[Store Yield]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield)as[_ AfterMemory];subst after.
 assert(Kept:forall id value,parent id=Some value->env_tail id=Some value).
 { intros id value Known;eapply instruction_prefix_preserves_existing;[exact TailRun|].
   eapply bind_runtime_values_preserves_existing;[exact Bind2|apply OriginalMid,Known]. }
 rewrite <-(rlnhsf_index facts)in IndexValue.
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
 unfold rlnhs_output_payload,rlnhs_row_words,rlnhs_row_max,rlnhs_row_sum;fold leaves maximum;cbn[nth].
 unfold rlnt_rest_value,rlnhs_element_word,rlnhs_entered;rewrite AnchorBind;cbv zeta;cbn[app].
 cbv zeta in PayloadBind;rewrite PayloadBind,PayloadRun.
 unfold lookup_binding in Stored.
 rewrite(Agree _(rlntf_value levels sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main)Tail))in Stored.
 destruct(payload_env(wf_value main))as[[scalar|other_view|[format other|format]|format other_view]|];
 try discriminate;injection Stored as Same;subst binding;try discriminate.
 injection Raw as Format Value;subst;reflexivity.
Qed.
End Event.
