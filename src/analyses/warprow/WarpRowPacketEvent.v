(** One output of a [single] warp-row source: the column body writes exactly
    the closed-form payload of its row at the output's four-byte cell. The
    maximum fold gives the lane words of [wrs_lane_words WrsMax], the
    maximum tree their oriented root [M], the sum fold the lane words of
    [wrs_lane_words WrsSum] at [M], the sum tree [S], the finish its words,
    and the element head the word [exp(x[base + column] - M)]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence OrderedWarpRow.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue SourceI32Form.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowPacketWord WarpRowPacketFold.
Import ListNotations.
Open Scope Z_scope.


(** Recover the actual input read made by the element head from its checked
    successful source tail. The source load is transported to the immutable
    snapshot using the existing one-allocation frame. *)
Theorem wrp_tail_loaded_word:forall cfg context tail head before local memory snapshot fuel remaining final view address,
 check_execution_context Index64 context=Returned tt->forallb warp_fold_straightb tail=true->
 In(LoadInstruction(wh_value head)(wh_view head)[wh_index head])tail->
 local(wh_index head)=Some(ScalarBinding(Bits Index address))->
 before(wh_view head)=Some(FloatingMemrefBinding Binary32 view)->
 one_allocation_agreement memory snapshot(view_allocation view)->
 eval_instruction_prefix fuel Index64 cfg context tail before memory=Returned(remaining,(local,final))->
 exists raw,floating_raw_valid Binary32 raw /\
 eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot
  (FloatingMemrefBinding Binary32 view)[Bits Index address]=Returned(FloatingBinding(FloatBits Binary32 raw)).
Proof.
 intros cfg context tail head before local memory snapshot fuel remaining final view address
  Context Straight Member Index View Frame Run.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Run)as[Memory[_[Kept _]]];subst final.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ before memory local memory
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ Facts]].
 rewrite Forall_forall in Facts;pose proof(proj1(Facts _ Member))as Load.
 destruct Load as[binding[args[value[Found[Args[Load Bound]]]]]].
 unfold lookup_runtime_view in Found;rewrite(Kept _ _ View)in Found;injection Found as <-.
 cbn[lookup_scalars]in Args;rewrite Index in Args;cbn[bind_execution]in Args;injection Args as <-.
 rewrite(runtime_load_one_allocation _ _ _ memory snapshot)in Load
  by(intros layout Layout;cbn in Layout;injection Layout as <-;exact Frame).
 destruct(runtime_floating_load_bits _ _ _ _ _ _ _ _ Load)as[raw[Value[Valid _]]].
 exists raw;split;[exact Valid|now rewrite Value in Load].
Qed.

Section Event.
Variable levels packet:nat.
Variable main first:warp_fold_syntax.
Variable max_nodes:list wr_max_node.
Variable max_root:nat.
Variable shared1 shared2:wrs_shared.
Variable comps1 comps2:list wrp_component.
Variable exponential:floating_operation.
Variable sum_nodes:list ordered_float_node.
Variable sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:wrs_head.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation mid:=(flat_map wr_max_code max_nodes).
Notation root_ids:=(runtime_prefix_result_ids(wf_root main)).

Record wrp_source_facts:Prop:={
 wrps_prefix:wf_column_prefix main=wf_fold_instruction first::mid;
 wrps_zero:wf_zero first=wf_zero main;
 wrps_one:wf_one first=wf_one main;
 wrps_fold1:wrp_fold_facts WrsMax exponential 0 first shared1 packet comps1;
 wrps_fold2:wrp_fold_facts WrsSum exponential max_root main shared2 packet comps2;
 wrps_lanes1:List.length comps1=lanes;
 wrps_lanes2:List.length comps2=lanes;
 wrps_results1:List.length(wf_results first)=lanes;
 wrps_max_tree:wr_tree_rootb levels(wf_results first)(map wr_max_triple max_nodes)max_root=true;
 wrps_tail:wrs_tail_facts levels exponential sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main);
 wrps_initial1:List.length(wf_initial first)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial first)0%nat=nth 0(wf_initial first)0%nat;
 wrps_initial2:List.length(wf_initial main)=lanes /\
  forall position,(position<lanes)%nat->nth position(wf_initial main)0%nat=nth 0(wf_initial main)0%nat;
 wrps_index:wf_index main=wh_index head;
 wrps_head_base:wh_base head=ws_base shared1;
 wrps_head_column:wh_column head=wf_column main;
 wrps_head_view:wh_view head=ws_view shared1;
 wrps_shared_view:ws_view shared2=ws_view shared1;
 wrps_shared_base:ws_base shared2=ws_base shared1;
 wrps_rest_views:forall id,In id(readonly_prefix_views rest)->~In id(wf_results first) /\~In id(runtime_prefix_result_ids mid) /\
  ~In id(wf_results main) /\~In id(runtime_prefix_result_ids(wf_tail main))}.
Hypothesis facts:wrp_source_facts.

(** The closed-form words of a row. *)
Definition wrp_max_leaves snapshot binding base pitch count seed lane:=
 wrp_lane_words WrsMax exponential cfg context snapshot binding base pitch 0 packet lane count seed.
Definition wrp_row_max snapshot binding base pitch count seed:=
 warp_row_root levels wr_max_word(wrp_max_leaves snapshot binding base pitch count seed).
Definition wrp_sum_leaves snapshot binding base pitch count seed maximum lane:=
 wrp_lane_words WrsSum exponential cfg context snapshot binding base pitch maximum packet lane count seed.
Definition wrp_row_sum snapshot binding base pitch count seed maximum:=
 warp_row_root levels wr_add_word(wrp_sum_leaves snapshot binding base pitch count seed maximum).
Definition wrp_row_words root snapshot binding base pitch count seed1 seed2:=
 let maximum:=wrp_row_max snapshot binding base pitch count seed1 in
 let total:=wrp_row_sum snapshot binding base pitch count seed2 maximum in
 maximum::total::wr_finish_words max_root sum_root finish context root[maximum;total].
Definition wrs_element_word snapshot binding maximum address:=
 wrs_exp_word exponential maximum(wrs_load_word cfg context snapshot binding address).
Definition wrp_output_payload root snapshot parent binding base pitch count seed1 seed2 address:=
 let words:=wrp_row_words root snapshot binding base pitch count seed1 seed2 in
 wrs_rest_value max_root sum_root finish rest head(wf_value main)cfg context snapshot parent
  (words++[wrs_element_word snapshot binding(nth 0 words 0)address]).

Theorem wrp_event_store_payload_certified:forall root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero main)=Some(ScalarBinding(Bits Index 0))->parent(wf_one main)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count first)=Some(ScalarBinding(Bits Index count))->parent(wf_count main)=Some(ScalarBinding(Bits Index count))->
 0<=count<4611686018427387904->
 parent(ws_pitch shared1)=Some(ScalarBinding(Bits Index pitch))->parent(ws_pitch shared2)=Some(ScalarBinding(Bits Index pitch))->
 parent(ws_base shared1)=Some(ScalarBinding(Bits Index base))->parent(wf_column main)=Some(ScalarBinding(Bits Index column))->
 parent(ws_view shared1)=Some(FloatingMemrefBinding Binary32 xview)->
 (forall lane,(lane<lanes)%nat->Forall2(fun c offset=>parent(wc_column c)=Some(ScalarBinding(Bits Index offset)) /\
   0<=offset<Z.of_nat(lanes*packet))(wpc_words(nth lane comps1 wrp_default_component))(wrp_word_columns packet lane))->
 (forall lane,(lane<lanes)%nat->Forall2(fun c offset=>parent(wc_column c)=Some(ScalarBinding(Bits Index offset)) /\
   0<=offset<Z.of_nat(lanes*packet))(wpc_words(nth lane comps2 wrp_default_component))(wrp_word_columns packet lane))->
 parent(nth 0(wf_initial first)0%nat)=Some seed1->parent(nth 0(wf_initial main)0%nat)=Some seed2->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat(lanes*packet)<4611686018427387904->0<=column->base+column<4611686018427387904->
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
   (wrp_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column))) /\
 (exists raw,floating_raw_valid Binary32 raw /\
  eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 xview)
   [Bits Index(base+column)]=Returned(FloatingBinding(FloatBits Binary32 raw))) /\
 (exists raw,floating_raw_valid Binary32 raw /\
  wrp_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column)=encode_integer(config_byte_order cfg)Store32 raw).
Proof.
 intros root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2 Context Zero One Count1 Count2 CountRange
  Pitch1 Pitch2 Base Column XView Columns1 Columns2 Seed1 Seed2 BaseLow PitchLow Range ColumnLow Address XAgree RestAgree RootKept RootBound
  YView Width Offset Strides Run.
 pose proof(wrps_fold1 facts)as Fold1;pose proof(wrps_fold2 facts)as Fold2.
 unfold wf_column_region in Run;rewrite(wrps_prefix facts)in Run;cbn[fold_right]in Run.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)as[rest1[local1[state1[_[First After1]]]]].
 rewrite <-(wrps_lanes1 facts)in Columns1.
 destruct(wrp_fold_run WrsMax exponential 0 first shared1 packet comps1 cfg context snapshot Fold1 parent rest1 memory local1 state1 count base pitch
  0 xview seed1 Context ltac:(rewrite(wrps_zero facts);exact Zero)ltac:(rewrite(wrps_one facts);exact One)Count1 CountRange Pitch1 Base XView
  Columns1 ltac:(discriminate)BaseLow PitchLow ltac:(rewrite(wrps_lanes1 facts);exact Range)XAgree
  ltac:(rewrite(wrps_lanes1 facts);exact(proj1(wrps_initial1 facts)))
  ltac:(rewrite(wrps_lanes1 facts);exact(proj2(wrps_initial1 facts)))Seed1 First)
  as[State1[out1[Bind1[Typed1[Length1 Words1]]]]];subst state1.
 rewrite(wrps_lanes1 facts)in Columns1,Words1.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After1)as[rest2[env_mid[state2[MidRun After2]]]].
 set(leaves:=wrp_max_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed1)).
 destruct(warp_fold_bind_success_facts _ _ _ _ Bind1)as[_[Results1Unbound Results1Length]].
 rewrite(wrpf_types _ _ _ _ _ _ _ Fold1),(wrps_lanes1 facts)in Typed1.
 assert(Leaves:forall lane,(lane<lanes)%nat->local1(nth lane(wf_results first)0%nat)=Some(warp_fold_decode(leaves lane))).
 { intros lane Lane.
   rewrite(warp_fold_bind_lookup _ _ _ _ Bind1 lane _(nth lane out1(ScalarBinding(Poison Index))))
    by(apply nth_error_nth';rewrite ?(wrps_results1 facts),?Length1,?(wrps_lanes1 facts);lia).
   unfold leaves,wrp_max_leaves;rewrite <-Words1 by exact Lane.
   unfold warp_fold_encodes;rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))
    by(rewrite length_map,Length1,(wrps_lanes1 facts);lia).
   rewrite map_nth,(warp_fold_decode_encode Index64);[reflexivity|].
   apply wrs_nth_typed;[rewrite Length1,(wrps_lanes1 facts);exact Typed1|rewrite Length1,(wrps_lanes1 facts);lia]. }
 destruct(wrs_mid_execution cfg context levels max_nodes max_root(wf_results first)local1 rest1 memory rest2 env_mid state2 leaves
  Context Leaves(wrps_max_tree facts)MidRun)as[State2[MidKept[MidFresh MaxMid]]];subst state2.
 set(maximum:=warp_row_root levels wr_max_word leaves)in MaxMid.
 assert(ParentMid:forall id value,parent id=Some value->env_mid id=Some value)
  by(intros;apply MidKept;eapply bind_runtime_values_preserves_existing;eassumption).
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After2)as[rest3[local2[state3[_[Second After3]]]]].
 rewrite <-(wrps_lanes2 facts)in Columns2.
 rewrite <-(wrps_shared_view facts)in XView;rewrite <-(wrps_shared_base facts)in Base.
 destruct(wrp_fold_run WrsSum exponential max_root main shared2 packet comps2 cfg context snapshot Fold2 env_mid rest3 memory local2 state3 count
  base pitch maximum xview seed2 Context(ParentMid _ _ Zero)(ParentMid _ _ One)(ParentMid _ _ Count2)CountRange(ParentMid _ _ Pitch2)
  (ParentMid _ _ Base)(ParentMid _ _ XView)ltac:(intros lane Lane;pose proof(Columns2 lane Lane)as Coords;
   induction Coords as[|c offset cs cols[Known ColRange]Tail IH];constructor;try exact IH;split;[apply ParentMid;exact Known|exact ColRange])ltac:(intros _;exact MaxMid)
  BaseLow PitchLow ltac:(rewrite(wrps_lanes2 facts);exact Range)XAgree
  ltac:(rewrite(wrps_lanes2 facts);exact(proj1(wrps_initial2 facts)))
  ltac:(rewrite(wrps_lanes2 facts);exact(proj2(wrps_initial2 facts)))(ParentMid _ _ Seed2)Second)
  as[State3[out2[Bind2[Typed2[Length2 Words2]]]]];subst state3.
 rewrite(wrps_lanes2 facts)in Words2.
 rewrite(wrpf_types _ _ _ _ _ _ _ Fold2),(wrps_lanes2 facts)in Typed2.
 rewrite(wrps_shared_view facts)in XView;rewrite(wrps_shared_base facts)in Base.
 unfold wf_after_fold in After3.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After3)as[tailfuel[env_tail[tailmemory[TailRun StoreRun]]]].
 pose proof(wrps_tail facts)as Tail.
 assert(MidSame:forall id,~In id(wf_results first)->~In id(runtime_prefix_result_ids mid)->env_mid id=parent id).
 { intros id NotFirst NotMid;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ MidRun id NotMid).
   apply(warp_fold_bind_outside _ _ _ _ Bind1 id NotFirst). }
 assert(ParentFresh:forall id,In id(wf_results first) \/In id(runtime_prefix_result_ids mid)->parent id=None).
 { intros id[Inside|Inside];[apply Results1Unbound,Inside|].
   pose proof(MidFresh id Inside)as Unbound;destruct(parent id)as[v|]eqn:V;[|reflexivity].
   rewrite(bind_runtime_values_preserves_existing _ _ _ _ Bind1 _ _ V)in Unbound;discriminate. }
 destruct(wrs_tail_execution levels exponential sum_nodes max_root sum_root finish rest head(wf_value main)root_ids
  (wf_results first)(runtime_prefix_result_ids mid)(wf_results main)(wf_tail main)Tail cfg context parent env_mid root out2 local2
  (wrp_sum_leaves snapshot(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)(warp_fold_encode seed2)maximum)
  rest3 memory snapshot tailfuel env_tail tailmemory maximum base column xview Context Bind2
  Typed2
  ltac:(intros lane Lane;unfold wrp_sum_leaves;rewrite <-Words2 by exact Lane;unfold warp_fold_encodes;
   rewrite(nth_indep _ 0(warp_fold_encode(ScalarBinding(Poison Index))))by(rewrite length_map,Length2,(wrps_lanes2 facts);lia);
   rewrite map_nth;reflexivity)
  RootKept RootBound(fun id value Known=>ParentMid id value Known)MidSame ParentFresh MaxMid
  ltac:(rewrite(wrps_head_base facts);exact Base)ltac:(rewrite(wrps_head_column facts);exact Column)
  ltac:(rewrite(wrps_head_view facts);exact XView)ltac:(lia)XAgree(wrps_rest_views facts)RestAgree TailRun)
  as[TailMemory[IndexValue[payload[payload_env[PayloadBind[PayloadRun Agree]]]]]];subst tailmemory.
 assert(TailStraight:forallb warp_fold_straightb(wf_tail main)=true).
 { rewrite(wst_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail);repeat rewrite forallb_app;repeat rewrite Bool.andb_true_iff.
   repeat split.
   - apply forallb_forall;intros instruction Member;apply in_map_iff in Member as[node[<- _]];reflexivity.
   - apply wr_pure_straight,wr_f32_pure;exact(wst_finish_f32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail).
   - exact(wst_rest_straight _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail). }
 assert(HeadLoad:In(LoadInstruction(wh_value head)(wh_view head)[wh_index head])(wf_tail main)).
 { rewrite(wst_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail).
   apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;cbn;auto. }
 assert(LocalView:local2(wh_view head)=Some(FloatingMemrefBinding Binary32 xview)).
 { eapply bind_runtime_values_preserves_existing;[exact Bind2|apply ParentMid].
   rewrite(wrps_head_view facts);exact XView. }
 pose proof(wrp_tail_loaded_word cfg context(wf_tail main)head local2 env_tail memory snapshot rest3 tailfuel memory xview
  (base+column)Context TailStraight HeadLoad IndexValue LocalView XAgree TailRun)as InputRead.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)as[storefuel[env_store[storememory[_[Store Yield]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield)as[_ AfterMemory];subst after.
 assert(Kept:forall id value,parent id=Some value->env_tail id=Some value).
 { intros id value Known;eapply instruction_prefix_preserves_existing;[exact TailRun|].
   eapply bind_runtime_values_preserves_existing;[exact Bind2|apply ParentMid,Known]. }
 rewrite <-(wrps_index facts)in IndexValue.
 assert(ViewValue:env_tail(wf_view main)=Some(FloatingMemrefBinding Binary32 yview))by(apply Kept;exact YView).
 unfold eval_instruction_in_context in Store.
 rewrite Context in Store;cbn[bind_execution wf_store]in Store.
 unfold lookup_runtime_view in Store;rewrite ViewValue in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding env_tail(wf_value main))as[binding|reason| |reason|reason]eqn:Stored;cbn[bind_execution]in Store;try discriminate.
 cbn[lookup_scalars]in Store;rewrite IndexValue in Store;cbn[bind_execution]in Store.
 destruct(eval_runtime_memref_store Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 yview)
  [Bits Index(base+column)]binding)as[written|reason| |reason|reason]eqn:Written;cbn[bind_execution]in Store;try discriminate.
 injection Store as _ <-.
 destruct(subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Written)as[raw[allocation[Raw[RawRange[Present Final]]]]].
 assert(PayloadWord:wrp_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column)=encode_integer(config_byte_order cfg)Store32 raw).
 {
 unfold wrp_output_payload,wrp_row_words,wrp_row_max,wrp_row_sum;fold leaves maximum;cbn[nth].
 unfold wrs_rest_value,wrs_element_word;cbv zeta;cbn[app].
 cbv zeta in PayloadBind;rewrite PayloadBind,PayloadRun.
 unfold lookup_binding in Stored.
 rewrite(Agree _(wst_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail))in Stored.
 destruct(payload_env(wf_value main))as[[scalar|other_view|[format other|format]|format other_view]|];
 try discriminate;injection Stored as Same;subst binding;try discriminate.
 injection Raw as Format Value;subst;reflexivity.
 }
 exists allocation;split;[exact Present|split].
 - rewrite Final,PayloadWord;reflexivity.
 - split;[exact InputRead|exists raw;split;[change(0<=raw<4294967296);exact RawRange|exact PayloadWord]].
Qed.
Theorem wrp_event_store_payload:forall root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2,
 check_execution_context Index64 context=Returned tt->
 parent(wf_zero main)=Some(ScalarBinding(Bits Index 0))->parent(wf_one main)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count first)=Some(ScalarBinding(Bits Index count))->parent(wf_count main)=Some(ScalarBinding(Bits Index count))->
 0<=count<4611686018427387904->
 parent(ws_pitch shared1)=Some(ScalarBinding(Bits Index pitch))->parent(ws_pitch shared2)=Some(ScalarBinding(Bits Index pitch))->
 parent(ws_base shared1)=Some(ScalarBinding(Bits Index base))->parent(wf_column main)=Some(ScalarBinding(Bits Index column))->
 parent(ws_view shared1)=Some(FloatingMemrefBinding Binary32 xview)->
 (forall lane,(lane<lanes)%nat->Forall2(fun c offset=>parent(wc_column c)=Some(ScalarBinding(Bits Index offset)) /\
   0<=offset<Z.of_nat(lanes*packet))(wpc_words(nth lane comps1 wrp_default_component))(wrp_word_columns packet lane))->
 (forall lane,(lane<lanes)%nat->Forall2(fun c offset=>parent(wc_column c)=Some(ScalarBinding(Bits Index offset)) /\
   0<=offset<Z.of_nat(lanes*packet))(wpc_words(nth lane comps2 wrp_default_component))(wrp_word_columns packet lane))->
 parent(nth 0(wf_initial first)0%nat)=Some seed1->parent(nth 0(wf_initial main)0%nat)=Some seed2->
 0<=base->0<=pitch->base+count*pitch+Z.of_nat(lanes*packet)<4611686018427387904->0<=column->base+column<4611686018427387904->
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
   (wrp_output_payload root snapshot parent(FloatingMemrefBinding Binary32 xview)base pitch(Z.to_nat count)
    (warp_fold_encode seed1)(warp_fold_encode seed2)(base+column))).
Proof.
 intros root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2 Context Zero One Count1 Count2 CountRange
  Pitch1 Pitch2 Base Column XView Columns1 Columns2 Seed1 Seed2 BaseLow PitchLow Range ColumnLow Address XAgree RestAgree RootKept RootBound
  YView Width Offset Strides Run.
 destruct(wrp_event_store_payload_certified root parent fuel memory after snapshot count pitch base column xview yview seed1 seed2 Context Zero One Count1 Count2 CountRange Pitch1 Pitch2 Base Column XView Columns1 Columns2 Seed1 Seed2 BaseLow PitchLow Range ColumnLow Address XAgree RestAgree RootKept RootBound YView Width Offset Strides Run)as[allocation[Present[Bytes _]]].
 exists allocation;auto.
Qed.

End Event.
