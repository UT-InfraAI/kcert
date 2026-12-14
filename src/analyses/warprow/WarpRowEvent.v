(** One output of a warp-row source: the column body writes exactly the
    element payload of its row statistics at the output's four-byte cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedPrimitive NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence OrderedWarpRow.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints ParallelCoordinateExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures I32SubgroupMemory SourceI32Form I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldFold
 WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowFold WarpRowIteration WarpRowFoldRun WarpRowTail WarpRowTailRun.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable levels:nat.
Variable syntax:warp_fold_syntax.
Variable shared size:nat.
Variable captures:list(nat*Z).
Variable max_nodes:list wr_max_node.
Variable exponential:floating_operation.
Variable terms:list wr_term.
Variable sum_nodes:list ordered_float_node.
Variable max_root sum_root:nat.
Variable finish element:list structured_instruction.
Variable out_base:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.
Notation lanes:=(warp_row_width levels).
Notation root_ids:=(runtime_prefix_result_ids(wf_root syntax)).
Notation finish_ids:=(wr_finish_ids finish).

Record wr_source_facts:Prop:={
 wrs_fold:wr_fold_facts lanes syntax 2 shared size captures;
 wrs_tail:wr_tail_facts levels syntax max_nodes exponential terms sum_nodes max_root sum_root finish element root_ids;
 wrs_initial:List.length(wf_initial syntax)=(lanes*2)%nat;
 wrs_seeds:forall lane position,(lane<lanes)%nat->In position(wr_positions lanes 2 lane)->
  nth position(wf_initial syntax)0%nat=nth(lanes*(position/lanes))(wf_initial syntax)0%nat;
 wrs_value:In(wf_value syntax)(runtime_prefix_result_ids element) \/In(wf_value syntax)finish_ids \/
  wf_value syntax=max_root \/wf_value syntax=sum_root;
 wrs_index:exists operation,In(ScalarInstruction(wf_index syntax)operation[out_base;wf_column syntax])element /\
  scalar_instruction operation=Binary Add /\scalar_result operation=Index;
 wrs_index_result:In(wf_index syntax)(runtime_prefix_result_ids element);
 wrs_base_fresh:~In out_base(wf_results syntax) /\~In out_base(runtime_prefix_result_ids(wf_tail syntax));
 wrs_column_fresh:~In(wf_column syntax)(wf_results syntax) /\~In(wf_column syntax)(runtime_prefix_result_ids(wf_tail syntax));
 wrs_view_fresh:~In(wf_view syntax)(wf_results syntax) /\~In(wf_view syntax)(runtime_prefix_result_ids(wf_tail syntax));
 wrs_element_views:forall id,In id(readonly_prefix_views element)->
  ~In id(wf_results syntax) /\~In id(runtime_prefix_result_ids(wf_tail syntax));
 wrs_column_prefix:wf_column_prefix syntax=[]}.
Hypothesis facts:wr_source_facts.

Definition wr_partials parent count lane:=fold_left(fun words index=>
 wr_update lanes syntax 2 shared size captures cfg context snapshot parent lane index words)
 (seq 0(Z.to_nat count))(wr_seed_words lanes syntax 2 parent).
(** The words a row publishes: the two roots, then the finish values. *)
Definition wr_row_words root(partials:nat->list Z):=
 let maximum:=wr_max_word_of levels partials in let total:=wr_sum_word_of levels exponential partials in
 maximum::total::wr_finish_words max_root sum_root finish context root[maximum;total].
(** The element payload of one output from its own bindings and the row words. *)
Definition wr_payload parent(words:list Z):list Z:=
 match wr_payload_env max_root sum_root finish parent words with
 | Returned payload=>match eval_instruction_prefix(List.length element)Index64 cfg context element payload snapshot with
   | Returned(_,(env,_))=>match env(wf_value syntax)with
     | Some(FloatingBinding(FloatBits Binary32 raw))=>encode_integer(config_byte_order cfg)Store32 raw
     | _=>[0;0;0;0]end
   | _=>[0;0;0;0]end
 | _=>[0;0;0;0]end.
Definition wr_event_payload root parent count:=wr_payload parent(wr_row_words root(wr_partials parent count)).

Lemma wr_payload_length:forall parent words,List.length(wr_payload parent words)=4%nat.
Proof.
 intros;unfold wr_payload.
 destruct(wr_payload_env _ _ _ _ _)as[payload| | | |];try reflexivity.
 destruct(eval_instruction_prefix _ _ _ _ _ _ _)as[[remaining[env memory]]| | | |];try reflexivity.
 destruct(env(wf_value syntax))as[[| |[format raw|]|]|];try reflexivity;destruct format;try reflexivity.
 apply encode_integer_length.
Qed.

Theorem wr_event_store_payload:forall root column_env fuel memory after count base column view,
 check_execution_context Index64 context=Returned tt->
 column_env(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->column_env(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 column_env(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<scalar_half Index64 Index->
 (forall capture,In capture captures->column_env(fst capture)<>None)->
 (forall lane id scale,(lane<lanes)%nat->In id(wr_support lanes syntax shared size lane)->
  In(wr_rename lanes syntax shared size lane id,scale)captures->
  column_env id=wf_lane_parent captures column_env lane(wr_rename lanes syntax shared size lane id))->
 (forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax) ->
 (forall id binding view,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  column_env id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 (forall id binding view,In id(readonly_prefix_views element)->
  column_env id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 (forall id value,root id=Some value->column_env id=Some value)->
 (forall id,In id root_ids->root id<>None)->
 column_env(wf_view syntax)=Some(FloatingMemrefBinding Binary32 view)->view_element view=Store32->view_offset view=0->view_strides view=[1]->
 column_env out_base=Some(ScalarBinding(Bits Index base))->column_env(wf_column syntax)=Some(ScalarBinding(Bits Index column))->
 0<=base+column<scalar_half Index64 Index->
 eval_region_in_context fuel Index64 cfg context YieldExit[](wf_column_region syntax)column_env memory=Returned([],after)->
 exists allocation,memory(view_allocation view)=Some allocation /\
 after=subgroup_output_memory memory(view_allocation view)allocation
  (write_bytes(allocation_cells allocation)(4*(base+column))(wr_event_payload root column_env count)).
Proof.
 intros root parent fuel memory after count base column view Context Zero One Count CountRange
 CaptureBound Captures Views ViewAgree ElementAgree RootKept RootBound View Width Offset Strides Base Column Address Run.
 unfold wf_column_region in Run;rewrite(wrs_column_prefix facts)in Run;cbn[fold_right]in Run.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)as[rest[local[state[Fuel[Fold After]]]]].
 destruct(wr_fold_lanes lanes syntax 2 shared size captures cfg context snapshot(wrs_fold facts)parent rest memory local state count
  Context Zero One Count CountRange(wrs_seeds facts)(wrs_initial facts)CaptureBound Captures Views ViewAgree Fold)
  as[State[out[Bind[Typed Lanes]]]];subst state.
 unfold wf_after_fold in After.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After)as[tailfuel[env_tail[tailmemory[TailRun StoreRun]]]].
 rewrite(wrf_types _ _ _ _ _ _(wrs_fold facts))in Typed.
 replace(lanes*2)%nat with(2*lanes)%nat in Typed by lia.
 pose proof(wrs_tail facts)as Tail.
 assert(Partials:forall lane,(lane<lanes)%nat->
  wr_partials parent count lane=warp_fold_encodes(warp_fold_project out[lane;(lanes+lane)%nat])).
 { intros lane Lane;unfold wr_partials;rewrite <-(Lanes lane Lane);unfold wr_positions;cbn[seq map].
   replace(lanes*0+lane)%nat with lane by lia;replace(lanes*1+lane)%nat with(lanes+lane)%nat by lia;reflexivity. }
 destruct(wr_tail_execution levels syntax max_nodes exponential terms sum_nodes max_root sum_root finish element root_ids Tail
  context cfg parent root out local(wr_partials parent count)rest memory snapshot
  tailfuel env_tail tailmemory Context Bind Typed Partials
  RootKept RootBound(wrs_element_views facts)ElementAgree TailRun)
  as[TailMemory[payload[payload_env[PayloadBind[PayloadRun Agree]]]]];subst tailmemory.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)as[storefuel[env_store[storememory[StoreFuel[Store Yield]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield)as[_ AfterMemory];subst after.
 assert(Kept:forall id value,parent id=Some value->env_tail id=Some value).
 { intros id value Known;eapply instruction_prefix_preserves_existing;[exact TailRun|].
   eapply bind_runtime_values_preserves_existing;[exact Bind|exact Known]. }
 (* The index fact of the element code. *)
 assert(TailStraight:forallb warp_fold_straightb(wf_tail syntax)=true).
 { rewrite(wrt_split _ _ _ _ _ _ _ _ _ _ _ Tail),!forallb_app,(wr_pure_straight _(wrt_stats_pure _ _ _ _ _ _ _ _ _ _ _ Tail)),
    (wr_pure_straight _(wr_f32_pure _(wrt_finish_f32 _ _ _ _ _ _ _ _ _ _ _ Tail))),(wrt_element_straight _ _ _ _ _ _ _ _ _ _ _ Tail);reflexivity. }
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ local memory env_tail memory
  (wr_straight_readonly _ TailStraight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ TailRun))as[_[_ TailFacts]].
 destruct(wrs_index facts)as[operation[IndexMember[Opcode Result]]].
 assert(IndexTail:In(ScalarInstruction(wf_index syntax)operation[out_base;wf_column syntax])(wf_tail syntax)).
 { rewrite(wrt_split _ _ _ _ _ _ _ _ _ _ _ Tail);apply in_or_app;right;apply in_or_app;right;exact IndexMember. }
 rewrite Forall_forall in TailFacts;destruct(TailFacts _ IndexTail)as[IndexFact _].
 destruct IndexFact as[values[value[Values[Eval IndexBound]]]].
 destruct(wrs_base_fresh facts)as[BaseOut BaseTail].
 destruct(wrs_column_fresh facts)as[ColumnOut ColumnTail].
 assert(TailBase:env_tail out_base=Some(ScalarBinding(Bits Index base)))by(apply Kept;exact Base).
 assert(TailColumn:env_tail(wf_column syntax)=Some(ScalarBinding(Bits Index column)))by(apply Kept;exact Column).
 cbn[lookup_scalars]in Values;rewrite TailBase,TailColumn in Values;cbn[bind_execution]in Values;injection Values as <-.
 rewrite(wf_index_add_value _ _ _ _ Opcode Result Eval)in IndexBound.
 assert(IndexValue:env_tail(wf_index syntax)=Some(ScalarBinding(Bits Index(base+column)))).
 { rewrite IndexBound;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   change(scalar_modulus Index64 Index)with 18446744073709551616;change(scalar_half Index64 Index)with 9223372036854775808 in Address;lia. }
 assert(ViewValue:env_tail(wf_view syntax)=Some(FloatingMemrefBinding Binary32 view))by(apply Kept;exact View).
 unfold eval_instruction_in_context in Store.
 rewrite Context in Store;cbn[bind_execution wf_store]in Store.
 unfold lookup_runtime_view in Store;rewrite ViewValue in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding env_tail(wf_value syntax))as[binding|reason| |reason|reason]eqn:Stored;cbn[bind_execution]in Store;try discriminate.
 cbn[lookup_scalars]in Store;rewrite IndexValue in Store;cbn[bind_execution]in Store.
 destruct(eval_runtime_memref_store Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)
  [Bits Index(base+column)]binding)as[written|reason| |reason|reason]eqn:Written;cbn[bind_execution]in Store;try discriminate.
 injection Store as _ <-.
 destruct(subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Written)as[raw[allocation[Raw[Range[Present Final]]]]].
 exists allocation;split;[exact Present|rewrite Final].
 f_equal;f_equal.
 unfold wr_event_payload,wr_payload,wr_row_words;rewrite PayloadBind,PayloadRun.
 unfold lookup_binding in Stored.
 rewrite(Agree _(wrs_value facts))in Stored.
 destruct(payload_env(wf_value syntax))as[[scalar|other_view|[format other|format]|format other_view]|];
 try discriminate;injection Stored as Same;subst binding;try discriminate.
 injection Raw as Format Value;subst;reflexivity.
Qed.
End Event.
