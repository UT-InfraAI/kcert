(** Whole-source LayerNorm refinement and complete physical warp-row launch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedPrimitive NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory
 OrderedWarpFold OrderedWarpRow.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints IterationControl
 ScopedStructuredRenaming BoundedStructured.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures SubgroupSourceKernel I32SubgroupMemory
 SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldFold
 WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldEvent WarpFoldSourceEvents WarpFoldWrites WarpFoldKernel
 WarpFoldKernelWrites WarpFoldKernelBytes WarpFoldLaunch.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowExecution WarpRowLaunch WarpRowTail WarpRowTailRun WarpRowKernel
 WarpRowSingleFold WarpRowSingleTail WarpRowLayerNormWords WarpRowLayerNormFold WarpRowLayerNormTail WarpRowLayerNormFinish WarpRowLayerNormEvent WarpRowLayerNormKernel WarpRowLayerNormShiftedFold WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPhase WarpRowLayerNormShiftedEvent.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
Import ListNotations.
Open Scope Z_scope.

Local Arguments rlnkf_columns {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_columns_range {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_columns_whole {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_count1 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_count2 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_count_range {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_input_parameter {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_inputs {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_lane_columns1 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_lane_columns2 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_levels {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_one {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_out_base {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_pitch1 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_pitch2 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_pitch_range {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_root_constants {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_row_pure {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_row_readonly {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_seed1 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_seed2 {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_view_parameter {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_view_position {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_width {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.
Local Arguments rlnkf_zero {levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch} _.

Section Kernel.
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
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count pitch:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation input_views:=(readonly_prefix_views(rlnt_head_code max_root head++rest)).

Hypothesis facts:rlnhs_source_facts levels main first max_nodes rawsum_root width_id max_root anchor delta shared1 shared2 comps1 comps2 sum_nodes sum_root
 finish rest head.
Hypothesis kernel:rlnk_kernel_facts levels main first width_id width_word max_root shared1 shared2 comps1 comps2 rest head parameters out_position columns count pitch.

Definition rlnhk_binding(root:runtime_environment):=match root(ws_view shared1)with Some b=>b|None=>ScalarBinding(Poison Index)end.
Definition rlnhk_seed(root:runtime_environment)id:=match root id with Some b=>warp_fold_encode b|None=>0 end.
Definition rlnhk_output_parent root(output:nat):runtime_environment:=
 match wf_column_capture main context root(Z.of_nat output/columns)(Z.of_nat output mod columns)with
 | Returned parent=>parent|_=>fun _=>None end.
(** The closed-form machine instance read by the native renderer. *)
Definition rlnhk_machine snapshot root:warp_row_kernel:={|
 warp_row_levels:=levels;warp_row_families:=2;
 warp_row_operation:=fun _=>wr_add_word;
 warp_row_indices:=seq 0(Z.to_nat count);
 warp_row_initial:=[rlnhk_seed root(nth 0(wf_initial first)0%nat)];
 warp_row_update:=fun row lane index words=>
  [rlnh_lane_step cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns)pitch
   (wrs_load_word cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns))lane index(nth 0 words 0)];
 warp_row_seed:=fun row family lane carries roots=>if Nat.eqb family 0 then nth 0 carries 0 else
  rlnf_lane_words RlnSquares wr_multiply_operation cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns)pitch
   (wr_add_word(wrs_load_word cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns))(rln_divide_word(nth 0 roots 0)width_word))lane(Z.to_nat count)(rlnhk_seed root(nth 0(wf_initial main)0%nat));
 warp_row_finish:=fun row roots=>
  let mean:=wr_add_word(wrs_load_word cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns))(rln_divide_word(nth 0 roots 0)width_word)in let squares:=nth 1 roots 0 in
  mean::squares::wr_finish_words max_root sum_root finish context root[mean;squares]|}.
Definition rlnhk_machine_payload snapshot root output(words:list Z):=
 rlnt_rest_value max_root sum_root finish rest head(wf_value main)cfg context snapshot(rlnhs_entered anchor cfg context snapshot(rlnhk_output_parent root output)(rlnhk_binding root)(Z.of_nat output/columns*columns))
  (words++[rlnhs_element_word cfg context snapshot(rlnhk_binding root)(nth 0 words 0)(Z.of_nat output)]).
Definition rlnhk_source_payload snapshot root output:=
 warp_row_source_payload(rlnhk_machine snapshot root)(Z.to_nat columns)(rlnhk_machine_payload snapshot root)output.

Lemma rlnhk_machine_words:forall snapshot root row,
 warp_row_source_words(rlnhk_machine snapshot root)row=
 rlnhs_row_words levels width_word max_root sum_root finish cfg context root snapshot(rlnhk_binding root)(Z.of_nat row*columns)pitch
  (Z.to_nat count)(rlnhk_seed root(nth 0(wf_initial first)0%nat))(rlnhk_seed root(nth 0(wf_initial main)0%nat)).
Proof.
 intros snapshot root row;unfold warp_row_source_words,rlnhs_row_words,rlnhs_row_max,rlnhs_row_sum.
 cbn[warp_row_finish rlnhk_machine warp_row_families warp_row_expected_roots app warp_row_operation Nat.eqb].
 unfold warp_row_leaves,warp_row_partial;cbn[warp_row_seed warp_row_update warp_row_indices warp_row_initial rlnhk_machine Nat.eqb
  warp_row_levels].
 assert(Sum:forall lane,nth 0(fold_left(fun values index=>
   [rlnh_lane_step cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns)pitch
   (wrs_load_word cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns))lane index(nth 0 values 0)])
   (seq 0(Z.to_nat count))[rlnhk_seed root(nth 0(wf_initial first)0%nat)])0=
  rlnhs_first_leaves cfg context snapshot(rlnhk_binding root)(Z.of_nat row*columns)pitch(Z.to_nat count)
   (rlnhk_seed root(nth 0(wf_initial first)0%nat))lane).
 { intros lane;unfold rlnhs_first_leaves,rlnh_phase_leaves,rlnh_lane_words.
   generalize(seq 0(Z.to_nat count))as indices;intros indices;generalize(rlnhk_seed root(nth 0(wf_initial first)0%nat))as seed.
   induction indices as[|index following IH];intros seed;cbn;[reflexivity|apply IH]. }
 unfold warp_row_root;rewrite(wr_node_value_ext _ _ _ _ Sum);reflexivity.
Qed.

Lemma rlnhk_root_literal:forall env root id value,
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root main)env=Returned root->
 In(subgroup_source_constant id Index value)(wf_root main)->root id=Some(ScalarBinding(make_bits Index64 Index value)).
Proof.
 intros env root id value Context Root Member.
 exact(subgroup_source_literal_capture(wf_root main)cfg context env root(fun _=>None)id Index value Context
  (wf_constant_pure _(rlnkf_root_constants kernel))(wf_constant_readonly _(rlnkf_root_constants kernel))Root Member).
Qed.

Lemma rlnhk_float_literal:forall env root,
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root main)env=Returned root->
 root width_id=Some(warp_fold_decode width_word).
Proof.
 intros env root Context Root.
 set(memory:=(fun _=>None):byte_memory).
 pose proof(subgroup_pure_prefix_run _ _ cfg _ _ _ memory Context(wf_constant_pure _(rlnkf_root_constants kernel))Root)as Prefix.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ env memory root memory
  (wf_constant_readonly _(rlnkf_root_constants kernel))(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))as[_[_ Facts]].
 rewrite Forall_forall in Facts.
 pose proof(proj2(Facts _(rlnkf_width kernel)))as Constant.
 unfold floating_instruction_fact in Constant;cbn[floating_operation_hardware]in Constant.
 destruct Constant as[args[value[Args[Eval Bound]]]].
 cbn[lookup_bindings]in Args;injection Args as <-.
 pose proof(eval_floating_return_typed _ _ _ _ Eval)as Typed.
 assert(Value:value=FloatingBinding(FloatBits Binary32 width_word)).
 { unfold eval_floating in Eval.
   cbn[floating_operation_check runtime_arguments_check floating_operation_operands eval_floating_payload
    bind_execution floating_operation_result]in Eval.
   repeat match type of Eval with context[if ?guard then _ else _]=>destruct guard end;try discriminate.
   injection Eval as <-;reflexivity. }
 subst value.
 pose proof(warp_fold_decode_encode Index64(FloatingBinding(FloatBits Binary32 width_word))Typed)as Round.
 change(warp_fold_decode width_word=FloatingBinding(FloatBits Binary32 width_word))in Round.
 rewrite Round;exact Bound.
Qed.

Theorem rlnhk_event_writes:forall env root snapshot schema values entries output_view rows events memory final,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root main)env=Returned root->
 wf_chain main cfg context memory events final->
 Forall(wf_event_capture main context root)events->
 Forall(fun event=>0<=wf_event_row event<rows /\0<=wf_event_column event<columns)events->
 rows*columns<2147483648->
 subgroup_unchanged_inputs(view_allocation output_view)memory snapshot->
 Forall(wf_event_write(view_allocation output_view)columns(rlnhk_source_payload snapshot root))events /\
 subgroup_unchanged_inputs(view_allocation output_view)final snapshot.
Proof.
 intros env root snapshot schema values entries output_view rows events memory final Contract Noalias Parameters Output Context Root Chain.
 assert(RootParameters:parameter_environment parameters values root)
  by(eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Root|exact Parameters]).
 pose proof(rlnkf_root_constants kernel)as RootConstants.
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root main)->
  root id=Some(ScalarBinding(make_bits Index64 Index value)))by(intros;eapply rlnhk_root_literal;eassumption).
 assert(RootWidth:root width_id=Some(warp_fold_decode width_word))by(eapply rlnhk_float_literal;[exact Context|exact Root]).
 assert(RootBound:forall id,In id(runtime_prefix_result_ids(wf_root main))->root id<>None).
 { intros id Member;exact(wf_pure_bound _ _ cfg _ _ _ memory Context(wf_constant_pure _ RootConstants)
    (wf_constant_readonly _ RootConstants)Root id Member). }
 pose proof(rlnkf_columns_range kernel)as ColumnsRange.
 pose proof(rlnkf_count_range kernel)as CountRange.
 pose proof(rlnkf_pitch_range kernel)as PitchRange.
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract RootParameters(rlnkf_input_parameter kernel))
  as[xview[RootX _]].
 induction Chain as[memory|event following final Execute Chain IH];intros Captures Bounds Area Frame.
 - split;[constructor|exact Frame].
 - inversion Captures as[|? ? Capture TailCaptures];subst.
   inversion Bounds as[|? ? Bound TailBounds];subst;destruct Bound as[RowBound ColumnBound].
   pose proof Capture as CaptureCopy.
   unfold wf_event_capture,wf_column_capture in Capture.
   set(row:=wf_event_row event)in *.
   set(column:=wf_event_column event)in *.
   destruct(bind_fresh root(wf_row main)(ScalarBinding(make_bits Index64 Index row)))as[entered| | | |]eqn:Entered;
    cbn[bind_execution]in Capture;try discriminate.
   destruct(eval_pure_prefix Index64 context(wf_row_prefix main)entered)as[rowenv| | | |]eqn:RowEnv;cbn[bind_execution]in Capture;try discriminate.
   pose proof Execute as Run;unfold wf_event_exec in Run.
   set(parent:=wf_event_env event)in *.
   assert(EnteredKept:forall id value,root id=Some value->entered id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(RowKept:forall id value,entered id=Some value->rowenv id=Some value)by(eapply pure_prefix_preserves_existing;exact RowEnv).
   assert(ColumnKept:forall id value,rowenv id=Some value->parent id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(Kept:forall id value,root id=Some value->parent id=Some value)
    by(intros;apply ColumnKept,RowKept,EnteredKept;assumption).
   assert(Constant:forall id value,In(subgroup_source_constant id Index value)(wf_root main)->0<=value<4611686018427387904->
    parent id=Some(ScalarBinding(Bits Index value))).
   { intros id value Member Range;apply Kept;rewrite(Literal _ _ Member),Small by exact Range;reflexivity. }
   assert(Columns:root(wf_columns main)=Some(ScalarBinding(Bits Index columns))).
   { rewrite(Literal _ _(rlnkf_columns kernel)),Small by lia;reflexivity. }
   assert(ParentParameters:parameter_environment parameters values parent)
    by(eapply parameter_environment_preserved;[intros id value Known;apply Kept;exact Known|exact RootParameters]).
   assert(Views:prefix_load_allocations_agree(rlnt_head_code max_root head++rest)parent(wf_event_before event)snapshot).
   { eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|
     exact(rlnkf_inputs kernel)|exact Frame]. }
   assert(ParentX:parent(ws_view shared1)=Some(FloatingMemrefBinding Binary32 xview))by(apply Kept;exact RootX).
   assert(XAgree:one_allocation_agreement(wf_event_before event)snapshot(view_allocation xview)).
   { apply(Views(ws_view shared1)(FloatingMemrefBinding Binary32 xview)xview);[|exact ParentX|reflexivity].
     unfold readonly_prefix_views;rewrite flat_map_app;apply in_or_app;left;cbn.
     rewrite(rlnhsf_head_view levels main first max_nodes rawsum_root width_id max_root anchor delta shared1 shared2 comps1 comps2 sum_nodes sum_root finish rest head facts);left;reflexivity. }
   assert(RestAgree:forall id binding view,In id(readonly_prefix_views rest)->parent id=Some binding->runtime_view_layout binding=Some view->
    one_allocation_agreement(wf_event_before event)snapshot(view_allocation view)).
   { intros id binding view Member;apply Views;unfold readonly_prefix_views in *;rewrite flat_map_app;apply in_or_app;right;exact Member. }
   destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters(rlnkf_view_parameter kernel))
    as[actual[ParentView[Width[Offset Strides]]]].
   assert(SameOutput:actual=output_view).
   { pose proof(rlnkf_view_position kernel)as Position.
     destruct(nth_error parameters out_position)as[[id ty]|]eqn:At;[|discriminate].
     apply Nat.eqb_eq in Position;subst id.
     destruct(ParentParameters _ _ _ At)as[binding[Value Known]].
     rewrite ParentView in Known;injection Known as <-.
     unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
   subst actual.
   destruct(rlnkf_out_base kernel)as[operation[BaseMember[Opcode Result]]].
   destruct(subgroup_pure_prefix_facts(wf_row_prefix main)cfg context entered rowenv(wf_event_before event)Context
    (rlnkf_row_pure kernel)(rlnkf_row_readonly kernel)RowEnv)as[_ RowFacts].
   rewrite Forall_forall in RowFacts;pose proof(RowFacts _ BaseMember)as BaseFact.
   destruct BaseFact as[args[value[Args[Eval BaseBound]]]].
   assert(RowValue:entered(wf_row main)=Some(ScalarBinding(Bits Index row))).
   { rewrite(bind_fresh_lookup _ _ _ _ Entered),Small by nia;reflexivity. }
   cbn[lookup_scalars]in Args;rewrite(RowKept _ _ RowValue),(RowKept _ _(EnteredKept _ _ Columns))in Args;cbn[bind_execution]in Args;injection Args as <-.
   rewrite(wf_mul_value _ _ _ _ Opcode Result Eval)in BaseBound.
   assert(Base:parent(ws_base shared1)=Some(ScalarBinding(Bits Index(row*columns)))).
   { apply ColumnKept;rewrite BaseBound,Small by nia;reflexivity. }
   assert(ColumnValue:parent(wf_column main)=Some(ScalarBinding(Bits Index column))).
   { rewrite(bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
   pose proof(rlnkf_seed1 kernel)as SeedMember1;pose proof(rlnkf_seed2 kernel)as SeedMember2.
   destruct(root(nth 0(wf_initial first)0%nat))as[seed1|]eqn:Seed1;[|exfalso;exact(RootBound _ SeedMember1 Seed1)].
   destruct(root(nth 0(wf_initial main)0%nat))as[seed2|]eqn:Seed2;[|exfalso;exact(RootBound _ SeedMember2 Seed2)].
   assert(Lanes1:forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps1 wrs_default_component))=
    Some(ScalarBinding(Bits Index(Z.of_nat lane)))).
   { intros lane Lane;apply Constant;[exact(rlnkf_lane_columns1 kernel lane Lane)|pose proof(rlnkf_levels kernel);
     assert(Width32:(lanes<=32)%nat)by(unfold warp_row_width;change 32%nat with(Nat.pow 2 5);apply Nat.pow_le_mono_r;lia);lia]. }
   assert(Lanes2:forall lane,(lane<lanes)%nat->parent(wc_column(nth lane comps2 wrs_default_component))=
    Some(ScalarBinding(Bits Index(Z.of_nat lane)))).
   { intros lane Lane;apply Constant;[exact(rlnkf_lane_columns2 kernel lane Lane)|pose proof(rlnkf_levels kernel);
     assert(Width32:(lanes<=32)%nat)by(unfold warp_row_width;change 32%nat with(Nat.pow 2 5);apply Nat.pow_le_mono_r;lia);lia]. }
   assert(Width32:(lanes<=32)%nat)
    by(pose proof(rlnkf_levels kernel);unfold warp_row_width;change 32%nat with(Nat.pow 2 5);apply Nat.pow_le_mono_r;lia).
   assert(BaseLow:0<=row*columns)by nia.
   assert(RowColumns:row*columns+columns<=rows*columns)by nia.
   assert(RangeBound:row*columns+count*pitch+Z.of_nat lanes<4611686018427387904)by lia.
   assert(AddressBound:row*columns+column<4611686018427387904)by lia.
   destruct(rlnhs_event_store_payload levels main first max_nodes rawsum_root width_id width_word max_root anchor delta shared1 shared2 comps1 comps2 sum_nodes sum_root finish
    rest head cfg context facts root parent(wf_event_fuel event)(wf_event_before event)(wf_event_after event)snapshot count pitch
    (row*columns)column xview output_view seed1 seed2 Context(Kept _ _ RootWidth)
    (Constant _ _(rlnkf_zero kernel)ltac:(lia))(Constant _ _(rlnkf_one kernel)ltac:(lia))
    (Constant _ _(rlnkf_count1 kernel)ltac:(lia))(Constant _ _(rlnkf_count2 kernel)ltac:(lia))ltac:(lia)
    (Constant _ _(rlnkf_pitch1 kernel)ltac:(lia))(Constant _ _(rlnkf_pitch2 kernel)ltac:(lia))Base ColumnValue ParentX Lanes1 Lanes2
    (Kept _ _ Seed1)(Kept _ _ Seed2)BaseLow ltac:(lia)RangeBound ltac:(lia)AddressBound XAgree RestAgree Kept RootBound
    ParentView Width Offset Strides Execute)
    as[allocation[Present Written]].
   assert(Write:wf_event_write(view_allocation output_view)columns(rlnhk_source_payload snapshot root)event).
   { exists allocation;split;[exact Present|rewrite Written].
     unfold wf_event_output;fold row column.
     rewrite Z2Nat.id by nia.
     unfold rlnhk_source_payload,warp_row_source_payload,rlnhk_machine_payload.
     rewrite rlnhk_machine_words.
     assert(OutRow:(Z.to_nat(row*columns+column)/Z.to_nat columns=Z.to_nat row)%nat).
     { rewrite Z2Nat.inj_add,Z2Nat.inj_mul by lia;symmetry;apply Nat.div_unique with(r:=Z.to_nat column);nia. }
     rewrite OutRow,(Z2Nat.id row)by lia.
     unfold rlnhk_binding;rewrite RootX.
     unfold rlnhk_seed;rewrite Seed1,Seed2.
     unfold rlnhk_output_parent;rewrite Z2Nat.id by nia.
     replace((row*columns+column)/columns)with row by(apply Z.div_unique with(r:=column);lia).
     replace((row*columns+column)mod columns)with column by(apply Z.mod_unique with(q:=row);lia).
     unfold wf_event_capture in CaptureCopy;unfold row,column,parent;rewrite CaptureCopy;reflexivity. }
   assert(NextFrame:subgroup_unchanged_inputs(view_allocation output_view)(wf_event_after event)snapshot).
   { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
   destruct(IH TailCaptures TailBounds Area NextFrame)as[Writes FinalFrame].
   split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

Theorem rlnhk_kernel_launch_bytes:forall env schema values entries output_view rows fuel returned final warps grid,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 env(wf_rows main)=Some(ScalarBinding(Bits Index rows))->0<=rows->rows*columns<2147483648->
 (0<warps)%nat->(Z.to_nat rows<=warp_row_groups warps levels*grid)%nat->
 eval_region_in_context fuel Index64 cfg context ReturnExit[](wf_kernel main)env(listed_memory entries)=Returned(returned,final)->
 returned=[] /\exists root allocation,
 eval_pure_prefix Index64 context(wf_root main)env=Returned root /\
 listed_memory entries(view_allocation output_view)=Some allocation /\
 let machine:=rlnhk_machine(listed_memory entries)root in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_log_cells(rlnhk_machine_payload(listed_memory entries)root)(warp_row_write_log state)(allocation_cells allocation))in
 (exists actions state,warp_row_physical_run machine(Z.to_nat columns)(Z.to_nat rows)warps grid actions
   (warp_row_launch_initial machine)=Some state /\
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)) /\
 (forall actions state,warp_row_physical_run machine(Z.to_nat columns)(Z.to_nat rows)warps grid actions
   (warp_row_launch_initial machine)=Some state->
  (forall action next,warp_row_physical_step machine(Z.to_nat columns)(Z.to_nat rows)warps grid action state<>Some next)->
  warp_row_launch_finished machine(Z.to_nat rows)state /\byte_memory_equiv final(observe state)).
Proof.
 intros env schema values entries output_view rows fuel returned final warps grid Contract Noalias Parameters Output Context
 Rows RowsNonnegative Area Warps Geometry Run.
 pose proof(rlnkf_root_constants kernel)as RootConstants.
 unfold wf_kernel in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wf_constant_pure _ RootConstants)Run)as[remaining[root[Root Tail]]].
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root main)->
  root id=Some(ScalarBinding(make_bits Index64 Index value))).
 { intros;eapply rlnhk_root_literal;eassumption. }
 pose proof(rlnkf_columns_range kernel)as ColumnsRange.
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value)by exact wrs_small.
 assert(Zero:root(wf_zero main)=Some(ScalarBinding(Bits Index 0))).
 { rewrite(Literal _ _(rlnkf_zero kernel));reflexivity. }
 assert(One:root(wf_one main)=Some(ScalarBinding(Bits Index 1))).
 { rewrite(Literal _ _(rlnkf_one kernel));reflexivity. }
 assert(Columns:root(wf_columns main)=Some(ScalarBinding(Bits Index columns))).
 { rewrite(Literal _ _(rlnkf_columns kernel)),Small by lia;reflexivity. }
 assert(RootRows:root(wf_rows main)=Some(ScalarBinding(Bits Index rows))).
 { eapply pure_prefix_preserves_existing;[exact Root|exact Rows]. }
 assert(RowsRange:0<=rows<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;nia).
 assert(ColumnsHalf:0<=columns<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(wf_kernel_tail_events main cfg context root remaining(listed_memory entries)returned final rows columns Context
  (rlnkf_row_pure kernel)Zero One RootRows RowsRange Columns ColumnsHalf Tail)
  as[Returned[events[Chain[Captures Coordinates]]]].
 pose proof(wf_event_bounds _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Bounds.
 pose proof(wf_coordinates_complete _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Coverage.
 destruct(rlnhk_event_writes env root(listed_memory entries)schema values entries output_view rows events(listed_memory entries)final
  Contract Noalias Parameters Output Context Root Chain Captures Bounds Area ltac:(intros id Different;reflexivity))as[Writes _].
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output)as[Global[Admit[allocation[Present Live]]]].
 set(snapshot:=listed_memory entries)in *.
 set(machine:=rlnhk_machine snapshot root).
 set(payload:=rlnhk_machine_payload snapshot root).
 set(columns_nat:=Z.to_nat columns).
 assert(PayloadLength:forall output,List.length(warp_row_source_payload machine columns_nat payload output)=4%nat).
 { intros;unfold warp_row_source_payload,payload,rlnhk_machine_payload;apply rlnt_rest_value_length. }
 assert(Source:byte_memory_equiv final(subgroup_output_memory snapshot(view_allocation output_view)allocation
  (warp_fold_reference_cells(rlnhk_source_payload snapshot root)(seq 0(Z.to_nat(rows*columns)))(allocation_cells allocation)))).
 { eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply PayloadLength].
   rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl. }
 split;[exact Returned|exists root,allocation;split;[exact Root|split;[exact Present|]]].
 cbv zeta;fold snapshot machine payload.
 assert(MachineOk:warp_row_kernel_ok machine=true).
 { unfold warp_row_kernel_ok;cbn;rewrite(proj2(Nat.leb_le _ _)(rlnkf_levels kernel));reflexivity. }
 destruct(warp_row_physical_bytes machine columns_nat(Z.to_nat rows)MachineOk(rlnkf_columns_whole kernel)warps grid Warps Geometry
  payload PayloadLength)as[Exists Every].
 assert(Observe:forall state,(forall cells address,
   warp_fold_log_cells payload(warp_row_write_log state)cells address=
   warp_fold_reference_cells(warp_row_source_payload machine columns_nat payload)(seq 0(Z.to_nat rows*columns_nat))cells address)->
  byte_memory_equiv final(subgroup_output_memory snapshot(view_allocation output_view)allocation
   (warp_fold_log_cells payload(warp_row_write_log state)(allocation_cells allocation)))).
 { intros state Cells.
   eapply byte_memory_equiv_trans;[exact Source|].
   apply subgroup_output_memory_complete;intros address.
   rewrite Cells;symmetry.
   rewrite Z2Nat.inj_mul by lia;fold columns_nat;reflexivity. }
 split.
 - destruct Exists as[actions[state[RunPhysical[Finished Cells]]]].
   exists actions,state;split;[exact RunPhysical|split;[exact Finished|apply Observe;exact Cells]].
 - intros actions state RunPhysical Maximal.
   destruct(Every actions state RunPhysical Maximal)as[Finished Cells].
   split;[exact Finished|apply Observe;exact Cells].
Qed.
End Kernel.
