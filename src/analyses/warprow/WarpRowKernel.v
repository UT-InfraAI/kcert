(** The whole warp-row source kernel: every complete source execution writes
    every output's element payload, and every finite maximal execution of
    the segmented warp-row machine writes the same bytes. *)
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
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowExecution WarpRowLaunch WarpRowFold WarpRowIteration WarpRowFoldRun
 WarpRowTail WarpRowTailRun WarpRowEvent WarpRowFrame.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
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
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Notation lanes:=(warp_row_width levels).
Notation support:=(wr_support lanes syntax shared size).
Notation rename:=(wr_rename lanes syntax shared size).
Notation fold_views:=(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)).
Notation frame_support:=(wr_frame_support lanes syntax 2 shared size).
Notation lane_region:=(wr_lane_region lanes syntax 2 shared size).

Record wr_kernel_facts:Prop:={
 wrk_levels:(levels<=5)%nat;
 wrk_root_constants:forallb wf_constantb(wf_root syntax)=true;
 wrk_row_pure:forallb pure_prefix_instruction(wf_row_prefix syntax)=true;
 wrk_row_readonly:Forall readonly_instruction(wf_row_prefix syntax);
 wrk_zero:In(subgroup_source_constant(wf_zero syntax)Index 0)(wf_root syntax);
 wrk_one:In(subgroup_source_constant(wf_one syntax)Index 1)(wf_root syntax);
 wrk_columns:In(subgroup_source_constant(wf_columns syntax)Index columns)(wf_root syntax);
 wrk_columns_range:0<columns<2147483648;
 wrk_columns_whole:(Z.to_nat columns mod lanes=0)%nat;
 wrk_count:In(subgroup_source_constant(wf_count syntax)Index count)(wf_root syntax);
 wrk_count_range:0<=count<2147483648;
 wrk_out_base:exists operation,In(ScalarInstruction out_base operation[wf_row syntax;wf_columns syntax])(wf_row_prefix syntax) /\
  scalar_instruction operation=Binary Mul /\scalar_result operation=Index;
 wrk_capture_names:NoDup(map fst captures);
 wrk_capture_roots:forall capture,In capture captures->exists raw,
  In(subgroup_source_constant(fst capture)Index raw)(wf_root syntax) /\0<=raw<4611686018427387904;
 wrk_capture_lanes:forall lane id scale,(lane<lanes)%nat->In id(support lane)->In(rename lane id,scale)captures->exists raw0,
  In(subgroup_source_constant(rename lane id)Index raw0)(wf_root syntax) /\
  In(subgroup_source_constant id Index(raw0+scale*Z.of_nat lane))(wf_root syntax) /\0<=raw0<4611686018427387904;
 wrk_seed_roots:forall family,(family<2)%nat->In(nth(lanes*family)(wf_initial syntax)0%nat)(runtime_prefix_result_ids(wf_root syntax));
 wrk_view_parameter:subgroup_caller_fp32_viewb parameters(wf_view syntax)=true;
 wrk_view_position:match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view syntax)|None=>false end=true;
 wrk_inputs:subgroup_parameter_read_views_checkb parameters out_position fold_views=true;
 wrk_element_inputs:subgroup_parameter_read_views_checkb parameters out_position(readonly_prefix_views element)=true;
 wrk_views:forall id,In id fold_views->wf_scope syntax captures id /\id<>wf_induction syntax;
 wrk_frame:scoped_structured_region(fun id=>In id frame_support)(fun id=>id)lane_region lane_region;
 wrk_frame_column:~In(wf_column syntax)frame_support}.

Hypothesis facts:wr_source_facts levels syntax shared size captures max_nodes exponential terms sum_nodes max_root sum_root finish element out_base.
Hypothesis kernel:wr_kernel_facts.

Definition wr_source_payload snapshot root output:=
 wr_event_payload levels syntax shared size captures exponential max_root sum_root finish element cfg context snapshot root
  (wf_output_parent syntax columns context root output)count.
(** The machine instance read by the native renderer. *)
Definition wr_row_parent root(row:nat):=wf_output_parent syntax columns context root(row*Z.to_nat columns).
Definition wr_machine snapshot root:warp_row_kernel:={|
 warp_row_levels:=levels;warp_row_families:=2;
 warp_row_operation:=fun family=>if Nat.eqb family 0 then wr_max_word else wr_add_word;
 warp_row_indices:=seq 0(Z.to_nat count);
 warp_row_initial:=wr_seed_words lanes syntax 2 root;
 warp_row_update:=fun row lane index words=>
  wr_update lanes syntax 2 shared size captures cfg context snapshot(wr_row_parent root row)lane index words;
 warp_row_seed:=fun row family lane carries roots=>if Nat.eqb family 0 then nth 0 carries 0 else
  wr_term_word exponential(nth 0 roots 0)(nth 0 carries 0)(nth 1 carries 0);
 warp_row_finish:=fun row roots=>roots++wr_finish_words max_root sum_root finish context root roots|}.
Definition wr_machine_payload snapshot root output words:=
 wr_payload syntax max_root sum_root finish element cfg context snapshot(wf_output_parent syntax columns context root output)words.

Lemma wr_root_literal:forall env root id value,
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root->
 In(subgroup_source_constant id Index value)(wf_root syntax)->root id=Some(ScalarBinding(make_bits Index64 Index value)).
Proof.
 intros env root id value Context Root Member.
 exact(subgroup_source_literal_capture(wf_root syntax)cfg context env root(fun _=>None)id Index value Context
  (wf_constant_pure _(wrk_root_constants kernel))(wf_constant_readonly _(wrk_root_constants kernel))Root Member).
Qed.

Theorem wr_event_writes:forall env root snapshot schema values entries output_view rows events memory final,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root->
 wf_chain syntax cfg context memory events final->
 Forall(wf_event_capture syntax context root)events->
 Forall(fun event=>0<=wf_event_row event<rows /\0<=wf_event_column event<columns)events->
 rows*columns<2147483648->
 subgroup_unchanged_inputs(view_allocation output_view)memory snapshot->
 Forall(wf_event_write(view_allocation output_view)columns(wr_source_payload snapshot root))events /\
 subgroup_unchanged_inputs(view_allocation output_view)final snapshot.
Proof.
 intros env root snapshot schema values entries output_view rows events memory final Contract Noalias Parameters Output Context Root Chain.
 assert(RootParameters:parameter_environment parameters values root)
  by(eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Root|exact Parameters]).
 pose proof(wrk_root_constants kernel)as RootConstants.
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root syntax)->
  root id=Some(ScalarBinding(make_bits Index64 Index value)))by(intros;eapply wr_root_literal;eassumption).
 assert(RootBound:forall id,In id(runtime_prefix_result_ids(wf_root syntax))->root id<>None).
 { intros id Member;exact(wf_pure_bound _ _ cfg _ _ _ memory Context(wf_constant_pure _ RootConstants)
    (wf_constant_readonly _ RootConstants)Root id Member). }
 pose proof(wrk_columns_range kernel)as ColumnsRange.
 pose proof(wrk_count_range kernel)as CountRange.
 induction Chain as[memory|event following final Execute Chain IH];intros Captures Bounds Area Frame.
 - split;[constructor|exact Frame].
 - inversion Captures as[|? ? Capture TailCaptures];subst.
   inversion Bounds as[|? ? Bound TailBounds];subst;destruct Bound as[RowBound ColumnBound].
   unfold wf_event_capture,wf_column_capture in Capture.
   set(row:=wf_event_row event)in *.
   set(column:=wf_event_column event)in *.
   destruct(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index row)))as[entered| | | |]eqn:Entered;
    cbn[bind_execution]in Capture;try discriminate.
   destruct(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)as[rowenv| | | |]eqn:RowEnv;cbn[bind_execution]in Capture;try discriminate.
   pose proof Execute as Run;unfold wf_event_exec in Run.
   set(parent:=wf_event_env event)in *.
   assert(EnteredKept:forall id value,root id=Some value->entered id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(RowKept:forall id value,entered id=Some value->rowenv id=Some value)by(eapply pure_prefix_preserves_existing;exact RowEnv).
   assert(ColumnKept:forall id value,rowenv id=Some value->parent id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(Kept:forall id value,root id=Some value->parent id=Some value)
    by(intros;apply ColumnKept,RowKept,EnteredKept;assumption).
   assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value).
   { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
     change(scalar_modulus Index64 Index)with 18446744073709551616;lia. }
   assert(Zero:parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))).
   { apply Kept;rewrite(Literal _ _(wrk_zero kernel));reflexivity. }
   assert(One:parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))).
   { apply Kept;rewrite(Literal _ _(wrk_one kernel));reflexivity. }
   assert(Count:parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))).
   { apply Kept;rewrite(Literal _ _(wrk_count kernel)),Small by lia;reflexivity. }
   assert(Columns:root(wf_columns syntax)=Some(ScalarBinding(Bits Index columns))).
   { rewrite(Literal _ _(wrk_columns kernel)),Small by lia;reflexivity. }
   assert(CaptureBound:forall capture,In capture captures->parent(fst capture)<>None).
   { intros capture Member;destruct(wrk_capture_roots kernel capture Member)as[raw[Constant Range]].
     rewrite(Kept _ _(Literal _ _ Constant));discriminate. }
   assert(CaptureLanes:forall lane id scale,(lane<lanes)%nat->In id(support lane)->
    In(rename lane id,scale)captures->parent id=wf_lane_parent captures parent lane(rename lane id)).
   { intros lane id scale Lane Member Captured.
     destruct(wrk_capture_lanes kernel lane id scale Lane Member Captured)as[raw0[First[Constant Range]]].
     rewrite(Kept _ _(Literal _ _ Constant)).
     unfold wf_lane_parent.
     assert(Found:find(fun capture=>Nat.eqb(fst capture)(rename lane id))captures=Some(rename lane id,scale)).
     { pose proof(wrk_capture_names kernel)as Names.
       clear-Names Captured;induction captures as[|[name other]rest IHcaptures];[contradiction|].
       cbn in Captured|-*;inversion Names as[|? ? Outside Distinct];subst.
       destruct Captured as[Same|Inside].
       - injection Same as <- <-;rewrite Nat.eqb_refl;reflexivity.
       - destruct(Nat.eqb name(rename lane id))eqn:Equal;[|apply IHcaptures;assumption].
         apply Nat.eqb_eq in Equal;subst name;exfalso;apply Outside;apply in_map_iff;exists(rename lane id,scale);auto. }
     rewrite Found,(Kept _ _(Literal _ _ First)),(Small raw0)by lia;reflexivity. }
   assert(ParentParameters:parameter_environment parameters values parent)
    by(eapply parameter_environment_preserved;[intros id value Known;apply Kept;exact Known|exact RootParameters]).
   assert(Views:prefix_load_allocations_agree(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)parent
    (wf_event_before event)snapshot).
   { eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|
     exact(wrk_inputs kernel)|exact Frame]. }
   assert(ElementViews:prefix_load_allocations_agree element parent(wf_event_before event)snapshot).
   { eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|
     exact(wrk_element_inputs kernel)|exact Frame]. }
   destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters(wrk_view_parameter kernel))
    as[actual[ParentView[Width[Offset Strides]]]].
   assert(SameOutput:actual=output_view).
   { pose proof(wrk_view_position kernel)as Position.
     destruct(nth_error parameters out_position)as[[id ty]|]eqn:At;[|discriminate].
     apply Nat.eqb_eq in Position;subst id.
     destruct(ParentParameters _ _ _ At)as[binding[Value Known]].
     rewrite ParentView in Known;injection Known as <-.
     unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
   subst actual.
   destruct(wrk_out_base kernel)as[operation[BaseMember[Opcode Result]]].
   destruct(subgroup_pure_prefix_facts(wf_row_prefix syntax)cfg context entered rowenv(wf_event_before event)Context
    (wrk_row_pure kernel)(wrk_row_readonly kernel)RowEnv)as[_ RowFacts].
   rewrite Forall_forall in RowFacts;pose proof(RowFacts _ BaseMember)as BaseFact.
   destruct BaseFact as[args[value[Args[Eval BaseBound]]]].
   assert(RowValue:entered(wf_row syntax)=Some(ScalarBinding(Bits Index row))).
   { rewrite(bind_fresh_lookup _ _ _ _ Entered),Small by nia;reflexivity. }
   cbn[lookup_scalars]in Args;rewrite(RowKept _ _ RowValue),(RowKept _ _(EnteredKept _ _ Columns))in Args;cbn[bind_execution]in Args;injection Args as <-.
   rewrite(wf_mul_value _ _ _ _ Opcode Result Eval)in BaseBound.
   assert(Base:parent out_base=Some(ScalarBinding(Bits Index(row*columns)))).
   { apply ColumnKept;rewrite BaseBound,Small by nia;reflexivity. }
   assert(ColumnValue:parent(wf_column syntax)=Some(ScalarBinding(Bits Index column))).
   { rewrite(bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
   destruct(wr_event_store_payload levels syntax shared size captures max_nodes exponential terms sum_nodes max_root sum_root finish element
    out_base cfg context snapshot facts root parent(wf_event_fuel event)(wf_event_before event)(wf_event_after event)count(row*columns)column
    output_view Context Zero One Count ltac:(change(scalar_half Index64 Index)with 9223372036854775808;lia)
    CaptureBound CaptureLanes(wrk_views kernel)Views ElementViews Kept RootBound ParentView Width Offset Strides Base ColumnValue
    ltac:(change(scalar_half Index64 Index)with 9223372036854775808;nia)Execute)
    as[allocation[Present Written]].
   assert(Write:wf_event_write(view_allocation output_view)columns(wr_source_payload snapshot root)event).
   { exists allocation;split;[exact Present|rewrite Written].
     unfold wf_event_output;fold row column.
     rewrite Z2Nat.id by nia.
     unfold wr_source_payload,wf_output_parent.
     rewrite Z2Nat.id by nia.
     replace((row*columns+column)/columns)with row by(apply Z.div_unique with(r:=column);lia).
     replace((row*columns+column)mod columns)with column by(apply Z.mod_unique with(q:=row);lia).
     unfold wf_column_capture;rewrite Entered;cbn[bind_execution];rewrite RowEnv;cbn[bind_execution];rewrite Capture;cbn[bind_execution].
     rewrite(wrs_column_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);cbn[eval_pure_prefix];reflexivity. }
   assert(NextFrame:subgroup_unchanged_inputs(view_allocation output_view)(wf_event_after event)snapshot).
   { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
   destruct(IH TailCaptures TailBounds Area NextFrame)as[Writes FinalFrame].
   split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

Lemma wr_node_value_ext:forall operation(first second:nat->Z),(forall lane,first lane=second lane)->
 forall level j,warp_row_node_value levels operation first level j=warp_row_node_value levels operation second level j.
Proof. intros operation first second Same level;induction level as[|level IH];intros j;cbn;[apply Same|rewrite !IH;reflexivity]. Qed.
Lemma wr_fold_left_ext:forall(first second:list Z->nat->list Z)items start,
 (forall words index,first words index=second words index)->fold_left first items start=fold_left second items start.
Proof. intros first second items;induction items as[|item rest IH];intros start Same;cbn;[reflexivity|rewrite Same;apply IH;exact Same]. Qed.
Lemma wr_capture_off_column:forall root row first second env1 env2,
 wf_column_capture syntax context root row first=Returned env1->wf_column_capture syntax context root row second=Returned env2->
 forall id,id<>wf_column syntax->env1 id=env2 id.
Proof.
 intros root row first second env1 env2 First Second id Different;unfold wf_column_capture in First,Second.
 destruct(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index row)))as[entered| | | |];
  cbn[bind_execution]in First,Second;try discriminate.
 destruct(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)as[rowenv| | | |];cbn[bind_execution]in First,Second;try discriminate.
 unfold bind_fresh in First,Second;destruct(rowenv(wf_column syntax));[discriminate|].
 injection First as <-;injection Second as <-;rewrite(proj2(Nat.eqb_neq _ _)Different);reflexivity.
Qed.

Theorem wr_kernel_launch_bytes:forall env schema values entries output_view rows fuel returned final warps grid,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 env(wf_rows syntax)=Some(ScalarBinding(Bits Index rows))->0<=rows->rows*columns<2147483648->
 (0<warps)%nat->(Z.to_nat rows<=warp_row_groups warps levels*grid)%nat->
 eval_region_in_context fuel Index64 cfg context ReturnExit[](wf_kernel syntax)env(listed_memory entries)=Returned(returned,final)->
 returned=[] /\exists root allocation,
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root /\
 listed_memory entries(view_allocation output_view)=Some allocation /\
 let machine:=wr_machine(listed_memory entries)root in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_log_cells(wr_machine_payload(listed_memory entries)root)(warp_row_write_log state)(allocation_cells allocation))in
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
 pose proof(wrk_root_constants kernel)as RootConstants.
 unfold wf_kernel in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wf_constant_pure _ RootConstants)Run)as[remaining[root[Root Tail]]].
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root syntax)->
  root id=Some(ScalarBinding(make_bits Index64 Index value))).
 { intros;eapply wr_root_literal;eassumption. }
 pose proof(wrk_columns_range kernel)as ColumnsRange.
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value).
 { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   change(scalar_modulus Index64 Index)with 18446744073709551616;lia. }
 assert(Zero:root(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))).
 { rewrite(Literal _ _(wrk_zero kernel));reflexivity. }
 assert(One:root(wf_one syntax)=Some(ScalarBinding(Bits Index 1))).
 { rewrite(Literal _ _(wrk_one kernel));reflexivity. }
 assert(Columns:root(wf_columns syntax)=Some(ScalarBinding(Bits Index columns))).
 { rewrite(Literal _ _(wrk_columns kernel)),Small by lia;reflexivity. }
 assert(RootRows:root(wf_rows syntax)=Some(ScalarBinding(Bits Index rows))).
 { eapply pure_prefix_preserves_existing;[exact Root|exact Rows]. }
 assert(RowsRange:0<=rows<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;nia).
 assert(ColumnsHalf:0<=columns<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(wf_kernel_tail_events syntax cfg context root remaining(listed_memory entries)returned final rows columns Context
  (wrk_row_pure kernel)Zero One RootRows RowsRange Columns ColumnsHalf Tail)
  as[Returned[events[Chain[Captures Coordinates]]]].
 pose proof(wf_event_bounds _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Bounds.
 pose proof(wf_coordinates_complete _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Coverage.
 destruct(wr_event_writes env root(listed_memory entries)schema values entries output_view rows events(listed_memory entries)final
  Contract Noalias Parameters Output Context Root Chain Captures Bounds Area ltac:(intros id Different;reflexivity))as[Writes _].
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output)as[Global[Admit[allocation[Present Live]]]].
 assert(Source:byte_memory_equiv final(subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_reference_cells(wr_source_payload(listed_memory entries)root)(seq 0(Z.to_nat(rows*columns)))(allocation_cells allocation)))).
 { eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |
    intros;unfold wr_source_payload,wr_event_payload;apply wr_payload_length].
   rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl. }
 split;[exact Returned|exists root,allocation;split;[exact Root|split;[exact Present|]]].
 cbv zeta.
 set(snapshot:=listed_memory entries)in *.
 set(machine:=wr_machine snapshot root).
 set(payload:=wr_machine_payload snapshot root).
 set(columns_nat:=Z.to_nat columns).
 assert(ColumnsNat:(0<columns_nat)%nat)by(unfold columns_nat;lia).
 (* Every active output has an event; its parent is the event environment. *)
 assert(EventOf:forall output,(output<Z.to_nat rows*columns_nat)%nat->exists event,In event events /\
  wf_event_output columns event=output).
 { intros output Active;assert(Member:In output(map(wf_event_output columns)events))
    by(rewrite Coverage;apply in_seq;lia).
   apply in_map_iff in Member as[event[Same Inside]];exists event;split;[exact Inside|exact Same]. }
 assert(EventParent:forall event,In event events->
  wf_output_parent syntax columns context root(wf_event_output columns event)=wf_event_env event).
 { intros event Inside;rewrite Forall_forall in Captures,Bounds;pose proof(Captures event Inside)as Capture.
   destruct(Bounds event Inside)as[RowBound ColumnBound].
   unfold wf_output_parent,wf_event_output;rewrite Z2Nat.id by nia.
   replace((wf_event_row event*columns+wf_event_column event)/columns)with(wf_event_row event)
    by(apply Z.div_unique with(r:=wf_event_column event);lia).
   replace((wf_event_row event*columns+wf_event_column event)mod columns)with(wf_event_column event)
    by(apply Z.mod_unique with(q:=wf_event_row event);lia).
   unfold wf_event_capture in Capture;rewrite Capture;cbn[bind_execution].
   rewrite(wrs_column_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);reflexivity. }
 assert(RowOf:forall output,(output<Z.to_nat rows*columns_nat)%nat->exists event,In event events /\
  wf_event_output columns event=output /\Z.of_nat(output/columns_nat)=wf_event_row event /\
  Z.of_nat(output mod columns_nat)=wf_event_column event).
 { intros output Active;destruct(EventOf output Active)as[event[Inside Same]];exists event;split;[exact Inside|split;[exact Same|]].
   rewrite Forall_forall in Bounds;destruct(Bounds event Inside)as[RowBound ColumnBound].
   subst output.
   assert(Out:wf_event_output columns event=(Z.to_nat(wf_event_row event)*columns_nat+Z.to_nat(wf_event_column event))%nat)
    by(unfold wf_event_output,columns_nat;rewrite Z2Nat.inj_add,Z2Nat.inj_mul by nia;reflexivity).
   rewrite Out.
   assert(Div:((Z.to_nat(wf_event_row event)*columns_nat+Z.to_nat(wf_event_column event))/columns_nat=Z.to_nat(wf_event_row event))%nat)
    by(symmetry;apply Nat.div_unique with(r:=Z.to_nat(wf_event_column event));unfold columns_nat in *;nia).
   assert(Mod:((Z.to_nat(wf_event_row event)*columns_nat+Z.to_nat(wf_event_column event))mod columns_nat=Z.to_nat(wf_event_column event))%nat)
    by(symmetry;apply Nat.mod_unique with(q:=Z.to_nat(wf_event_row event));unfold columns_nat in *;nia).
   rewrite Div,Mod,!Z2Nat.id by lia;split;reflexivity. }
 (* The machine's lane folds are the source's lane folds of every output. *)
 assert(SeedRoot:forall event,In event events->
  wr_seed_words lanes syntax 2(wf_event_env event)=wr_seed_words lanes syntax 2 root).
 { intros event Inside;unfold wr_seed_words;f_equal;apply map_ext_in;intros family Family;apply in_seq in Family.
   pose proof(wrk_seed_roots kernel family ltac:(lia))as SeedMember.
   pose proof(wf_pure_bound _ _ cfg _ _ _ snapshot Context(wf_constant_pure _ RootConstants)(wf_constant_readonly _ RootConstants)
    Root _ SeedMember)as SeedBound.
   destruct(root(nth(lanes*family)(wf_initial syntax)0%nat))as[value|]eqn:Value;[|contradiction].
   rewrite Forall_forall in Captures;pose proof(Captures event Inside)as Capture;unfold wf_event_capture,wf_column_capture in Capture.
   destruct(bind_fresh root(wf_row syntax)_)as[entered| | | |]eqn:Entered;cbn[bind_execution]in Capture;try discriminate.
   destruct(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)as[rowenv| | | |]eqn:RowEnv;cbn[bind_execution]in Capture;
    try discriminate.
   rewrite(bind_fresh_preserves_known _ _ _ _ _ _ Capture(pure_prefix_preserves_existing _ _ _ _ _ RowEnv _ _
    (bind_fresh_preserves_known _ _ _ _ _ _ Entered Value)));reflexivity. }
 assert(Partials:forall output,(output<Z.to_nat rows*columns_nat)%nat->forall lane,
  warp_row_partial machine(output/columns_nat)lane=
  wr_partials levels syntax shared size captures cfg context snapshot(wf_output_parent syntax columns context root output)count lane).
 { intros output Active lane.
   destruct(RowOf output Active)as[event[Inside[Same[RowIs ColumnIs]]]].
   assert(RowActive:(output/columns_nat*columns_nat<Z.to_nat rows*columns_nat)%nat).
   { assert((output/columns_nat*columns_nat<=output)%nat)by(rewrite Nat.mul_comm;apply Nat.Div0.mul_div_le);lia. }
   destruct(RowOf((output/columns_nat*columns_nat)%nat)RowActive)as[first[FirstInside[FirstSame[FirstRow FirstColumn]]]].
   rewrite Nat.div_mul in FirstRow by lia.
   assert(RowParent:wr_row_parent root(output/columns_nat)=wf_event_env first).
   { unfold wr_row_parent;change(Z.to_nat columns)with columns_nat;rewrite <-FirstSame;apply EventParent;exact FirstInside. }
   unfold warp_row_partial,wr_partials,machine;cbn[warp_row_update warp_row_indices warp_row_initial wr_machine].
   rewrite RowParent,<-Same,(EventParent _ Inside),(SeedRoot _ Inside).
   apply wr_fold_left_ext;intros words index.
   apply(wr_update_frame lanes syntax 2 shared size captures cfg context snapshot(wrk_frame kernel)).
   intros id Member.
   rewrite Forall_forall in Captures.
   apply(wr_capture_off_column root(wf_event_row first)(wf_event_column first)(wf_event_column event));
    [exact(Captures _ FirstInside)|rewrite <-FirstRow,RowIs;exact(Captures _ Inside)|].
   intro Equal;subst id;exact(wrk_frame_column kernel Member). }
 assert(PayloadSame:forall output,In output(seq 0(Z.to_nat rows*columns_nat))->
  warp_row_source_payload machine columns_nat payload output=wr_source_payload snapshot root output).
 { intros output Member;apply in_seq in Member;cbn[Nat.add]in Member;destruct Member as[_ Active].
   unfold warp_row_source_payload,warp_row_source_words,payload,wr_machine_payload,wr_source_payload,wr_event_payload.
   f_equal;cbn[warp_row_finish machine wr_machine warp_row_families warp_row_expected_roots app].
   unfold wr_row_words,wr_max_word_of,wr_sum_word_of,wr_term_words.
   set(partial:=wr_partials levels syntax shared size captures cfg context snapshot(wf_output_parent syntax columns context root output)count).
   assert(Max:warp_row_root levels(warp_row_operation machine 0)
     (warp_row_leaves machine(output/columns_nat)0(warp_row_expected_roots machine(output/columns_nat)0))=
    warp_row_root levels wr_max_word(fun lane=>nth 0(partial lane)0)).
   { unfold warp_row_root;apply wr_node_value_ext;intros lane;unfold warp_row_leaves.
     rewrite(Partials output Active lane);unfold machine;cbn[warp_row_seed wr_machine Nat.eqb];reflexivity. }
   cbn[warp_row_expected_roots app]in Max|-*;change(warp_row_levels machine)with levels;rewrite Max;unfold wr_max_word_of.
   assert(Sum:warp_row_root levels(warp_row_operation machine 1)
     (warp_row_leaves machine(output/columns_nat)1[warp_row_root levels wr_max_word(fun lane=>nth 0(partial lane)0)])=
    warp_row_root levels wr_add_word(fun lane=>wr_term_word exponential(warp_row_root levels wr_max_word(fun lane=>nth 0(partial lane)0))
     (nth 0(partial lane)0)(nth 1(partial lane)0))).
   { unfold warp_row_root;apply wr_node_value_ext;intros lane;unfold warp_row_leaves.
     rewrite(Partials output Active lane);unfold machine;cbn[warp_row_seed wr_machine Nat.eqb];reflexivity. }
   rewrite Sum;reflexivity. }
 assert(PayloadLength:forall output,List.length(warp_row_source_payload machine columns_nat payload output)=4%nat).
 { intros;unfold warp_row_source_payload,payload,wr_machine_payload;apply wr_payload_length. }
 assert(MachineOk:warp_row_kernel_ok machine=true).
 { unfold warp_row_kernel_ok;cbn;rewrite(proj2(Nat.leb_le _ _)(wrk_levels kernel));reflexivity. }
 destruct(warp_row_physical_bytes machine columns_nat(Z.to_nat rows)MachineOk(wrk_columns_whole kernel)warps grid Warps Geometry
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
   rewrite Z2Nat.inj_mul by lia;fold columns_nat.
   apply wf_reference_cells_ext;intros output Inside;apply PayloadSame;exact Inside. }
 split.
 - destruct Exists as[actions[state[RunPhysical[Finished Cells]]]].
   exists actions,state;split;[exact RunPhysical|split;[exact Finished|apply Observe;exact Cells]].
 - intros actions state RunPhysical Maximal.
   destruct(Every actions state RunPhysical Maximal)as[Finished Cells].
   split;[exact Finished|apply Observe;exact Cells].
Qed.
End Kernel.
