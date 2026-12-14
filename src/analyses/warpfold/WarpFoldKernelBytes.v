(** The complete kernel: the original source's final caller bytes equal the
    bytes of every finite maximal execution of the full-warp machine. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory
 I32Subgroup OrderedSubgroup OrderedWarpFold.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures SubgroupSourceKernel I32SubgroupMemory
 SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions SubgroupSourceEvents.
From Kcert.Analyses.warpfold Require Import WarpFoldExecution WarpFoldLaunch WarpFoldTree WarpFoldValues WarpFoldComponent
 WarpFoldBindings WarpFoldSyntax WarpFoldFold WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldEvent WarpFoldSourceEvents
 WarpFoldWrites WarpFoldKernel WarpFoldKernelWrites.
Import ListNotations.
Open Scope Z_scope.

Lemma wf_reference_cells_ext:forall first second outputs cells address,
 (forall output,In output outputs->first output=second output)->
 warp_fold_reference_cells first outputs cells address=warp_fold_reference_cells second outputs cells address.
Proof.
 intros first second outputs;induction outputs as[|output rest IH];intros cells address Same;[reflexivity|].
 cbn[warp_fold_reference_cells];rewrite(Same output(or_introl eq_refl)).
 apply warp_fold_write_cells_equiv;intros;apply IH;intros;apply Same;right;assumption.
Qed.
Lemma wf_event_bounds:forall events rows cols,
 0<=rows->0<=cols->
 map(fun event=>(wf_event_row event,wf_event_column event))events=
 flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat rows))->
 Forall(fun event=>0<=wf_event_row event<rows /\0<=wf_event_column event<cols)events.
Proof.
 intros events rows cols Rows Cols Coordinates;apply Forall_forall;intros event Member.
 assert(Pair:In(wf_event_row event,wf_event_column event)
  (flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
   (half_dot_iteration_indices 0(Z.to_nat rows)))).
 { rewrite <-Coordinates;apply in_map_iff;exists event;split;[reflexivity|exact Member]. }
 apply in_flat_map in Pair as[row[Row Columns]].
 apply in_map_iff in Columns as[column[Pair Column]].
 injection Pair as SameRow SameColumn.
 pose proof(half_dot_iteration_indices_bounds _ _ _ Row)as RowBounds.
 pose proof(half_dot_iteration_indices_bounds _ _ _ Column)as ColumnBounds.
 rewrite Z2Nat.id in RowBounds by exact Rows;rewrite Z2Nat.id in ColumnBounds by exact Cols;lia.
Qed.

Section Bytes.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable trees epilogue:list structured_instruction.
Variable roots:list nat.
Variable out_base:nat.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis facts:wf_source_facts syntax families shared size captures trees epilogue roots out_base.
Hypothesis kernel:wf_kernel_facts syntax families shared size captures out_base parameters out_position columns count.

(** The parent of an actual output extends the root environment. *)
Lemma wf_event_parent_root:forall root event,
 check_execution_context Index64 context=Returned tt->
 wf_event_capture syntax context root event->wf_event_exec syntax cfg context event->
 0<=wf_event_row event->0<=wf_event_column event<columns->
 forall id value,root id=Some value->
 wf_output_parent syntax columns context root(wf_event_output columns event)id=Some value.
Proof.
 intros root event Context Capture Execute Row Column id value Known.
 pose proof Capture as Captured;unfold wf_event_capture,wf_column_capture in Captured.
 destruct(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index(wf_event_row event))))as[entered| | | |]eqn:Entered;
  cbn[bind_execution]in Captured;try discriminate.
 destruct(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)as[rowenv| | | |]eqn:RowEnv;cbn[bind_execution]in Captured;try discriminate.
 pose proof Execute as Run;unfold wf_event_exec,wf_column_region in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wfs_column_pure _ _ _ _ _ _ _ _ _ facts)Run)
  as[remaining[parent[Parent _]]].
 unfold wf_output_parent,wf_event_output.
 rewrite Z2Nat.id by nia.
 replace((wf_event_row event*columns+wf_event_column event)/columns)with(wf_event_row event)
  by(apply Z.div_unique with(r:=wf_event_column event);lia).
 replace((wf_event_row event*columns+wf_event_column event)mod columns)with(wf_event_column event)
  by(apply Z.mod_unique with(q:=wf_event_row event);lia).
 unfold wf_column_capture;rewrite Entered;cbn[bind_execution];rewrite RowEnv;cbn[bind_execution];rewrite Captured;cbn[bind_execution].
 rewrite Parent.
 eapply pure_prefix_preserves_existing;[exact Parent|].
 eapply bind_fresh_preserves_known;[exact Captured|].
 eapply pure_prefix_preserves_existing;[exact RowEnv|].
 eapply bind_fresh_preserves_known;[exact Entered|exact Known].
Qed.
End Bytes.

Section Main.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable trees epilogue:list structured_instruction.
Variable roots:list nat.
Variable out_base:nat.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis facts:wf_source_facts syntax families shared size captures trees epilogue roots out_base.
Hypothesis kernel:wf_kernel_facts syntax families shared size captures out_base parameters out_position columns count.

Lemma wf_update_length:forall snapshot parent lane index words,List.length words=families->
 List.length(wf_update syntax families shared size captures cfg context snapshot parent lane index words)=families.
Proof.
 intros snapshot parent lane index words Length;unfold wf_update,wf_lane_eval.
 destruct(bind_runtime_values _ _ _)as[environment| | | |];cbn[bind_execution];try exact Length.
 destruct(eval_region_in_context _ _ _ _ _ _ _ _ _)as[[values memory]| | | |]eqn:Run;try exact Length.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run)as Typed.
 rewrite warp_fold_encodes_length,(warp_fold_arguments_length _ _ _ Typed);apply repeat_length.
Qed.
Lemma wf_seed_words_length:forall environment,List.length(wf_seed_words syntax families environment)=families.
Proof. intros;unfold wf_seed_words;rewrite warp_fold_encodes_length,length_map,length_seq;reflexivity. Qed.

Theorem wf_kernel_launch_bytes:forall env schema values entries output_view rows fuel returned final warps grid,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 env(wf_rows syntax)=Some(ScalarBinding(Bits Index rows))->0<=rows->rows*columns<2147483648->
 (0<warps)%nat->(Z.to_nat(rows*columns)<=warps*grid)%nat->
 eval_region_in_context fuel Index64 cfg context ReturnExit[](wf_kernel syntax)env(listed_memory entries)=Returned(returned,final)->
 returned=[] /\exists root allocation,
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root /\
 listed_memory entries(view_allocation output_view)=Some allocation /\
 let active:=Z.to_nat(rows*columns)in
 let updates:=wf_machine_updates syntax families shared size captures columns cfg context(listed_memory entries)root in
 let initial:=warp_fold_launch_initial(wf_machine_indices count)(wf_machine_seeds syntax families root)in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_log_cells(wf_machine_payload syntax epilogue roots columns cfg context root)(warp_fold_write_log state)
   (allocation_cells allocation))in
 (exists actions state,warp_fold_physical_run families warp_fold_add updates active warps grid actions initial=Some state /\
  warp_fold_launch_finished active state /\byte_memory_equiv final(observe state)) /\
 (forall actions state,warp_fold_physical_run families warp_fold_add updates active warps grid actions initial=Some state->
  (forall action next,warp_fold_physical_step families warp_fold_add updates active warps grid action state<>Some next)->
  warp_fold_launch_finished active state /\byte_memory_equiv final(observe state)).
Proof.
 intros env schema values entries output_view rows fuel returned final warps grid Contract Noalias Parameters Output Context
 Rows RowsNonnegative Area Warps Geometry Run.
 pose proof(wfk_root_constants _ _ _ _ _ _ _ _ _ _ kernel)as RootConstants.
 unfold wf_kernel in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wf_constant_pure _ RootConstants)Run)as[remaining[root[Root Tail]]].
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root syntax)->
  root id=Some(ScalarBinding(make_bits Index64 Index value))).
 { intros;eapply wf_root_literal;eassumption. }
 pose proof(wfk_columns_range _ _ _ _ _ _ _ _ _ _ kernel)as ColumnsRange.
 assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value).
 { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   change(scalar_modulus Index64 Index)with 18446744073709551616;lia. }
 assert(Zero:root(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))).
 { rewrite(Literal _ _(wfk_zero _ _ _ _ _ _ _ _ _ _ kernel));reflexivity. }
 assert(One:root(wf_one syntax)=Some(ScalarBinding(Bits Index 1))).
 { rewrite(Literal _ _(wfk_one _ _ _ _ _ _ _ _ _ _ kernel));reflexivity. }
 assert(Columns:root(wf_columns syntax)=Some(ScalarBinding(Bits Index columns))).
 { rewrite(Literal _ _(wfk_columns _ _ _ _ _ _ _ _ _ _ kernel)),Small by lia;reflexivity. }
 assert(RootRows:root(wf_rows syntax)=Some(ScalarBinding(Bits Index rows))).
 { eapply pure_prefix_preserves_existing;[exact Root|exact Rows]. }
 assert(RowsRange:0<=rows<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;nia).
 assert(ColumnsHalf:0<=columns<scalar_half Index64 Index)
  by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 destruct(wf_kernel_tail_events syntax cfg context root remaining(listed_memory entries)returned final rows columns Context
  (wfk_row_pure _ _ _ _ _ _ _ _ _ _ kernel)Zero One RootRows RowsRange Columns ColumnsHalf Tail)
  as[Returned[events[Chain[Captures Coordinates]]]].
 pose proof(wf_event_bounds _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Bounds.
 pose proof(wf_coordinates_complete _ _ _ RowsNonnegative(ltac:(lia):0<=columns)Coordinates)as Coverage.
 destruct(wf_event_writes syntax families shared size captures trees epilogue roots out_base parameters out_position columns count cfg context
  facts kernel env root(listed_memory entries)schema values entries output_view rows events(listed_memory entries)final
  Contract Noalias Parameters Output Context Root Chain Captures Bounds Area ltac:(intros id Different;reflexivity))as[Writes _].
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output)as[Global[Admit[allocation[Present Live]]]].
 assert(Source:byte_memory_equiv final(subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (warp_fold_reference_cells(wf_source_payload syntax families shared size captures epilogue roots columns count cfg context
   (listed_memory entries)root)(seq 0(Z.to_nat(rows*columns)))(allocation_cells allocation)))).
 { eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply wf_payload_length].
   rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl. }
 split;[exact Returned|exists root,allocation;split;[exact Root|split;[exact Present|]]].
 cbv zeta.
 set(updates:=wf_machine_updates syntax families shared size captures columns cfg context(listed_memory entries)root).
 set(payload:=wf_machine_payload syntax epilogue roots columns cfg context root).
 (* The machine's payload of every active output is the source's. *)
 assert(SeedRoot:forall output,(output<Z.to_nat(rows*columns))%nat->
  wf_seed_words syntax families(wf_output_parent syntax columns context root output)=wf_seed_words syntax families root).
 { intros output Active.
   assert(Member:In output(map(wf_event_output columns)events))by(rewrite Coverage;apply in_seq;rewrite Z2Nat.inj_mul in Active by lia;lia).
   apply in_map_iff in Member as[event[Same Inside]];subst output.
   rewrite Forall_forall in Captures,Bounds;destruct(Bounds event Inside)as[RowBound ColumnBound].
   assert(Execute:wf_event_exec syntax cfg context event).
   { clear-Chain Inside;induction Chain;[contradiction|destruct Inside as[->|Inside];[exact H|apply IHChain;exact Inside]]. }
   unfold wf_seed_words;f_equal;apply map_ext_in;intros family Family;apply in_seq in Family.
   pose proof(wfk_seed_roots _ _ _ _ _ _ _ _ _ _ kernel family ltac:(lia))as SeedMember.
   pose proof(wf_pure_bound _ _ cfg _ _ _(listed_memory entries)Context(wf_constant_pure _ RootConstants)(wf_constant_readonly _ RootConstants)
    Root _ SeedMember)as SeedBound.
   destruct(root(nth(wf_lanes*family)(wf_initial syntax)0%nat))as[value|]eqn:Value;[|contradiction].
   rewrite(wf_event_parent_root syntax families shared size captures trees epilogue roots out_base columns cfg context facts root event
    Context(Captures event Inside)Execute(proj1 RowBound)ColumnBound _ _ Value);reflexivity. }
 set(indices:=wf_machine_indices count).
 set(seeds:=wf_machine_seeds syntax families root).
 assert(PayloadSame:forall output,In output(seq 0(Z.to_nat(rows*columns)))->
  warp_fold_source_payload families warp_fold_add updates indices seeds payload output=
  wf_source_payload syntax families shared size captures epilogue roots columns count cfg context(listed_memory entries)root output).
 { intros output Member;apply in_seq in Member.
   unfold warp_fold_source_payload,wf_source_payload,wf_event_payload,payload,wf_machine_payload.
   f_equal.
   rewrite warp_fold_roots_source_trees;unfold wf_root_words;apply map_ext;intros family.
   unfold wf_partials;rewrite(SeedRoot output ltac:(lia));reflexivity. }
 assert(UpdatesLength:forall output lane index words,List.length words=families->
  List.length(updates output lane index words)=families).
 { intros;unfold updates,wf_machine_updates;apply wf_update_length;assumption. }
 assert(SeedsLength:List.length seeds=families)by apply wf_seed_words_length.
 assert(PayloadLength:forall output,List.length(warp_fold_source_payload families warp_fold_add updates indices seeds payload output)=4%nat).
 { intros;unfold warp_fold_source_payload,payload,wf_machine_payload;apply wf_payload_length. }
 destruct(warp_fold_physical_bytes families warp_fold_add updates indices seeds(Z.to_nat(rows*columns))
  (wff_families _ _ _ _ _(wfs_fold _ _ _ _ _ _ _ _ _ facts))SeedsLength UpdatesLength warps grid Warps Geometry payload PayloadLength)
  as[Exists Every].
 assert(Observe:forall state,(forall cells address,
   warp_fold_log_cells payload(warp_fold_write_log state)cells address=
   warp_fold_reference_cells(warp_fold_source_payload families warp_fold_add updates indices seeds payload)
    (seq 0(Z.to_nat(rows*columns)))cells address)->
  byte_memory_equiv final(subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
   (warp_fold_log_cells payload(warp_fold_write_log state)(allocation_cells allocation)))).
 { intros state Cells.
   eapply byte_memory_equiv_trans;[exact Source|].
   apply subgroup_output_memory_complete;intros address.
   rewrite Cells;symmetry;apply wf_reference_cells_ext;exact PayloadSame. }
 split.
 - destruct Exists as[actions[state[RunPhysical[Finished Cells]]]].
   exists actions,state;split;[exact RunPhysical|split;[exact Finished|apply Observe;exact Cells]].
 - intros actions state RunPhysical Maximal.
   destruct(Every actions state RunPhysical Maximal)as[Finished Cells].
   split;[exact Finished|apply Observe;exact Cells].
Qed.
End Main.
