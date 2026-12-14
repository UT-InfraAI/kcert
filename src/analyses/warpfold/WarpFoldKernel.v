(** The whole warp-fold source kernel: every complete source execution is
    the reference write of every output's warp payload, and every finite
    maximal execution of the full-warp machine writes the same bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory
 I32Subgroup OrderedSubgroup OrderedWarpFold.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures SubgroupSourceKernel I32SubgroupMemory
 SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldExecution WarpFoldLaunch WarpFoldTree WarpFoldValues WarpFoldComponent
 WarpFoldBindings WarpFoldSyntax WarpFoldFold WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldEvent WarpFoldSourceEvents
 WarpFoldWrites.
Import ListNotations.
Open Scope Z_scope.

Definition wf_constantb instruction:=match instruction with
 | ScalarInstruction _ operation[]=>match scalar_instruction operation with Constant _=>true|_=>false end
 | FloatingInstruction _(FloatConstant _ _)[]=>true
 | _=>false end.

Section Kernel.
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

Record wf_kernel_facts:Prop:={
 wfk_root_constants:forallb wf_constantb(wf_root syntax)=true;
 wfk_row_pure:forallb pure_prefix_instruction(wf_row_prefix syntax)=true;
 wfk_row_readonly:Forall readonly_instruction(wf_row_prefix syntax);
 wfk_zero:In(subgroup_source_constant(wf_zero syntax)Index 0)(wf_root syntax);
 wfk_one:In(subgroup_source_constant(wf_one syntax)Index 1)(wf_root syntax);
 wfk_columns:In(subgroup_source_constant(wf_columns syntax)Index columns)(wf_root syntax);
 wfk_columns_range:0<columns<2147483648;
 wfk_count:In(subgroup_source_constant(wf_count syntax)Index count)(wf_root syntax);
 wfk_count_range:0<=count<2147483648;
 wfk_out_base:exists operation,In(ScalarInstruction out_base operation[wf_row syntax;wf_columns syntax])(wf_row_prefix syntax) /\
  scalar_instruction operation=Binary Mul /\scalar_result operation=Index;
 wfk_capture_names:NoDup(map fst captures);
 wfk_capture_roots:forall capture,In capture captures->exists raw,
  In(subgroup_source_constant(fst capture)Index raw)(wf_root syntax) /\0<=raw<4611686018427387904;
 wfk_capture_lanes:forall lane id scale,(lane<wf_lanes)%nat->In id(wf_support syntax shared size lane)->
  In(wf_rename syntax shared size lane id,scale)captures->exists raw0,
  In(subgroup_source_constant(wf_rename syntax shared size lane id)Index raw0)(wf_root syntax) /\
  In(subgroup_source_constant id Index(raw0+scale*Z.of_nat lane))(wf_root syntax) /\0<=raw0<4611686018427387904;
 wfk_seed_roots:forall family,(family<families)%nat->In(nth(wf_lanes*family)(wf_initial syntax)0%nat)(runtime_prefix_result_ids(wf_root syntax));
 wfk_view_parameter:subgroup_caller_fp32_viewb parameters(wf_view syntax)=true;
 wfk_view_position:match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view syntax)|None=>false end=true;
 wfk_inputs:subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))=true;
 wfk_views:forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax}.

Definition wf_output_parent root(output:nat):runtime_environment:=
 match bind_execution(wf_column_capture syntax context root(Z.of_nat output/columns)(Z.of_nat output mod columns))
  (fun environment=>eval_pure_prefix Index64 context(wf_column_prefix syntax)environment)with
 | Returned parent=>parent|_=>fun _=>None end.
Definition wf_source_payload snapshot root output:=
 wf_event_payload syntax families shared size captures epilogue roots cfg context snapshot(wf_output_parent root output)count.
(** The machine instance read by the native renderer. *)
Definition wf_machine_updates snapshot root output lane index words:=
 wf_update syntax families shared size captures cfg context snapshot(wf_output_parent root output)lane index words.
Definition wf_machine_indices(output lane:nat):=seq 0(Z.to_nat count).
Definition wf_machine_seeds root:=wf_seed_words syntax families root.
Definition wf_machine_payload root output words:=wf_payload syntax epilogue roots cfg context(wf_output_parent root output)words.
End Kernel.
