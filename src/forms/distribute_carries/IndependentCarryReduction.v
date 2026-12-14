(** The original reduction and FP16 truncation are copied exactly. A sparse
    entry relation needs only the names this actual prefix uses; obsolete
    full-tile results and tail temporaries need not exist in the worker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport GlobalMemoryContext.
From Kcert.Forms.distribute_carries Require Import ActualCarryTailProjection.
From Kcert.Analyses.execution Require Import StructuredEquality.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Record independent_reduction:={
 independent_reduction_prefix:list structured_instruction;
 independent_reduction_view:nat;
 independent_reduction_value:nat;
 independent_reduction_indices:list nat
}.
Definition independent_reduction_source data:=fold_right RegionDo
 (RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
   (RegionEnd YieldExit[]))(independent_reduction_prefix data).
Definition independent_reduction_fragment data:=fold_right RegionDo
 (RegionEnd YieldExit[independent_reduction_value data])(independent_reduction_prefix data).
Fixpoint describe_independent_reduction source:option independent_reduction:=match source with
 |RegionDo(StoreInstruction view value indices)(RegionEnd YieldExit[])=>Some{|
   independent_reduction_prefix:=[];independent_reduction_view:=view;
   independent_reduction_value:=value;independent_reduction_indices:=indices|}
 |RegionDo instruction following=>if pure_prefix_instruction instruction then
   match describe_independent_reduction following with
   |Some data=>Some{|independent_reduction_prefix:=instruction::independent_reduction_prefix data;
     independent_reduction_view:=independent_reduction_view data;independent_reduction_value:=independent_reduction_value data;
     independent_reduction_indices:=independent_reduction_indices data|}
   |None=>None end else None
 |_=>None end.
Record checked_independent_reduction bound source data:={
 independent_reduction_syntax:source=independent_reduction_source data;
 independent_reduction_pure:forallb pure_prefix_instruction(independent_reduction_prefix data)=true;
 independent_reduction_transport:checked_scoped_readonly_transport bound[]
   (inferred_scoped_support(independent_reduction_fragment data))(fun id=>id)
   (independent_reduction_fragment data)(independent_reduction_fragment data)
}.
Definition certify_independent_reduction bound source data:option(checked_independent_reduction bound source data).
Proof.
 destruct(structured_region_eq_dec source(independent_reduction_source data))as[Syntax|Different];[|exact None].
 destruct(forallb pure_prefix_instruction(independent_reduction_prefix data))eqn:Pure;[|exact None].
 destruct(certify_scoped_readonly_transport bound[](inferred_scoped_support(independent_reduction_fragment data))(fun id=>id)
   (independent_reduction_fragment data)(independent_reduction_fragment data))as[Transport|];[|exact None].
 exact(Some{|independent_reduction_syntax:=Syntax;independent_reduction_pure:=Pure;independent_reduction_transport:=Transport|}).
Defined.
Definition prepare_independent_reduction bound source:
 option{data:independent_reduction&checked_independent_reduction bound source data}.
Proof.
 destruct(describe_independent_reduction source)as[data|];[|exact None].
 destruct(certify_independent_reduction bound source data)as[checked|];[|exact None].
 exact(Some(existT _ data checked)).
Defined.

Theorem actual_independent_reduction_bits:forall bound source data(checked:checked_independent_reduction bound source data)
 source_fuel worker_fuel iw cfg source_context worker_context source_environment worker_environment source_memory worker_memory
 source_remaining worker_remaining source_after worker_after source_final worker_final source_bits worker_bits,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 memory_global_domains source_memory->
 scoped_renamed_environment(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(fun id=>id)
   source_environment worker_environment->
 (0<source_remaining)%nat->(0<worker_remaining)%nat->
 eval_instruction_prefix source_fuel iw cfg source_context(independent_reduction_prefix data)source_environment source_memory=
   Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context(independent_reduction_prefix data)worker_environment worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 source_after(independent_reduction_value data)=Some(FloatingBinding(FloatBits owned_output_format source_bits))->
 worker_after(independent_reduction_value data)=Some(FloatingBinding(FloatBits owned_output_format worker_bits))->
 runtime_binding_check iw(FloatingType owned_output_format)(FloatingBinding(FloatBits owned_output_format source_bits))=true->
 runtime_binding_check iw(FloatingType owned_output_format)(FloatingBinding(FloatBits owned_output_format worker_bits))=true->
 source_bits=worker_bits.
Proof.
 intros bound source data checked source_fuel worker_fuel iw cfg source_context worker_context source_environment worker_environment
 source_memory worker_memory source_remaining worker_remaining source_after worker_after source_final worker_final source_bits worker_bits
 SourceContext WorkerContext Global Entry SourcePositive WorkerPositive Source Worker SourceValue WorkerValue SourceType WorkerType.
 assert(SourceRun:eval_region_in_context source_fuel iw cfg source_context YieldExit[FloatingType owned_output_format]
   (independent_reduction_fragment data)source_environment source_memory=
   Returned([FloatingBinding(FloatBits owned_output_format source_bits)],source_final)).
 { eapply actual_prefix_with_typed_yield;[exact SourceContext|exact SourcePositive|exact Source| |].
   - cbn[lookup_bindings];rewrite SourceValue;reflexivity.
   - cbn[runtime_arguments_check];rewrite SourceType;reflexivity. }
 assert(WorkerRun:eval_region_in_context worker_fuel iw cfg worker_context YieldExit[FloatingType owned_output_format]
   (independent_reduction_fragment data)worker_environment worker_memory=
   Returned([FloatingBinding(FloatBits owned_output_format worker_bits)],worker_final)).
 { eapply actual_prefix_with_typed_yield;[exact WorkerContext|exact WorkerPositive|exact Worker| |].
   - cbn[lookup_bindings];rewrite WorkerValue;reflexivity.
   - cbn[runtime_arguments_check];rewrite WorkerType;reflexivity. }
 destruct(checked_scoped_readonly_completed_results bound[](inferred_scoped_support(independent_reduction_fragment data))(fun id=>id)
   (independent_reduction_fragment data)(independent_reduction_fragment data)(independent_reduction_transport _ _ _ checked)
   source_fuel worker_fuel iw cfg source_context worker_context YieldExit[FloatingType owned_output_format]source_environment worker_environment
   source_memory worker_memory[FloatingBinding(FloatBits owned_output_format source_bits)]source_final
   [FloatingBinding(FloatBits owned_output_format worker_bits)]worker_final SourceContext WorkerContext Global Entry
   ltac:(intros id binding view Inside;contradiction)SourceRun WorkerRun)as[Equal Rest].
 injection Equal;auto.
Qed.

End OutputProfile.
