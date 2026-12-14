(** Exact sparse renaming of a source fragment across launch contexts and an
    owned-memory extension. Structural checks retain its readonly input views;
    unrelated scratch and output allocations may differ. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
Import ListNotations.

Record checked_scoped_readonly_transport bound views support rename source worker:={
 scoped_readonly_source_bound:bounded_structured_regionb bound source=true;
 scoped_readonly_fixed_views:fixed_views_regionb views source=true;
 scoped_readonly_syntax:scoped_structured_region(fun id=>In id support)rename source worker;
 scoped_readonly_injection:scoped_injectiveb support rename=true
}.
Definition certify_scoped_readonly_transport bound views support rename source worker:
 option(checked_scoped_readonly_transport bound views support rename source worker).
Proof.
 destruct(bounded_structured_regionb bound source)eqn:Bound;[|exact None].
 destruct(fixed_views_regionb views source)eqn:Views;[|exact None].
 destruct(certify_scoped_structured_region support rename source worker)as[Syntax|];[|exact None].
 destruct(scoped_injectiveb support rename)eqn:Injection;[|exact None].
 exact(Some{|scoped_readonly_source_bound:=Bound;scoped_readonly_fixed_views:=Views;
   scoped_readonly_syntax:=Syntax;scoped_readonly_injection:=Injection|}).
Defined.
Theorem checked_scoped_readonly_completed_results:forall bound views support rename source worker
 (checked:checked_scoped_readonly_transport bound views support rename source worker)
 source_fuel worker_fuel iw cfg source_context worker_context expected types
 source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 memory_global_domains source_memory->
 scoped_renamed_environment(fun id=>In id support)rename source_environment worker_environment->
 fixed_views_memory_agree views source_environment source_memory worker_memory->
 eval_region_in_context source_fuel iw cfg source_context expected types source source_environment source_memory=
   Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg worker_context expected types worker worker_environment worker_memory=
   Returned(worker_values,worker_final)->
 worker_values=source_values/\source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros bound views support rename source worker checked source_fuel worker_fuel iw cfg source_context worker_context
 expected types source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final
 SourceContext WorkerContext Global Entry Allocations Source Worker.
 destruct checked as[Bound Fixed Syntax Injection].
 destruct(bounded_structured_region_correspondence_global source_fuel bound iw cfg source_context worker_context expected types
   source source_environment source_environment source_memory source_values source_final
   SourceContext WorkerContext Global(environments_agree_below_refl _ _)Bound Source)as[OtherContext GlobalFinal].
 destruct(checked_fixed_views_region_transport source_fuel views iw cfg worker_context expected types source source_environment
   source_memory worker_memory source_values source_final Fixed Allocations OtherContext)as[SourceMemory OtherMemory].
 destruct(scoped_completed_region_results source_fuel worker_fuel(fun id=>In id support)rename iw cfg worker_context expected types
   source worker source_environment worker_environment worker_memory source_values worker_memory worker_values worker_final
   WorkerContext(scoped_injectiveb_sound _ _ Injection)Entry Syntax OtherMemory Worker)as[Values WorkerMemory].
 auto.
Qed.
