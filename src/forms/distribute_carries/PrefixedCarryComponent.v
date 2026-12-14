(** Couple the actual selected source component to a worker with a different
    address prefix and an unchanged bookkeeping carry. The public pass must
    derive the exposed entry and input-allocation relations from checked data. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution IndependentCarryProjection CompletedYieldProjection.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
Import ListNotations.

Record carry_component_program:={
 carry_step_before:list structured_instruction;
 carry_step_source_address:list structured_instruction;
 carry_step_source_rest:list structured_instruction;
 carry_step_after:list structured_instruction;
 carry_step_outputs:list nat;
 carry_step_source_result:nat;
 carry_step_worker_address:list structured_instruction;
 carry_step_worker_rest:list structured_instruction;
 carry_step_worker_result:nat;
 carry_step_worker_bookkeeping:nat
}.
Definition carry_step_source_fragment program:=fold_right RegionDo
 (RegionEnd YieldExit[carry_step_source_result program])(carry_step_source_rest program).
Definition carry_step_worker_fragment program:=fold_right RegionDo
 (RegionEnd YieldExit[carry_step_worker_result program])(carry_step_worker_rest program).
Definition carry_step_worker_body program:=fold_right RegionDo
 (fold_right RegionDo(RegionEnd YieldExit[carry_step_worker_result program;carry_step_worker_bookkeeping program])
   (carry_step_worker_rest program))(carry_step_worker_address program).
Record checked_prefixed_carry_component bound views support rename source lane program:={
 prefixed_carry_source:checked_carry_component source lane(carry_step_before program)
   (carry_step_source_address program++carry_step_source_rest program)(carry_step_after program)
   (carry_step_outputs program)(carry_step_source_result program);
 prefixed_carry_source_address_readonly:forallb readonly_instructionb(carry_step_source_address program)=true;
 prefixed_carry_worker_address_readonly:forallb readonly_instructionb(carry_step_worker_address program)=true;
 prefixed_carry_transport:checked_scoped_readonly_transport bound views support rename
   (carry_step_source_fragment program)(carry_step_worker_fragment program)
}.
Definition certify_prefixed_carry_component bound views support rename source lane program:
 option(checked_prefixed_carry_component bound views support rename source lane program).
Proof.
 destruct(certify_carry_component source lane(carry_step_before program)
   (carry_step_source_address program++carry_step_source_rest program)(carry_step_after program)
   (carry_step_outputs program)(carry_step_source_result program))as[Site|];[|exact None].
 destruct(forallb readonly_instructionb(carry_step_source_address program))eqn:SourceAddress;[|exact None].
 destruct(forallb readonly_instructionb(carry_step_worker_address program))eqn:WorkerAddress;[|exact None].
 destruct(certify_scoped_readonly_transport bound views support rename(carry_step_source_fragment program)
   (carry_step_worker_fragment program))as[Transport|];[|exact None].
 exact(Some{|prefixed_carry_source:=Site;prefixed_carry_source_address_readonly:=SourceAddress;
   prefixed_carry_worker_address_readonly:=WorkerAddress;prefixed_carry_transport:=Transport|}).
Defined.

Theorem actual_prefixed_carry_component_boundaries:forall bound views support rename source lane program
 (checked:checked_prefixed_carry_component bound views support rename source lane program)
 source_fuel worker_fuel iw cfg source_context worker_context count ty bookkeeping_type
 source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final held,
 (lane<count)%nat->check_execution_context iw source_context=Returned tt->
 check_execution_context iw worker_context=Returned tt->memory_global_domains source_memory->
 worker_environment(carry_step_worker_bookkeeping program)=Some held->
 eval_region_in_context source_fuel iw cfg source_context YieldExit(repeat ty count)source source_environment source_memory=
   Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg worker_context YieldExit[ty;bookkeeping_type]
   (carry_step_worker_body program)worker_environment worker_memory=Returned(worker_values,worker_final)->
 exists source_component_fuel source_component_environment source_rest_fuel source_rest_environment
   worker_rest_fuel worker_rest_environment,
 source_final=source_memory/\
 eval_instruction_prefix source_fuel iw cfg source_context(carry_step_before program)source_environment source_memory=
   Returned(source_component_fuel,(source_component_environment,source_memory))/\
 eval_instruction_prefix source_component_fuel iw cfg source_context(carry_step_source_address program)
   source_component_environment source_memory=Returned(source_rest_fuel,(source_rest_environment,source_memory))/\
 eval_instruction_prefix worker_fuel iw cfg worker_context(carry_step_worker_address program)worker_environment worker_memory=
   Returned(worker_rest_fuel,(worker_rest_environment,worker_memory))/\
 (scoped_renamed_environment(fun id=>In id support)rename source_rest_environment worker_rest_environment->
  fixed_views_memory_agree views source_rest_environment source_memory worker_memory->
  worker_values=singleton_carry_projection lane source_values++[held]/\worker_final=worker_memory).
Proof.
 intros bound views support rename source lane program checked source_fuel worker_fuel iw cfg source_context worker_context
 count ty bookkeeping_type source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final held
 Lane SourceContext WorkerContext Global Bookkeeping Source Worker.
 destruct(checked_carry_component_projection source lane(carry_step_before program)
   (carry_step_source_address program++carry_step_source_rest program)(carry_step_after program)
   (carry_step_outputs program)(carry_step_source_result program)(prefixed_carry_source _ _ _ _ _ _ _ checked)
   source_fuel iw cfg source_context count ty source_environment source_memory source_values source_final Lane Source)
   as[component_fuel[component_environment[after_fuel[after_environment[SourceMemory[Before[Component Selected]]]]]]].
 rewrite fold_right_app in Selected.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Selected)
   as[source_rest_fuel[source_rest_environment[source_address_memory[SourceAddress SourceRest]]]].
 assert(SourceAddressMemory:source_address_memory=source_memory).
 { eapply readonly_structured_prefix_memory;[exact(prefixed_carry_source_address_readonly _ _ _ _ _ _ _ checked)|exact SourceAddress]. }
 subst source_address_memory.
 unfold carry_step_worker_body in Worker.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Worker)
   as[worker_rest_fuel[worker_rest_environment[worker_address_memory[WorkerAddress WorkerRest]]]].
 assert(WorkerAddressMemory:worker_address_memory=worker_memory).
 { eapply readonly_structured_prefix_memory;[exact(prefixed_carry_worker_address_readonly _ _ _ _ _ _ _ checked)|exact WorkerAddress]. }
 subst worker_address_memory.
 assert(Kept:worker_rest_environment(carry_step_worker_bookkeeping program)=Some held).
 { eapply instruction_prefix_preserves_existing;[exact WorkerAddress|exact Bookkeeping]. }
 destruct(completed_bookkeeping_yield(carry_step_worker_rest program)worker_rest_fuel iw cfg worker_context ty bookkeeping_type
   (carry_step_worker_result program)(carry_step_worker_bookkeeping program)worker_rest_environment worker_memory worker_values worker_final
   held Kept WorkerRest)as[value[WorkerValues WorkerProjected]].
 exists component_fuel,component_environment,source_rest_fuel,source_rest_environment,worker_rest_fuel,worker_rest_environment.
 split;[exact SourceMemory|];split;[exact Before|];split;[exact SourceAddress|];split;[exact WorkerAddress|].
 intros Entry Allocations.
 destruct(checked_scoped_readonly_completed_results bound views support rename(carry_step_source_fragment program)
   (carry_step_worker_fragment program)(prefixed_carry_transport _ _ _ _ _ _ _ checked)
   source_rest_fuel worker_rest_fuel iw cfg source_context worker_context YieldExit[ty]
   source_rest_environment worker_rest_environment source_memory worker_memory(singleton_carry_projection lane source_values)
   source_memory[value]worker_final SourceContext WorkerContext Global Entry Allocations SourceRest WorkerProjected)
   as[Values[SourceFrame WorkerFrame]].
 split;[rewrite WorkerValues,<-Values;reflexivity|exact WorkerFrame].
Qed.
