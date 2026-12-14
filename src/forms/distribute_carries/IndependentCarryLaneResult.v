(** One complete flat worker returns the exact source lane after the full
    tiles and static tail. Both comparisons invoke the checked component
    proofs with the actual loop executions. No floating reduction is reordered. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry PrefixedCarryComponent IndependentCarryProjection.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryStep IndependentCarryFullPrefix IndependentCarryTailStep.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section CompleteLane.
Variable bound:nat.
Variable views:list nat.
Variable full_source tail_source worker:structured_region.
Variable lane full_induction full_argument:nat.
Variable roles:independent_worker_roles.
Variable full_proposal:independent_component_proposal.
Variable full_component:checked_independent_component bound views full_source lane full_induction full_argument worker roles full_proposal.
Variable source_facts worker_facts tail_facts:admission_facts.
Variable arguments full_ids:list nat.
Variable full_entry:checked_carry_entry(independent_component_support full_proposal)(independent_component_rename full_proposal)
 source_facts worker_facts(full_induction::arguments)
 [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
 (independent_step_prefix full_proposal)(carry_step_worker_address(independent_component_program full_proposal))
 (independent_step_computed full_induction full_argument roles full_proposal).
Variable full_fuel tail_fuel worker_fuel:nat.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable source_context worker_context:thread_execution_context.
Variable source_base worker_base source_memory worker_memory:byte_memory.
Variable source_parent tail_parent worker_parent:runtime_environment.
Variable held:runtime_binding.
Variable full:Z.
Variable tail_count tail_induction:nat.
Variable initial full_values tail_values:list runtime_binding.
Variable lanes:nat.
Variable full_parents:independent_lane_parent_facts views lane full_induction full_argument roles full_proposal
 source_facts worker_facts arguments full_entry lanes iw cfg source_context worker_context source_base worker_base source_memory worker_memory
 source_parent worker_parent(Z.of_nat lanes).

Definition independent_actual_active_tail_entry:Prop:=
 (lane<tail_count)%nat->exists tail_argument tail_proposal
 (component:checked_independent_component bound views tail_source lane tail_induction tail_argument worker roles tail_proposal)
 (entry:checked_carry_entry(independent_component_support tail_proposal)(independent_component_rename tail_proposal)
   tail_facts worker_facts[][independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix tail_proposal)(carry_step_worker_address(independent_component_program tail_proposal))
   (independent_step_computed tail_induction tail_argument roles tail_proposal)),
 independent_static_tail_parent_facts views lane tail_induction tail_argument roles tail_proposal tail_facts worker_facts full_ids entry
   iw cfg source_context worker_context source_base worker_base source_memory worker_memory tail_parent worker_parent full_values full tail_count lanes.

Theorem completed_actual_independent_lane:forall source_loop_fuel worker_loop_fuel source_final tail_final worker_values worker_final,
 0<=full->(tail_count<lanes)%nat->32*(Z.of_nat lanes*full+Z.of_nat tail_count)<scalar_half iw Index->
 runtime_arguments_check iw(repeat(FloatingType Binary32)lanes)initial=true->
 runtime_arguments_check iw(repeat(FloatingType Binary32)lanes)full_values=true->
 runtime_arguments_check iw(repeat(FloatingType Binary32)tail_count)tail_values=true->
 independent_actual_active_tail_entry->
 run_runtime_for source_loop_fuel iw(repeat(FloatingType Binary32)lanes)
   (ordinary_terminal_loop_body full_fuel iw cfg source_context source_parent full_induction arguments(repeat(FloatingType Binary32)lanes)full_source)
   0 full 1 initial source_memory=Returned(full_values,source_final)->
 eval_region_in_context tail_fuel iw cfg source_context YieldExit(repeat(FloatingType Binary32)tail_count)
   tail_source tail_parent source_memory=Returned(tail_values,tail_final)->
 run_runtime_for worker_loop_fuel iw[FloatingType Binary32;ScalarType(Integer W1)]
   (ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
     [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker)
   (Z.of_nat lane)(Z.of_nat lanes*full+Z.of_nat tail_count)(Z.of_nat lanes)(singleton_carry_projection lane initial++[held])worker_memory=
   Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane(tail_values++skipn tail_count full_values)++[held]/\
 source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros source_loop_fuel worker_loop_fuel source_final tail_final worker_values worker_final Full Short Range
 InitialTypes FullTypes TailTypes TailEntry Source Tail Worker.
 destruct(completed_actual_independent_full_prefix bound views full_source worker lane full_induction full_argument roles full_proposal
   full_component source_facts worker_facts arguments full_entry lanes full_fuel worker_fuel iw cfg source_context worker_context
   source_base worker_base source_memory worker_memory source_parent worker_parent held(Z.of_nat lanes)full_parents
   source_loop_fuel worker_loop_fuel full(Z.of_nat tail_count)initial full_values source_final worker_values worker_final
   Full ltac:(lia)Range InitialTypes Source Worker)as[remaining[SourceMemory Suffix]].
 destruct(lt_dec lane tail_count)as[Active|Inactive].
 - destruct(TailEntry Active)as[tail_argument[tail_proposal[component[entry parents]]]].
   destruct(completed_actual_independent_active_tail bound views tail_source worker lane tail_induction tail_argument roles tail_proposal
     component tail_facts worker_facts full_ids entry tail_fuel worker_fuel iw cfg source_context worker_context source_base worker_base
     source_memory worker_memory tail_parent worker_parent full_values held full tail_count lanes parents remaining tail_values tail_final
     worker_values worker_final Tail Suffix)as[Values[Memory Written]];auto.
 - destruct(completed_actual_independent_inactive_tail worker lane roles worker_fuel iw cfg worker_context worker_memory worker_parent
     full_values held full tail_count lanes remaining tail_values worker_values worker_final ltac:(destruct full_parents;lia)
     Short FullTypes TailTypes Suffix)as[Values Memory];auto.
Qed.
End CompleteLane.

End OutputProfile.
