(** Compare completed actual loops through their full-tile prefix. The only
    per-iteration comparison is the proved source-bound carry-step theorem. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR Structured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection PrefixedCarryComponent.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.affine Require Import AffineCarryRange.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryStep.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualIndependentLoops.
Variable bound:nat.
Variable views:list nat.
Variable source worker:structured_region.
Variable lane source_induction source_carry:nat.
Variable roles:independent_worker_roles.
Variable proposed:independent_component_proposal.
Variable component:checked_independent_component bound views source lane source_induction source_carry worker roles proposed.
Variable source_facts worker_facts:admission_facts.
Variable arguments:list nat.
Variable entry:checked_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
 source_facts worker_facts(source_induction::arguments)
 [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
 (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
 (independent_step_computed source_induction source_carry roles proposed).
Variable count source_fuel worker_fuel:nat.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable source_context worker_context:thread_execution_context.
Variable source_base worker_base source_memory worker_memory:byte_memory.
Variable source_parent worker_parent:runtime_environment.
Variable held:runtime_binding.
Variable width:Z.

Record independent_lane_parent_facts:Prop:={
 independent_parent_lane:(lane<count)%nat;
 independent_parent_argument:nth_error arguments lane=Some source_carry;
 independent_parent_lane32:0<=Z.of_nat lane<width;
 independent_parent_source_context:check_execution_context iw source_context=Returned tt;
 independent_parent_worker_context:check_execution_context iw worker_context=Returned tt;
 independent_parent_global:memory_global_domains source_memory;
 independent_parent_width:width*32<scalar_half iw Index;
 independent_parent_source_model:admission_environment_models iw cfg(execution_access_context source_context)source_base source_facts source_parent;
 independent_parent_worker_model:admission_environment_models iw cfg(execution_access_context worker_context)worker_base worker_facts worker_parent;
 independent_parent_shared:environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _ entry)source_parent worker_parent;
 independent_parent_view_frame:result_ids_disjointb views(source_induction::arguments++runtime_prefix_result_ids(independent_step_prefix proposed))=true;
 independent_parent_allocations:fixed_views_memory_agree views source_parent source_memory worker_memory;
 independent_parent_source_width:source_parent(independent_source_width proposed)=Some(ScalarBinding(Bits Index(width*32)));
 independent_parent_source_offset:source_parent(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)));
 independent_parent_source_group:source_parent(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)));
 independent_parent_source_shift:source_parent(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)));
 independent_parent_worker_width:worker_parent(independent_worker_width roles)=Some(ScalarBinding(Bits Index width));
 independent_parent_worker_elements:worker_parent(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32));
 independent_parent_worker_group:worker_parent(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)));
 independent_parent_worker_shift:worker_parent(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))
}.
Definition independent_source_loop_body:=ordinary_terminal_loop_body source_fuel iw cfg source_context source_parent
 source_induction arguments(repeat(FloatingType Binary32)count)source.
Definition independent_worker_loop_body:=ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent
 (independent_worker_induction roles)[independent_worker_carry roles;independent_worker_bookkeeping roles]
 [FloatingType Binary32;ScalarType(Integer W1)]worker.
Definition independent_loop_projection values:=singleton_carry_projection lane values++[held].
Definition independent_loop_memories first second:=first=source_memory/\second=worker_memory.

Theorem actual_independent_loop_body_step:forall(facts:independent_lane_parent_facts)tile values source_next source_final worker_next worker_final,
 0<=tile->32*(width*tile+Z.of_nat lane)<scalar_half iw Index->
 runtime_arguments_check iw(repeat(FloatingType Binary32)count)values=true->
 independent_source_loop_body tile values source_memory=Returned(source_next,source_final)->
 independent_worker_loop_body(width*tile+Z.of_nat lane)(independent_loop_projection values)worker_memory=Returned(worker_next,worker_final)->
 worker_next=independent_loop_projection source_next/\source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros facts tile values source_next source_final worker_next worker_final Tile Address Types Source Worker.
 assert(SourceBits:make_bits iw Index tile=Bits Index tile).
 { unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   pose proof(index_half_modulus iw);pose proof(independent_parent_lane32 facts);nia. }
 assert(WorkerBits:make_bits iw Index(width*tile+Z.of_nat lane)=Bits Index(width*tile+Z.of_nat lane)).
 { unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   pose proof(index_half_modulus iw);pose proof(independent_parent_lane32 facts);nia. }
 unfold independent_source_loop_body,ordinary_terminal_loop_body in Source;rewrite SourceBits in Source.
 destruct(bind_runtime_values source_parent(source_induction::arguments)(ScalarBinding(Bits Index tile)::values))
   as[source_environment|reason| |reason|reason]eqn:SourceBind;cbn[bind_execution]in Source;try discriminate.
 unfold independent_worker_loop_body,ordinary_terminal_loop_body in Worker;rewrite WorkerBits in Worker.
 destruct(bind_runtime_values worker_parent
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (ScalarBinding(Bits Index(width*tile+Z.of_nat lane))::independent_loop_projection values))
   as[worker_environment|reason| |reason|reason]eqn:WorkerBind;cbn[bind_execution]in Worker;try discriminate.
 eapply(actual_independent_carry_step _ _ _ _ _ _ _ _ _ component _ _ _ entry);
   [exact(independent_parent_lane facts)|exact(independent_parent_argument facts)|exact Types|
    exact(independent_parent_source_context facts)|exact(independent_parent_worker_context facts)|
    exact(independent_parent_global facts)|exact Tile|exact(independent_parent_lane32 facts)|
    exact(independent_parent_width facts)|exact Address|exact(independent_parent_source_model facts)|
    exact(independent_parent_worker_model facts)|exact(independent_parent_shared facts)|exact(independent_parent_view_frame facts)|
    exact(independent_parent_allocations facts)|exact(independent_parent_source_width facts)|exact(independent_parent_source_offset facts)|
    exact(independent_parent_source_group facts)|exact(independent_parent_source_shift facts)|exact(independent_parent_worker_width facts)|exact(independent_parent_worker_elements facts)|
    exact(independent_parent_worker_group facts)|exact(independent_parent_worker_shift facts)|exact SourceBind|exact WorkerBind|exact Source|exact Worker].
Qed.

Theorem completed_actual_independent_full_prefix:forall(facts:independent_lane_parent_facts)source_loop_fuel worker_loop_fuel
 full tail values source_out source_final worker_out worker_final,
 0<=full->0<=tail<width->32*(width*full+tail)<scalar_half iw Index->
 runtime_arguments_check iw(repeat(FloatingType Binary32)count)values=true->
 run_runtime_for source_loop_fuel iw(repeat(FloatingType Binary32)count)independent_source_loop_body
   0 full 1 values source_memory=Returned(source_out,source_final)->
 run_runtime_for worker_loop_fuel iw[FloatingType Binary32;ScalarType(Integer W1)]independent_worker_loop_body
   (Z.of_nat lane)(width*full+tail)width(independent_loop_projection values)worker_memory=Returned(worker_out,worker_final)->
 exists remaining,
 source_final=source_memory/\
 run_runtime_for remaining iw[FloatingType Binary32;ScalarType(Integer W1)]independent_worker_loop_body
   (width*full+Z.of_nat lane)(width*full+tail)width(independent_loop_projection source_out)worker_memory=Returned(worker_out,worker_final).
Proof.
 intros facts source_loop_fuel worker_loop_fuel full tail values source_out source_final worker_out worker_final
 Full Tail Range Types Source Worker.
 assert(Body:forall tile carried first second source_next first_next worker_next second_next,
   0<=tile<full->runtime_arguments_check iw(repeat(FloatingType Binary32)count)carried=true->
   independent_loop_memories first second->
   independent_source_loop_body tile carried first=Returned(source_next,first_next)->
   independent_worker_loop_body(width*tile+Z.of_nat lane)(independent_loop_projection carried)second=Returned(worker_next,second_next)->
   worker_next=independent_loop_projection source_next/\independent_loop_memories first_next second_next).
 { intros tile carried first second source_next first_next worker_next second_next Tile Checked[First Second]SourceStep WorkerStep.
   subst first second.
   eapply(actual_independent_loop_body_step facts tile carried source_next first_next worker_next second_next);
     [lia| |exact Checked|exact SourceStep|exact WorkerStep].
   pose proof(independent_parent_lane32 facts);nia. }
 replace(Z.of_nat lane)with(width*0+Z.of_nat lane)in Worker by ring.
 destruct(completed_affine_carry_prefix_in_range runtime_binding runtime_binding source_loop_fuel worker_loop_fuel iw
   (runtime_arguments_check iw(repeat(FloatingType Binary32)count))
   (runtime_arguments_check iw[FloatingType Binary32;ScalarType(Integer W1)])
   independent_loop_projection independent_source_loop_body independent_worker_loop_body independent_loop_memories
   width(Z.of_nat lane)tail 0 full ltac:(pose proof(independent_parent_lane32 facts);lia)(independent_parent_lane32 facts)Tail Body 0 values source_memory worker_memory
   source_out source_final worker_out worker_final ltac:(lia)Types ltac:(split;reflexivity)Source Worker)
   as[remaining[current[[SourceMemory WorkerMemory]Suffix]]].
 subst current;exists remaining;auto.
Qed.
End ActualIndependentLoops.

End OutputProfile.
