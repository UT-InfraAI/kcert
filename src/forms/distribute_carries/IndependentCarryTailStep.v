(** Couple the optional last flat-worker update to an actual static source
    tail. The original full-result bindings supply the incoming carry. The
    source tile and carries are already bound and are never rebound. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR Structured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection CarryProjectionSlices ActualCarryTailProjection.
From Kcert.Analyses.affine Require Import AffineCarryTail.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry PrefixedCarryComponent.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryStep.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section StaticTail.
Variable bound:nat.
Variable views:list nat.
Variable source worker:structured_region.
Variable lane source_induction source_carry:nat.
Variable roles:independent_worker_roles.
Variable proposed:independent_component_proposal.
Variable component:checked_independent_component bound views source lane source_induction source_carry worker roles proposed.
Variable source_facts worker_facts:admission_facts.
Variable full_ids:list nat.
Variable entry:checked_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
 source_facts worker_facts[]
 [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
 (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
 (independent_step_computed source_induction source_carry roles proposed).
Variable source_fuel worker_fuel:nat.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable source_context worker_context:thread_execution_context.
Variable source_base worker_base source_memory worker_memory:byte_memory.
Variable source_parent worker_parent:runtime_environment.
Variable full_values:list runtime_binding.
Variable held:runtime_binding.
Variable full:Z.
Variable tail_count:nat.
Variable lanes:nat.

Record independent_static_tail_parent_facts:Prop:={
 independent_tail_active:(lane<tail_count)%nat;
 independent_tail_short:(tail_count<lanes)%nat;
 independent_tail_argument:nth_error full_ids lane=Some source_carry;
 independent_tail_types:runtime_arguments_check iw(repeat(FloatingType Binary32)lanes)full_values=true;
 independent_tail_incoming:lookup_bindings source_parent full_ids=Returned full_values;
 independent_tail_source_index:source_parent source_induction=Some(ScalarBinding(Bits Index full));
 independent_tail_full_nonnegative:0<=full;
 independent_tail_address:32*(Z.of_nat lanes*full+Z.of_nat tail_count)<scalar_half iw Index;
 independent_tail_source_context:check_execution_context iw source_context=Returned tt;
 independent_tail_worker_context:check_execution_context iw worker_context=Returned tt;
 independent_tail_global:memory_global_domains source_memory;
 independent_tail_width:Z.of_nat lanes*32<scalar_half iw Index;
 independent_tail_source_model:admission_environment_models iw cfg(execution_access_context source_context)source_base source_facts source_parent;
 independent_tail_worker_model:admission_environment_models iw cfg(execution_access_context worker_context)worker_base worker_facts worker_parent;
 independent_tail_shared:environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _ entry)source_parent worker_parent;
 independent_tail_view_frame:result_ids_disjointb views(runtime_prefix_result_ids(independent_step_prefix proposed))=true;
 independent_tail_allocations:fixed_views_memory_agree views source_parent source_memory worker_memory;
 independent_tail_source_width:source_parent(independent_source_width proposed)=Some(ScalarBinding(Bits Index(Z.of_nat lanes*32)));
 independent_tail_source_offset:source_parent(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)));
 independent_tail_source_group:source_parent(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)));
 independent_tail_source_shift:source_parent(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)));
 independent_tail_worker_width:worker_parent(independent_worker_width roles)=Some(ScalarBinding(Bits Index(Z.of_nat lanes)));
 independent_tail_worker_elements:worker_parent(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32));
 independent_tail_worker_group:worker_parent(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)));
 independent_tail_worker_shift:worker_parent(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))
}.

Theorem actual_independent_static_tail_update:forall(facts:independent_static_tail_parent_facts)
 tail_values source_final worker_values worker_final,
 eval_region_in_context source_fuel iw cfg source_context YieldExit(repeat(FloatingType Binary32)tail_count)
   source source_parent source_memory=Returned(tail_values,source_final)->
 ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
   [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker
   (Z.of_nat lanes*full+Z.of_nat lane)(singleton_carry_projection lane full_values++[held])worker_memory=Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane tail_values++[held]/\source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros facts tail_values source_final worker_values worker_final Source Worker.
 assert(LaneRange:0<=Z.of_nat lane<Z.of_nat lanes)by(pose proof(independent_tail_active facts);pose proof(independent_tail_short facts);lia).
 assert(Address:32*(Z.of_nat lanes*full+Z.of_nat lane)<scalar_half iw Index)
   by(pose proof(independent_tail_address facts);pose proof(independent_tail_active facts);nia).
 assert(WorkerBits:make_bits iw Index(Z.of_nat lanes*full+Z.of_nat lane)=Bits Index(Z.of_nat lanes*full+Z.of_nat lane)).
 { unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   pose proof(index_half_modulus iw);pose proof(independent_tail_full_nonnegative facts);nia. }
 unfold ordinary_terminal_loop_body in Worker;rewrite WorkerBits in Worker.
 rewrite <-(carry_projection_firstn_below runtime_binding lane tail_count full_values(independent_tail_active facts))in Worker.
 destruct(bind_runtime_values worker_parent
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (ScalarBinding(Bits Index(Z.of_nat lanes*full+Z.of_nat lane))::singleton_carry_projection lane(firstn tail_count full_values)++[held]))
   as[worker_environment|reason| |reason|reason]eqn:WorkerBind;cbn[bind_execution]in Worker;try discriminate.
 assert(Selected:nth_error(firstn tail_count full_ids)lane=Some source_carry).
 { rewrite carry_nth_error_firstn_below by exact(independent_tail_active facts);exact(independent_tail_argument facts). }
 assert(SourceCarry:source_parent source_carry=nth_error(firstn tail_count full_values)lane).
 { destruct(lookup_bindings_at_index _ _ _ _ _(independent_tail_incoming facts)(independent_tail_argument facts))as[value[Value Known]].
   rewrite carry_nth_error_firstn_below by exact(independent_tail_active facts);congruence. }
 eapply(actual_independent_carry_step_with_bindings bound views source lane source_induction source_carry worker roles proposed component
   source_facts worker_facts(firstn tail_count full_ids)[][]entry tail_count source_fuel worker_fuel iw cfg source_context worker_context
   source_base worker_base source_parent worker_parent(firstn tail_count full_values)held full(Z.of_nat lanes)source_parent worker_environment
   source_memory worker_memory tail_values source_final worker_values worker_final);
 [exact(independent_tail_active facts)|exact Selected| |exact(independent_tail_source_context facts)|exact(independent_tail_worker_context facts)|
  exact(independent_tail_global facts)|exact(independent_tail_full_nonnegative facts)|exact LaneRange|exact(independent_tail_width facts)|exact Address|
  exact(independent_tail_source_model facts)|exact(independent_tail_worker_model facts)|exact(independent_tail_shared facts)|exact(independent_tail_view_frame facts)|
  exact(independent_tail_allocations facts)|exact(independent_tail_source_width facts)|exact(independent_tail_source_offset facts)|
  exact(independent_tail_source_group facts)|exact(independent_tail_source_shift facts)|exact(independent_tail_worker_width facts)|exact(independent_tail_worker_elements facts)|
  exact(independent_tail_worker_group facts)|exact(independent_tail_worker_shift facts)|reflexivity|exact(independent_tail_source_index facts)|
  exact SourceCarry|exact WorkerBind|exact Source|exact Worker].
 eapply(uniform_runtime_firstn_typed tail_count lanes iw(FloatingType Binary32)full_values);
   [pose proof(independent_tail_short facts);lia|exact(independent_tail_types facts)].
Qed.

Theorem completed_actual_independent_active_tail:forall(facts:independent_static_tail_parent_facts)
 suffix_fuel tail_values source_final worker_values worker_final,
 eval_region_in_context source_fuel iw cfg source_context YieldExit(repeat(FloatingType Binary32)tail_count)
   source source_parent source_memory=Returned(tail_values,source_final)->
 run_runtime_for suffix_fuel iw[FloatingType Binary32;ScalarType(Integer W1)]
   (ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
     [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker)
   (Z.of_nat lanes*full+Z.of_nat lane)(Z.of_nat lanes*full+Z.of_nat tail_count)(Z.of_nat lanes)(singleton_carry_projection lane full_values++[held])worker_memory=
   Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane(tail_values++skipn tail_count full_values)++[held]/\
 source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros facts suffix_fuel tail_values source_final worker_values worker_final Source Worker.
 assert(Lane:0<=Z.of_nat lane<Z.of_nat lanes)by(pose proof(independent_tail_active facts);pose proof(independent_tail_short facts);lia).
 assert(Tail:0<=Z.of_nat tail_count<Z.of_nat lanes)by(pose proof(independent_tail_short facts);lia).
 pose proof(completed_affine_tail_suffix runtime_binding suffix_fuel iw
   (runtime_arguments_check iw[FloatingType Binary32;ScalarType(Integer W1)])
   (ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
     [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker)
   (Z.of_nat lanes)(Z.of_nat lane)(Z.of_nat tail_count)full(singleton_carry_projection lane full_values++[held])worker_memory
   worker_values worker_final ltac:(lia)Lane Tail Worker)as Step.
 assert(Active:(Z.of_nat lane<?Z.of_nat tail_count)=true)by(apply Z.ltb_lt;pose proof(independent_tail_active facts);lia).
 rewrite Active in Step;destruct Step as[Step Types].
 destruct(actual_independent_static_tail_update facts _ _ _ _ Source Step)as[Values[SourceMemory WorkerMemory]].
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Source)as TailTypes.
 pose proof(runtime_arguments_length _ _ _ TailTypes)as Count;rewrite repeat_length in Count.
 rewrite Count,actual_active_tail_projection by(pose proof(independent_tail_active facts);lia).
 auto.
Qed.

Theorem completed_actual_independent_inactive_tail:forall suffix_fuel tail_values worker_values worker_final,
 (tail_count<=lane<lanes)%nat->(tail_count<lanes)%nat->
 runtime_arguments_check iw(repeat(FloatingType Binary32)lanes)full_values=true->
 runtime_arguments_check iw(repeat(FloatingType Binary32)tail_count)tail_values=true->
 run_runtime_for suffix_fuel iw[FloatingType Binary32;ScalarType(Integer W1)]
   (ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
     [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker)
   (Z.of_nat lanes*full+Z.of_nat lane)(Z.of_nat lanes*full+Z.of_nat tail_count)(Z.of_nat lanes)(singleton_carry_projection lane full_values++[held])worker_memory=
   Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane(tail_values++skipn tail_count full_values)++[held]/\worker_final=worker_memory.
Proof.
 intros suffix_fuel tail_values worker_values worker_final Lane Short FullTypes TailTypes Worker.
 pose proof(completed_affine_tail_suffix runtime_binding suffix_fuel iw
   (runtime_arguments_check iw[FloatingType Binary32;ScalarType(Integer W1)])
   (ordinary_terminal_loop_body worker_fuel iw cfg worker_context worker_parent(independent_worker_induction roles)
     [independent_worker_carry roles;independent_worker_bookkeeping roles][FloatingType Binary32;ScalarType(Integer W1)]worker)
   (Z.of_nat lanes)(Z.of_nat lane)(Z.of_nat tail_count)full(singleton_carry_projection lane full_values++[held])worker_memory
   worker_values worker_final ltac:(lia)ltac:(lia)ltac:(lia)Worker)as Result.
 assert(Inactive:(Z.of_nat lane<?Z.of_nat tail_count)=false)by(apply Z.ltb_ge;lia).
 rewrite Inactive in Result;destruct Result as[Values Memory].
 pose proof(runtime_arguments_length _ _ _ FullTypes)as FullCount;rewrite repeat_length in FullCount.
 pose proof(runtime_arguments_length _ _ _ TailTypes)as TailCount;rewrite repeat_length in TailCount.
 rewrite TailCount,actual_inactive_tail_projection by lia;auto.
Qed.
End StaticTail.

End OutputProfile.
