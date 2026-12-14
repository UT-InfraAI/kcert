(** Couple one actual source iteration and one actual flat worker iteration.
    Entry agreement follows from checked finite facts, the real SCF bindings,
    and exact executed address arithmetic. Floating-point operations are
    compared structurally; no algebraic floating-point identity is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection CarryComponentExecution CarryEntryBindings AdmissionCarryEntry CheckedCarryEntry.
From Kcert.Analyses.affine Require Import AffineCarryCoordinates.
From Kcert.Forms.distribute_carries Require Import PrefixedCarryComponent.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_step_prefix proposed:=
 carry_step_before(independent_component_program proposed)++carry_step_source_address(independent_component_program proposed).
Definition independent_step_computed source_induction source_carry roles proposed:=
 [(source_carry,independent_worker_carry roles);(source_induction,independent_worker_tile roles);
  (independent_source_address proposed,independent_worker_address roles);
  (independent_source_group proposed,independent_worker_group roles);
  (independent_source_shift proposed,independent_worker_shift roles)].

Theorem actual_independent_carry_step_with_bindings:forall bound views source lane source_induction source_carry worker roles proposed
 (component:checked_independent_component bound views source lane source_induction source_carry worker roles proposed)
 source_facts worker_facts arguments source_bind_ids source_bind_values
 (entry:checked_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
   source_facts worker_facts source_bind_ids
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
   (independent_step_computed source_induction source_carry roles proposed))
 count source_fuel worker_fuel iw cfg source_context worker_context source_base worker_base
 source_parent worker_parent carried held tile width source_environment worker_environment source_memory worker_memory
 source_values source_final worker_values worker_final,
 (lane<count)%nat->nth_error arguments lane=Some source_carry->
 runtime_arguments_check iw(repeat(FloatingType Binary32)count)carried=true->
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 memory_global_domains source_memory->0<=tile->0<=Z.of_nat lane<width->
 width*32<scalar_half iw Index->32*(width*tile+Z.of_nat lane)<scalar_half iw Index->
 admission_environment_models iw cfg(execution_access_context source_context)source_base source_facts source_parent->
 admission_environment_models iw cfg(execution_access_context worker_context)worker_base worker_facts worker_parent->
 environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _ entry)source_parent worker_parent->
 result_ids_disjointb views(source_bind_ids++runtime_prefix_result_ids(independent_step_prefix proposed))=true->
 fixed_views_memory_agree views source_parent source_memory worker_memory->
 source_parent(independent_source_width proposed)=Some(ScalarBinding(Bits Index(width*32)))->
 source_parent(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)))->
 source_parent(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))->
 source_parent(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))->
 worker_parent(independent_worker_width roles)=Some(ScalarBinding(Bits Index width))->
 worker_parent(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32))->
 worker_parent(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))->
 worker_parent(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))->
 bind_runtime_values source_parent source_bind_ids source_bind_values=Returned source_environment->
 source_environment source_induction=Some(ScalarBinding(Bits Index tile))->
 source_environment source_carry=nth_error carried lane->
 bind_runtime_values worker_parent
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (ScalarBinding(Bits Index(width*tile+Z.of_nat lane))::singleton_carry_projection lane carried++[held])=Returned worker_environment->
 eval_region_in_context source_fuel iw cfg source_context YieldExit(repeat(FloatingType Binary32)count)
   source source_environment source_memory=Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg worker_context YieldExit[FloatingType Binary32;ScalarType(Integer W1)]
   worker worker_environment worker_memory=Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane source_values++[held]/\
 source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros bound views source lane source_induction source_carry worker roles proposed component source_facts worker_facts arguments source_bind_ids source_bind_values entry
 count source_fuel worker_fuel iw cfg source_context worker_context source_base worker_base source_parent worker_parent carried held tile width
 source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final
 Lane Selected Types SourceContext WorkerContext Global Tile LaneRange Width Address SourceModels WorkerModels Shared ViewFrame Allocations
 SourceWidth SourceOffset SourceGroup SourceShift WorkerWidth WorkerElements WorkerGroup WorkerShift SourceBind SourceIndex SourceCarryLookup WorkerBind Source Worker.
 pose(program:=independent_component_program proposed).
 assert(Bookkeeping:worker_environment(independent_worker_bookkeeping roles)=Some held).
 { pose proof(runtime_arguments_length _ _ _ Types)as Length;rewrite repeat_length in Length.
   destruct(nth_error carried lane)as[value|]eqn:Value.
   - rewrite(singleton_projection_at_index _ _ _ _ Value)in WorkerBind.
     eapply bind_runtime_values_nth_lookup with(index:=2%nat);[exact WorkerBind|reflexivity|reflexivity].
   - apply nth_error_None in Value;lia. }
 assert(BookkeepingName:carry_step_worker_bookkeeping program=independent_worker_bookkeeping roles).
 { pose proof(independent_component_names _ _ _ _ _ _ _ _ _ component)as Names.
   unfold independent_component_namesb in Names;repeat rewrite Bool.andb_true_iff in Names.
   apply Nat.eqb_eq;tauto. }
 rewrite(independent_component_worker_body _ _ _ _ _ _ _ _ _ component)in Worker.
 destruct(actual_prefixed_carry_component_boundaries bound views(independent_component_support proposed)
   (independent_component_rename proposed)source lane program
   (independent_component_checked _ _ _ _ _ _ _ _ _ component)
   source_fuel worker_fuel iw cfg source_context worker_context count(FloatingType Binary32)(ScalarType(Integer W1))
   source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final held
   Lane SourceContext WorkerContext Global ltac:(rewrite BookkeepingName;exact Bookkeeping)Source Worker)
   as[before_fuel[before_environment[source_rest_fuel[source_rest_environment[worker_rest_fuel[worker_rest_environment
     [SourceMemory[Before[SourceAddress[WorkerAddress Compare]]]]]]]]]].
 assert(SourcePrefix:eval_instruction_prefix source_fuel iw cfg source_context(independent_step_prefix proposed)
   source_environment source_memory=Returned(source_rest_fuel,(source_rest_environment,source_memory))).
 { unfold independent_step_prefix;fold program.
   rewrite ReductionTreeProgram.instruction_prefix_append,Before;cbn[bind_execution];exact SourceAddress. }
 assert(SourceIV:before_environment source_induction=Some(ScalarBinding(Bits Index tile))).
 { eapply instruction_prefix_preserves_existing;[exact Before|exact SourceIndex]. }
 assert(WorkerIV:worker_environment(independent_worker_induction roles)=Some(ScalarBinding(Bits Index(width*tile+Z.of_nat lane)))) .
 { eapply bind_runtime_values_nth_lookup with(index:=0%nat);[exact WorkerBind|reflexivity|reflexivity]. }
 assert(BeforeWidth:before_environment(independent_source_width proposed)=Some(ScalarBinding(Bits Index(width*32)))).
 { eapply actual_bound_prefix_existing_binding;[exact SourceWidth|exact SourceBind|exact Before]. }
 assert(BeforeOffset:before_environment(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)))).
 { eapply actual_bound_prefix_existing_binding;[exact SourceOffset|exact SourceBind|exact Before]. }
 assert(BoundWidth:worker_environment(independent_worker_width roles)=Some(ScalarBinding(Bits Index width))).
 { eapply bind_runtime_values_preserves_existing;[exact WorkerBind|exact WorkerWidth]. }
 assert(BoundElements:worker_environment(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32))).
 { eapply bind_runtime_values_preserves_existing;[exact WorkerBind|exact WorkerElements]. }
 assert(SourcePure:eval_pure_prefix iw source_context
   (source_carry_address_prefix source_induction(independent_source_width proposed)(independent_source_offset proposed)
     (independent_source_product proposed)(independent_source_address proposed))before_environment=Returned source_rest_environment).
 { pose proof(independent_component_source_address _ _ _ _ _ _ _ _ _ component)as Normalized.
   pose proof(proj1(actual_pure_instruction_prefix(carry_step_source_address program)before_fuel iw cfg source_context
     before_environment source_memory source_rest_fuel source_rest_environment source_memory
     (strip_empty_overflow_prefix_is_pure _ _ Normalized)SourceAddress))as ActualPure.
   rewrite <-(strip_empty_overflow_prefix_execution _ _ Normalized iw source_context before_environment).
   exact ActualPure. }
 assert(WorkerPure:eval_pure_prefix iw worker_context
   (worker_carry_address_prefix(independent_worker_induction roles)(independent_worker_width roles)(independent_worker_elements roles)
     (independent_worker_tile roles)(independent_worker_address roles))worker_environment=Returned worker_rest_environment).
 { rewrite <-(independent_component_worker_address _ _ _ _ _ _ _ _ _ component).
   exact(proj1(actual_pure_instruction_prefix(carry_step_worker_address program)worker_fuel iw cfg worker_context
     worker_environment worker_memory worker_rest_fuel worker_rest_environment worker_memory
     ltac:(unfold program;rewrite(independent_component_worker_address _ _ _ _ _ _ _ _ _ component);reflexivity)WorkerAddress)). }
 destruct(executed_carry_address_prefixes_agree iw source_context worker_context width 32 tile(Z.of_nat lane)
   source_induction(independent_source_width proposed)(independent_source_offset proposed)
   (independent_source_product proposed)(independent_source_address proposed)
   (independent_worker_induction roles)(independent_worker_width roles)(independent_worker_elements roles)
   (independent_worker_tile roles)(independent_worker_address roles)
   before_environment source_rest_environment worker_environment worker_rest_environment SourceContext WorkerContext
   ltac:(lia)ltac:(lia)Tile LaneRange Width Address SourceIV BeforeWidth BeforeOffset WorkerIV BoundWidth BoundElements SourcePure WorkerPure)
   as[AddressEqual WorkerTile].
 assert(Computed:Forall(fun pair=>source_rest_environment(fst pair)=worker_rest_environment(snd pair))
   (independent_step_computed source_induction source_carry roles proposed)).
 { unfold independent_step_computed;repeat constructor;cbn[fst snd].
   - pose proof(runtime_arguments_length _ _ _ Types)as Length;rewrite repeat_length in Length.
     destruct(nth_error carried lane)as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
     assert(SourceKnown:source_rest_environment source_carry=Some value).
     { eapply instruction_prefix_preserves_existing;[exact SourcePrefix|exact SourceCarryLookup]. }
     rewrite(singleton_projection_at_index _ _ _ _ Value)in WorkerBind.
     assert(WorkerKnown:worker_rest_environment(independent_worker_carry roles)=Some value).
     { eapply instruction_prefix_preserves_existing;[exact WorkerAddress|].
       eapply bind_runtime_values_nth_lookup with(index:=1%nat);[exact WorkerBind|reflexivity|reflexivity]. }
     congruence.
   - rewrite WorkerTile.
     eapply instruction_prefix_preserves_existing;[exact SourceAddress|exact SourceIV].
   - exact AddressEqual.
   - assert(SourceKnown:source_rest_environment(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))).
     { eapply actual_bound_prefix_existing_binding;[exact SourceGroup|exact SourceBind|exact SourcePrefix]. }
     assert(WorkerKnown:worker_rest_environment(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))).
     { eapply actual_bound_prefix_existing_binding;[exact WorkerGroup|exact WorkerBind|exact WorkerAddress]. }
     congruence.
   - assert(SourceKnown:source_rest_environment(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))).
     { eapply actual_bound_prefix_existing_binding;[exact SourceShift|exact SourceBind|exact SourcePrefix]. }
     assert(WorkerKnown:worker_rest_environment(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))).
     { eapply actual_bound_prefix_existing_binding;[exact WorkerShift|exact WorkerBind|exact WorkerAddress]. }
     congruence. }
 assert(Entry:scoped_renamed_environment(fun id=>In id(independent_component_support proposed))
   (independent_component_rename proposed)source_rest_environment worker_rest_environment).
 { eapply(checked_actual_carry_entry _ _ _ _ _ _ _ _ _ entry);[exact SourceModels|exact WorkerModels|exact Shared|
     exact SourceBind|exact WorkerBind|exact SourcePrefix|exact WorkerAddress|exact Computed]. }
 assert(Inputs:fixed_views_memory_agree views source_rest_environment source_memory worker_memory).
 { pose proof(actual_bound_prefix_entry_frame views source_bind_ids source_bind_values
     (independent_step_prefix proposed)source_parent source_environment source_rest_environment source_fuel iw cfg source_context
     source_memory source_rest_fuel source_memory ViewFrame SourceBind SourcePrefix)as Frame.
   intros id binding view Inside Known Layout;apply(Allocations id binding view Inside);[|exact Layout].
   rewrite(Frame id Inside);exact Known. }
 destruct(Compare Entry Inputs)as[Values WorkerMemory];auto.
Qed.

Theorem actual_independent_carry_step:forall bound views source lane source_induction source_carry worker roles proposed
 (component:checked_independent_component bound views source lane source_induction source_carry worker roles proposed)
 source_facts worker_facts arguments
 (entry:checked_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
   source_facts worker_facts(source_induction::arguments)
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
   (independent_step_computed source_induction source_carry roles proposed))
 count source_fuel worker_fuel iw cfg source_context worker_context source_base worker_base
 source_parent worker_parent carried held tile width source_environment worker_environment source_memory worker_memory
 source_values source_final worker_values worker_final,
 (lane<count)%nat->nth_error arguments lane=Some source_carry->
 runtime_arguments_check iw(repeat(FloatingType Binary32)count)carried=true->
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 memory_global_domains source_memory->0<=tile->0<=Z.of_nat lane<width->
 width*32<scalar_half iw Index->32*(width*tile+Z.of_nat lane)<scalar_half iw Index->
 admission_environment_models iw cfg(execution_access_context source_context)source_base source_facts source_parent->
 admission_environment_models iw cfg(execution_access_context worker_context)worker_base worker_facts worker_parent->
 environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _ entry)source_parent worker_parent->
 result_ids_disjointb views(source_induction::arguments++runtime_prefix_result_ids(independent_step_prefix proposed))=true->
 fixed_views_memory_agree views source_parent source_memory worker_memory->
 source_parent(independent_source_width proposed)=Some(ScalarBinding(Bits Index(width*32)))->
 source_parent(independent_source_offset proposed)=Some(ScalarBinding(Bits Index(32*Z.of_nat lane)))->
 source_parent(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))->
 source_parent(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))->
 worker_parent(independent_worker_width roles)=Some(ScalarBinding(Bits Index width))->
 worker_parent(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32))->
 worker_parent(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))->
 worker_parent(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))->
 bind_runtime_values source_parent(source_induction::arguments)(ScalarBinding(Bits Index tile)::carried)=Returned source_environment->
 bind_runtime_values worker_parent
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (ScalarBinding(Bits Index(width*tile+Z.of_nat lane))::singleton_carry_projection lane carried++[held])=Returned worker_environment->
 eval_region_in_context source_fuel iw cfg source_context YieldExit(repeat(FloatingType Binary32)count)
   source source_environment source_memory=Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg worker_context YieldExit[FloatingType Binary32;ScalarType(Integer W1)]
   worker worker_environment worker_memory=Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane source_values++[held]/\
 source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros bound views source lane source_induction source_carry worker roles proposed component source_facts worker_facts arguments entry
 count source_fuel worker_fuel iw cfg source_context worker_context source_base worker_base source_parent worker_parent carried held tile width
 source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final
 Lane Selected Types SourceContext WorkerContext Global Tile LaneRange Width Address SourceModels WorkerModels Shared ViewFrame Allocations
 SourceWidth SourceOffset SourceGroup SourceShift WorkerWidth WorkerElements WorkerGroup WorkerShift SourceBind WorkerBind Source Worker.
 assert(SourceIndex:source_environment source_induction=Some(ScalarBinding(Bits Index tile))).
 { eapply bind_runtime_values_nth_lookup with(index:=0%nat);[exact SourceBind|reflexivity|reflexivity]. }
 assert(SourceCarryLookup:source_environment source_carry=nth_error carried lane).
 { pose proof(runtime_arguments_length _ _ _ Types)as Length;rewrite repeat_length in Length.
   destruct(nth_error carried lane)as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
   eapply bind_runtime_values_nth_lookup with(index:=S lane);[exact SourceBind|exact Selected|exact Value]. }
 eapply(actual_independent_carry_step_with_bindings bound views source lane source_induction source_carry worker roles proposed component
   source_facts worker_facts arguments(source_induction::arguments)(ScalarBinding(Bits Index tile)::carried)entry
   count source_fuel worker_fuel iw cfg source_context worker_context source_base worker_base source_parent worker_parent carried held tile width
   source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final);eassumption.
Qed.

End OutputProfile.
