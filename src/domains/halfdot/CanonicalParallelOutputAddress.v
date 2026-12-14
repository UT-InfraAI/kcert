(** Actual canonical parallel entry coordinates and source-derived output addresses.
    All affine facts are derived from execution and finite SSA queries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured RuntimeMemory StructuredIR ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution memory.IndexProvenance mapping.RectangularAccessPlan correspondence.SourcePrefixAffine execution.StructuredBindingFrame execution.StructuredControlFrame mapping.NestedIndexOwnership correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceSlots.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition canonical_parallel_parent_affine_facts root row setup column dot:=
 affine_prefix_facts(source_rectangular_affine_seed root row setup column)dot.
Theorem actual_canonical_parallel_parent_affine:forall root row setup column dot fuel iw cfg limits physical first memory remaining parent final,
 forallb pure_prefix_instruction root=true->forallb pure_prefix_instruction setup=true->
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)(canonical_parallel_parent_prefix root row setup column dot)first memory=
 Returned(remaining,(parent,final))->
 affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
 (canonical_parallel_parent_affine_facts root row setup column dot)parent.
Proof.
 intros root row setup column dot fuel iw cfg limits physical first memory remaining parent final RootPure SetupPure Context Run.
 destruct(actual_canonical_parallel_parent_prefix root row setup column dot fuel iw cfg limits physical first memory remaining parent final
 RootPure SetupPure Context Run)
 as[root_fuel[root_env[row_fuel[row_env[setup_fuel[setup_env[column_fuel[column_env
 [Root[Row[Setup[Column[Dot[RootFuel SetupFuel]]]]]]]]]]]]]].
 set(y:=gpu_identity_value physical GpuBlockId AxisY);set(x:=gpu_identity_value physical GpuBlockId AxisX).
 assert(RootModels:affine_environment_models iw y x(affine_prefix_facts[]root)root_env).
 { eapply actual_source_prefix_affine_models;[exact Root|intros id expression Member;contradiction]. }
 assert(RowModels:affine_environment_models iw y x((row,affine_row_index)::affine_prefix_facts[]root)row_env).
 { intros id expression[Head|Member].
   - inversion Head;subst;rewrite affine_value_row;eapply actual_source_index_binding;exact Row.
   - eapply bind_runtime_values_preserves_existing;[exact Row|apply RootModels;exact Member]. }
 assert(SetupModels:affine_environment_models iw y x
 (affine_prefix_facts((row,affine_row_index)::affine_prefix_facts[]root)setup)setup_env).
 { eapply actual_source_prefix_affine_models;[exact Setup|exact RowModels]. }
 assert(ColumnModels:affine_environment_models iw y x(source_rectangular_affine_seed root row setup column)column_env).
 { unfold source_rectangular_affine_seed;intros id expression[Head|Member].
   - inversion Head;subst;rewrite affine_value_column;eapply actual_source_index_binding;exact Column.
   - eapply bind_runtime_values_preserves_existing;[exact Column|apply SetupModels;exact Member]. }
 unfold canonical_parallel_parent_affine_facts;eapply actual_source_prefix_affine_models;[exact Dot|exact ColumnModels].
Qed.
Definition canonical_parallel_output_frame iw physical facts view_id view env:=
 affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)facts env /\
 env view_id=Some(FloatingMemrefBinding owned_output_format view).
Theorem canonical_parallel_output_frame_stable:forall iw physical facts view_id view,
 environment_frame_property(canonical_parallel_output_frame iw physical facts view_id view).
Proof.
 intros iw physical facts view_id view before after Preserve[Models View];split.
 - eapply affine_environment_preserved;[exact Models|exact Preserve].
 - apply Preserve;exact View.
Qed.
Theorem actual_canonical_parallel_output_frame:forall root row setup column dot fuel iw cfg limits physical first memory remaining parent final view_id view,
 forallb pure_prefix_instruction root=true->forallb pure_prefix_instruction setup=true->
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 first view_id=Some(FloatingMemrefBinding owned_output_format view)->
 eval_instruction_prefix fuel iw cfg(PhysicalContext limits physical)(canonical_parallel_parent_prefix root row setup column dot)first memory=
 Returned(remaining,(parent,final))->
 canonical_parallel_output_frame iw physical(canonical_parallel_parent_affine_facts root row setup column dot)view_id view parent.
Proof.
 intros;split.
 - eapply actual_canonical_parallel_parent_affine;eassumption.
 - eapply instruction_prefix_preserves_existing;eassumption.
Qed.

Theorem actual_parallel_postfix_row_major_index:forall iw cfg context fuel first memory remaining local final row column facts postfix index pitch,
 affine_environment_models iw row column facts first->
 affine_lookup(affine_prefix_facts facts postfix)index=Some(row_major_affine pitch)->
 0<=row*pitch+column<scalar_modulus iw Index->
 eval_instruction_prefix fuel iw cfg context postfix first memory=Returned(remaining,(local,final))->
 local index=Some(ScalarBinding(Bits Index(row*pitch+column))).
Proof.
 intros iw cfg context fuel first memory remaining local final row column facts postfix index pitch Models Lookup Range Run.
 pose proof(actual_source_prefix_affine_models _ _ _ _ _ _ _ _ _ _ _ _ _ Run Models)as After.
 pose proof(affine_fact_exact_index iw row column(affine_prefix_facts facts postfix)local index(row_major_affine pitch)After Lookup)as Exact.
 rewrite row_major_affine_value in Exact;apply Exact;exact Range.
Qed.
Theorem actual_parallel_postfix_store_slot:forall iw cfg context fuel run first memory remaining local state final row column facts postfix index pitch view_id value_id view,
 affine_environment_models iw row column facts first->first view_id=Some(FloatingMemrefBinding owned_output_format view)->
 affine_lookup(affine_prefix_facts facts postfix)index=Some(row_major_affine pitch)->
 0<=row*pitch+column<scalar_modulus iw Index->
 view_element view=owned_output_storage->view_offset view=0->view_strides view=[1]->
 eval_instruction_prefix fuel iw cfg context postfix first memory=Returned(remaining,(local,state))->
 eval_instruction_in_context iw cfg context remaining run(StoreInstruction view_id value_id[index])local state=Returned(local,final)->
 exists raw,floating_raw_valid owned_output_format raw /\local value_id=Some(FloatingBinding(FloatBits owned_output_format raw))/\
 lookup_scalars local[index]=Returned[Bits Index(row*pitch+column)]/\
 resolve_memref_access iw view[Bits Index(row*pitch+column)]=Returned(owned_output_bytes*(row*pitch+column))/\
 eval_runtime_memref_store iw cfg(execution_access_context context)state(FloatingMemrefBinding owned_output_format view)
 [Bits Index(row*pitch+column)](FloatingBinding(FloatBits owned_output_format raw))=Returned final.
Proof.
 intros iw cfg context fuel run first memory remaining local state final row column facts postfix index pitch view_id value_id view Models View Lookup Range Element Origin Stride Prefix Store.
 pose proof(actual_parallel_postfix_row_major_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Models Lookup Range Prefix)as IndexBinding.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix _ _ View)as LocalView.
 destruct(actual_source_floating_store_address _ _ _ _ _ _ _ _ _ _ _ _ _ _ LocalView Store)
 as[arguments[raw[offset[Arguments[Value[Valid[Resolved Stored]]]]]]].
 assert(ExactArgs:lookup_scalars local[index]=Returned[Bits Index(row*pitch+column)]).
 { cbn[lookup_scalars];rewrite IndexBinding;reflexivity. }
 rewrite ExactArgs in Arguments;inversion Arguments;subst arguments.
 pose proof(resolved_owned_output_slot _ _ _ _ Element Origin Stride Resolved)as Offset;subst offset.
 exists raw;split;[exact Valid|]. split;[exact Value|]. split;[exact ExactArgs|]. split;[exact Resolved|exact Stored].
Qed.
Theorem actual_parallel_store_event_slot:forall iw cfg context expected types following env rest memory event view_id value_id index view slot,
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->
 env index=Some(ScalarBinding(Bits Index slot))->view_element view=owned_output_storage->view_offset view=0->view_strides view=[1]->view_space view=GlobalSpace->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)memory=Returned(Some event)->
 event_domain event=GlobalDomain/\event_mode event=WriteAccess/\event_allocation event=view_allocation view/\event_width event=owned_output_storage/\event_offset event=owned_output_bytes*slot.
Proof.
 intros iw cfg context expected types following env rest memory event view_id value_id index view slot View IndexBinding Element Origin Stride Global Access.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access;rewrite View in Access;cbn[bind_execution]in Access.
 destruct(lookup_binding env value_id)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Access;try discriminate.
 cbn[lookup_scalars]in Access;rewrite IndexBinding in Access;cbn[bind_execution]in Access.
 destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding owned_output_format view)[Bits Index slot]value)
 as[[final actual]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Access;try discriminate.
 inversion Access;subst actual.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[actual[container[Layout[Converted Trace]]]].
 cbn[runtime_view_layout]in Layout;inversion Layout;subst actual.
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Trace)as[Valid[[Mode Effect][Owner[Allocation[Width[ValueBits Resolved]]]]]].
 pose proof(resolved_owned_output_slot _ _ _ _ Element Origin Stride Resolved)as Offset.
 split;[eapply global_view_successful_store_event;eassumption|]. repeat split;congruence.
Qed.

End OutputProfile.
