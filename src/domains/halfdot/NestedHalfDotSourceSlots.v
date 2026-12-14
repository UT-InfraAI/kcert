(** * Checked row-major output addresses at actual original dot stores.
    The address follows executed SSA facts and the checked write query. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory FloatingOps FloatingCompute RuntimeTypes NormalizedTypes StaticTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref RankedLayout.
From Kcert.Analyses Require Import prefix.PrefixExecution memory.IndexProvenance affine.AffineAccessFootprints mapping.OutputFoldAccess mapping.NestedIndexOwnership mapping.RectangularAccessPlan correspondence.SourcePrefixAffine execution.StructuredBindingFrame halfdot.SerialOutputFoldSourceFocus.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus RectangularSourceSlots SerialOutputFoldSourceFocus.
Import ListNotations.
Open Scope Z_scope.

Theorem checked_original_store_affine_certificate:forall parameters facts pitch body writes done view value indices,
 body=fold_right RegionDo(RegionDo(StoreInstruction view value indices)(RegionEnd YieldExit[]))done ->
 check_output_fold_writes parameters facts pitch body=Some writes ->
 exists footprint,In footprint writes /\indices=[affine_access_identity footprint] /\
 affine_lookup(affine_prefix_facts facts done)(affine_access_identity footprint)=Some(row_major_affine pitch).
Proof.
 intros parameters facts pitch body writes done view value indices Body Checked.
 destruct(checked_output_fold_writes _ _ _ _ _ Checked)as[Pitch[Query RowMajor]].
 rewrite Body in Query;destruct(output_fold_writes_suffix _ _ _ _ _ Query)as[tail[Tail Included]].
 cbn[output_fold_writes output_fold_instruction_writes instruction_affine_footprints]in Tail.
 destruct(affine_access_certificate parameters(affine_prefix_facts facts done)view indices WriteAccess)as[footprint|]eqn:Certificate;[|discriminate].
 cbn in Tail;inversion Tail;subst tail.
 destruct(affine_access_certificate_sound _ _ _ _ _ _ Certificate)as[Indices[Lookup Direct]].
 assert(Member:In footprint writes)by(apply Included;left;reflexivity).
 exists footprint;split;[exact Member|]. split;[exact Indices|]. rewrite <-(RowMajor footprint Member);exact Lookup.
Qed.
Theorem resolved_canonical_half_slot:forall iw view index offset,
 view_element view=Store16 ->view_offset view=0 ->view_strides view=[1]->
 resolve_memref_access iw view[Bits Index index]=Returned offset ->offset=2*index.
Proof.
 intros iw view index offset Element Origin Stride Resolved.
 unfold resolve_memref_access in Resolved;cbn[decode_indices]in Resolved.
 destruct(value_wfb iw(Bits Index index));[|discriminate].
 destruct(indices_check(view_extents view)[index]);[|discriminate].
 destruct(nonnegative_indexb iw(view_offset view+dot_indices[index](view_strides view)));[|discriminate].
 inversion Resolved;subst offset;unfold memref_byte_offset;rewrite Element,Origin,Stride;cbn[dot_indices storage_bytes];ring.
Qed.

Theorem focused_original_dot_row_major_store:forall iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices
 fuel first memory final
 (frame:focused_half_dot_execution iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final)
 parameters facts pitch row column writes view,
 affine_environment_models iw row column facts first ->
 check_output_fold_writes parameters facts pitch
   (fold_right RegionDo
     (RegionDo(ForInstruction lower_id upper_id step_id induction[carry][seed_id][result_id][FloatingType Binary32]body)
       (RegionDo(FloatingInstruction truncated(FloatTruncate NearestEven)[result_id])
         (fold_right RegionDo(RegionDo(StoreInstruction view_id truncated indices)(RegionEnd YieldExit[]))postfix)))prefix)=Some writes ->
 0<=row*pitch+column<scalar_modulus iw Index ->first view_id=Some(FloatingMemrefBinding Binary16 view)->
 view_element view=Store16 ->view_offset view=0 ->view_strides view=[1]->
 exists raw,
 focused_dot_store_environment frame truncated=Some(FloatingBinding(FloatBits Binary16 raw)) /\floating_raw_valid Binary16 raw /\
 lookup_scalars(focused_dot_store_environment frame)indices=Returned[Bits Index(row*pitch+column)] /\
 resolve_memref_access iw view[Bits Index(row*pitch+column)]=Returned(2*(row*pitch+column)) /\
 eval_runtime_memref_store iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary16 view)
   [Bits Index(row*pitch+column)](FloatingBinding(FloatBits Binary16 raw))=Returned final.
Proof.
 intros iw cfg context prefix lower_id upper_id step_id induction carry seed_id result_id body form truncated postfix view_id indices fuel first memory final frame
 parameters facts pitch row column writes view Models Checked Range View Element Origin Stride.
 set(loop:=ForInstruction lower_id upper_id step_id induction[carry][seed_id][result_id][FloatingType Binary32]body).
 set(truncate:=FloatingInstruction truncated(FloatTruncate NearestEven)[result_id]).
 set(done:=List.app prefix(loop::truncate::postfix)).
 assert(Shape:fold_right RegionDo
     (RegionDo loop(RegionDo truncate(fold_right RegionDo(RegionDo(StoreInstruction view_id truncated indices)(RegionEnd YieldExit[]))postfix)))prefix=
   fold_right RegionDo(RegionDo(StoreInstruction view_id truncated indices)(RegionEnd YieldExit[]))done).
 { unfold done;rewrite fold_right_app;reflexivity. }
 destruct(checked_original_store_affine_certificate parameters facts pitch _ writes done view_id truncated indices Shape Checked)
   as[footprint[Member[Indices Lookup]]].
 assert(StoreModels:affine_environment_models iw row column(affine_prefix_facts facts done)(focused_dot_store_environment frame)).
 { assert(PrefixModels:affine_environment_models iw row column(affine_prefix_facts facts prefix)(focused_dot_parent frame)).
   { eapply actual_source_prefix_affine_models;[exact(focused_dot_prefix_reached frame)|exact Models]. }
   assert(LoopModels:affine_environment_models iw row column(affine_prefix_facts facts prefix)(focused_dot_environment frame)).
   { pose proof(structured_affine_instruction_facts_sound loop iw cfg context(focused_dot_fuel frame)
       (eval_region_in_context(focused_dot_fuel frame)iw cfg context)row column(affine_prefix_facts facts prefix)
       (focused_dot_parent frame)memory(focused_dot_environment frame)memory PrefixModels(focused_dot_loop_reached frame))as After.
     exact After. }
   unfold done;rewrite affine_prefix_facts_append;cbn[affine_prefix_facts affine_instruction_facts loop].
   eapply actual_source_prefix_affine_models with(instructions:=FloatingInstruction truncated(FloatTruncate NearestEven)[result_id]::postfix);
     [exact(focused_dot_truncate_postfix frame)|exact LoopModels]. }
 assert(IndexBinding:focused_dot_store_environment frame(affine_access_identity footprint)=Some(ScalarBinding(Bits Index(row*pitch+column)))).
 { pose proof(affine_fact_exact_index iw row column(affine_prefix_facts facts done)(focused_dot_store_environment frame)
     (affine_access_identity footprint)(row_major_affine pitch)StoreModels Lookup)as Exact.
   rewrite row_major_affine_value in Exact;apply Exact;exact Range. }
 destruct(actual_source_floating_store_address _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (focused_half_dot_store_view_preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame _ _ View)
   (focused_dot_store_reached frame))as[arguments[raw[offset[Arguments[Value[Valid[Resolved Store]]]]]]].
 set(store_environment:=focused_dot_store_environment frame)in *.
 assert(ActualArguments:lookup_scalars store_environment indices=Returned[Bits Index(row*pitch+column)]).
 { rewrite Indices;cbn[lookup_scalars];rewrite IndexBinding;reflexivity. }
 rewrite ActualArguments in Arguments;inversion Arguments;subst arguments.
 pose proof(resolved_canonical_half_slot iw view(row*pitch+column)offset Element Origin Stride Resolved)as Offset;subst offset.
 exists raw;split;[exact Value|]. split;[exact Valid|]. split;[exact ActualArguments|]. split;[exact Resolved|exact Store].
Qed.

Theorem actual_source_index_binding:forall iw parent identity index local,
 bind_runtime_values parent[identity][ScalarBinding(make_bits iw Index index)]=Returned local->
 local identity=Some(ScalarBinding(make_bits iw Index index)).
Proof.
 intros iw parent identity index local Binding;cbn[bind_runtime_values]in Binding.
 destruct(bind_fresh parent identity(ScalarBinding(make_bits iw Index index)))as[after|reason| |reason|reason]eqn:Fresh;
 cbn[bind_execution bind_runtime_values]in Binding;try discriminate.
 inversion Binding;subst after;eapply bind_fresh_lookup;exact Fresh.
Qed.
Definition source_rectangular_affine_seed prefix row_induction setup column_induction :=
 (column_induction,affine_column_index)::affine_prefix_facts
   ((row_induction,affine_row_index)::affine_prefix_facts[]prefix)setup.
Theorem actual_original_output_focus_affine:forall iw cfg context fuel initial memory remaining first state prefix
 row_fuel row_induction setup lower_id upper_id step_id column_induction body columns focus column local,
 eval_instruction_prefix fuel iw cfg context prefix initial memory=Returned(remaining,(first,state))->
 source_rectangular_row_focus_valid iw cfg context row_fuel first row_induction setup lower_id upper_id step_id column_induction body columns focus ->
 bind_runtime_values(focused_source_setup_environment focus)[column_induction]
   [ScalarBinding(make_bits iw Index(source_entry_index column))]=Returned local ->
 affine_environment_models iw(source_entry_index(focused_source_row_entry focus))(source_entry_index column)
   (source_rectangular_affine_seed prefix row_induction setup column_induction)local.
Proof.
 intros iw cfg context fuel initial memory remaining first state prefix row_fuel row_induction setup lower_id upper_id step_id column_induction body columns focus column local
 Prefix[RowBound[Setup Rest]]ColumnBound.
 set(row:=source_entry_index(focused_source_row_entry focus)). set(col:=source_entry_index column).
 assert(Root:affine_environment_models iw row col(affine_prefix_facts[]prefix)first).
 { eapply actual_source_prefix_affine_models;[exact Prefix|intros id expression Member;contradiction]. }
 assert(Row:affine_environment_models iw row col((row_induction,affine_row_index)::affine_prefix_facts[]prefix)
   (focused_source_row_environment focus)).
 { intros id expression[Head|Member].
   - inversion Head;subst id expression;rewrite affine_value_row.
     eapply actual_source_index_binding;exact RowBound.
   - eapply bind_runtime_values_preserves_existing;[exact RowBound|apply Root;exact Member]. }
 assert(SetupModels:affine_environment_models iw row col
   (affine_prefix_facts((row_induction,affine_row_index)::affine_prefix_facts[]prefix)setup)(focused_source_setup_environment focus)).
 { eapply actual_source_prefix_affine_models;[exact Setup|exact Row]. }
 unfold source_rectangular_affine_seed;intros id expression[Head|Member].
 - inversion Head;subst id expression;rewrite affine_value_column.
   eapply actual_source_index_binding;exact ColumnBound.
 - eapply bind_runtime_values_preserves_existing;[exact ColumnBound|apply SetupModels;exact Member].
Qed.

Theorem known_rank_one_unit_stride:forall strides,
 Forall2 known_dimension strides[Some 1]->strides=[1].
Proof.
 intros strides Checked.
 inversion Checked as[|stride expected rest tail Known Following];subst.
 inversion Following;subst.
 cbn[known_dimension]in Known;subst stride;reflexivity.
Qed.
Theorem normalized_identity_half_view_actual_layout:forall iw space extent constraints view,
 decode_normalized_type iw(NormalizedFloatingMemref Binary16 space[extent]NormalizedIdentity)=
   Some(FloatingMemrefType Binary16 constraints)->
 runtime_binding_check iw(FloatingMemrefType Binary16 constraints)(FloatingMemrefBinding Binary16 view)=true->
 view_element view=Store16 /\view_offset view=0 /\view_strides view=[1].
Proof.
 intros iw space extent constraints view Decoded Typed.
 set(identity_constraints:={|constraint_element:=Store16;constraint_space:=space;constraint_offset:=Some 0;
   constraint_extents:=[extent];constraint_strides:=[Some 1];constraint_identity:=true|}).
 change((if memref_type_validb iw identity_constraints then Some(FloatingMemrefType Binary16 identity_constraints)else None)=
   Some(FloatingMemrefType Binary16 constraints))in Decoded.
 destruct(memref_type_validb iw identity_constraints)eqn:Valid;[|discriminate].
 inversion Decoded;subst constraints;unfold identity_constraints in Typed.
 apply runtime_floating_memref_binding_spec in Typed as[Format[View Cast]].
 destruct(memref_cast_type_guarantee _ _ _ _ Cast)as[Same[Shape[Element[Space[Offset[Extents[Strides Identity]]]]]]].
 cbn[constraint_element]in Element;cbn[constraint_offset known_dimension]in Offset;cbn[constraint_strides]in Strides.
 split;[exact Element|]. split;[exact Offset|apply known_rank_one_unit_stride;exact Strides].
Qed.
