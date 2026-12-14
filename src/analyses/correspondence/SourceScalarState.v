(** A source-derived static state combines affine values, scalar replay and
    readonly load provenance. Memory-dependent facts end at a possible write. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import memory.IndexProvenance affine.EuclideanAffine affine.AffineScalarEvaluation affine.AffineValueRelations readonly.ReadonlyLoadFacts rewrite.ScalarReplayFacts prefix.ScalarPrefixProvenance execution.IterationFootprints execution.StructuredBindingFrame readonly.ReadonlyRegion.
Import ListNotations.
Record source_scalar_state:={
 source_affine:typed_affine_facts;
 source_scalars:list scalar_execution_fact;
 source_loads:list source_load_fact;
 source_aliases:list(nat*nat)
}.
Definition empty_source_scalar_state:source_scalar_state:={|source_affine:=[];source_scalars:=[];source_loads:=[];source_aliases:=[]|}.
Definition source_scalar_models iw row column cfg context state env memory:=
 typed_affine_models row column(source_affine state)env/\
 scalar_execution_models iw(source_scalars state)env/\
 source_load_models iw cfg context memory(source_loads state)env/\source_binding_aliases(source_aliases state)env.
Definition source_drop_loads state:source_scalar_state:={|source_affine:=source_affine state;source_scalars:=source_scalars state;
 source_loads:=[];source_aliases:=source_aliases state|}.
Theorem source_scalar_empty_models:forall iw row column cfg context env memory,
 source_scalar_models iw row column cfg context empty_source_scalar_state env memory.
Proof.
 intros;unfold source_scalar_models,empty_source_scalar_state;cbn.
 split;[intros id ty expression Fact;discriminate|split;[apply scalar_execution_models_empty|split]].
 - intros fact Member;contradiction.
 - apply source_binding_aliases_empty.
Qed.
Theorem source_drop_loads_frame:forall iw row column cfg context state env memory local final,
 source_scalar_models iw row column cfg context state env memory->existing_bindings_preserved env local->
 source_scalar_models iw row column cfg context(source_drop_loads state)local final.
Proof.
 intros iw row column cfg context state env memory local final[Affine[Scalars[Loads Aliases]]]Frame.
 split;[eapply typed_affine_models_frame;eassumption|split;[eapply scalar_execution_models_frame;eassumption|split]].
 - intros fact Member;contradiction.
 - eapply source_binding_aliases_frame;eassumption.
Qed.
Theorem source_scalar_frame:forall iw row column cfg context state env memory local,
 source_scalar_models iw row column cfg context state env memory->existing_bindings_preserved env local->
 source_scalar_models iw row column cfg context state local memory.
Proof.
 intros iw row column cfg context state env memory local[Affine[Scalars[Loads Aliases]]]Frame.
 split;[eapply typed_affine_models_frame;eassumption|split;[eapply scalar_execution_models_frame;eassumption|split]].
 - eapply source_load_models_frame;eassumption.
 - eapply source_binding_aliases_frame;eassumption.
Qed.
Definition source_scalar_advance iw box state result operation operands:source_scalar_state:=
 {|source_affine:=advance_typed_affine_scalar iw box(source_affine state)result operation operands;
 source_scalars:={|replay_source_result:=result;replay_source_operation:=operation;replay_source_operands:=operands|}::source_scalars state;
 source_loads:=source_loads state;
 source_aliases:=match find_source_scalar_replay(source_scalars state)(source_affine state)(source_aliases state)operation operands with
 |Some original=>(original,result)::source_aliases state|None=>source_aliases state end|}.
Theorem source_scalar_advance_sound:forall iw box state result operation operands row column cfg context fuel run env memory local final,
 affine_box_contains box row column->source_scalar_models iw row column cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel run(ScalarInstruction result operation operands)env memory=Returned(local,final)->
 source_scalar_models iw row column cfg context(source_scalar_advance iw box state result operation operands)local final.
Proof.
 intros iw box state result operation operands row column cfg context fuel run env memory local final Box Models Execute.
 destruct Models as[Affine[Scalars[Loads Aliases]]].
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute)as Frame.
 assert(Same:final=memory)by(eapply readonly_primitive_memory;[|exact Execute];reflexivity);subst final.
 unfold source_scalar_models,source_scalar_advance;cbn.
 split;[eapply advance_typed_affine_scalar_sound;eassumption|split].
 - change(scalar_execution_models iw(advance_scalar_execution_facts(source_scalars state)(ScalarInstruction result operation operands))local).
   eapply advance_scalar_execution_facts_sound;eassumption.
 - split;[eapply source_load_models_frame;eassumption|].
   destruct(find_source_scalar_replay(source_scalars state)(source_affine state)(source_aliases state)operation operands)as[original|]eqn:Replay.
   + destruct(find_source_scalar_replay_sound _ _ _ _ _ _ _ _ _ _ Replay Scalars Affine Aliases)as[args[value[Args[Eval Binding]]]].
     destruct(actual_scalar_instruction_provenance _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[actual[answer[Actual[Answer Result]]]].
     rewrite Args in Actual;injection Actual as <-;rewrite Eval in Answer;injection Answer as <-.
     intros first second[New|Old].
     * inversion New;subst;exists(ScalarBinding value);split;[eapply Frame;exact Binding|exact Result].
     * eapply source_binding_aliases_frame;[exact Aliases|exact Frame|exact Old].
   + eapply source_binding_aliases_frame;eassumption.
Qed.
Definition source_load_advance state result view indices:source_scalar_state:=
 {|source_affine:=source_affine state;source_scalars:=source_scalars state;
 source_loads:={|load_fact_result:=result;load_fact_view:=view;load_fact_indices:=indices|}::source_loads state;
 source_aliases:=match find_source_load_replay(source_loads state)(source_affine state)(source_aliases state)view indices with
 |Some original=>(original,result)::source_aliases state|None=>source_aliases state end|}.
Theorem source_load_advance_sound:forall iw state result view indices row column cfg context fuel run env memory local final,
 source_scalar_models iw row column cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view indices)env memory=Returned(local,final)->
 source_scalar_models iw row column cfg context(source_load_advance state result view indices)local final.
Proof.
 intros iw state result view indices row column cfg context fuel run env memory local final[Affine[Scalars[Loads Aliases]]]Execute.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute)as Frame.
 destruct(successful_source_load _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[Same[value[Read Binding]]];subst final.
 unfold source_scalar_models,source_load_advance;cbn;split;[eapply typed_affine_models_frame;eassumption|split].
 - eapply scalar_execution_models_frame;eassumption.
 - split;[eapply advance_source_load_sound;eassumption|].
   destruct(find_source_load_replay(source_loads state)(source_affine state)(source_aliases state)view indices)as[original|]eqn:Replay.
   + destruct(find_source_load_replay_sound (source_loads state)(source_affine state)(source_aliases state)view indices original iw cfg context memory row column env Replay Loads Affine Aliases)as[actual[Actual Known]].
     rewrite Read in Actual;injection Actual as <-.
     intros first second[New|Old].
     * inversion New;subst;exists value;split;[eapply Frame;exact Known|exact Binding].
     * eapply source_binding_aliases_frame;[exact Aliases|exact Frame|exact Old].
   + eapply source_binding_aliases_frame;eassumption.
Qed.
Theorem typed_affine_models_extend:forall row column facts id ty expression env,
 typed_affine_models row column facts env->env id=Some(ScalarBinding(Bits ty(affine_value expression row column)))->
 typed_affine_models row column((id,(ty,expression))::facts)env.
Proof.
 intros row column facts id ty expression env Models Binding other actual held Fact.
 cbn[typed_affine_lookup]in Fact;destruct(Nat.eqb other id)eqn:Same.
 - apply Nat.eqb_eq in Same;subst other;injection Fact as <- <-;exact Binding.
 - eapply Models;exact Fact.
Qed.
Section Query.
Context(iw:index_width)(box:affine_coordinate_box)(scope:thread_execution_context->Prop)
 (row_of column_of:thread_execution_context->Z)
 (query:gpu_identity_operation->option affine_index).
Hypothesis Query:forall context operation expression limits physical,
 scope context->context=PhysicalContext limits physical->query operation=Some expression->
 gpu_identity_value physical(identity_kind operation)(identity_axis operation)=affine_value expression(row_of context)(column_of context).
Definition source_query_advance state result operation:source_scalar_state:=
 {|source_affine:=match query operation with Some expression=>(result,(Index,expression))::source_affine state|None=>source_affine state end;
 source_scalars:=source_scalars state;source_loads:=source_loads state;source_aliases:=source_aliases state|}.
Theorem source_query_advance_sound:forall state result operation operands cfg context fuel run env memory local final,
 scope context->source_scalar_models iw(row_of context)(column_of context)cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel run(GpuIdentityInstruction result operation operands)env memory=Returned(local,final)->
 source_scalar_models iw(row_of context)(column_of context)cfg context(source_query_advance state result operation)local final.
Proof.
 intros state result operation operands cfg context fuel run env memory local final Scope Models Execute.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute)as Frame.
 assert(Same:final=memory)by(eapply readonly_primitive_memory;[|exact Execute];reflexivity);subst final.
 pose proof(source_scalar_frame _ _ _ _ _ _ _ _ _ Models Frame)as[Affine[Scalars[Loads Aliases]]].
 unfold source_scalar_models,source_query_advance;cbn;split;[|auto].
 destruct(query operation)as[expression|]eqn:Expression;[|exact Affine].
 eapply typed_affine_models_extend;[exact Affine|].
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct context as[shape|limits physical];[discriminate|].
 destruct(lookup_scalars env operands)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_gpu_identity iw limits physical operation args)as[value|reason| |reason|reason]eqn:Eval;
 cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh env result(ScalarBinding value))as[next|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <-.
 destruct(eval_gpu_identity_exact _ _ _ _ _ _ Eval)as[_[_[_[_ Value]]]];subst value.
 rewrite <-(Query _ _ _ _ _ Scope eq_refl Expression);eapply bind_fresh_lookup;exact Bind.
Qed.
End Query.
