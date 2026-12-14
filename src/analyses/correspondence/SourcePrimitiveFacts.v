(** Actual source instructions advance shared scalar and load facts.
    GPU coordinates use finite thread cases and a symbolic block coordinate. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import affine.EuclideanAffine affine.AffineGpuQueries correspondence.SourceScalarState prefix.PrefixExecution readonly.ReadonlyRegion execution.StructuredBindingFrame.
Import ListNotations.
Definition source_primitive_advance iw shape thread state instruction:=match instruction with
 |ScalarInstruction result operation operands=>source_scalar_advance iw(source_case_box shape)state result operation operands
 |LoadInstruction result view indices=>source_load_advance state result view indices
 |GpuIdentityInstruction result operation _=>source_query_advance(source_case_query shape thread)state result operation
 |_=>if readonly_primitiveb instruction then state else source_drop_loads state end.
Theorem source_primitive_advance_sound:forall iw shape thread state instruction cfg context fuel run env memory local final,
 source_case_scope shape thread context->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context
 (source_primitive_advance iw shape thread state instruction)local final.
Proof.
 intros iw shape thread state instruction cfg context fuel run env memory local final Scope Models Execute.
 destruct instruction;cbn[source_primitive_advance].
 all:try solve[eapply source_scalar_advance_sound;[eapply source_case_scope_bounds;exact Scope|exact Models|exact Execute]].
 all:try solve[eapply source_load_advance_sound;[exact Models|exact Execute]].
 all:try solve[eapply source_query_advance_sound;[exact(source_case_query_sound shape thread)|exact Scope|exact Models|exact Execute]].
 all:try solve[eapply source_drop_loads_frame;[exact Models|eapply structured_instruction_preserves_existing;exact Execute]].
 all:assert(Same:final=memory)by(eapply readonly_primitive_memory;[|exact Execute];reflexivity);subst final;
 eapply source_scalar_frame;[exact Models|eapply structured_instruction_preserves_existing;exact Execute].
Qed.
Fixpoint source_prefix_advance iw shape thread state instructions:=match instructions with
 |[]=>state|instruction::following=>source_prefix_advance iw shape thread(source_primitive_advance iw shape thread state instruction)following end.
Theorem source_prefix_advance_sound:forall instructions iw shape thread state cfg context fuel env memory remaining local final,
 source_case_scope shape thread context->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context
 (source_prefix_advance iw shape thread state instructions)local final.
Proof.
 induction instructions as[|instruction following IH];intros iw shape thread state cfg context fuel env memory remaining local final Scope Models Execute.
 - cbn[eval_instruction_prefix]in Execute;injection Execute as <- <- <-;exact Models.
 - cbn[eval_instruction_prefix]in Execute.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[next current]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   eapply IH;[exact Scope| |exact Execute];eapply source_primitive_advance_sound;[exact Scope|exact Models|exact Step].
Qed.
