(** Source-position facts cross actual captures and conservative control entry. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import affine.AffineGpuQueries correspondence.SourceScalarState correspondence.SourcePrimitiveFacts correspondence.SourceBranchCaptureFacts correspondence.SourceCaptureDecode correspondence.SourceCaptureFacts affine.AffineScalarEvaluation correspondence.SourcePointFacts prefix.PrefixExecution execution.RuntimeResultReadFrames execution.IterationFootprints.
Import ListNotations.
Definition source_instruction_advance iw shape thread state instruction:=match decode_source_capture instruction with
 |Some view=>let inner:=source_prefix_advance iw shape thread state(capture_prefix view)in
 match source_export_values(source_drop_loads state)inner(runtime_prefix_result_ids(capture_prefix view))
 (capture_results view)(capture_operands view)with
 |Some after=>after|None=>source_primitive_advance iw shape thread state instruction end
 |None=>source_branch_capture_advance iw shape thread state instruction end.
Theorem source_instruction_advance_sound:forall iw shape thread state instruction cfg context fuel env memory local final,
 source_case_scope shape thread context->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context
 (source_instruction_advance iw shape thread state instruction)local final.
Proof.
 intros iw shape thread state instruction cfg context fuel env memory local final Scope Models Execute.
 unfold source_instruction_advance.
 destruct(decode_source_capture instruction)as[view|]eqn:Capture;[|eapply source_branch_capture_advance_sound;eassumption].
 destruct(source_export_values(source_drop_loads state)(source_prefix_advance iw shape thread state(capture_prefix view))
 (runtime_prefix_result_ids(capture_prefix view))(capture_results view)(capture_operands view))as[after|]eqn:Export;
 [|eapply source_primitive_advance_sound;eassumption].
 destruct(completed_source_capture _ _ _ _ _ _ _ _ _ _ Capture Execute)as[remaining[inner[values[Prefix[Values[Bind Same]]]]]];subst final.
 pose proof(source_prefix_advance_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Scope Models Prefix)as Inner.
 eapply source_export_values_sound;[exact Export| |exact(proj1 Inner)| | |exact Values|exact Bind].
 - eapply source_drop_loads_frame;[exact Models|intros id held Known;exact Known].
 - intros id Outside;eapply actual_prefix_outside_results;[exact Prefix|exact Outside].
 - intros id held Known;exact Known.
Qed.
Definition source_scalar_point_domain iw shape thread:source_point_domain iw(source_case_scope shape thread):=
 {|point_fact:=source_scalar_state;
 point_models:=fun cfg context state env memory=>source_scalar_models iw(source_case_row context)(source_case_column context)cfg context state env memory;
 point_drop_memory:=source_drop_loads;
 point_drop_memory_sound:=fun cfg context state env memory local final=>source_drop_loads_frame iw(source_case_row context)(source_case_column context)
 cfg context state env memory local final;
 point_advance:=source_instruction_advance iw shape thread;
 point_advance_sound:=fun cfg context state instruction env memory local final fuel=>
 source_instruction_advance_sound iw shape thread state instruction cfg context fuel env memory local final|}.
Definition certify_source_scalar_point iw shape thread path body:=
 certify_source_point iw(source_case_scope shape thread)(source_scalar_point_domain iw shape thread)empty_source_scalar_state path body.
Definition source_scalar_point_table iw shape thread paths body:=
 source_point_table iw(source_case_scope shape thread)(source_scalar_point_domain iw shape thread)empty_source_scalar_state paths body.
Theorem source_scalar_point_from_actual_prefix:forall iw shape thread path body checked cfg context env memory selected local final,
 certify_source_scalar_point iw shape thread path body=Some checked->source_case_scope shape thread context->
 source_region_point iw cfg context path body env memory selected local final->
 selected=point_subject _ _ _ _ _ _ checked/\
 source_scalar_models iw(source_case_row context)(source_case_column context)cfg context(point_output _ _ _ _ _ _ checked)local final.
Proof.
 intros iw shape thread path body checked cfg context env memory selected local final Checked Scope Reach.
 exact(point_at_source _ _ _ _ _ _ checked cfg context env memory selected local final Scope
 (source_scalar_empty_models _ _ _ _ _ _ _)Reach).
Qed.
