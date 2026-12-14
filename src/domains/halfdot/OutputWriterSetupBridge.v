(** Actual extra setup extends the source parent and retains its output writer
    capability. The exact source coordinates come from the earlier source
    parent prefix. The tracked output index is still absent after setup. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.IndexProvenance prefix.PrefixExecution execution.RuntimeResultReadFrames execution.StructuredBindingFrame execution.StructuredControlFrame readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
Lemma output_writer_prefix_following_scope:forall prefix following root,
 structured_region_part(fold_right RegionDo following prefix)root->structured_region_part following root.
Proof.
 induction prefix as[|instruction rest IH];intros following root Part;[exact Part|].
 apply IH;eapply structured_region_part_next;exact Part.
Qed.
Theorem actual_extra_setup_retains_output_writer_environment:forall prefix fuel iw cfg context first memory remaining local final index left right a b,
 index_writer_environment iw index left right a b first->~In index(runtime_prefix_result_ids prefix)->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->
 index_writer_environment iw index left right a b local.
Proof.
 intros prefix fuel iw cfg context first memory remaining local final index left right a b[Left[Right Tracked]]Absent Execute.
 split;[eapply instruction_prefix_preserves_existing;eassumption|].
 split;[eapply instruction_prefix_preserves_existing;eassumption|].
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Execute index Absent);exact Tracked.
Qed.
Theorem actual_source_parent_extra_setup_writer_control:forall prefix following root fuel iw cfg context first memory remaining local final index left right a b expected types continuation,
 structured_region_part(fold_right RegionDo following prefix)root->
 index_writer_environment iw index left right a b first->~In index(runtime_prefix_result_ids prefix)->
 index_writer_continuation_frame iw index left right a b root continuation->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->
 index_writer_control_frame iw index left right a b root(ThreadRunning expected types following local continuation).
Proof.
 intros prefix following root fuel iw cfg context first memory remaining local final index left right a b expected types continuation Part Env Absent Rest Execute.
 split;[eapply output_writer_prefix_following_scope;exact Part|].
 split;[eapply actual_extra_setup_retains_output_writer_environment;[exact Env|exact Absent|exact Execute]|exact Rest].
Qed.
Theorem certified_source_parent_extra_setup_writer_control:forall iw physical facts root index left right pitch
 (checked:checked_parallel_output_writer facts root index left right pitch)env prefix following fuel cfg context memory remaining local final,
 affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)facts env->env index=None->
 root=fold_right RegionDo following prefix->~In index(runtime_prefix_result_ids prefix)->
 eval_instruction_prefix fuel iw cfg context prefix env memory=Returned(remaining,(local,final))->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root(initial_thread_control following local).
Proof.
 intros iw physical facts root index left right pitch checked env prefix following fuel cfg context memory remaining local final Models Absent Syntax Fresh Execute.
 eapply actual_source_parent_extra_setup_writer_control;
 [rewrite <-Syntax;constructor| |exact Fresh|exact I|exact Execute].
 eapply canonical_parallel_parent_writer_environment;
 [exact Models|exact(output_writer_row_lookup _ _ _ _ _ _ checked)|exact(output_writer_column_lookup _ _ _ _ _ _ checked)|exact Absent].
Qed.
