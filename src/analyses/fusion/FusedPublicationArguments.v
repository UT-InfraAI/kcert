(** Bind original publication scopes to the generated joint-loop results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram execution.ScopedPairedRegion execution.ScopedReadonlyLoopFusion publication.ScopedFusionPublication base.BoundedEnvironment prefix.InferredPrefixTrail prefix.CompleteFusedPrefix scheduling.WorkgroupMemoryContext scheduling.WorkgroupScopedThread scheduling.ThreadFragmentContext execution.TerminalValueLoopExecution.
From Kcert.Analyses Require Import fusion.FusedStaticLoop.
Import ListNotations.
Theorem fusion_publication_source_arguments:forall member parent local final static out,
 bind_runtime_values parent(fusion_member_capture_ids member)static=Returned local->
 bind_runtime_values local(fusion_member_results member)out=Returned final->
 bind_runtime_values parent(fusion_member_capture_ids member++fusion_member_results member)(static++out)=Returned final.
Proof. intros member parent local final static out Bind Results.
 assert(Length:length(fusion_member_capture_ids member)=length static).
 { symmetry;eapply lookup_bindings_length;eapply successful_runtime_results_readback;exact Bind. }
 rewrite(fusion_bind_runtime_values_append _ _ Length),Bind;exact Results. Qed.
Theorem fusion_joint_publication_readback:forall bound phase iw candidate out first second,
 runtime_arguments_check iw(fusion_member_types(fusion_phase_first phase))first=true->
 bind_runtime_values candidate
 (fusion_ids_first_results(fusion_phase_ids bound phase)++fusion_ids_second_results(fusion_phase_ids bound phase))(first++second)=Returned out->
 lookup_bindings out(fusion_ids_first_results(fusion_phase_ids bound phase))=Returned first/\
 lookup_bindings out(fusion_ids_second_results(fusion_phase_ids bound phase))=Returned second.
Proof. intros bound phase iw candidate out first second First Bind.
 eapply lookup_bindings_partition;[|eapply successful_runtime_results_readback;exact Bind].
 unfold fusion_phase_ids,allocate_fusion_program_ids;cbn[fusion_ids_first_results];rewrite length_seq;
 exact(runtime_arguments_length _ _ _ First). Qed.
Theorem generated_member_publication_plan:forall fuel bound truth member exported results iw cfg context
 parent source_local source_after candidate static out memory final,
 scoped_publication_checksb bound(fusion_member_capture_ids member++fusion_member_results member)
 (fusion_member_capture_types member++fusion_member_types member)(fusion_member_suffix member)=true->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix member)=true->
 fragment_void_rootb YieldExit(fusion_member_suffix member)=true->
 memory_nonprivate_domains memory->check_execution_context iw context=Returned tt->
 environments_agree_below bound parent candidate->
 bind_runtime_values parent(fusion_member_capture_ids member)static=Returned source_local->
 bind_runtime_values source_local(fusion_member_results member)out=Returned source_after->
 runtime_arguments_check iw(fusion_member_capture_types member)static=true->
 runtime_arguments_check iw(fusion_member_types member)out=true->
 lookup_bindings candidate exported=Returned static->lookup_bindings candidate results=Returned out->
 lookup_scalar candidate truth=Returned(Bits(Integer W1)1%Z)->
 eval_region_in_context fuel iw cfg context YieldExit[](fusion_member_suffix member)source_after memory=Returned([],final)->
 exists events,source_publication_plan bound truth iw cfg context candidate memory final
 (fusion_member_publication truth member exported results)events/\
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_member_suffix member)source_after FinishThread)memory ThreadFinished final events.
Proof.
 intros fuel bound truth member exported results iw cfg context parent source_local source_after candidate static out memory final
 Check Scoped Void Domains Context Agree Bind Results StaticTyped OutTyped StaticLookup OutLookup Truth Suffix.
 assert(Execute:thread_execution iw cfg context(ThreadRunning YieldExit[](fusion_member_suffix member)source_after FinishThread)memory ThreadFinished final).
 { eapply eval_region_thread_execution;[exact Suffix|reflexivity]. }
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ Execute)as[events Path].
 exists events;split;[|exact Path];unfold fusion_member_publication;econstructor;
 [exact Check|exact Scoped|exact Void|exact Domains|exact Agree|
 eapply fusion_publication_source_arguments;[exact Bind|exact Results]|exact Truth|
 eapply runtime_lookup_append;[exact StaticLookup|exact OutLookup]|
 eapply runtime_types_append;[exact StaticTyped|exact OutTyped]|exact Path].
Qed.
