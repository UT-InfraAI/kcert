(** Recover dynamic group/shift captures from the actual complete worker
    setup. Before-capture facts come from real prefix admission, and the lane
    binding comes from the real setup result. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixHistory PrefixExecution.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import ActualPrimitivePrefixFacts.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import LaneCapturePrograms.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryCaptures.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_complete_independent_worker_capture_setup:forall iw scope facts before tid lanes roles instructions
 (prefix:checked_readonly_primitive_prefix iw scope facts before)
 (captures:checked_independent_worker_captures iw tid lanes roles(readonly_primitive_final_facts _ _ _ _ prefix)instructions)
 lane cfg context base origin memory setup,
 (lanes<=1024)%nat->(lane<lanes)%nat->scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts origin->
 memory_initialized_extension base memory->
 forallb pure_prefix_instruction before=true->
 result_ids_disjointb[tid](runtime_prefix_result_ids instructions)=true->
 setup tid=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 eval_pure_prefix iw context(before++instructions)origin=Returned setup->
 setup(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))/\
 setup(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))/\
 setup(independent_worker_width roles)=Some(ScalarBinding(Bits Index(Z.of_nat lanes)))/\
 setup(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32)).
Proof.
 intros iw scope facts before tid lanes roles instructions prefix captures lane cfg context base origin memory setup
 Lanes Lane Scope Context Models Initialized BeforePure TidFrame Tid Setup.
 rewrite pure_prefix_append in Setup.
 destruct(eval_pure_prefix iw context before origin)as[after_before|reason| |reason|reason]eqn:Before;
 cbn[bind_execution]in Setup;try discriminate.
 assert(BeforeRun:eval_instruction_prefix(length before+0)iw cfg context before origin memory=
   Returned(0%nat,(after_before,memory))).
 { eapply pure_prefix_history_actual_prefix;[exact BeforePure|exact Context|exact Before]. }
 destruct(actual_checked_readonly_primitive_prefix_facts _ _ _ _ prefix cfg context base origin memory
   (length before+0)0 after_before memory Scope Context Models Initialized BeforeRun)as[BeforeModels Extension].
 destruct(scalar_capture_prefix_properties _ (independent_capture_scalar _ _ _ _ _ _ captures))as[CapturePure Rest].
 assert(CaptureRun:eval_instruction_prefix(length instructions+0)iw cfg context instructions after_before memory=
   Returned(0%nat,(setup,memory))).
 { eapply pure_prefix_history_actual_prefix;[exact CapturePure|exact Context|exact Setup]. }
 assert(BeforeTid:after_before tid=Some(ScalarBinding(Bits Index(Z.of_nat lane)))).
 { rewrite <-(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ CaptureRun tid
     (result_ids_disjointb_sound _ _ TidFrame tid ltac:(left;reflexivity)));exact Tid. }
 destruct(actual_independent_worker_captures _ _ _ _ _ _ captures lane cfg context base after_before memory
   (length instructions+0)0 setup memory Lanes Lane Context BeforeModels BeforeTid CaptureRun)as[Group[Shift[Width[Elements Memory]]]].
 auto.
Qed.

End OutputProfile.
