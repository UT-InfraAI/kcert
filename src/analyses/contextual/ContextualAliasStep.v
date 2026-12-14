(** Exact facts from a same-yield alias survive its real resume action. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR
 SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import admission.ExactExportFacts admission.AdmissionCertificate.
Import ListNotations.

Theorem exact_alias_yield_actual_step : forall iw cfg context base facts env operands results types resultfacts
 expected following_types following rest memory,
 check_execution_context iw context=Returned tt->
 admission_runtime_operands_check facts operands types=true->
 admission_copy_exports facts results facts operands=Some resultfacts->
 admission_environment_models iw cfg(execution_access_context context)base facts env->
 exists local,
 step_thread iw cfg context(ThreadRunning YieldExit types(RegionEnd YieldExit operands)env
  (ResumeBranch {|resume_exit:=expected;resume_types:=following_types;resume_results:=results;
   resume_region:=following;resume_environment:=env|}rest))memory=
 Returned(ThreadRunning expected following_types following local rest,memory)/\
 admission_environment_models iw cfg(execution_access_context context)base resultfacts local.
Proof.
 intros iw cfg context base facts env operands results types resultfacts expected following_types following rest memory
  Context Typed Copy Models.
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _ Typed Models)as[values[Values Defined]].
 destruct(admission_copy_exports_sound _ _ _ _ _ _ _ _ _ _ _ _ Copy Models Models Values)as[local[Bind Local]].
 exists local;split;[|exact Local].
 unfold step_thread;rewrite Context;cbn[bind_execution exit_eqb];rewrite Values;cbn[bind_execution].
 rewrite(defined_runtime_arguments_checked _ _ _ Defined).
 cbn[resume_continuation resume_parent resume_exit resume_types resume_results resume_region resume_environment bind_execution].
 unfold resume_parent;cbn[resume_environment resume_results resume_exit resume_types resume_region].
 rewrite Bind;reflexivity.
Qed.
