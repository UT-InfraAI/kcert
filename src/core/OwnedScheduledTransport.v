(** Shared exact instruction scheduling inside compiler-owned GPU stages. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Barrier Trace Progress StaticScratch AttributedInvocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import scheduling.ScheduledControl scheduling.ScheduledPool scheduling.ScheduledAdmission scheduling.ScheduledInitialization.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Framework Require Import OwnedPureTransport.
Section Transport.
Context target original original_selector schema
 (previous:checked_source_stage target original original_selector schema)
 first selector shape
 (before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second(after:owned_source_preparation target second selector shape).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Interface:decoded_kernel_interface(owned_preparation_kernel _ _ _ _ old)=
 decoded_kernel_interface(owned_preparation_kernel _ _ _ _ after).
Hypothesis Body:scheduled_regions(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old)))
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))).
Let Parameters:=owned_pure_parameters _ _ _ _ _ _ _ _ before second after Interface.
Let Attributions:=owned_pure_attributions _ _ _ _ _ _ _ _ before second after Interface.
Let Inputs:=owned_pure_inputs _ _ _ _ _ _ _ _ before second after Interface.
Theorem owned_scheduled_initials:forall input first_invocation second_invocation,
 owned_stage_prepare _ _ _ _ _ _ _ _ before input=Returned first_invocation->
 owned_source_prepare _ _ _ _ after input=Returned second_invocation->
 scheduled_state(prepared_initial first_invocation)(prepared_initial second_invocation).
Proof.
 intros input first_invocation second_invocation First Second.
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ First)as[FirstKernel _].
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ Second)as[SecondKernel _].
 destruct(prepare_source_invocation_origin _ _ _ _ _ First)as[_[_[_[_[FirstInit _]]]]].
 destruct(prepare_source_invocation_origin _ _ _ _ _ Second)as[_[_[_[_[SecondInit _]]]]].
 rewrite FirstKernel in FirstInit;rewrite SecondKernel in SecondInit.
 fold old in FirstInit;rewrite <-Inputs,<-Parameters,<-Attributions in SecondInit.
 eapply scheduled_attributed_initial;[exact Body|exact FirstInit|exact SecondInit].
Qed.
Definition transport_owned_scheduled_stage:
 admitted_owned_source_stage target original original_selector schema previous second selector shape.
Proof.
 refine{|owned_stage_preparation:=after;owned_stage_parameter_preservation:=
 eq_trans(eq_sym Parameters)(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before);owned_stage_phase_producer:=_|}.
 intros input invocation Caller Initialized.
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 exact(scheduled_phase_certificate _ _(owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Prepared)
 (owned_scheduled_initials _ _ _ Prepared Initialized)).
Defined.
Theorem transport_owned_scheduled_outcome:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ transport_owned_scheduled_stage input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 pose(Initial:=owned_scheduled_initials _ _ _ Prepared Initialized).
 pose(Certificate:=owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Prepared).
 destruct(scheduled_trace_original _(Kcert.Spec.machine.PhaseAdmission.phase_operational _ Certificate)schedule _ _ _ _(ReachInitial _)Initial Run)
 as[source_schedule[original_final[OriginalRun Related]]].
 exists prior,source_schedule,original_final,events;split;[exact Prepared|];split;[exact OriginalRun|];split.
 - apply(proj2(scheduled_collective_finished _ _ Related));exact Finished.
 - unfold owned_stage_result_memory,owned_stage_input in *.
   change(Kcert.Spec.machine.MemoryEquivalence.byte_memory_equiv
    (caller_result input(retire_scratch(collective_memory final)
     (invocation_reservations(input_instances(owned_source_input _ _ _ _ after input)))))memory)in Result.
   change(Kcert.Spec.machine.MemoryEquivalence.byte_memory_equiv
    (caller_result input(retire_scratch(collective_memory original_final)
     (invocation_reservations(input_instances(owned_source_input _ _ _ _ old input)))))memory).
   rewrite Inputs,(scheduled_memory _ _ Related);exact Result.
Qed.
End Transport.
