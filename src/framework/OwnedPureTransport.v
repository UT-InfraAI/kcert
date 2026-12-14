(** Shared exact arithmetic transport inside compiler-owned GPU stages. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Barrier Trace Progress AttributedInvocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax rewrite.PureRewriteAdmission rewrite.PureRewriteInitialization.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
Definition decoded_kernel_interface kernel:=
 (decoded_function_symbol kernel,decoded_function_role kernel,
 decoded_function_parameters kernel,decoded_function_returns kernel,
 decoded_function_attributions kernel,decoded_function_properties kernel,
 decoded_argument_ids(decoded_function_region kernel),decoded_argument_types(decoded_function_region kernel)).
Definition decoded_kernel_interface_eq_dec first second:
 {decoded_kernel_interface first=decoded_kernel_interface second}+{decoded_kernel_interface first<>decoded_kernel_interface second}.
Proof. kdec. Defined.
Section Transport.
Context target original original_selector schema
 (previous:checked_source_stage target original original_selector schema)
 first selector shape
 (before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second(after:owned_source_preparation target second selector shape)(rule:pure_rewrite_map).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Interface:decoded_kernel_interface(owned_preparation_kernel _ _ _ _ old)=
 decoded_kernel_interface(owned_preparation_kernel _ _ _ _ after).
Hypothesis Body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))=
 pure_region rule(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old))).
Lemma owned_pure_parameters:decoded_function_parameters(owned_preparation_kernel _ _ _ _ old)=
 decoded_function_parameters(owned_preparation_kernel _ _ _ _ after).
Proof. unfold decoded_kernel_interface in Interface;injection Interface;intros;assumption. Qed.
Lemma owned_pure_attributions:decoded_function_attributions(owned_preparation_kernel _ _ _ _ old)=
 decoded_function_attributions(owned_preparation_kernel _ _ _ _ after).
Proof. unfold decoded_kernel_interface in Interface;injection Interface;intros;assumption. Qed.
Lemma owned_pure_inputs:forall input,owned_source_input _ _ _ _ old input=owned_source_input _ _ _ _ after input.
Proof. intros;unfold owned_source_input;rewrite owned_pure_attributions;reflexivity. Qed.
Theorem owned_pure_initials:forall input first_invocation second_invocation,
 owned_stage_prepare _ _ _ _ _ _ _ _ before input=Returned first_invocation->
 owned_source_prepare _ _ _ _ after input=Returned second_invocation->
 prepared_initial second_invocation=pure_state rule(prepared_initial first_invocation).
Proof.
 intros input first_invocation second_invocation First Second.
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ First)as[FirstKernel _].
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ Second)as[SecondKernel _].
 destruct(prepare_source_invocation_origin _ _ _ _ _ First)as[_[_[_[_[FirstInit _]]]]].
 destruct(prepare_source_invocation_origin _ _ _ _ _ Second)as[_[_[_[_[SecondInit _]]]]].
 rewrite FirstKernel in FirstInit;rewrite SecondKernel,Body in SecondInit.
 fold old in FirstInit;rewrite <-owned_pure_inputs,<-owned_pure_parameters,<-owned_pure_attributions in SecondInit.
 eapply pure_attributed_initial;[exact FirstInit|exact SecondInit].
Qed.
End Transport.
Section Transport.
Context target original original_selector schema
 (previous:checked_source_stage target original original_selector schema)
 first selector shape
 (before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second(after:owned_source_preparation target second selector shape)(rule:pure_rewrite).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Interface:decoded_kernel_interface(owned_preparation_kernel _ _ _ _ old)=
 decoded_kernel_interface(owned_preparation_kernel _ _ _ _ after).
Hypothesis Body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))=
 pure_region rule(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old))).
Let Parameters:=owned_pure_parameters _ _ _ _ _ _ _ _ before second after Interface.
Let Inputs:=owned_pure_inputs _ _ _ _ _ _ _ _ before second after Interface.
Let Initials:=owned_pure_initials _ _ _ _ _ _ _ _ before second after rule Interface Body.
Definition transport_owned_pure_stage:
 admitted_owned_source_stage target original original_selector schema previous second selector shape.
Proof.
 refine{|owned_stage_preparation:=after;owned_stage_parameter_preservation:=
 eq_trans(eq_sym Parameters)(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before);
 owned_stage_phase_producer:=_|}.
 intros input invocation Caller Initialized.
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 rewrite(Initials _ _ _ Prepared Initialized).
 exact(pure_phase_certificate rule _(owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Prepared)).
Defined.
Theorem transport_owned_pure_outcome:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ transport_owned_pure_stage input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 change(owned_source_prepare _ _ _ _ after input=Returned invocation)in Initialized.
 rewrite(Initials _ _ _ Prepared Initialized)in Run.
 destruct(pure_trace_original rule _ _ _ _ Run)as[original_final[OriginalRun Equal]];subst final.
 exists prior,schedule,original_final,events;split;[exact Prepared|];split;[exact OriginalRun|];split.
 - apply(pure_collective_finished rule);exact Finished.
 - unfold owned_stage_result_memory,owned_stage_input in *.
   change(Kcert.Spec.machine.MemoryEquivalence.byte_memory_equiv
    (caller_result input(collective_memory(retire_invocation(pure_state rule original_final)
     (input_instances(owned_source_input _ _ _ _ after input)))))memory)in Result.
   fold old;rewrite Inputs;exact Result.
Qed.
End Transport.
