(** Shared exact arithmetic transport inside compiler-owned GPU stages. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Barrier Trace Progress AttributedInvocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax contextual.ContextualRewriteAdmission rewrite.RewriteFactFlow rewrite.RewriteFactCollective.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Framework Require Import OwnedPureTransport.
Section Transport.
Context target original original_selector schema
 (previous:checked_source_stage target original original_selector schema)
 first selector shape
 (before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second(after:owned_source_preparation target second selector shape)(rule:pure_rewrite_map)(systems:forall iw,rewrite_fact_system rule iw).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Interface:decoded_kernel_interface(owned_preparation_kernel _ _ _ _ old)=
 decoded_kernel_interface(owned_preparation_kernel _ _ _ _ after).
Hypothesis Body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))=
 pure_region rule(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old))).
Hypothesis Checked:forall iw,rewrite_flow_check(systems iw)(rewrite_empty _ _ (systems iw))
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old)))=true.
Theorem owned_contextual_initial_flow:forall input invocation,
 owned_stage_prepare _ _ _ _ _ _ _ _ before input=Returned invocation->
 rewrite_state_flow systems(prepared_initial invocation).
Proof.
 intros input invocation Prepared.
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ Prepared)as[Kernel _].
 destruct(prepare_source_invocation_origin _ _ _ _ _ Prepared)as[_[_[_[_[Init _]]]]].
 rewrite Kernel in Init;fold old in Init;eapply rewrite_attributed_initial_flow;[apply Checked|exact Init].
Qed.
Let Parameters:=owned_pure_parameters _ _ _ _ _ _ _ _ before second after Interface.
Let Inputs:=owned_pure_inputs _ _ _ _ _ _ _ _ before second after Interface.
Let Initials:=owned_pure_initials _ _ _ _ _ _ _ _ before second after rule Interface Body.
Definition transport_owned_contextual_stage:
 admitted_owned_source_stage target original original_selector schema previous second selector shape.
Proof.
 refine{|owned_stage_preparation:=after;owned_stage_parameter_preservation:=
 eq_trans(eq_sym Parameters)(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ before);
 owned_stage_phase_producer:=_|}.
 intros input invocation Caller Initialized.
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 rewrite(Initials _ _ _ Prepared Initialized).
 exact(contextual_phase_certificate rule _
 (rewrite_reachable_head_laws systems _(owned_contextual_initial_flow _ _ Prepared))
 (owned_stage_certificate _ _ _ _ _ _ _ _ before _ _ Caller Prepared)).
Defined.
Theorem transport_owned_contextual_outcome:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->
 owned_stage_outcome _ _ _ _ _ _ _ _ transport_owned_contextual_stage input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 intros input memory Caller[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
 destruct(owned_stage_initialization _ _ _ _ _ _ _ _ before input Caller)as[prior Prepared].
 change(owned_source_prepare _ _ _ _ after input=Returned invocation)in Initialized.
 rewrite(Initials _ _ _ Prepared Initialized)in Run.
 destruct(contextual_trace_original rule _ _ _ _
 (rewrite_reachable_head_laws systems _(owned_contextual_initial_flow _ _ Prepared))Run)as[original_final[OriginalRun Equal]];subst final.
 exists prior,schedule,original_final,events;split;[exact Prepared|];split;[exact OriginalRun|];split.
 - apply(contextual_collective_finished rule);exact Finished.
 - unfold owned_stage_result_memory,owned_stage_input in *.
   change(Kcert.Spec.machine.MemoryEquivalence.byte_memory_equiv
    (caller_result input(collective_memory(retire_invocation(pure_state rule original_final)
     (input_instances(owned_source_input _ _ _ _ after input)))))memory)in Result.
   fold old;rewrite Inputs;exact Result.
Qed.
End Transport.
