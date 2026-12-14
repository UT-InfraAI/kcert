(** The finite candidate package constructs the actual owned phase producer.
    The caller supplies the original buffers and values under the same schema. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory KernelArguments StaticAttributions PhaseAdmission NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotForm correspondence.CanonicalPostSyntax.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceAdmission NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OwnedBooleanPhaseFactory.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
Import ListNotations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_candidate := (checked_original_parallel_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_events := (parallel_candidate_events (product_cap:=product_cap)).
Local Notation parallel_candidate_index := (parallel_candidate_index (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_left := (parallel_candidate_left (product_cap:=product_cap)).
Local Notation parallel_candidate_post := (parallel_candidate_post (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_right := (parallel_candidate_right (product_cap:=product_cap)).
Local Notation parallel_candidate_signature := (parallel_candidate_signature (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_candidate_writer := (parallel_candidate_writer (product_cap:=product_cap)).
Definition original_parallel_owned_stage target session bound(initialized:compiled_halfdot_initialization target session bound)lanes source
 (candidate:checked_original_parallel_candidate target session bound initialized lanes source):
 admitted_owned_source_stage target(session_original _ session)(session_selector _ session)(session_schema _ session)
 (SerialSourceStage(session_admission _ session))source(session_selector _ session)(original_parallel_shape target session bound initialized lanes).
Proof.
 refine{|owned_stage_preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate;
 owned_stage_parameter_preservation:=parallel_candidate_signature _ _ _ _ _ _ candidate|}.
 intros input invocation Caller Prepared.
 set(preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate)in *.
 set(shape:=original_parallel_shape target session bound initialized lanes)in *.
 set(plan:=owned_preparation_candidate _ _ _ _ preparation).
 set(kernel:=owned_preparation_kernel _ _ _ _ preparation).
 assert(Domain:owned_source_callers target source(session_selector _ session)shape(session_schema _ session)preparation input).
 { apply(proj1(owned_source_domain_transport target(session_original _ session)(session_selector _ session)(session_schema _ session)
 (SerialSourceStage(session_admission _ session))source(session_selector _ session)shape preparation
 (parallel_candidate_signature _ _ _ _ _ _ candidate)input));exact Caller. }
 destruct(owned_source_prepared_owned_initial target source(session_selector _ session)shape preparation input invocation Prepared)
 as(Finite&Global&Initialized).
 destruct Domain as(values&entries&Input&Contract&Globals);subst input.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd(decoded_function_parameters kernel))
 (session_schema _ session)values entries)in Contract.
 cbn[input_values input_caller]in Finite,Global,Initialized.
 assert(Length:length(decoded_function_parameters kernel)=length values).
 { destruct Contract as[Types Rest];pose proof(Forall2_length Types)as Equal;rewrite length_map in Equal;exact Equal. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 unfold initialize_owned_candidate in Initialized.
 eapply(finite_owned_boolean_phase_source(baseline_settings target shape)(decoded_function_attributions kernel)
 (owned_candidate_scratch _ _ _ plan)entries(realize_owned_candidate _ _ _ plan entries Finite Global)
 (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))(decoded_function_parameters kernel)
 values(session_schema _ session)arguments(parallel_candidate_initial_facts _ _ _ _ _ _ candidate)(parallel_candidate_syntax _ _ _ _ _ _ candidate)lanes
 (parallel_candidate_entry _ _ _ _ _ _ candidate)(prepared_initial invocation)
 (half_dot_prefix(nested_dot_form _ _ _ _(initialized_nested_site _ _ _ initialized)))
 (parallel_candidate_protocol _ _ _ _ _ _ candidate)
 (parallel_post_roles(initialized_nested_site _ _ _ initialized)(parallel_candidate_syntax _ _ _ _ _ _ candidate)lanes)
 (parallel_candidate_post _ _ _ _ _ _ candidate)
 (parallel_original_root(initialized_nested_site _ _ _ initialized))(parallel_original_row(initialized_nested_site _ _ _ initialized))
 (parallel_original_row_setup(initialized_nested_site _ _ _ initialized))(parallel_original_column(initialized_nested_site _ _ _ initialized))
 (nested_dot_prefix _ _ _ _(initialized_nested_site _ _ _ initialized))
 (original_parallel_extra(initialized_nested_site _ _ _ initialized)(parallel_candidate_syntax _ _ _ _ _ _ candidate))
 (parallel_candidate_index _ _ _ _ _ _ candidate)(parallel_candidate_left _ _ _ _ _ _ candidate)(parallel_candidate_right _ _ _ _ _ _ candidate)
 (original_parallel_columns _ _ _ initialized)
 (admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))
 (admitted_source_output_extent _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))
 (parallel_candidate_writer _ _ _ _ _ _ candidate)(parallel_candidate_events _ _ _ _ _ _ candidate));
 [exact Contract|exact Attached|exact Initialized].
Defined.
Definition original_parallel_execution_stage target session bound initialized lanes source candidate:
 checked_execution_stage target source(session_selector _ session)(session_schema _ session):=
 OwnedExecutionStage(session_original _ session)(session_selector _ session)(SerialSourceStage(session_admission _ session))
 (original_parallel_shape target session bound initialized lanes)(original_parallel_owned_stage target session bound initialized lanes source candidate).
Theorem original_parallel_execution_signature:forall target session bound initialized lanes source candidate,
 execution_stage_parameters target(session_original _ session)(session_selector _ session)(session_schema _ session)
 (ExistingExecutionStage(SerialSourceStage(session_admission _ session)))=
 execution_stage_parameters _ _ _ _(original_parallel_execution_stage target session bound initialized lanes source candidate).
Proof. intros;symmetry;exact(parallel_candidate_signature _ _ _ _ _ _ candidate). Qed.
Theorem original_parallel_execution_original_domain:forall target session bound initialized lanes source candidate input,
 execution_stage_callers _ _ _ _(original_parallel_execution_stage target session bound initialized lanes source candidate)input<->
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input.
Proof. reflexivity. Qed.
Theorem original_parallel_execution_complete:forall target session bound initialized lanes source candidate input,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 exists final,execution_stage_outcome _ _ _ _(original_parallel_execution_stage target session bound initialized lanes source candidate)input final.
Proof. intros;apply execution_stage_outcome_exists;exact H. Qed.

End CapacityProductCap.
