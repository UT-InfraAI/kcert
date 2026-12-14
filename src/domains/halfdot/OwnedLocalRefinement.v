(** A checked local replacement preserves the complete caller memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref KernelArguments StaticAttributions PhaseAdmission NormalizedInvocation Interleaving Barrier SourceInitialization.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotForm contextual.ContextualAdmission correspondence.OriginalInputOutputEvents admission.PrimitivePrefixAdmissionControl.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceAdmission NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax OriginalParallelCandidate ParallelPhaseCandidate ParallelPhaseOwnedStage.
From Kcert.Framework Require Import OwnedPureTransport OwnedControlInitialization OwnedCommonCut.
From Kcert.Domains.halfdot Require Import OriginalFiniteOwnedEventRoles.
From Kcert.Analyses Require Import publication.OwnedLocalPublication.
From Kcert.Analyses Require Import rewrite.LocalReplacement.
Import ListNotations.
Section Refinement.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable first:normalized_module.
Variable before_candidate:checked_parallel_phase_candidate target session bound initialized lanes first.
Variable second:normalized_module.
Variable after_candidate:checked_parallel_phase_candidate target session bound initialized lanes second.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let iw:=source_contract_index target.
Let before:=parallel_phase_owned_stage target session bound initialized lanes first before_candidate.
Let after:=parallel_phase_owned_stage target session bound initialized lanes second after_candidate.
Let old:=phase_candidate_preparation _ _ _ _ _ _ before_candidate.
Let new:=phase_candidate_preparation _ _ _ _ _ _ after_candidate.
Let old_kernel:=owned_preparation_kernel _ _ _ _ old.
Let new_kernel:=owned_preparation_kernel _ _ _ _ new.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ before_candidate.
Let next_syntax:=phase_candidate_syntax _ _ _ _ _ _ after_candidate.
Let checked:=phase_candidate_protocol _ _ _ _ _ _ before_candidate.
Let operand_prefix:=half_dot_prefix(nested_dot_form _ _ _ _(initialized_nested_site _ _ _ initialized)).
Variable local_checked:checked_local_replacement iw(launch_context_scope shape)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))
 (boolean_protocol_local syntax)(boolean_protocol_local next_syntax).
Hypothesis Interface:decoded_kernel_interface old_kernel=decoded_kernel_interface new_kernel.
Hypothesis Body:decoded_body(decoded_function_region new_kernel)=
 fold_right RegionDo(RegionDo(boolean_protocol_local next_syntax)(boolean_protocol_suffix syntax))(protocol_setup syntax).
Theorem local_owned_refinement:forall input memory,
 owned_stage_callers _ _ _ _ _ _ _ _ before input->owned_stage_outcome _ _ _ _ _ _ _ _ after input memory->
 owned_stage_outcome _ _ _ _ _ _ _ _ before input memory.
Proof.
 eapply owned_common_cut_refinement.
 intros input first_invocation second_invocation Caller Prepared InitializedAfter.
 pose proof(owned_interface_initial_controls _ _ _ _ _ _ _ _ before second new Interface input first_invocation second_invocation Prepared InitializedAfter)as Pair.
 set(plan:=owned_preparation_candidate _ _ _ _ old).
 assert(Domain:owned_source_callers target first(session_selector _ session)shape(session_schema _ session)old input).
 { apply(proj1(owned_source_domain_transport target(session_original _ session)(session_selector _ session)(session_schema _ session)
 (SerialSourceStage(session_admission _ session))first(session_selector _ session)shape old
 (phase_candidate_signature _ _ _ _ _ _ before_candidate)input));exact Caller. }
 destruct(owned_source_prepared_owned_initial target first(session_selector _ session)shape old input first_invocation Prepared)as(Finite&Global&Initialized).
 destruct Domain as(values&entries&Input&Contract&Globals);subst input.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd(decoded_function_parameters old_kernel))
 (session_schema _ session)values entries)in Contract.
 cbn[input_values input_caller]in Finite,Global,Initialized.
 assert(Length:length(decoded_function_parameters old_kernel)=length values).
 { destruct Contract as[Types Rest];pose proof(Forall2_length Types)as Equal;rewrite length_map in Equal;exact Equal. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 unfold initialize_owned_candidate in Initialized.
 destruct(owned_preparation_static_facts _ _ _ _ old)as[Unique[Types[Target[Barriers Entry]]]].
 apply Bool.andb_true_iff in Barriers as[BarrierAnd Sites];apply Bool.andb_true_iff in BarrierAnd as[Capabilities Regions].
 destruct(finite_owned_boolean_phase_certificate_and_event_roles settings(decoded_function_attributions old_kernel)
 (owned_candidate_scratch _ _ _ plan)entries(realize_owned_candidate _ _ _ plan entries Finite Global)
 (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region old_kernel))(decoded_function_parameters old_kernel)
 values(session_schema _ session)arguments(phase_candidate_initial_facts _ _ _ _ _ _ before_candidate)syntax lanes
 (phase_candidate_entry _ _ _ _ _ _ before_candidate)(prepared_initial first_invocation)
 operand_prefix checked
 (parallel_post_roles(initialized_nested_site _ _ _ initialized)syntax lanes)(phase_candidate_post _ _ _ _ _ _ before_candidate)
 (parallel_original_root(initialized_nested_site _ _ _ initialized))(parallel_original_row(initialized_nested_site _ _ _ initialized))
 (parallel_original_row_setup(initialized_nested_site _ _ _ initialized))(parallel_original_column(initialized_nested_site _ _ _ initialized))
 (nested_dot_prefix _ _ _ _(initialized_nested_site _ _ _ initialized))(original_parallel_extra(initialized_nested_site _ _ _ initialized)syntax)
 (phase_candidate_index _ _ _ _ _ _ before_candidate)(phase_candidate_left _ _ _ _ _ _ before_candidate)(phase_candidate_right _ _ _ _ _ _ before_candidate)
 (original_parallel_columns _ _ _ initialized)(admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))
 (admitted_source_output_extent _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))
 (phase_candidate_writer _ _ _ _ _ _ before_candidate)(phase_candidate_events _ _ _ _ _ _ before_candidate)Contract Attached Initialized)
 as[Phase[output[OutputBinding[OutputArgument[Element[Space[Offset[Extents[Strides Roles]]]]]]]]].
 eapply(actual_owned_local_publication_common_cut settings(decoded_function_attributions old_kernel)(owned_candidate_scratch _ _ _ plan)entries
 (realize_owned_candidate _ _ _ plan entries Finite Global)(baseline_barriers(selected_contract target))
 (decoded_body(decoded_function_region old_kernel))(decoded_function_parameters old_kernel)values(session_schema _ session)arguments
 (phase_candidate_initial_facts _ _ _ _ _ _ before_candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ before_candidate)
 (prepared_initial first_invocation)operand_prefix checked
 (original_input_allocation_ids(decoded_function_parameters old_kernel)values operand_prefix)
 (view_allocation output)(fun block=>Z.of_N block)(N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked))
 Contract Attached Initialized Capabilities ltac:(apply Nat.le_refl)Roles(decoded_body(decoded_function_region new_kernel))(prepared_initial second_invocation)Pair
 (boolean_protocol_local next_syntax)local_checked Body).
Qed.
End Refinement.
