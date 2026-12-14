(** Assemble finite source-bound checks for the actual distributed candidate.
    This package admits the owned phase and checks its components. It is not
    a registered execution transition until complete caller refinement is
    derived from its actual source and collective executions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import SerialInvocation.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory CanonicalPostSyntax OwnedPostDispatch.
From Kcert.Analyses.admission Require Import ValueRegionAdmission.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Forms.distribute_carries Require Import IndependentCarryPublicationReads.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite CarryOutputSource CarryOutputDecode IndependentCarryCandidateCoordinates IndependentCarryReduction IndependentCarryComponents IndependentCarryEntryFamilies IndependentCarryCaptures IndependentCarryProtocolDecode.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanBlockControl.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualCandidate.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let tail_body:=fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column).
Let input_views:=independent_candidate_input_views target session.
Let root:=independent_candidate_root target session bound rows columns site.
Let source_facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _ (carry_site_parent_chain _ _ _ _ _ site).
Let groups:=carry_decoded_groups _ decoded(carry_site_full_tiles _ _ _ _ _ site).

Record checked_independent_candidate_front:={
 independent_front_reduction:independent_reduction;
 independent_front_reduction_checked:checked_independent_reduction bound(carry_column_reduction column)independent_front_reduction;
 independent_front_coordinates:readonly_output_coordinates;
 independent_front_phase:checked_readonly_output_phase target session independent_front_coordinates source;
 independent_front_coordinate_origin:
   propose_independent_candidate_coordinates target session bound rows columns site
     (readonly_phase_syntax _ _ _ _ independent_front_phase)independent_front_reduction=Some independent_front_coordinates
}.
Definition certify_independent_candidate_front:option checked_independent_candidate_front.
Proof.
 destruct(certify_owned_source_preparation target source(session_selector _ session)(independent_candidate_shape lanes rows columns))as[prepared|];[|exact None].
 destruct(describe_parallel_boolean_protocol(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ prepared))))as[syntax|];[|exact None].
 destruct(prepare_independent_reduction bound(carry_column_reduction column))as[[reduction reduction_checked]|];[|exact None].
 destruct(propose_independent_candidate_coordinates target session bound rows columns site syntax reduction)as[coordinates|]eqn:Coordinates;[|exact None].
 destruct(certify_readonly_output_phase target session coordinates source)as[phase|];[|exact None].
 destruct(independent_protocol_syntax_eq_dec syntax(readonly_phase_syntax _ _ _ _ phase))as[Same|Different];[|exact None].
 assert(Origin:propose_independent_candidate_coordinates target session bound rows columns site
   (readonly_phase_syntax _ _ _ _ phase)reduction=Some coordinates)by(rewrite <-Same;exact Coordinates).
 exact(Some{|independent_front_reduction:=reduction;independent_front_reduction_checked:=reduction_checked;
   independent_front_coordinates:=coordinates;independent_front_phase:=phase;independent_front_coordinate_origin:=Origin|}).
Defined.
Definition independent_front_syntax(front:checked_independent_candidate_front):=
 readonly_phase_syntax _ _ _ _(independent_front_phase front).
Definition independent_front_facts(front:checked_independent_candidate_front):=
 boolean_protocol_setup_facts _ _ _ _ _ _(readonly_phase_protocol _ _ _ _(independent_front_phase front)).
Definition independent_capture_split:=S(S(List.length(independent_candidate_parent target session bound rows columns site))).
Definition independent_capture_before(front:checked_independent_candidate_front):=
 firstn independent_capture_split(protocol_setup(independent_front_syntax front)).
Definition independent_capture_program(front:checked_independent_candidate_front):=
 skipn independent_capture_split(protocol_setup(independent_front_syntax front)).
Definition independent_front_roles(front:checked_independent_candidate_front):=
 independent_inferred_worker_roles(source_contract_index target)lanes
   (protocol_partial_view_id(independent_front_syntax front))(independent_capture_program front).
Definition independent_front_controlb(front:checked_independent_candidate_front):=
 let syntax:=independent_front_syntax front in let roles:=independent_front_roles front in
 Nat.eqb(protocol_induction_id syntax)(independent_worker_induction roles)&&
 Nat.eqb(protocol_partial_argument syntax)(independent_worker_carry roles)&&
 Nat.eqb(protocol_validity_argument syntax)(independent_worker_bookkeeping roles)&&
 Nat.eqb(protocol_partial_initial syntax)(carry_column_seed column)&&
 source_lane_literalb(independent_capture_program front)Index(protocol_upper_id syntax)groups&&
 source_lane_literalb(independent_capture_program front)(Integer W1)(protocol_validity_initial syntax)1.
Definition independent_front_leader(front:checked_independent_candidate_front):=
 postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(readonly_phase_post _ _ _ _(independent_front_phase front))).
Definition independent_expected_leader(front:checked_independent_candidate_front):=
 fold_right RegionDo(carry_column_reduction column)
 (independent_partial_read_program(protocol_partial_view_id(independent_front_syntax front))
   (protocol_partial_view_id(independent_front_syntax front)+64)%nat 0
   (independent_candidate_final_ids target session bound rows columns site)).

Record checked_independent_carry_candidate:={
 independent_candidate_front:checked_independent_candidate_front;
 independent_candidate_full_entries:checked_independent_entry_family bound input_views root
   (carry_column_loop_body column)(carry_column_induction column)(carry_column_arguments column)
   (protocol_local_body(independent_front_syntax independent_candidate_front))(independent_front_roles independent_candidate_front)
   source_facts(independent_front_facts independent_candidate_front)
   (carry_column_induction column::carry_column_arguments column)lanes;
 independent_candidate_tail_facts:admission_facts;
 independent_candidate_full_instruction:contextual_instruction_admission(source_contract_index target)(launch_context_scope serial_launch_shape)
   source_facts(carry_column_instruction column);
 independent_candidate_tail_binding:contextual_instruction_next _ _ _ _ independent_candidate_full_instruction=independent_candidate_tail_facts;
 independent_candidate_tail_entries:checked_independent_entry_family bound input_views root tail_body
   (carry_column_upper column)(firstn tail_count(carry_column_results column))
   (protocol_local_body(independent_front_syntax independent_candidate_front))(independent_front_roles independent_candidate_front)
   independent_candidate_tail_facts(independent_front_facts independent_candidate_front)[]tail_count;
 independent_candidate_capture_prefix:checked_readonly_primitive_prefix(source_contract_index target)
   (launch_context_scope(readonly_output_shape(independent_front_coordinates independent_candidate_front)))
   (readonly_phase_initial_facts _ _ _ _(independent_front_phase independent_candidate_front))(independent_capture_before independent_candidate_front);
 independent_candidate_captures:checked_independent_worker_captures(source_contract_index target)
   (protocol_tid_id(independent_front_syntax independent_candidate_front))lanes(independent_front_roles independent_candidate_front)
   (readonly_primitive_final_facts _ _ _ _ independent_candidate_capture_prefix)(independent_capture_program independent_candidate_front);
 independent_candidate_control:independent_front_controlb independent_candidate_front=true;
 independent_candidate_stride:admission_lookup(independent_front_facts independent_candidate_front)
   (protocol_stride_id(independent_front_syntax independent_candidate_front))=Some(AdmissionIndex(Z.of_nat lanes)(Z.of_nat lanes+1));
 independent_candidate_leader_origin:independent_front_leader independent_candidate_front=independent_expected_leader independent_candidate_front
}.
Definition certify_independent_carry_candidate:option checked_independent_carry_candidate.
Proof.
 destruct certify_independent_candidate_front as[front|];[|exact None].
 pose(syntax:=independent_front_syntax front);pose(roles:=independent_front_roles front);pose(worker_facts:=independent_front_facts front).
 destruct(certify_independent_entry_family bound input_views root(carry_column_loop_body column)(carry_column_induction column)
   (carry_column_arguments column)(protocol_local_body syntax)roles source_facts worker_facts
   (carry_column_induction column::carry_column_arguments column)lanes)as[Full|];[|exact None].
 destruct(certify_contextual_value_instruction(source_contract_index target)serial_launch_shape source_facts(carry_column_instruction column))as[FullInstruction|];[|exact None].
 pose(tail_facts:=contextual_instruction_next _ _ _ _ FullInstruction).
 destruct(certify_independent_entry_family bound input_views root tail_body(carry_column_upper column)
   (firstn tail_count(carry_column_results column))(protocol_local_body syntax)roles tail_facts worker_facts[]tail_count)as[Tail|];[|exact None].
 pose(shape:=readonly_output_shape(independent_front_coordinates front)).
 destruct(certify_readonly_primitive_prefix(source_contract_index target)(launch_context_scope shape)
   (certify_contextual_launch_instruction(source_contract_index target)shape)
   (readonly_phase_initial_facts _ _ _ _(independent_front_phase front))(independent_capture_before front))as[Prefix|];[|exact None].
 destruct(certify_independent_worker_captures(source_contract_index target)(protocol_tid_id syntax)lanes roles
   (readonly_primitive_final_facts _ _ _ _ Prefix)(independent_capture_program front))as[Captures|];[|exact None].
 destruct(independent_front_controlb front)eqn:Control;[|exact None].
 destruct(admission_lookup worker_facts(protocol_stride_id syntax))as[stride_fact|]eqn:Stride;[|exact None].
 destruct(admission_fact_eq_dec stride_fact(AdmissionIndex(Z.of_nat lanes)(Z.of_nat lanes+1)))as[StrideValue|Different];[subst stride_fact|exact None].
 destruct(structured_region_eq_dec(independent_front_leader front)(independent_expected_leader front))as[Leader|Different];[|exact None].
 exact(Some{|independent_candidate_front:=front;independent_candidate_full_entries:=Full;
   independent_candidate_tail_facts:=tail_facts;independent_candidate_full_instruction:=FullInstruction;independent_candidate_tail_binding:=eq_refl;independent_candidate_tail_entries:=Tail;
   independent_candidate_capture_prefix:=Prefix;independent_candidate_captures:=Captures;independent_candidate_control:=Control;
   independent_candidate_stride:=Stride;independent_candidate_leader_origin:=Leader|}).
Defined.
End ActualCandidate.

End OutputProfile.
