(** Completion and race freedom for readonly workers followed by shared
    publication and one guarded point output. This is phase admission only;
    arithmetic refinement to the original source is a separate obligation. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory KernelArguments StaticAttributions NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.admission Require Import ArgumentAdmission OwnedAttributionAdmission AdmissionCertificate.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalPostSyntax CanonicalPostFactory.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanBlockControl OwnedBooleanEntryFactory.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup OwnedBooleanEventSourceFactory OwnedBooleanPhaseFactory OriginalParallelSyntax.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition readonly_parameter_eq_dec (first second:nat*runtime_type) : {first=second}+{first<>second}.
Proof. kdec. Defined.

Record readonly_output_coordinates := {
 readonly_output_shape:launch_shape;
 readonly_output_extent:Z;
 readonly_output_input_scope:list structured_instruction;
 readonly_output_root:list structured_instruction;
 readonly_output_row:nat;
 readonly_output_row_setup:list structured_instruction;
 readonly_output_column:nat;
 readonly_output_prefix:list structured_instruction;
 readonly_output_extra:list structured_instruction;
 readonly_output_roles:canonical_post_roles;
 readonly_output_index:nat;
 readonly_output_left:nat;
 readonly_output_right:nat;
 readonly_output_pitch:Z;
 readonly_output_position:nat;
 readonly_output_storage_extent:Z
}.

Section Candidate.
Variable target:baseline_target.
Variable session:source_session target.
Variable coordinates:readonly_output_coordinates.
Variable source:normalized_module.
Let shape:=readonly_output_shape coordinates.
Let settings:=baseline_settings target shape.
Let iw:=source_contract_index target.
Let input_scope:=readonly_output_input_scope coordinates.
Let roles:=readonly_output_roles coordinates.
Record checked_readonly_output_phase := {
 readonly_phase_preparation:owned_source_preparation target source (session_selector _ session) shape;
 readonly_phase_signature:decoded_function_parameters (owned_preparation_kernel _ _ _ _ readonly_phase_preparation)=
   source_stage_parameters _ _ _ _ (SerialSourceStage (session_admission _ session));
 readonly_phase_initial_facts:admission_facts;
 readonly_phase_syntax:boolean_block_protocol_syntax;
 readonly_phase_entry:checked_owned_boolean_entry settings
   (decoded_function_attributions (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   (decoded_function_parameters (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   (session_schema _ session) readonly_phase_initial_facts readonly_phase_syntax (readonly_output_extent coordinates);
 readonly_phase_protocol:checked_boolean_block_protocol iw (launch_context_scope shape) readonly_phase_initial_facts
   (decoded_body (decoded_function_region (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))) input_scope readonly_phase_syntax;
 readonly_phase_post:checked_canonical_post iw shape
   (boolean_protocol_final_facts _ _ _ _ _ _ readonly_phase_protocol) roles
   (decoded_function_parameters (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   input_scope (protocol_post readonly_phase_syntax);
 readonly_phase_writer:checked_owned_parallel_writer_setup
   (decoded_function_attributions (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   (decoded_function_parameters (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   (protocol_setup readonly_phase_syntax) (boolean_protocol_following readonly_phase_syntax)
   (readonly_output_root coordinates) (readonly_output_row coordinates) (readonly_output_row_setup coordinates)
   (readonly_output_column coordinates) (readonly_output_prefix coordinates) (readonly_output_extra coordinates)
   (readonly_output_index coordinates) (readonly_output_left coordinates) (readonly_output_right coordinates) (readonly_output_pitch coordinates);
 readonly_phase_events:checked_boolean_event_source settings
   (decoded_function_parameters (owned_preparation_kernel _ _ _ _ readonly_phase_preparation))
   (session_schema _ session) readonly_phase_syntax roles input_scope
   (fold_right RegionDo (boolean_protocol_following readonly_phase_syntax) (readonly_output_extra coordinates))
   (readonly_output_index coordinates) (readonly_output_pitch coordinates) (readonly_output_extent coordinates)
   (readonly_output_position coordinates) (readonly_output_storage_extent coordinates)
}.
Definition certify_readonly_output_phase : option checked_readonly_output_phase.
Proof.
 destruct (certify_owned_source_preparation target source (session_selector _ session) shape) as [preparation|];[|exact None].
 set (kernel:=owned_preparation_kernel _ _ _ _ preparation).
 destruct (list_eq_dec readonly_parameter_eq_dec (decoded_function_parameters kernel)
   (source_stage_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))) as [Signature|Different];[|exact None].
 destruct (derive_parameter_facts iw (source_contract_memory target) (session_schema _ session) 0 (decoded_function_parameters kernel)) as [parameters|];[|exact None].
 destruct (derive_owned_attribution_facts (source_contract_memory target) (decoded_function_attributions kernel) parameters) as [initial|];[|exact None].
 destruct (describe_parallel_boolean_protocol (decoded_body (decoded_function_region kernel))) as [syntax|];[|exact None].
 destruct (certify_owned_boolean_entry settings (decoded_function_attributions kernel) (decoded_function_parameters kernel)
   (session_schema _ session) initial syntax (readonly_output_extent coordinates)) as [entry|];[|exact None].
 destruct (certify_boolean_block_protocol iw (launch_context_scope shape) (certify_contextual_launch_instruction iw shape)
   initial (decoded_body (decoded_function_region kernel)) input_scope syntax) as [protocol|];[|exact None].
 destruct (certify_canonical_post iw shape (boolean_protocol_final_facts _ _ _ _ _ _ protocol) roles
   (decoded_function_parameters kernel) input_scope (protocol_post syntax)) as [post|];[|exact None].
 destruct (certify_owned_parallel_writer_setup (decoded_function_attributions kernel) (decoded_function_parameters kernel)
   (protocol_setup syntax) (boolean_protocol_following syntax) (readonly_output_root coordinates) (readonly_output_row coordinates)
   (readonly_output_row_setup coordinates) (readonly_output_column coordinates) (readonly_output_prefix coordinates)
   (readonly_output_extra coordinates) (readonly_output_index coordinates) (readonly_output_left coordinates)
   (readonly_output_right coordinates) (readonly_output_pitch coordinates)) as [writer|];[|exact None].
 destruct (certify_boolean_event_source settings (decoded_function_parameters kernel) (session_schema _ session) syntax roles input_scope
   (fold_right RegionDo (boolean_protocol_following syntax) (readonly_output_extra coordinates))
   (readonly_output_index coordinates) (readonly_output_pitch coordinates) (readonly_output_extent coordinates)
   (readonly_output_position coordinates) (readonly_output_storage_extent coordinates)) as [events|];[|exact None].
 exact (Some {|readonly_phase_preparation:=preparation;readonly_phase_signature:=Signature;
   readonly_phase_initial_facts:=initial;readonly_phase_syntax:=syntax;readonly_phase_entry:=entry;
   readonly_phase_protocol:=protocol;readonly_phase_post:=post;readonly_phase_writer:=writer;readonly_phase_events:=events|}).
Defined.
End Candidate.

Definition readonly_output_owned_stage target session coordinates source
 (candidate:checked_readonly_output_phase target session coordinates source) :
 admitted_owned_source_stage target (session_original _ session) (session_selector _ session)
 (session_schema _ session) (SerialSourceStage (session_admission _ session))
 source (session_selector _ session) (readonly_output_shape coordinates).
Proof.
 refine {|owned_stage_preparation:=readonly_phase_preparation _ _ _ _ candidate;
          owned_stage_parameter_preservation:=readonly_phase_signature _ _ _ _ candidate|}.
 intros input invocation Caller Prepared.
 set (preparation:=readonly_phase_preparation _ _ _ _ candidate) in *.
 set (shape:=readonly_output_shape coordinates) in *.
 set (plan:=owned_preparation_candidate _ _ _ _ preparation).
 set (kernel:=owned_preparation_kernel _ _ _ _ preparation).
 assert (Domain:owned_source_callers target source (session_selector _ session) shape
   (session_schema _ session) preparation input).
 { apply (proj1 (owned_source_domain_transport target (session_original _ session) (session_selector _ session)
   (session_schema _ session) (SerialSourceStage (session_admission _ session)) source (session_selector _ session) shape
   preparation (readonly_phase_signature _ _ _ _ candidate) input));exact Caller. }
 destruct (owned_source_prepared_owned_initial target source (session_selector _ session) shape preparation input invocation Prepared)
   as (Finite&Global&Initialized).
 destruct Domain as (values&entries&Input&Contract&Globals);subst input.
 change (input_contract_valid (source_contract_index target) (source_contract_memory target)
   (map snd (decoded_function_parameters kernel)) (session_schema _ session) values entries) in Contract.
 cbn [input_values input_caller] in Finite,Global,Initialized.
 assert (Length:length (decoded_function_parameters kernel)=length values).
 { destruct Contract as [Types Rest];pose proof (Forall2_length Types) as Equal;
   rewrite length_map in Equal;exact Equal. }
 destruct (attach_arguments_complete _ _ Length) as [arguments Attached].
 unfold initialize_owned_candidate in Initialized.
 eapply (finite_owned_boolean_phase_source (baseline_settings target shape)
   (decoded_function_attributions kernel) (owned_candidate_scratch _ _ _ plan) entries
   (realize_owned_candidate _ _ _ plan entries Finite Global) (baseline_barriers (selected_contract target))
   (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel) values
   (session_schema _ session) arguments (readonly_phase_initial_facts _ _ _ _ candidate)
   (readonly_phase_syntax _ _ _ _ candidate) (readonly_output_extent coordinates)
   (readonly_phase_entry _ _ _ _ candidate) (prepared_initial invocation)
   (readonly_output_input_scope coordinates) (readonly_phase_protocol _ _ _ _ candidate)
   (readonly_output_roles coordinates) (readonly_phase_post _ _ _ _ candidate)
   (readonly_output_root coordinates) (readonly_output_row coordinates) (readonly_output_row_setup coordinates)
   (readonly_output_column coordinates) (readonly_output_prefix coordinates) (readonly_output_extra coordinates)
   (readonly_output_index coordinates) (readonly_output_left coordinates) (readonly_output_right coordinates)
   (readonly_output_pitch coordinates) (readonly_output_position coordinates) (readonly_output_storage_extent coordinates)
   (readonly_phase_writer _ _ _ _ candidate) (readonly_phase_events _ _ _ _ candidate));
 [exact Contract|exact Attached|exact Initialized].
Defined.
Definition readonly_output_execution_stage target session coordinates source candidate :
 checked_execution_stage target source (session_selector _ session) (session_schema _ session) :=
 OwnedExecutionStage (session_original _ session) (session_selector _ session)
   (SerialSourceStage (session_admission _ session)) (readonly_output_shape coordinates)
   (readonly_output_owned_stage target session coordinates source candidate).
Theorem readonly_output_execution_signature : forall target session coordinates source candidate,
 execution_stage_parameters target (session_original _ session) (session_selector _ session) (session_schema _ session)
   (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) =
 execution_stage_parameters _ _ _ _ (readonly_output_execution_stage target session coordinates source candidate).
Proof. intros;symmetry;exact (readonly_phase_signature _ _ _ _ candidate). Qed.
Theorem readonly_output_execution_original_callers : forall target session coordinates source candidate input,
 execution_stage_callers _ _ _ _ (readonly_output_execution_stage target session coordinates source candidate) input <->
 source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input.
Proof. reflexivity. Qed.
Theorem readonly_output_execution_complete : forall target session coordinates source candidate input,
 source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
 exists memory,execution_stage_outcome _ _ _ _
   (readonly_output_execution_stage target session coordinates source candidate) input memory.
Proof. intros;apply execution_stage_outcome_exists;exact H. Qed.

End OutputProfile.
