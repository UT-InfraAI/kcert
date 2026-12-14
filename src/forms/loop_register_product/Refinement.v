(** Full source-stage refinement binds the actual decoded source/candidate,
    unchanged caller contract and complete physical participant plan. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
 Interleaving Barrier Trace Progress CompactParticipants NormalizedInvocation SourceInitialization Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource SourceRefinement.
From Kcert.Analyses Require Import base.LaunchInitialization staging.DenseOutputSource staging.RegisterProductRegion.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass CollectiveSourceRefinement.
From Kcert.Forms.loop_register_product Require Import Preparation Initialization Admission.
From Kcert.Analyses.staging Require Import ProductCompleteLaunch.
Import ListNotations.
Theorem prepared_product_common_reference : forall target source selector schema checked parameters
 (prepared:register_product_preparation target source selector schema checked parameters),
 collective_common_reference_correspondence _ _ _ _ _ checked(LaunchedSourceStage(prepared_register_product_admitted _ _ _ _ _ _ prepared)).
Proof.
 intros target source selector schema checked parameters prepared input original candidate Caller Original Candidate.
 destruct Caller as[values[entries[-> [Contract Global]]]].
 unfold decoded_input_contract in Contract;cbn[serial_input input_values input_caller]in Contract.
 destruct(prepared_product_original_initialized _ _ _ _ _ _ prepared _ _ Contract Global)
  as[original_actual[arguments[OriginalActual[Arguments OriginalInitial]]]].
 rewrite Original in OriginalActual;injection OriginalActual as <-.
 destruct(prepared_product_initialized _ _ _ _ _ _ prepared _ _ Contract Global)
  as[candidate_actual[candidate_arguments[CandidateActual[CandidateArguments CandidateInitial]]]].
 change(prepare_source_invocation target(rp_next_source _ _ _ _ _ _ prepared)selector
  (source_launch_input(rp_plan _ _ _ _ _ _ prepared)(serial_input values entries))=Returned candidate)in Candidate.
 rewrite Candidate in CandidateActual;injection CandidateActual as <-.
 rewrite <-(rp_parameters_equal _ _ _ _ _ _ prepared),Arguments in CandidateArguments;injection CandidateArguments as <-.
 pose proof(derive_dense_output_source_shape _ _(product_source_derived _ _ _ _ _(rp_region _ _ _ _ _ _ prepared)))as[BeforeShape Body].
 pose proof(product_candidate_shape _ _ _ _ _(rp_region _ _ _ _ _ _ prepared))as AfterShape.
 rewrite BeforeShape in OriginalInitial;rewrite AfterShape in CandidateInitial.
 set(settings:=baseline_settings target(source_plan_shape(rp_plan _ _ _ _ _ _ prepared))).
 set(capabilities:=baseline_barriers(selected_contract target)).
 set(contexts:=materialize_participants(source_plan_shape(rp_plan _ _ _ _ _ _ prepared))CompleteLaunchParticipants).
 destruct(checked_product_complete_launch_same_memory settings capabilities contexts schema(checked_parameters _ _ _ _ checked)
  (rp_fresh _ _ _ _ _ _ prepared)(rp_geometry _ _ _ _ _ _ prepared)_ (rp_exact _ _ _ _ _ _ prepared)values entries arguments
  (checked_contexts_bound _ _(initialization_contexts_checked _ _ _ _(rp_original_initialization _ _ _ _ _ _ prepared)))Contract Arguments Body)
  as[first_schedule[first_events[first_final[second_schedule[second_events[second_final[FirstRun[FirstFinished[SecondRun[SecondFinished Memory]]]]]]]]]].
 exists first_schedule,first_final,first_events,second_schedule,second_final,second_events,
  (program_result_memory(serial_input values entries)first_final).
 rewrite OriginalInitial,CandidateInitial.
 split;[exact FirstRun|];split;[exact FirstFinished|];split;[exact SecondRun|];split;[exact SecondFinished|];split.
 - apply byte_memory_equiv_refl.
 - change(byte_memory_equiv(caller_result(serial_input values entries)(collective_memory first_final))
    (caller_result(serial_input values entries)(collective_memory second_final))).
   rewrite Memory;apply byte_memory_equiv_refl.
Qed.
Theorem prepared_register_product_refines : forall target source selector schema checked parameters
 (prepared:register_product_preparation target source selector schema checked parameters),
 source_stage_refines _ _ _ _ _ checked(LaunchedSourceStage(prepared_register_product_admitted _ _ _ _ _ _ prepared)).
Proof.
 intros;apply complete_collective_stages_refine;[exact(rp_parameters_equal _ _ _ _ _ _ prepared)|apply prepared_product_common_reference].
Qed.
