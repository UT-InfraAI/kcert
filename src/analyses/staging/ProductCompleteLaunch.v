(** The checked source and product execute the identical complete participant
    plan, with complete actual traces and the same whole final memory. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext FiniteMemory KernelArguments Memref
 Interleaving Barrier Trace Progress PhaseAdmission FixedViews ThreadStep.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.ContractInitialization base.LaunchInitialization
 staging.DenseOutputSource staging.RegisterProductRegion staging.ProductPhaseAdmission mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import ProductExactAdmission ProductPairedCompletion.
From Kcert.Analyses.collective Require Import PairedCompletePool.
Import ListNotations.
Theorem checked_product_complete_launch_same_memory : forall settings capabilities contexts schema parameters base geometry description
 (checked:checked_product_exact_source(launch_index_width(settings_limits settings))(settings_memory settings)(settings_shape settings)
  schema parameters base geometry description)values entries arguments,
 Forall(fun context=>check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt)contexts->
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 attach_arguments parameters values=Returned arguments->
 rectangular_body(rectangular_row(dense_output_grid description))=described_dense_output_reduction(dense_output_inner description)->
 exists first_schedule first_events first_final second_schedule second_events second_final,
 run_trace first_schedule(initial_launch_state settings capabilities contexts(described_rectangular_region(dense_output_grid description))
  (argument_environment arguments)(listed_memory entries))=Returned(first_final,first_events)/\
 collective_finished first_final/\
 run_trace second_schedule(initial_launch_state settings capabilities contexts(register_product_source_region base geometry description)
  (argument_environment arguments)(listed_memory entries))=Returned(second_final,second_events)/\
 collective_finished second_final/\collective_memory first_final=collective_memory second_final.
Proof.
 intros settings capabilities contexts schema parameters base geometry description checked values entries arguments Bound Caller Arguments Body.
 assert(Views:environment_views descriptor_injective(argument_environment arguments)).
 { eapply contract_argument_environment_injective;[exact Caller|exact(phase_identity_parameters _ _ _ _ _ _ _ _(exact_phase _ _ _ _ _ _ _ _ checked))|exact Arguments]. }
 eapply paired_initial_launches_complete_with_same_memory;[| |exact Bound|].
 - split;[exact(exact_original_fixed _ _ _ _ _ _ _ _ checked)|];split;[exact Views|exact I].
 - split;[exact(phase_fixed_views _ _ _ _ _ _ _ _(exact_phase _ _ _ _ _ _ _ _ checked))|];split;[exact Views|exact I].
 - intros context Inside memory Extension.
   eapply(checked_exact_product_constructs_paired_participant _ _ _ _ _ _ _ _ checked(settings_limits settings)context values entries arguments memory);
    [reflexivity| |exact Caller|exact Arguments|exact Body|exact Extension].
   apply Forall_forall with(x:=context)in Bound;assumption.
Qed.
