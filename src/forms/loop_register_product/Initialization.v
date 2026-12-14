(** * Checked candidate preparation initializes every original valid caller.
    Shared mapped admission retains initialized cells and global framing.
    Group independence and complete refinement are proved separately. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep CompactParticipants
  Interleaving Barrier Progress NormalizedInvocation Invocation SourceInitialization FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission base.ContractInitialization base.LaunchInitialization admission.MappedSourceAdmission admission.MappedCollectiveAdmission.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass MappedSourceInitialization.
From Kcert.Forms.loop_register_product Require Import Preparation.
Import ListNotations.

Theorem prepared_product_original_initialized : forall target source selector schema checked parameters
    (prepared:register_product_preparation target source selector schema checked parameters) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  exists invocation arguments,
    source_stage_prepare _ _ _ _ checked (serial_input values entries)=Returned invocation /\
    attach_arguments (checked_parameters _ _ _ _ checked) values=Returned arguments /\
    prepared_initial invocation=initial_launch_state
      (baseline_settings target (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)))
      (baseline_barriers (selected_contract target))
      (materialize_participants (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
      (checked_body _ _ _ _ checked) (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  destruct (mapped_source_prepared _ _ _ _ (source_stage_contract_record _ _ _ _ checked)
    (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)) _
    (rp_original_kernel _ _ _ _ _ _ prepared) (rp_original_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
    as [invocation [arguments [Ep [Ea Estate]]]].
  exists invocation,arguments;split;[|split;[exact Ea|exact Estate]].
  unfold source_stage_prepare;rewrite (rp_plan_equal _ _ _ _ _ _ prepared).
  unfold source_launch_input,source_plan_contexts;rewrite (rp_plan_complete _ _ _ _ _ _ prepared);exact Ep.
Qed.

Theorem prepared_product_initialized : forall target source selector schema checked parameters
    (prepared:register_product_preparation target source selector schema checked parameters) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  exists invocation arguments,
    prepare_source_invocation target (rp_next_source _ _ _ _ _ _ prepared) selector
      (source_launch_input (rp_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation /\
    attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (rp_next_contract _ _ _ _ _ _ prepared)))
      values=Returned arguments /\
    prepared_initial invocation=initial_launch_state
      (baseline_settings target (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)))
      (baseline_barriers (selected_contract target))
      (materialize_participants (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)) CompleteLaunchParticipants)
      (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (rp_next_contract _ _ _ _ _ _ prepared))))
      (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema checked parameters prepared values entries Hi Hglobals.
  rewrite (rp_parameters_equal _ _ _ _ _ _ prepared) in Hi.
  destruct (mapped_source_prepared _ _ _ _ (rp_next_contract _ _ _ _ _ _ prepared)
    (source_plan_shape (rp_plan _ _ _ _ _ _ prepared)) _
    (rp_candidate_kernel _ _ _ _ _ _ prepared) (rp_candidate_initialization _ _ _ _ _ _ prepared) _ _ Hi Hglobals)
    as [invocation [arguments [Ep [Ea Estate]]]].
  exists invocation,arguments;split;[|split;[exact Ea|exact Estate]].
  unfold source_launch_input,source_plan_contexts;rewrite (rp_plan_complete _ _ _ _ _ _ prepared);exact Ep.
Qed.

