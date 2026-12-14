(** Prepared exact register products have the actual checked physical phase. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep
 Interleaving Barrier Trace PhaseAdmission CompactParticipants NormalizedInvocation Invocation SourceInitialization.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.LaunchInitialization staging.RegisterProductRegion staging.DenseOutputSource
 staging.ProductPhaseAdmission staging.ProductCollectiveControl.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceContractTransport.
From Kcert.Analyses.staging Require Import ProductExactAdmission.
From Kcert.Forms.loop_register_product Require Import Preparation Initialization.
Import ListNotations.
Theorem prepared_product_phase_certificate : forall target source selector schema checked parameters
 (prepared:register_product_preparation target source selector schema checked parameters)values entries invocation,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd(checked_parameters _ _ _ _ checked))schema values entries->
 caller_globalsb entries=true->
 prepare_source_invocation target(rp_next_source _ _ _ _ _ _ prepared)selector
  (source_launch_input(rp_plan _ _ _ _ _ _ prepared)(serial_input values entries))=Returned invocation->
 phase_source_certificate(prepared_initial invocation).
Proof.
 intros target source selector schema checked parameters prepared values entries invocation Caller Global Initialized.
 destruct(prepared_product_initialized _ _ _ _ _ _ prepared _ _ Caller Global)
  as[actual[arguments[Actual[Arguments Initial]]]].
 rewrite Initialized in Actual;injection Actual as <-.
 rewrite <-(rp_parameters_equal _ _ _ _ _ _ prepared)in Arguments.
 set(description:=product_source_description _ _ _ _ _(rp_region _ _ _ _ _ _ prepared)).
 pose proof(product_candidate_shape _ _ _ _ _(rp_region _ _ _ _ _ _ prepared))as Shape;fold description in Shape.
 pose proof(rp_candidate_initialization _ _ _ _ _ _ prepared)as Initialization.
 rewrite Shape in Initialization,Initial.
 rewrite Initial.
 eapply(checked_product_collective_phase
  (baseline_settings target(source_plan_shape(rp_plan _ _ _ _ _ _ prepared)))(baseline_barriers(selected_contract target))
  (materialize_participants(source_plan_shape(rp_plan _ _ _ _ _ _ prepared))CompleteLaunchParticipants)
  schema(checked_parameters _ _ _ _ checked)(rp_fresh _ _ _ _ _ _ prepared)(rp_geometry _ _ _ _ _ _ prepared)description
  (exact_phase _ _ _ _ _ _ _ _(rp_exact _ _ _ _ _ _ prepared))values entries arguments Caller Arguments).
 - exact(initialization_contexts_checked _ _ _ _ Initialization).
 - exact Initialization.
Qed.

Definition prepared_register_product_admitted target source selector schema checked parameters
    (prepared:register_product_preparation target source selector schema checked parameters)
    : admitted_launch_source target (rp_next_source _ _ _ _ _ _ prepared) selector schema.
Proof.
  refine {|launch_source_contract:=rp_next_contract _ _ _ _ _ _ prepared;
    launch_source_plan:=rp_plan _ _ _ _ _ _ prepared|}.
  - destruct (source_stage_nonempty _ _ _ _ checked) as [input Hinput].
    destruct Hinput as [values [entries [Einput [Hi Hglobals]]]];subst input.
    exists (serial_input values entries);exists values,entries;split;[reflexivity|];split;[|exact Hglobals].
    unfold decoded_input_contract in Hi|-*;rewrite <-(rp_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    unfold decoded_input_contract in Hi;rewrite <-(rp_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    destruct (prepared_product_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [invocation [arguments [Einvocation Hrest]]];exists invocation;exact Einvocation.
  - intros input invocation [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    unfold decoded_input_contract in Hi;rewrite <-(rp_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    eapply prepared_product_phase_certificate;[exact Hi|exact Hglobals|exact Ep].
Defined.
