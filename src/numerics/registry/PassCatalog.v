(** * Build-time composition root for every registered pass.
    kdsl_passes lists the strict exact passes, then the numerical exact pass,
    then the tracked numerical passes. The numerical source catalog and the
    tracked numerical catalog are generated from it.
    Search selects registered names and checked data parameters.
    Runtime metadata cannot register code or replace candidate evidence. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceApi SourceInputContract.
From Kcert.Framework Require Import SourceCatalog TrackedExecutionCatalog.
From Kcert.Core Require Import PassRecord StrictPassCatalog.
From Kcert.Forms.half_dot_fma Require Import Extension.
From Kcert.Analyses.numerics Require Import HalfProductFmaLaw.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Core Require Import OwnedHalfFmaRule.
From Kcert.Core Require Import OriginalParallelProposalSchema TreeParallelProposal.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedExecutionStep.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileRegisteredPass.
From Kcert.Forms.tile_quotient Require Import TileQuotientRegisteredPass.
From Kcert.Forms.coarsen_participants Require Import CoarsenedExecutionStep.
From Kcert.Forms.fuse_readonly_members Require Import FusedExecutionStep.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedExecutionStep.
From Kcert.Numerics.registry Require Import OriginalParallelRegisteredPass TreeParallelRegisteredPass.
From Kcert.Forms.distribute_carries Require Import IndependentCarryRegisteredPass.
From Kcert.Forms.row_scan_stage Require Import StagedPass.
From Kcert.Numerics.registry Require Import ReassociateFmaRegisteredPass.
From Kcert.Core Require Import NestedNumericalInitialization.
Import ListNotations.
Open Scope string_scope.

Definition tracked_pass name version tracked:kdsl_pass:=
  {|kdsl_pass_name:=name;kdsl_pass_version:=version;kdsl_pass_stage:=NormalizedGpuStage;
    kdsl_pass_rule:=TrackedPass tracked|}.

(** A tracked pass made of exact steps on owned stages. *)
Definition exact_step_pass name(prepare:forall target session bound(initialized:compiled_halfdot_initialization target session bound),
    @exact_step_rule target session):kdsl_pass:=
  tracked_pass name 1(fun target session bound initialized=>
    exact_step_extension _ name 1(halfdot_exact_step_rule prepare target session bound initialized)).

(** An exact-step pass offered in exact sessions and, when nested, in nested sessions too. *)
Definition exact_step_context_pass name nested prepare:kdsl_pass:=
  {|kdsl_pass_name:=name;kdsl_pass_version:=1;kdsl_pass_stage:=NormalizedGpuStage;
    kdsl_pass_rule:=ExactStepPass nested prepare|}.

Definition kdsl_numerical_passes:list kdsl_pass:=[
  exact_pass "floating.half-dot.fma"
    (fun target selector schema=>half_dot_fma_extension target selector schema
      (proved_half_dot_fma_operation_law(source_contract_index target)))
    (Some(fun _ _ _ _ context=>owned_half_fma_rule context proved_half_dot_fma_operation_law));
  tracked_pass original_parallel_entry_name original_parallel_entry_version
    (halfdot_tracked_rule original_parallel_entry_name original_parallel_entry_version original_parallel_fp16_extension);
  tracked_pass tree_parallel_entry_name tree_parallel_entry_version
    (halfdot_tracked_rule tree_parallel_entry_name tree_parallel_entry_version tree_parallel_fp16_extension);
  tracked_pass reassociate_fma_entry_name reassociate_fma_entry_version
    (fma_tracked_rule reassociate_fma_entry_name reassociate_fma_entry_version
      (fun target session bound policy initialized=>reassociate_fma_extension initialized)
      (fun target session bound policy initialized=>awq_reassociate_fma_extension initialized));
  exact_step_context_pass independent_carry_entry_name true prepare_independent_carry_exact_step;
  exact_step_context_pass coalesced_entry_name true prepare_coalesced_exact_step;
  exact_step_pass ordered_tile_entry_name prepare_ordered_tile_exact_step;
  exact_step_pass tile_quotient_entry_name prepare_tile_quotient_exact_step;
  exact_step_context_pass coarsened_entry_name true prepare_coarsened_exact_step;
  exact_step_context_pass fused_entry_name true prepare_fused_exact_step;
  exact_step_context_pass flat_fused_entry_name true prepare_flat_fused_exact_step;
  exact_step_context_pass row_scan_entry_name false prepare_row_scan_exact_step].
Definition kdsl_passes:=List.app kdsl_strict_passes kdsl_numerical_passes.

(** Each record states the identity its form or tracked extension declares. *)
Theorem kdsl_exact_identities:exact_identities_agree kdsl_numerical_passes.
Proof. intros target selector schema;repeat constructor. Qed.
Theorem kdsl_tracked_identities:tracked_identities_agree kdsl_numerical_passes.
Proof.
  intros target session bound initialized;cbn[kdsl_numerical_passes].
  repeat constructor;cbn[kdsl_pass_rule pass_entry kdsl_pass_name kdsl_pass_version kdsl_pass_stage tracked_pass].
  all:try (apply halfdot_tracked_rule_identity;intros;reflexivity).
  all:try (apply fma_tracked_rule_identity;intros;reflexivity).
  all:try (destruct initialized as [policy [halfdot Agrees|fma|awq]];reflexivity).
Qed.
