(** * Terminal grid stages (user decision 2026-11-18: a terminal record; [checked_source_stage] unchanged)

    A grid stage ends a schedule: a normal [source_stage_candidate] prefix (every existing stage kind), the grid
    module, its admission [admitted_grid_source], and [grid_stage_refines] (spec/problem/GridSourceRefinement.v)
    from the prefix's checked stage. Nothing composes after it. [grid_candidate_refines_original]: the grid
    stage refines the original serial source, for every device satisfying P1. [grid_source_extension] is the
    catalog's terminal slot: given the last checked stage, it may return a grid step. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
Import ListNotations.

Record admitted_grid_source target source selector schema := {
  grid_source_contract:checked_source_input_contract target source selector schema;
  grid_source_plan:source_launch_plan;
  grid_source_nonempty:exists input,launch_caller_contract target (contract_decoded_kernel _ _ _ _ grid_source_contract) schema input;
  grid_source_prepared:forall input,
    launch_caller_contract target (contract_decoded_kernel _ _ _ _ grid_source_contract) schema input -> exists instances prepared,
    prepare_grid_invocation target source selector (grid_launch_input grid_source_plan input instances)=Returned prepared;
}.
Arguments grid_source_contract {target source selector schema} _.
Arguments grid_source_plan {target source selector schema} _.

(** One grid step after a checked stage [checked] of module [source]. *)
Record grid_step target source selector schema (checked:checked_source_stage target source selector schema) := {
  grid_step_module:normalized_module;
  grid_step_checked:admitted_grid_source target grid_step_module selector schema;
  grid_step_parameters:checked_parameters _ _ _ _ checked=
    decoded_function_parameters (contract_decoded_kernel _ _ _ _ (grid_source_contract grid_step_checked));
  grid_step_refinement:grid_stage_refines target source grid_step_module selector schema
    (source_stage_kernel _ _ _ _ checked) (source_stage_launch _ _ _ _ checked) (grid_source_plan grid_step_checked);
}.

Record grid_stage_candidate target original selector schema (initial:checked_serial_source target original selector schema) := {
  grid_prefix:source_stage_candidate target original selector schema initial;
  grid_last:grid_step target (stage_source _ _ _ _ _ grid_prefix) selector schema (stage_checked _ _ _ _ _ grid_prefix);
}.

(** The prefix refines the original and the grid step refines the prefix, so the grid step refines the original. *)
Theorem grid_candidate_refines_original : forall target original selector schema initial
  (candidate:grid_stage_candidate target original selector schema initial),
  grid_stage_refines target original (grid_step_module _ _ _ _ _ (grid_last _ _ _ _ _ candidate)) selector schema
    (source_stage_kernel _ _ _ _ (SerialSourceStage initial)) (source_stage_launch _ _ _ _ (SerialSourceStage initial))
    (grid_source_plan (grid_step_checked _ _ _ _ _ (grid_last _ _ _ _ _ candidate))).
Proof.
  intros target original selector schema initial [prefix last] device P1 input memory Hi Hout; cbn in Hout |- *.
  apply (stage_refinement _ _ _ _ _ prefix);[exact Hi|].
  apply (grid_step_refinement _ _ _ _ _ last device P1 input memory);[|exact Hout].
  apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial) (stage_checked _ _ _ _ _ prefix)
    (stage_parameters _ _ _ _ _ prefix) input));exact Hi.
Qed.

(** The terminal catalog slot. *)
Record grid_source_extension target selector schema := {
  grid_extension_name:string;
  grid_extension_version:nat;
  grid_extension_apply:forall source (checked:checked_source_stage target source selector schema),pass_parameters->
    option (grid_step target source selector schema checked);
}.

(** Applying the terminal slot to the last stage of a schedule. *)
Definition apply_grid_extension target original selector schema initial
  (current:source_stage_candidate target original selector schema initial)
  (extension:grid_source_extension target selector schema) parameters
  : option (grid_stage_candidate target original selector schema initial) :=
  match grid_extension_apply _ _ _ extension _ (stage_checked _ _ _ _ _ current) parameters with
  | Some step=>Some {|grid_prefix:=current;grid_last:=step|}
  | None=>None end.
