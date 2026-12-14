(** * Private integration helper: derive a scope from a checked current serial AST.
    Launched stages refuse direct derivation. A mapping consumer must transport
    the serial certificate through its checked exact refinement and framing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import execution.BoundedStructured execution.StructuredFoldObservation.
From Kcert.Framework Require Import SourceInputContract SourceApi SourcePass SourceFamily SourceLaunch.
Import ListNotations.
Definition structured_observation_bound (parameters:list (nat*runtime_type)) body := S (fold_right Nat.max 0%nat
  (map fst parameters++structured_region_identities body)).
Definition source_api_structured_arithmetic_observation target (session:source_session target) :=
  let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)) in
  let parameters:=decoded_function_parameters kernel in let body:=decoded_body (decoded_function_region kernel) in
  derive_structured_fold_observation (source_contract_index target)
    (structured_observation_bound parameters body) 4096 parameters body.
Definition current_stage_structured_arithmetic_observation target source selector schema
    (checked:checked_source_stage target source selector schema) :=
  match checked with
  | SerialSourceStage _=>derive_structured_fold_observation (source_contract_index target)
      (structured_observation_bound (checked_parameters _ _ _ _ checked) (checked_body _ _ _ _ checked))
      4096 (checked_parameters _ _ _ _ checked) (checked_body _ _ _ _ checked)
  | LaunchedSourceStage _=>None end.
