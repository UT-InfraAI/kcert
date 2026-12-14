(** * Public source-derived lane rematerialization.
    The checked consumer establishes freshness and exact replay independently
    of the proposal. Both stages admit the original caller contract. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StaticTypes StructuredIR NormalizedDeclarations.
From Kcert.Spec.machine Require Import KernelArguments.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain rewrite.ScalarReplayFacts rewrite.ScalarReplayRewrite.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck SerialSourceReintake ForwardSerialRefinement ForwardSerialStep.
From Kcert.Forms.index_lanes Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition replay_source_bound (parameters:list (nat*runtime_type)) body := S (fold_right Nat.max 0%nat
  (map fst parameters++structured_region_identities body)).
Definition certify_lane_replay_step target source selector schema
    (checked:checked_source_stage target source selector schema) (path:list nat) (next:normalized_module)
    : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  refine (certify_forward_serial_step target source selector schema serial next (fun next_checked=>_)).
  pose (bound:=replay_source_bound (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_body _ _ _ _ (SerialSourceStage serial))).
  destruct (structured_identity_bound_check bound (checked_body _ _ _ _ (SerialSourceStage serial))) eqn:Hbound;[|exact None].
  apply structured_identity_bound_check_spec in Hbound.
  destruct (forallb (fun id=>Nat.ltb id bound) (map fst (checked_parameters _ _ _ _ (SerialSourceStage serial)))) eqn:Hparameters;[|exact None].
  apply (forallb_Forall_spec nat (fun id=>(id<bound)%nat) (fun id=>Nat.ltb id bound)
    (fun id=>Nat.ltb_lt id bound)) in Hparameters.
  destruct (scalar_replay_path_check 14 8 bound [] path
    (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply Some.
  intros values entries arguments fuel final Hcontract Earguments Esource;exists (14+fuel)%nat.
  eapply scalar_replay_path_check_complete;[exact Ebody|apply scalar_execution_models_empty|
    eapply bounded_arguments_absent_above;[exact Hparameters|exact Earguments]|exact Hbound|exact Esource].
Defined.
Definition checked_lane_replay_extension target source selector schema checked parameters :=
  match lane_replay_source parameters source with
  | Some next=>certify_lane_replay_step target source selector schema checked (parameter_sites parameters) next
  | None=>None end.
Definition lane_replay_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="index.lanes.rematerialize";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_lane_replay_extension _ _ _ _ checked parameters|}.
