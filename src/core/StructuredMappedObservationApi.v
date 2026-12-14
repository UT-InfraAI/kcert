(** * Private exact-handle consumer. No approximate pass is registered here.
    The selected source and current candidate come from the same checked
    session/handle. A mapping receipt is reconstructed, never unmarshalled as
    proof evidence. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import CompactParticipants.
From Kcert.Analyses Require Import mapping.RectangularLaunchGroups.
From Kcert.Framework Require Import SourceApi SourcePass SourceLaunch.
From Kcert.Core Require Import StructuredMappedObservation.
Definition observation_launch_shape_eq_dec (first second:launch_shape):{first=second}+{first<>second}.
Proof. repeat decide equality. Defined.
Definition structured_mapping_planb plan identity :=
  match source_plan_participants plan with
  | CompleteLaunchParticipants=>if observation_launch_shape_eq_dec (source_plan_shape plan)
      (rectangular_launch (structured_identity_grid identity) (structured_identity_block identity))
      then Z.eqb (source_plan_dynamic plan) 0 else false
  | _=>false end.
Theorem structured_mapping_planb_sound : forall plan identity,
  structured_mapping_planb plan identity=true ->
  source_plan_shape plan=rectangular_launch (structured_identity_grid identity) (structured_identity_block identity) /\
  source_plan_participants plan=CompleteLaunchParticipants /\ source_plan_dynamic plan=0%Z.
Proof.
  intros plan identity H;unfold structured_mapping_planb in H.
  destruct (source_plan_participants plan) eqn:P;[discriminate|].
  destruct (observation_launch_shape_eq_dec _ _) as [E|];[|discriminate].
  apply Z.eqb_eq in H;auto.
Qed.
Definition structured_mapping_handle_planb target (session:source_session target)
    (handle:source_handle target session) identity :=
  match stage_checked _ _ _ _ _ handle with
  | SerialSourceStage _=>false
  | LaunchedSourceStage _=>structured_mapping_planb (source_api_plan target session handle) identity end.
Definition source_api_structured_mapping_identity target (session:source_session target)
    (handle:source_handle target session) parameters format :=
  match derive_structured_mapped_identity target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session) parameters 4096 format
    (stage_source _ _ _ _ _ handle) with
  | Some identity=>if structured_mapping_handle_planb target session handle identity then Some identity else None
  | None=>None end.
Definition source_api_structured_mapping_slots target (session:source_session target)
    (handle:source_handle target session) parameters format values entries :=
  if source_api_input_check target session handle values entries then
  match source_api_structured_mapping_identity target session handle parameters format with
  | Some _=>derive_structured_mapped_slots target (session_original _ session) (session_selector _ session)
      (session_schema _ session) (session_admission _ session) parameters 4096 format
      (stage_source _ _ _ _ _ handle) values
  | None=>None end else None.
Definition source_api_structured_mapping_replay target (session:source_session target)
    (handle:source_handle target session) parameters format claimed :=
  match replay_structured_mapped_observation target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session) parameters 4096 format claimed with
  | Some certificate=>structured_mapping_candidate_check _ _ _ _ _ _ _ _ certificate (stage_source _ _ _ _ _ handle) &&
      structured_mapping_handle_planb target session handle claimed
  | None=>false end.
Theorem source_api_structured_mapping_bound : forall target session handle parameters format identity,
  source_api_structured_mapping_identity target session handle parameters format=Some identity ->
  structured_identity_source identity=session_original _ session /\
  structured_identity_candidate identity=stage_source _ _ _ _ _ handle.
Proof.
  intros target session handle parameters format identity H;unfold source_api_structured_mapping_identity in H.
  destruct (derive_structured_mapped_identity _ _ _ _ _ _ _ _ _) as [actual|] eqn:E;[|discriminate].
  destruct (structured_mapping_handle_planb _ _ _ _) eqn:C;[|discriminate];inversion H;subst actual.
  destruct (derive_structured_mapped_identity_bound _ _ _ _ _ _ _ _ _ _ E) as [A [B Rest]];split;assumption.
Qed.
Theorem source_api_structured_mapping_slots_checked : forall target session handle parameters format values entries slots,
  source_api_structured_mapping_slots target session handle parameters format values entries=Some slots ->
  source_api_input_check target session handle values entries=true.
Proof.
  intros target session handle parameters format values entries slots H.
  unfold source_api_structured_mapping_slots in H.
  destruct (source_api_input_check target session handle values entries) eqn:C;[reflexivity|discriminate].
Qed.
Theorem source_api_structured_mapping_plan : forall target session handle parameters format identity,
  source_api_structured_mapping_identity target session handle parameters format=Some identity ->
  source_api_launch target session handle=rectangular_launch (structured_identity_grid identity) (structured_identity_block identity) /\
  source_plan_participants (source_api_plan target session handle)=CompleteLaunchParticipants /\
  source_api_dynamic target session handle=0%Z.
Proof.
  intros target session handle parameters format identity H;unfold source_api_structured_mapping_identity in H.
  destruct (derive_structured_mapped_identity _ _ _ _ _ _ _ _ _) as [actual|];[|discriminate].
  destruct (structured_mapping_handle_planb _ _ _ _) eqn:C;[|discriminate];inversion H;subst actual.
  unfold structured_mapping_handle_planb in C;destruct (stage_checked _ _ _ _ _ handle);[discriminate|].
  exact (structured_mapping_planb_sound _ _ C).
Qed.
