(** * Reuse owned-stage consumers on an existing admitted complete launch.
    No source bytes, arithmetic, participants or caller-memory result change. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import CompactParticipants.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceLaunch
 OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionHandle CompleteOwnedSource.
Import ListNotations.
Open Scope string_scope.
Definition complete_owned_parameters parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[],[],[]=>true|_,_,_=>false end.
Definition prepare_complete_owned_exact_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked).
Proof.
 destruct(complete_owned_parameters parameters);[|exact None].
 destruct checked as[before|original original_selector previous shape owned];[|exact None].
 pose(plan:=source_stage_launch _ _ _ _ before).
 destruct(source_plan_participants plan)as[contexts|]eqn:Participants;[exact None|].
 destruct(Z.eqb(source_plan_dynamic plan)0)eqn:Dynamic;[|exact None].
 destruct(Nat.eqb(List.length(decoded_function_attributions(source_stage_kernel _ _ _ _ before)))0)eqn:Attributions;[|exact None].
 apply Nat.eqb_eq in Attributions;apply length_zero_iff_nil in Attributions.
 destruct(certify_owned_source_preparation target source(session_selector _ session)(source_plan_shape plan))as[prepared|];[|exact None].
 pose(stage:=complete_owned_source_stage target source(session_selector _ session)(session_schema _ session)before prepared Participants Attributions).
 refine(Some(@Build_exact_execution_step target session source(ExistingExecutionStage before)
  source(OwnedExecutionStage source(session_selector _ session)before(source_plan_shape plan)stage)_ _)).
 - symmetry;exact(f_equal decoded_function_parameters(same_source_owned_kernel _ _ _ _ before _ prepared)).
 - exact(complete_owned_stage_refines target source(session_selector _ session)(session_schema _ session)before prepared Participants Attributions).
Defined.
Theorem complete_owned_refuses_bad_parameters : forall target session source checked parameters,
 complete_owned_parameters parameters=false->prepare_complete_owned_exact_step target session source checked parameters=None.
Proof. intros;unfold prepare_complete_owned_exact_step;rewrite H;reflexivity. Qed.
