(** Finite exact execution constructor for an admitted readonly-fusion stage. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceLaunch SourceFamily OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle OwnedExactStep.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedOwnedPreparation FlatFusedOwnedLaunchPreparation.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedOwnedStage.
Import ListNotations.
Open Scope string_scope.
Definition flat_fused_entry_name:string:="loop.fuse_current_readonly_flat_members".
Definition flat_fused_entry_description:source_catalog_entry:={|catalog_entry_name:=flat_fused_entry_name;catalog_entry_version:=1;catalog_entry_stage:=NormalizedGpuStage|}.
Definition flat_fused_parameters_check parameters:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[],[],[]=>true|_,_,_=>false end.
Definition flat_fused_owned_exact_step target(session:source_session target)original original_selector previous source shape
 (owned:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)shape)
 (preparation:checked_flat_fused_owned_launch_preparation target source(session_selector _ session)shape(owned_stage_preparation _ _ _ _ _ _ _ _ owned)(session_schema _ session)):
 @exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned):=
 owned_rewrite_exact_step target session original original_selector previous source shape owned
 (ffop_source _ _ _ _ _(fflp_preparation _ _ _ _ _ _ preparation)) shape
 (flat_fused_owned_stage _ _ _ _ _ _ _ _ owned preparation)
 (ffop_signature _ _ _ _ _(fflp_preparation _ _ _ _ _ _ preparation))
 (flat_fused_owned_stage_refines _ _ _ _ _ _ _ _ owned preparation).
Definition prepare_flat_fused_exact_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked).
Proof.
 destruct(flat_fused_parameters_check parameters)eqn:Parameters;[|exact None].
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_flat_fused_owned_launch_preparation target source(session_selector _ session)shape
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned)(session_schema _ session))as[preparation|];[|exact None].
 exact(Some(flat_fused_owned_exact_step target session original original_selector previous source shape owned preparation)).
Defined.
Theorem flat_fused_exact_step_refuses_legacy:forall target session source previous parameters,
 prepare_flat_fused_exact_step target session source(ExistingExecutionStage previous)parameters=None.
Proof. intros;unfold prepare_flat_fused_exact_step;destruct(flat_fused_parameters_check parameters);reflexivity. Qed.
Theorem flat_fused_exact_step_refuses_malformed:forall target session source checked parameters,
 flat_fused_parameters_check parameters=false->prepare_flat_fused_exact_step target session source checked parameters=None.
Proof. intros;unfold prepare_flat_fused_exact_step;rewrite H;reflexivity. Qed.
