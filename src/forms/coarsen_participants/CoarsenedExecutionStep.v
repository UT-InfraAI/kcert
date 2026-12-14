(** Finite exact execution constructor for coarsening an admitted owned stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceLaunch SourceFamily SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch.
From Kcert.Forms.coarsen_participants Require Import CoarsenedOwnedStage CoarsenedPreparedLayouts.
From Kcert.Framework Require Import OwnedExactStep.
Import ListNotations.
Open Scope string_scope.
Definition coarsened_entry_name:string:="gpu.coarsen_participants".
Definition coarsened_entry_description:source_catalog_entry:=
 {|catalog_entry_name:=coarsened_entry_name;catalog_entry_version:=1;
 catalog_entry_stage:=NormalizedGpuStage|}.
Definition decode_coarsened_parameters parameters:option Z:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[],[factor],[]=>Some factor|_,_,_=>None end.
Theorem decoded_coarsened_parameters_exact:forall parameters factor,
 decode_coarsened_parameters parameters=Some factor->parameters={|parameter_sites:=[];parameter_integers:=[factor];parameter_strings:=[]|}.
Proof.
 intros[sites integers strings]factor Decoded;destruct sites as[|site sites];[|discriminate].
 destruct integers as[|value integers];[discriminate|];destruct integers as[|extra integers];[|discriminate].
 destruct strings as[|text strings];[|discriminate];inversion Decoded;reflexivity.
Qed.
Definition coarsened_owned_exact_step target(session:source_session target)original original_selector previous source shape
 (owned:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)shape)
 factor(preparation:checked_coarsened_owned_preparation target source(session_selector _ session)shape(owned_stage_preparation _ _ _ _ _ _ _ _ owned)factor)
 (layouts:checked_coarsened_entry_layouts _ _ _ _ _ _ preparation):
 @exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned):=
 owned_rewrite_exact_step target session original original_selector previous source shape owned
 (cop_source _ _ _ _ _ _ preparation)(coarsened_launch factor shape)
 (coarsened_owned_stage _ _ _ _ _ _ _ _ owned factor preparation layouts)
 (cop_signature _ _ _ _ _ _ preparation)
 (coarsened_owned_stage_refines _ _ _ _ _ _ _ _ owned factor preparation layouts).
Definition prepare_coarsened_exact_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked).
Proof.
 destruct(decode_coarsened_parameters parameters)as[factor|];[|exact None].
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_coarsened_owned_preparation target source(session_selector _ session)shape(owned_stage_preparation _ _ _ _ _ _ _ _ owned)factor)
 as[preparation|];[|exact None].
 destruct(certify_coarsened_entry_layouts _ _ _ _ _ _ preparation)as[layouts|];[|exact None].
 exact(Some(coarsened_owned_exact_step target session original original_selector previous source shape owned factor preparation layouts)).
Defined.
Theorem coarsened_exact_step_refuses_legacy:forall target session source previous parameters,
 prepare_coarsened_exact_step target session source(ExistingExecutionStage previous)parameters=None.
Proof. intros;unfold prepare_coarsened_exact_step;destruct(decode_coarsened_parameters parameters);reflexivity. Qed.
Theorem coarsened_exact_step_refuses_malformed:forall target session source checked parameters,
 decode_coarsened_parameters parameters=None->prepare_coarsened_exact_step target session source checked parameters=None.
Proof. intros;unfold prepare_coarsened_exact_step;rewrite H;reflexivity. Qed.
