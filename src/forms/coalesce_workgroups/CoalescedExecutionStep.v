(** Finite exact execution constructor for coalescing an admitted owned stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceLaunch SourceFamily SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedOwnedStage.
From Kcert.Framework Require Import OwnedExactStep.
Import ListNotations.
Open Scope string_scope.
Definition coalesced_entry_name:string:="gpu.coalesce_workgroups".
Definition coalesced_entry_description:source_catalog_entry:=
 {|catalog_entry_name:=coalesced_entry_name;catalog_entry_version:=1;
 catalog_entry_stage:=NormalizedGpuStage|}.
Definition decode_coalesced_parameters parameters:option Z:=match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[],[groups],[]=>Some groups|_,_,_=>None end.
Theorem decoded_coalesced_parameters_exact:forall parameters groups,
 decode_coalesced_parameters parameters=Some groups->parameters={|parameter_sites:=[];parameter_integers:=[groups];parameter_strings:=[]|}.
Proof.
 intros[sites integers strings]groups Decoded;destruct sites as[|site sites];[|discriminate].
 destruct integers as[|value integers];[discriminate|];destruct integers as[|extra integers];[|discriminate].
 destruct strings as[|text strings];[|discriminate];inversion Decoded;reflexivity.
Qed.
Definition coalesced_owned_exact_step target(session:source_session target)original original_selector previous source shape
 (owned:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)shape)
 groups(preparation:checked_coalesced_owned_preparation target source(session_selector _ session)shape(owned_stage_preparation _ _ _ _ _ _ _ _ owned)groups)
 (Alignment:config_alignment(source_contract_memory target)Store32=4%Z):
 @exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned):=
 owned_rewrite_exact_step target session original original_selector previous source shape owned
 (cwp_source _ _ _ _ _ _ preparation)(coalesced_launch groups shape)
 (coalesced_owned_stage _ _ _ _ _ _ _ _ owned groups preparation Alignment)
 (cwp_signature _ _ _ _ _ _ preparation)
 (coalesced_owned_stage_refines _ _ _ _ _ _ _ _ owned groups preparation Alignment).
Definition prepare_coalesced_exact_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(parameters:pass_parameters):
 option(@exact_execution_step target session source checked).
Proof.
 destruct(decode_coalesced_parameters parameters)as[groups|];[|exact None].
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(Z.eq_dec(config_alignment(source_contract_memory target)Store32)4)as[Alignment|Different];[|exact None].
 destruct(certify_coalesced_owned_preparation target source(session_selector _ session)shape(owned_stage_preparation _ _ _ _ _ _ _ _ owned)groups)
 as[preparation|];[|exact None].
 exact(Some(coalesced_owned_exact_step target session original original_selector previous source shape owned groups preparation Alignment)).
Defined.
Theorem coalesced_exact_step_refuses_legacy:forall target session source previous parameters,
 prepare_coalesced_exact_step target session source(ExistingExecutionStage previous)parameters=None.
Proof. intros;unfold prepare_coalesced_exact_step;destruct(decode_coalesced_parameters parameters);reflexivity. Qed.
Theorem coalesced_exact_step_refuses_malformed:forall target session source checked parameters,
 decode_coalesced_parameters parameters=None->prepare_coalesced_exact_step target session source checked parameters=None.
Proof. intros;unfold prepare_coalesced_exact_step;rewrite H;reflexivity. Qed.
