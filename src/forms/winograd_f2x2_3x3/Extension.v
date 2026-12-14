(** Generate and re-admit a serial consumer under the original signature.
    Forward candidates carry a separately checked weight producer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Spec.problem Require Import InputContract ValuePremise BaselinePass SourceRefinement.
From Kcert.Analyses.execution Require Import RegionComparison.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import DirectShape WinogradRecipe.
From Kcert.Framework Require Import SourceApi SourceAdmission SourceFamily SourceLaunch SourcePass
  SourceSignature SerialSourceReintake.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Validator Rewrite WeightPack.
Import ListNotations.

Inductive winograd_weights := WinogradTransposed | WinogradForward.
Inductive winograd_failure :=
  | WinogradGeometry (reason:winograd_rejection)
  | WinogradOperandRange | WinogradPack | WinogradEmission | WinogradAdmission | WinogradSignature.
Definition winograd_pack_schema := {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(0,1)]|}.

Definition winograd_range_at premises arg := existsb (fun p=>
  Nat.eqb (premise_argument p) arg && Z.leb (premise_magnitude_power p) 20) premises.
Definition winograd_original_recipe original :=
  match winograd_direct_recipe original with
  | inl recipe=>inl (WinogradTransposed,recipe)
  | inr WinogradSource=>match winograd_forward_recipe original with
    | inl recipe=>inl (WinogradForward,recipe) | inr r=>inr r end
  | inr r=>inr r end.
Definition winograd_serial_kernel target source selector schema (serial:checked_serial_source target source selector schema) :=
  checked_kernel _ _ _ _ (SerialSourceStage serial).

Record winograd_candidate target original selector schema (initial:checked_serial_source target original selector schema) premises := {
  wc_source:normalized_module;
  wc_serial:checked_serial_source target wc_source selector schema;
  wc_layout:winograd_weights;
  wc_shape:wg_shape;
  wc_roles:nat*nat*nat*nat;
  wc_signature:checked_parameters _ _ _ _ (SerialSourceStage initial)=checked_parameters _ _ _ _ (SerialSourceStage wc_serial);
  wc_original:winograd_original_recipe (winograd_serial_kernel _ _ _ _ initial)=inl (wc_layout,(wc_shape,wc_roles));
  wc_consumer:exists syntax ids,wg_source_recipe (winograd_serial_kernel _ _ _ _ wc_serial)=Some (syntax,ids,wc_shape,wc_roles);
  wc_range:let '(x,w,_,_):=wc_roles in winograd_range_at premises x && winograd_range_at premises w=true;
  wc_pack:match wc_layout with WinogradTransposed=>True | WinogradForward=>
    let ni:=tc_fast_z (wg_ic wc_shape) in let no:=tc_fast_z (wg_oc wc_shape) in
    winograd_pack_check ni no winograd_pack_schema (winograd_pack_function ni no)=true end
}.
Definition winograd_prepare target original selector schema (initial:checked_serial_source target original selector schema) premises
    : winograd_candidate _ _ _ _ initial premises + winograd_failure.
Proof.
  destruct (winograd_original_recipe (winograd_serial_kernel _ _ _ _ initial)) as [[layout [shape [[[x w] y] rows]]]|r] eqn:Original;
    [|exact (inr (WinogradGeometry r))].
  destruct (winograd_range_at premises x && winograd_range_at premises w) eqn:Range;[|exact (inr WinogradOperandRange)].
  pose (ni:=tc_fast_z (wg_ic shape)). pose (no:=tc_fast_z (wg_oc shape)).
  pose (pack_ok:=match layout with WinogradTransposed=>true | WinogradForward=>
    winograd_pack_check ni no winograd_pack_schema (winograd_pack_function ni no) end).
  destruct pack_ok eqn:Pack;[|exact (inr WinogradPack)].
  destruct (winograd_rewrite_source shape (x,w,y,rows) original) as [next|];[|exact (inr WinogradEmission)].
  destruct (reintake_serial_source _ _ next _ _ initial) as [serial|];[|exact (inr WinogradAdmission)].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage initial))
    (checked_parameters _ _ _ _ (SerialSourceStage serial))) eqn:Sig;[|exact (inr WinogradSignature)].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Sig.
  destruct (wg_source_recipe (winograd_serial_kernel _ _ _ _ serial)) as [[[[syntax ids] s] args]|] eqn:Consumer;[|exact (inr WinogradEmission)].
  destruct (winograd_shape_eq_dec shape s) as [<-|];[|exact (inr WinogradEmission)].
  destruct (winograd_arguments_eq_dec (x,w,y,rows) args) as [<-|];[|exact (inr WinogradSignature)].
  refine (inl {|wc_serial:=serial;wc_signature:=Sig;wc_original:=Original;wc_range:=Range;wc_consumer:=_;wc_pack:=_|}).
  - eauto.
  - destruct layout;[exact I|exact Pack].
Defined.

(** Binary receipts are bound after planning. Admission holds for the entire
    original signature domain; only the numerical guarantee uses word ranges. *)
Theorem winograd_pass_preserves : forall target original selector schema initial premises
    (c:winograd_candidate target original selector schema initial premises) digest receipt,
  let after:=SerialSourceStage (wc_serial _ _ _ _ _ _ c) in
  source_stage_request _ _ _ _ after digest receipt=true ->
  program_family (source_stage_callers _ _ _ _ (SerialSourceStage initial)) (source_stage_program _ _ _ _ after digest receipt).
Proof.
  intros target original selector schema initial premises c digest receipt after Request.
  apply transport_source_family with (first:=program_contract (source_stage_callers _ _ _ _ after)
    (source_stage_program _ _ _ _ after digest receipt)).
  - exact (source_stage_bind_family _ _ _ _ after _ _ Request).
  - intros input. unfold program_contract.
    pose proof (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial) after (wc_signature _ _ _ _ _ _ c)) as Same.
    split; intros [caller [Contract Adapter]]; exists caller; split; [apply Same| |apply Same|]; assumption.
Qed.
