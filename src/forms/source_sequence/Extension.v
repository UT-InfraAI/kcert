(** Finite composition of an immutable compiled source catalog.
    The script contains pass data only. Every component invokes its existing
    constructor, and the resulting complete-memory refinements compose. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceLaunch.
Import ListNotations.
Open Scope string_scope.

Record source_sequence_request := {
 sequence_request_name:string;
 sequence_request_version:nat;
 sequence_request_parameters:pass_parameters
}.
Definition source_sequence_take {A}(count:nat)(values:list A):option(list A*list A):=
 if Nat.leb count(List.length values)then Some(firstn count values,skipn count values)else None.
Definition source_sequence_countb maximum value:=(0<=?value)%Z&&(value<=?maximum)%Z.
Definition source_sequence_siteb value:=source_sequence_countb 100000 value.
Fixpoint decode_source_sequence count (integers:list Z)(strings:list string):option(list source_sequence_request):=
 match count with
 |O=>match integers,strings with [],[]=>Some[]|_,_=>None end
 |S rest=>match integers,strings with
 |version::sites::numbers::texts::payload,name::names=>
  if ((0<?version)%Z&&source_sequence_countb 100000 version&&
      source_sequence_countb 64 sites&&source_sequence_countb 4096 numbers&&
      source_sequence_countb 4096 texts)%bool then
   match source_sequence_take(Z.to_nat sites)payload with
   |Some(path,after_path)=>if forallb source_sequence_siteb path then
    match source_sequence_take(Z.to_nat numbers)after_path,source_sequence_take(Z.to_nat texts)names with
    |Some(values,following),Some(words,following_names)=>
     match decode_source_sequence rest following following_names with
     |Some tail=>Some({|sequence_request_name:=name;sequence_request_version:=Z.to_nat version;
       sequence_request_parameters:={|parameter_sites:=map Z.to_nat path;
        parameter_integers:=values;parameter_strings:=words|}|}::tail)
     |None=>None end
    |_,_=>None end else None
   |None=>None end else None
 |_,_=>None end end.
Definition source_sequence_parameters parameters:=
 match parameter_sites parameters,parameter_integers parameters with
 |[],count::payload=>if ((0<?count)%Z&&source_sequence_countb 256 count)%bool then
   decode_source_sequence(Z.to_nat count)payload(parameter_strings parameters)else None
 |_,_=>None end.

Section Sequence.
Context target selector schema (catalog:list(source_extension target selector schema)).
Definition source_sequence_identity source(checked:checked_source_stage target source selector schema):
 source_step target source selector schema checked.
Proof.
 refine{|step_source:=source;step_checked:=checked;step_parameters:=eq_refl;step_refinement:=_|}.
 apply checked_source_refinement_refl.
Defined.
Definition source_sequence_compose source(checked:checked_source_stage target source selector schema)
 (first:source_step target source selector schema checked)
 (second:source_step target(step_source _ _ _ _ _ first)selector schema(step_checked _ _ _ _ _ first)):
 source_step target source selector schema checked.
Proof.
 refine{|step_source:=step_source _ _ _ _ _ second;step_checked:=step_checked _ _ _ _ _ second;
  step_parameters:=eq_trans(step_parameters _ _ _ _ _ first)(step_parameters _ _ _ _ _ second);
  step_refinement:=_|}.
 eapply checked_source_refinement_trans;
  [exact(step_parameters _ _ _ _ _ first)|exact(step_refinement _ _ _ _ _ first)|exact(step_refinement _ _ _ _ _ second)].
Defined.
Fixpoint checked_source_sequence requests source(checked:checked_source_stage target source selector schema)
 {struct requests}:option(source_step target source selector schema checked):=
 match requests with
 |[]=>Some(source_sequence_identity source checked)
 |request::tail=>match lookup_source_extension target selector schema catalog(sequence_request_name request)with
 |Some extension=>if Nat.eqb(sequence_request_version request)(source_extension_version _ _ _ extension)then
  match source_extension_stage _ _ _ extension with
  |NormalizedGpuStage=>match source_extension_apply _ _ _ extension source checked(sequence_request_parameters request)with
   |Some first=>match checked_source_sequence tail(step_source _ _ _ _ _ first)(step_checked _ _ _ _ _ first)with
    |Some second=>Some(source_sequence_compose source checked first second)|None=>None end
   |None=>None end
  |_=>None end else None
 |None=>None end end.
Definition source_sequence_extension:source_extension target selector schema:=
 {|source_extension_name:="source.transform_sequence";source_extension_version:=1;
 source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>match source_sequence_parameters parameters with
 |Some requests=>checked_source_sequence requests source checked|None=>None end|}.
Theorem source_sequence_complete_memory:forall requests source checked step,
 checked_source_sequence requests source checked=Some step->
 source_stage_refines target source(step_source _ _ _ _ _ step)selector schema checked(step_checked _ _ _ _ _ step).
Proof. intros;exact(step_refinement _ _ _ _ _ step). Qed.
Theorem source_sequence_signature_preserved:forall requests source checked step,
 checked_source_sequence requests source checked=Some step->
 checked_parameters _ _ _ _ checked=checked_parameters _ _ _ _(step_checked _ _ _ _ _ step).
Proof. intros;exact(step_parameters _ _ _ _ _ step). Qed.
End Sequence.
