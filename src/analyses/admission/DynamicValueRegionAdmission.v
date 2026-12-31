(** * Serial typed loops with bounded dynamic lower values.
    The same geometry theorem admits generated thread starts and serial cleanup
    loops. The serial wrapper uses every checked execution context and retains
    the existing result, initialization, and completion certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
Import ListNotations.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import admission.ExactExportFacts admission.AdmissionCertificate admission.LoopAdmission admission.MappedLoopAdmission admission.ValueRegionAdmission contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree.

Definition unscoped_contextual_instruction iw facts instruction
  (checked:contextual_instruction_admission iw (fun _=>True) facts instruction) :
  instruction_admission iw facts instruction.
Proof.
  refine {|instruction_admission_budget:=contextual_instruction_budget _ _ _ _ checked;
    instruction_admission_next:=contextual_instruction_next _ _ _ _ checked|}.
  intros;eapply contextual_instruction_total;[exact I|eassumption|eassumption|eassumption|eassumption].
Defined.

Definition admit_dynamic_typed_bounded_loop iw facts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Einduction:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts)
  (Earguments:admission_bind_typed inductionfacts arguments types=Some localfacts)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true)
  (checked:value_region_admission iw YieldExit localfacts types body) :=
  unscoped_contextual_instruction iw facts _
    (contextual_typed_bounded_loop iw (fun _=>True) facts lower upper step induction arguments initial results types body geometry
      inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial
      (lift_value_region_admission iw (fun _=>True) YieldExit localfacts types body checked)).

Definition dynamic_loop_induction_upper_bound := loop_induction_upper_bound.

Definition admit_dynamic_stepped_typed_bounded_loop iw facts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Einduction:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (dynamic_loop_induction_upper_bound facts lower geometry))=Some inductionfacts)
  (Earguments:admission_bind_typed inductionfacts arguments types=Some localfacts)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true)
  (checked:value_region_admission iw YieldExit localfacts types body) :=
  unscoped_contextual_instruction iw facts _
    (contextual_stepped_typed_bounded_loop iw (fun _=>True) facts lower upper step induction arguments initial results types body geometry
      inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial
      (lift_value_region_admission iw (fun _=>True) YieldExit localfacts types body checked)).

Definition admit_dynamic_empty_typed_loop iw facts lower upper step induction arguments initial results types body geometry resultfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Hempty:(geometry_upper_bound geometry<=geometry_lower geometry)%Z)
  (Harity:List.length arguments=List.length types)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true) :=
  unscoped_contextual_instruction iw facts _
    (contextual_empty_typed_loop iw (fun _=>True) facts lower upper step induction arguments initial results types body geometry
      resultfacts Hgeometry Hempty Harity Eresults Hinitial).

(** Serial intake reuses the contextual exact branch semantics without a launch
    restriction. Completion is distinct from readonly or phase admission. *)
Definition admit_dynamic_typed_if iw facts condition results types yes no resultfacts
 (Boolean:admission_runtime_operands_check facts [condition] [ScalarType(Integer W1)]=true)
 (Results:admission_bind_typed facts results types=Some resultfacts)
 (Yes:value_region_admission iw YieldExit facts types yes)
 (No:value_region_admission iw YieldExit facts types no) :=
 unscoped_contextual_instruction iw facts _
  (contextual_typed_if iw(fun _=>True)facts condition results types yes no resultfacts Boolean Results
   (lift_value_region_admission iw(fun _=>True)YieldExit facts types yes Yes)
   (lift_value_region_admission iw(fun _=>True)YieldExit facts types no No)).

Definition certify_dynamic_exact_alias iw facts instruction:
 option(instruction_admission iw facts instruction).
Proof.
 destruct instruction as[result operation operands|result view indices|view value indices|
 result view dimension|result source ty|result source offsets sizes steps ty|
 result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
 all:lazymatch goal with
 | |-option(instruction_admission _ _(IfInstruction _ _ _ _ _))=>idtac
 | _=>exact None end.
 destruct(same_yield_alias_operands yes no)as[operands|]eqn:Alias;[|exact None].
 destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
 destruct(admission_runtime_operands_check facts operands types)eqn:Typed;[|exact None].
 destruct(admission_copy_exports facts results facts operands)as[resultfacts|]eqn:Copy;[|exact None].
 destruct(same_yield_alias_shape _ _ _ Alias)as[-> ->].
 exact(Some(unscoped_contextual_instruction iw facts _
  (contextual_exact_alias iw(fun _=>True)facts condition results types operands resultfacts Boolean Typed Copy))).
Defined.
