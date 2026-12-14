(** * Structural scoped admission with typed scalar loop results.
    The tree retains the body and parent facts for each resumable loop. Its
    semantic view supplies a fuel bound for each physical execution context. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep.
From Kcert.Analyses Require Import admission.ExactExportFacts admission.LoopAdmission admission.MappedLoopAdmission admission.ProgramAdmission admission.AdmissionCertificate admission.ValueRegionAdmission contextual.ContextualAdmission contextual.ContextualValueAdmission admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition same_yield_alias_operands yes no:option(list nat):=match yes,no with
 |RegionEnd YieldExit first,RegionEnd YieldExit second=>
  if list_eq_dec Nat.eq_dec first second then Some first else None
 |_,_=>None end.
Lemma same_yield_alias_shape:forall yes no operands,
 same_yield_alias_operands yes no=Some operands->
 yes=RegionEnd YieldExit operands/\no=RegionEnd YieldExit operands.
Proof.
 intros yes no operands Equal.
 destruct yes as[[|]yes_ids|yes_instruction yes_tail];
 destruct no as[[|]no_ids|no_instruction no_tail];
 cbn[same_yield_alias_operands]in Equal;try discriminate.
 destruct(list_eq_dec Nat.eq_dec yes_ids no_ids)as[Same|Different];[|discriminate].
 injection Equal as <-;subst no_ids;split;reflexivity.
Defined.

Inductive contextual_value_tree iw (scope:thread_execution_context->Prop) :
    region_exit->admission_facts->list runtime_type->structured_region->Type :=
  | ContextualValueEnd : forall expected facts types kind ids,
      exit_eqb kind expected=true -> admission_runtime_operands_check facts ids types=true ->
      contextual_value_tree iw scope expected facts types (RegionEnd kind ids)
  | ContextualValuePrimitive : forall expected facts types instruction following
      (checked:contextual_instruction_admission iw scope facts instruction),
      primitive_instruction instruction=true ->
      contextual_value_tree iw scope expected (contextual_instruction_next _ _ _ _ checked) types following ->
      contextual_value_tree iw scope expected facts types (RegionDo instruction following)
  | ContextualValueLoop : forall expected facts types lower upper step induction arguments initial results carried_types
      body following geometry inductionfacts localfacts resultfacts,
      check_mapped_loop_geometry iw facts lower upper step geometry=true ->
      admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
      admission_bind_typed inductionfacts arguments carried_types=Some localfacts ->
      admission_bind_typed facts results carried_types=Some resultfacts ->
      admission_runtime_operands_check facts initial carried_types=true ->
      contextual_value_tree iw scope YieldExit localfacts carried_types body ->
      contextual_value_tree iw scope expected resultfacts types following ->
      contextual_value_tree iw scope expected facts types
        (RegionDo (ForInstruction lower upper step induction arguments initial results carried_types body) following)
  | ContextualValueEmptyLoop : forall expected facts types lower upper step induction arguments initial results carried_types
      body following geometry resultfacts,
      check_mapped_loop_geometry iw facts lower upper step geometry=true ->
      geometry_upper_bound geometry<=geometry_lower geometry ->
      length arguments=length carried_types ->
      admission_bind_typed facts results carried_types=Some resultfacts ->
      admission_runtime_operands_check facts initial carried_types=true ->
      contextual_value_tree iw scope expected resultfacts types following ->
      contextual_value_tree iw scope expected facts types
        (RegionDo (ForInstruction lower upper step induction arguments initial results carried_types body) following)
  | ContextualValueIf : forall expected facts types condition results branch_types yes no following resultfacts,
      admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]=true ->
      admission_bind_typed facts results branch_types=Some resultfacts ->
      contextual_value_tree iw scope YieldExit facts branch_types yes ->
      contextual_value_tree iw scope YieldExit facts branch_types no ->
      contextual_value_tree iw scope expected resultfacts types following ->
      contextual_value_tree iw scope expected facts types
        (RegionDo (IfInstruction condition results branch_types yes no) following)
  | ContextualValueAlias : forall expected facts types condition results branch_types operands following resultfacts,
      admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true->
      admission_runtime_operands_check facts operands branch_types=true->
      admission_copy_exports facts results facts operands=Some resultfacts->
      contextual_value_tree iw scope expected resultfacts types following->
      contextual_value_tree iw scope expected facts types
       (RegionDo(IfInstruction condition results branch_types(RegionEnd YieldExit operands)(RegionEnd YieldExit operands))following).

Fixpoint contextual_value_tree_admission iw scope expected facts types region
    (tree:contextual_value_tree iw scope expected facts types region) {struct tree} :
    contextual_value_region_admission iw scope expected facts types region.
Proof.
  destruct tree as [expected facts types kind ids Eexit Hids|
    expected facts types instruction following checked Hprimitive rest|
    expected facts types lower upper step induction arguments initial results carried_types body following geometry
      inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial checked rest|
    expected facts types lower upper step induction arguments initial results carried_types body following geometry
      resultfacts Hgeometry Hempty Harity Eresults Hinitial rest|
    expected facts types condition results branch_types yes no following resultfacts Hcondition Eresults checked_yes checked_no rest|
    expected facts types condition results branch_types operands following resultfacts Hcondition Htyped Hcopy rest].
  - exact (contextual_value_terminator iw scope expected facts types kind ids Eexit Hids).
  - exact (contextual_value_sequence iw scope expected facts types instruction following checked
      (contextual_value_tree_admission iw scope _ _ _ _ rest)).
  - exact (contextual_value_sequence iw scope expected facts types _ following
      (contextual_typed_bounded_loop iw scope facts lower upper step induction arguments initial results carried_types body geometry
        inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial
        (contextual_value_tree_admission iw scope _ _ _ _ checked))
      (contextual_value_tree_admission iw scope _ _ _ _ rest)).
  - exact (contextual_value_sequence iw scope expected facts types _ following
      (contextual_empty_typed_loop iw scope facts lower upper step induction arguments initial results carried_types body geometry
        resultfacts Hgeometry Hempty Harity Eresults Hinitial)
      (contextual_value_tree_admission iw scope _ _ _ _ rest)).
  - exact (contextual_value_sequence iw scope expected facts types _ following
      (contextual_typed_if iw scope facts condition results branch_types yes no resultfacts Hcondition Eresults
        (contextual_value_tree_admission iw scope _ _ _ _ checked_yes)
        (contextual_value_tree_admission iw scope _ _ _ _ checked_no))
      (contextual_value_tree_admission iw scope _ _ _ _ rest)).
  - exact(contextual_value_sequence iw scope expected facts types _ following
     (contextual_exact_alias iw scope facts condition results branch_types operands resultfacts Hcondition Htyped Hcopy)
     (contextual_value_tree_admission iw scope _ _ _ _ rest)).
Defined.

Fixpoint certify_contextual_value_tree iw scope
    (instruction_checker:forall facts instruction,option (contextual_instruction_admission iw scope facts instruction))
    expected facts types region {struct region} : option (contextual_value_tree iw scope expected facts types region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:Eexit;[|exact None].
    destruct (admission_runtime_operands_check facts ids types) eqn:Hids;[|exact None].
    exact (Some (ContextualValueEnd iw scope expected facts types kind ids Eexit Hids)).
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results branch_types yes no|
      lower upper step induction arguments initial results carried_types body|result operation operands|name].
    all:try (match goal with
      | |- option (contextual_value_tree _ _ _ _ _ (RegionDo ?node _))=>
        lazymatch node with
        | ForInstruction _ _ _ _ _ _ _ _ _=>fail
        | IfInstruction _ _ _ _ _=>fail
        | _=>destruct (primitive_instruction node) eqn:Hprimitive;[|exact None];
          destruct (instruction_checker facts node) as [checked|];[|exact None];
          destruct (certify_contextual_value_tree iw scope instruction_checker expected
            (contextual_instruction_next _ _ _ _ checked) types following) as [rest|];[|exact None];
          exact (Some (ContextualValuePrimitive iw scope expected facts types node following checked Hprimitive rest))
        end end).
    + destruct(same_yield_alias_operands yes no)as[operands|]eqn:Alias.
      * destruct(admission_runtime_operands_check facts[condition][ScalarType(Integer W1)])eqn:Boolean;[|exact None].
        destruct(admission_runtime_operands_check facts operands branch_types)eqn:Typed;[|exact None].
        destruct(admission_copy_exports facts results facts operands)as[resultfacts|]eqn:Copy;[|exact None].
        destruct(certify_contextual_value_tree iw scope instruction_checker expected resultfacts types following)as[rest|];[|exact None].
        destruct(same_yield_alias_shape _ _ _ Alias)as[-> ->].
        exact(Some(ContextualValueAlias iw scope expected facts types condition results branch_types operands following resultfacts
         Boolean Typed Copy rest)).
      * destruct (admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]) eqn:Hcondition;[|exact None].
      destruct (admission_bind_typed facts results branch_types) as [resultfacts|] eqn:Eresults;[|exact None].
      destruct (certify_contextual_value_tree iw scope instruction_checker YieldExit facts branch_types yes) as [checked_yes|];[|exact None].
      destruct (certify_contextual_value_tree iw scope instruction_checker YieldExit facts branch_types no) as [checked_no|];[|exact None].
      destruct (certify_contextual_value_tree iw scope instruction_checker expected resultfacts types following) as [rest|];[|exact None].
      exact (Some (ContextualValueIf iw scope expected facts types condition results branch_types yes no following resultfacts
        Hcondition Eresults checked_yes checked_no rest)).
    + destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|exact None].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeometry;[|exact None].
    destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
      as [inductionfacts|] eqn:Einduction;[|exact None].
    destruct (admission_bind_typed inductionfacts arguments carried_types) as [localfacts|] eqn:Earguments;[|exact None].
    destruct (admission_bind_typed facts results carried_types) as [resultfacts|] eqn:Eresults;[|exact None].
    destruct (admission_runtime_operands_check facts initial carried_types) eqn:Hinitial;[|exact None].
    destruct (certify_contextual_value_tree iw scope instruction_checker expected resultfacts types following) as [rest|];[|exact None].
    destruct (geometry_upper_bound geometry<=?geometry_lower geometry) eqn:Hempty.
    * apply Z.leb_le in Hempty.
      exact (Some (ContextualValueEmptyLoop iw scope expected facts types lower upper step induction arguments initial results carried_types
        body following geometry resultfacts Hgeometry Hempty (admission_bind_typed_length _ _ _ _ Earguments) Eresults Hinitial rest)).
    * destruct (certify_contextual_value_tree iw scope instruction_checker YieldExit localfacts carried_types body) as [checked|];[|exact None].
      exact (Some (ContextualValueLoop iw scope expected facts types lower upper step induction arguments initial results carried_types
        body following geometry inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial checked rest)).
Defined.
Definition certify_contextual_mapped_value_tree iw shape expected facts types region :=
  certify_contextual_value_tree iw (launch_context_scope shape) (certify_contextual_launch_instruction iw shape)
    expected facts types region.
