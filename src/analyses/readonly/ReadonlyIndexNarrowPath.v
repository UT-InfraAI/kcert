(** * Source-derived readonly narrowing under checked typed loop scopes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ValueRegionAdmission admission.LoopAdmission base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain rewrite.ScalarReplayRewrite execution.ExecutionBudget readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts readonly.ReadonlyIndexNarrowing execution.BoundedIndexControl.
From Kcert.Analyses Require Import admission.ProgramAdmission admission.AdmissionRegistry execution.StructuredEquality.
Import ListNotations.

Record scoped_index_narrow_refinement iw bound facts first second := {
  scoped_index_narrow_extra:nat;
  scoped_index_narrow_complete:forall fuel cfg context base expected types env memory values final,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> environment_absent_above bound env ->
    bounded_structured_region bound first ->
    eval_region_in_context fuel iw cfg context expected types first env memory=Returned (values,final) ->
    eval_region_in_context (scoped_index_narrow_extra+fuel)%nat iw cfg context expected types second env memory=
      Returned (values,final)
}.

Definition readonly_narrow_scoped iw bound facts first second
    (checked:readonly_narrow_coupling iw bound bound facts first second) :
  scoped_index_narrow_refinement iw bound facts first second.
Proof.
  refine {|scoped_index_narrow_extra:=readonly_narrow_extra _ _ _ _ _ _ checked|}.
  intros fuel cfg context base expected types env memory values final Context Models Memory Absent Bounded Executed.
  eapply (readonly_narrow_complete _ _ _ _ _ _ checked);
    [exact Context|exact Models|exact Memory|lia|exact Bounded|apply environments_agree_below_refl|exact Absent|exact Executed].
Defined.

Definition scoped_index_narrow_readonly_prefix iw bound facts instruction following next
    (Readonly:readonly_prefix_primitiveb instruction=true)
    (admitted:instruction_admission iw facts instruction)
    (rest:scoped_index_narrow_refinement iw bound (instruction_admission_next _ _ _ admitted) following next) :
  scoped_index_narrow_refinement iw bound facts (RegionDo instruction following) (RegionDo instruction next).
Proof.
  refine {|scoped_index_narrow_extra:=scoped_index_narrow_extra _ _ _ _ _ rest|}.
  intros fuel cfg context base expected types env memory values final Context Models Memory Absent Bounded Executed.
  apply bounded_structured_do in Bounded as [HeadBound TailBound].
  destruct fuel as [|fuel];[cbn [eval_region_in_context] in Executed;rewrite Context in Executed;discriminate|].
  replace (scoped_index_narrow_extra _ _ _ _ _ rest+S fuel)%nat with
    (S (scoped_index_narrow_extra _ _ _ _ _ rest+fuel)) by lia.
  cbn [eval_region_in_context] in Executed |- *;rewrite Context in Executed |- *;
    cbn [bind_execution] in Executed |- *.
  rewrite <-(readonly_prefix_primitive_fuel instruction iw cfg context fuel
    (scoped_index_narrow_extra _ _ _ _ _ rest+fuel)%nat
    (eval_region_in_context fuel iw cfg context)
    (eval_region_in_context (scoped_index_narrow_extra _ _ _ _ _ rest+fuel)%nat iw cfg context)
    env memory Readonly).
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[local state]|reason| |reason|reason] eqn:Step;cbn [bind_execution] in Executed |- *;try discriminate.
  destruct (readonly_instruction_admitted_after_success iw facts instruction admitted cfg context base env memory fuel
    (eval_region_in_context fuel iw cfg context) local state Readonly Context Models Memory Step) as [Local State].
  eapply (scoped_index_narrow_complete _ _ _ _ _ rest);
    [exact Context|exact Local|exact State| |exact TailBound|exact Executed].
  eapply bounded_instruction_absent_above;[exact HeadBound|exact Absent|exact Step].
Defined.

Definition scoped_index_narrow_loop iw bound facts lower upper step induction arguments initial results carried_types
    body next_body following geometry inductionfacts bodyfacts
    (Geometry:check_loop_geometry iw facts lower upper step geometry=true)
    (Induction:admission_bind facts induction
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts)
    (Arguments:admission_bind_typed inductionfacts arguments carried_types=Some bodyfacts)
    (Initial:admission_runtime_operands_check facts initial carried_types=true)
    (admitted:value_region_admission iw YieldExit bodyfacts carried_types body)
    (changed:scoped_index_narrow_refinement iw bound bodyfacts body next_body) :
  scoped_index_narrow_refinement iw bound facts
    (RegionDo (ForInstruction lower upper step induction arguments initial results carried_types body) following)
    (RegionDo (ForInstruction lower upper step induction arguments initial results carried_types next_body) following).
Proof.
  refine {|scoped_index_narrow_extra:=scoped_index_narrow_extra _ _ _ _ _ changed|}.
  intros fuel cfg context base expected types env memory values final Context Models Memory Absent Bounded Executed.
  apply bounded_structured_do in Bounded as [LoopBound TailBound].
  destruct (bounded_for_replay_body _ _ _ _ _ _ _ _ _ _ LoopBound) as [Binders BodyBound].
  destruct fuel as [|fuel];[cbn [eval_region_in_context] in Executed;rewrite Context in Executed;discriminate|].
  replace (scoped_index_narrow_extra _ _ _ _ _ changed+S fuel)%nat with
    (S (scoped_index_narrow_extra _ _ _ _ _ changed+fuel)) by lia.
  cbn [eval_region_in_context] in Executed |- *;rewrite Context in Executed |- *;
    cbn [bind_execution] in Executed |- *.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ForInstruction lower upper step induction arguments initial results carried_types body) env memory)
    as [[local state]|reason| |reason|reason] eqn:Step;cbn [bind_execution] in Executed;try discriminate.
  assert (Next:eval_instruction_in_context iw cfg context
    (scoped_index_narrow_extra _ _ _ _ _ changed+fuel)%nat
    (eval_region_in_context (scoped_index_narrow_extra _ _ _ _ _ changed+fuel)%nat iw cfg context)
    (ForInstruction lower upper step induction arguments initial results carried_types next_body) env memory=Returned (local,state)).
  { eapply (for_admitted_body_budget_complete iw cfg context fuel
      (scoped_index_narrow_extra _ _ _ _ _ changed) bound facts base env memory lower upper step induction arguments initial results
      carried_types body next_body geometry inductionfacts bodyfacts admitted local state);
      [exact Geometry|exact Induction|exact Arguments|exact Initial|exact Context|exact Models|exact Memory|exact Absent|exact Binders| |exact Step].
    intros body_env before out after BodyModels BodyAbsent Before First.
    eapply (scoped_index_narrow_complete _ _ _ _ _ changed);
      [exact Context|exact BodyModels|exact Before|exact BodyAbsent|exact BodyBound|exact First]. }
  rewrite Next;cbn [bind_execution].
  eapply region_budget_complete with (fuel:=fuel);[lia|exact Executed].
Defined.

Definition certify_scoped_index_narrow_loop iw bound facts body
    (body_checker:forall local second,option (scoped_index_narrow_refinement iw bound local body second))
    lower upper step induction arguments initial results carried_types following second :
  option (scoped_index_narrow_refinement iw bound facts
    (RegionDo (ForInstruction lower upper step induction arguments initial results carried_types body) following) second).
Proof.
  destruct second as [kind ids|actual next];[exact None|].
  destruct actual as [result operation operands|result view indices|view value indices|
    result view dimension|result source ty|result source offsets sizes steps ty|
    result operation operands|operation operands|condition branch_results branch_types yes no|
    next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body|
    result operation operands|name].
  all:try (lazymatch goal with
    | |- option (scoped_index_narrow_refinement _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _))=>fail
    | _=>exact None end).
  destruct (structured_instruction_eq_dec
    (ForInstruction lower upper step induction arguments initial results carried_types body)
    (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types body))
    as [Header|Different];[inversion Header;subst|exact None].
  destruct (structured_region_eq_dec following next) as [Tail|Different];[subst next|exact None].
  destruct (derive_loop_geometry facts next_lower next_upper next_step) as [geometry|];[|exact None].
  destruct (check_loop_geometry iw facts next_lower next_upper next_step geometry) eqn:Geometry;[|exact None].
  destruct (admission_bind facts next_induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))) as [inductionfacts|] eqn:Induction;[|exact None].
  destruct (admission_bind_typed inductionfacts next_arguments next_types) as [bodyfacts|] eqn:Arguments;[|exact None].
  destruct (admission_runtime_operands_check facts next_initial next_types) eqn:Initial;[|exact None].
  destruct (certify_value_region default_admission_rules iw YieldExit bodyfacts next_types [] 0 body)
    as [admitted|failure];[|exact None].
  destruct (body_checker bodyfacts next_body) as [changed|];[|exact None].
  exact (Some (scoped_index_narrow_loop iw bound facts next_lower next_upper next_step next_induction next_arguments next_initial
    next_results next_types body next_body following geometry inductionfacts bodyfacts Geometry Induction Arguments Initial admitted changed)).
Defined.

Fixpoint certify_scoped_index_narrow iw bound facts (width:integer_width) (path:list nat) first second {struct first} :
  option (scoped_index_narrow_refinement iw bound facts first second).
Proof.
  destruct path as [|position rest];[exact None|].
  destruct position as [|position].
  - destruct first as [kind ids|instruction following];[exact None|].
    destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results carried_types body|
      result operation operands|name].
    all:try (lazymatch goal with
      | |- option (scoped_index_narrow_refinement _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _) _)=>fail
      | _=>exact None end).
    destruct rest as [|position rest].
    + refine (certify_scoped_index_narrow_loop iw bound facts body _ lower upper step induction arguments initial results carried_types
        following second).
      intros local next_body.
      destruct (certify_readonly_index_narrow iw bound bound local width body next_body) as [checked|];[|exact None].
      exact (Some (readonly_narrow_scoped iw bound local body next_body checked)).
    + refine (certify_scoped_index_narrow_loop iw bound facts body _ lower upper step induction arguments initial results carried_types
        following second).
      intros local next_body.
      exact (certify_scoped_index_narrow iw bound local width (position::rest) body next_body).
  - destruct first as [kind ids|instruction following];[exact None|].
    destruct second as [kind ids|actual next];[exact None|].
    destruct (structured_instruction_eq_dec actual instruction) as [Same|Different];[subst actual|exact None].
    destruct (readonly_prefix_primitiveb instruction) eqn:Readonly;[|exact None].
    destruct (certify_registered_instruction default_admission_rules iw facts instruction) as [admitted|];[|exact None].
    destruct (certify_scoped_index_narrow iw bound (instruction_admission_next _ _ _ admitted) width (position::rest) following next)
      as [changed|];[|exact None].
    exact (Some (scoped_index_narrow_readonly_prefix iw bound facts instruction following next Readonly admitted changed)).
Defined.

