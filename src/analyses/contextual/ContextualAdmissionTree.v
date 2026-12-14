(** * Structural scoped admission certificates.
    A tree keeps the admitted instruction results, loop geometry, body, and
    following region. Residual execution can use these parts after a step.
    Erasure returns the existing semantic region-admission certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Analyses Require Import admission.LoopAdmission admission.MappedLoopAdmission admission.ProgramAdmission admission.AdmissionCertificate contextual.ContextualAdmission.
Import ListNotations.
Open Scope Z_scope.

Lemma primitive_instruction_budget_independent : forall instruction iw cfg context first_fuel first_run second_fuel second_run env memory,
  primitive_instruction instruction=true ->
  eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=
    eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory.
Proof. destruct instruction;intros;cbn [primitive_instruction] in H;try discriminate;reflexivity. Qed.
Theorem contextual_primitive_step_total : forall iw scope facts instruction
    (checked:contextual_instruction_admission iw scope facts instruction) cfg context base env memory,
  primitive_instruction instruction=true -> scope context -> check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base (contextual_instruction_next _ _ _ _ checked) local /\
    memory_initialized_extension base final.
Proof.
  intros iw scope facts instruction checked cfg context base env memory Hprimitive Hscope Hcontext Henv Hmemory.
  destruct (contextual_instruction_total _ _ _ _ checked cfg context base env memory
    (N.to_nat (contextual_instruction_budget _ _ _ _ checked)) Hscope Hcontext Henv Hmemory ltac:(lia))
    as [local [final [E [Hlocal Hfinal]]]].
  exists local,final;split;[|auto].
  rewrite (primitive_instruction_budget_independent instruction iw cfg context
    0 no_nested_runner (N.to_nat (contextual_instruction_budget _ _ _ _ checked))
    (eval_region_in_context (N.to_nat (contextual_instruction_budget _ _ _ _ checked)) iw cfg context) env memory Hprimitive);exact E.
Qed.

Inductive contextual_admission_tree iw (scope:thread_execution_context->Prop) :
    region_exit->admission_facts->structured_region->Type :=
  | ContextualTreeEnd : forall expected facts kind,
      exit_eqb kind expected=true -> contextual_admission_tree iw scope expected facts (RegionEnd kind [])
  | ContextualTreePrimitive : forall expected facts instruction following
      (checked:contextual_instruction_admission iw scope facts instruction),
      primitive_instruction instruction=true ->
      contextual_admission_tree iw scope expected (contextual_instruction_next _ _ _ _ checked) following ->
      contextual_admission_tree iw scope expected facts (RegionDo instruction following)
  | ContextualTreeLoop : forall expected facts lower upper step induction body following geometry localfacts,
      check_mapped_loop_geometry iw facts lower upper step geometry=true ->
      admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts ->
      contextual_admission_tree iw scope YieldExit localfacts body ->
      contextual_admission_tree iw scope expected facts following ->
      contextual_admission_tree iw scope expected facts
        (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following).
Fixpoint contextual_tree_admission iw scope expected facts region
    (tree:contextual_admission_tree iw scope expected facts region) {struct tree} :
    contextual_region_admission iw scope expected facts region.
Proof.
  destruct tree as [expected facts kind E|expected facts instruction following checked Hprimitive rest|
    expected facts lower upper step induction body following geometry localfacts Hgeometry Ebind checked rest].
  - exact (contextual_empty_region iw scope expected facts kind E).
  - exact (contextual_sequence iw scope expected facts instruction following checked
      (contextual_tree_admission iw scope _ _ _ rest)).
  - exact (contextual_sequence iw scope expected facts _ following
      (contextual_bounded_loop iw scope facts lower upper step induction body geometry localfacts Hgeometry Ebind
        (contextual_tree_admission iw scope _ _ _ checked))
      (contextual_tree_admission iw scope _ _ _ rest)).
Defined.
Fixpoint certify_contextual_tree iw scope
    (instruction_checker:forall facts instruction,option (contextual_instruction_admission iw scope facts instruction))
    expected facts region {struct region} : option (contextual_admission_tree iw scope expected facts region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct ids;[|exact None];destruct (exit_eqb kind expected) eqn:E;[|exact None].
    exact (Some (ContextualTreeEnd iw scope expected facts kind E)).
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name].
    all:try (match goal with
      | |- option (contextual_admission_tree _ _ _ _ (RegionDo ?node _))=>
        lazymatch node with
        | ForInstruction _ _ _ _ _ _ _ _ _=>fail
        | _=>destruct (primitive_instruction node) eqn:Hprimitive;[|exact None];
          destruct (instruction_checker facts node) as [checked|];[|exact None];
          destruct (certify_contextual_tree iw scope instruction_checker expected (contextual_instruction_next _ _ _ _ checked) following)
            as [rest|];[|exact None];
          exact (Some (ContextualTreePrimitive iw scope expected facts node following checked Hprimitive rest))
        end end).
    destruct arguments;[|exact None];destruct initial;[|exact None];destruct results;[|exact None];destruct types;[|exact None].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|exact None].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeometry;[|exact None].
    destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
      as [localfacts|] eqn:Ebind;[|exact None].
    destruct (certify_contextual_tree iw scope instruction_checker YieldExit localfacts body) as [checked|];[|exact None].
    destruct (certify_contextual_tree iw scope instruction_checker expected facts following) as [rest|];[|exact None].
    exact (Some (ContextualTreeLoop iw scope expected facts lower upper step induction body following geometry localfacts
      Hgeometry Ebind checked rest)).
Defined.
Definition certify_contextual_mapped_tree iw shape expected facts region :=
  certify_contextual_tree iw (launch_context_scope shape) (certify_contextual_launch_instruction iw shape) expected facts region.
