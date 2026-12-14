(** * Modeled programs with an explicit owned invocation path.
    Legacy programs retain their adapter and exact execution behavior. Owned
    programs bind preparation directly to the actual generated attributions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress CollectiveRank
  PhaseAdmission PhaseSchedule OperationalConfluence AttributedInvocation NormalizedInvocation TraceAdmission FiniteMemory Interleaving.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass SourceRefinement.
From Kcert.Framework Require Import SourceLaunch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import OwnedSourceStage.
Import ListNotations.

Inductive extended_modeled_program :=
  | LegacyProgram(program:modeled_program)
  | CompilerOwnedProgram(target:baseline_target)(source:normalized_module)(selector:kernel_selector)(shape:launch_shape)
      (preparation:owned_source_preparation target source selector shape)(digest:string)(receipt:resource_receipt).

Definition extended_program_target program :=match program with
  | LegacyProgram previous=>program_target previous | CompilerOwnedProgram target _ _ _ _ _ _=>target end.
Definition extended_program_source program :=match program with
  | LegacyProgram previous=>program_source previous | CompilerOwnedProgram _ source _ _ _ _ _=>source end.
Definition extended_program_selector program :=match program with
  | LegacyProgram previous=>program_selector previous | CompilerOwnedProgram _ _ selector _ _ _ _=>selector end.
Definition extended_program_dynamic program :=match program with
  | LegacyProgram previous=>program_dynamic previous | CompilerOwnedProgram _ _ _ _ _ _ _=>0%Z end.
Definition extended_program_digest program :=match program with
  | LegacyProgram previous=>program_digest previous | CompilerOwnedProgram _ _ _ _ _ digest _=>digest end.
Definition extended_program_receipt program :=match program with
  | LegacyProgram previous=>program_receipt previous | CompilerOwnedProgram _ _ _ _ _ _ receipt=>receipt end.
Definition extended_program_input program input :=match program with
  | LegacyProgram previous=>adapt_launch(program_adapter previous)input
  | CompilerOwnedProgram _ _ _ _ preparation _ _=>owned_source_input _ _ _ _ preparation input end.

Definition extended_program_contract (contract:normalized_invocation_input->Prop) program actual :Prop :=
  exists input,contract input /\extended_program_input program input=actual.
Definition extended_program_family contract program :=
  admitted_source_family(extended_program_target program)(extended_program_source program)(extended_program_selector program)
    (extended_program_dynamic program)(extended_program_digest program)(extended_program_receipt program)
    (extended_program_contract contract program).
Definition extended_program_prepare program input :=
  prepare_normalized_invocation(extended_program_target program)(extended_program_source program)(extended_program_selector program)
    (extended_program_input program input)(extended_program_dynamic program)(extended_program_digest program)(extended_program_receipt program).
Definition extended_program_execute program input fuel :=
  execute_normalized_invocation fuel(extended_program_target program)(extended_program_source program)(extended_program_selector program)
    (extended_program_input program input)(extended_program_dynamic program)(extended_program_digest program)(extended_program_receipt program).
Definition extended_program_result_memory program input final :=
  caller_result input(collective_memory(retire_invocation final(input_instances(extended_program_input program input)))).
Definition extended_program_outcome program input memory :Prop :=
  exists invocation schedule final events,
    extended_program_prepare program input=Returned invocation /\
    run_trace schedule(prepared_initial invocation)=Returned(final,events) /\collective_finished final /\
    byte_memory_equiv(extended_program_result_memory program input final)memory.

Theorem extended_program_input_preserves_values : forall program input,
  input_values(extended_program_input program input)=input_values input.
Proof. intros[previous|target source selector shape preparation digest receipt]input;[apply adapt_values|reflexivity]. Qed.
Theorem extended_program_input_preserves_caller : forall program input,
  input_caller(extended_program_input program input)=input_caller input.
Proof. intros[previous|target source selector shape preparation digest receipt]input;[apply adapt_caller|reflexivity]. Qed.
Theorem extended_program_caller_projection : forall program input memory,
  caller_result(extended_program_input program input)memory=caller_result input memory.
Proof. intros;unfold caller_result;rewrite extended_program_input_preserves_caller;reflexivity. Qed.

Theorem extended_program_prepare_legacy : forall program input,
  extended_program_prepare(LegacyProgram program)input=program_prepare program input.
Proof. reflexivity. Qed.
Theorem extended_program_family_legacy : forall contract program,
  extended_program_family contract(LegacyProgram program)=program_family contract program.
Proof. reflexivity. Qed.
Theorem extended_program_result_legacy : forall program input final,
  extended_program_result_memory(LegacyProgram program)input final=program_result_memory input final.
Proof. intros;unfold extended_program_result_memory;cbn[extended_program_input];rewrite adapt_instances;reflexivity. Qed.
Theorem extended_program_outcome_legacy : forall program input memory,
  extended_program_outcome(LegacyProgram program)input memory <->program_outcome program input memory.
Proof.
  intros;unfold extended_program_outcome,program_outcome;rewrite extended_program_prepare_legacy;
    setoid_rewrite extended_program_result_legacy;reflexivity.
Qed.
Theorem extended_program_prepare_owned : forall target source selector shape preparation digest receipt input,
  extended_program_prepare(CompilerOwnedProgram target source selector shape preparation digest receipt)input=
    owned_source_bound_prepare _ _ _ _ preparation digest receipt input.
Proof. reflexivity. Qed.

Theorem extended_program_outcome_stable : forall program input first second,
  byte_memory_equiv first second ->extended_program_outcome program input first ->extended_program_outcome program input second.
Proof.
  intros program input first second Equal[invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact Run|];split;[exact Finished|].
  eapply byte_memory_equiv_trans;eassumption.
Qed.

Theorem extended_program_outcome_exists : forall contract program(family:extended_program_family contract program)input,
  contract input ->exists memory,extended_program_outcome program input memory.
Proof.
  intros contract program family input Caller.
  destruct(admitted_family_complete _ _ _ _ _ _ _ family(extended_program_input program input)
    ltac:(exists input;split;[exact Caller|reflexivity]))
    as[invocation[schedule[final[events[Initialized[Origin[Execute[Run[Finished Other]]]]]]]]].
  exists(extended_program_result_memory program input final),invocation,schedule,final,events.
  split;[exact Initialized|];split;[exact Run|];split;[exact Finished|apply byte_memory_equiv_refl].
Qed.

Theorem extended_program_complete_execution : forall contract program(family:extended_program_family contract program)input,
  contract input ->exists invocation schedule final events,
  extended_program_prepare program input=Returned invocation /\
  extended_program_execute program input(collective_variant(prepared_initial invocation))=
    Returned(schedule,(retire_invocation final(input_instances(extended_program_input program input)),events)) /\
  collective_finished final /\extended_program_outcome program input(extended_program_result_memory program input final).
Proof.
  intros contract program family input Caller.
  destruct(admitted_family_complete _ _ _ _ _ _ _ family(extended_program_input program input)
    ltac:(exists input;split;[exact Caller|reflexivity]))
    as[invocation[schedule[final[events[Initialized[Origin[Execute[Run[Finished Other]]]]]]]]].
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact Execute|];split;[exact Finished|].
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact Run|];
    split;[exact Finished|apply byte_memory_equiv_refl].
Qed.

Theorem extended_program_actual_trace_admission : forall contract program(family:extended_program_family contract program)
  input invocation schedule final events,
  contract input ->extended_program_prepare program input=Returned invocation ->
  run_trace schedule(prepared_initial invocation)=Returned(final,events) ->
  check_finite_trace(launch_index_width(baseline_launch(selected_contract(extended_program_target program))))
    (settings_memory(baseline_settings(extended_program_target program)(input_shape(extended_program_input program input))))
    (prepared_entries(extended_program_input program input))events=true.
Proof.
  intros contract program family input invocation schedule final events Caller Initialized Run.
  eapply admitted_family_actual_trace_admission;
    [exact family|exists input;split;[exact Caller|reflexivity]|exact Initialized|exact Run].
Qed.

Theorem extended_program_maximal_outcome : forall contract program(family:extended_program_family contract program)
  input invocation schedule final events,
  contract input ->extended_program_prepare program input=Returned invocation ->
  maximal_finite_execution(prepared_initial invocation)schedule final events ->
  extended_program_outcome program input(extended_program_result_memory program input final).
Proof.
  intros contract program family input invocation schedule final events Caller Initialized Maximal.
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact(proj1 Maximal)|];split.
  - eapply admitted_family_every_maximal_finishes;
      [exact family|exists input;split;[exact Caller|reflexivity]|exact Initialized|exact Maximal].
  - apply byte_memory_equiv_refl.
Qed.

Definition owned_stage_program target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape)digest receipt :=
  CompilerOwnedProgram target source selector shape(owned_stage_preparation _ _ _ _ _ _ _ _ stage)digest receipt.
Definition owned_stage_request target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape)digest receipt :=
  owned_source_resource_check _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)digest receipt.

Definition owned_stage_bind_family target original original_selector schema previous source selector shape stage digest receipt
  (Resources:owned_stage_request target original original_selector schema previous source selector shape stage digest receipt=true)
  :extended_program_family(owned_stage_callers _ _ _ _ _ _ _ _ stage)(owned_stage_program _ _ _ _ _ _ _ _ stage digest receipt).
Proof.
  constructor.
  - destruct(owned_stage_nonempty _ _ _ _ _ _ _ _ stage)as[input Caller].
    exists(owned_stage_input _ _ _ _ _ _ _ _ stage input),input;split;[exact Caller|reflexivity].
  - intros actual[input[Caller Equal]];subst actual.
    destruct(owned_stage_initialization _ _ _ _ _ _ _ _ stage _ Caller)as[invocation Initialized];exists invocation.
    exact(proj2(owned_source_bind_prepare _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)
      digest receipt input invocation Resources)Initialized).
  - intros actual invocation[input[Caller Equal]]Initialized;subst actual.
    apply(owned_stage_certificate _ _ _ _ _ _ _ _ stage input invocation Caller).
    exact(proj1(owned_source_bind_prepare _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)
      digest receipt input invocation Resources)Initialized).
Defined.

Theorem owned_stage_bind_outcome : forall target original original_selector schema previous source selector shape stage digest receipt input memory,
  owned_stage_request target original original_selector schema previous source selector shape stage digest receipt=true ->
  (extended_program_outcome(owned_stage_program _ _ _ _ _ _ _ _ stage digest receipt)input memory <->
    owned_stage_outcome _ _ _ _ _ _ _ _ stage input memory).
Proof.
  intros target original original_selector schema previous source selector shape stage digest receipt input memory Resources.
  unfold extended_program_outcome,owned_stage_outcome;
  split;intros[invocation[schedule[final[events[Initialized Rest]]]]];
    exists invocation,schedule,final,events;split;[|exact Rest| |exact Rest].
  - exact(proj1(owned_source_bind_prepare _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)
      digest receipt input invocation Resources)Initialized).
  - exact(proj2(owned_source_bind_prepare _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)
      digest receipt input invocation Resources)Initialized).
Qed.

(** Observations use the existing policy laws. *)
Definition extended_source_observed_result program policy input memory :Prop :=
  exists reference,extended_program_outcome program input reference /\observes policy input reference memory.
Theorem extended_source_observed_result_stable : forall program policy input first second,
  byte_memory_equiv first second ->extended_source_observed_result program policy input first ->
  extended_source_observed_result program policy input second.
Proof. intros program policy input first second Equal[reference[Outcome Relation]];
  exists reference;split;[exact Outcome|eapply observes_stable;eassumption]. Qed.
Theorem extended_source_observed_result_legacy : forall program policy input memory,
  extended_source_observed_result(LegacyProgram program)policy input memory <->source_observed_result program policy input memory.
Proof. intros;unfold extended_source_observed_result,source_observed_result;setoid_rewrite extended_program_outcome_legacy;reflexivity. Qed.
Theorem extended_exact_observed_result : forall program input memory,
  extended_source_observed_result program exact_source_observation input memory <->extended_program_outcome program input memory.
Proof.
  intros;split.
  - intros[reference[Outcome Relation]];eapply extended_program_outcome_stable;eassumption.
  - intros Outcome;exists memory;split;[exact Outcome|apply byte_memory_equiv_refl].
Qed.
Definition extended_program_refines policy contract reference candidate :Prop :=
  forall input memory,contract input ->extended_program_outcome candidate input memory ->
    extended_source_observed_result reference policy input memory.
Theorem extended_program_refines_legacy : forall policy contract reference candidate,
  extended_program_refines policy contract(LegacyProgram reference)(LegacyProgram candidate) <->
    program_refines policy contract reference candidate.
Proof.
  intros;unfold extended_program_refines,program_refines;
    setoid_rewrite extended_program_outcome_legacy;setoid_rewrite extended_source_observed_result_legacy;reflexivity.
Qed.
Theorem extended_program_refines_transitive : forall policy contract first middle last,
  extended_program_refines policy contract first middle ->extended_program_refines policy contract middle last ->
  extended_program_refines policy contract first last.
Proof.
  intros policy contract first middle last First Last input memory Caller Outcome.
  destruct(Last input memory Caller Outcome)as[intermediate[Middle LastRelation]].
  destruct(First input intermediate Caller Middle)as[reference[Reference FirstRelation]].
  exists reference;split;[exact Reference|eapply observes_transitive;eassumption].
Qed.

Theorem owned_stage_refinement_bind : forall target original original_selector schema previous source selector shape stage
  first_digest first_receipt next_digest next_receipt,
  (forall input memory,owned_stage_callers target original original_selector schema previous source selector shape stage input ->
    owned_stage_outcome _ _ _ _ _ _ _ _ stage input memory ->source_stage_outcome _ _ _ _ previous input memory) ->
  source_stage_request _ _ _ _ previous first_digest first_receipt=true ->
  owned_stage_request _ _ _ _ _ _ _ _ stage next_digest next_receipt=true ->
  extended_program_refines exact_source_observation(source_stage_callers _ _ _ _ previous)
    (LegacyProgram(source_stage_program _ _ _ _ previous first_digest first_receipt))
    (owned_stage_program _ _ _ _ _ _ _ _ stage next_digest next_receipt).
Proof.
  intros target original original_selector schema previous source selector shape stage first_digest first_receipt next_digest next_receipt
    Refinement OriginalResources CandidateResources input memory Caller Outcome.
  apply extended_exact_observed_result;apply(proj2(extended_program_outcome_legacy _ _ _)).
  apply(proj2(source_stage_bind_outcome _ _ _ _ previous _ _ _ _ OriginalResources)).
  apply Refinement;[exact Caller|apply(proj1(owned_stage_bind_outcome _ _ _ _ _ _ _ _ stage _ _ _ _ CandidateResources));exact Outcome].
Qed.
