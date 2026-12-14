(** * Immutable normalized sources and compositional behavioral refinement.
    Admission is separate from an independent mathematical result specification.
    Candidates use the existing baseline interface. No second engine is added. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Resources.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress
  CollectiveRank OperationalConfluence PhaseAdmission PhaseSchedule AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass.

Record modeled_program := {
  program_target:baseline_target;
  program_source:normalized_module;
  program_selector:kernel_selector;
  program_dynamic:Z;
  program_digest:string;
  program_receipt:resource_receipt;
  program_adapter:launch_adapter;
}.
Definition program_contract (contract:normalized_invocation_input->Prop) program actual :=
  exists input,contract input /\ adapt_launch (program_adapter program) input=actual.
Definition program_family contract program :=
  admitted_source_family (program_target program) (program_source program) (program_selector program)
    (program_dynamic program) (program_digest program) (program_receipt program) (program_contract contract program).
Definition program_prepare program input :=
  prepare_normalized_invocation (program_target program) (program_source program) (program_selector program)
    (adapt_launch (program_adapter program) input) (program_dynamic program) (program_digest program) (program_receipt program).
Definition program_result_memory input final :=
  caller_result input (collective_memory (retire_invocation final (input_instances input))).

(** Only a complete execution supplies a source outcome. Memory equivalence
    permits a representation change without discarding caller bytes. *)
Definition program_outcome program input memory : Prop :=
  exists prepared schedule final events,
    program_prepare program input=Returned prepared /\
    run_trace schedule (prepared_initial prepared)=Returned (final,events) /\
    collective_finished final /\ byte_memory_equiv (program_result_memory input final) memory.
Theorem program_outcome_stable : forall program input first second,
  byte_memory_equiv first second -> program_outcome program input first -> program_outcome program input second.
Proof.
  intros program input first second He [prepared [schedule [final [events [Ep [Er [Hf Hm]]]]]]].
  exists prepared,schedule,final,events;split;[exact Ep|];split;[exact Er|];split;[exact Hf|].
  eapply byte_memory_equiv_trans;eassumption.
Qed.
Theorem program_outcome_exists : forall contract program (family:program_family contract program) input,
  contract input -> exists memory,program_outcome program input memory.
Proof.
  intros contract program family input Hi.
  destruct (admitted_family_complete _ _ _ _ _ _ _ family (adapt_launch (program_adapter program) input)
    ltac:(exists input;split;[exact Hi|reflexivity]))
    as [prepared [schedule [final [events [Ep [Ho [Ee [Er [Hf Hall]]]]]]]]].
  exists (program_result_memory input final),prepared,schedule,final,events.
  split;[exact Ep|];split;[exact Er|];split;[exact Hf|apply byte_memory_equiv_refl].
Qed.
Theorem program_canonical_outcome : forall contract program (family:program_family contract program)
  input prepared schedule final events,
  contract input -> program_prepare program input=Returned prepared ->
  run_phase_schedule (collective_variant (prepared_initial prepared)) (prepared_initial prepared)=Returned (schedule,(final,events)) ->
  program_outcome program input (program_result_memory input final).
Proof.
  intros contract program family input prepared schedule final events Hi Ep Et.
  pose (certificate:=family_source_proofs _ _ _ _ _ _ _ family _ prepared
    ltac:(exists input;split;[exact Hi|reflexivity]) Ep).
  destruct (run_phase_schedule_complete _ (phase_operational _ certificate)
    (collective_variant (prepared_initial prepared)) (prepared_initial prepared) (ReachInitial _) (Nat.le_refl _))
    as [other_schedule [other [other_events [Eother Hfinished]]]].
  rewrite Et in Eother;inversion Eother;subst other_schedule other other_events.
  exists prepared,schedule,final,events;split;[exact Ep|];split.
  - exact (run_phase_schedule_erasure _ _ _ _ _ Et).
  - split;[exact Hfinished|apply byte_memory_equiv_refl].
Qed.
Theorem program_maximal_outcome : forall contract program (family:program_family contract program)
  input prepared schedule final events,
  contract input -> program_prepare program input=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  program_outcome program input (program_result_memory input final).
Proof.
  intros contract program family input prepared schedule final events Hi Ep Hmax.
  exists prepared,schedule,final,events;split;[exact Ep|];split;[exact (proj1 Hmax)|];split.
  - eapply admitted_family_every_maximal_finishes;[exact family| |exact Ep|exact Hmax].
    exists input;split;[exact Hi|reflexivity].
  - apply byte_memory_equiv_refl.
Qed.

(** A policy contains proved laws, not an unchecked search assertion.
    Reflexivity requires defined observations. Transitivity is explicit so that
    a pairwise tolerance predicate cannot silently become a composed policy. *)
Record source_observation := {
  observation_domain:normalized_invocation_input->byte_memory->Prop;
  observes:normalized_invocation_input->byte_memory->byte_memory->Prop;
  observes_reflexive:forall input memory,observation_domain input memory -> observes input memory memory;
  observes_transitive:forall input first middle last,
    observes input first middle -> observes input middle last -> observes input first last;
  observes_stable:forall input reference first second,
    byte_memory_equiv first second -> observes input reference first -> observes input reference second;
  observes_defined:forall input reference actual,
    observes input reference actual -> observation_domain input reference /\ observation_domain input actual;
}.
Definition exact_source_observation : source_observation.
Proof.
  refine {|observation_domain:=fun _ _=>True;observes:=fun _=>byte_memory_equiv|}.
  - intros;apply byte_memory_equiv_refl.
  - intros;eapply byte_memory_equiv_trans;eassumption.
  - intros;eapply byte_memory_equiv_trans;eassumption.
  - intros;split;exact I.
Defined.
Definition program_observations_defined contract program policy : Prop :=
  forall input memory,contract input -> program_outcome program input memory -> observation_domain policy input memory.
Definition source_observed_result program policy input memory : Prop :=
  exists reference,program_outcome program input reference /\ observes policy input reference memory.
Theorem source_observed_result_stable : forall program policy input first second,
  byte_memory_equiv first second -> source_observed_result program policy input first -> source_observed_result program policy input second.
Proof.
  intros program policy input first second He [reference [Hr Ho]].
  exists reference;split;[exact Hr|eapply observes_stable;eassumption].
Qed.
Theorem source_observed_result_defined : forall program policy input memory,
  source_observed_result program policy input memory -> observation_domain policy input memory.
Proof. intros program policy input memory [reference [_ Ho]];exact (proj2 (observes_defined _ _ _ _ Ho)). Qed.
Theorem exact_source_observed_result : forall program input memory,
  source_observed_result program exact_source_observation input memory <-> program_outcome program input memory.
Proof.
  intros;split.
  - intros [reference [Hr Ho]];eapply program_outcome_stable;eassumption.
  - intros Hr;exists memory;split;[exact Hr|apply byte_memory_equiv_refl].
Qed.
Definition program_refines policy contract reference candidate : Prop :=
  forall input memory,contract input -> program_outcome candidate input memory -> source_observed_result reference policy input memory.
Theorem program_refines_reflexive : forall policy contract program,
  program_observations_defined contract program policy -> program_refines policy contract program program.
Proof.
  intros policy contract program Hd input memory Hi Hr;exists memory;split;[exact Hr|].
  apply observes_reflexive;exact (Hd input memory Hi Hr).
Qed.
Theorem program_refines_transitive : forall policy contract first middle last,
  program_refines policy contract first middle -> program_refines policy contract middle last ->
  program_refines policy contract first last.
Proof.
  intros policy contract first middle last Hfirst Hlast input memory Hi Hr.
  destruct (Hlast input memory Hi Hr) as [intermediate [Hmiddle Ho]].
  destruct (Hfirst input intermediate Hi Hmiddle) as [reference [Hreference Hrelation]].
  exists reference;split;[exact Hreference|eapply observes_transitive;eassumption].
Qed.

Record normalized_source_problem := {
  source_program:modeled_program;
  source_contract:normalized_invocation_input->Prop;
  source_policy:source_observation;
}.
Record source_admission (problem:normalized_source_problem) := {
  source_family:program_family (source_contract problem) (source_program problem);
  source_observations_defined:program_observations_defined (source_contract problem) (source_program problem) (source_policy problem);
}.
Definition source_behavior_problem problem : baseline_problem :=
  {|problem_input_contract:=source_contract problem;
    problem_output_spec:=source_observed_result (source_program problem) (source_policy problem);
    problem_output_stable:=source_observed_result_stable (source_program problem) (source_policy problem)|}.
Definition exact_source_problem program contract : normalized_source_problem :=
  {|source_program:=program;source_contract:=contract;source_policy:=exact_source_observation|}.
Definition exact_source_admission program contract (family:program_family contract program)
  : source_admission (exact_source_problem program contract) :=
  @Build_source_admission (exact_source_problem program contract) family (fun _ _ _ _=>I).

(** A future AST pass supplies source admission and a relational preservation
    proof. It need not prove an independent mathematical output formula. *)
Definition source_relative_candidate problem (admission:source_admission problem) program
  (family:program_family (source_contract problem) program)
  (refinement:program_refines (source_policy problem) (source_contract problem) (source_program problem) program)
  : baseline_candidate (source_behavior_problem problem).
Proof.
  refine (@Build_baseline_candidate (source_behavior_problem problem)
    (program_target program) (program_source program) (program_selector program) (program_dynamic program)
    (program_digest program) (program_receipt program) (program_adapter program) family _).
  intros actual prepared schedule final events Hactual Ep Et input Hi Ea;subst actual.
  rewrite adapted_caller_result,adapt_instances.
  apply (refinement input _ Hi).
  exact (program_canonical_outcome _ _ family input prepared schedule final events Hi Ep Et).
Defined.
Definition initial_source_candidate problem (admission:source_admission problem)
  : baseline_candidate (source_behavior_problem problem) :=
  source_relative_candidate problem admission (source_program problem) (source_family _ admission)
    (program_refines_reflexive _ _ _ (source_observations_defined _ admission)).
Theorem source_relative_candidate_all_results : forall problem admission program family refinement
  input prepared schedule final events,
  source_contract problem input ->
  candidate_prepare _ (source_relative_candidate problem admission program family refinement) input=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  source_observed_result (source_program problem) (source_policy problem) input (program_result_memory input final).
Proof.
  intros problem admission program family refinement input prepared schedule final events Hi Ep Hmax.
  exact (baseline_candidate_all_results (source_behavior_problem problem)
    (source_relative_candidate problem admission program family refinement) input prepared schedule final events Hi Ep Hmax).
Qed.

(** Compatibility with existing certificates. A weak independent output
    specification is insufficient: the bridge requires unique observed results. *)
Definition candidate_program problem (candidate:baseline_candidate problem) : modeled_program :=
  {|program_target:=candidate_target _ candidate;program_source:=candidate_source _ candidate;
    program_selector:=candidate_selector _ candidate;program_dynamic:=candidate_dynamic _ candidate;
    program_digest:=candidate_digest _ candidate;program_receipt:=candidate_receipt _ candidate;
    program_adapter:=candidate_adapter _ candidate|}.
Definition candidate_program_family problem (candidate:baseline_candidate problem)
  : program_family (problem_input_contract problem) (candidate_program problem candidate) := candidate_family _ candidate.
Theorem candidate_program_outcome_spec : forall problem (candidate:baseline_candidate problem) input memory,
  problem_input_contract problem input -> program_outcome (candidate_program problem candidate) input memory ->
  problem_output_spec problem input memory.
Proof.
  intros problem candidate input memory Hi [prepared [schedule [final [events [Ep [Er [Hf He]]]]]]].
  eapply problem_output_stable;[exact He|].
  exact (baseline_candidate_all_results problem candidate input prepared schedule final events Hi Ep
    (finished_execution_maximal _ _ _ _ Er Hf)).
Qed.
Definition unique_problem_results problem : Prop := forall input first second,
  problem_input_contract problem input -> problem_output_spec problem input first ->
  problem_output_spec problem input second -> byte_memory_equiv first second.
Theorem unique_candidates_refine_source : forall problem (reference candidate:baseline_candidate problem),
  unique_problem_results problem -> program_refines exact_source_observation (problem_input_contract problem)
    (candidate_program problem reference) (candidate_program problem candidate).
Proof.
  intros problem reference candidate Hunique input memory Hi Hr.
  apply exact_source_observed_result.
  destruct (program_outcome_exists _ _ (candidate_program_family _ reference) input Hi) as [source_memory Hsource].
  eapply program_outcome_stable;[|exact Hsource].
  exact (Hunique input source_memory memory Hi
    (candidate_program_outcome_spec _ _ _ _ Hi Hsource) (candidate_program_outcome_spec _ _ _ _ Hi Hr)).
Qed.
Definition candidate_source_problem problem (reference:baseline_candidate problem) :=
  exact_source_problem (candidate_program problem reference) (problem_input_contract problem).
Definition candidate_source_admission problem (reference:baseline_candidate problem)
  : source_admission (candidate_source_problem problem reference) :=
  exact_source_admission _ _ (candidate_program_family _ reference).
Definition rebase_unique_candidate problem (reference candidate:baseline_candidate problem)
  (unique:unique_problem_results problem)
  : baseline_candidate (source_behavior_problem (candidate_source_problem problem reference)) :=
  source_relative_candidate (candidate_source_problem problem reference)
    (candidate_source_admission problem reference) (candidate_program problem candidate)
    (candidate_program_family problem candidate) (unique_candidates_refine_source problem reference candidate unique).
Theorem rebase_unique_candidate_preserves_spec : forall problem reference candidate unique input prepared schedule final events,
  problem_input_contract problem input ->
  candidate_prepare _ (rebase_unique_candidate problem reference candidate unique) input=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  problem_output_spec problem input (program_result_memory input final).
Proof.
  intros;exact (baseline_candidate_all_results problem candidate input prepared schedule final events H H0 H1).
Qed.
