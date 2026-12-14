(** * The existing typed NaN observation policy for immutable source behavior.
    Output readability is an admission condition, not a mathematical kernel
    result. Numerical executions retain the existing source coupling boundary. *)
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding NormalizedInvocation FloatingExecution Progress.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass SourceRefinement
  FloatingObservation FloatingSource.

Definition floating_source_observation (order:byte_order)
  (slots:normalized_invocation_input->list floating_output_slot) : source_observation.
Proof.
  refine {|observation_domain:=fun input=>floating_observation_defined order (slots input);
    observes:=fun input=>floating_memory_observation order (slots input)|}.
  - intros;apply floating_memory_observation_refl;assumption.
  - intros;eapply floating_memory_observation_trans;eassumption.
  - intros input reference first second He Ho.
    eapply floating_memory_observation_trans;[exact Ho|].
    apply exact_memory_implies_floating_observation;[exact He|].
    exact (proj2 (floating_memory_observation_defined _ _ _ _ Ho)).
  - intros;apply floating_memory_observation_defined;assumption.
Defined.
Definition floating_source_problem program contract order slots : normalized_source_problem :=
  {|source_program:=program;source_contract:=contract;source_policy:=floating_source_observation order slots|}.
Definition floating_source_admission program contract order slots
  (family:program_family contract program)
  (defined:program_observations_defined contract program (floating_source_observation order slots))
  : source_admission (floating_source_problem program contract order slots) :=
  @Build_source_admission (floating_source_problem program contract order slots) family defined.
Definition floating_source_behavior_problem (program:modeled_program) (contract:normalized_invocation_input->Prop)
  (order:byte_order) (slots:normalized_invocation_input->list floating_output_slot) : floating_baseline_problem.
Proof.
  refine {|floating_problem_contract:=contract;floating_problem_order:=order;floating_problem_slots:=slots;
    floating_problem_spec:=source_observed_result program (floating_source_observation order slots)|}.
  - intros;exact (source_observed_result_defined _ _ _ _ H).
  - intros input left right Ho [reference [Hr Hrelation]].
    exists reference;split;[exact Hr|].
    exact (floating_memory_observation_trans order (slots input) reference left right Hrelation Ho).
Defined.

(** This result uses the source-derived specification. A caller still supplies
    the existing numerical coupling and actual trace admission certificates. *)
Theorem floating_source_numerical_results : forall reference candidate contract order slots
  (family:admitted_floating_source_family (program_target candidate) (program_source candidate)
    (program_selector candidate) (program_dynamic candidate) (program_digest candidate) (program_receipt candidate)
    (floating_source_behavior_problem reference contract order slots)),
  canonical_source_refinement (program_target candidate) (program_source candidate) (program_selector candidate)
    (program_dynamic candidate) (program_digest candidate) (program_receipt candidate)
    (floating_reference_problem (floating_source_behavior_problem reference contract order slots)) ->
  forall input prepared final events,contract input ->
  prepare_normalized_invocation (program_target candidate) (program_source candidate)
    (program_selector candidate) input (program_dynamic candidate) (program_digest candidate) (program_receipt candidate)=
    Returned prepared ->
  numerical_maximal (prepared_initial prepared) final events ->
  collective_finished final /\
  source_observed_result reference (floating_source_observation order slots) input (numerical_caller_observe input final).
Proof. intros;exact (floating_family_all_results_match _ _ _ _ _ _ _ family H input prepared final events H0 H1 H2). Qed.

(** Load scheduling retains the launch. This bridge supplies the canonical
    premise above directly from relational source preservation. *)
Theorem floating_candidate_canonical_refinement : forall reference candidate contract order slots
  (admission:source_admission (floating_source_problem reference contract order slots))
  (family:program_family contract candidate),
  program_refines (floating_source_observation order slots) contract reference candidate ->
  program_adapter candidate=identity_launch_adapter ->
  canonical_source_refinement (program_target candidate) (program_source candidate) (program_selector candidate)
    (program_dynamic candidate) (program_digest candidate) (program_receipt candidate)
    (floating_reference_problem (floating_source_behavior_problem reference contract order slots)).
Proof.
  intros reference candidate contract order slots admission family Href Hid input prepared schedule final events Hi Ep Et.
  assert (Ea:adapt_launch (program_adapter candidate) input=input) by (rewrite Hid;reflexivity).
  pose (certified:=source_relative_candidate (floating_source_problem reference contract order slots)
    admission candidate family Href).
  assert (Hactual:adapted_contract (source_behavior_problem (floating_source_problem reference contract order slots))
    (program_adapter candidate) input) by (exists input;split;[exact Hi|exact Ea]).
  pose proof (candidate_refinement _ certified input prepared schedule final events Hactual Ep Et) as Hresult.
  exact (Hresult input Hi Ea).
Qed.
