(** * Common modeled candidates and checked passes over a fixed caller problem
    Launch adapters preserve caller arguments, allocations, and scratch instances.
    Candidate certificates derive source admission and independent caller results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress CollectiveRank
  StaticScratch AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
Import ListNotations.

Record launch_adapter := {
  adapt_launch:normalized_invocation_input->normalized_invocation_input;
  adapt_values:forall input,input_values (adapt_launch input)=input_values input;
  adapt_caller:forall input,input_caller (adapt_launch input)=input_caller input;
  adapt_instances:forall input,input_instances (adapt_launch input)=input_instances input;
}.
Definition identity_launch_adapter : launch_adapter :=
  {|adapt_launch:=fun input=>input;adapt_values:=fun _=>eq_refl;
    adapt_caller:=fun _=>eq_refl;adapt_instances:=fun _=>eq_refl|}.
Definition adapted_contract problem adapter actual : Prop := exists input,
  problem_input_contract problem input /\ adapt_launch adapter input=actual.
Definition adapted_output problem adapter actual memory : Prop := forall input,
  problem_input_contract problem input -> adapt_launch adapter input=actual -> problem_output_spec problem input memory.
Definition adapted_problem problem adapter : baseline_problem :=
  {|problem_input_contract:=adapted_contract problem adapter;problem_output_spec:=adapted_output problem adapter;
    problem_output_stable:=fun actual first second He Hresult input Hi Ei=>
      problem_output_stable problem input first second He (Hresult input Hi Ei)|}.
Lemma adapted_caller_result : forall adapter input memory,
  caller_result (adapt_launch adapter input) memory=caller_result input memory.
Proof. intros;unfold caller_result;rewrite adapt_caller;reflexivity. Qed.
Definition transport_source_family target source selector dynamic digest receipt first second
  (family:admitted_source_family target source selector dynamic digest receipt first)
  (Hcontract:forall input,first input<->second input)
  : admitted_source_family target source selector dynamic digest receipt second.
Proof.
  constructor.
  - destruct (family_nonempty _ _ _ _ _ _ _ family) as [input Hi];exists input;apply Hcontract;exact Hi.
  - intros input Hi;apply (family_initialization _ _ _ _ _ _ _ family);apply Hcontract;exact Hi.
  - intros input prepared Hi Ep;apply (family_source_proofs _ _ _ _ _ _ _ family input prepared);[apply Hcontract;exact Hi|exact Ep].
Defined.
Theorem transport_canonical_refinement : forall target source selector dynamic digest receipt first second,
  (forall input,problem_input_contract second input -> problem_input_contract first input) ->
  (forall input memory,problem_output_spec first input memory -> problem_output_spec second input memory) ->
  canonical_source_refinement target source selector dynamic digest receipt first ->
  canonical_source_refinement target source selector dynamic digest receipt second.
Proof. intros target source selector dynamic digest receipt first second Hinput Houtput Href input prepared schedule final events Hi Ep Et.
  apply Houtput;eapply Href;[apply Hinput;exact Hi|exact Ep|exact Et]. Qed.
Record baseline_candidate (problem:baseline_problem) := {
  candidate_target:baseline_target;
  candidate_source:normalized_module;
  candidate_selector:kernel_selector;
  candidate_dynamic:Z;
  candidate_digest:string;
  candidate_receipt:resource_receipt;
  candidate_adapter:launch_adapter;
  candidate_family:admitted_source_family candidate_target candidate_source candidate_selector candidate_dynamic
    candidate_digest candidate_receipt (problem_input_contract (adapted_problem problem candidate_adapter));
  candidate_refinement:canonical_source_refinement candidate_target candidate_source candidate_selector candidate_dynamic
    candidate_digest candidate_receipt (adapted_problem problem candidate_adapter);
}.
Definition candidate_prepare problem (candidate:baseline_candidate problem) input :=
  prepare_normalized_invocation (candidate_target _ candidate) (candidate_source _ candidate) (candidate_selector _ candidate)
    (adapt_launch (candidate_adapter _ candidate) input) (candidate_dynamic _ candidate) (candidate_digest _ candidate) (candidate_receipt _ candidate).
Definition candidate_execute problem (candidate:baseline_candidate problem) input fuel :=
  execute_normalized_invocation fuel (candidate_target _ candidate) (candidate_source _ candidate) (candidate_selector _ candidate)
    (adapt_launch (candidate_adapter _ candidate) input) (candidate_dynamic _ candidate) (candidate_digest _ candidate) (candidate_receipt _ candidate).
Theorem baseline_candidate_all_results : forall problem (candidate:baseline_candidate problem) input prepared schedule final events,
  problem_input_contract problem input -> candidate_prepare problem candidate input=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  problem_output_spec problem input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros problem candidate input prepared schedule final events Hi Ep Emax.
  pose proof (admitted_family_all_results_match _ _ _ _ _ _ (adapted_problem problem (candidate_adapter _ candidate))
    (candidate_family _ candidate) (candidate_refinement _ candidate) _ prepared schedule final events
    ltac:(exists input;split;[exact Hi|reflexivity]) Ep Emax) as Hresult.
  specialize (Hresult input Hi eq_refl);rewrite adapted_caller_result,adapt_instances in Hresult;exact Hresult.
Qed.
Theorem baseline_candidate_complete : forall problem (candidate:baseline_candidate problem) input,
  problem_input_contract problem input -> exists prepared schedule final events,
  candidate_prepare problem candidate input=Returned prepared /\
  candidate_execute problem candidate input (collective_variant (prepared_initial prepared))=
    Returned (schedule,(retire_invocation final (input_instances input),events)) /\
  collective_finished final /\
  problem_output_spec problem input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros problem candidate input Hi.
  destruct (admitted_family_complete _ _ _ _ _ _ _ (candidate_family _ candidate) (adapt_launch (candidate_adapter _ candidate) input)
    ltac:(exists input;split;[exact Hi|reflexivity])) as [prepared [schedule [final [events [Ep [Ho [Ee [Et [Hf Hall]]]]]]]]].
  exists prepared,schedule,final,events;split;[exact Ep|];split.
  - unfold candidate_execute;rewrite adapt_instances in Ee;exact Ee.
  - split;[exact Hf|];eapply baseline_candidate_all_results;[exact Hi|exact Ep|eapply finished_execution_maximal;eassumption].
Qed.

(** The representation stays private to its registry. A pass changes that representation.
    The common checker validates both bound artifacts before it returns a rewrite. *)
Record baseline_registry (problem:baseline_problem) (representation:Type) := {
  registry_admitted:representation->Prop;
  registry_check:representation->bool;
  registry_check_sound:forall current,registry_check current=true -> registry_admitted current;
  registry_candidate:forall current,registry_admitted current -> baseline_candidate problem;
}.
Definition checked_pass_apply problem representation parameters (registry:baseline_registry problem representation)
  (rewrite:representation->parameters->option representation) current params :=
  if registry_check _ _ registry current then match rewrite current params with
    | Some next=>if registry_check _ _ registry next then Some next else None | None=>None end else None.
Theorem checked_pass_apply_sound : forall problem representation parameters (registry:baseline_registry problem representation)
  rewrite current params next,
  checked_pass_apply problem representation parameters registry rewrite current params=Some next ->
  registry_admitted _ _ registry current /\ rewrite current params=Some next /\ registry_admitted _ _ registry next.
Proof.
  intros problem representation parameters registry rewrite current params next E;unfold checked_pass_apply in E.
  destruct (registry_check _ _ registry current) eqn:Ec;[|discriminate].
  destruct (rewrite current params) as [rewritten|] eqn:Er;[|discriminate].
  destruct (registry_check _ _ registry rewritten) eqn:En;[|discriminate];inversion E;subst rewritten.
  split;[apply registry_check_sound;exact Ec|];split;[reflexivity|apply registry_check_sound;exact En].
Qed.
Theorem checked_pass_preserves_problem : forall problem representation parameters (registry:baseline_registry problem representation)
  rewrite current params next,
  checked_pass_apply problem representation parameters registry rewrite current params=Some next ->
  exists evidence:registry_admitted _ _ registry next,forall input,problem_input_contract problem input ->
  exists prepared schedule final events,
    candidate_prepare problem (registry_candidate _ _ registry next evidence) input=Returned prepared /\
    candidate_execute problem (registry_candidate _ _ registry next evidence) input (collective_variant (prepared_initial prepared))=
      Returned (schedule,(retire_invocation final (input_instances input),events)) /\ collective_finished final /\
    problem_output_spec problem input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros problem representation parameters registry rewrite current params next E.
  destruct (checked_pass_apply_sound _ _ _ _ _ _ _ _ E) as [Hcurrent [Hrewrite Hnext]].
  exists Hnext;intros input Hi;apply baseline_candidate_complete;exact Hi.
Qed.
