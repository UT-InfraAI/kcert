(** * The source compiler's guarantee, stated over the trusted specification.
    A caller satisfying the decoded input contract of the original kernel
    observes, from any complete run of the transformed program, a final memory
    that some complete run of the original program also produces. Numerical
    stages allow an observation within a caller-indexed budget instead. The
    compiler proves that its checked stages satisfy these statements
    (framework/SourceLaunch.v and framework/NumericalSourcePass.v). *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence NormalizedInvocation CompactParticipants
  LaunchContext SerialInvocation Invocation SourceInitialization Trace Progress.
From Kcert.Spec.target Require Import Launch Baseline MemoryLayout.
From Kcert.Spec.problem Require Import InputContract SourceRefinement NumericalObservation.
Import ListNotations.
Open Scope Z_scope.

(** Caller contracts are checked at the selected target's index width and memory layout. *)
Definition source_contract_index target := launch_index_width (baseline_launch (selected_contract target)).
Definition source_contract_memory target := layout_memory_config (contract_layout (baseline_layout (selected_contract target))).
Definition decoded_input_contract target kernel schema input : Prop :=
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters kernel)) schema (input_values input) (input_caller input).

(** Callers supply values and global allocations for one serial invocation. *)
Definition serial_input values entries : normalized_invocation_input :=
  {|input_shape:=serial_launch_shape;input_contexts:=[serial_launch_context];input_values:=values;
    input_caller:=entries;input_instances:=[]|}.
Definition launch_caller_contract target kernel schema input : Prop :=
  exists values entries,input=serial_input values entries /\ decoded_input_contract target kernel schema input /\ caller_globalsb entries=true.

(** A launch plan fixes the shape and participants of a program; the caller's data is unchanged. *)
Record source_launch_plan := {
  source_plan_shape:launch_shape;
  source_plan_participants:participant_representation;
  source_plan_dynamic:Z;
}.
Definition source_plan_contexts plan := materialize_participants (source_plan_shape plan) (source_plan_participants plan).
Definition serial_source_launch_plan :=
  {|source_plan_shape:=serial_launch_shape;source_plan_participants:=ExplicitParticipants [serial_launch_context];source_plan_dynamic:=0|}.
Definition source_launch_input plan input :=
  {|input_shape:=source_plan_shape plan;input_contexts:=source_plan_contexts plan;
    input_values:=input_values input;input_caller:=input_caller input;input_instances:=input_instances input|}.

(** A complete run of a program from the caller's input produces this caller-visible memory. *)
Definition source_outcome target source selector plan input memory : Prop :=
  exists prepared schedule final events,
    prepare_source_invocation target source selector (source_launch_input plan input)=Returned prepared /\
    run_trace schedule (prepared_initial prepared)=Returned (final,events) /\ collective_finished final /\
    byte_memory_equiv (program_result_memory input final) memory.

(** Exact guarantee: every outcome of the transformed program is an outcome of the original. *)
Definition source_refines target original candidate selector schema kernel original_plan candidate_plan : Prop :=
  forall input memory,launch_caller_contract target kernel schema input ->
    source_outcome target candidate selector candidate_plan input memory ->
    source_outcome target original selector original_plan input memory.

(** Numerical guarantee: every transformed outcome is within the caller's budget of an original outcome. *)
Definition source_numerical_refines order slots budget target original candidate selector schema kernel original_plan candidate_plan : Prop :=
  forall input actual,launch_caller_contract target kernel schema input ->
    source_outcome target candidate selector candidate_plan input actual ->
    exists reference,source_outcome target original selector original_plan input reference /\
      budgeted_memory_observation order (slots input) (budget input) reference actual.

(** Refinement on the range-restricted caller domain of a v2 contract.
    The reference and candidate may expose different observations, e.g. a
    direct source word and a word published by a multi-launch implementation.
    Premises are interpreted in the original caller's memory. *)
From Kcert.Spec.problem Require Import ValuePremise.

Definition value_premised_numerical_refines {A B:Type} target premises
    (domain:normalized_invocation_input->Prop)
    (reference:normalized_invocation_input->A->Prop)
    (candidate:normalized_invocation_input->B->Prop)
    (within:normalized_invocation_input->A->B->Prop) : Prop :=
  forall input actual, domain input ->
    value_premises_valid (source_contract_index target) (source_contract_memory target)
      (execution_access_context (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context))
      (listed_memory (input_caller input)) (input_values input) premises ->
    candidate input actual -> exists expected, reference input expected /\ within input expected actual.

(** The complete-memory instance uses the same outcomes, slots and budgets
    as [source_numerical_refines]. *)
Definition source_value_premised_numerical_refines premises order slots budget target original candidate
    selector schema kernel original_plan candidate_plan :=
  value_premised_numerical_refines target premises (launch_caller_contract target kernel schema)
    (source_outcome target original selector original_plan) (source_outcome target candidate selector candidate_plan)
    (fun input=>budgeted_memory_observation order (slots input) (budget input)).

Theorem source_value_premised_empty : forall order slots budget target original candidate selector schema kernel
    original_plan candidate_plan,
  source_value_premised_numerical_refines [] order slots budget target original candidate selector schema kernel
    original_plan candidate_plan <->
  source_numerical_refines order slots budget target original candidate selector schema kernel original_plan candidate_plan.
Proof.
  intros;split.
  - intros H input actual Domain Run. apply H;[exact Domain|constructor|exact Run].
  - intros H input actual Domain _ Run. apply H;assumption.
Qed.
