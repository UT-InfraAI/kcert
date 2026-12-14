(** * Admission of an explicit compiler-owned source stage.
    A pass supplies the universal phase proof. Callers supply values and
    allocations under the unchanged original contract. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Barrier Trace Progress CollectiveRank
  PhaseAdmission PhaseSchedule BinaryPhaseSchedule OperationalConfluence StaticScratch AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource SourceRefinement.
From Kcert.Framework Require Import SourceLaunch.
From Kcert.Framework Require Import OwnedSourcePreparation.
Import ListNotations.

Record admitted_owned_source_stage target original original_selector schema
  (previous:checked_source_stage target original original_selector schema) source selector shape := {
  owned_stage_preparation:owned_source_preparation target source selector shape;
  owned_stage_parameter_preservation:decoded_function_parameters(owned_preparation_kernel _ _ _ _ owned_stage_preparation)=
    source_stage_parameters _ _ _ _ previous;
  owned_stage_phase_producer:forall input invocation,
    source_stage_callers _ _ _ _ previous input ->
    owned_source_prepare _ _ _ _ owned_stage_preparation input=Returned invocation ->
    phase_source_certificate(prepared_initial invocation);
}.

Definition owned_stage_callers target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape) :=
  source_stage_callers _ _ _ _ previous.
Definition owned_stage_prepare target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape) :=
  owned_source_prepare _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage).
Definition owned_stage_input target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape) :=
  owned_source_input _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage).
Definition owned_stage_result_memory target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape)input final :=
  caller_result input(collective_memory(retire_invocation final(input_instances(owned_stage_input _ _ _ _ _ _ _ _ stage input)))).
Definition owned_stage_outcome target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape)input memory :Prop :=
  exists invocation schedule final events,
    owned_stage_prepare _ _ _ _ _ _ _ _ stage input=Returned invocation /\
    run_trace schedule(prepared_initial invocation)=Returned(final,events) /\collective_finished final /\
    byte_memory_equiv(owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final)memory.

Theorem owned_stage_original_domain : forall target original original_selector schema previous source selector shape stage input,
  owned_stage_callers target original original_selector schema previous source selector shape stage input <->
    source_stage_callers _ _ _ _ previous input.
Proof. reflexivity. Qed.

Theorem owned_stage_initialization : forall target original original_selector schema previous source selector shape stage input,
  owned_stage_callers target original original_selector schema previous source selector shape stage input ->
  exists invocation,owned_stage_prepare _ _ _ _ _ _ _ _ stage input=Returned invocation.
Proof.
  intros target original original_selector schema previous source selector shape stage input Caller.
  eapply owned_source_original_domain_preparation;
    [exact(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ stage)|exact Caller].
Qed.

Definition owned_stage_certificate target original original_selector schema previous source selector shape stage input invocation
  (Caller:owned_stage_callers target original original_selector schema previous source selector shape stage input)
  (Initialized:owned_stage_prepare _ _ _ _ _ _ _ _ stage input=Returned invocation)
  :phase_source_certificate(prepared_initial invocation) :=
  owned_stage_phase_producer _ _ _ _ _ _ _ _ stage input invocation Caller Initialized.

Theorem owned_stage_nonempty : forall target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape),
  exists input,owned_stage_callers _ _ _ _ _ _ _ _ stage input.
Proof. intros;apply source_stage_nonempty. Qed.

Theorem owned_stage_outcome_stable : forall target original original_selector schema previous source selector shape stage input first second,
  byte_memory_equiv first second ->
  owned_stage_outcome target original original_selector schema previous source selector shape stage input first ->
  owned_stage_outcome _ _ _ _ _ _ _ _ stage input second.
Proof.
  intros target original original_selector schema previous source selector shape stage input first second Equal
    [invocation[schedule[final[events[Initialized[Run[Finished Result]]]]]]].
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact Run|];split;[exact Finished|].
  eapply byte_memory_equiv_trans;eassumption.
Qed.

Theorem owned_stage_outcome_exists : forall target original original_selector schema previous source selector shape stage input,
  owned_stage_callers target original original_selector schema previous source selector shape stage input ->
  exists memory,owned_stage_outcome _ _ _ _ _ _ _ _ stage input memory.
Proof.
  intros target original original_selector schema previous source selector shape stage input Caller.
  destruct(owned_stage_initialization _ _ _ _ _ _ _ _ stage _ Caller)as[invocation Initialized].
  pose(certificate:=owned_stage_certificate _ _ _ _ _ _ _ _ stage _ _ Caller Initialized).
  destruct(run_phase_schedule_complete _ (phase_operational _ certificate)(collective_variant(prepared_initial invocation))
    (prepared_initial invocation)(ReachInitial _)(Nat.le_refl _))as[schedule[final[events[Run Finished]]]].
  exists(owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final),invocation,schedule,final,events.
  split;[exact Initialized|];split;[exact(run_phase_schedule_erasure _ _ _ _ _ Run)|];
    split;[exact Finished|apply byte_memory_equiv_refl].
Qed.

Theorem owned_stage_every_maximal_finishes : forall target original original_selector schema previous source selector shape stage input invocation,
  owned_stage_callers target original original_selector schema previous source selector shape stage input ->
  owned_stage_prepare _ _ _ _ _ _ _ _ stage input=Returned invocation ->
  forall schedule final events,maximal_finite_execution(prepared_initial invocation)schedule final events ->collective_finished final.
Proof.
  intros target original original_selector schema previous source selector shape stage input invocation Caller Initialized.
  exact(admitted_maximal_run_finished _(phase_operational _
    (owned_stage_certificate _ _ _ _ _ _ _ _ stage _ _ Caller Initialized))).
Qed.

Theorem owned_stage_maximal_outcome : forall target original original_selector schema previous source selector shape stage input invocation schedule final events,
  owned_stage_callers target original original_selector schema previous source selector shape stage input ->
  owned_stage_prepare _ _ _ _ _ _ _ _ stage input=Returned invocation ->
  maximal_finite_execution(prepared_initial invocation)schedule final events ->
  owned_stage_outcome _ _ _ _ _ _ _ _ stage input(owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final).
Proof.
  intros target original original_selector schema previous source selector shape stage input invocation schedule final events Caller Initialized Maximal.
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact(proj1 Maximal)|];split.
  - exact(owned_stage_every_maximal_finishes _ _ _ _ _ _ _ _ stage _ _ Caller Initialized _ _ _ Maximal).
  - apply byte_memory_equiv_refl.
Qed.

Definition execute_owned_stage target original original_selector schema previous source selector shape
  (stage:admitted_owned_source_stage target original original_selector schema previous source selector shape)input
  :execution_outcome(list RuntimeBinding.runtime_binding*byte_memory) :=
  bind_execution(owned_stage_prepare _ _ _ _ _ _ _ _ stage input)(fun invocation=>
    bind_execution(run_binary_phase_schedule(Z.to_N(collective_weight(prepared_initial invocation)))(prepared_initial invocation))
      (fun '(_,(final,events))=>if collective_finishedb final then
        Returned([],owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final)else Unsupported "owned phase completion")).

Theorem execute_owned_stage_total : forall target original original_selector schema previous source selector shape stage input,
  owned_stage_callers target original original_selector schema previous source selector shape stage input ->
  exists memory,execute_owned_stage _ _ _ _ _ _ _ _ stage input=Returned([],memory).
Proof.
  intros target original original_selector schema previous source selector shape stage input Caller.
  destruct(owned_stage_initialization _ _ _ _ _ _ _ _ stage _ Caller)as[invocation Initialized].
  pose(certificate:=owned_stage_certificate _ _ _ _ _ _ _ _ stage _ _ Caller Initialized).
  destruct(run_phase_schedule_complete _(phase_operational _ certificate)(collective_variant(prepared_initial invocation))
    (prepared_initial invocation)(ReachInitial _)(Nat.le_refl _))as[schedule[final[events[Run Finished]]]].
  assert(Binary:run_binary_phase_schedule(Z.to_N(collective_weight(prepared_initial invocation)))(prepared_initial invocation)=
    Returned(schedule,(final,events))).
  { apply(proj2(successful_binary_phase_schedule _ _ _ _ _));rewrite Z_N_nat;exact Run. }
  exists(owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final);
  unfold execute_owned_stage;rewrite Initialized;cbn[bind_execution];rewrite Binary;cbn[bind_execution];
    rewrite(proj2(collective_finishedb_spec _)Finished);reflexivity.
Qed.

Theorem execute_owned_stage_outcome : forall target original original_selector schema previous source selector shape stage input memory,
  execute_owned_stage target original original_selector schema previous source selector shape stage input=Returned([],memory) ->
  owned_stage_outcome _ _ _ _ _ _ _ _ stage input memory.
Proof.
  intros target original original_selector schema previous source selector shape stage input memory Executed.
  unfold execute_owned_stage in Executed;
  destruct(owned_stage_prepare _ _ _ _ _ _ _ _ stage input)as[invocation|r| |r|r]eqn:Initialized;
    cbn[bind_execution]in Executed;try discriminate.
  destruct(run_binary_phase_schedule _ _)as[[schedule[final events]]|r| |r|r]eqn:Run;
    cbn[bind_execution]in Executed;try discriminate.
  destruct(collective_finishedb final)eqn:Finished;[|discriminate];inversion Executed;subst memory.
  pose proof(proj1(successful_binary_phase_schedule _ _ _ _ _)Run)as Phase;
  exists invocation,schedule,final,events;split;[exact Initialized|];split;[exact(run_phase_schedule_erasure _ _ _ _ _ Phase)|];
    split;[apply collective_finishedb_spec;exact Finished|apply byte_memory_equiv_refl].
Qed.

Theorem owned_stage_result_retirement_frame : forall target original original_selector schema previous source selector shape stage input invocation final id,
  owned_stage_prepare target original original_selector schema previous source selector shape stage input=Returned invocation ->
  owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final id=caller_result input(collective_memory final)id.
Proof.
  intros target original original_selector schema previous source selector shape stage input invocation final id Initialized.
  exact(owned_source_retirement_caller_projection _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage)
    input invocation(collective_memory final)id Initialized).
Qed.
