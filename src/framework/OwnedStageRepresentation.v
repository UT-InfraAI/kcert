(** * One checked stage representation for legacy and owned execution.
    Existing stages retain their source, selector, preparation and outcomes.
    Owned stages add their explicit preparation and compiler phase proof. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Barrier PhaseAdmission NormalizedInvocation.
From Kcert.Framework Require Import SourceLaunch SourceStageApi.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import OwnedSourceStage.
From Kcert.Framework Require Import OwnedStageProgram.

Inductive checked_execution_stage target source selector schema :=
  | ExistingExecutionStage(checked:checked_source_stage target source selector schema)
  | OwnedExecutionStage(original:normalized_module)(original_selector:kernel_selector)
      (previous:checked_source_stage target original original_selector schema)shape
      (checked:admitted_owned_source_stage target original original_selector schema previous source selector shape).
Arguments ExistingExecutionStage {target source selector schema} _.
Arguments OwnedExecutionStage {target source selector schema} original original_selector previous shape checked.

Definition execution_stage_parameters target source selector schema
  (stage:checked_execution_stage target source selector schema) :=match stage with
  | ExistingExecutionStage previous=>source_stage_parameters _ _ _ _ previous
  | OwnedExecutionStage _ _ _ _ owned=>decoded_function_parameters
      (owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned)) end.
Definition execution_stage_callers target source selector schema
  (stage:checked_execution_stage target source selector schema) :=match stage with
  | ExistingExecutionStage previous=>source_stage_callers _ _ _ _ previous
  | OwnedExecutionStage _ _ _ _ owned=>owned_stage_callers _ _ _ _ _ _ _ _ owned end.
Definition execution_stage_prepare target source selector schema
  (stage:checked_execution_stage target source selector schema) :=match stage with
  | ExistingExecutionStage previous=>source_stage_prepare _ _ _ _ previous
  | OwnedExecutionStage _ _ _ _ owned=>owned_stage_prepare _ _ _ _ _ _ _ _ owned end.
Definition execution_stage_outcome target source selector schema
  (stage:checked_execution_stage target source selector schema) :=match stage with
  | ExistingExecutionStage previous=>source_stage_outcome _ _ _ _ previous
  | OwnedExecutionStage _ _ _ _ owned=>owned_stage_outcome _ _ _ _ _ _ _ _ owned end.
Definition execution_stage_request target source selector schema
  (stage:checked_execution_stage target source selector schema) :=match stage with
  | ExistingExecutionStage previous=>source_stage_request _ _ _ _ previous
  | OwnedExecutionStage _ _ _ _ owned=>owned_stage_request _ _ _ _ _ _ _ _ owned end.
Definition execution_stage_program target source selector schema
  (stage:checked_execution_stage target source selector schema) digest receipt :=match stage with
  | ExistingExecutionStage previous=>LegacyProgram(source_stage_program _ _ _ _ previous digest receipt)
  | OwnedExecutionStage _ _ _ _ owned=>owned_stage_program _ _ _ _ _ _ _ _ owned digest receipt end.
Definition execution_stage_api_run target source selector schema
  (stage:checked_execution_stage target source selector schema)values entries :=match stage with
  | ExistingExecutionStage previous=>source_stage_api_run _ _ _ _ previous values entries
  | OwnedExecutionStage _ _ _ _ owned=>execute_owned_stage _ _ _ _ _ _ _ _ owned(SourceGuarantee.serial_input values entries)end.

Theorem execution_stage_initialization : forall target source selector schema stage input,
  execution_stage_callers target source selector schema stage input ->
  exists invocation,execution_stage_prepare _ _ _ _ stage input=Returned invocation.
Proof. intros target source selector schema[previous|original original_selector previous shape owned]input Caller;
  [apply(source_stage_initialization _ _ _ _ previous)|apply(owned_stage_initialization _ _ _ _ _ _ _ _ owned)];exact Caller. Qed.

Definition execution_stage_certificate target source selector schema stage input invocation
  (Caller:execution_stage_callers target source selector schema stage input)
  (Initialized:execution_stage_prepare _ _ _ _ stage input=Returned invocation)
  :phase_source_certificate(prepared_initial invocation).
Proof.
  destruct stage as[previous|original original_selector previous shape owned].
  - exact(source_stage_certificate _ _ _ _ previous _ _ Caller Initialized).
  - exact(owned_stage_certificate _ _ _ _ _ _ _ _ owned _ _ Caller Initialized).
Defined.

Theorem execution_stage_nonempty : forall target source selector schema(stage:checked_execution_stage target source selector schema),
  exists input,execution_stage_callers _ _ _ _ stage input.
Proof. intros target source selector schema[previous|original original_selector previous shape owned];
  [apply source_stage_nonempty|apply owned_stage_nonempty]. Qed.

Theorem execution_stage_outcome_exists : forall target source selector schema stage input,
  execution_stage_callers target source selector schema stage input ->
  exists memory,execution_stage_outcome _ _ _ _ stage input memory.
Proof. intros target source selector schema[previous|original original_selector previous shape owned]input Caller;
  [apply(source_stage_outcome_exists _ _ _ _ previous)|apply(owned_stage_outcome_exists _ _ _ _ _ _ _ _ owned)];exact Caller. Qed.

Definition execution_stage_bind_family target source selector schema stage digest receipt
  (Resources:execution_stage_request target source selector schema stage digest receipt=true)
  :extended_program_family(execution_stage_callers _ _ _ _ stage)(execution_stage_program _ _ _ _ stage digest receipt).
Proof.
  destruct stage as[previous|original original_selector previous shape owned].
  - exact(source_stage_bind_family _ _ _ _ previous digest receipt Resources).
  - exact(owned_stage_bind_family _ _ _ _ _ _ _ _ owned digest receipt Resources).
Defined.

Theorem execution_stage_bind_outcome : forall target source selector schema stage digest receipt input memory,
  execution_stage_request target source selector schema stage digest receipt=true ->
  (extended_program_outcome(execution_stage_program _ _ _ _ stage digest receipt)input memory <->
    execution_stage_outcome _ _ _ _ stage input memory).
Proof.
  intros target source selector schema[previous|original original_selector previous shape owned]digest receipt input memory Resources.
  - change(extended_program_outcome(LegacyProgram(source_stage_program _ _ _ _ previous digest receipt))input memory <->
      source_stage_outcome _ _ _ _ previous input memory).
    rewrite extended_program_outcome_legacy;apply source_stage_bind_outcome;exact Resources.
  - exact(owned_stage_bind_outcome _ _ _ _ _ _ _ _ owned digest receipt input memory Resources).
Qed.

(** These equalities preserve the existing API path exactly. *)
Theorem execution_stage_existing_prepare : forall target source selector schema previous input,
  execution_stage_prepare target source selector schema(ExistingExecutionStage previous)input=
    source_stage_prepare _ _ _ _ previous input.
Proof. reflexivity. Qed.
Theorem execution_stage_existing_run : forall target source selector schema previous values entries,
  execution_stage_api_run target source selector schema(ExistingExecutionStage previous)values entries=
    source_stage_api_run _ _ _ _ previous values entries.
Proof. reflexivity. Qed.
Theorem execution_stage_existing_outcome : forall target source selector schema previous input memory,
  execution_stage_outcome target source selector schema(ExistingExecutionStage previous)input memory <->
    source_stage_outcome _ _ _ _ previous input memory.
Proof. reflexivity. Qed.
