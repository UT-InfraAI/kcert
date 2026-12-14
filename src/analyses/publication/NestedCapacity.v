(** * Source-bound capacity for the actual saved outer loop.
    Known caller facts remain valid after prefix instructions add SSA bindings.
    The cached upper bound keeps its source binding through every loop resume.
    These facts discharge the numeric capacity premise of element events. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationControl admission.ArgumentAdmission execution.ParameterFactFrame mapping.NestedOwnership mapping.NestedIndexOwnership mapping.RectangularAccessPlan.
Import ListNotations.
Open Scope Z_scope.
Lemma nonnegative_signed_index_le : forall iw actual,
  0<=actual -> signed_bits iw Index actual<=actual.
Proof.
  intros iw actual H;destruct (Z_lt_ge_dec actual (scalar_half iw Index)).
  - rewrite (signed_nonnegative_index iw actual ltac:(lia));lia.
  - pose proof (signed_index_bounds iw actual);lia.
Qed.
Theorem rectangular_cached_outer_capacity : forall iw cfg ctx base facts env ids plan high,
  rectangular_index_capacity_check iw facts (nested_row_upper ids) plan=true ->
  admission_known_facts_models iw cfg ctx base facts env -> nested_cached_row_bound iw ids env high ->
  0<rectangular_plan_pitch plan -> high*rectangular_plan_pitch plan<=scalar_modulus iw Index.
Proof.
  intros iw cfg ctx base facts env ids plan high Hcheck Hfacts [ty [raw [Eraw Ehigh]]] Hpitch.
  destruct (rectangular_index_capacity_from_known_facts _ _ _ _ _ _ _ _ Hcheck Hfacts)
    as [bound [actual [Eactual [Hactual Hcapacity]]]].
  rewrite Eactual in Eraw;inversion Eraw;subst ty raw.
  pose proof (nonnegative_signed_index_le iw actual (proj1 Hactual));rewrite Ehigh;nia.
Qed.
Theorem rectangular_element_capacity_from_caller : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    plan ro rs co cs suffix local inner outer,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) plan=true ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] suffix local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  loop_upper outer*rectangular_plan_pitch plan<=scalar_modulus iw Index.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body plan ro rs co cs suffix local inner outer
    Hi Ederive Hplan Hcapacity Howned Hindices.
  pose proof (nested_owned_outer_parameters iw context parameters values ids prefix initial setup body ro rs co cs _ Howned) as Hparameters.
  change (parameter_environment parameters values (resume_environment (loop_parent outer))) in Hparameters.
  pose proof (nested_index_outer_cache iw context ids prefix initial setup body _ Hindices) as Hcache.
  change (nested_cached_row_bound iw ids (resume_environment (loop_parent outer)) (loop_upper outer)) in Hcache.
  eapply rectangular_cached_outer_capacity with (cfg:=cfg) (ctx:=execution_access_context context)
    (base:=listed_memory entries) (facts:=facts) (env:=resume_environment (loop_parent outer));
    [exact Hcapacity| |exact Hcache|].
  - eapply caller_parameter_facts_frame;[exact Hi|exact Ederive|exact Hparameters].
  - destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest];lia.
Qed.


Theorem rectangular_row_capacity_from_caller : forall iw cfg context parameters schema values entries facts ids prefix initial setup body
    plan ro rs co cs suffix local outer,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) plan=true ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] suffix local (ResumeLoop outer FinishThread)) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] suffix local (ResumeLoop outer FinishThread)) ->
  loop_upper outer*rectangular_plan_pitch plan<=scalar_modulus iw Index.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body plan ro rs co cs suffix local outer
    Hi Ederive Hplan Hcapacity Howned Hindices.
  pose proof (nested_owned_outer_parameters iw context parameters values ids prefix initial setup body ro rs co cs _ Howned) as Hparameters.
  change (parameter_environment parameters values (resume_environment (loop_parent outer))) in Hparameters.
  pose proof (nested_index_outer_cache iw context ids prefix initial setup body _ Hindices) as Hcache.
  change (nested_cached_row_bound iw ids (resume_environment (loop_parent outer)) (loop_upper outer)) in Hcache.
  eapply rectangular_cached_outer_capacity with (cfg:=cfg) (ctx:=execution_access_context context)
    (base:=listed_memory entries) (facts:=facts) (env:=resume_environment (loop_parent outer));
    [exact Hcapacity| |exact Hcache|].
  - eapply caller_parameter_facts_frame;[exact Hi|exact Ederive|exact Hparameters].
  - destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest];lia.
Qed.
