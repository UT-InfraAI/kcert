(** * Serial stage refinement from the kernel simulation.
    Both serial sources terminate on every admitted caller. When the kernel
    simulation relates their final memories through the observer of the
    immutable original, the candidate's outcome is within the selected
    per-output limit of the original's outcome. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext NormalizedInvocation SerialInvocation.
From Kcert.Spec.machine Require Import Invocation.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import InputContract BaselineSource FloatingObservation NumericalObservation NumericalProfiles ValuePremise.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi LaunchRefinement
  SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe OwnedStageRepresentation NumericalExecutionPass
  GuardedFP16ExecutionAssembly.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer Context Initialization ContextBudget SimulationSupport
  RowSimulation CallerProjection.
Import ListNotations.
Open Scope Z_scope.

Section Refinement.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
  (session_schema _ session) (session_admission _ session).
Variable initialized:compiled_fma_initialization target session bound policy.
Let before:=session_admission _ session.
Let shape:=fma_initialized_shape initialized.
Let before_kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before).
Variable next:normalized_module.
Variable after:checked_serial_source target next (session_selector _ session) (session_schema _ session).
Let after_kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after).
Hypothesis Parameters:decoded_function_parameters before_kernel=decoded_function_parameters after_kernel.

(** What the kernel simulation provides for every admitted caller. *)
Definition fma_kernel_relation :=
  forall values entries arguments original_final candidate_final candidate_fuel,
  decoded_input_contract target before_kernel (session_schema _ session) (serial_input values entries) -> caller_globalsb entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (fma_serial_context target)) (listed_memory entries) values (fma_initialized_premises initialized) ->
  attach_arguments (decoded_function_parameters before_kernel) values=Returned arguments ->
  eval_region_in_context (fma_source_fuel target session) (source_contract_index target) (source_contract_memory target)
    (fma_serial_context target) ReturnExit [] (decoded_body (decoded_function_region before_kernel))
    (argument_environment arguments) (listed_memory entries)=Returned ([],original_final) ->
  eval_region_in_context candidate_fuel (source_contract_index target) (source_contract_memory target)
    (fma_serial_context target) ReturnExit [] (decoded_body (decoded_function_region after_kernel))
    (argument_environment arguments) (listed_memory entries)=Returned ([],candidate_final) ->
  exists excluded observations,
    fma_observe_kernel (source_contract_index target) (source_contract_memory target) (fma_serial_context target)
      (fma_source_fuel target session) shape (argument_environment arguments) (listed_memory entries)=Returned observations /\
    row_memory_relation excluded (config_byte_order (source_contract_memory target)) (listed_memory entries) observations
      original_final candidate_final /\
    caller_listedb (serial_input values entries) excluded=true.
Hypothesis Kernel:fma_kernel_relation.

Lemma find_observation_member : forall slot observations,
  In slot (map observed_slot observations) -> exists found,fma_find_observation slot observations=Some found.
Proof.
  intros slot observations;induction observations as [|head tail IH];intros Inside;cbn in Inside|-*;[contradiction|].
  destruct (fma_find_observation slot tail) as [later|] eqn:Later;[eexists;reflexivity|].
  destruct Inside as [Head|Tail];[|destruct (IH Tail) as [found Found];congruence].
  fold (floating_slot_eqb slot (observed_slot head)).
  rewrite <- Head;destruct (floating_slot_eqb (observed_slot head) (observed_slot head)) eqn:Same;[eexists;reflexivity|].
  exfalso;assert (observed_slot head=observed_slot head) as E by reflexivity;apply floating_slot_eqb_spec in E;congruence.
Qed.

Theorem reassociated_fma_refines :
  numerical_execution_refines (source_context_premise (initialized_fma_context initialized))
    (source_context_order (initialized_fma_context initialized))
    (source_context_slots (initialized_fma_context initialized)) (original_selected_limit_budget (initialized_fma_context initialized))
    _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage before)) (ExistingExecutionStage (SerialSourceStage after)).
Proof.
  intros input actual Callers PremiseValid Outcome.
  destruct Callers as [values [entries [-> [Contract Globals]]]].
  cbn [initialized_fma_context fma_numerical_context source_context_premise input_caller input_values serial_input] in PremiseValid.
  cbn [execution_stage_outcome] in Outcome.
  assert (AfterContract:decoded_input_contract target after_kernel (session_schema _ session) (serial_input values entries)).
  { unfold decoded_input_contract in *;fold after_kernel;rewrite <- Parameters;exact Contract. }
  destruct (serial_source_prepared_unbound _ _ _ _ after _ _ AfterContract Globals) as [prepared [arguments [_ [AfterArguments _]]]].
  assert (BeforeArguments:attach_arguments (decoded_function_parameters before_kernel) values=Returned arguments)
    by (rewrite Parameters;exact AfterArguments).
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ after)) as [_ [_ [_ [_ [_ [_ [_ [_ [AfterLaunch _]]]]]]]]].
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before)) as [_ [_ [_ [_ [_ [_ [_ [_ [BeforeLaunch _]]]]]]]]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ after))
    _ _ _ _ AfterContract AfterArguments (serial_execution_context_checked _ AfterLaunch)) as [candidate_final [CandidateRun _]].
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
    _ _ _ _ Contract BeforeArguments (serial_execution_context_checked _ BeforeLaunch)) as [original_final [OriginalRun _]].
  destruct (Kernel values entries arguments original_final candidate_final _ Contract Globals PremiseValid BeforeArguments OriginalRun CandidateRun)
    as [excluded [observations [Observed [[_ [_ [Slots Numerical]]] Listed]]]].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ after _ _ _ _ _ _ AfterContract Globals AfterArguments CandidateRun Outcome)
    as CandidateMemory.
  destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage before) (serial_input values entries)
    ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [source_memory Source].
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ before _ _ _ _ _ _ Contract Globals BeforeArguments OriginalRun Source)
    as SourceMemory.
  exists (caller_result (serial_input values entries) original_final);split.
  { cbn [execution_stage_outcome];eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact SourceMemory|exact Source]. }
  assert (InputObserved:fma_observe_input target session shape (serial_input values entries)=Returned observations).
  { unfold fma_observe_input;cbn [input_values input_caller serial_input];pose proof BeforeArguments as B;unfold before_kernel,before in B;rewrite B;exact Observed. }
  assert (SlotsAre:source_context_slots (initialized_fma_context initialized) (serial_input values entries)=map observed_slot observations).
  { cbn [initialized_fma_context fma_numerical_context source_context_slots];unfold fma_context_slots;fold shape;rewrite InputObserved;reflexivity. }
  assert (Budget:forall slot,In slot (map observed_slot observations) ->
    latest_budget fma_observation_limit observations slot=
    original_selected_limit_budget (initialized_fma_context initialized) (serial_input values entries) slot).
  { intros slot Inside;rewrite fma_context_budget;unfold fma_slot_terms;fold shape;rewrite InputObserved.
    destruct (find_observation_member slot observations Inside) as [found Found].
    unfold latest_budget;rewrite Found;reflexivity. }
  assert (Nonnegative:forall slot,0<=original_selected_limit_budget (initialized_fma_context initialized) (serial_input values entries) slot).
  { intros slot;rewrite fma_context_budget;destruct (terms_finiteb _);[|lia].
    rewrite reassociated_limit_is_profile;apply profile_output_budget_nonnegative.
    unfold term_units_norm;apply reduction_terms_norm_nonnegative. }
  rewrite SlotsAre.
  apply budgeted_observation_monotone with (small:=fun slot=>original_selected_limit_budget (initialized_fma_context initialized)
    (serial_input values entries) slot+0);[intros;lia|].
  eapply budgeted_observation_trans;[|apply budgeted_observation_exact;[intros;lia|exact CandidateMemory]].
  split;[intros slot _;apply Nonnegative|right].
  apply caller_projection_numerical.
  - intros slot Inside;apply in_map_iff in Inside as [found [<- Found]].
    rewrite Forall_forall in Slots;destruct (Slots found Found) as [_ [-> _]];exact Listed.
  - eapply numerical_observation_monotone;[|exact Numerical].
    intros slot Inside;rewrite (Budget slot Inside);lia.
Qed.
End Refinement.
