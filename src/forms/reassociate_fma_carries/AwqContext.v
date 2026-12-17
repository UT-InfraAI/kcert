(** * Executable observer, numerical context, and session initialization for
    [fp16-reassociated-fma/v1] on serial AWQ 8-nibble FP32 FMA kernels. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingValue RuntimeBinding RuntimeTypes
  StructuredIR NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments LaunchContext NormalizedInvocation SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles ValuePremise.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains ReassociatedFmaFp16.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourceApi SourceNumericalPolicy
  NumericalBudgetRecipe SourceNumericalContext GuardedFP16ExecutionAssembly.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Observer Context AwqSyntax.
Import ListNotations.
Open Scope Z_scope.

(** ** Executable observer for serial AWQ *)
Section AwqObserver.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable fuel:nat.
Variable shape:awq_source_shape.

Fixpoint awq_collect_eight_bindings (env:runtime_environment) (dqs xs:list nat)
  : execution_outcome (list (runtime_binding * runtime_binding)) :=
  match dqs, xs with
  | [], [] => Returned []
  | d :: ds, x :: xrest =>
    bind_execution (fma_term_bindings env d x) (fun pair =>
    bind_execution (awq_collect_eight_bindings env ds xrest) (fun tail =>
      Returned (pair :: tail)))
  | _, _ => Undefined "awq term list mismatch"
  end.

Definition awq_observe_word (env:runtime_environment) memory (word:Z)
  : execution_outcome (list (runtime_binding * runtime_binding)) :=
  let ef := awq_s_eight shape in
  let '(insns, _, _) := fma_region_spine (render_awq_serial_word_body shape) in
  bind_execution (bind_runtime_values env [awq_word_ind shape; awq_fold_carry shape]
    [ScalarBinding (make_bits iw Index word); fma_zero_binding]) (fun local =>
  bind_execution (eval_instruction_prefix fuel iw cfg context insns local memory) (fun '(_, (after, _)) =>
  awq_collect_eight_bindings after (ef_dequant ef) (ef_x ef))).

Definition awq_fold_header : fma_loop_header :=
  {| loop_lower:=awq_zero_const shape; loop_upper:=awq_weight_width shape;
     loop_step:=awq_one_const shape; loop_induction:=awq_word_ind shape |}.

Definition awq_observe_fold (env:runtime_environment) memory
  : execution_outcome (list (runtime_binding * runtime_binding)) :=
  bind_execution (fma_loop_bounds iw env awq_fold_header) (fun '(lower, upper, step) =>
  fma_collect fuel (awq_observe_word env memory) lower upper step).

Definition awq_store_slot (env:runtime_environment) : execution_outcome floating_output_slot :=
  match env (awq_store_view shape) with
  | Some (FloatingMemrefBinding Binary16 view) =>
    bind_execution (lookup_scalars env (awq_store_indices shape)) (fun arguments =>
    bind_execution (resolve_memref_access iw view arguments) (fun offset =>
      Returned {| output_format:=Binary16; output_allocation:=view_allocation view; output_offset:=offset |}))
  | _ => Undefined "output f16 view"
  end.

Definition awq_observe_row (env:runtime_environment) memory (row:Z) : execution_outcome (list fma_slot_observation) :=
  bind_execution (bind_runtime_values env [loop_induction (awq_row shape)] [ScalarBinding (make_bits iw Index row)]) (fun local =>
  bind_execution (eval_instruction_prefix fuel iw cfg context (awq_row_setup shape) local memory) (fun '(_, (setup, _)) =>
  bind_execution (awq_observe_fold setup memory) (fun terms =>
  bind_execution (bind_runtime_values setup [awq_fold_result shape] [fma_zero_binding]) (fun folded =>
  bind_execution (eval_instruction_prefix fuel iw cfg context
    (FloatingInstruction (awq_trunc_result shape) awq_truncf [awq_fold_result shape] :: awq_row_post_after_trunc shape)
    folded memory) (fun '(_, (post, _)) =>
  bind_execution (awq_store_slot post) (fun slot =>
    Returned [{| observed_slot:=slot; observed_terms:=terms |}])))))).

Definition awq_observe_outer (env:runtime_environment) memory (outer:Z) : execution_outcome (list fma_slot_observation) :=
  bind_execution (bind_runtime_values env [loop_induction (awq_outer shape)] [ScalarBinding (make_bits iw Index outer)]) (fun local =>
  bind_execution (eval_instruction_prefix fuel iw cfg context (awq_outer_setup shape) local memory) (fun '(_, (setup, _)) =>
  bind_execution (fma_loop_bounds iw setup (awq_row shape)) (fun '(lower, upper, step) =>
  fma_collect fuel (awq_observe_row setup memory) lower upper step))).

Definition awq_observe_kernel (env:runtime_environment) memory : execution_outcome (list fma_slot_observation) :=
  bind_execution (eval_instruction_prefix fuel iw cfg context (awq_prefix shape) env memory) (fun '(_, (root, _)) =>
  bind_execution (fma_loop_bounds iw root (awq_outer shape)) (fun '(lower, upper, step) =>
  fma_collect fuel (awq_observe_outer root memory) lower upper step)).
End AwqObserver.

(** ** Source numerical context *)
Definition awq_context_descriptor : source_numerical_context_descriptor :=
  {| context_descriptor_name:="reassociated-awq-fp16-fold"%string;
     context_descriptor_version:=1%nat;
     context_descriptor_dot_path:=[0%nat];
     context_descriptor_finite_path:=[1%nat] |}.

Section AwqContext.
Variable target:baseline_target.
Variable session:source_session target.
Variable shape:awq_source_shape.
Variable premises:list value_premise.
Let checked := session_admission _ session.
Let kernel := serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked).

Definition awq_observe_input (input:normalized_invocation_input) : execution_outcome (list fma_slot_observation) :=
  bind_execution (attach_arguments (decoded_function_parameters kernel) (input_values input)) (fun arguments =>
  awq_observe_kernel (source_contract_index target) (source_contract_memory target) (fma_serial_context target)
    (fma_source_fuel target session) shape (argument_environment arguments) (listed_memory (input_caller input))).

Definition awq_context_slots input : list floating_output_slot :=
  match awq_observe_input input with Returned observations => map observed_slot observations | _ => [] end.

Definition awq_slot_terms input slot : list (Z * Z) :=
  match awq_observe_input input with
  | Returned observations =>
    match fma_find_observation slot observations with
    | Some found => map fma_term_word (observed_terms found)
    | None => [] end
  | _ => []
  end.

Definition awq_context_of input slot := fma_recipe_context (session_original _ session) (awq_slot_terms input slot).

Definition awq_context_premise (input:normalized_invocation_input) : Prop :=
  half_value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (fma_serial_context target))
    (listed_memory (input_caller input)) (input_values input) premises.

Definition awq_context_relations : source_numerical_context_relations :=
  {| context_output_fact := fun original input slot => original = session_original _ session /\ In slot (awq_context_slots input);
     context_dot_fact := fun original input slot path count norm => original = session_original _ session /\ path = [0%nat] /\
       count = List.length (awq_slot_terms input slot) /\ norm = term_units_norm (awq_slot_terms input slot);
     context_guard_fact := fun original input slot path flag => original = session_original _ session /\ path = [1%nat] /\
       flag = terms_finiteb (awq_slot_terms input slot) |}.

Lemma awq_context_indexed : forall input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage checked) input -> In slot (awq_context_slots input) ->
  source_indexed_recipe_context (session_original _ session) (source_context_meaning awq_context_relations)
    input slot (awq_context_of input slot).
Proof.
  intros input slot _ Slot;split;[reflexivity|].
  split;[split;[reflexivity|exact Slot]|].
  split.
  - intros path count norm Lookup;cbn in Lookup.
    destruct path as [|[|[|n]] rest];try discriminate;destruct rest;try discriminate.
    inversion Lookup;subst;cbn;repeat split;reflexivity.
  - intros path flag Lookup;cbn in Lookup.
    destruct path as [|[|[|n]] rest];try discriminate;destruct rest;try discriminate.
    inversion Lookup;subst;cbn;repeat split;reflexivity.
Qed.

Lemma awq_context_ready : forall (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) input slot,
  bound_numerical_policy _ _ _ _ _ policy = SourceDotPolicy DotFP16Reassociated ->
  source_context_policy_readyb (bound_numerical_policy _ _ _ _ _ policy) awq_context_descriptor (awq_context_of input slot) = true.
Proof.
  intros policy input slot Profile;rewrite Profile;cbn.
  destruct (terms_finiteb (awq_slot_terms input slot));[|reflexivity].
  apply Z.leb_le;unfold term_units_norm;apply reduction_terms_norm_nonnegative.
Qed.

Definition awq_numerical_context (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session))
  (Profile:bound_numerical_policy _ _ _ _ _ policy = SourceDotPolicy DotFP16Reassociated)
  : source_numerical_context target session policy awq_context_relations.
Proof.
  refine {| source_context_descriptor:=awq_context_descriptor;
            source_context_order:=config_byte_order (source_contract_memory target);
            source_context_slots:=awq_context_slots;
            source_context_of:=awq_context_of;
            source_context_premise:=awq_context_premise;
            source_context_indexed:=awq_context_indexed |}.
  - rewrite Profile;reflexivity.
  - intros input slot _ _;apply awq_context_ready;exact Profile.
Defined.
End AwqContext.

(** ** Session initialization *)
Definition awq_session_body target (session:source_session target) :=
  decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)))).

Record compiled_awq_initialization target (session:source_session target) (bound:nat)
  (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) := {
  awq_initialized_shape:awq_source_shape;
  awq_initialized_premises:list value_premise;
  awq_initialized_described:describe_awq_source (awq_session_body target session) = Some awq_initialized_shape;
  awq_initialized_profile:bound_numerical_policy _ _ _ _ _ policy = SourceDotPolicy DotFP16Reassociated
}.
Arguments awq_initialized_shape {target session bound policy} _.
Arguments awq_initialized_premises {target session bound policy} _.
Arguments awq_initialized_described {target session bound policy} _.
Arguments awq_initialized_profile {target session bound policy} _.

Definition initialized_awq_relations {target session bound policy} (initialized:compiled_awq_initialization target session bound policy) :=
  awq_context_relations target session (awq_initialized_shape initialized).

Definition initialized_awq_context {target session bound policy} (initialized:compiled_awq_initialization target session bound policy)
  : source_numerical_context target session policy (initialized_awq_relations initialized) :=
  awq_numerical_context target session (awq_initialized_shape initialized) (awq_initialized_premises initialized)
    policy (awq_initialized_profile initialized).

Definition awq_policy_profileb (policy:source_numerical_policy) :=
  match policy with SourceDotPolicy DotFP16Reassociated => true | _ => false end.

Theorem awq_policy_profileb_sound : forall policy,
  awq_policy_profileb policy = true -> policy = SourceDotPolicy DotFP16Reassociated.
Proof. intros [|[| | |]| |];cbn;intros H;try discriminate;reflexivity. Qed.

Definition certify_awq_context_initialization target (session:source_session target) bound (premises:list value_premise) (name:string)
  : option {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
      (session_schema _ session) (session_admission _ session) & compiled_awq_initialization target session bound policy}.
Proof.
  destruct (bind_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session) name) as [policy|];[|exact None].
  destruct (awq_policy_profileb (bound_numerical_policy _ _ _ _ _ policy)) eqn:Profile;[|exact None].
  destruct (describe_awq_source (awq_session_body target session)) as [shape|] eqn:Described;[|exact None].
  exact (Some (existT _ policy {| awq_initialized_shape:=shape; awq_initialized_premises:=premises;
    awq_initialized_described:=Described; awq_initialized_profile:=awq_policy_profileb_sound _ Profile |})).
Defined.

Theorem awq_context_budget : forall target (session:source_session target) bound policy
  (initialized:compiled_awq_initialization target session bound policy) input slot,
  let terms := awq_slot_terms target session (awq_initialized_shape initialized) input slot in
  original_selected_limit_budget (initialized_awq_context initialized) input slot =
    if terms_finiteb terms then reassociated_fma_fp16_output_budget (List.length terms) (term_units_norm terms) else 0.
Proof.
  intros target session bound policy initialized input slot terms.
  unfold original_selected_limit_budget,source_context_limit.
  rewrite (awq_initialized_profile initialized).
  cbn [initialized_awq_context awq_numerical_context source_context_descriptor source_context_of source_context_limit_recipe
    awq_context_descriptor context_descriptor_finite_path context_descriptor_dot_path].
  unfold numerical_recipe_value,awq_context_of,fma_recipe_context;cbn [evaluate_numerical_recipe recipe_context_guards recipe_context_dots].
  fold terms.
  destruct (terms_finiteb terms) eqn:Finite;cbn.
  - assert (Norm:0 <= term_units_norm terms) by (unfold term_units_norm;apply reduction_terms_norm_nonnegative).
    destruct (0 <=? term_units_norm terms) eqn:Check;[|apply Z.leb_gt in Check;lia].
    reflexivity.
  - reflexivity.
Qed.
