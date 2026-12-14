(** Executable original-slot budgets agree with actual reached dot operands.
    These are closed integer/context laws. All samples come from the compiled
    original observer; no request supplies samples, a norm, or a frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.problem Require Import NumericalProfiles FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotContextStores NestedHalfDotCompiledContext.
Import ListNotations.
Open Scope Z_scope.

Definition original_half_dot_sample_budget profile samples :=
 match source_half_dot_norm samples,source_half_dot_finiteb samples with
 |Some norm,true=>profile_output_budget profile(source_half_dot_count samples)(Z.max 0 norm)
 |_,_=>0 end.

Definition original_half_dot_observer_budget profile form fuel iw cfg context parent induction carry upper memory :=
 match produce_original_half_dot_operand_context form fuel iw cfg context parent induction carry 0 upper memory with
 |Returned(count,Some norm,true)=>profile_output_budget profile count(Z.max 0 norm)
 | _=>0 end.

Theorem original_half_dot_sample_budget_nonnegative:forall profile samples,
 0<=original_half_dot_sample_budget profile samples.
Proof.
 intros;unfold original_half_dot_sample_budget.
 destruct(source_half_dot_norm samples)as[norm|];[destruct(source_half_dot_finiteb samples)|];try lia.
 apply profile_output_budget_nonnegative;lia.
Qed.

Theorem projected_original_half_dot_budget:forall original descriptor profile samples,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)descriptor)
   (project_original_half_dot_recipe_context original descriptor samples)=
 Some(original_half_dot_sample_budget profile samples).
Proof.
 intros.
 assert(PathRefl:forall path,recipe_path_eqb path path=true)by(intros;apply recipe_path_eqb_spec;reflexivity).
 unfold source_context_limit_recipe;cbn[evaluate_numerical_recipe project_original_half_dot_recipe_context recipe_context_guards recipe_lookup].
 rewrite PathRefl;unfold original_half_dot_sample_budget,source_half_dot_norm,source_half_dot_finiteb.
 destruct(source_half_dot_terms samples)as[terms|]eqn:Terms;[|reflexivity].
 cbn[project_original_half_dot_recipe_context recipe_context_dots].
 unfold source_half_dot_norm;rewrite Terms;cbn[option_map recipe_lookup evaluate_numerical_recipe].
 rewrite PathRefl.
 assert(Nonnegative:0<=half_dot_term_norm terms)by apply half_dot_term_norm_nonnegative.
 assert(NormChecked:(0<=?half_dot_term_norm terms)=true)by(apply Z.leb_le;exact Nonnegative).
 rewrite NormChecked.
 rewrite Z.max_r by exact Nonnegative;reflexivity.
Qed.

Theorem original_prefix_samples_observer_budget:forall profile form fuel iw cfg context parent induction carry upper memory samples,
 collect_original_half_dot_operand_prefixes(Z.to_nat upper)form fuel iw cfg context parent induction carry 0 memory=Returned samples->
 original_half_dot_observer_budget profile form fuel iw cfg context parent induction carry upper memory=
 original_half_dot_sample_budget profile samples.
Proof.
 intros;unfold original_half_dot_observer_budget,produce_original_half_dot_operand_context.
 rewrite Z.sub_0_r,H;cbn[bind_execution];reflexivity.
Qed.

(** This endpoint keeps the actual local frame: its source body fuel, parent,
    before-store memory, and original samples are all the observer's values. *)
Theorem nested_original_observation_local_budget:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)
 row column observation profile,
 nested_observation_at focus row column observation->
 exists local,
 bind_runtime_values(focused_source_setup_environment row)
   [rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local /\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 focused_dot_upper frame=ordinary_source_count focus /\
 collect_original_half_dot_operand_prefixes(Z.to_nat(focused_dot_upper frame))(nested_dot_form _ _ _ _ site)
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=
   Returned(nested_observation_samples observation) /\
 original_half_dot_sample_budget profile(nested_observation_samples observation)=
 original_half_dot_observer_budget profile(nested_dot_form _ _ _ _ site)(focused_dot_fuel frame)
   (source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)
   (focused_dot_upper frame)(source_entry_before column).
Proof.
 intros target source selector schema bound checked site controls input focus row column observation profile
 [local[Binding[frame[Upper[View[Samples Rest]]]]]].
 exists local;split;[exact Binding|]. exists frame;split;[exact Upper|]. split;[exact Samples|].
 symmetry;apply original_prefix_samples_observer_budget;exact Samples.
Qed.

Theorem compiled_nested_context_found_original:forall target source selector schema bound checked site controls input slot,
 serial_source_contract target source selector schema checked input->
 In slot(compiled_nested_context_slots target source selector schema bound checked site input)->
 exists observation,
 nested_original_observation_fact target source selector schema bound checked site controls input observation /\
 nested_observation_slot observation=slot /\
 compiled_nested_context_of target source selector schema bound checked site input slot=
 project_original_half_dot_recipe_context source(nested_source_context_descriptor site)(nested_observation_samples observation).
Proof.
 intros target source selector schema bound checked site controls input slot Caller Slot.
 destruct(observe_admitted_nested_source_complete _ _ _ _ _ checked site controls input Caller)
   as[observations[Observed[Facts Rest]]].
 unfold compiled_nested_context_slots in Slot;rewrite Observed in Slot.
 destruct(find_nested_source_observation_complete _ _ Slot)as[observation[Found[Member Address]]].
 exists observation;split.
 - rewrite Forall_forall in Facts;apply Facts;exact Member.
 - split;[exact Address|]. unfold compiled_nested_context_of;rewrite Observed,Found;reflexivity.
Qed.

Theorem compiled_nested_original_slot_budget:forall target source selector schema bound checked site controls input slot profile,
 serial_source_contract target source selector schema checked input->
 In slot(compiled_nested_context_slots target source selector schema bound checked site input)->
 exists observation,
 nested_original_observation_fact target source selector schema bound checked site controls input observation /\
 nested_observation_slot observation=slot /\
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)(nested_source_context_descriptor site))
   (compiled_nested_context_of target source selector schema bound checked site input slot)=
 Some(original_half_dot_sample_budget profile(nested_observation_samples observation)).
Proof.
 intros target source selector schema bound checked site controls input slot profile Caller Slot.
 destruct(compiled_nested_context_found_original _ _ _ _ _ checked site controls input slot Caller Slot)
   as[observation[Actual[Address Context]]].
 exists observation;split;[exact Actual|]. split;[exact Address|]. rewrite Context;apply projected_original_half_dot_budget.
Qed.
