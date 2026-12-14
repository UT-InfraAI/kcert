(** The actual original count binding is retained by the reached row, column,
    and dot prefixes. This uses the same frame as the source observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext NormalizedInvocation.
From Kcert.Analyses Require Import mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus prefix.PrefixExecution.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus NestedHalfDotSourceFocus NestedHalfDotSourceAdmission.
Import ListNotations.

Theorem actual_same_reached_source_parent_has_original_count:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column)),
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 focused_dot_parent frame(nested_dot_upper _ _ _ _ site)=Some(ScalarBinding(Bits Index(ordinary_source_count focus))).
Proof.
 intros target source selector schema bound checked site controls input focus row column local frame Row Column Bound.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 eapply instruction_prefix_preserves_existing;[exact(focused_dot_prefix_reached frame)|].
 eapply source_rectangular_focus_preserves_existing;[exact Valid|exact Bound|exact(ordinary_source_dot_count focus)].
Qed.
