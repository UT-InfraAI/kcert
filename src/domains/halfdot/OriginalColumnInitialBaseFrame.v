(** Earlier original output stores can replace initialized bytes. Exact input
    framing transports operand admission back to the unchanged caller base. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Domains.halfdot Require Import ActualSourcePrefixMemoryFrames.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.

Theorem actual_original_column_has_initial_operand_base_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 memory_headers_equiv(source_entry_before column)(owned_caller_projection(input_caller input)(listed_memory(input_caller input)))/\
 memory_framing(admitted_nested_active_slots focus)(source_entry_before column)(owned_caller_projection(input_caller input)(listed_memory(input_caller input))).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(actual_original_before_column_headers_frame _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[Headers Frame].
 destruct(pointwise_memory_headers_frame(admitted_nested_active_slots focus)
 (owned_caller_projection(input_caller input)(listed_memory(input_caller input)))(listed_memory(input_caller input))
 (original_caller_projection_listed_identity(input_caller input)))as[ProjectionHeaders ProjectionFrame].
 split.
 - eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact Headers|apply memory_headers_equiv_sym;exact ProjectionHeaders].
 - eapply memory_framing_trans;[apply memory_framing_sym;exact Frame|apply memory_framing_sym;exact ProjectionFrame].
Qed.
