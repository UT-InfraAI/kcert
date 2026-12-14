(** Prefix frames at the actual reached original body bind candidate reads
    to immutable source operands. Completed stores in earlier iterations may
    change output bytes; the original input bytes remain exact. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation Invocation Trace.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus memory.NumericalOutputStore.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_empty_source_loop_before_selected_headers_frame:forall iw body lower upper first entries final slots selected,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(source_entry_headers_frame slots)entries->In selected entries->
 memory_headers_equiv first(source_entry_before selected)/\memory_framing slots first(source_entry_before selected).
Proof.
 intros iw body lower upper first entries final slots selected Trace;induction Trace;intros Frames Member;[contradiction|].
 inversion Frames as[|entry rest Current Rest];subst.
 destruct Member as[Same|Later].
 - subst selected;split;[apply memory_headers_equiv_refl|apply memory_framing_refl].
 - destruct Current as[Headers Frame];cbn[source_entry_before source_entry_after]in Headers,Frame.
   destruct(IHTrace Rest Later)as[FollowingHeaders FollowingFrame];split.
   + eapply memory_headers_equiv_trans;eassumption.
   + eapply memory_framing_trans;eassumption.
Qed.
Theorem actual_original_before_row_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row,
 In row(ordinary_source_foci focus)->
 memory_headers_equiv(listed_memory(input_caller input))(source_entry_before(focused_source_row_entry row))/\
 memory_framing(admitted_nested_active_slots focus)(listed_memory(input_caller input))(source_entry_before(focused_source_row_entry row)).
Proof.
 intros target source selector schema bound checked site controls stores input focus row Row.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 rewrite Same.
 eapply actual_empty_source_loop_before_selected_headers_frame.
 - exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(ordinary_source_entry_collection focus)))).
 - apply Forall_forall;intros reached Member.
   destruct(forall2_source_entry_member _ _ _ _ _(ordinary_source_reached_foci focus)Member)as[witness[Witness[Equal Relation]]].
   rewrite <-Equal;eapply actual_original_row_headers_frame;eassumption.
 - exact Entry.
Qed.
Theorem actual_original_before_column_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 memory_headers_equiv(listed_memory(input_caller input))(source_entry_before column)/\
 memory_framing(admitted_nested_active_slots focus)(listed_memory(input_caller input))(source_entry_before column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(actual_original_before_row_headers_frame _ _ _ _ _ _ _ _ stores _ focus row Row)as[RowHeaders RowFrame].
 destruct(actual_original_row_column_memory_chain _ _ _ _ _ _ _ _ _ focus row Row)as[Setup Trace].
 assert(Frames:Forall(source_entry_headers_frame(admitted_nested_active_slots focus))(focused_source_column_entries row)).
 { apply Forall_forall;intros reached Member.
   destruct(actual_original_column_headers_frame _ _ _ _ _ _ _ _ stores _ focus row reached Row Member)as[Headers Frame].
   split;[exact Headers|]. eapply memory_framing_slots_mono;[|exact Frame].
   intros slot[Same|[]];subst slot;eapply original_reached_column_slot_active;eassumption. }
 destruct(actual_empty_source_loop_before_selected_headers_frame _ _ _ _ _ _ _ _ _ Trace Frames Column)as[ColumnHeaders ColumnFrame].
 rewrite Setup in ColumnHeaders,ColumnFrame;split.
 - eapply memory_headers_equiv_trans;eassumption.
 - eapply memory_framing_trans;eassumption.
Qed.
Theorem actual_original_column_and_candidate_prefix_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column first events candidate,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 caller_globalsb(input_caller input)=true->
 (forall id,owned_caller_projection(input_caller input)first id=listed_memory(input_caller input)id)->
 reference_trace(source_contract_index target)(source_contract_memory target)first events candidate->
 Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events->
 memory_headers_equiv(source_entry_before column)(owned_caller_projection(input_caller input)candidate)/\
 memory_framing(admitted_nested_active_slots focus)(source_entry_before column)(owned_caller_projection(input_caller input)candidate).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column first events candidate Row Column Globals Initial Trace Coverage.
 destruct(actual_original_before_column_headers_frame _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[SourceHeaders SourceFrame].
 assert(Global:caller_global_memory(input_caller input)first).
 { eapply caller_global_memory_from_original_projection;[exact Globals|].
   intros id;rewrite Initial,original_caller_projection_listed_identity;reflexivity. }
 destruct(actual_reference_trace_caller_projection_headers_and_frame _ _ _ _ _ _ _ Global Trace Coverage)as[Headers Frame].
 destruct(pointwise_memory_headers_frame(admitted_nested_active_slots focus)_ _ Initial)as[InitialHeaders InitialFrame].
 split.
 - eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact SourceHeaders|].
   eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact InitialHeaders|exact Headers].
 - eapply memory_framing_trans;[apply memory_framing_sym;exact SourceFrame|].
   eapply memory_framing_trans;[apply memory_framing_sym;exact InitialFrame|exact Frame].
Qed.
