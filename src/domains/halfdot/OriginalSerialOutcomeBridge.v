(** Actual admitted original evaluation denotes a completed serial source-stage
    outcome. Its observed memory is the unchanged caller allocation projection. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation BaselineSource.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch LaunchRefinement.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
Import ListNotations.
Lemma original_listed_caller_identity_absent:forall caller id,
 existsb(fun entry=>Nat.eqb id(entry_identity entry))caller=false->listed_memory caller id=None.
Proof.
 intros caller id Absent;apply lookup_allocation_absent;intros Member.
 apply in_map_iff in Member as[entry[Same Member]].
 assert(Present:existsb(fun entry=>Nat.eqb id(entry_identity entry))caller=true).
 { apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Same]. }
 congruence.
Qed.
Theorem original_headers_make_caller_projection_exact:forall input final,
 memory_headers_equiv(listed_memory(input_caller input))final->byte_memory_equiv final(caller_result input final).
Proof.
 intros input final Headers id;unfold caller_result.
 destruct(existsb _ _)eqn:Listed;[destruct(final id);[apply allocation_equiv_refl|exact I]|].
 specialize(Headers id);rewrite(original_listed_caller_identity_absent _ _ Listed)in Headers.
 destruct(final id);[contradiction|exact I].
Qed.
Theorem actual_original_focus_matches_every_serial_outcome:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)actual,
 serial_source_contract target source selector schema checked input->
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input actual->
 byte_memory_equiv(ordinary_source_final focus)actual.
Proof.
 intros target source selector schema bound checked site controls stores input focus actual Caller Outcome.
 pose proof(actual_immutable_original_final_headers_frame _ _ _ _ _ _ _ _ stores _ focus)as[Headers Frame].
 eapply byte_memory_equiv_trans;[apply original_headers_make_caller_projection_exact;exact Headers|].
 destruct Caller as[values[entries[Same[Contract Globals]]]];subst input.
 pose proof(admitted_nested_selected_kernel _ _ _ _ _ checked site)as Kernel.
 unfold admitted_nested_source_kernel in Kernel.
 eapply serial_stage_outcome_matches_evaluation;
 [exact Contract|exact Globals| | |exact Outcome].
 - rewrite Kernel;exact(ordinary_source_attached focus).
 - rewrite Kernel;exact(ordinary_source_complete focus).
Qed.
Theorem actual_original_focus_is_complete_serial_outcome:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 serial_source_contract target source selector schema checked input->
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input(ordinary_source_final focus).
Proof.
 intros target source selector schema bound checked site controls stores input focus Caller.
 assert(Callers:source_stage_callers _ _ _ _(SerialSourceStage checked)input)by exact Caller.
 destruct(source_stage_outcome_exists _ _ _ _(SerialSourceStage checked)input Callers)as[actual Outcome].
 eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;eapply actual_original_focus_matches_every_serial_outcome;eassumption|exact Outcome].
Qed.
