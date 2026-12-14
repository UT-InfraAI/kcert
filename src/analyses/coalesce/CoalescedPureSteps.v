(** Actual pure thread steps couple through checked structured rewrites. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedObservationBindings coalesce.CoalescedIdentityTransport coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedMacroProgress.
From Kcert.Analyses Require Import coalesce.CoalescedPrimitiveEnvironment coalesce.CoalescedQueryRelation.
Import ListNotations.
Lemma coalesced_pure_rewrite_observed:forall instruction groups original roots setup fresh items next,
 pure_prefix_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 forall id,In id(structured_instruction_identities instruction)->In id(coalesced_observation_ids roots setup).
Proof.
 intros instruction groups original roots setup fresh items next Pure Bounded Rewrite.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;cbn[coalesced_rewrite_instruction]in Rewrite.
 - destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate].
   eapply coalesced_scalar_ids_observed;[exact Bounded|exact Safe].
 - destruct operands;[|discriminate].
   destruct(identity_declaration_check operation&&coalesced_scalar_ids roots[result])eqn:Safe;[|discriminate].
   apply andb_true_iff in Safe as[Declaration Safe];eapply coalesced_scalar_ids_observed;[exact Bounded|exact Safe].
 - destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate].
   eapply coalesced_scalar_ids_observed;[exact Bounded|exact Safe].
Qed.
Lemma coalesced_pure_rewrite_is_pure:forall instruction groups original roots setup fresh items next,
 pure_prefix_instruction instruction=true->coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 forallb pure_prefix_instruction items=true.
Proof.
 intros instruction groups original roots setup fresh items next Pure Rewrite.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;cbn[coalesced_rewrite_instruction]in Rewrite.
 all:repeat match type of Rewrite with context[if ?test then _ else _]=>destruct test eqn:?;[|discriminate]end.
 all:try(destruct operands;[|discriminate];destruct(identity_axis operation), (identity_kind operation)).
 all:inversion Rewrite;subst;cbn [forallb pure_prefix_instruction];rewrite ?Pure;reflexivity.
Qed.
Section Steps.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Let controls:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Context:check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_pure_instruction_environment:forall fresh instruction items next first second local,
 pure_prefix_instruction instruction=true->bounded_structured_instruction setup instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->environments fresh first second->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))instruction first=Returned local->
 exists after,eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)items second=Returned after /\environments next local after.
Proof.
 intros fresh instruction items next first second local Pure Bounded Rewrite Related Execute.
 pose proof(coalesced_pure_rewrite_observed _ _ _ _ _ _ _ _ Pure Bounded Rewrite)as Observed.
 assert(Old:check_execution_context(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))=Returned tt).
 { apply coalesced_valid_context_checked;eapply coalesced_virtual_context_valid;[exact Checked|exact Shape|].
   exact(proj2(check_physical_execution_context_sound _ _ _ Context)). }
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate.
 - cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate];inversion Rewrite;subst items next.
   destruct(coalesced_scalar_environment groups physical setup roots source_entry parent_entry fresh(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))(PhysicalContext limits physical)result operation operands first second local Old Context Related
   (Observed result(or_introl eq_refl))ltac:(intros id Member;apply Observed;now right)Execute)as[after[Next Final]].
   exists after;split;[cbn[eval_pure_prefix];rewrite Next;reflexivity|exact Final].
 - eapply coalesced_checked_query_environment;try eassumption;apply Observed;now left.
 - cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate];inversion Rewrite;subst items next.
   destruct(coalesced_floating_environment groups physical setup roots source_entry parent_entry fresh(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))(PhysicalContext limits physical)result operation operands first second local Old Context Related
   (Observed result(or_introl eq_refl))ltac:(intros id Member;apply Observed;now right)Execute)as[after[Next Final]].
   exists after;split;[cbn[eval_pure_prefix];rewrite Next;reflexivity|exact Final].
Qed.
Theorem coalesced_translated_pure_step:forall fresh cfg expected types instruction following changed first second rest next old_memory new_memory active final_memory,
 coalesced_region_translation groups original setup roots fresh(RegionDo instruction following)changed->
 pure_prefix_instruction instruction=true->environments fresh first second->
 coalesced_translated_continuations groups original physical setup roots source_entry parent_entry rest next->
 step_thread(launch_index_width limits)cfg(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (ThreadRunning expected types(RegionDo instruction following)first rest)old_memory=Returned(active,final_memory)->
 exists after,thread_execution(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types changed second next)new_memory after new_memory /\controls active after /\final_memory=old_memory.
Proof.
 intros fresh cfg expected types instruction following changed first second rest next old_memory new_memory active final_memory
 [last[Rewrite Bounded]]Pure Related Rest Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]];subst changed.
 apply bounded_structured_do in Bounded as[Header Following].
 assert(Old:check_execution_context(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))=Returned tt).
 { apply coalesced_valid_context_checked;eapply coalesced_virtual_context_valid;[exact Checked|exact Shape|].
   exact(proj2(check_physical_execution_context_sound _ _ _ Context)). }
 destruct(coalesced_macro_pure_head_step _ _ _ _ _ _ _ _ _ _ _ _ Pure Old Step)as[local[Execute[Memory Active]]];subst active final_memory.
 destruct(coalesced_pure_instruction_environment _ _ _ _ _ _ _ Pure Header Head Related Execute)as[after[Prefix Final]].
 exists(ThreadRunning expected types tail after next);split.
 - unfold coalesced_ir_instructions;eapply pure_prefix_thread_execution;[exact Context|eapply coalesced_pure_rewrite_is_pure;eassumption|exact Prefix].
 - split;[|reflexivity];eapply CoalescedReadyRunning with(fresh:=tail_fresh);[exists last;split;[exact Tail|exact Following]|exact Final|exact Rest].
Qed.
End Steps.
