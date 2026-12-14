(** Normalize setup and barrier-address histories into ready or silent states. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep FixedViews.
From Kcert.Analyses Require Import prefix.PurePrefix base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetupRelation coalesce.CoalescedRewriteProperties coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling coalesce.CoalescedMacroProgress coalesce.CoalescedCollectiveOrdinary.
From Kcert.Analyses Require Import coalesce.CoalescedPendingPrefix.
Import ListNotations.
Section Normalization.
Variable limits:Launch.launch_limits.
Variable groups:BinNums.Z.
Variable original:Launch.launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let iw:=Launch.launch_index_width limits.
Let context:=PhysicalContext limits physical.
Let ready:=coalesced_ready_controls groups original physical setup roots source_entry parent_entry.
Let coupled:=coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry.
Theorem coalesced_setup_ready_or_progress:forall cfg first second memory,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context iw context=Returned tt->identities_below setup roots->
 coalesced_setup_control limits groups original physical setup roots source_entry parent_entry first second->
 ready first second \/exists after,
 step_thread iw cfg context second memory=Returned(after,memory) /\coupled first after /\coalesced_nonbarrier_control second.
Proof.
 intros cfg first second memory Checked Shape Context Roots(body & changed & First & Regions & Agree & Scope & History);subst first.
 destruct(coalesced_setup_environment_relation limits groups original physical setup roots source_entry parent_entry Checked Shape Context Roots Agree Scope)
 as[after[Execute Related]].
 destruct(coalesced_prefix_boundary_or_progress iw cfg context(CoalescedSetup.coalesced_setup_prefix groups setup)changed parent_entry
 ReturnExit[]FinishThread second memory after Context Execute History)as[Boundary|[active[Step[Pending[Ordinary Silent]]]]].
 - left;subst second;eapply CoalescedReadyRunning;[exact Regions|exact Related|constructor].
 - right;exists active;split;[exact Step|];split;[apply CoalescedCoupledSetup|exact Ordinary].
   exists body,changed;split;[reflexivity|];split;[exact Regions|];split;[exact Agree|];split;[exact Scope|exact Pending].
Qed.

Theorem coalesced_address_barrier_ready:forall expected types operation operands following env rest second,
 coalesced_address_control limits groups original physical setup roots source_entry parent_entry
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env rest)second->
 ready(ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env rest)second.
Proof.
 intros expected types operation operands following env rest second
 (fresh & instruction & source_tail & target_tail & last & prefix & core & expected0 & types0 & first & actual & source_rest & target_rest & First & Primitive & Bounded & Rewrite & Pure & Fresh & Regions & Related & Rest & History).
 inversion First;subst expected0 types0 instruction source_tail first source_rest.
 cbn[coalesced_rewrite_instruction]in Rewrite.
 destruct(coalesced_scalar_ids roots operands)eqn:Safe;[|discriminate].
 injection Rewrite as Items Last;subst last.
 assert(Empty:prefix=[]).
 { apply(f_equal(@List.length structured_instruction))in Items;rewrite length_app in Items;cbn[length]in Items.
   destruct prefix;[reflexivity|cbn[length]in Items;lia]. }
 subst prefix;cbn[app]in Items;inversion Items;subst core.
 destruct History as(done & remaining & local & Syntax & Remaining & Execute & Shape).
 destruct done,remaining;try discriminate;cbn[eval_pure_prefix]in Execute;inversion Execute;subst local second;cbn[fold_right].
 eapply CoalescedReadyRunning;[|exact Related|exact Rest].
 destruct Regions as[finish[Tail BoundTail]];exists finish;split.
 - cbn[coalesced_rewrite_region coalesced_rewrite_instruction];rewrite Safe,Tail;reflexivity.
 - apply bounded_structured_do;split;assumption.
Qed.
Theorem coalesced_address_nonbarrier:forall fresh instruction prefix core last expected types tail actual next control,
 fixed_views_instruction instruction=true->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(prefix++[core],last)->
 coalesced_macro_history iw context prefix(RegionDo core tail)actual expected types next control->
 coalesced_nonbarrier_control control.
Proof.
 intros fresh instruction prefix core last expected types tail actual next control Fixed Rewrite
 (done & remaining & env & Syntax & Pure & Execute & Shape);subst control.
 destruct remaining as[|head remaining].
 - cbn[fold_right].
   destruct(proj2 CoalescedRewriteProperties.coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Rewrite)as[Later[Barriers Preserved]].
   specialize(Preserved Fixed);rewrite forallb_app in Preserved;apply andb_true_iff in Preserved as[Prefix Last].
   cbn[forallb]in Last;apply andb_true_iff in Last as[Core Trivial].
   destruct core;cbn[fixed_views_instruction]in Core;try discriminate;exact I.
 - cbn[fold_right forallb]in Pure|-*;apply andb_true_iff in Pure as[Head Rest].
   apply coalesced_pure_nonbarrier;exact Head.
Qed.
End Normalization.
