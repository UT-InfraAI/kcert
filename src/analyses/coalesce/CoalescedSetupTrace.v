(** Normalize setup and barrier-address histories into ready or silent states. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep FixedViews Trace.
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
Theorem coalesced_setup_ready_or_trace:forall cfg first second memory,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context iw context=Returned tt->identities_below setup roots->
 coalesced_setup_control limits groups original physical setup roots source_entry parent_entry first second->
 ready first second \/exists after,
 step_thread iw cfg context second memory=Returned(after,memory) /\coupled first after /\coalesced_nonbarrier_control second /\
 thread_access iw cfg context second memory=Returned None.
Proof.
 intros cfg first second memory Checked Shape Context Roots(body & changed & First & Regions & Agree & Scope & History);subst first.
 destruct(coalesced_setup_environment_relation limits groups original physical setup roots source_entry parent_entry Checked Shape Context Roots Agree Scope)
 as[after[Execute Related]].
 destruct(coalesced_prefix_boundary_or_progress iw cfg context(CoalescedSetup.coalesced_setup_prefix groups setup)changed parent_entry
 ReturnExit[]FinishThread second memory after Context Execute History)as[Boundary|[active[Step[Pending[Ordinary Silent]]]]].
 - left;subst second;eapply CoalescedReadyRunning;[exact Regions|exact Related|constructor].
 - right;exists active;split;[exact Step|];split;[apply CoalescedCoupledSetup|split;[exact Ordinary|exact Silent]].
   exists body,changed;split;[reflexivity|];split;[exact Regions|];split;[exact Agree|];split;[exact Scope|exact Pending].
Qed.

End Normalization.
