(** Descriptor properties transport through ready controls and partial address macros. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedBindingDomain coalesce.CoalescedSetup coalesce.CoalescedGeneratedViews coalesce.CoalescedEnvironmentRelation coalesce.CoalescedAnnotatedControl coalesce.CoalescedThreadCoupling.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedDescriptorProperties.
Import ListNotations.
Definition coalesced_control_descriptor_property P control:=match control with
 |ThreadRunning _ _ _ environment _=>coalesced_descriptor_property P environment|ThreadFinished=>True end.
Section Transport.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Variable P:memref_descriptor->Prop.
Hypothesis ParentRoots:forall id descriptor,In id roots->parent_entry id=Some(MemrefBinding descriptor)->P descriptor.
Theorem coalesced_environment_descriptor_property:forall fresh first second,
 coalesced_environment_relation groups physical setup roots source_entry parent_entry fresh first second->
 coalesced_descriptor_property P first->coalesced_descriptor_property P second.
Proof.
 intros fresh first second Related Property.
 unfold coalesced_descriptor_property; eapply coalesced_integer_view_property_transport with(base:=setup)(roots:=roots)(first:=first)(P:=P);[exact Property| |exact(cer_generated _ _ _ _ _ _ _ _ _ Related)|exact(cer_observations _ _ _ _ _ _ _ _ _ Related)].
 intros id descriptor Root Known;apply ParentRoots with(id:=id);[exact Root|].
 rewrite <-(cer_parent_roots _ _ _ _ _ _ _ _ _ Related id Root);exact Known.
Qed.
Theorem coalesced_coupled_descriptor_property:forall first second,
 coalesced_coupled_controls limits groups original physical setup roots source_entry parent_entry first second->
 coalesced_control_descriptor_property P first->coalesced_control_descriptor_property P second.
Proof.
 intros first second Related Property.
 destruct Related as[first second Ready|first second Setup|first second Address].
 - inversion Ready;subst;cbn in *;[exact I|eapply coalesced_environment_descriptor_property;eassumption].
 - destruct Setup as(body &changed &First &Regions &Agree &Scope &History);subst first.
   change(coalesced_descriptor_property P source_entry)in Property.
   eapply coalesced_history_descriptor_property;[apply coalesced_setup_pure| |exact History].
   unfold coalesced_descriptor_property; eapply coalesced_integer_view_property_transport with(base:=setup)(roots:=roots)(first:=source_entry)(P:=P);[exact Property|exact ParentRoots| |exact Agree].
   apply coalesced_generated_views_initial;exact Scope.
 - destruct Address as(fresh &instruction &following &tail &next_fresh &prefix &core &expected &types &env &actual &rest &next &First &Primitive &Bounded &Rewrite &Pure &Fresh &Regions &Environments &Rest &History);subst first.
   change(coalesced_descriptor_property P env)in Property.
   eapply coalesced_history_descriptor_property;[exact Pure| |exact History].
   eapply coalesced_environment_descriptor_property;eassumption.
Qed.
End Transport.
