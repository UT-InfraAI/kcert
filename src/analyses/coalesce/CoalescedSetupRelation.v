(** The actual generated setup constructs the scoped environment relation. *)
From Stdlib Require Import Lists.List Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedLaunch coalesce.CoalescedSetup coalesce.CoalescedObservationBindings coalesce.CoalescedGeneratedViews.
From Kcert.Analyses Require Import coalesce.CoalescedEnvironmentRelation.
Import ListNotations.
Theorem coalesced_setup_environment_relation:forall limits groups original physical setup roots first second,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(Launch.launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 identities_below setup roots->environments_agree_on(coalesced_observation_ids roots setup)first second->
 environment_absent_above setup second->exists after,
 eval_pure_prefix(Launch.launch_index_width limits)(PhysicalContext limits physical)(coalesced_setup_prefix groups setup)second=Returned after /\
 coalesced_environment_relation groups physical setup roots first second(setup+3)%nat first after.
Proof.
 intros limits groups original physical setup roots first second Checked Shape Context Roots Agree Absent.
 destruct(coalesced_setup_total _ _ _ _ _ _ Checked Shape Context Absent)as[after[Execute[Setup[Frame Scope]]]].
 exists after;split;[exact Execute|];constructor;[lia| | | |exact Setup|exact Scope|].
 - intros id Member;rewrite <-(Frame id);[apply Agree;exact Member|].
   apply coalesced_observation_ids_spec in Member;tauto.
 - intros id Member;reflexivity.
 - intros id Member;rewrite <-(Frame id);[reflexivity|].
   apply Forall_forall with(x:=id)in Roots;assumption.
 - eapply coalesced_prefix_generated_views;[apply coalesced_setup_pure| |exact Execute].
   apply coalesced_generated_views_initial;exact Absent.
Qed.
