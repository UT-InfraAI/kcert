(** Caller views and reserved attribution roots at actual invocation entry. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory FixedViews KernelArguments StaticAttributions
 Invocation Interleaving Barrier LaunchCoverage AttributedInvocation ThreadStep.
From Kcert.Analyses Require Import memory.RootViewProvenance.
Import ListNotations.
Definition caller_view_origin caller descriptor:=view_space descriptor=GlobalSpace /\In(view_allocation descriptor)(map entry_identity caller).
Theorem checked_caller_argument_view_origin:forall iw cfg caller expected descriptor,
 global_memref_argument_valid iw cfg(listed_memory caller)expected descriptor->caller_view_origin caller descriptor.
Proof.
 intros iw cfg caller expected descriptor[allocation[Known[Live[Global[Space[DescriptorReady Cast]]]]]].
 split.
 - destruct(admit_descriptor_sound _ _ _ _ DescriptorReady)as[_[actual[Actual[Valid[Domain Rest]]]]].
   rewrite Known in Actual;inversion Actual;subst actual;rewrite Global in Domain;exact Domain.
 - destruct(lookup_allocation_entry _ _ _ Known)as[entry[Member[Identity Allocation]]].
   rewrite <-Identity;apply in_map;exact Member.
Qed.
Theorem checked_argument_environment_view_origins:forall iw cfg caller arguments,
 check_arguments iw cfg(listed_memory caller)arguments=true->environment_views(caller_view_origin caller)(argument_environment arguments).
Proof.
 intros iw cfg caller arguments Checked id binding Known.
 destruct(checked_environment_arguments _ _ _ _ _ _ Checked Known)as[ty Valid].
 destruct binding as[value|descriptor|floating|format descriptor];try exact I;
 destruct ty;cbn[argument_valid]in Valid;try contradiction.
 - eapply checked_caller_argument_view_origin;exact Valid.
 - destruct Valid as[Format[Typed Global]];eapply checked_caller_argument_view_origin;exact Global.
Qed.
Theorem bound_attributions_view_origins:forall P declarations environment instances owner after,
 environment_views P environment->bind_attributions environment declarations instances owner=Returned after->
 root_environment_views(map attribution_identity declarations)P after.
Proof.
 intros P declarations environment instances owner after Original Bound id binding Known Outside.
 rewrite(bind_attributions_frame _ _ _ _ _ _ Bound Outside)in Known;eapply Original;exact Known.
Qed.
Theorem initialized_barrier_root_views:forall roots P settings capabilities body participants memory initial,
 initialize_barriers settings capabilities body participants memory=Returned initial->
 root_fixed_views_region roots body=true->
 Forall(fun participant=>root_environment_views roots P(participant_environment participant))participants->
 Forall(fun thread=>root_control_views roots P(thread_state(collective_thread thread)))(collective_threads initial).
Proof.
 intros roots P settings capabilities body participants memory initial Initialized Body Environments.
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Initialized),Forall_map.
 rewrite Forall_forall in Environments|-*;intros participant Member.
 cbn[start_collective start_thread initial_thread_control collective_thread thread_state seed_body seed_environment root_control_views].
 split;[exact Body|];split;[apply Environments;exact Member|exact I].
Qed.
Theorem attributed_invocation_root_view_origins:forall settings capabilities body contexts parameters values caller declarations instances initial,
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial->
 root_fixed_views_region(map attribution_identity declarations)body=true->
 Forall(fun thread=>root_control_views(map attribution_identity declarations)(caller_view_origin caller)
 (thread_state(collective_thread thread)))(collective_threads initial).
Proof.
 intros settings capabilities body contexts parameters values caller declarations instances initial Initialized Body.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 pose proof(checked_argument_environment_view_origins _ _ _ _ Checked)as Caller.
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 eapply initialized_barrier_root_views;[exact Barriers|exact Body|].
 rewrite Forall_forall in Bindings|-*;intros participant Member.
 eapply bound_attributions_view_origins;[exact Caller|exact(Bindings participant Member)].
Qed.
