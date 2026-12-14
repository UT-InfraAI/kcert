(** Actual attributed invocations preserve their caller-view origins on all reachable states. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import Interleaving Barrier Progress AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import memory.RootViewProvenance memory.RootViewInitialization collective.RootViewCollective.
Import ListNotations.
Theorem attributed_invocation_reachable_view_origins:forall settings capabilities body contexts parameters values caller declarations instances initial,
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial->
 root_fixed_views_region(map StaticAttributions.attribution_identity declarations)body=true->
 forall state,reachable_collective initial state->
 root_collective_views(map StaticAttributions.attribution_identity declarations)(caller_view_origin caller)state.
Proof.
 intros settings capabilities body contexts parameters values caller declarations instances initial Initialized Body state Reachable.
 apply root_collective_reachable_views with(initial:=initial);[|exact Reachable].
 pose proof(attributed_invocation_root_view_origins _ _ _ _ _ _ _ _ _ _ Initialized Body)as Views.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 unfold root_collective_views;rewrite Forall_forall in Views|-*;intros thread Member;split;[exact(Views thread Member)|].
 intros wait Wait;rewrite(root_initialized_waits_absent _ _ _ _ _ _ Barriers thread Member)in Wait;discriminate.
Qed.
