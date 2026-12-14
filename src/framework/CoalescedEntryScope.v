(** Actual owned invocation entry leaves generated SSA identities unbound. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations NormalizedStructured ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation KernelArguments StaticAttributions Invocation AttributedInvocation LaunchCoverage Interleaving Barrier ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Analyses Require Import coalesce.CoalescedFreshness.
Import ListNotations.
Theorem coalesced_owned_entry_scope:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation bound,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 identities_below bound(map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ preparation)))->
 identities_below bound(map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ preparation)))->
 forall thread,In thread(collective_threads(prepared_initial invocation))->
 match thread_state(collective_thread thread)with
 |ThreadRunning _ _ _ environment _=>environment_absent_above bound environment|ThreadFinished=>True end.
Proof.
 intros target source selector shape preparation input invocation bound Prepared Parameters Attributions thread Member.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers)in Member.
 apply in_map_iff in Member as[participant[<- Member]].
 cbn[start_collective start_thread initial_thread_control collective_thread thread_state seed_body seed_environment].
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 rewrite Forall_forall in Bindings.
 eapply coalesced_attributions_scope;[exact Attributions| |exact(Bindings participant Member)].
 eapply bounded_arguments_absent_above;[exact Parameters|exact Attached].
Qed.
