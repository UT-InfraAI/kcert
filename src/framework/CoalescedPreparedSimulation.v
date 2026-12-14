(** Actual preparations close the complete execution-prefix state simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier
 StaticAttributions AttributedInvocation NormalizedInvocation Invocation LaunchCoverage Progress OperationalConfluence.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedMemoryRelation coalesce.CoalescedPoolInitialization memory.RootViewProvenance collective.RootViewCollective.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool CoalescedSourceProvenance CoalescedInvocationInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReachability.
From Kcert.Framework Require Import CoalescedPreparedAccess CoalescedPreparedStateAccess.
Import ListNotations.
Lemma coalesced_initializer_capabilities:forall settings capabilities body participants memory initial,
 initialize_barriers settings capabilities body participants memory=Returned initial->collective_capabilities initial=capabilities.
Proof.
 intros settings capabilities body participants memory initial Initialized;unfold initialize_barriers in Initialized.
 destruct(_&&_&&_);[|discriminate].
 destruct(initialize_interleaving _ _ _)as[state|reason| |reason|reason];cbn[bind_execution]in Initialized;try discriminate.
 destruct(full_blocksb _ _);[|discriminate];inversion Initialized;reflexivity.
Qed.
Theorem coalesced_prepared_initial_static:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 collective_settings(prepared_initial invocation)=baseline_settings target shape /\
 collective_capabilities(prepared_initial invocation)=baseline_barriers(selected_contract target).
Proof.
 intros target source selector shape preparation input invocation Initialized.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Initialized)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as(_ & _ & _ & _ & arguments & participants & Attached & Checked & Bindings & Launch).
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers[Settings Rest]].
 split;[exact Settings|eapply coalesced_initializer_capabilities;exact Barriers].
Qed.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let roots:=map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)).
Let setup:=normalized_rewrite_fresh_base(cwp_function _ _ _ _ _ _ preparation).
Theorem coalesced_prepared_reachable_simulation:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 exists pairs,coalesced_prepared_pair_collection _ _ _ _ _ _ preparation input pairs /\
 coalesced_memory_layout groups(map entry_identity(input_caller input))(map coalesced_pair_key pairs) /\
 forall state,reachable_collective(prepared_initial parent_invocation)state->exists original_state,
 reachable_collective(prepared_initial original_invocation)original_state /\
 coalesced_preparation_pool _ _ _ _ _ _ preparation(prepared_initial original_invocation)(prepared_initial parent_invocation)original_state state /\
 coalesced_memory_related groups(map entry_identity(input_caller input))(map coalesced_pair_key pairs)
 (collective_memory original_state)(collective_memory state).
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate.
 destruct(coalesced_preparation_initial_correspondence _ _ _ _ _ _ preparation _ _ _ Original Parent)as[pairs[Collected[Layout Memory]]].
 pose proof(coalesced_preparation_initial_pool _ _ _ _ _ _ preparation _ _ _ Original Parent)as Pool.
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Parent)as[NewSettings NewCapabilities].
 assert(Roots:identities_below setup roots).
 { apply Forall_forall;intros id Member;pose proof(cwp_entry_bound _ _ _ _ _ _ preparation)as Entry.
   apply forallb_forall with(x:=id)in Entry;[apply Nat.ltb_lt;exact Entry|apply in_or_app;now right]. }
 exists pairs;split;[exact Collected|];split;[exact Layout|];intros state Reach.
 destruct(coalesced_candidate_reachable_simulated limits groups shape setup roots
 (fun index=>coalesced_entry_at(collective_threads(prepared_initial original_invocation))(CoalescedPoolCorrespondence.coalesced_source_index groups shape index))
 (coalesced_entry_at(collective_threads(prepared_initial parent_invocation)))cfg(baseline_barriers(selected_contract target))
 (input_caller input)(map coalesced_pair_key pairs)(prepared_initial original_invocation)(prepared_initial parent_invocation)
 (cwp_launch _ _ _ _ _ _ preparation)Roots Layout Certificate
 ltac:(intros current CurrentReach thread Member;
 pose proof(coalesced_source_reachable_view_origins _ _ _ _ _ _ preparation _ _ Original _ CurrentReach)as Views;
 apply Forall_forall with(x:=thread)in Views;[exact(proj1 Views)|exact Member])
 ltac:(intros old_state new_state State TargetReach;destruct State as[OldReach[Related Rest]];
 eapply coalesced_prepared_current_accesses;[exact Original|exact Parent|exact Collected|exact Alignment|exact OldReach|exact TargetReach|exact Related])
 ltac:(unfold coalesced_simulation_state;split;[constructor|];split;[exact Pool|];split;[exact Memory|];
 split;[exact OldSettings|];split;[exact NewSettings|];split;[exact OldCapabilities|exact NewCapabilities])state Reach)
 as[original_state[OriginalReach[Related[RelatedMemory Rest]]]].
 exists original_state;auto.
Qed.
End Preparation.
