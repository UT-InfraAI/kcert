(** An exact environment relation for original operations and fresh address macros. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationFootprints readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedSetup coalesce.CoalescedIdentityTransport coalesce.CoalescedFreshness coalesce.CoalescedGeneratedViews coalesce.CoalescedObservationBindings.
Import ListNotations.
Section Relation.
Variable groups:BinNums.Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Record coalesced_environment_relation fresh(first second:runtime_environment):Prop:={
 cer_setup_below:(setup+3<=fresh)%nat;
 cer_observations:environments_agree_on observations first second;
 cer_source_roots:coalesced_root_bindings roots source_entry first;
 cer_parent_roots:coalesced_root_bindings roots parent_entry second;
 cer_setup:coalesced_setup_bindings groups setup physical second;
 cer_scope:environment_absent_above fresh second;
 cer_generated:coalesced_generated_no_views setup second
}.
Theorem coalesced_environment_weaken:forall first second before after,
 (first<=second)%nat->coalesced_environment_relation first before after->coalesced_environment_relation second before after.
Proof.
 intros first second before after Later[Below Agree SourceRoots ParentRoots Setup Scope Generated].
 constructor;try assumption;[lia|eapply coalesced_absent_above_weaken;eassumption].
Qed.
Theorem coalesced_environment_original_bind:forall fresh first second result value local,
 coalesced_environment_relation fresh first second->In result observations->
 bind_fresh first result value=Returned local->
 exists after,bind_fresh second result value=Returned after /\coalesced_environment_relation fresh local after.
Proof.
 intros fresh first second result value local[Below Agree SourceRoots ParentRoots Setup Scope Generated]Member Bind.
 pose proof(coalesced_observation_ids_spec roots setup result)as Observed.
 apply Observed in Member as[Result Original].
 assert(Present:In result observations)by(apply Observed;auto).
 destruct(coalesced_agree_bind_fresh _ _ _ _ _ _ Agree Present Bind)as[after[Next Related]].
 exists after;split;[exact Next|];constructor;try assumption.
 - intros id Root;rewrite(bind_fresh_frame first result value local id Bind)by(congruence);apply SourceRoots;exact Root.
 - intros id Root;rewrite(bind_fresh_frame second result value after id Next)by(congruence);apply ParentRoots;exact Root.
 - apply(coalesced_setup_bindings_frame groups setup physical second after);[|exact Setup].
   eapply bind_fresh_preserves_existing;exact Next.
 - exact(coalesced_bind_fresh_scope fresh second result value after ltac:(lia) Scope Next).
 - eapply coalesced_bind_original_view_frame;[exact Result|exact Generated|exact Next].
Qed.
Theorem coalesced_environment_pure_prefix:forall fresh next iw context instructions first second after,
 coalesced_environment_relation fresh first second->(fresh<=next)%nat->
 identities_below setup roots->forallb pure_prefix_instruction instructions=true->
 forallb(fresh_pure_instructionb fresh)instructions=true->
 eval_pure_prefix iw context instructions second=Returned after->environment_absent_above next after->
 coalesced_environment_relation next first after.
Proof.
 intros fresh next iw context instructions first second after
 [Below Agree SourceRoots ParentRoots Setup Scope Generated]Later RootBounds Pure Fresh Execute AfterScope.
 pose proof(pure_prefix_preserves_below _ _ _ _ _ _ Fresh Execute)as Frame.
 constructor;[lia| |exact SourceRoots| | |exact AfterScope|].
 - intros id Member;rewrite <-(Frame id);[apply Agree;exact Member|].
   apply coalesced_observation_ids_spec in Member;lia.
 - intros id Member;rewrite <-(Frame id);[apply ParentRoots;exact Member|].
   apply Forall_forall with(x:=id)in RootBounds;[lia|exact Member].
 - destruct Setup as[Group[Thread Slot]];split;[rewrite <-(Frame setup)by lia;exact Group|];split.
   + rewrite <-(Frame(setup+1)%nat)by lia;exact Thread.
   + rewrite <-(Frame(setup+2)%nat)by lia;exact Slot.
 - eapply coalesced_prefix_generated_views;eassumption.
Qed.
Theorem coalesced_environment_values_bind:forall ids fresh first second values local,
 coalesced_environment_relation fresh first second->
 (forall id,In id ids->In id observations)->bind_runtime_values first ids values=Returned local->
 exists after,bind_runtime_values second ids values=Returned after /\coalesced_environment_relation fresh local after.
Proof.
 induction ids as[|id rest IH];intros fresh first second[|value values]local Related Observed Bound;
 cbn[bind_runtime_values]in Bound|-*;try discriminate.
 - inversion Bound;subst local;exists second;auto.
 - destruct(bind_fresh first id value)as[middle|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Bound;try discriminate.
   destruct(coalesced_environment_original_bind _ _ _ _ _ _ Related(Observed id(or_introl eq_refl))Bind)
   as[next[Next NextRelated]].
   rewrite Next;cbn[bind_execution];eapply IH;[exact NextRelated|intros other Member;apply Observed;now right|exact Bound].
Qed.
End Relation.
