(** Lift exact pure-query transport to the scoped state relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixFreshness readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedObservationBindings coalesce.CoalescedFreshness coalesce.CoalescedGeneratedViews coalesce.CoalescedEnvironmentRelation.
Import ListNotations.
Section Lifting.
Variable groups:Z.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Theorem coalesced_pure_environment_reconstruction:forall fresh next iw old_context new_context result instruction instructions first second local after,
 environments fresh first second->(fresh<=next)%nat->identities_below setup roots->In result observations->
 pure_instruction_result instruction=Some result->
 Forall(fun operation=>exists id,pure_instruction_result operation=Some id /\(id=result \/(fresh<=id<next)%nat))instructions->
 forallb pure_prefix_instruction instructions=true->
 eval_pure_instruction iw old_context instruction first=Returned local->
 eval_pure_prefix iw new_context instructions second=Returned after->environments_agree_on observations local after->
 environments next local after.
Proof.
 intros fresh next iw old_context new_context result instruction instructions first second local after Related Later RootBounds Member Result Results Pure Old New Agree.
 destruct Related as[Below Original SourceRoots ParentRoots Setup Scope Generated].
 apply coalesced_observation_ids_spec in Member as[OriginalResult NotRoot].
 assert(Frame:forall id,id<>result->(id<fresh)%nat->after id=second id).
 { intros id Different Id;apply(pure_prefix_frames_identity instructions iw new_context second after id);[|exact New].
   apply Forall_forall;intros operation Present;apply Forall_forall with(x:=operation)in Results;[|exact Present].
   destruct Results as[written[Writes[Same|Range]]];rewrite Writes;injection 1 as Equal;subst written;congruence||lia. }
 constructor;try assumption.
 - lia.
 - intros id Root;rewrite(pure_instruction_frames_identity iw old_context instruction first local id);[apply SourceRoots;exact Root| |exact Old].
   rewrite Result;intro Same;injection Same as Same;apply NotRoot;now subst id.
 - intros id Root;rewrite Frame;[apply ParentRoots;exact Root|intro Same;apply NotRoot;now subst id|].
   apply Forall_forall with(x:=id)in RootBounds;[lia|exact Root].
 - destruct Setup as[Group[Thread Slot]];split;[rewrite Frame by lia;exact Group|];split;rewrite Frame by lia;assumption.
 - intros id Above;rewrite(pure_prefix_frames_identity instructions iw new_context second after id);[apply Scope;lia| |exact New].
   apply Forall_forall;intros operation Present;apply Forall_forall with(x:=operation)in Results;[|exact Present].
   destruct Results as[written[Writes[Same|Range]]];rewrite Writes;injection 1 as Equal;subst written;lia.
 - eapply coalesced_prefix_generated_views;eassumption.
Qed.
End Lifting.
