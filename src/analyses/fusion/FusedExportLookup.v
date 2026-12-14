(** Original setup values and fresh exports give the same remapped operands. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment fusion.FusedPhaseProgram execution.TerminalValueLoopExecution.
Import ListNotations.
Lemma fusion_exported_id_outside:forall originals exported id,
 ~In id originals->fusion_exported_id originals exported id=id.
Proof.
 induction originals as[|head tail IH];intros[|value rest]id Outside;try reflexivity.
 cbn[fusion_exported_id];destruct(Nat.eqb head id)eqn:Same.
 - apply Nat.eqb_eq in Same;subst;exfalso;apply Outside;cbn;auto.
 - apply IH;intro Member;apply Outside;cbn;auto.
Qed.
Theorem fusion_export_lookup_inside:forall originals exported values source target id,
 length originals=length exported->lookup_bindings source originals=Returned values->
 lookup_bindings target exported=Returned values->In id originals->
 source id=target(fusion_exported_id originals exported id).
Proof.
 induction originals as[|head tail IH];intros[|value rest]values source target id Length Source Target Member;
 cbn[length]in Length;try discriminate;[contradiction|].
 cbn[lookup_bindings]in Source,Target.
 destruct(source head)as[first|]eqn:First;[|discriminate].
 destruct(lookup_bindings source tail)as[following|reason| |reason|reason]eqn:Following;
 cbn[bind_execution]in Source;try discriminate;injection Source as <-.
 destruct(target value)as[second|]eqn:Second;[|discriminate].
 destruct(lookup_bindings target rest)as[remaining|reason| |reason|reason]eqn:Remaining;
 cbn[bind_execution]in Target;try discriminate;injection Target as Equal Same;subst second remaining.
 cbn[fusion_exported_id];destruct(Nat.eqb head id)eqn:Found.
 - apply Nat.eqb_eq in Found;subst;rewrite First,Second;reflexivity.
 - eapply IH;[lia|exact Following|exact Remaining|].
   destruct Member as[Equal|Inside];[subst;rewrite Nat.eqb_refl in Found;discriminate|exact Inside].
Qed.
Theorem fusion_export_lookup_below:forall bound originals exported values parent local target,
 length originals=length exported->bind_runtime_values parent originals values=Returned local->
 lookup_bindings target exported=Returned values->environments_agree_below bound parent target->
 forall id,(id<bound)%nat->local id=target(fusion_exported_id originals exported id).
Proof.
 intros bound originals exported values parent local target Length Bind Exported Agree id Below.
 destruct(in_dec Nat.eq_dec id originals)as[Inside|Outside].
 - eapply fusion_export_lookup_inside;[exact Length|eapply successful_runtime_results_readback;exact Bind|exact Exported|exact Inside].
 - rewrite(fusion_exported_id_outside _ _ _ Outside),(bind_runtime_values_frame _ _ _ _ _ Bind Outside);apply Agree;exact Below.
Qed.
Theorem fusion_remapped_bindings:forall ids bound originals exported values parent local target,
 length originals=length exported->bind_runtime_values parent originals values=Returned local->
 lookup_bindings target exported=Returned values->environments_agree_below bound parent target->
 identities_below bound ids->
 lookup_bindings target(map(fusion_exported_id originals exported)ids)=lookup_bindings local ids.
Proof.
 induction ids as[|id ids IH];intros bound originals exported values parent local target Length Bind Exported Agree Bounds;[reflexivity|].
 inversion Bounds as[|head tail Below Rest];subst;cbn[map lookup_bindings].
 rewrite<-(fusion_export_lookup_below _ _ _ _ _ _ _ Length Bind Exported Agree _ Below).
 destruct(local id);[rewrite(IH _ _ _ _ _ _ _ Length Bind Exported Agree Rest)|];reflexivity.
Qed.
Theorem fusion_remapped_scalar:forall bound originals exported values parent local target id,
 length originals=length exported->bind_runtime_values parent originals values=Returned local->
 lookup_bindings target exported=Returned values->environments_agree_below bound parent target->(id<bound)%nat->
 lookup_scalar target(fusion_exported_id originals exported id)=lookup_scalar local id.
Proof. intros;unfold lookup_scalar;rewrite<-(fusion_export_lookup_below _ _ _ _ _ _ _ H H0 H1 H2 _ H3);reflexivity. Qed.
