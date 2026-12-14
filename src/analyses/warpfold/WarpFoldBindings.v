(** Exact facts about fresh multi-binding steps. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
Import ListNotations.

Theorem warp_fold_bind_success_facts:forall ids env values after,
 bind_runtime_values env ids values=Returned after->
 NoDup ids /\(forall id,In id ids->env id=None) /\List.length ids=List.length values.
Proof.
 induction ids as[|id rest IH];intros env[|value values]after Bind;cbn[bind_runtime_values]in Bind;try discriminate.
 - repeat split;[constructor|intros _[]].
 - destruct(bind_fresh env id value)as[middle|reason| |reason|reason]eqn:Fresh;cbn[bind_execution]in Bind;try discriminate.
   destruct(IH _ _ _ Bind)as[Distinct[Unbound Length]].
   assert(Head:env id=None)by(unfold bind_fresh in Fresh;destruct(env id);[discriminate|reflexivity]).
   assert(Bound:middle id=Some value)by(eapply bind_fresh_lookup;exact Fresh).
   split;[constructor;[intro Member;rewrite(Unbound id Member)in Bound;discriminate|exact Distinct]|split;[|cbn;lia]].
   intros other[<-|Member];[exact Head|].
   rewrite <-(bind_fresh_outside_ids _ _ _ _ other Fresh);[exact(Unbound other Member)|].
   intro Same;subst other;rewrite(Unbound id Member)in Bound;discriminate.
Qed.
Theorem warp_fold_bind_lookup:forall ids env values after,
 bind_runtime_values env ids values=Returned after->
 forall position id value,nth_error ids position=Some id->nth_error values position=Some value->after id=Some value.
Proof.
 induction ids as[|head rest IH];intros env[|first values]after Bind position id value Id Value;
 cbn[bind_runtime_values]in Bind;try discriminate.
 - destruct position;discriminate.
 - destruct(bind_fresh env head first)as[middle|reason| |reason|reason]eqn:Fresh;cbn[bind_execution]in Bind;try discriminate.
   destruct position as[|position];cbn in Id,Value.
   + injection Id as <-;injection Value as <-.
     eapply bind_runtime_values_preserves_existing;[exact Bind|eapply bind_fresh_lookup;exact Fresh].
   + eapply IH;eassumption.
Qed.
Theorem warp_fold_bind_succeeds:forall ids env values,
 NoDup ids->(forall id,In id ids->env id=None)->List.length ids=List.length values->
 exists after,bind_runtime_values env ids values=Returned after.
Proof.
 induction ids as[|id rest IH];intros env[|value values]Distinct Unbound Length;cbn in Length;try discriminate.
 - exists env;reflexivity.
 - inversion Distinct as[|? ? Outside Tail];subst.
   cbn[bind_runtime_values];unfold bind_fresh;rewrite(Unbound id(or_introl eq_refl));cbn[bind_execution].
   apply IH;[exact Tail| |lia].
   intros other Member;cbn;destruct(Nat.eqb other id)eqn:Same;[apply Nat.eqb_eq in Same;subst;contradiction|].
   apply Unbound;right;exact Member.
Qed.
Theorem warp_fold_bind_outside:forall ids env values after,
 bind_runtime_values env ids values=Returned after->forall id,~In id ids->after id=env id.
Proof. intros;eapply bind_runtime_values_outside_ids;eassumption. Qed.
Lemma warp_fold_nodup_select:forall(ids:list nat)positions,
 NoDup ids->NoDup positions->Forall(fun position=>position<List.length ids)positions->
 NoDup(map(fun position=>nth position ids 0)positions).
Proof.
 intros ids positions Distinct Positions Bounds;induction Positions as[|position rest Outside Tail IH];[constructor|].
 inversion Bounds as[|? ? Bound Rest];subst.
 cbn;constructor;[|apply IH;exact Rest].
 intro Member;apply in_map_iff in Member as[other[Same Inside]].
 rewrite Forall_forall in Rest;pose proof(Rest other Inside)as OtherBound.
 apply(NoDup_nth ids 0)in Same;[subst;contradiction|exact Distinct|exact OtherBound|exact Bound].
Qed.
