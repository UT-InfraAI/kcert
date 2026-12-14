(** Moving the original induction binding after carried arguments permits
    a fresh counter loop to compute the original row inside its body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.EnvironmentAgreement readonly.ReadonlyScheduling execution.StructuredBodyCorrespondence base.BoundedSameContext.
Import ListNotations.
Theorem bind_induction_after_carried_values : forall ids values env induction index bound local,
 ~In induction ids->bind_fresh env induction index=Returned bound->
 bind_runtime_values bound ids values=Returned local->
 exists carried after,bind_runtime_values env ids values=Returned carried /\
 bind_fresh carried induction index=Returned after /\environments_agree local after.
Proof.
 induction ids as[|id ids IH];intros[|value values]env induction index bound local Fresh Bound Local;
 cbn[bind_runtime_values]in Local|-*;try discriminate.
 - inversion Local;subst local;exists env,bound;split;[reflexivity|];split;[exact Bound|apply environments_agree_refl].
 - destruct(bind_fresh bound id value)as[next|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Local;try discriminate.
   destruct(fresh_bindings_commute env induction id index value bound next ltac:(intro Same;subst;apply Fresh;left;reflexivity)Bound Head)
   as[carried_head[bound_head[HeadFirst[IndexSecond Agreement]]]].
   destruct(agree_bind_runtime_values _ _ _ _ _ Agreement Local)as[changed[Changed ChangedAgreement]].
   destruct(IH values carried_head induction index bound_head changed ltac:(intro Member;apply Fresh;right;exact Member)IndexSecond Changed)
   as[carried[after[Carried[After FinalAgreement]]]].
   exists carried,after;rewrite HeadFirst;cbn[bind_execution];split;[exact Carried|];split;[exact After|].
   intros other;rewrite(ChangedAgreement other),(FinalAgreement other);reflexivity.
Qed.
Theorem bounded_delayed_induction_agreement : forall bound first second induction ids index values original carried delayed,
 identities_below bound(induction::ids)->~In induction ids->environments_agree_below bound first second->
 bind_runtime_values first(induction::ids)(index::values)=Returned original->
 bind_runtime_values second ids values=Returned carried->bind_fresh carried induction index=Returned delayed->
 environments_agree_below bound original delayed.
Proof.
 intros bound first second induction ids index values original carried delayed Bounded Fresh Agreement Original Carried Delayed.
 destruct(bounded_bind_runtime_values _ _ _ _ _ _ Bounded Agreement Original)as[mapped[Mapped Below]].
 cbn[bind_runtime_values]in Mapped.
 destruct(bind_fresh second induction index)as[head|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Mapped;try discriminate.
 destruct(bind_induction_after_carried_values _ _ _ _ _ _ _ Fresh Head Mapped)
 as[other[after[Other[After Equivalent]]]].
 rewrite Carried in Other;injection Other as Same;subst other.
 rewrite Delayed in After;injection After as Same;subst after.
 intros id InRange;rewrite(Below _ InRange),(Equivalent id);reflexivity.
Qed.
Theorem bounded_body_after_delayed_induction : forall fuel bound iw cfg context types body first second induction ids index values original carried delayed memory out final,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::ids)->~In induction ids->environments_agree_below bound first second->
 bind_runtime_values first(induction::ids)(index::values)=Returned original->
 bind_runtime_values second ids values=Returned carried->bind_fresh carried induction index=Returned delayed->
 eval_region_in_context fuel iw cfg context YieldExit types body original memory=Returned(out,final)->
 eval_region_in_context fuel iw cfg context YieldExit types body delayed memory=Returned(out,final).
Proof.
 intros fuel bound iw cfg context types body first second induction ids index values original carried delayed memory out final
 Context Body Bounded Fresh Agreement Original Carried Delayed Run.
 eapply bounded_region_same_context;[exact Context| |exact Body|exact Run].
 eapply bounded_delayed_induction_agreement;eassumption.
Qed.
