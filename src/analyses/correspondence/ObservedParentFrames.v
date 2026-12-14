(** Every name in exact admitted parent facts has a binding. Actual fresh-SSA
    extensions therefore keep agreement on these names through both paths. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
Import ListNotations.

Lemma admission_fact_name_present:forall facts id,In id(map fst facts)->exists fact,admission_lookup facts id=Some fact.
Proof.
 induction facts as[|[key fact]following IH];intros id Member;[contradiction|].
 cbn[map fst In admission_lookup]in Member|-*.
 destruct(Nat.eqb id key)eqn:Same;[exists fact;reflexivity|].
 destruct Member as[Equal|Later];[subst id;rewrite Nat.eqb_refl in Same;discriminate|apply IH;exact Later].
Qed.

Theorem actual_admitted_parent_extensions_agree:forall iw cfg owner base facts first second after_first after_second,
 admission_environment_models iw cfg owner base facts first->
 environments_agree_on(map fst facts)first second->
 existing_bindings_preserved first after_first->existing_bindings_preserved second after_second->
 environments_agree_on(map fst facts)after_first after_second.
Proof.
 intros iw cfg owner base facts first second after_first after_second Models Agree First Second id Member.
 destruct(admission_fact_name_present facts id Member)as[fact Fact].
 specialize(Models id);rewrite Fact in Models;destruct Models as[binding[Known Value]].
 assert(Other:second id=Some binding)by(rewrite <-(Agree id Member);exact Known).
 rewrite(First id binding Known),(Second id binding Other);reflexivity.
Qed.
