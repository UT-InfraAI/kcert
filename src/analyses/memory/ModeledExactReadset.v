(** Retained values and checked absence preserve a complete source read set. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Definition admission_absence_closedb observed first second:=forallb(fun id=>
 match admission_lookup first id with
 |Some _=>true
 |None=>match admission_lookup second id with None=>true|Some _=>false end end)observed.
Theorem checked_admission_absence_closed:forall observed first second,
 admission_absence_closedb observed first second=true->
 forall id,In id observed->admission_lookup first id=None->admission_lookup second id=None.
Proof.
 intros observed first second Closed id Member Absent;unfold admission_absence_closedb in Closed.
 apply forallb_forall with(x:=id)in Closed;[|exact Member].
 rewrite Absent in Closed;destruct(admission_lookup second id);[discriminate|reflexivity].
Qed.
Theorem modeled_retained_bindings_derive_exact_readset:forall iw cfg first_owner second_owner first_memory second_memory observed first_facts second_facts first second,
 admission_environment_models iw cfg first_owner first_memory first_facts first->
 admission_environment_models iw cfg second_owner second_memory second_facts second->
 existing_bindings_preserved first second->admission_absence_closedb observed first_facts second_facts=true->
 environments_agree_on observed first second.
Proof.
 intros iw cfg first_owner second_owner first_memory second_memory observed first_facts second_facts first second
 First Second Retained Closed id Member.
 destruct(first id)as[value|]eqn:Known.
 - symmetry;apply Retained;exact Known.
 - assert(Absent:admission_lookup first_facts id=None).
   { specialize(First id);destruct(admission_lookup first_facts id)as[fact|]eqn:Fact;[|reflexivity].
     destruct First as[binding[Present Model]];rewrite Known in Present;discriminate. }
   pose proof(checked_admission_absence_closed _ _ _ Closed _ Member Absent)as Later.
   specialize(Second id);rewrite Later in Second;symmetry;exact Second.
Qed.
