(** * Caller facts retained when an environment gains fresh SSA bindings.
    Known facts constrain their own bindings. New local bindings can coexist
    with those facts. The closed admission model remains the model used by
    instruction checkers to establish fresh result identities. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl execution.IterationFootprints admission.ArgumentAdmission.
Import ListNotations.
Definition admission_known_facts_models iw cfg ctx base facts env :=
  forall id fact,admission_lookup facts id=Some fact ->
    exists binding,env id=Some binding /\ admission_binding_models iw cfg ctx base fact binding.
Theorem closed_admission_known_facts : forall iw cfg ctx base facts env,
  admission_environment_models iw cfg ctx base facts env -> admission_known_facts_models iw cfg ctx base facts env.
Proof. intros iw cfg ctx base facts env H id fact E;specialize (H id);rewrite E in H;exact H. Qed.
Theorem admission_known_facts_frame : forall iw cfg ctx base facts before after,
  admission_known_facts_models iw cfg ctx base facts before -> existing_bindings_preserved before after ->
  admission_known_facts_models iw cfg ctx base facts after.
Proof. intros iw cfg ctx base facts before after Hmodel Hframe id fact E.
  destruct (Hmodel id fact E) as [binding [Ebinding Hbinding]];exists binding;auto. Qed.
Lemma admission_lookup_member : forall facts id fact,
  admission_lookup facts id=Some fact -> In (id,fact) facts.
Proof.
  induction facts as [|[key head] rest IH];intros id fact E;cbn in E;[discriminate|].
  destruct (Nat.eqb id key) eqn:Ekey.
  - apply Nat.eqb_eq in Ekey;inversion E;subst;left;reflexivity.
  - right;apply IH;exact E.
Qed.
Theorem caller_parameter_facts_frame : forall iw cfg ctx parameters schema values entries facts env,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts -> parameter_environment parameters values env ->
  admission_known_facts_models iw cfg ctx (listed_memory entries) facts env.
Proof.
  intros iw cfg ctx parameters schema values entries facts env Hi Ederive Hparameters id fact Elookup.
  apply admission_lookup_member in Elookup;apply In_nth_error in Elookup as [position Efact].
  destruct (derived_parameter_fact_index _ _ _ _ _ _ _ _ _ Ederive Efact) as [ty [Eparameter Eargument]].
  destruct (Hparameters position id ty Eparameter) as [binding [Evalue Eenv]].
  exists binding;split;[exact Eenv|].
  eapply derived_argument_fact_sound;[exact Hi| |exact Evalue|exact Eargument].
  rewrite nth_error_map;exact (f_equal (option_map snd) Eparameter).
Qed.
