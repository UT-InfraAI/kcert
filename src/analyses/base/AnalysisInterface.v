(** * Typed analysis proposals with checked, candidate-bound evidence.
    A module defines its query, witness, predicate, and soundness checker.
    The common engine reruns the checker against the actual current subject. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
Import ListNotations.

Record analysis_binding := {
  binding_build:string;
  binding_source:string;
  binding_contract:string;
  binding_policy:string;
  binding_target:string;
  binding_candidate:nat;
  binding_sites:list nat;
}.
Fixpoint analysis_sites_eqb first second := match first,second with
  | [],[]=>true | a::rest,b::tail=>Nat.eqb a b && analysis_sites_eqb rest tail | _,_=>false end.
Lemma analysis_sites_eqb_spec : forall first second,analysis_sites_eqb first second=true <-> first=second.
Proof.
  induction first as [|a rest IH];intros [|b tail];cbn;try (split;intros H;discriminate).
  - tauto.
  - rewrite Bool.andb_true_iff,Nat.eqb_eq,IH;split;[intros [-> ->];reflexivity|intros H;inversion H;auto].
Qed.
Definition analysis_binding_eqb first second :=
  String.eqb (binding_build first) (binding_build second) &&
  String.eqb (binding_source first) (binding_source second) &&
  String.eqb (binding_contract first) (binding_contract second) &&
  String.eqb (binding_policy first) (binding_policy second) &&
  String.eqb (binding_target first) (binding_target second) &&
  Nat.eqb (binding_candidate first) (binding_candidate second) &&
  analysis_sites_eqb (binding_sites first) (binding_sites second).
Lemma analysis_binding_eqb_spec : forall first second,analysis_binding_eqb first second=true <-> first=second.
Proof.
  intros [ab asource ac ap atarget an ai] [bb bsource bc bp btarget bn bi];unfold analysis_binding_eqb;cbn.
  rewrite !Bool.andb_true_iff,!String.eqb_eq,Nat.eqb_eq,analysis_sites_eqb_spec.
  split;[intros [[[[[[-> ->] ->] ->] ->] ->] ->];reflexivity|intros H;inversion H;repeat split;reflexivity].
Qed.

Inductive witness_decision := WitnessProved | WitnessViolated | WitnessUnproved.
Definition witness_provedb decision := match decision with WitnessProved=>true | _=>false end.
Record analysis_module (subject:Type) := {
  analysis_query:Type;
  analysis_witness:Type;
  analysis_name:string;
  analysis_version:nat;
  analysis_predicate:subject->analysis_query->analysis_witness->Prop;
  analysis_check:subject->analysis_query->analysis_witness->witness_decision;
  analysis_check_sound:forall current query witness,
    analysis_check current query witness=WitnessProved -> analysis_predicate current query witness;
  analysis_check_violated:forall current query witness,
    analysis_check current query witness=WitnessViolated -> ~analysis_predicate current query witness;
}.
Record analysis_proposal subject (extension:analysis_module subject) := {
  analysis_proposal_binding:analysis_binding;
  analysis_proposal_name:string;
  analysis_proposal_version:nat;
  analysis_proposal_query:analysis_query _ extension;
  analysis_proposal_witness:analysis_witness _ extension;
}.
Inductive analysis_result := AnalysisAccepted | AnalysisStale | AnalysisUnknownVersion | AnalysisFalse | AnalysisCannotProve.
Definition validate_analysis subject (extension:analysis_module subject) current binding
    (proposal:analysis_proposal subject extension) :=
  if analysis_binding_eqb binding (analysis_proposal_binding _ _ proposal) then
    if String.eqb (analysis_name _ extension) (analysis_proposal_name _ _ proposal) &&
      Nat.eqb (analysis_version _ extension) (analysis_proposal_version _ _ proposal) then
      match analysis_check _ extension current (analysis_proposal_query _ _ proposal) (analysis_proposal_witness _ _ proposal) with
      | WitnessProved=>AnalysisAccepted | WitnessViolated=>AnalysisFalse | WitnessUnproved=>AnalysisCannotProve end
    else AnalysisUnknownVersion
  else AnalysisStale.

Theorem validate_analysis_sound : forall subject extension current binding proposal,
  validate_analysis subject extension current binding proposal=AnalysisAccepted ->
  binding=analysis_proposal_binding _ _ proposal /\
  analysis_name _ extension=analysis_proposal_name _ _ proposal /\
  analysis_version _ extension=analysis_proposal_version _ _ proposal /\
  analysis_predicate _ extension current (analysis_proposal_query _ _ proposal) (analysis_proposal_witness _ _ proposal).
Proof.
  intros subject extension current binding proposal E;unfold validate_analysis in E.
  destruct (analysis_binding_eqb _ _) eqn:Ebinding;[|discriminate].
  destruct (String.eqb _ _ && Nat.eqb _ _) eqn:Eversion;[|discriminate].
  destruct (analysis_check _ _ _ _ _) eqn:Echeck;try discriminate.
  apply analysis_binding_eqb_spec in Ebinding;apply Bool.andb_true_iff in Eversion as [Ename Eversion].
  apply String.eqb_eq in Ename;apply Nat.eqb_eq in Eversion.
  repeat split;try assumption;eapply analysis_check_sound;exact Echeck.
Qed.
Theorem validate_analysis_false : forall subject extension current binding proposal,
  validate_analysis subject extension current binding proposal=AnalysisFalse ->
  ~analysis_predicate _ extension current (analysis_proposal_query _ _ proposal) (analysis_proposal_witness _ _ proposal).
Proof.
  intros subject extension current binding proposal E;unfold validate_analysis in E.
  destruct (analysis_binding_eqb _ _);[|discriminate].
  destruct (String.eqb _ _ && Nat.eqb _ _);[|discriminate].
  destruct (analysis_check _ _ _ _ _) eqn:Echeck;try discriminate.
  eapply analysis_check_violated;exact Echeck.
Qed.
Theorem changed_analysis_binding_rejected : forall subject extension current binding proposal,
  binding<>analysis_proposal_binding _ _ proposal ->
  validate_analysis subject extension current binding proposal=AnalysisStale.
Proof.
  intros subject extension current binding proposal H;unfold validate_analysis.
  destruct (analysis_binding_eqb _ _) eqn:E;[apply analysis_binding_eqb_spec in E;contradiction|reflexivity].
Qed.
