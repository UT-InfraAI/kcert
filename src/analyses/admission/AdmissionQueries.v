(** * Shared typed queries over checked admission facts.
    Proposed endpoints are checked against the current fact table.
    Consumer theorems connect accepted queries to the existing interpreter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ScalarTotality ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.AnalysisInterface.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record operands_query := { queried_operands:list nat; queried_operand_types:list scalar_type }.
Definition check_operands_query facts query (_:unit) :=
  if admission_operands_check facts (queried_operands query) (queried_operand_types query)
  then WitnessProved else WitnessViolated.
Definition operands_analysis : analysis_module admission_facts.
Proof.
  refine {|analysis_query:=operands_query;analysis_witness:=unit;analysis_name:="ssa.operand-types";
    analysis_version:=1;analysis_predicate:=fun facts query _=>
      admission_operands_check facts (queried_operands query) (queried_operand_types query)=true;
    analysis_check:=check_operands_query|}.
  - intros facts query witness E;unfold check_operands_query in E.
    destruct (admission_operands_check _ _ _) eqn:Echeck;[reflexivity|discriminate].
  - intros facts query witness E;unfold check_operands_query in E.
    destruct (admission_operands_check _ _ _) eqn:Echeck;[discriminate|intros H;discriminate].
Defined.
Theorem operands_analysis_values : forall iw cfg ctx base facts env query witness,
  analysis_predicate _ operands_analysis facts query witness ->
  admission_environment_models iw cfg ctx base facts env ->
  exists values,lookup_scalars env (queried_operands query)=Returned values /\
    scalar_arguments_check iw (queried_operand_types query) values=true /\ Forall nonpoison_scalar values.
Proof.
  intros iw cfg ctx base facts env query witness Hcheck Henv.
  exact (admission_operands_sound (queried_operands query) (queried_operand_types query) iw cfg ctx base facts env Hcheck Henv).
Qed.

Record index_query := { queried_index:nat; queried_extent:Z }.
Record index_witness := { proposed_lower:Z; proposed_upper:Z }.
Definition index_query_predicate facts query witness : Prop :=
  admission_lookup facts (queried_index query)=Some (AdmissionIndex (proposed_lower witness) (proposed_upper witness)) /\
    admission_index_check facts (queried_index query) (queried_extent query)=true.
Definition check_index_query facts query witness := match admission_lookup facts (queried_index query) with
  | Some (AdmissionIndex lower upper)=>
      if (lower=?proposed_lower witness) && (upper=?proposed_upper witness) then
        if admission_index_check facts (queried_index query) (queried_extent query) then WitnessProved else WitnessViolated
      else WitnessUnproved
  | _=>WitnessUnproved end.
Definition index_analysis : analysis_module admission_facts.
Proof.
  refine {|analysis_query:=index_query;analysis_witness:=index_witness;analysis_name:="scalar.index-range";
    analysis_version:=1;analysis_predicate:=index_query_predicate;analysis_check:=check_index_query|}.
  - intros facts query witness E;unfold check_index_query in E.
    destruct (admission_lookup facts (queried_index query)) as [[ty|lower upper|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Elookup;try discriminate.
    destruct ((lower=?proposed_lower witness) && (upper=?proposed_upper witness)) eqn:Ebounds;[|discriminate].
    destruct (admission_index_check _ _ _) eqn:Echeck;[|discriminate].
    apply Bool.andb_true_iff in Ebounds as [Elower Eupper];apply Z.eqb_eq in Elower,Eupper;subst.
    unfold index_query_predicate;split;assumption.
  - intros facts query witness E;unfold check_index_query in E.
    destruct (admission_lookup facts (queried_index query)) as [[ty|lower upper|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Elookup;try discriminate.
    destruct ((lower=?proposed_lower witness) && (upper=?proposed_upper witness));[|discriminate].
    destruct (admission_index_check _ _ _) eqn:Echeck;[discriminate|].
    intros [_ H];rewrite Echeck in H;discriminate.
Defined.
Theorem index_analysis_values : forall iw cfg ctx base facts env query witness,
  analysis_predicate _ index_analysis facts query witness ->
  admission_environment_models iw cfg ctx base facts env ->
  exists index,env (queried_index query)=Some (ScalarBinding (Bits Index index)) /\
    value_well_formed iw (Bits Index index) /\ 0<=index<queried_extent query.
Proof.
  intros iw cfg ctx base facts env query witness [_ Hcheck] Henv.
  exact (admission_index_sound iw cfg ctx base facts env (queried_index query) (queried_extent query) Hcheck Henv).
Qed.

Inductive primitive_effect := ScalarEffect | ReadEffect | WriteEffect.
Definition primitive_effect_eqb first second := match first,second with
  | ScalarEffect,ScalarEffect | ReadEffect,ReadEffect | WriteEffect,WriteEffect=>true | _,_=>false end.
Lemma primitive_effect_eqb_spec : forall first second,primitive_effect_eqb first second=true <-> first=second.
Proof. intros [] [];cbn;intuition congruence. Qed.
Definition instruction_effect instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _=>Some ScalarEffect
  | LoadInstruction _ _ _=>Some ReadEffect
  | StoreInstruction _ _ _=>Some WriteEffect
  | _=>None end.
Definition check_effect_query instruction (_:unit) witness := match instruction_effect instruction with
  | Some effect=>if primitive_effect_eqb effect witness then WitnessProved else WitnessViolated
  | None=>WitnessUnproved end.
Definition effects_analysis : analysis_module structured_instruction.
Proof.
  refine {|analysis_query:=unit;analysis_witness:=primitive_effect;analysis_name:="memory.primitive-effect";
    analysis_version:=1;analysis_predicate:=fun instruction _ effect=>instruction_effect instruction=Some effect;
    analysis_check:=check_effect_query|}.
  - intros instruction query witness E;unfold check_effect_query in E.
    destruct (instruction_effect instruction) as [effect|] eqn:Eeffect;[|discriminate].
    destruct (primitive_effect_eqb effect witness) eqn:Eequal;[|discriminate].
    apply primitive_effect_eqb_spec in Eequal;subst;reflexivity.
  - intros instruction query witness E;unfold check_effect_query in E.
    destruct (instruction_effect instruction) as [effect|] eqn:Eeffect;[|discriminate].
    destruct (primitive_effect_eqb effect witness) eqn:Eequal;[discriminate|].
    intros H;inversion H;subst.
    rewrite (proj2 (primitive_effect_eqb_spec _ _) eq_refl) in Eequal;discriminate.
Defined.
Theorem scalar_effect_preserves_memory : forall iw cfg context fuel run instruction env memory local final,
  analysis_predicate _ effects_analysis instruction tt ScalarEffect ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel run instruction env memory local final Heffect E.
  destruct instruction;cbn [effects_analysis analysis_predicate instruction_effect] in Heffect;try discriminate.
  all: try (exact (proj1 (floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ E))).
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (lookup_scalars _ _) as [args|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (eval_scalar _ _ _) as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_fresh _ _ _) as [next|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  inversion E;reflexivity.
Qed.
