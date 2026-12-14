(** * Shared instruction analyses for registered source rewrites.
    Proposed operand and effect facts are checked against the decoded AST.
    Unsupported instruction forms remain unproved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep.
From Kcert.Analyses Require Import base.AnalysisInterface execution.RegionComparison.
Import ListNotations.
Open Scope string_scope.
Definition equivalence_query_check (subject:structured_instruction*structured_instruction) (_:unit) (_:unit) :=
  if primitive_equivalence_check (fst subject) (snd subject) then WitnessProved else WitnessUnproved.
Definition instruction_equivalence_analysis : analysis_module (structured_instruction*structured_instruction).
Proof.
  refine {|analysis_query:=unit;analysis_witness:=unit;analysis_name:="integer.primitive-equivalence";analysis_version:=1;
    analysis_predicate:=fun subject _ _=>primitive_equivalence_check (fst subject) (snd subject)=true;
    analysis_check:=equivalence_query_check|}.
  - intros subject query witness E;unfold equivalence_query_check in E;destruct (primitive_equivalence_check _ _) eqn:Echeck;[reflexivity|discriminate].
  - intros subject query witness E;unfold equivalence_query_check in E;destruct (primitive_equivalence_check _ _);discriminate.
Defined.
Theorem instruction_equivalence_analysis_execution : forall subject query witness,
  analysis_predicate _ instruction_equivalence_analysis subject query witness -> forall iw cfg context fuel run env memory,
  eval_instruction_in_context iw cfg context fuel run (fst subject) env memory=
    eval_instruction_in_context iw cfg context fuel run (snd subject) env memory.
Proof. intros subject query witness H;destruct (primitive_equivalence_check_sound _ _ H) as [_ [_ Heq]];exact Heq. Qed.

Definition instruction_operands instruction := match instruction with
  | ScalarInstruction _ _ operands=>Some operands
  | LoadInstruction _ view indices=>Some (view::indices)
  | StoreInstruction view value indices=>Some (view::value::indices)
  | _=>None end.
Record dependency_query := {dependency_position:nat;dependency_operand:nat}.
Definition dependency_predicate instruction query (_:unit) : Prop :=
  exists operands,instruction_operands instruction=Some operands /\ nth_error operands (dependency_position query)=Some (dependency_operand query).
Definition dependency_query_check instruction query (_:unit) := match instruction_operands instruction with
  | Some operands=>match nth_error operands (dependency_position query) with
      | Some operand=>if Nat.eqb operand (dependency_operand query) then WitnessProved else WitnessViolated
      | None=>WitnessViolated end
  | None=>WitnessUnproved end.
Definition dependencies_analysis : analysis_module structured_instruction.
Proof.
  refine {|analysis_query:=dependency_query;analysis_witness:=unit;analysis_name:="ssa.operand-dependency";analysis_version:=1;
    analysis_predicate:=dependency_predicate;analysis_check:=dependency_query_check|}.
  - intros instruction query witness E;unfold dependency_query_check in E.
    destruct (instruction_operands instruction) as [operands|] eqn:Eoperands;[|discriminate].
    destruct (nth_error operands (dependency_position query)) as [operand|] eqn:Eoperand;[|discriminate].
    destruct (Nat.eqb operand (dependency_operand query)) eqn:Eequal;[|discriminate];apply Nat.eqb_eq in Eequal;subst.
    exists operands;split;assumption.
  - intros instruction query witness E [operands [Eoperands Eoperand]];unfold dependency_query_check in E;rewrite Eoperands,Eoperand,Nat.eqb_refl in E;discriminate.
Defined.
Fixpoint instruction_at_path path (region:structured_region) {struct region} := match path,region with
  | 0::[],RegionDo instruction _=>Some instruction
  | 0::rest,RegionDo (ForInstruction _ _ _ _ _ _ _ _ body) _=>instruction_at_path rest body
  | S index::rest,RegionDo _ following=>instruction_at_path (index::rest) following
  | _,_=>None end.
