(** * A candidate-bound query for one ordered FP32 step with FP16 operands.
    Successful recognition establishes the arithmetic body and its readonly
    operand prefix. It does not establish an accuracy policy or loop completion. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import base.AnalysisInterface halfdot.HalfDotForm halfdot.HalfDotExecution.
Import ListNotations.
Open Scope string_scope.

Definition describe_half_dot_loop instruction := match instruction with
  | ForInstruction _ _ _ _ [carry] [_] [_] [FloatingType Binary32] body=>describe_half_dot_body carry body
  | _=>None end.
Definition half_dot_step_check instruction (_:unit) (_:unit) := match describe_half_dot_loop instruction with
  | Some _=>WitnessProved | None=>WitnessUnproved end.
Definition half_dot_step_analysis : analysis_module structured_instruction.
Proof.
  refine {|analysis_query:=unit;analysis_witness:=unit;analysis_name:="floating.half-dot-step";analysis_version:=1;
    analysis_predicate:=fun instruction _ _=>exists form,describe_half_dot_loop instruction=Some form;
    analysis_check:=half_dot_step_check|}.
  - intros instruction query witness H;unfold half_dot_step_check in H;
      destruct (describe_half_dot_loop instruction) as [form|] eqn:E;[exists form;reflexivity|discriminate].
  - intros instruction query witness H;unfold half_dot_step_check in H;
      destruct (describe_half_dot_loop instruction);discriminate.
Defined.
Theorem described_half_dot_loop_body : forall instruction form,
  describe_half_dot_loop instruction=Some form ->
  exists lower upper step induction carry initial result body,
    instruction=ForInstruction lower upper step induction [carry] [initial] [result] [FloatingType Binary32] body /\
    describe_half_dot_body carry body=Some form.
Proof.
  intros instruction form H;destruct instruction;cbn [describe_half_dot_loop] in H;try discriminate.
  destruct arguments as [|carry [|extra tail]],initial as [|seed [|extra' tail']],results as [|result [|extra'' tail'']],
    types as [|ty [|extra''' tail''']];try discriminate.
  all:destruct ty;try discriminate;destruct format;try discriminate.
  exists lower,upper,step,induction,carry,seed,result,body;auto.
Qed.
Theorem half_dot_step_analysis_body : forall instruction query witness,
  analysis_predicate _ half_dot_step_analysis instruction query witness ->
  exists lower upper step induction carry initial result form,
    instruction=ForInstruction lower upper step induction [carry] [initial] [result] [FloatingType Binary32]
      (half_dot_form_region form) /\ half_dot_tail_check (half_dot_suffix form)=true /\
    half_dot_carry (half_dot_suffix form)=carry /\
    forallb (half_dot_prefix_instructionb carry) (half_dot_prefix form)=true.
Proof.
  intros instruction query witness [form H].
  destruct (described_half_dot_loop_body _ _ H) as [lower [upper [step [induction [carry [initial [result [body [Ei Eb]]]]]]]]].
  destruct (describe_half_dot_body_checked _ _ _ Eb) as [Er [Ht [Hcarry Hp]]];subst body.
  exists lower,upper,step,induction,carry,initial,result,form;auto.
Qed.
