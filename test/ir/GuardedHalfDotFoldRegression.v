From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding
  RuntimeTypes RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar.
From Kcert.Analyses Require Import halfdot.HalfDotFmaExecution halfdot.HalfDotNumericalTrace.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition test_half raw := FloatingBinding (FloatBits Binary16 raw).
Definition test_float raw := FloatingBinding (FloatBits Binary32 raw).

Lemma guarded_two_product_step : forall carry result,
  eval_floating Index64 (FloatFMA Binary16 NearestEven)
    [test_half 15360;test_half 16384;carry]=Returned result ->
  guarded_half_dot_step_trace Index64 carry true (test_half 15360) (test_half 16384) result true.
Proof.
  intros carry result Fma;unfold guarded_half_dot_step_trace.
  exists (test_float 1065353216),(test_float 1073741824),(test_float 1073741824),
    [test_float 1065353216;test_float 1073741824],true,true,true,[test_half 15360;test_half 16384].
  repeat split;try assumption;try solve [vm_compute;reflexivity];try solve [left;reflexivity].
Qed.
Example guarded_swapped_operands_step :
  guarded_half_dot_step_trace Index64 guarded_dot_half_zero true (test_half 15360) (test_half 16384) (test_half 16384) true.
Proof.
  unfold guarded_half_dot_step_trace.
  exists (test_float 1065353216),(test_float 1073741824),(test_float 1073741824),
    [test_float 1073741824;test_float 1065353216],true,true,true,[test_half 16384;test_half 15360].
  repeat split;try solve [vm_compute;reflexivity];right;reflexivity.
Qed.
Example guarded_nan_failed_step :
  guarded_half_dot_step_trace Index64 guarded_dot_half_zero true (test_half 32256) (test_half 15360) (test_half 32256) false.
Proof.
  unfold guarded_half_dot_step_trace.
  exists (test_float 2143289344),(test_float 1065353216),(test_float 2143289344),
    [test_float 2143289344;test_float 1065353216],false,false,false,[test_half 32256;test_half 15360].
  repeat split;try solve [vm_compute;reflexivity];left;reflexivity.
Qed.
Example guarded_false_stays_false :
  guarded_half_dot_step_trace Index64 guarded_dot_half_zero false (test_half 15360) (test_half 16384) (test_half 16384) false.
Proof.
  unfold guarded_half_dot_step_trace.
  exists (test_float 1065353216),(test_float 1073741824),(test_float 1073741824),
    [test_float 1065353216;test_float 1073741824],true,true,true,[test_half 15360;test_half 16384].
  repeat split;try solve [vm_compute;reflexivity];left;reflexivity.
Qed.
Example two_step_actual_fold :
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true
    [(0,(test_half 15360,test_half 16384));(1,(test_half 15360,test_half 16384))] (test_half 17408) true.
Proof.
  eapply GuardedHalfDotStep;[apply guarded_two_product_step;vm_compute;reflexivity|].
  eapply GuardedHalfDotStep;[apply guarded_two_product_step;vm_compute;reflexivity|constructor].
Qed.
Example two_step_actual_numerical_budget : exists terms final,
  half_dot_terms half_binding_units [(0,(test_half 15360,test_half 16384));(1,(test_half 15360,test_half 16384))]=Some terms /\
  List.length terms=2%nat /\half_binding_units (test_half 17408)=Some final /\
  Z.abs(16777216*final-half_dot_term_sum terms)<=dot_accumulation_budget DotFP16 2 (half_dot_term_norm terms).
Proof.
  destruct (guarded_half_dot_fold_numerical_trace _ _ _ two_step_actual_fold ltac:(change (2<=256)%nat;lia)) as
    [terms [final [Terms [Length [Final [_ [_ Budget]]]]]]].
  exists terms,final;repeat split;assumption.
Qed.
Example failed_nan_fold_is_typed :
  runtime_binding_check Index64 (FloatingType Binary16) (test_half 32256)=true.
Proof.
  apply guarded_half_dot_failed_fold_typed with (samples:=[(0,(test_half 32256,test_half 15360))]).
  eapply GuardedHalfDotStep;[exact guarded_nan_failed_step|constructor].
Qed.
Example false_seed_cannot_return_true : forall samples result result_flag,
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero false samples result result_flag ->result_flag=false.
Proof. intros;eapply guarded_half_dot_fold_false_persistent;[exact H|reflexivity]. Qed.

(** A real run_runtime_for execution of two checked carried values. The body
    evaluates the FMA at each step; its guard operations are fixed valid facts
    for the source-produced test operands. No numerical trace is supplied. *)
Definition test_loop_body (index:Z) (carried:list runtime_binding) (memory:byte_memory) := match carried with
  | [carry;ScalarBinding flag] =>
      bind_execution (eval_floating Index64 (FloatFMA Binary16 NearestEven)
        [test_half 15360;test_half 16384;carry])
        (fun result=>Returned ([result;ScalarBinding flag],memory))
  | _=>Unsupported "test carried arity" end.
Lemma test_loop_body_witness : forall index seed flag state values next,
  test_loop_body index [seed;guarded_dot_flag_binding flag] state=Returned (values,next) ->
  next=state /\exists lhs rhs result next_flag,
    values=[result;guarded_dot_flag_binding next_flag] /\
    guarded_half_dot_step_trace Index64 seed flag lhs rhs result next_flag.
Proof.
  intros index seed flag state values next Execute;cbn [test_loop_body guarded_dot_flag_binding] in Execute.
  destruct (eval_floating Index64 (FloatFMA Binary16 NearestEven) [test_half 15360;test_half 16384;seed])
    as [result|reason| |reason|reason] eqn:Fma;cbn [bind_execution] in Execute;try discriminate.
  inversion Execute;subst;split;[reflexivity|exists (test_half 15360),(test_half 16384),result,flag;split;[reflexivity|]].
  unfold guarded_half_dot_step_trace.
  exists (test_float 1065353216),(test_float 1073741824),(test_float 1073741824),
    [test_float 1065353216;test_float 1073741824],true,true,true,[test_half 15360;test_half 16384].
  destruct flag;repeat split;try assumption;try solve [vm_compute;reflexivity];try solve [left;reflexivity].
Qed.

Example real_two_carry_loop_execution : forall memory,
  run_runtime_for 2 Index64 [FloatingType Binary16;ScalarType (Integer W1)] test_loop_body 0 2 1
    [guarded_dot_half_zero;guarded_dot_flag_binding true] memory=
    Returned ([test_half 17408;guarded_dot_flag_binding true],memory).
Proof. intros;vm_compute;reflexivity. Qed.
Example real_two_carry_loop_trace : forall (memory:byte_memory),exists samples,
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true samples (test_half 17408) true.
Proof.
  intros memory.
  destruct (run_runtime_for_guarded_half_dot_trace 2 Index64 test_loop_body 0 2 1 guarded_dot_half_zero true
    memory [test_half 17408;guarded_dot_flag_binding true] memory test_loop_body_witness
    (real_two_carry_loop_execution memory)) as [samples [result [flag [Values [_ Trace]]]]].
  destruct flag.
  - inversion Values;subst;exists samples;exact Trace.
  - discriminate Values.
Qed.

Print Assumptions test_half.
Print Assumptions test_float.
Print Assumptions guarded_two_product_step.
Print Assumptions guarded_swapped_operands_step.
Print Assumptions guarded_nan_failed_step.
Print Assumptions guarded_false_stays_false.
Print Assumptions two_step_actual_fold.
Print Assumptions two_step_actual_numerical_budget.
Print Assumptions failed_nan_fold_is_typed.
Print Assumptions false_seed_cannot_return_true.
Print Assumptions test_loop_body.
Print Assumptions test_loop_body_witness.
Print Assumptions real_two_carry_loop_execution.
Print Assumptions real_two_carry_loop_trace.
