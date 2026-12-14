From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR ExecutionOutcome FloatingOps FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
From Kcert.Test.ir Require Import GuardedHalfDotFoldRegression.
Import ListNotations.
Open Scope Z_scope.
Definition output_tail : half_dot_tail :=
  {|half_dot_carry:=10;half_dot_left:=11;half_dot_right:=12;half_dot_left_extended:=13;
    half_dot_right_extended:=14;half_dot_product:=15;half_dot_next:=16;
    half_dot_multiply_operands:=[13;14]%nat;half_dot_add_operands:=[10;15]%nat|}.
Lemma source_step_fixture : forall lhs rhs carry el er product next,
  eval_floating Index64 FloatExtend [lhs]=Returned el ->
  eval_floating Index64 FloatExtend [rhs]=Returned er ->
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeMultiply) [el;er]=Returned product ->
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeAdd) [carry;product]=Returned next ->
  half_dot_scalar_trace Index64 output_tail lhs rhs carry next.
Proof.
  intros lhs rhs carry el er product next L R P A.
  exists el,er,product,[el;er],[carry;product];repeat split;try assumption;left;split;reflexivity.
Qed.

Example source_two_step_fold : half_dot_fold_trace Index64 output_tail (test_float 0)
  [(0,(test_half 15360,test_half 16384));(1,(test_half 15360,test_half 16384))] (test_float 1082130432).
Proof.
  eapply HalfDotFoldStep.
  - eapply source_step_fixture with (el:=test_float 1065353216) (er:=test_float 1073741824)
      (product:=test_float 1073741824);vm_compute;reflexivity.
  - eapply HalfDotFoldStep.
    + eapply source_step_fixture with (el:=test_float 1065353216) (er:=test_float 1073741824)
        (product:=test_float 1073741824);vm_compute;reflexivity.
    + constructor.
Qed.
Example normal_complete_output_budget : exists (terms:list Z) (reference actual source_units candidate_units:Z),
  half_dot_terms half_binding_units [(0,(test_half 15360,test_half 16384));(1,(test_half 15360,test_half 16384))]=Some terms /\
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 2 (half_dot_term_norm terms)) reference actual /\
  test_half 17408=FloatingBinding (FloatBits Binary16 reference) /\
  test_half 17408=FloatingBinding (FloatBits Binary16 actual).
Proof.
  destruct (guarded_half_dot_complete_stored_output Index64 output_tail (test_float 0) _
    (test_float 1082130432) (test_half 17408) (test_half 17408)
    ltac:(vm_compute;reflexivity) source_two_step_fold two_step_actual_fold
    ltac:(change (2<=256)%nat;lia) ltac:(vm_compute;reflexivity)) as
    [terms [reference [actual [source_units [candidate_units [Terms [_ [Stored [Candidate [_ [_ [_ [_ Budget]]]]]]]]]]]]].
  exists terms,reference,actual,source_units,candidate_units;split;[exact Terms|];
    split;[exact Budget|];split;assumption.
Qed.

Definition tie_samples := [(0,(test_half 15360,test_half 15360));
  (1,(test_half 15360,test_half 4096));(2,(test_half 15360,test_half 4096))].
Example source_tie_rounding_fold : half_dot_fold_trace Index64 output_tail (test_float 0)
  tie_samples (test_float 1065361408).
Proof.
  unfold tie_samples;eapply HalfDotFoldStep.
  - eapply source_step_fixture with (el:=test_float 1065353216) (er:=test_float 1065353216)
      (product:=test_float 1065353216);vm_compute;reflexivity.
  - eapply HalfDotFoldStep.
    + eapply source_step_fixture with (el:=test_float 1065353216) (er:=test_float 973078528)
        (product:=test_float 973078528);vm_compute;reflexivity.
    + eapply HalfDotFoldStep.
      * eapply source_step_fixture with (el:=test_float 1065353216) (er:=test_float 973078528)
          (product:=test_float 973078528);vm_compute;reflexivity.
      * constructor.
Qed.
Lemma guarded_small_step_fixture : forall carry lhs rhs el er product next,
  eval_floating Index64 FloatExtend [lhs]=Returned el ->
  eval_floating Index64 FloatExtend [rhs]=Returned er ->
  eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeMultiply) [el;er]=Returned product ->
  eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
    [test_float 3271557120;product]=Returned (guarded_dot_flag_binding true) ->
  eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
    [product;test_float 1124073472]=Returned (guarded_dot_flag_binding true) ->
  eval_floating Index64 (FloatFMA Binary16 NearestEven) [lhs;rhs;carry]=Returned next ->
  guarded_half_dot_step_trace Index64 carry true lhs rhs next true.
Proof.
  intros carry lhs rhs el er product next L R P Low High Fma.
  exists el,er,product,[el;er],true,true,true,[lhs;rhs].
  repeat split;try assumption;try solve [left;reflexivity];apply guarded_dot_and_evaluates.
Qed.
Example candidate_tie_rounding_fold : guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true
  tie_samples (test_half 15360) true.
Proof.
  unfold tie_samples;eapply GuardedHalfDotStep.
  - eapply guarded_small_step_fixture with (el:=test_float 1065353216) (er:=test_float 1065353216)
      (product:=test_float 1065353216);vm_compute;reflexivity.
  - eapply GuardedHalfDotStep.
    + eapply guarded_small_step_fixture with (el:=test_float 1065353216) (er:=test_float 973078528)
        (product:=test_float 973078528);vm_compute;reflexivity.
    + eapply GuardedHalfDotStep.
      * eapply guarded_small_step_fixture with (el:=test_float 1065353216) (er:=test_float 973078528)
          (product:=test_float 973078528);vm_compute;reflexivity.
      * constructor.
Qed.
Example differing_output_still_within_actual_norm_budget :
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 3 281749854617600) 15361 15360.
Proof.
  destruct (guarded_half_dot_complete_stored_output Index64 output_tail (test_float 0) tie_samples
    (test_float 1065361408) (test_half 15361) (test_half 15360)
    ltac:(vm_compute;reflexivity) source_tie_rounding_fold candidate_tie_rounding_fold
    ltac:(change (3<=256)%nat;lia) ltac:(vm_compute;reflexivity)) as
    [terms [reference [actual [source_units [candidate_units [Terms [_ [Stored [Candidate [_ [_ [_ [_ Budget]]]]]]]]]]]]].
  vm_compute in Terms;inversion Terms;subst terms;inversion Stored;inversion Candidate;subst reference actual.
  exact Budget.
Qed.
Example norm_comes_from_original_samples :
  half_dot_terms half_binding_units tie_samples=Some [281474976710656;137438953472;137438953472] /\
  half_dot_term_norm [281474976710656;137438953472;137438953472]=281749854617600.
Proof. vm_compute;split;reflexivity. Qed.

Example empty_complete_output_is_positive_zero :
  guarded_dot_half_zero=guarded_dot_half_zero /\
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 0 0) 0 0.
Proof.
  destruct (guarded_half_dot_empty_output Index64 output_tail (test_float 0) (test_float 0)
    guarded_dot_half_zero guarded_dot_half_zero ltac:(vm_compute;reflexivity)
    (HalfDotFoldEnd Index64 output_tail (test_float 0))
    (GuardedHalfDotEnd Index64 guarded_dot_half_zero true) ltac:(vm_compute;reflexivity)) as [_ [Zero Budget]].
  split;[reflexivity|exact Budget].
Qed.

Definition exceptional_source_run raw (memory:byte_memory) := Returned ([test_float raw],memory).
Example lazy_nan_fallback_skips_bad_fast_branch : forall memory,
  eval_runtime_if Index64 [FloatingType Binary16] (Bits (Integer W1) 0)
    (fun _=>Undefined "unselected fast callback"%string)
    (fun state=>half_dot_complete_original_output Index64 (exceptional_source_run 2143289344 state)) memory=
    Returned ([test_half 32256],memory).
Proof. intros;vm_compute;reflexivity. Qed.
Example lazy_infinity_fallback_exact_bits : forall memory,
  eval_runtime_if Index64 [FloatingType Binary16] (Bits (Integer W1) 0)
    (fun _=>Undefined "unselected fast callback"%string)
    (fun state=>half_dot_complete_original_output Index64 (exceptional_source_run 2139095040 state)) memory=
    Returned ([test_half 31744],memory).
Proof. intros;vm_compute;reflexivity. Qed.
Example lazy_negative_zero_fallback_exact_bits : forall memory,
  eval_runtime_if Index64 [FloatingType Binary16] (Bits (Integer W1) 0)
    (fun _=>Undefined "unselected fast callback"%string)
    (fun state=>half_dot_complete_original_output Index64 (exceptional_source_run 2147483648 state)) memory=
    Returned ([test_half 32768],memory).
Proof. intros;vm_compute;reflexivity. Qed.
Example lazy_true_skips_bad_original_branch : forall memory,
  eval_runtime_if Index64 [FloatingType Binary16] (Bits (Integer W1) 1)
    (fun state=>Returned ([test_half 15360],state))
    (fun _=>Undefined "unselected original callback"%string) memory=
    Returned ([test_half 15360],memory).
Proof. intros;vm_compute;reflexivity. Qed.

Print Assumptions output_tail.
Print Assumptions source_step_fixture.
Print Assumptions source_two_step_fold.
Print Assumptions normal_complete_output_budget.
Print Assumptions tie_samples.
Print Assumptions source_tie_rounding_fold.
Print Assumptions guarded_small_step_fixture.
Print Assumptions candidate_tie_rounding_fold.
Print Assumptions differing_output_still_within_actual_norm_budget.
Print Assumptions norm_comes_from_original_samples.
Print Assumptions empty_complete_output_is_positive_zero.
Print Assumptions exceptional_source_run.
Print Assumptions lazy_nan_fallback_skips_bad_fast_branch.
Print Assumptions lazy_infinity_fallback_exact_bits.
Print Assumptions lazy_negative_zero_fallback_exact_bits.
Print Assumptions lazy_true_skips_bad_original_branch.
