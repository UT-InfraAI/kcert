From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
Open Scope Z_scope.
Example half_smallest_subnormal_units : floating_finite_units Binary16 1=Some 1.
Proof. vm_compute;reflexivity. Qed.
Example half_one_units : floating_finite_units Binary16 15360=Some 16777216.
Proof. vm_compute;reflexivity. Qed.
Example half_negative_zero_units : floating_finite_units Binary16 32768=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example single_smallest_subnormal_units : floating_finite_units Binary32 1=Some 1.
Proof. vm_compute;reflexivity. Qed.
Example invalid_half_refused : floating_finite_units Binary16 65536=None.
Proof. vm_compute;reflexivity. Qed.
Example infinity_has_no_finite_distance : floating_finite_units Binary16 31744=None.
Proof. vm_compute;reflexivity. Qed.
Example one_step_admitted : floating_budget_equivb Binary16 1 0 1=true.
Proof. vm_compute;reflexivity. Qed.
Example two_steps_exceed_one_budget : floating_budget_equivb Binary16 1 0 2=false.
Proof. vm_compute;reflexivity. Qed.
Example two_steps_fit_composed_budget : floating_budget_equivb Binary16 2 0 2=true.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_nan_payloads_permitted : floating_budget_equivb Binary16 0 32257 65279=true.
Proof. vm_compute;reflexivity. Qed.
Example opposite_infinity_refused : floating_budget_equivb Binary16 999999 31744 64512=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_infinity_change_refused : floating_budget_equivb Binary16 999999999999 31743 31744=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_budget_refused : floating_budget_equivb Binary16 (-1) 0 0=false.
Proof. vm_compute;reflexivity. Qed.
Example fp16_rounding_budget_golden :
  accumulation_error_budget 3 2048 8388608 281474976710656=412543397890.
Proof. vm_compute;reflexivity. Qed.
Example fp32_rounding_budget_golden :
  accumulation_error_budget 3 16777216 0 281474976710656=50331652.
Proof. vm_compute;reflexivity. Qed.
Example empty_dot_budget : dot_output_budget DotFP16 0 0=0.
Proof. reflexivity. Qed.
Example fp16_cancellation_budget_golden :
  dot_output_budget DotFP16 256 (65536*281474976710656+4398046511104)=147522290809.
Proof. vm_compute;reflexivity. Qed.
Example fp32_cancellation_budget_golden :
  dot_output_budget DotFP32 256 (65536*281474976710656+4398046511104)=1107313161.
Proof. vm_compute;reflexivity. Qed.
Example cancellation_is_within_fp16_policy :
  floating_budget_equivb Binary16 147522290809 9216 0=true.
Proof. vm_compute;reflexivity. Qed.
