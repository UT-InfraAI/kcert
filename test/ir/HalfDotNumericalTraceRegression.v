(** Source terms, cancellation, empty reductions, and finite-domain checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute
  FloatingNumericalBudget AccumulationBudget.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
Import ListNotations.
Open Scope Z_scope.

Definition trace_half_units (binding:runtime_binding) : option Z := match binding with
  | FloatingBinding (FloatBits Binary16 raw)=>floating_finite_units Binary16 raw
  | _=>None end.
Definition trace_product_units (binding:runtime_binding) : option Z := match binding with
  | FloatingBinding (FloatBits Binary32 raw)=>
      match floating_finite_units Binary32 raw with
      | Some units=>if units mod 2^101=?0 then Some (units/2^101) else None
      | None=>None end
  | _=>None end.
Definition trace_zero := FloatingBinding (FloatBits Binary32 0).
Definition trace_negative_zero := FloatingBinding (FloatBits Binary32 2147483648).
Definition trace_one := FloatingBinding (FloatBits Binary32 1065353216).
Definition trace_negative_one := FloatingBinding (FloatBits Binary32 3212836864).
Definition trace_half_one := FloatingBinding (FloatBits Binary16 15360).
Definition trace_half_negative_one := FloatingBinding (FloatBits Binary16 48128).
Definition trace_half_two := FloatingBinding (FloatBits Binary16 16384).
Definition numerical_tail := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[6%nat;5%nat];half_dot_add_operands:=[7%nat;0%nat]|}.
Definition cancellation_samples := [(0,(trace_half_one,trace_half_one));
  (1,(trace_half_one,trace_half_negative_one))].
Definition cancellation_terms := [2^48;-(2^48)].

Example zero_seed_units : trace_product_units trace_zero=Some 0.
Proof. vm_compute;reflexivity. Qed.

Example negative_zero_seed_units : trace_product_units trace_negative_zero=Some 0.
Proof. vm_compute;reflexivity. Qed.

Example cancellation_source_terms : half_dot_terms trace_half_units cancellation_samples=Some cancellation_terms.
Proof. vm_compute;reflexivity. Qed.

Example cancellation_source_ideal : half_dot_term_sum cancellation_terms=0.
Proof. vm_compute;reflexivity. Qed.

Example cancellation_source_norm : half_dot_term_norm cancellation_terms=2^49.
Proof. vm_compute;reflexivity. Qed.

Example source_operand_products : half_dot_terms trace_half_units
  [(7,(trace_half_two,trace_half_negative_one))]=Some [-(2^49)].
Proof. vm_compute;reflexivity. Qed.

Example source_step_positive : half_dot_scalar_trace Index64 numerical_tail
  trace_half_one trace_half_one trace_zero trace_one.
Proof.
  exists trace_one,trace_one,trace_one,[trace_one;trace_one],[trace_one;trace_zero].
  split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  vm_compute;reflexivity.
Qed.

Example source_step_cancellation : half_dot_scalar_trace Index64 numerical_tail
  trace_half_one trace_half_negative_one trace_one trace_zero.
Proof.
  exists trace_one,trace_negative_one,trace_negative_one,
    [trace_negative_one;trace_one],[trace_negative_one;trace_one].
  split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  split;[vm_compute;reflexivity|].
  split;[unfold half_dot_binding_pair;right;split;reflexivity|].
  vm_compute;reflexivity.
Qed.

Example actual_cancellation_source_trace : half_dot_fold_trace Index64 numerical_tail
  trace_zero cancellation_samples trace_zero.
Proof.
  unfold cancellation_samples.
  econstructor;[exact source_step_positive|].
  econstructor;[exact source_step_cancellation|constructor].
Qed.

Example complete_source_numerical_consumer : forall guard,
  half_dot_scalar_numerical_law Index64 numerical_tail trace_half_units trace_product_units guard ->
  half_dot_prefix_headroom guard 2 (2^49) ->
  exists final,trace_product_units trace_zero=Some final /\
    rounded_accumulation 16777216 0 (2^49) 2 0 final /\
    Z.abs final<=accumulation_error_budget 2 16777216 0 (2^49).
Proof.
  intros guard Law Headroom.
  destruct (half_dot_fold_numerical_trace Index64 numerical_tail trace_half_units trace_product_units
    guard trace_zero cancellation_samples trace_zero cancellation_terms
    actual_cancellation_source_trace Law cancellation_source_terms zero_seed_units Headroom)
    as [final [Final [_ [Rounded Error]]]].
  rewrite cancellation_source_norm,cancellation_source_ideal in Rounded,Error.
  cbn [cancellation_samples length] in Rounded,Error.
  exists final;repeat split;try assumption;rewrite Z.sub_0_r in Error;exact Error.
Qed.

Example prefix_continuation_consumer : forall guard,
  half_dot_scalar_numerical_law Index64 numerical_tail trace_half_units trace_product_units guard ->
  half_dot_prefix_headroom guard 2 (2^49) ->
  rounded_accumulation 16777216 0 (2^49) 1 (2^48) (2^48) ->
  exists final,trace_product_units trace_zero=Some final /\
    rounded_accumulation 16777216 0 (2^49) 2 0 final.
Proof.
  intros guard Law Headroom Prefix.
  assert (Suffix:half_dot_fold_trace Index64 numerical_tail trace_one
    [(1,(trace_half_one,trace_half_negative_one))] trace_zero).
  { econstructor;[exact source_step_cancellation|constructor]. }
  destruct (half_dot_fold_numerical_prefix Index64 numerical_tail trace_half_units trace_product_units
    guard trace_one _ trace_zero Suffix Law [-(2^48)] 2 (2^49) 1 (2^48) (2^48)
    ltac:(vm_compute;reflexivity) ltac:(cbn;lia) ltac:(vm_compute;congruence)
    Headroom ltac:(vm_compute;reflexivity) Prefix) as [final [Final Rounded]].
  cbn [length half_dot_term_sum] in Rounded.
  replace (2^48+(-(2^48)+0)) with 0 in Rounded by ring.
  exists final;auto.
Qed.

Example empty_terms_decoded : half_dot_terms trace_half_units []=Some [].
Proof. reflexivity. Qed.

Example empty_reduction_preserves_signed_zero : forall result,
  half_dot_fold_trace Index64 numerical_tail trace_negative_zero [] result -> result=trace_negative_zero.
Proof. apply half_dot_fold_empty_preserves_seed. Qed.

Example empty_numerical_trace_consumer : forall guard,
  half_dot_scalar_numerical_law Index64 numerical_tail trace_half_units trace_product_units guard ->
  exists final,trace_product_units trace_negative_zero=Some final /\
    rounded_accumulation 16777216 0 0 0 0 final /\ Z.abs final<=0.
Proof.
  intros guard Law.
  destruct (half_dot_fold_numerical_trace Index64 numerical_tail trace_half_units trace_product_units
    guard trace_negative_zero [] trace_negative_zero [] (HalfDotFoldEnd Index64 numerical_tail trace_negative_zero)
    Law eq_refl negative_zero_seed_units
    ltac:(unfold half_dot_prefix_headroom;intros count ideal actual term Count;
      exfalso;exact (Nat.nlt_0_r count Count))) as [final [Final [_ [Rounded Error]]]].
  exists final;repeat split;try assumption;cbn in Error;rewrite Z.sub_0_r in Error;exact Error.
Qed.

Example infinite_left_rejected : half_dot_terms trace_half_units
  [(0,(FloatingBinding (FloatBits Binary16 31744),trace_half_one))]=None.
Proof. vm_compute;reflexivity. Qed.

Example nan_right_rejected : half_dot_terms trace_half_units
  [(0,(trace_half_one,FloatingBinding (FloatBits Binary16 32256)))]=None.
Proof. vm_compute;reflexivity. Qed.

Example nonfinite_suffix_rejected : half_dot_terms trace_half_units
  [(0,(trace_half_one,trace_half_one));
    (1,(trace_half_one,FloatingBinding (FloatBits Binary16 64512)))]=None.
Proof. vm_compute;reflexivity. Qed.

Example poison_operand_rejected : half_dot_terms trace_half_units
  [(0,(FloatingBinding (FloatPoison Binary16),trace_half_one))]=None.
Proof. vm_compute;reflexivity. Qed.

Example wrong_operand_format_rejected : half_dot_terms trace_half_units [(0,(trace_one,trace_half_one))]=None.
Proof. vm_compute;reflexivity. Qed.
