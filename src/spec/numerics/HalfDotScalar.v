(** * Scalar execution laws for finite half-input dot products.
    The decoders inspect the actual returned runtime bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Reals.Reals.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingOps FloatingCompute FloatingConversions FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits
  FloatingGrid HalfProducts FloatingOutput.
Import ListNotations.
Open Scope Z_scope.

Definition half_binding_units (binding : runtime_binding) : option Z :=
  match binding with
  | FloatingBinding (FloatBits Binary16 raw) => floating_finite_units Binary16 raw
  | _ => None
  end.

Definition float_binding_product_units (binding : runtime_binding) : option Z :=
  match binding with
  | FloatingBinding (FloatBits Binary32 raw) => floating_product_units Binary32 raw
  | _ => None
  end.

Definition numerical_binding_real (binding : runtime_binding) : R :=
  match binding with
  | FloatingBinding (FloatBits format raw) => reference_real format (reference_from_bits format raw)
  | _ => 0%R
  end.

Definition binding_pair (args : list runtime_binding) (left right : runtime_binding) : Prop :=
  args=[left;right] \/ args=[right;left].

Lemma half_binding_units_invert : forall binding units,
  half_binding_units binding=Some units ->
  exists raw, binding=FloatingBinding (FloatBits Binary16 raw) /\
    floating_finite_units Binary16 raw=Some units.
Proof.
  intros [integer|descriptor|[format raw|format]|format descriptor] units E;
    try discriminate; destruct format; try discriminate.
  exists raw; auto.
Qed.

Lemma float_binding_product_units_invert : forall binding units,
  float_binding_product_units binding=Some units ->
  exists raw, binding=FloatingBinding (FloatBits Binary32 raw) /\
    floating_product_units Binary32 raw=Some units.
Proof.
  intros [integer|descriptor|[format raw|format]|format descriptor] units E;
    try discriminate; destruct format; try discriminate.
  exists raw; auto.
Qed.

Lemma half_binding_units_poison : forall format,
  half_binding_units (FloatingBinding (FloatPoison format))=None.
Proof. reflexivity. Qed.

Lemma float_binding_product_units_poison : forall format,
  float_binding_product_units (FloatingBinding (FloatPoison format))=None.
Proof. reflexivity. Qed.

Lemma eval_floating_payload_returned : forall iw operation args result,
  eval_floating iw operation args=Returned result ->
  eval_floating_payload iw operation args=Returned result.
Proof.
  intros iw operation args result E; unfold eval_floating in E.
  destruct (floating_operation_check operation && runtime_arguments_check iw _ args);
    [|discriminate].
  destruct (eval_floating_payload iw operation args) as [value|reason| |reason|reason] eqn:Payload;
    cbn [bind_execution] in E; try discriminate.
  destruct (runtime_binding_check iw _ value); [|discriminate].
  inversion E; subst; reflexivity.
Qed.

Lemma eval_float_extend_bits : forall iw raw result,
  eval_floating iw FloatExtend [FloatingBinding (FloatBits Binary16 raw)]=Returned result ->
  exists bits, result=FloatingBinding (FloatBits Binary32 bits) /\
    floating_compute_format Binary16 Binary32 NearestEven raw=Some bits.
Proof.
  intros iw raw result E; apply eval_floating_payload_returned in E.
  cbn [eval_floating_payload] in E; unfold floating_raw_outcome in E.
  rewrite (floating_compute_format_sat_false Binary16 Binary32) in E.
  destruct (floating_compute_format _ _ _ raw) as [bits|] eqn:Compute; [|discriminate].
  inversion E; subst; exists bits; auto.
Qed.

Lemma eval_float_binary_bits : forall iw format rounding operation left right result,
  eval_floating iw (FloatBinary format rounding operation)
    [FloatingBinding (FloatBits format left);FloatingBinding (FloatBits format right)]=Returned result ->
  exists bits, result=FloatingBinding (FloatBits format bits) /\
    floating_compute_binary format rounding operation left right=Some bits.
Proof.
  intros iw format rounding operation left right result E.
  apply eval_floating_payload_returned in E.
  cbn [eval_floating_payload] in E; unfold floating_raw_outcome in E.
  destruct (floating_compute_binary _ _ _ left right) as [bits|] eqn:Compute; [|discriminate].
  inversion E; subst; exists bits; auto.
Qed.

Lemma eval_float_truncate_bits : forall iw rounding raw result,
  eval_floating iw (FloatTruncate rounding) [FloatingBinding (FloatBits Binary32 raw)]=Returned result ->
  exists bits, result=FloatingBinding (FloatBits Binary16 bits) /\
    floating_compute_format Binary32 Binary16 rounding raw=Some bits.
Proof.
  intros iw rounding raw result E; apply eval_floating_payload_returned in E.
  cbn [eval_floating_payload] in E; unfold floating_raw_outcome in E.
  rewrite (floating_compute_format_sat_false Binary32 Binary16) in E.
  destruct (floating_compute_format _ _ _ raw) as [bits|] eqn:Compute; [|discriminate].
  inversion E; subst; exists bits; auto.
Qed.

Theorem eval_half_extend_units : forall iw input result units,
  half_binding_units input=Some units ->
  eval_floating iw FloatExtend [input]=Returned result ->
  float_binding_product_units result=Some (16777216*units).
Proof.
  intros iw input result units Units Extend.
  destruct (half_binding_units_invert _ _ Units) as [raw [-> RawUnits]].
  destruct (eval_float_extend_bits _ _ _ Extend) as [bits [-> Compute]].
  apply (compute_half_widen_units NearestEven raw bits units); assumption.
Qed.

Theorem eval_half_product_units : forall iw left right extended_left extended_right args result left_units right_units,
  half_binding_units left=Some left_units ->
  half_binding_units right=Some right_units ->
  eval_floating iw FloatExtend [left]=Returned extended_left ->
  eval_floating iw FloatExtend [right]=Returned extended_right ->
  binding_pair args extended_left extended_right ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) args=Returned result ->
  float_binding_product_units result=Some (left_units*right_units).
Proof.
  intros iw left right extended_left extended_right args result left_units right_units
    LeftUnits RightUnits ExtendLeft ExtendRight Pair Product.
  destruct (half_binding_units_invert _ _ LeftUnits) as [lraw [-> LUnits]].
  destruct (half_binding_units_invert _ _ RightUnits) as [rraw [-> RUnits]].
  destruct (eval_float_extend_bits _ _ _ ExtendLeft) as [lbits [-> LCompute]].
  destruct (eval_float_extend_bits _ _ _ ExtendRight) as [rbits [-> RCompute]].
  destruct Pair as [-> | ->].
  - destruct (eval_float_binary_bits _ _ _ _ _ _ _ Product) as [bits [-> Compute]].
    apply (compute_widened_half_product_units NearestEven lraw rraw lbits rbits bits left_units right_units);
      assumption.
  - destruct (eval_float_binary_bits _ _ _ _ _ _ _ Product) as [bits [-> Compute]].
    rewrite Z.mul_comm.
    apply (compute_widened_half_product_units NearestEven rraw lraw rbits lbits bits right_units left_units);
      assumption.
Qed.

Theorem eval_float_add_product_units : forall iw left right args result left_units right_units,
  float_binding_product_units left=Some left_units ->
  float_binding_product_units right=Some right_units ->
  binding_pair args left right ->
  reference_below_overflow Binary32 NearestEven
    (numerical_binding_real left+numerical_binding_real right)%R=true ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) args=Returned result ->
  exists next, float_binding_product_units result=Some next /\
    16777216*Z.abs(next-(left_units+right_units))<=Z.abs(left_units+right_units).
Proof.
  intros iw left right args result left_units right_units LeftUnits RightUnits Pair Head Add.
  destruct (float_binding_product_units_invert _ _ LeftUnits) as [lraw [-> LUnits]].
  destruct (float_binding_product_units_invert _ _ RightUnits) as [rraw [-> RUnits]].
  cbn [numerical_binding_real] in Head.
  destruct Pair as [-> | ->].
  - destruct (eval_float_binary_bits _ _ _ _ _ _ _ Add) as [bits [-> Compute]].
    exact (compute_add_product_grid _ _ _ _ _ LUnits RUnits Head Compute).
  - destruct (eval_float_binary_bits _ _ _ _ _ _ _ Add) as [bits [-> Compute]].
    assert (ReverseHead : reference_below_overflow Binary32 NearestEven
      (reference_real Binary32 (reference_from_bits Binary32 rraw)+
       reference_real Binary32 (reference_from_bits Binary32 lraw))%R=true).
    { rewrite Rplus_comm; exact Head. }
    destruct (compute_add_product_grid _ _ _ _ _ RUnits LUnits ReverseHead Compute)
      as [next [Next Error]].
    exists next; split; [exact Next|].
    rewrite Z.add_comm; exact Error.
Qed.

Theorem eval_float_truncate_product_error : forall iw input result units,
  float_binding_product_units input=Some units ->
  reference_below_overflow Binary16 NearestEven (numerical_binding_real input)=true ->
  eval_floating iw (FloatTruncate NearestEven) [input]=Returned result ->
  exists next, half_binding_units result=Some next /\
    2048*Z.abs(16777216*next-units)<=Z.abs units+2048*8388608.
Proof.
  intros iw input result units Units Head Truncate.
  destruct (float_binding_product_units_invert _ _ Units) as [raw [-> RawUnits]].
  destruct (eval_float_truncate_bits _ _ _ _ Truncate) as [bits [-> Compute]].
  exact (compute_half_output_product_error _ _ _ _ RawUnits Head Compute).
Qed.

Theorem eval_float_truncate_final_rounding : forall iw input result units ideal norm accumulated,
  float_binding_product_units input=Some units ->
  reference_below_overflow Binary16 NearestEven (numerical_binding_real input)=true ->
  eval_floating iw (FloatTruncate NearestEven) [input]=Returned result ->
  Z.abs ideal<=norm -> Z.abs(units-ideal)<=accumulated ->
  exists next, half_binding_units result=Some next /\
    Z.abs(16777216*next-ideal)<=final_rounding_budget 2048 8388608 norm accumulated.
Proof.
  intros iw input result units ideal norm accumulated Units Head Truncate Norm Error.
  destruct (float_binding_product_units_invert _ _ Units) as [raw [-> RawUnits]].
  destruct (eval_float_truncate_bits _ _ _ _ Truncate) as [bits [-> Compute]].
  exact (half_output_final_rounding _ _ _ _ _ _ _ RawUnits Head Compute Norm Error).
Qed.

Theorem eval_float32_zero_seed : forall iw result,
  eval_floating iw (FloatConstant Binary32 0) []=Returned result ->
  float_binding_product_units result=Some 0.
Proof.
  intros iw result E; apply eval_floating_payload_returned in E.
  inversion E; subst; vm_compute; reflexivity.
Qed.

Lemma float_binding_negative_zero :
  float_binding_product_units (FloatingBinding (FloatBits Binary32 2147483648))=Some 0.
Proof. vm_compute; reflexivity. Qed.
