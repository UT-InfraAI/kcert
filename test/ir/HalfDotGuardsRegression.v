(** Executable guards cover finite boundaries and reject unsafe fast paths. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions
  FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits
  FloatingGrid FloatingOutput HalfDotGuards.
Open Scope Z_scope.

Example half_guard_maximum_units : product_grid_maximum Binary16=65504*2^48.
Proof. vm_compute;reflexivity. Qed.
Example float_guard_maximum_units : product_grid_maximum Binary32=(2^24-1)*2^152.
Proof. vm_compute;reflexivity. Qed.

Example half_guard_zero : product_grid_guardb Binary16 0=true.
Proof. vm_compute;reflexivity. Qed.
Example half_guard_positive_maximum : product_grid_guardb Binary16 (65504*2^48)=true.
Proof. vm_compute;reflexivity. Qed.
Example half_guard_negative_maximum : product_grid_guardb Binary16 (-(65504*2^48))=true.
Proof. vm_compute;reflexivity. Qed.
Example half_guard_above_maximum : product_grid_guardb Binary16 (65504*2^48+1)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_guard_below_negative_maximum : product_grid_guardb Binary16 (-(65504*2^48)-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example float_guard_positive_maximum : product_grid_guardb Binary32 ((2^24-1)*2^152)=true.
Proof. vm_compute;reflexivity. Qed.
Example float_guard_negative_maximum : product_grid_guardb Binary32 (-((2^24-1)*2^152))=true.
Proof. vm_compute;reflexivity. Qed.
Example float_guard_above_maximum : product_grid_guardb Binary32 ((2^24-1)*2^152+1)=false.
Proof. vm_compute;reflexivity. Qed.

Example output_underflow_headroom_is_derived :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 855638016))=true.
Proof.
  apply (half_output_guard_headroom Binary32 855638016 8388608);
    vm_compute;reflexivity.
Qed.
Example output_maximum_headroom_is_derived :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 1199562752))=true.
Proof.
  apply (half_output_guard_headroom Binary32 1199562752 (65504*2^48));
    vm_compute;reflexivity.
Qed.
Example output_negative_maximum_headroom_is_derived :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 3347046400))=true.
Proof.
  apply (half_output_guard_headroom Binary32 3347046400 (-(65504*2^48)));
    vm_compute;reflexivity.
Qed.
Example output_overflow_tie_rejected :
  product_grid_guardb Binary16 (65520*2^48)=false /\
  floating_compute_format Binary32 Binary16 NearestEven 1199566848=Some 31744.
Proof. vm_compute;split;reflexivity. Qed.
Example output_negative_overflow_tie_rejected :
  product_grid_guardb Binary16 (-(65520*2^48))=false /\
  floating_compute_format Binary32 Binary16 NearestEven 3347050496=Some 64512.
Proof. vm_compute;split;reflexivity. Qed.
Example output_conservative_guard_rejects_some_finite_rounds :
  product_grid_guardb Binary16 (65505*2^48)=false /\
  floating_compute_format Binary32 Binary16 NearestEven 1199563008=Some 31743.
Proof. vm_compute;split;reflexivity. Qed.

Example add_cancellation_headroom_is_derived :
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 662700032)+
      reference_real Binary32 (reference_from_bits Binary32 2810183680))%R=true.
Proof.
  apply (add_product_guard_headroom 662700032 2810183680 1 (-1));
    vm_compute;reflexivity.
Qed.
Example add_maximum_cancellation_headroom_is_derived :
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 2139095039)+
      reference_real Binary32 (reference_from_bits Binary32 4286578687))%R=true.
Proof.
  apply (add_product_guard_headroom 2139095039 4286578687
    ((2^24-1)*2^152) (-((2^24-1)*2^152)));vm_compute;reflexivity.
Qed.
Example add_maximum_overflow_rejected :
  product_grid_guardb Binary32 (2*((2^24-1)*2^152))=false /\
  floating_compute_binary Binary32 NearestEven ComputeAdd 2139095039 2139095039=Some 2139095040.
Proof. vm_compute;split;reflexivity. Qed.

Example guarded_add_constructs_actual_result_grid :
  exists next,floating_product_units Binary32 0=Some next /\
    16777216*Z.abs(next-(1+(-1)))<=Z.abs(1+(-1)).
Proof.
  apply (compute_add_product_grid 662700032 2810183680 0 1 (-1)).
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - exact add_cancellation_headroom_is_derived.
  - vm_compute;reflexivity.
Qed.
Example guarded_output_constructs_underflow_result :
  exists units,floating_finite_units Binary16 0=Some units /\
    2048*Z.abs(16777216*units-8388608)<=Z.abs 8388608+2048*8388608.
Proof.
  apply (compute_half_output_product_error Binary32 855638016 0 8388608).
  - vm_compute;reflexivity.
  - exact output_underflow_headroom_is_derived.
  - vm_compute;reflexivity.
Qed.

Example modeled_half_fma_underflow_headroom_is_derived :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 1)*
      reference_real Binary16 (reference_from_bits Binary16 14336)+
      reference_real Binary16 (reference_from_bits Binary16 0))%R=true.
Proof.
  apply (half_fma_guard_headroom 1 14336 0 1 8388608 0);
    vm_compute;reflexivity.
Qed.

Example negative_norm_rejected : dot_trace_guardb Binary32 DotFP32 2 (-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_trace_maximum_accepted :
  dot_trace_guardb Binary16 DotFP16 0 (65504*2^48)=true.
Proof. vm_compute;reflexivity. Qed.
Example rounded_trace_maximum_rejected :
  dot_trace_guardb Binary16 DotFP16 1 (65504*2^48)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_profile_small_trace_accepted : dot_trace_guardb Binary16 DotFP16 256 (2^48)=true.
Proof. vm_compute;reflexivity. Qed.
Example float_profile_small_trace_accepted : dot_trace_guardb Binary32 DotFP32 256 (2^48)=true.
Proof. vm_compute;reflexivity. Qed.
Example cancellation_large_norm_requires_fallback :
  dot_trace_guardb Binary16 DotFP16 256 (65536*2^48)=false.
Proof. vm_compute;reflexivity. Qed.
Example float_profile_prefix_error_budget : dot_accumulation_budget DotFP32 2 (2^48)=2^25+1.
Proof. vm_compute;reflexivity. Qed.
Example guarded_prefix_includes_previous_error :
  product_grid_guardb Binary32 ((2^48+1)+(-(2^48)))=true.
Proof.
  apply (dot_trace_guard_step Binary32 DotFP32 2 (2^48) 1 (2^48) (2^48+1) (-(2^48))).
  all:vm_compute;try lia;congruence.
Qed.
