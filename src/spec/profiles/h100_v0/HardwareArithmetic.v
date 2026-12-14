(** * H100 FP32 approximate-instruction premise [h100-fp32-approx-instructions/v1] (#577).
    [h100_fp32_approx_instructions_conformance] names the H100 instance of the
    profile-parametric premise [fp32_approx_instructions_conformance]
    (spec/target/HardwareArithmetic.v): the non-[.ftz] [ex2.approx.f32],
    [rcp.approx.f32] and [lg2.approx.f32] instructions of sm_90a compute a model
    [hw] whose results lie in the documented permitted sets of
    spec/ir/FloatingHardware.v. PTX ISA 8.0 documents the same maximum errors
    for these instructions on every target, and the permitted sets already
    round each documented bound up (the [2^-22.5] of [ex2] to
    [11863284 / 2^46], the [2^-22.6] of [lg2] to [11459177 / 2^46]); that
    rounding is the only margin, because the sets are not profile parameters.

    Validated on H100 (#588; docs/TRUST_BOUNDARY.md,
    docs/validation/h100_device_premises/README.md): exhaustive sweeps of
    2^32 inputs per instruction with 0 violations and bitwise determinism
    across runs and SMs. It is a definition, not an axiom: theorems that use
    it take it as a hypothesis. *)
From Stdlib Require Import ZArith.ZArith Strings.String.
From Kcert.Spec.target Require Import HardwareArithmetic.

Definition h100_fp32_hardware_profile_name := "h100-fp32-approx-instructions/v1"%string.
Definition h100_fp32_approx_instructions_conformance hw (ex2 rcp lg2:Z->Z->Prop) : Prop :=
  fp32_approx_instructions_conformance hw ex2 rcp lg2.
