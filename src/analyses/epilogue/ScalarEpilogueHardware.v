(** The per-operation numerical contract of the declared hardware words of a
    scalar epilogue (ScalarEpilogue.v): hardware exp, division, tanh and rsqrt.

    The source evaluates a hardware word with the hardware model of its memory
    configuration ([ep_eval], ScalarEpilogueWord.v), so [ep_word] is a function
    of the epilogue's inputs and of that model, and the row-run epilogue stage
    relation keeps its statement (the model is the configuration's). What the
    hardware words add is only in the numerical statements below: under the
    hypothesis [fp32_hardware_documented hw] (spec/target/HardwareArithmetic.v,
    the PTX ISA 8.3 documented result sets of [ex2.approx.f32] and
    [rcp.approx.f32]) each hardware word meets its declared contract
    ([declared_hardware_scalar_contract], [declared_hardware_binary_contract],
    spec/problem/HardwareArithmeticContract.v; proved sound from the documented
    sets in spec/target/HardwareArithmeticBound.v). The Hopper unary words
    instead use the named target-specific model premise.

    [ep_run_hardware_contract]: along the run of an epilogue, every hardware
    word's result meets its declared contract at the operand words it reads.
    Carrying these envelopes through a chain is the problem's chain policy
    (the rational mish of [l47_mish_local],
    bench/problems/kernelbench_l2_3d_activations/HardwarePolicy.v, and
    bench/problems/kernelbench_l2_activation_conv/HardwarePolicy.v for the
    double mish of L2 #4). *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps FloatingHardware.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract HardwareArithmeticContract.
From Kcert.Spec.target Require Import HardwareArithmetic HardwareArithmeticBound.
From Kcert.Spec.profiles.h100_v0 Require Import ScalarEpilogueArithmetic.
From Kcert.Spec.numerics Require Import FloatingHardwareBound FloatingSoftwareContract.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
Import ListNotations.

(** A hardware word's operand: a valid FP32 word bound in the environment. *)
Definition ep_hardware_operand (env:runtime_environment) a raw :=
  (exists format,env a=Some (FloatingBinding (FloatBits format raw))) /\ floating_raw_valid Binary32 raw.

Theorem ep_step_hardware_exp_contract : forall hw,fp32_hardware_documented hw ->
  forall load output env next id a raw,
  ep_hardware_operand env a raw ->
  ep_step hw load output env (FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a])=Some next ->
  exists result,next id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    hardware_scalar_contract_bound (declared_hardware_scalar_contract HardwareFP32ExpV1) raw result.
Proof.
  intros hw Documented load output env next id a raw [[format Bound] Valid] Step.
  cbn [ep_step lookup_bindings] in Step;rewrite Bound in Step;
    cbn [bind_execution ep_eval floating_operation_hardware eval_floating_hardware_payload] in Step.
  destruct (floating_hardware_compute hw HardwareFP32ExpV1 raw) as [result|] eqn:Computed;
    cbn [floating_raw_outcome] in Step;[|discriminate].
  injection Step as <-.
  exists result;split.
  - unfold ep_update;rewrite Nat.eqb_refl;reflexivity.
  - exact (declared_hardware_scalar_contract_computed hw Documented raw result Valid Computed).
Qed.

Theorem ep_step_hardware_div_contract : forall hw,fp32_hardware_documented hw ->
  forall load output env next id a b first second,
  ep_hardware_operand env a first -> ep_hardware_operand env b second ->
  ep_step hw load output env (FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a;b])=Some next ->
  exists result,next id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    software_binary_contract_bound (declared_hardware_binary_contract HardwareFP32DivV1) first second result.
Proof.
  intros hw Documented load output env next id a b first second [[fa A] VA] [[fb B] VB] Step.
  cbn [ep_step lookup_bindings] in Step;rewrite A,B in Step;
    cbn [bind_execution ep_eval floating_operation_hardware eval_floating_hardware_payload] in Step.
  destruct (floating_hardware_binary_compute hw HardwareFP32DivV1 first second) as [result|] eqn:Computed;
    cbn [floating_raw_outcome] in Step;[|discriminate].
  injection Step as <-.
  exists result;split.
  - unfold ep_update;rewrite Nat.eqb_refl;reflexivity.
  - exact (declared_hardware_binary_contract_computed hw Documented _ _ _ _ VA VB Computed).
Qed.

Theorem ep_step_hopper_unary_contract : forall hw instruction,
  h100_scalar_epilogue_unary_documented hw instruction ->
  forall load output env next id a raw,
  ep_hardware_operand env a raw ->
  ep_step hw load output env
    (FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary instruction)) [a])=Some next ->
  exists result,next id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    h100_scalar_epilogue_unary_permitted instruction raw result.
Proof.
  intros hw instruction Documented load output env next id a raw [[format Bound] Valid] Step.
  cbn [ep_step lookup_bindings] in Step;rewrite Bound in Step;
    cbn [bind_execution ep_eval floating_operation_hardware eval_floating_hardware_payload
      floating_hardware_compute] in Step.
  destruct (fp32_hopper_unary_compute hw instruction raw) as [result|] eqn:Computed;
    cbn [floating_raw_outcome] in Step;[|discriminate].
  injection Step as <-.
  exists result;split.
  - unfold ep_update;rewrite Nat.eqb_refl;reflexivity.
  - exact (Documented raw result Valid Computed).
Qed.

Lemma ep_run_app : forall hw load output env pre post,
  ep_run hw load output env (pre++post)=
    match ep_run hw load output env pre with
    | Some before=>ep_run hw load output before post
    | None=>None end.
Proof.
  intros hw load output env pre;revert env.
  induction pre as [|instruction rest IH];intros env post;cbn [app ep_run];[reflexivity|].
  destruct (ep_step hw load output env instruction);[apply IH|reflexivity].
Qed.

Theorem ep_run_hopper_unary_contract : forall hw instruction,
  h100_scalar_epilogue_unary_documented hw instruction ->
  forall load output pre post env final id a raw before,
  ep_run hw load output env
    (pre++FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary instruction)) [a]::post)=Some final ->
  ep_run hw load output env pre=Some before -> ep_hardware_operand before a raw ->
  exists after result,
    ep_step hw load output before
      (FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary instruction)) [a])=Some after /\
    after id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    ep_run hw load output after post=Some final /\
    h100_scalar_epilogue_unary_permitted instruction raw result.
Proof.
  intros hw instruction Documented load output pre post env final id a raw before Run Before Operand.
  rewrite ep_run_app,Before in Run;cbn [ep_run] in Run.
  destruct (ep_step hw load output before _) as [after|] eqn:Step;[|discriminate].
  destruct (ep_step_hopper_unary_contract hw instruction Documented _ _ _ _ _ _ _ Operand Step)
    as [result [At Contract]].
  exists after,result;repeat split;assumption.
Qed.

(** Along a run: at a hardware exponential of the epilogue, from the binding the run reaches before it. *)
Theorem ep_run_hardware_contract : forall hw,fp32_hardware_documented hw ->
  forall load output pre post env final id a raw,
  ep_run hw load output env (pre++FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a]::post)=Some final ->
  forall before,ep_run hw load output env pre=Some before -> ep_hardware_operand before a raw ->
  exists after result,
    ep_step hw load output before (FloatingInstruction id (FloatHardwareUnary HardwareFP32ExpV1) [a])=Some after /\
    after id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    ep_run hw load output after post=Some final /\
    hardware_scalar_contract_bound (declared_hardware_scalar_contract HardwareFP32ExpV1) raw result.
Proof.
  intros hw Documented load output pre post env final id a raw Run before Before Operand.
  rewrite ep_run_app,Before in Run;cbn [ep_run] in Run.
  destruct (ep_step hw load output before _) as [after|] eqn:Step;[|discriminate].
  destruct (ep_step_hardware_exp_contract hw Documented _ _ _ _ _ _ _ Operand Step) as [result [At Contract]].
  exists after,result;repeat split;assumption.
Qed.

Theorem ep_run_hardware_div_contract : forall hw,fp32_hardware_documented hw ->
  forall load output pre post env final id a b first second before,
  ep_run hw load output env (pre++FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a;b]::post)=Some final ->
  ep_run hw load output env pre=Some before ->
  ep_hardware_operand before a first -> ep_hardware_operand before b second ->
  exists after result,
    ep_step hw load output before (FloatingInstruction id (FloatHardwareBinary HardwareFP32DivV1) [a;b])=Some after /\
    after id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    ep_run hw load output after post=Some final /\
    software_binary_contract_bound (declared_hardware_binary_contract HardwareFP32DivV1) first second result.
Proof.
  intros hw Documented load output pre post env final id a b first second before Run Before First Second.
  rewrite ep_run_app,Before in Run;cbn [ep_run] in Run.
  destruct (ep_step hw load output before _) as [after|] eqn:Step;[|discriminate].
  destruct (ep_step_hardware_div_contract hw Documented _ _ _ _ _ _ _ _ _ First Second Step) as [result [At Contract]].
  exists after,result;repeat split;assumption.
Qed.
