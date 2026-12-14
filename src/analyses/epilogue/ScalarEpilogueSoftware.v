(** The per-operation numerical contract of the declared software words of a
    scalar epilogue (ScalarEpilogue.v).

    A declared software unary word ([FloatSoftwareUnary]) is a fixed graph of
    strict FP32 operations that the IR evaluates exactly
    ([floating_software_compute]); [ep_word] is therefore still a function of
    the epilogue's inputs, and a stage relation stated over [ep_word] keeps its
    shape. Its distance to the real function it approximates is the declared
    scalar contract of its profile ([declared_software_scalar_contract],
    spec/problem/SoftwareArithmeticContract.v), proved for every finite operand
    in spec/numerics/FloatingSoftwareContract.v
    ([declared_software_scalar_contract_sound]): no premise.

    [ep_run_software_contract]: along the run of an epilogue, every software
    word's result is within its declared contract of the real function of the
    operand word it actually reads. Carrying these per-operation envelopes
    through a particular chain (with the chain's own Lipschitz and rounding
    terms) is the problem's chain policy, e.g.
    bench/problems/kernelbench_l2_activation_conv/ChainPolicy.v (l2ac4_original)
    for the double mish of L2 #4. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps FloatingSoftware.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingSoftwareContract.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
Import ListNotations.

(** The operand of a software word is a finite FP32 word. *)
Definition ep_software_operand (env:runtime_environment) a raw :=
  (exists format,env a=Some (FloatingBinding (FloatBits format raw))) /\
  floating_raw_valid Binary32 raw /\ reference_finite Binary32 (reference_from_bits Binary32 raw)=true.

(** One software step: its result is bound at its identity and meets the declared contract. *)
Theorem ep_step_software_contract : forall hw load output env next id algorithm a raw,
  ep_software_operand env a raw ->
  ep_step hw load output env (FloatingInstruction id (FloatSoftwareUnary algorithm) [a])=Some next ->
  exists result,next id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    software_scalar_contract_bound (declared_software_scalar_contract algorithm) raw result.
Proof.
  intros hw load output env next id algorithm a raw [[format Bound] [Valid Finite]] Step.
  cbn [ep_step lookup_bindings] in Step;rewrite Bound in Step;
    cbn [bind_execution ep_eval floating_operation_hardware eval_floating_payload] in Step.
  destruct (floating_software_compute algorithm raw) as [result|] eqn:Computed;cbn [floating_raw_outcome] in Step;
    [|discriminate].
  injection Step as <-.
  exists result;split.
  - unfold ep_update;rewrite Nat.eqb_refl;reflexivity.
  - exact (declared_software_scalar_contract_sound _ _ _ Valid Finite Computed).
Qed.

(** Along a run: at every software word of the epilogue, the binding the run reaches before it, and its result. *)
Theorem ep_run_software_contract : forall hw load output pre post env final id algorithm a raw,
  ep_run hw load output env (pre++FloatingInstruction id (FloatSoftwareUnary algorithm) [a]::post)=Some final ->
  forall before,ep_run hw load output env pre=Some before -> ep_software_operand before a raw ->
  exists after result,
    ep_step hw load output before (FloatingInstruction id (FloatSoftwareUnary algorithm) [a])=Some after /\
    after id=Some (FloatingBinding (FloatBits Binary32 result)) /\
    ep_run hw load output after post=Some final /\
    software_scalar_contract_bound (declared_software_scalar_contract algorithm) raw result.
Proof.
  intros hw load output pre;induction pre as [|instruction rest IH];intros post env final id algorithm a raw Run before Before Operand.
  - cbn [app ep_run] in Run,Before;injection Before as <-.
    destruct (ep_step hw load output env _) as [after|] eqn:Step;[|discriminate].
    destruct (ep_step_software_contract _ _ _ _ _ _ _ _ _ Operand Step) as [result [At Contract]].
    exists after,result;repeat split;assumption.
  - cbn [app ep_run] in Run,Before.
    destruct (ep_step hw load output env instruction) as [middle|];[|discriminate].
    exact (IH post middle final id algorithm a raw Run before Before Operand).
Qed.
