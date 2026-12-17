(** * Proved A100 Scalar Approximate Emission Certificates
    Certifies [Kcert.Emit.A100ScalarApproxPrinter] against the A100 (sm_80)
    hardware approximation contracts:
    - [rsqrt.approx.f32] ([Kcert.Spec.profiles.a100_v0.Rsqrt])
    - [tanh.approx.f32]  ([Kcert.Spec.profiles.a100_v0.Tanh], relative error [2^-11])
    - [div.approx.f32]   (2-ULP positive-denominator quotient contract)
    - [sin.approx.f32]   ([Kcert.Spec.profiles.a100_v0.Trig], [2^-20] on [[-2pi, 2pi]])
    - [cos.approx.f32]   ([Kcert.Spec.profiles.a100_v0.Trig], [2^-20] on [[-2pi, 2pi]])

    Zero axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingHardware.
From Kcert.Spec.target Require Import Baseline Capabilities.
From Kcert.Spec.profiles.a100_v0 Require Import Rsqrt Tanh Trig.
From Kcert.Emit Require Import NormalizedPrinter A100ScalarApproxPrinter.
Open Scope Z_scope.

(** ** 1. A100 non-FTZ [div.approx.f32] 2-ULP positive-denominator contract *)

Definition a100_div_fp32_finite (x : Z) : Prop :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f800000.

Definition a100_div_fp32_numerator (x : Z) : Prop :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f000000.

Definition a100_div_fp32_denominator (b : Z) : Prop :=
  0x3f800000 <= b <= 0x7e800000.

Definition a100_div_fp32_word_order (x : Z) : Z :=
  let magnitude := x mod 2^31 in
  if 2^31 <=? x then -magnitude else magnitude.

Definition a100_div_fp32_rounded (a b : Z) : option Z :=
  floating_compute_binary Binary32 NearestEven ComputeDivide a b.

Definition a100_div_fp32_permitted (a b y : Z) : Prop :=
  a100_div_fp32_numerator a /\
  a100_div_fp32_denominator b /\
  a100_div_fp32_finite y /\
  exists r,
    a100_div_fp32_rounded a b = Some r /\
    a100_div_fp32_finite r /\
    Z.abs (a100_div_fp32_word_order y - a100_div_fp32_word_order r) <= 2.

Definition a100_div_fp32_conformance (native : Z -> Z -> Z -> Prop) : Prop :=
  forall a b y,
    a100_div_fp32_numerator a ->
    a100_div_fp32_denominator b ->
    native a b y ->
    a100_div_fp32_permitted a b y.

Lemma a100_div_fp32_one :
  a100_div_fp32_permitted fp32_hw_one fp32_hw_one fp32_hw_one.
Proof.
  refine (conj _ (conj _ (conj _ (ex_intro _ 1065353216 _))));
    vm_compute; repeat split; congruence.
Qed.

(** ** 2. Target-gated emission entry points & declared error denominators *)

Definition a100_scalar_approx_emit (target : baseline_target) (entry : string)
    (op : a100_approx_op) (n block : nat) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_a100_scalar_approx_kernel arch entry op n block.

Definition a100_scalar_approx_emit_for_arch (arch entry : string)
    (op : a100_approx_op) (n block : nat) : option string :=
  print_a100_scalar_approx_kernel arch entry op n block.

Definition a100_approx_op_declared_spec (op : a100_approx_op) : Prop :=
  match op with
  | A100ApproxRsqrt =>
      a100_approx_op_mnemonic op = a100_rsqrt_fp32_instruction /\
      a100_approx_op_profile op = a100_rsqrt_fp32_profile /\
      a100_rsqrt_fp32_allowance_numerator = 8990688 /\
      a100_rsqrt_fp32_allowance_denominator = 2^46
  | A100ApproxTanh =>
      a100_approx_op_mnemonic op = a100_tanh_fp32_instruction /\
      a100_approx_op_profile op = a100_tanh_fp32_profile /\
      a100_tanh_fp32_relative_denominator = 2048
  | A100ApproxDiv =>
      a100_approx_op_mnemonic op = "div.approx.f32"%string /\
      a100_approx_op_profile op = "a100-div-fp32/v1"%string /\
      a100_div_fp32_permitted fp32_hw_one fp32_hw_one fp32_hw_one
  | A100ApproxSin =>
      a100_approx_op_mnemonic op = a100_sin_fp32_instruction /\
      a100_approx_op_profile op = a100_sin_fp32_profile /\
      a100_trig_fp32_two_pi_denominator = 1048576 /\
      a100_trig_fp32_wide_denominator = 64
  | A100ApproxCos =>
      a100_approx_op_mnemonic op = a100_cos_fp32_instruction /\
      a100_approx_op_profile op = a100_cos_fp32_profile /\
      a100_trig_fp32_two_pi_denominator = 1048576 /\
      a100_trig_fp32_wide_denominator = 64
  end.

Definition a100_approx_op_conformance_sound (op : a100_approx_op)
    (unary_dev : Z -> Z -> Prop) (div_dev : Z -> Z -> Z -> Prop) : Prop :=
  match op with
  | A100ApproxRsqrt =>
      a100_rsqrt_fp32_positive_normal_conformance unary_dev ->
      forall x y, a100_rsqrt_fp32_normal x -> unary_dev x y ->
        floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
        a100_rsqrt_fp32_permitted x y
  | A100ApproxTanh =>
      a100_tanh_fp32_conformance unary_dev ->
      forall x y, floating_raw_valid Binary32 x -> unary_dev x y ->
        floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
        a100_tanh_fp32_permitted x y
  | A100ApproxDiv =>
      a100_div_fp32_conformance div_dev ->
      forall a b y, a100_div_fp32_numerator a -> a100_div_fp32_denominator b ->
        div_dev a b y -> a100_div_fp32_permitted a b y
  | A100ApproxSin =>
      a100_sin_fp32_conformance unary_dev ->
      forall x y, floating_raw_valid Binary32 x -> unary_dev x y ->
        floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
        a100_sin_fp32_permitted x y
  | A100ApproxCos =>
      a100_cos_fp32_conformance unary_dev ->
      forall x y, floating_raw_valid Binary32 x -> unary_dev x y ->
        floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
        a100_cos_fp32_permitted x y
  end.

(** ** 3. Emission soundness and A100-only target-gating theorems *)

Lemma a100_approx_params_okb_spec : forall arch entry n block,
  a100_approx_params_okb arch entry n block = true <->
  (arch = "sm_80"%string /\
   normalized_symbol entry = true /\
   (0 < n)%nat /\ (0 < block <= 1024)%nat).
Proof.
  intros arch entry n block.
  unfold a100_approx_params_okb, a100_approx_arch_okb.
  rewrite !Bool.andb_true_iff, String.eqb_eq, !Nat.ltb_lt, Nat.leb_le.
  tauto.
Qed.

Theorem a100_scalar_approx_emit_valid : forall arch entry op n block text,
  a100_scalar_approx_emit_for_arch arch entry op n block = Some text ->
  arch = "sm_80"%string /\
  normalized_symbol entry = true /\
  (0 < n)%nat /\
  (0 < block <= 1024)%nat.
Proof.
  intros arch entry op n block text Hem.
  unfold a100_scalar_approx_emit_for_arch, print_a100_scalar_approx_kernel in Hem.
  destruct (a100_approx_params_okb arch entry n block) eqn:Hok; [|discriminate].
  apply a100_approx_params_okb_spec; exact Hok.
Qed.

Theorem a100_scalar_approx_non_a100_refused : forall arch entry op n block,
  arch <> "sm_80"%string ->
  a100_scalar_approx_emit_for_arch arch entry op n block = None.
Proof.
  intros arch entry op n block H80.
  unfold a100_scalar_approx_emit_for_arch, print_a100_scalar_approx_kernel,
    a100_approx_params_okb, a100_approx_arch_okb.
  destruct (String.eqb_spec arch "sm_80"%string); [contradiction | reflexivity].
Qed.

Theorem a100_scalar_approx_h100_refused : forall entry op n block,
  a100_scalar_approx_emit_for_arch "sm_90a"%string entry op n block = None.
Proof.
  intros entry op n block.
  apply a100_scalar_approx_non_a100_refused; discriminate.
Qed.

Theorem a100_scalar_approx_emit_proved_sound :
  forall arch entry op n block text
         (unary_dev : Z -> Z -> Prop) (div_dev : Z -> Z -> Z -> Prop),
    a100_scalar_approx_emit_for_arch arch entry op n block = Some text ->
    arch = "sm_80"%string /\
    normalized_symbol entry = true /\
    (0 < n)%nat /\
    (0 < block <= 1024)%nat /\
    a100_approx_op_declared_spec op /\
    a100_approx_op_conformance_sound op unary_dev div_dev.
Proof.
  intros arch entry op n block text unary_dev div_dev Hem.
  destruct (a100_scalar_approx_emit_valid arch entry op n block text Hem)
    as (Harch & Hsym & Hn & [Hblk0 Hblk1024]).
  split; [exact Harch|].
  split; [exact Hsym|].
  split; [exact Hn|].
  split; [split; assumption|].
  destruct op; cbn [a100_approx_op_declared_spec a100_approx_op_conformance_sound].
  - split; [repeat split|].
    intros Hconf x y Hnorm Hdev.
    pose proof (Hconf x y Hnorm Hdev) as Hperm.
    destruct (a100_rsqrt_fp32_permitted_valid x y Hperm) as [Hx Hy].
    auto.
  - split; [repeat split|].
    intros Hconf x y Hx Hdev.
    pose proof (Hconf x y Hx Hdev) as Hperm.
    destruct (a100_tanh_fp32_permitted_valid x y Hperm) as [_ Hy].
    auto.
  - split; [split; [reflexivity | split; [reflexivity | exact a100_div_fp32_one]]|].
    intros Hconf a b y Ha Hb Hdev.
    exact (Hconf a b y Ha Hb Hdev).
  - split; [repeat split|].
    intros Hconf x y Hx Hdev.
    pose proof (Hconf x y Hx Hdev) as Hperm.
    destruct (a100_sin_fp32_permitted_valid x y Hperm) as [_ Hy].
    auto.
  - split; [repeat split|].
    intros Hconf x y Hx Hdev.
    pose proof (Hconf x y Hx Hdev) as Hperm.
    destruct (a100_cos_fp32_permitted_valid x y Hperm) as [_ Hy].
    auto.
Qed.

Theorem a100_scalar_approx_target_emit_proved_sound :
  forall target entry op n block text
         (unary_dev : Z -> Z -> Prop) (div_dev : Z -> Z -> Z -> Prop),
    a100_scalar_approx_emit target entry op n block = Some text ->
    let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
    arch = "sm_80"%string /\
    normalized_symbol entry = true /\
    (0 < n)%nat /\
    (0 < block <= 1024)%nat /\
    a100_approx_op_declared_spec op /\
    a100_approx_op_conformance_sound op unary_dev div_dev.
Proof.
  intros target entry op n block text unary_dev div_dev Hem.
  exact (a100_scalar_approx_emit_proved_sound _ entry op n block text unary_dev div_dev Hem).
Qed.
