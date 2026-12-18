(** * Hopper [wgmma] Register-A (RS) Fragment Layouts & FP16-Accumulator Spec (sm_90a)
    Minimal ISA specification and conditional device premises for PTX ISA 8.x
    Hopper RS register-A fragment maps (FP16/BF16 [m64nNk16], FP8 [m64nNk32]),
    legal [N] shapes, FP16-accumulator ([m64nNk16.f16.f16.f16]) numerical envelope
    in the [2^-48] lattice, and RS-vs-SS conformance. Derived proofs live in
    [Kcert.Analyses.wgmma.WgmmaRsAndFp16AccTheory]. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope WgmmaFp16Numerics.
Open Scope Z_scope.

(** ** Legal [N] shapes and operand dtypes *)
Definition wgmma_n_valid (N : Z) : Prop := 8 <= N <= 256 /\ N mod 8 = 0.
Definition wgmma_n_validb (N : Z) : bool :=
  (8 <=? N) && (N <=? 256) && (N mod 8 =? 0).

Inductive wgmma_rs_dtype : Type :=
| WgmmaRsF16 | WgmmaRsBf16 | WgmmaRsE4m3 | WgmmaRsE5m2.

Definition wgmma_rs_kdim (dt : wgmma_rs_dtype) : Z :=
  match dt with WgmmaRsF16 | WgmmaRsBf16 => 16 | WgmmaRsE4m3 | WgmmaRsE5m2 => 32 end.

(** ** Warpgroup Register-A (RS) & D-Accumulator Fragment Maps *)
Definition wgmma_rs_a16_lane (tid reg half : Z) : Z * Z :=
  let warp := tid / 32 in let lane := tid mod 32 in
  (16 * warp + lane / 4 + 8 * (reg mod 2), 8 * (reg / 2) + 2 * (lane mod 4) + half).

Definition wgmma_rs_a16_inv (row k : Z) : Z * Z * Z :=
  (32 * (row / 16) + 4 * (row mod 8) + (k mod 8) / 2, (row mod 16) / 8 + 2 * (k / 8), k mod 2).

Definition wgmma_rs_a8_lane (tid reg byte : Z) : Z * Z :=
  let warp := tid / 32 in let lane := tid mod 32 in
  (16 * warp + lane / 4 + 8 * (reg mod 2), 16 * (reg / 2) + 4 * (lane mod 4) + byte).

Definition wgmma_rs_a8_inv (row k : Z) : Z * Z * Z :=
  (32 * (row / 16) + 4 * (row mod 8) + (k mod 16) / 4, (row mod 16) / 8 + 2 * (k / 16), k mod 4).

Definition wgmma_d_f32_lane (tid reg : Z) : Z * Z :=
  let warp := tid / 32 in let lane := tid mod 32 in
  (16 * warp + lane / 4 + 8 * ((reg / 2) mod 2), 8 * (reg / 4) + 2 * (lane mod 4) + reg mod 2).

Definition wgmma_d_f16_lane (tid reg half : Z) : Z * Z :=
  let warp := tid / 32 in let lane := tid mod 32 in
  (16 * warp + lane / 4 + 8 * (reg mod 2), 8 * (reg / 2) + 2 * (lane mod 4) + half).

(** ** Packed Register Load & Extraction *)
Definition wgmma_pack_b16x2 (lo hi : Z) : Z :=
  lo mod 65536 + 65536 * (hi mod 65536).

Definition wgmma_unpack_b16 (w half : Z) : Z :=
  (w / (65536 ^ half)) mod 65536.

Definition wgmma_pack_b8x4 (b0 b1 b2 b3 : Z) : Z :=
  b0 mod 256 + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256).

Definition wgmma_unpack_b8 (w byte : Z) : Z :=
  (w / (2 ^ (8 * byte))) mod 256.

Definition wgmma_rs_load_a16 (A : Z -> Z -> Z) (tid reg : Z) : Z :=
  let '(r0, k0) := wgmma_rs_a16_lane tid reg 0 in
  let '(r1, k1) := wgmma_rs_a16_lane tid reg 1 in
  wgmma_pack_b16x2 (A r0 k0) (A r1 k1).

Definition wgmma_rs_extract_a16 (fragA : Z -> Z -> Z) (row k : Z) : Z :=
  let '(tid, reg, half) := wgmma_rs_a16_inv row k in
  wgmma_unpack_b16 (fragA tid reg) half.

Definition wgmma_rs_load_a8 (A : Z -> Z -> Z) (tid reg : Z) : Z :=
  let '(r0, k0) := wgmma_rs_a8_lane tid reg 0 in
  let '(r1, k1) := wgmma_rs_a8_lane tid reg 1 in
  let '(r2, k2) := wgmma_rs_a8_lane tid reg 2 in
  let '(r3, k3) := wgmma_rs_a8_lane tid reg 3 in
  wgmma_pack_b8x4 (A r0 k0) (A r1 k1) (A r2 k2) (A r3 k3).

Definition wgmma_rs_extract_a8 (fragA : Z -> Z -> Z) (row k : Z) : Z :=
  let '(tid, reg, byte) := wgmma_rs_a8_inv row k in
  wgmma_unpack_b8 (fragA tid reg) byte.

Definition wgmma_rs_decoded_a (dt : wgmma_rs_dtype) (fragA : Z -> Z -> Z) (row k : Z) : Z :=
  match dt with
  | WgmmaRsF16 | WgmmaRsBf16 => wgmma_rs_extract_a16 fragA row k
  | WgmmaRsE4m3 | WgmmaRsE5m2 => wgmma_rs_extract_a8 fragA row k
  end.

(** ** FP16-Accumulator Numerical Envelope ([m64nNk16.f16.f16.f16]) *)
Definition wgmma_fp16_acc_seed_scale : Z := 2 ^ 24.
Definition wgmma_fp16_acc_maximum : Z := (2 ^ 11 - 1) * 2 ^ 53.

Definition wgmma_fp16_acc_spec : mma_envelope_spec :=
  {| mma_left_format := Binary16;
     mma_right_format := Binary16;
     mma_acc_format := Binary16;
     mma_left_operandb := wgmma_fp16_operandb;
     mma_right_operandb := wgmma_fp16_operandb;
     mma_acc_operandb := floating_raw_validb Binary16;
     mma_seed_scale := wgmma_fp16_acc_seed_scale;
     mma_product_scale := 1;
     mma_maximum := wgmma_fp16_acc_maximum;
     mma_seed_scale_positive := eq_refl |}.

Definition h100_wgmma_fp16_acc_parameters : mma_envelope_parameters :=
  {| mma_inner_dimension := 16%nat;
     mma_denominator := 2 ^ 10;
     mma_flush_noise := 2 ^ 34;
     mma_rounding_allowances := 20%nat;
     mma_denominator_positive := eq_refl;
     mma_flush_noise_nonnegative := Z.lt_le_incl 0 (2 ^ 34) eq_refl |}.

Definition h100_wgmma_fp16_acc_envelope_name : string :=
  "h100-wgmma-f16-f16-m64nNk16-envelope/v0"%string.

Definition h100_wgmma_fp16_acc_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64nNk16.f16.f16.f16"%string.

Definition wgmma_fp16_acc_numerical_conformance (parameters : mma_envelope_parameters)
    (native : mma_dot -> Z -> Prop) : Prop :=
  mma_numerical_conformance wgmma_fp16_acc_spec parameters native.

Definition h100_wgmma_fp16_acc_conformance (native : mma_dot -> Z -> Prop) : Prop :=
  wgmma_fp16_acc_numerical_conformance h100_wgmma_fp16_acc_parameters native.

Definition wgmma_fp16_acc_tile_budget (steps : nat) (parameters : mma_envelope_parameters) (norm : Z) : Z :=
  accumulation_error_budget (steps * mma_rounding_allowances parameters)%nat
    (mma_denominator parameters) (mma_flush_noise parameters) norm.

(** ** Conditional [RS]-vs-[SS] Equivalence Premise (zero axioms) *)
Definition wgmma_matrix_device : Type :=
  wgmma_rs_dtype -> Z -> (Z -> Z -> Z) -> (Z -> Z -> Z) -> (Z -> Z -> Z) -> (Z -> Z -> Z) -> Prop.

Definition h100_wgmma_rs_conformance (rs_device ss_device : wgmma_matrix_device) : Prop :=
  forall dt N fragA B C D_out,
    wgmma_n_valid N ->
    rs_device dt N fragA B C D_out ->
    ss_device dt N (wgmma_rs_decoded_a dt fragA) B C D_out.
