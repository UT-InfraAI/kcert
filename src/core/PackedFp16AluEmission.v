(** * Proved Packed [f16x2] / [bf16x2] SIMD ALU Emission Certificates

    Certifies [Kcert.Emit.PackedFp16AluPrinter] via
    [PackedFp16AluTheory.packed_fp16_alu_two_scalar_refines]:
    - [packed_fp16_alu_emit_proved_sound]: every emitted packed op refines two
      independent scalar [f16]/[bf16] operations on any conforming device;
    - [packed_fp16_alu_emit_a100_refuses_bf16_hopper_ops]: proves [sm_80]
      refuses [add.rn.bf16x2], [sub.rn.bf16x2], [mul.rn.bf16x2], and
      [tanh.approx.bf16x2];
    - [packed_fp16_alu_emit_h100_accepts_all_ops]: proves [sm_90a] accepts all
      14 [(fmt, op)] combinations.

    Zero custom axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline Capabilities PtxPackedFp16Alu.
From Kcert.Analyses.staged Require Import PackedFp16AluTheory.
From Kcert.Emit Require Import NormalizedPrinter PackedFp16AluPrinter.
Import ListNotations.
Open Scope Z_scope.

Definition packed_fp16_alu_emit (target : baseline_target) (entry : string)
    (fmt : packed_fp16_fmt) (op : packed_fp16_op) (n_pairs block : nat)
    : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_packed_fp16_alu_kernel arch entry fmt op n_pairs block.

Theorem packed_fp16_alu_emit_proved_sound :
  forall arch entry fmt op n_pairs block text scalar_dev packed_dev,
    print_packed_fp16_alu_kernel arch entry fmt op n_pairs block = Some text ->
    packed_fp16_alu_conformance arch scalar_dev packed_dev ->
    ptx_packed_fp16_arch_okb arch fmt op = true /\
    normalized_symbol entry = true /\
    (0 < n_pairs)%nat /\
    (0 < block <= 1024)%nat /\
    forall a_lo a_hi b_lo b_hi c_lo c_hi out,
      packed_u16_valid a_lo -> packed_u16_valid a_hi ->
      packed_u16_valid b_lo -> packed_u16_valid b_hi ->
      packed_u16_valid c_lo -> packed_u16_valid c_hi ->
      packed_dev (mk_packed_fp16_call fmt op
                    (pack_fp16x2 a_lo a_hi) (pack_fp16x2 b_lo b_hi) (pack_fp16x2 c_lo c_hi)) out ->
      exists out_lo out_hi,
        packed_u16_valid out_lo /\
        packed_u16_valid out_hi /\
        out = pack_fp16x2 out_lo out_hi /\
        scalar_dev (mk_scalar_fp16_call fmt op a_lo b_lo c_lo) out_lo /\
        scalar_dev (mk_scalar_fp16_call fmt op a_hi b_hi c_hi) out_hi.
Proof.
  intros arch entry fmt op n_pairs block text scalar_dev packed_dev Hem Hconf.
  unfold print_packed_fp16_alu_kernel in Hem.
  destruct (packed_fp16_params_okb arch entry fmt op n_pairs block) eqn:Hok; [|discriminate].
  unfold packed_fp16_params_okb in Hok.
  rewrite !Bool.andb_true_iff, !Nat.ltb_lt, Nat.leb_le in Hok.
  destruct Hok as [[[[Harch Hsym] Hn] Hb0] Hb1024].
  repeat split; try assumption.
  intros a_lo a_hi b_lo b_hi c_lo c_hi out Halo Hahi Hblo Hbhi Hclo Hchi Hrun.
  exact (packed_fp16_alu_two_scalar_refines arch scalar_dev packed_dev fmt op
           a_lo a_hi b_lo b_hi c_lo c_hi out Hconf Harch
           Halo Hahi Hblo Hbhi Hclo Hchi Hrun).
Qed.

Theorem packed_fp16_alu_emit_a100_refuses_bf16_hopper_ops :
  forall entry op n_pairs block,
    In op [PackedAdd; PackedSub; PackedMul; PackedTanhApprox] ->
    print_packed_fp16_alu_kernel "sm_80"%string entry PackedBF16 op n_pairs block = None.
Proof.
  intros entry op n_pairs block Hin.
  unfold print_packed_fp16_alu_kernel, packed_fp16_params_okb.
  destruct (packed_bf16_add_requires_sm90a op Hin) as [H80 _].
  rewrite H80. reflexivity.
Qed.

Theorem packed_fp16_alu_emit_h100_accepts_all_ops :
  forall entry fmt op n_pairs block,
    normalized_symbol entry = true ->
    (0 < n_pairs)%nat ->
    (0 < block <= 1024)%nat ->
    exists text, print_packed_fp16_alu_kernel "sm_90a"%string entry fmt op n_pairs block = Some text.
Proof.
  intros entry fmt op n_pairs block Hsym Hn [Hb0 Hb1024].
  unfold print_packed_fp16_alu_kernel, packed_fp16_params_okb, print_packed_fp16_alu_asm.
  assert (Hok : ptx_packed_fp16_arch_okb "sm_90a"%string fmt op = true) by reflexivity.
  rewrite Hok, Hsym.
  assert (Hn' : Nat.ltb 0 n_pairs = true) by (apply Nat.ltb_lt; exact Hn).
  assert (Hb0' : Nat.ltb 0 block = true) by (apply Nat.ltb_lt; exact Hb0).
  assert (Hb1024' : Nat.leb block 1024 = true) by (apply Nat.leb_le; exact Hb1024).
  rewrite Hn', Hb0', Hb1024'. cbn [andb negb].
  destruct op; eexists; reflexivity.
Qed.
