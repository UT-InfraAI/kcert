(** * End-to-End Verified Trainium NKI & Google TPU Mosaic Tile Compiler Refinement.

    Layer 7 ([Kcert.Numerics.output], 0 TCB). Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Composes KCert's full verified stack from [SourceApi] / [SourceGuarantee]
    through Tier 1 [StrictPassCatalog] / [PipelineTileFusion] and Tier 2A-2D
    ([TileCompositionalLowering], [TileTargetPasses], [TileProgramAlloc],
    [TileBackendCodegen], [NkiAtomicPrinter], [MosaicAtomicPrinter]) into a
    single zero-bypass verified tile compiler:
    - [compile_verified_tile_decoded] / [compile_verified_tile_function] /
      [compile_verified_tile_stage]:
        target legality gate -> policy parsing -> compositional lowering ->
        target-local ISA passes (T1..T5) -> path-sound scratchpad allocator ->
        atomic backend codegen & verified printer emission.
    - Target isolation & exact-policy gating:
        [compile_verified_tile_decoded_rejects_cuda],
        [compile_verified_tile_function_rejects_cuda],
        [compile_verified_tile_function_rejects_bad_policy],
        [compile_verified_tile_function_trn2_flags_rejected_on_trn1],
        [compile_verified_tile_function_exact_no_premises].
    - Real IEEE-754 binary32 exact hardware laws (zero axioms):
        [tile_nki_hw_laws_exact_ieee], [tile_mosaic_hw_laws_exact_ieee].
    - End-to-end Tier 1 + Tier 2A-2D refinement theorems:
        [source_api_tile_nki_refinement], [source_api_tile_nki_exact_refinement],
        [source_api_tile_mosaic_refinement], [source_api_tile_mosaic_exact_refinement],
        [source_pipeline_fused_tile_refinement],
        [source_pipeline_sibling_fused_tile_refinement]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith ZArith.Znumtheory
  QArith.QArith Bool.Bool Arith.PeanoNat Lia Floats.SpecFloat.
From Flocq.IEEE754 Require Import Bits BinarySingleNaN.
From Kcert.Spec.ir Require Import
  Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
  StructuredIR NormalizedStructured NormalizedDeclarations PipelineProgram
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingSoftware FloatingOps FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.machine Require Import
  ByteEncoding ByteMemory Memref MemoryEquivalence FiniteMemory
  KernelArguments LaunchContext TypedStorage TypedMemref
  SerialInvocation NormalizedInvocation.
From Kcert.Spec.target Require Import
  Baseline MmaEnvelope MmaBFloatNumerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation Trn2Extensions
  TpuScratchpad TpuDmaLifecycle TpuMxuNumerics TpuVpuApprox.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits Baseline.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.fusion Require Import TileStageFusion.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc TileKernelIR AtomicTileSemantics
  TileProgramAlloc TileTargetPasses TileScalarDag TileCompositionalLowering
  TileSliceCompiler.
From Kcert.Emit Require Import
  NkiAtomicPrinter MosaicAtomicPrinter AtomicBackendSemantics TileBackendCodegen.
From Kcert.Framework Require Import
  SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi SourcePipeline SourcePipelineTileFusion.
From Kcert.Core Require Import PipelineTileFusion.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Real IEEE-754 Binary32 Exact Hardware Laws (Zero Axioms) *)

Local Lemma tile_testbit_lt_pow2_31 : forall y,
  0 <= y < 2^31 -> Z.testbit y 31 = false.
Proof.
  intros y Hy.
  destruct (Z.eq_dec y 0) as [->|Hnz]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  apply Z.log2_lt_pow2; lia.
Qed.

Local Lemma tile_z_lxor_bit31 : forall x : Z,
  0 <= x < 4294967296 ->
  Z.lxor x (Z.shiftl 1 31) =
  if (2147483648 <=? x) then x - 2147483648 else x + 2147483648.
Proof.
  intros x Hx.
  assert (Hpow : Z.shiftl 1 31 = 2^31) by reflexivity.
  assert (Hadd_xor : forall y, 0 <= y < 2^31 -> Z.lxor y (2^31) = y + 2^31).
  { intros y Hy. symmetry. apply Z.add_nocarry_lxor.
    apply Z.bits_inj. intro k.
    destruct (Z_lt_dec k 0) as [Hk|Hk].
    - rewrite !Z.testbit_neg_r by lia. reflexivity.
    - rewrite Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec k 31) as [->|Hne].
      + rewrite tile_testbit_lt_pow2_31 by exact Hy. reflexivity.
      + rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r. }
  rewrite Hpow.
  destruct (2147483648 <=? x) eqn:Hge.
  - apply Z.leb_le in Hge.
    set (y := x - 2147483648).
    assert (Hy : 0 <= y < 2^31) by (subst y; change (2^31) with 2147483648; lia).
    replace x with (y + 2^31) by (subst y; change (2^31) with 2147483648; lia).
    rewrite <- Hadd_xor by exact Hy.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - apply Z.leb_gt in Hge.
    apply Hadd_xor. change (2^31) with 2147483648; lia.
Qed.

Local Lemma tile_join_split_flip_bit31 : forall x : Z,
  0 <= x < 4294967296 ->
  let '(s, m, e) := split_bits 23 8 x in
  join_bits 23 8 (negb s) m e mod 4294967296 = Z.lxor x (Z.shiftl 1 31).
Proof.
  intros x Hx.
  unfold split_bits, join_bits.
  change (2^23) with 8388608. change (2^8) with 256. change (8388608 * 256) with 2147483648.
  rewrite tile_z_lxor_bit31 by exact Hx.
  assert (Hdm1 : x = 8388608 * (x / 8388608) + x mod 8388608) by (apply Z.div_mod; lia).
  assert (Hm : 0 <= x mod 8388608 < 8388608) by (apply Z.mod_pos_bound; lia).
  assert (Hq : 0 <= x / 8388608 < 512).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hdm2 : x / 8388608 = 256 * ((x / 8388608) / 256) + (x / 8388608) mod 256)
    by (apply Z.div_mod; lia).
  assert (He : 0 <= (x / 8388608) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  rewrite Z.shiftl_mul_pow2 by lia. change (2^23) with 8388608.
  destruct (2147483648 <=? x) eqn:Hge; cbn [negb].
  - apply Z.leb_le in Hge.
    assert (Hq1 : 256 <= x / 8388608) by (apply Z.div_le_lower_bound; lia).
    assert (Hqq : (x / 8388608) / 256 = 1).
    { assert (H1 : 1 <= (x / 8388608) / 256) by (apply Z.div_le_lower_bound; lia).
      assert (H2 : (x / 8388608) / 256 < 2) by (apply Z.div_lt_upper_bound; lia).
      lia. }
    assert (Hval : (0 + (x / 8388608) mod 256) * 8388608 + x mod 8388608 = x - 2147483648) by lia.
    rewrite Hval, Z.mod_small; lia.
  - apply Z.leb_gt in Hge.
    assert (Hq0 : x / 8388608 < 256) by (apply Z.div_lt_upper_bound; lia).
    assert (Hqq : (x / 8388608) / 256 = 0) by (apply Z.div_small; lia).
    assert (Hval : (256 + (x / 8388608) mod 256) * 8388608 + x mod 8388608 = x + 2147483648) by lia.
    rewrite Hval, Z.mod_small; lia.
Qed.

Local Lemma tile_iter_pos_shr1_23 : forall p : positive,
  SpecFloat.iter_pos SpecFloat.shr_1 23%positive
    (SpecFloat.shr_record_of_loc (Z.pos (p * 8388608)) SpecFloat.loc_Exact) =
  {| SpecFloat.shr_m := Z.pos p; SpecFloat.shr_r := false; SpecFloat.shr_s := false |}.
Proof.
  intro p. rewrite Pos.mul_comm. vm_compute. reflexivity.
Qed.

Local Lemma tile_zdigits2_pos_mul_pow2_23 : forall p : positive,
  SpecFloat.Zdigits2 (Z.pos (p * 8388608)) = SpecFloat.Zdigits2 (Z.pos p) + 23.
Proof.
  intro p. rewrite Pos.mul_comm.
  cbn [Pos.mul SpecFloat.Zdigits2].
  assert (Hsucc : forall q, SpecFloat.digits2_pos q~0 = Pos.succ (SpecFloat.digits2_pos q))
    by reflexivity.
  repeat rewrite Hsucc. lia.
Qed.

Local Lemma tile_zdigits2_pos_lt_pow2 : forall p : positive, forall k : Z,
  0 < k -> Z.pos p < 2^k -> SpecFloat.Zdigits2 (Z.pos p) <= k.
Proof.
  induction p; intros k Hk Hlt; cbn [SpecFloat.Zdigits2 SpecFloat.digits2_pos] in *.
  - destruct (Z_le_gt_dec k 1) as [Hle|Hgt].
    + assert (k = 1) by lia. subst. change (2^1) with 2 in Hlt. lia.
    + assert (Hk1 : 0 < k - 1) by lia.
      assert (Hpow : 2^k = 2 * 2^(k - 1)).
      { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
      rewrite Hpow in Hlt.
      assert (Hp : Z.pos p < 2^(k - 1)) by lia.
      specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
  - destruct (Z_le_gt_dec k 1) as [Hle|Hgt].
    + assert (k = 1) by lia. subst. change (2^1) with 2 in Hlt. lia.
    + assert (Hk1 : 0 < k - 1) by lia.
      assert (Hpow : 2^k = 2 * 2^(k - 1)).
      { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
      rewrite Hpow in Hlt.
      assert (Hp : Z.pos p < 2^(k - 1)) by lia.
      specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
  - lia.
Qed.

Local Lemma tile_zdigits2_pos_ge_pow2 : forall p : positive, forall k : Z,
  0 <= k -> 2^k <= Z.pos p -> k + 1 <= SpecFloat.Zdigits2 (Z.pos p).
Proof.
  induction p; intros k Hk Hge; cbn [SpecFloat.Zdigits2 SpecFloat.digits2_pos] in *.
  - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
    assert (Hk1 : 0 <= k - 1) by lia.
    assert (Hpow : 2^k = 2 * 2^(k - 1)).
    { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
    rewrite Hpow in Hge.
    assert (Hp : 2^(k - 1) <= Z.pos p) by lia.
    specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
  - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
    assert (Hk1 : 0 <= k - 1) by lia.
    assert (Hpow : 2^k = 2 * 2^(k - 1)).
    { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
    rewrite Hpow in Hge.
    assert (Hp : 2^(k - 1) <= Z.pos p) by lia.
    specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
  - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
    assert (H2 : 2 <= 2^k).
    { replace k with (1 + (k - 1)) by lia. rewrite Z.pow_add_r by lia.
      pose proof (Z.pow_pos_nonneg 2 (k - 1) ltac:(lia) ltac:(lia)).
      change (2^1) with 2. lia. }
    lia.
Qed.

Local Lemma tile_binary_round_aux_mul_neg_one : forall sx mp ex,
  ((Z.pos mp < 8388608 /\ ex = -149) \/
   (8388608 <= Z.pos mp < 16777216 /\ -149 <= ex <= 104)) ->
  binary_round_aux 24 128 mode_NE (xorb sx true) (Z.pos (mp * 8388608)) (ex + -23) SpecFloat.loc_Exact =
  SpecFloat.S754_finite (negb sx) mp ex.
Proof.
  intros sx mp ex Hrng.
  rewrite Bool.xorb_true_r.
  unfold binary_round_aux, SpecFloat.shr_fexp, SpecFloat.fexp, SpecFloat.emin.
  rewrite tile_zdigits2_pos_mul_pow2_23.
  assert (Hdz_eq : Z.max (SpecFloat.Zdigits2 (Z.pos mp) + 23 + (ex + -23) - 24) (3 - 128 - 24) = ex).
  { destruct Hrng as [[Hlt Hex] | [Hnorm Hex]].
    - subst ex.
      assert (Hdz : SpecFloat.Zdigits2 (Z.pos mp) <= 23)
        by (apply tile_zdigits2_pos_lt_pow2; [lia | change (2^23) with 8388608; lia]).
      lia.
    - assert (Hdz1 : 24 <= SpecFloat.Zdigits2 (Z.pos mp))
        by (pose proof (tile_zdigits2_pos_ge_pow2 mp 23 ltac:(lia) ltac:(change (2^23) with 8388608; lia)); lia).
      assert (Hdz2 : SpecFloat.Zdigits2 (Z.pos mp) <= 24)
        by (apply tile_zdigits2_pos_lt_pow2; [lia | change (2^24) with 16777216; lia]).
      lia. }
  rewrite Hdz_eq.
  replace (ex - (ex + -23)) with 23 by lia.
  unfold SpecFloat.shr at 1.
  rewrite tile_iter_pos_shr1_23.
  replace (ex + -23 + 23) with ex by lia.
  cbn [SpecFloat.shr_m SpecFloat.loc_of_shr_record].
  change (choice_mode mode_NE (negb sx) (Z.pos mp) SpecFloat.loc_Exact) with (Z.pos mp).
  assert (Hdz2_eq : Z.max (SpecFloat.Zdigits2 (Z.pos mp) + ex - 24) (3 - 128 - 24) = ex) by lia.
  rewrite Hdz2_eq.
  replace (ex - ex) with 0 by lia.
  cbn [SpecFloat.shr SpecFloat.shr_record_of_loc SpecFloat.shr_m].
  unfold binary_fit_aux.
  destruct (ex <=? 128 - 24) eqn:Hle; [reflexivity|].
  apply Z.leb_gt in Hle. lia.
Qed.

Theorem tile_fp32_mul_neg_one_eq_neg : forall neg1 x,
  fp32_exact_eval_int (-1) = Some neg1 ->
  fp32_non_nanb x = true ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x neg1 =
  (if floating_raw_validb Binary32 x then Some (Z.lxor x (Z.shiftl 1 31)) else None).
Proof.
  intros neg1 x Hneg1 Hnn.
  change (fp32_exact_eval_int (-1)) with (Some 3212836864) in Hneg1.
  injection Hneg1 as <-.
  unfold floating_compute_binary.
  destruct (floating_raw_validb Binary32 x) eqn:Hval; [|reflexivity].
  change (floating_raw_validb Binary32 3212836864) with true. cbn [andb].
  f_equal.
  assert (Hx : 0 <= x < 4294967296).
  { unfold floating_raw_validb in Hval. cbn in Hval.
    apply Bool.andb_true_iff in Hval as [H0 H1].
    apply Z.leb_le in H0. apply Z.ltb_lt in H1. lia. }
  pose proof (tile_join_split_flip_bit31 x Hx) as Hflip.
  change (floating_compute_decode Binary32 3212836864) with (SpecFloat.S754_finite true 8388608 (-23)).
  unfold fp32_non_nanb in Hnn.
  unfold floating_compute_decode in Hnn |- *.
  change (floating_compute_fraction Binary32) with 23 in Hnn |- *.
  change (floating_compute_exponent Binary32) with 8 in Hnn |- *.
  unfold binary_float_of_bits_aux in Hnn |- *.
  destruct (split_bits 23 8 x) as [[s m] e] eqn:Hsp.
  assert (Hm_rng : 0 <= m < 8388608 /\ 0 <= e < 256).
  { unfold split_bits in Hsp. change (2^23) with 8388608 in Hsp. change (2^8) with 256 in Hsp.
    injection Hsp as _ <- <-. split; apply Z.mod_pos_bound; lia. }
  destruct Hm_rng as [Hm He].
  cbv zeta in Hnn |- *.
  destruct (e =? 0) eqn:He0.
  - apply Z.eqb_eq in He0. subst e.
    destruct m as [|mp|mp]; [| |lia].
    + cbn [Binary.FF2SF floating_compute_multiply].
      unfold floating_compute_encode, floating_compute_encode_unchecked.
      change (floating_compute_fraction Binary32) with 23.
      change (floating_compute_exponent Binary32) with 8.
      change (floating_capacity Binary32) with 4294967296.
      rewrite Bool.xorb_true_r. exact Hflip.
    + cbn [Binary.FF2SF floating_compute_multiply floating_compute_mode].
      change (floating_compute_precision Binary32) with 24.
      change (floating_compute_emax Binary32) with 128.
      change (SpecFloat.emin (23 + 1) (2 ^ (8 - 1))) with (-149).
      rewrite tile_binary_round_aux_mul_neg_one by (left; split; lia).
      unfold floating_compute_encode, floating_compute_encode_unchecked.
      change (floating_compute_fraction Binary32) with 23.
      change (floating_compute_exponent Binary32) with 8.
      change (floating_capacity Binary32) with 4294967296.
      change (floating_compute_emin Binary32) with (-149).
      change (2 ^ 23) with 8388608.
      destruct (0 <=? Z.pos mp - 8388608) eqn:Hsub; [apply Z.leb_le in Hsub; lia|].
      exact Hflip.
  - apply Z.eqb_neq in He0.
    change (2^8 - 1) with 255 in *.
    destruct (e =? 255) eqn:He255.
    + apply Z.eqb_eq in He255. subst e.
      destruct m as [|mp|mp]; [|cbn in Hnn; discriminate|lia].
      cbn [Binary.FF2SF floating_compute_multiply].
      unfold floating_compute_encode, floating_compute_encode_unchecked.
      change (floating_compute_fraction Binary32) with 23.
      change (floating_compute_exponent Binary32) with 8.
      change (floating_capacity Binary32) with 4294967296.
      change (2 ^ 8 - 1) with 255.
      rewrite Bool.xorb_true_r. exact Hflip.
    + apply Z.eqb_neq in He255.
      change (2^23) with 8388608 in *.
      destruct (m + 8388608) as [|mp|mp] eqn:Hmp; [lia| |lia].
      cbn [Binary.FF2SF floating_compute_multiply floating_compute_mode].
      change (floating_compute_precision Binary32) with 24.
      change (floating_compute_emax Binary32) with 128.
      change (SpecFloat.emin (23 + 1) (2 ^ (8 - 1))) with (-149).
      rewrite tile_binary_round_aux_mul_neg_one by (right; split; lia).
      unfold floating_compute_encode, floating_compute_encode_unchecked.
      change (floating_compute_fraction Binary32) with 23.
      change (floating_compute_exponent Binary32) with 8.
      change (floating_capacity Binary32) with 4294967296.
      change (floating_compute_emin Binary32) with (-149).
      change (2 ^ 23) with 8388608.
      destruct (0 <=? Z.pos mp - 8388608) eqn:Hnorm; [|apply Z.leb_gt in Hnorm; lia].
      replace (Z.pos mp - 8388608) with m by lia.
      replace (e + -149 - 1 - -149 + 1) with e by lia.
      exact Hflip.
Qed.

Local Lemma tile_reduced_ratio_unique : forall a b c d : Z,
  b <> 0 -> d <> 0 -> a * d = c * b ->
  let ga := Z.gcd a b in
  let na0 := a / ga in let da0 := b / ga in
  let '(na, da) := if (da0 <? 0) then (- na0, - da0) else (na0, da0) in
  let gc := Z.gcd c d in
  let nc0 := c / gc in let dc0 := d / gc in
  let '(nc, dc) := if (dc0 <? 0) then (- nc0, - dc0) else (nc0, dc0) in
  na = nc /\ da = dc.
Proof.
  intros a b c d Hb Hd Heq. cbv zeta.
  set (ga := Z.gcd a b). set (na0 := a / ga). set (da0 := b / ga).
  set (gc := Z.gcd c d). set (nc0 := c / gc). set (dc0 := d / gc).
  assert (Hga_pos : 0 < ga).
  { pose proof (Z.gcd_nonneg a b).
    destruct (Z.eq_dec ga 0) as [Hz|Hnz]; [|lia].
    apply Z.gcd_eq_0_r in Hz. contradiction. }
  assert (Hgc_pos : 0 < gc).
  { pose proof (Z.gcd_nonneg c d).
    destruct (Z.eq_dec gc 0) as [Hz|Hnz]; [|lia].
    apply Z.gcd_eq_0_r in Hz. contradiction. }
  assert (Ha_div : a = ga * na0).
  { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_l. }
  assert (Hb_div : b = ga * da0).
  { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_r. }
  assert (Hc_div : c = gc * nc0).
  { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_l. }
  assert (Hd_div : d = gc * dc0).
  { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_r. }
  assert (Hgcd_a : Z.gcd na0 da0 = 1) by (apply (Z.gcd_div_gcd a b ga); [lia | reflexivity]).
  assert (Hgcd_c : Z.gcd nc0 dc0 = 1) by (apply (Z.gcd_div_gcd c d gc); [lia | reflexivity]).
  set (na := if da0 <? 0 then - na0 else na0).
  set (da := if da0 <? 0 then - da0 else da0).
  set (nc := if dc0 <? 0 then - nc0 else nc0).
  set (dc := if dc0 <? 0 then - dc0 else dc0).
  assert (Hpair_a : (if da0 <? 0 then (- na0, - da0) else (na0, da0)) = (na, da))
    by (subst na da; destruct (da0 <? 0); reflexivity).
  assert (Hpair_c : (if dc0 <? 0 then (- nc0, - dc0) else (nc0, dc0)) = (nc, dc))
    by (subst nc dc; destruct (dc0 <? 0); reflexivity).
  rewrite Hpair_a, Hpair_c.
  assert (Hda_pos : 0 < da).
  { subst da. destruct (da0 <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia | apply Z.ltb_ge in Hlt; nia]. }
  assert (Hdc_pos : 0 < dc).
  { subst dc. destruct (dc0 <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia | apply Z.ltb_ge in Hlt; nia]. }
  assert (Hga1 : Z.gcd na da = 1).
  { subst na da. destruct (da0 <? 0); [rewrite Z.gcd_opp_l, Z.gcd_opp_r | ]; exact Hgcd_a. }
  assert (Hgc1 : Z.gcd nc dc = 1).
  { subst nc dc. destruct (dc0 <? 0); [rewrite Z.gcd_opp_l, Z.gcd_opp_r | ]; exact Hgcd_c. }
  assert (Hcross_a : na * b = a * da) by (subst na da; destruct (da0 <? 0); nia).
  assert (Hcross_c : nc * d = c * dc) by (subst nc dc; destruct (dc0 <? 0); nia).
  assert (Hbd : na * dc * (b * d) = nc * da * (b * d)).
  { transitivity ((na * b) * (dc * d)); [ring|].
    rewrite Hcross_a.
    transitivity ((a * d) * (da * dc)); [ring|].
    rewrite Heq.
    transitivity ((c * dc) * (da * b)); [ring|].
    rewrite <- Hcross_c. ring. }
  assert (Hcross : na * dc = nc * da).
  { apply (Z.mul_reg_r _ _ (b * d)); [intro H0; apply Z.mul_eq_0 in H0 as [|]; contradiction | exact Hbd]. }
  assert (Hdiv1 : (da | dc)).
  { apply (Z.gauss da na dc); [exists nc; lia | rewrite Z.gcd_comm; exact Hga1]. }
  assert (Hdiv2 : (dc | da)).
  { apply (Z.gauss dc nc da); [exists na; lia | rewrite Z.gcd_comm; exact Hgc1]. }
  apply Z.divide_antisym in Hdiv1; [|exact Hdiv2].
  assert (Hda_eq : da = dc) by lia.
  split; [nia | exact Hda_eq].
Qed.

Local Lemma tile_fp32_exact_eval_ratio_scale_eq : forall a b c d : Z,
  b <> 0 -> d <> 0 -> a * d = c * b ->
  fp32_exact_eval_ratio a b = fp32_exact_eval_ratio c d.
Proof.
  intros a b c d Hb Hd Heq.
  pose proof (tile_reduced_ratio_unique a b c d Hb Hd Heq) as Hred.
  unfold fp32_exact_eval_ratio, ratio_fp32_exactb.
  destruct (Z.eqb_spec b 0); [contradiction|].
  destruct (Z.eqb_spec d 0); [contradiction|].
  cbv zeta in Hred |- *.
  set (na0 := a / Z.gcd a b) in *. set (da0 := b / Z.gcd a b) in *.
  set (nc0 := c / Z.gcd c d) in *. set (dc0 := d / Z.gcd c d) in *.
  destruct (if da0 <? 0 then (- na0, - da0) else (na0, da0)) as [na da] eqn:Ea.
  destruct (if dc0 <? 0 then (- nc0, - dc0) else (nc0, dc0)) as [nc dc] eqn:Ec.
  destruct Hred as [Hna Hda].
  assert (Habs_n : Z.abs na0 = Z.abs nc0).
  { destruct (da0 <? 0), (dc0 <? 0); injection Ea as <- <-; injection Ec as <- <-; lia. }
  assert (Habs_d : Z.abs da0 = Z.abs dc0).
  { destruct (da0 <? 0), (dc0 <? 0); injection Ea as <- <-; injection Ec as <- <-; lia. }
  rewrite Habs_n, Habs_d, Hna, Hda. reflexivity.
Qed.

Theorem tile_fp32_exact_eval_ratio_12_dec : forall num den : Z,
  ratio_exact_12_decb num den = true ->
  ratio_fp32_exactb num den = true ->
  eval_mosaic_float tile_hw_exact_ieee (ratio_to_mosaic_float num den) =
  fp32_exact_eval_ratio num den.
Proof.
  intros num den H12 Hfp.
  unfold ratio_exact_12_decb in H12.
  apply Bool.andb_true_iff in H12 as [_ Hmod].
  apply Z.eqb_eq in Hmod.
  assert (Hden : den <> 0).
  { unfold ratio_fp32_exactb in Hfp. destruct (Z.eqb_spec den 0); [discriminate | exact n]. }
  set (S := 1000000000000) in *.
  assert (Haden : 0 < Z.abs den) by lia.
  set (q := (Z.abs num * S) / Z.abs den).
  assert (Hq_exact : Z.abs num * S = Z.abs den * q) by (apply Z.div_exact; [lia | exact Hmod]).
  assert (Hmag : (Z.abs num * S + Z.abs den / 2) / Z.abs den = q).
  { rewrite Hq_exact, Z.mul_comm, Z.div_add_l by lia.
    assert (Hhalf : 0 <= Z.abs den / 2 < Z.abs den)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Z.div_small by exact Hhalf. lia. }
  unfold ratio_to_mosaic_float. fold S. rewrite Hmag.
  cbn [eval_mosaic_float thw_eval_ratio tile_hw_exact_ieee].
  change (Z.pow 10 (- -12)) with S.
  apply tile_fp32_exact_eval_ratio_scale_eq; [subst S; lia | exact Hden|].
  destruct (num <? 0) eqn:Hnl, (den <? 0) eqn:Hdl; cbn [xorb];
    try apply Z.ltb_lt in Hnl; try apply Z.ltb_ge in Hnl;
    try apply Z.ltb_lt in Hdl; try apply Z.ltb_ge in Hdl;
    nia.
Qed.

Theorem tile_nki_hw_laws_exact_ieee :
  nki_hw_laws TilePolicyExact tile_hw_exact_ieee.
Proof.
  constructor.
  - exact tile_hw_exact_ieee_extensional.
  - exact fp32_exact_eval_int_zero.
  - exact fp32_exact_eval_sci_zero.
  - intros sc x. reflexivity.
  - intro H. discriminate.
  - intro x. reflexivity.
  - intros neg1 x Hneg1 Hnn. exact (tile_fp32_mul_neg_one_eq_neg neg1 x Hneg1 Hnn).
  - intro x. reflexivity.
  - intro x. reflexivity.
Qed.

Theorem tile_mosaic_hw_laws_exact_ieee :
  mosaic_hw_laws TilePolicyExact tile_hw_exact_ieee.
Proof.
  constructor.
  - exact tile_hw_exact_ieee_extensional.
  - intros be dt rows cols g Hbe _. rewrite (Hbe eq_refl). reflexivity.
  - exact tile_fp32_exact_eval_ratio_12_dec.
  - intro H. discriminate.
  - intro H. discriminate.
  - intro H. discriminate.
  - intro x. reflexivity.
  - intro x. reflexivity.
  - exact tile_bcast_row_exact_spec.
Qed.

(** ** 2. Top-Level Zero-Bypass Verified Tile Compiler *)

Definition compile_verified_tile_decoded
    (target : baseline_target) (pol_str : string) (sched : tile_schedule_spec)
    (decoded : decoded_function) : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  if tile_schedule_target_legalb arch sched then
    match parse_tile_numerical_policy pol_str with
    | None => None
    | Some pol =>
        match lower_normalized_to_tile arch pol decoded with
        | None => None
        | Some tp0 =>
            let tp := run_tile_target_passes sched pol tp0 in
            (* Honest IEEE-754 exact-mode NaN-payload gate for NKI: NKI Beta 2
               lowers unary negation as [x * -1.0], which canonicalizes non-canonical
               NaN payloads; reject [TileUnaryNeg] in NKI exact mode so exact-mode
               bit-for-bit refinement holds with ZERO extra hypotheses. *)
            let nki_exact_ok :=
              match pol, nki_target_gen target with
              | TilePolicyExact, Some _ => negb (tile_stmts_has_unary_negb (tp_body tp))
              | _, _ => true
              end in
            if nki_exact_ok then
              match allocate_tile_program arch tp with
              | None => None
              | Some pl =>
                  compile_tile_program_to_artifact target pol tp pl
              end
            else None
        end
    end
  else None.

Definition compile_verified_tile_function
    (target : baseline_target) (pol_str : string) (sched : tile_schedule_spec)
    (fn : normalized_function) : option compiled_tile_artifact :=
  match decode_normalized_function (source_contract_index target) fn with
  | None => None
  | Some decoded => compile_verified_tile_decoded target pol_str sched decoded
  end.

Definition compile_verified_tile_stage
    (target : baseline_target) (session : source_session target)
    (handle : source_handle target session)
    (pol_str : string) (sched : tile_schedule_spec)
    : option compiled_tile_artifact :=
  compile_verified_tile_decoded target pol_str sched
    (checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)).

(** ** 3. Target Isolation, Policy Gating, & Exact-Mode Premise Absence *)

Theorem compile_verified_tile_decoded_rejects_non_tile :
  forall target pol_str sched decoded,
    selection_architecture (selected_identity target) <> "nc_v2"%string ->
    selection_architecture (selected_identity target) <> "nc_v3"%string ->
    selection_architecture (selected_identity target) <> "tpu_v5e"%string ->
    selection_architecture (selected_identity target) <> "tpu_v6e"%string ->
    compile_verified_tile_decoded target pol_str sched decoded = None.
Proof.
  intros target pol_str sched decoded Hn2 Hn3 Hn5 Hn6.
  unfold compile_verified_tile_decoded, tile_schedule_target_legalb,
         tile_arch_supported, tile_arch_is_trn, tile_arch_is_tpu.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string) eqn:E2;
    [apply String.eqb_eq in E2; contradiction|].
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string) eqn:E3;
    [apply String.eqb_eq in E3; contradiction|].
  destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v5e"%string) eqn:E5;
    [apply String.eqb_eq in E5; contradiction|].
  destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v6e"%string) eqn:E6;
    [apply String.eqb_eq in E6; contradiction|].
  reflexivity.
Qed.

Theorem compile_verified_tile_decoded_rejects_cuda :
  forall dev pol_str sched decoded,
    compile_verified_tile_decoded (a100_default_target dev) pol_str sched decoded = None /\
    compile_verified_tile_decoded (a100_floating_default_target dev) pol_str sched decoded = None /\
    compile_verified_tile_decoded (h100_default_target dev) pol_str sched decoded = None /\
    compile_verified_tile_decoded (h100_floating_default_target dev) pol_str sched decoded = None.
Proof.
  intros dev pol_str sched decoded.
  repeat split; apply compile_verified_tile_decoded_rejects_non_tile; cbn; discriminate.
Qed.

Theorem compile_verified_tile_function_rejects_cuda :
  forall dev pol_str sched fn,
    compile_verified_tile_function (a100_default_target dev) pol_str sched fn = None /\
    compile_verified_tile_function (a100_floating_default_target dev) pol_str sched fn = None /\
    compile_verified_tile_function (h100_default_target dev) pol_str sched fn = None /\
    compile_verified_tile_function (h100_floating_default_target dev) pol_str sched fn = None.
Proof.
  intros dev pol_str sched fn.
  unfold compile_verified_tile_function.
  repeat split;
    destruct (decode_normalized_function _ fn) as [dec|]; try reflexivity;
    apply compile_verified_tile_decoded_rejects_non_tile; cbn; discriminate.
Qed.

Theorem compile_verified_tile_decoded_rejects_bad_policy :
  forall target pol_str sched decoded,
    pol_str <> "exact"%string ->
    pol_str <> "bounded"%string ->
    compile_verified_tile_decoded target pol_str sched decoded = None.
Proof.
  intros target pol_str sched decoded H1 H2.
  unfold compile_verified_tile_decoded.
  rewrite (parse_tile_numerical_policy_rejects_other pol_str H1 H2).
  destruct (tile_schedule_target_legalb _ sched); reflexivity.
Qed.

Theorem compile_verified_tile_function_rejects_bad_policy :
  forall target pol_str sched fn,
    pol_str <> "exact"%string ->
    pol_str <> "bounded"%string ->
    compile_verified_tile_function target pol_str sched fn = None.
Proof.
  intros target pol_str sched fn H1 H2.
  unfold compile_verified_tile_function.
  destruct (decode_normalized_function _ fn) as [dec|]; [|reflexivity].
  apply compile_verified_tile_decoded_rejects_bad_policy; assumption.
Qed.

Theorem compile_verified_tile_decoded_trn2_flags_rejected_on_trn1 :
  forall dev pol_str sched decoded,
    (tss_spmd_lnc2 sched = true \/ tss_fp8_double_row sched = true) ->
    compile_verified_tile_decoded (trn1_default_target dev) pol_str sched decoded = None /\
    compile_verified_tile_decoded (trn1_floating_default_target dev) pol_str sched decoded = None.
Proof.
  intros dev pol_str sched decoded [Hflag | Hflag];
    unfold compile_verified_tile_decoded, tile_schedule_target_legalb,
           tile_arch_supported, tile_arch_is_trn, tile_arch_is_tpu;
    rewrite Hflag;
    split;
    cbn [trn1_default_target trn1_floating_default_target selected_identity
         trn1_selection trn1_floating_selection selection_architecture
         String.eqb Ascii.eqb Bool.eqb orb andb negb];
    rewrite ?Bool.andb_false_r, ?Bool.andb_false_l;
    reflexivity.
Qed.

Theorem compile_verified_tile_function_trn2_flags_rejected_on_trn1 :
  forall dev pol_str sched fn,
    (tss_spmd_lnc2 sched = true \/ tss_fp8_double_row sched = true) ->
    compile_verified_tile_function (trn1_default_target dev) pol_str sched fn = None /\
    compile_verified_tile_function (trn1_floating_default_target dev) pol_str sched fn = None.
Proof.
  intros dev pol_str sched fn Hflag.
  unfold compile_verified_tile_function.
  split; destruct (decode_normalized_function _ fn) as [dec|]; try reflexivity.
  - exact (proj1 (compile_verified_tile_decoded_trn2_flags_rejected_on_trn1 dev pol_str sched dec Hflag)).
  - exact (proj2 (compile_verified_tile_decoded_trn2_flags_rejected_on_trn1 dev pol_str sched dec Hflag)).
Qed.

Theorem compile_verified_tile_decoded_exact_no_premises :
  forall target sched decoded art,
    compile_verified_tile_decoded target "exact"%string sched decoded = Some art ->
    cta_policy art = "exact"%string /\ cta_premises art = [].
Proof.
  intros target sched decoded art Hc.
  unfold compile_verified_tile_decoded in Hc.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hc.
  destruct (lower_normalized_to_tile _ TilePolicyExact decoded) as [tp0|]; [|discriminate].
  match goal with
  | H : (if ?c then _ else None) = Some art |- _ => destruct c; [|discriminate]
  end.
  destruct (allocate_tile_program _ _) as [pl|]; [|discriminate].
  pose proof (compile_tile_program_to_artifact_policy_name _ _ _ _ _ Hc) as Hpol.
  pose proof (compile_tile_program_to_artifact_exact_no_premises _ _ _ _ Hc) as Hprem.
  split; [exact Hpol | exact Hprem].
Qed.

Theorem compile_verified_tile_function_exact_no_premises :
  forall target sched fn art,
    compile_verified_tile_function target "exact"%string sched fn = Some art ->
    cta_policy art = "exact"%string /\ cta_premises art = [].
Proof.
  intros target sched fn art Hc.
  unfold compile_verified_tile_function in Hc.
  destruct (decode_normalized_function _ fn) as [dec|]; [|discriminate].
  eapply compile_verified_tile_decoded_exact_no_premises; exact Hc.
Qed.

Theorem compile_verified_tile_stage_exact_no_premises :
  forall target session handle sched art,
    compile_verified_tile_stage target session handle "exact"%string sched = Some art ->
    cta_policy art = "exact"%string /\ cta_premises art = [].
Proof.
  intros target session handle sched art Hc.
  eapply compile_verified_tile_decoded_exact_no_premises; exact Hc.
Qed.

(** ** 4. SourceApi & ByteMemory Bridge Lemmas *)

Local Lemma nth_error_attach_arguments : forall params values arguments pos sid ty,
  attach_arguments params values = Returned arguments ->
  nth_error params pos = Some (sid, ty) ->
  exists arg,
    nth_error arguments pos = Some arg /\
    argument_identity arg = sid /\
    argument_type arg = ty /\
    nth_error values pos = Some (argument_binding arg).
Proof.
  induction params as [|[p_id p_ty] prest IH]; intros [|v vrest] arguments pos sid ty Hatt Hnth;
    cbn in Hatt; try discriminate.
  - destruct pos; cbn in Hnth; discriminate.
  - destruct (attach_arguments prest vrest) as [tail|r| |r|r] eqn:Et;
      cbn [bind_execution] in Hatt; try discriminate.
    injection Hatt as <-.
    destruct pos as [|pos']; cbn in Hnth.
    + injection Hnth as -> ->.
      eexists; repeat split; reflexivity.
    + exact (IH vrest tail pos' sid ty Et Hnth).
Qed.

Lemma attach_arguments_params_well_typed : forall iw cfg params schema values entries arguments,
  NoDup (map fst params) ->
  input_contract_valid iw cfg (map snd params) schema values entries ->
  attach_arguments params values = Returned arguments ->
  params_well_typed_in_renv iw params (argument_environment arguments).
Proof.
  intros iw cfg params schema values entries arguments Hnd Hic Hatt pos sid ty Hnth.
  destruct (nth_error_attach_arguments params values arguments pos sid ty Hatt Hnth)
    as [arg [Harg [Hid [Hty Hval]]]].
  pose proof (attach_arguments_exact params values arguments Hatt) as [Hsig _].
  assert (Hnd_ids : NoDup (argument_ids arguments)).
  { unfold argument_ids.
    replace (map argument_identity arguments) with (map fst (argument_signature arguments))
      by (unfold argument_signature; rewrite map_map; reflexivity).
    rewrite Hsig. exact Hnd. }
  pose proof (lookup_argument_member arguments arg Hnd_ids (nth_error_In _ _ Harg)) as Hlu.
  rewrite Hid in Hlu.
  assert (Hnth_ty : nth_error (map snd params) pos = Some ty).
  { rewrite nth_error_map, Hnth; reflexivity. }
  pose proof (input_contract_argument_type iw cfg (map snd params) schema values entries pos ty (argument_binding arg) Hic Hnth_ty Hval) as Hchk.
  pose proof (input_contract_caller_binding iw cfg (map snd params) schema values entries pos (argument_binding arg) Hic Hval) as Hcb.
  exists (argument_binding arg).
  split; [exact Hlu | split; [exact Hchk|]].
  intros fmt Hpoison. rewrite Hpoison in Hcb. cbn [caller_binding_valid] in Hcb. exact Hcb.
Qed.

Local Lemma eval_runtime_memref_load_alloc_equiv :
  forall iw cfg ctx m1 m2 fmt view idx,
    (match m1 (view_allocation view), m2 (view_allocation view) with
     | None, None => True
     | Some a, Some b => allocation_equiv a b
     | _, _ => False
     end) ->
    eval_runtime_memref_load iw cfg ctx m1 (FloatingMemrefBinding fmt view) idx =
    eval_runtime_memref_load iw cfg ctx m2 (FloatingMemrefBinding fmt view) idx.
Proof.
  intros iw cfg ctx m1 m2 fmt view idx Heq.
  rewrite !runtime_load_erasure_equation.
  cbn [runtime_view_check runtime_view_layout].
  destruct (typed_view_check _); [|reflexivity].
  unfold eval_memref_load.
  assert (Hadm : admit_descriptor iw cfg m1 view = admit_descriptor iw cfg m2 view).
  { unfold admit_descriptor.
    destruct (descriptor_shape_check iw view); [|reflexivity].
    destruct (m1 (view_allocation view)) as [a|], (m2 (view_allocation view)) as [b|];
      try contradiction; [|reflexivity].
    destruct Heq as [Hh _].
    destruct a as [ad ab asz al ar aw ac], b as [bd bb bsz bl br bw bc].
    unfold allocation_header in Hh; cbn in Hh; inversion Hh; subst.
    unfold allocation_validb, descriptor_allocation_check; cbn; reflexivity. }
  rewrite Hadm.
  destruct (admit_descriptor iw cfg m2 view) as [[]|r| |r|r]; cbn [bind_execution]; try reflexivity.
  destruct (resolve_memref_access iw view idx) as [off|r| |r|r]; cbn [bind_execution]; try reflexivity.
  unfold eval_byte_load.
  destruct (m1 (view_allocation view)) as [a|], (m2 (view_allocation view)) as [b|];
    try contradiction; [|reflexivity].
  destruct Heq as [Hh Hcells].
  destruct (allocation_header_checks cfg ctx ReadAccess off (view_element view) a b Hh) as [Hv Hac].
  rewrite Hv, Hac.
  destruct (allocation_validb cfg b); [|reflexivity].
  destruct (byte_access_check cfg ctx ReadAccess b off (view_element view)); [|reflexivity].
  rewrite (read_bytes_extensional (storage_bytes (view_element view))
             (allocation_cells a) (allocation_cells b) off); [reflexivity|].
  intros k _; apply Hcells.
Qed.

Lemma hbm_mem_state_rel_byte_memory_equiv :
  forall iw cfg ctx renv m1 m2 hbm decls bufs,
    byte_memory_equiv m1 m2 ->
    hbm_mem_state_rel iw cfg ctx renv m1 hbm decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv m2 hbm decls bufs.
Proof.
  intros iw cfg ctx renv m1 m2 hbm decls bufs Heq Hrel.
  constructor;
    try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  eapply Forall2_impl; [|exact (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel)].
  intros decl pbi [Hid [Hnm [Hdt Hrest]]].
  repeat split; try assumption.
  destruct (hbm_decl_shape decl) as [rows cols].
  destruct Hrest as [Hr [Hc [Hprod [view [Hview [Hext [Hstr Hload]]]]]]].
  repeat split; try assumption.
  exists view; repeat split; try assumption.
  intros r c Hrl Hcl.
  rewrite <- (eval_runtime_memref_load_alloc_equiv iw cfg ctx m1 m2 (pbi_format pbi) view
                [Bits Index (Z.of_nat (r * cols + c))] (Heq (view_allocation view))).
  apply Hload; assumption.
Qed.

Lemma hbm_mem_state_rel_caller_result :
  forall iw cfg ctx params schema values entries arguments final_mem hbm decls,
    NoDup (map fst params) ->
    input_contract_valid iw cfg (map snd params) schema values entries ->
    attach_arguments params values = Returned arguments ->
    hbm_mem_state_rel iw cfg ctx (argument_environment arguments) final_mem hbm
      decls (extract_param_bufs params) ->
    hbm_mem_state_rel iw cfg ctx (argument_environment arguments)
      (caller_result (serial_input values entries) final_mem) hbm
      decls (extract_param_bufs params).
Proof.
  intros iw cfg ctx params schema values entries arguments final_mem hbm decls
         Hnd Hic Hatt Hrel.
  assert (Hviews_in : forall pbi view,
            In pbi (extract_param_bufs params) ->
            argument_environment arguments (pbi_ssa_id pbi) =
              Some (FloatingMemrefBinding (pbi_format pbi) view) ->
            existsb (fun entry => Nat.eqb (view_allocation view) (entry_identity entry)) entries = true).
  { intros pbi view Hin Hlu.
    destruct (extract_param_bufs_sound params pbi Hin) as [_ [cs Hnth]].
    destruct (nth_error_attach_arguments params values arguments (pbi_pos pbi)
                (pbi_ssa_id pbi) (FloatingMemrefType (pbi_format pbi) cs) Hatt Hnth)
      as [arg [Harg [Hid [Hty Hval]]]].
    pose proof (attach_arguments_exact params values arguments Hatt) as [Hsig _].
    assert (Hnd_ids : NoDup (argument_ids arguments)).
    { unfold argument_ids.
      replace (map argument_identity arguments) with (map fst (argument_signature arguments))
        by (unfold argument_signature; rewrite map_map; reflexivity).
      rewrite Hsig. exact Hnd. }
    pose proof (lookup_argument_member arguments arg Hnd_ids (nth_error_In _ _ Harg)) as Hlu2.
    rewrite Hid in Hlu2. rewrite Hlu2 in Hlu. injection Hlu as Hbind.
    pose proof (input_contract_caller_binding iw cfg (map snd params) schema values entries
                  (pbi_pos pbi) (argument_binding arg) Hic Hval) as Hcb.
    rewrite Hbind in Hcb.
    destruct Hcb as [_ [_ [alloc [Hlm _]]]].
    destruct (lookup_allocation_entry _ _ _ Hlm) as [entry [Hmem [Heid _]]].
    apply existsb_exists. exists entry. split; [exact Hmem | apply Nat.eqb_eq; symmetry; exact Heid]. }
  constructor;
    try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  pose proof (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel) as Hfa.
  assert (Himpl : forall ds bs,
            Forall2 (hbm_buf_corresponds iw cfg ctx (argument_environment arguments) final_mem hbm) ds bs ->
            (forall b, In b bs -> In b (extract_param_bufs params)) ->
            Forall2 (hbm_buf_corresponds iw cfg ctx (argument_environment arguments)
                       (caller_result (serial_input values entries) final_mem) hbm) ds bs).
  { intros ds bs Hcur; induction Hcur as [|d b ds' bs' Hc Htl IH]; intro Hsub; constructor.
    - destruct Hc as [Hid [Hnm [Hdt Hrest]]].
      repeat split; try assumption.
      destruct (hbm_decl_shape d) as [rows cols].
      destruct Hrest as [Hr [Hc [Hprod [view [Hview [Hext [Hstr Hload]]]]]]].
      repeat split; try assumption.
      exists view; repeat split; try assumption.
      intros r c Hrl Hcl.
      assert (Hin_b : In b (extract_param_bufs params)) by (apply Hsub; left; reflexivity).
      pose proof (Hviews_in b view Hin_b Hview) as Hpres.
      assert (Halloc_eq : match final_mem (view_allocation view),
                                caller_result (serial_input values entries) final_mem (view_allocation view) with
                          | None, None => True
                          | Some a, Some b0 => allocation_equiv a b0
                          | _, _ => False
                          end).
      { unfold caller_result; cbn [serial_input input_caller]; rewrite Hpres.
        destruct (final_mem (view_allocation view)); [apply allocation_equiv_refl | exact I]. }
      rewrite <- (eval_runtime_memref_load_alloc_equiv iw cfg ctx final_mem
                    (caller_result (serial_input values entries) final_mem)
                    (pbi_format b) view [Bits Index (Z.of_nat (r * cols + c))] Halloc_eq).
      apply Hload; assumption.
    - apply IH; intros x Hx; apply Hsub; right; exact Hx. }
  exact (Himpl decls (extract_param_bufs params) Hfa (fun _ H => H)).
Qed.

Lemma source_api_serial_stage_bridge :
  forall target (session : source_session target) (handle : source_handle target session)
         checked values entries,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    source_api_input_check target session handle values entries = true ->
    exists arguments final_mem,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      let fuel := source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)) in
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      params_well_typed_in_renv iw (decoded_function_parameters fn) (argument_environment arguments) /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      eval_region_in_context fuel iw cfg ctx ReturnExit []
        (decoded_body (decoded_function_region fn)) (argument_environment arguments) (listed_memory entries) =
        Returned ([], final_mem) /\
      source_stage_outcome _ _ _ _ (stage_checked _ _ _ _ _ handle)
        (serial_input values entries) (caller_result (serial_input values entries) final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem).
Proof.
  intros target session handle checked values entries Hser Hcheck.
  destruct (source_api_execute_total target session handle values entries Hcheck) as [final_mem Hexec].
  pose proof (source_api_execute_outcome target session handle values entries final_mem Hexec) as Hout_cur.
  destruct (source_api_checked_input_contract target session handle values entries Hcheck) as [Hi Hglob].
  assert (Hcallers_cur : source_stage_callers _ _ _ _ (stage_checked _ _ _ _ _ handle) (serial_input values entries)).
  { exists values, entries; split; [reflexivity | split; assumption]. }
  assert (Hcallers_orig : source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session))
                            (serial_input values entries)).
  { apply (proj2 (source_stage_same_signature _ _ _ _ _
                    (SerialSourceStage (session_admission _ session))
                    (stage_checked _ _ _ _ _ handle)
                    (stage_parameters _ _ _ _ _ handle)
                    (serial_input values entries))).
    exact Hcallers_cur. }
  pose proof (stage_refinement _ _ _ _ _ handle (serial_input values entries)
                (caller_result (serial_input values entries) final_mem) Hcallers_orig Hout_cur) as Hout_orig.
  assert (Hev_unfold : source_api_execute target session handle values entries = Returned ([], final_mem))
    by exact Hexec.
  unfold source_api_execute, source_api_run in Hev_unfold.
  rewrite Hcheck, Hser in Hev_unfold.
  destruct (attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage checked)) values)
    as [arguments|r| |r|r] eqn:Hatt; try discriminate.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
    as [_ [Hnd _]].
  assert (Hpwt : params_well_typed_in_renv (source_contract_index target)
                   (decoded_function_parameters (checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)))
                   (argument_environment arguments)).
  { rewrite Hser in Hi |- *.
    eapply attach_arguments_params_well_typed; [exact Hnd | exact Hi | exact Hatt]. }
  exists arguments, final_mem.
  split; [rewrite Hser; exact Hatt|].
  split; [exact Hpwt|].
  split; [exact Hexec|].
  split; [rewrite Hser; exact Hev_unfold|].
  split; [exact Hout_cur|].
  exact (proj1 (source_stage_outcome_spec _ _ _ _ (SerialSourceStage (session_admission _ session)) _ _) Hout_orig).
Qed.

(** ** 4b. NKI [hbm_alloc_frame] Transport, Output-Cell Coverage, & In-Bounds Framing *)

Local Lemma hbm_mem_state_rel_inbounds_frame :
  forall iw cfg ctx renv mem hbm1 hbm2 decls bufs,
    (forall d, In d decls ->
       let '(rows, cols) := hbm_decl_shape d in
       forall r c, (r < rows)%nat -> (c < cols)%nat ->
         hbm1 (thd_name d) r c = hbm2 (thd_name d) r c) ->
    hbm_mem_state_rel iw cfg ctx renv mem hbm1 decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv mem hbm2 decls bufs.
Proof.
  intros iw cfg ctx renv mem hbm1 hbm2 decls bufs Heq Hrel.
  constructor;
    try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  assert (Hgo : forall ds bs,
            (forall d, In d ds ->
               let '(rows, cols) := hbm_decl_shape d in
               forall r c, (r < rows)%nat -> (c < cols)%nat ->
                 hbm1 (thd_name d) r c = hbm2 (thd_name d) r c) ->
            Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm1) ds bs ->
            Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm2) ds bs).
  { intros ds bs Hsub Hfa. induction Hfa as [|d b ds' bs' Hc Htl IH]; constructor.
    - destruct Hc as [Hid [Hnm [Hdt Hrest]]].
      repeat split; try assumption.
      specialize (Hsub d (or_introl eq_refl)).
      destruct (hbm_decl_shape d) as [rows cols].
      destruct Hrest as [Hr [Hc [Hprod [view [Hview [Hext [Hstr Hload]]]]]]].
      repeat split; try assumption.
      exists view; repeat split; try assumption.
      intros r c Hrl Hcl.
      rewrite <- (Hsub r c Hrl Hcl).
      apply Hload; assumption.
    - apply IH; intros d0 Hd0; apply Hsub; right; exact Hd0. }
  exact (Hgo decls bufs Heq (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel)).
Qed.

Local Lemma hbm_mem_state_budget_rel_inbounds_frame :
  forall iw cfg ctx renv mem hbm1 hbm2 budget_fn decls bufs,
    (forall d, In d decls ->
       let '(rows, cols) := hbm_decl_shape d in
       forall r c, (r < rows)%nat -> (c < cols)%nat ->
         hbm1 (thd_name d) r c = hbm2 (thd_name d) r c) ->
    hbm_mem_state_budget_rel iw cfg ctx renv mem hbm1 budget_fn decls bufs ->
    hbm_mem_state_budget_rel iw cfg ctx renv mem hbm2 budget_fn decls bufs.
Proof.
  intros iw cfg ctx renv mem hbm1 hbm2 budget_fn decls bufs Heq Hrel.
  constructor;
    try exact (hmsbr_non_aliasing _ _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsbr_pos_nodup _ _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsbr_names_nodup _ _ _ _ _ _ _ _ _ Hrel).
  assert (Hgo : forall ds bs,
            (forall d, In d ds ->
               let '(rows, cols) := hbm_decl_shape d in
               forall r c, (r < rows)%nat -> (c < cols)%nat ->
                 hbm1 (thd_name d) r c = hbm2 (thd_name d) r c) ->
            Forall2 (hbm_buf_budget_corresponds iw cfg ctx renv mem hbm1 budget_fn) ds bs ->
            Forall2 (hbm_buf_budget_corresponds iw cfg ctx renv mem hbm2 budget_fn) ds bs).
  { intros ds bs Hsub Hfa. induction Hfa as [|d b ds' bs' Hc Htl IH]; constructor.
    - destruct Hc as [Hid [Hnm [Hdt Hrest]]].
      repeat split; try assumption.
      specialize (Hsub d (or_introl eq_refl)).
      destruct (hbm_decl_shape d) as [rows cols].
      destruct Hrest as [Hr [Hc [Hprod [view [Hview [Hext [Hstr Hload]]]]]]].
      repeat split; try assumption.
      exists view; repeat split; try assumption.
      intros r c Hrl Hcl.
      destruct (Hload r c Hrl Hcl) as [src_raw [Hld Hbud]].
      exists src_raw; split; [exact Hld|].
      rewrite <- (Hsub r c Hrl Hcl); exact Hbud.
    - apply IH; intros d0 Hd0; apply Hsub; right; exact Hd0. }
  exact (Hgo decls bufs Heq (hmsbr_corresponds _ _ _ _ _ _ _ _ _ Hrel)).
Qed.

Local Definition hbm_agree_outside (D : string -> nat -> nat -> Prop)
    (s1 s2 : tile_exec_state) : Prop :=
  (forall v, tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, ~ D nm r c -> tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

Local Lemma hbm_agree_outside_weaken : forall (D1 D2 : string -> nat -> nat -> Prop) s1 s2,
  (forall nm r c, D1 nm r c -> D2 nm r c) ->
  hbm_agree_outside D1 s1 s2 ->
  hbm_agree_outside D2 s1 s2.
Proof.
  intros D1 D2 s1 s2 Hsub [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; try assumption.
  intros nm r c Hnd. apply H3. intro Hd1. apply Hnd, Hsub, Hd1.
Qed.

Local Lemma hbm_alloc_frame_to_agree_outside : forall alloc_nms tst0 st0_alloc,
  hbm_alloc_frame alloc_nms tst0 st0_alloc ->
  hbm_agree_outside (fun nm _ _ => In nm alloc_nms) st0_alloc tst0.
Proof.
  intros alloc_nms tst0 st0_alloc [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; intros; symmetry; auto.
Qed.

Local Definition tile_ref_hbm_read_avoidb (skip : list string) (r : tile_ref) : bool :=
  match tr_id r with
  | TbrHbm _ nm | TbrScalarParam _ nm => negb (existsb (String.eqb nm) skip)
  | TbrTile _ _ | TbrAccum _ _ => true
  end.

Local Definition tile_scalar_hbm_read_avoidb (skip : list string) (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => tile_ref_hbm_read_avoidb skip r
  | _ => true
  end.

Local Fixpoint tile_stmt_hbm_reads_avoidb (skip : list string) (st : tile_stmt) {struct st} : bool :=
  let fix go (xs : list tile_stmt) {struct xs} : bool :=
    match xs with [] => true | s :: r => tile_stmt_hbm_reads_avoidb skip s && go r end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => true
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb && go eb
  | TsHbmLoad _ src _ _ _ | TsHbmStore _ src _ _
  | TsTranspose _ _ _ src _ _ _ _ | TsRowReduce _ src _ _ _ _
  | TsBroadcastRow _ src _ _ _ | TsElemUnaryExact _ src _ _ _ =>
      tile_ref_hbm_read_avoidb skip src
  | TsContraction _ acc_ref lhs rhs _ _ _ _ _ _ =>
      tile_ref_hbm_read_avoidb skip lhs &&
      tile_ref_hbm_read_avoidb skip rhs &&
      tile_ref_hbm_read_avoidb skip acc_ref
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with Some sc => tile_scalar_hbm_read_avoidb skip sc | None => true end
  | TsElemBinary _ lhs rhs _ _ =>
      tile_ref_hbm_read_avoidb skip lhs && tile_ref_hbm_read_avoidb skip rhs
  | TsElemScalar _ src _ c0 op1_opt _ _ =>
      tile_ref_hbm_read_avoidb skip src &&
      tile_scalar_hbm_read_avoidb skip c0 &&
      match op1_opt with Some (_, c1) => tile_scalar_hbm_read_avoidb skip c1 | None => true end
  | TsFillScalar _ c0 _ => tile_scalar_hbm_read_avoidb skip c0
  | TsElemLut _ src _ sc_opt _ _ _ =>
      tile_ref_hbm_read_avoidb skip src &&
      match sc_opt with Some sc => tile_scalar_hbm_read_avoidb skip sc | None => true end
  | TsActReduce _ src _ bias_opt _ _ _ _ =>
      tile_ref_hbm_read_avoidb skip src &&
      match bias_opt with Some b => tile_ref_hbm_read_avoidb skip b | None => true end
  | TsCausalMask _ src _ _ fv =>
      tile_ref_hbm_read_avoidb skip src && tile_scalar_hbm_read_avoidb skip fv
  | TsAffineScan _ a_ref b_ref init_ref _ _ _ _ =>
      tile_ref_hbm_read_avoidb skip a_ref &&
      tile_ref_hbm_read_avoidb skip b_ref &&
      tile_ref_hbm_read_avoidb skip init_ref
  end.

Local Definition tile_stmts_hbm_reads_avoidb (skip : list string) (ss : list tile_stmt) : bool :=
  forallb (tile_stmt_hbm_reads_avoidb skip) ss.

Local Definition tile_ref_no_hbm_b (r : tile_ref) : bool :=
  match tr_id r with
  | TbrTile _ _ | TbrAccum _ _ => true
  | TbrHbm _ _ | TbrScalarParam _ _ => false
  end.

Local Definition tile_scalar_no_hbm_b (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => tile_ref_no_hbm_b r
  | _ => true
  end.

Local Fixpoint tile_stmt_only_load_reads_hbmb (st : tile_stmt) {struct st} : bool :=
  let fix go (xs : list tile_stmt) {struct xs} : bool :=
    match xs with [] => true | s :: r => tile_stmt_only_load_reads_hbmb s && go r end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => true
  | TsHbmLoad _ src _ _ _ => is_hbm_refb src
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb && go eb
  | TsHbmStore _ src _ _ | TsTranspose _ _ _ src _ _ _ _
  | TsRowReduce _ src _ _ _ _ | TsBroadcastRow _ src _ _ _
  | TsElemUnaryExact _ src _ _ _ => tile_ref_no_hbm_b src
  | TsContraction _ acc_ref lhs rhs _ _ _ _ _ _ =>
      tile_ref_no_hbm_b lhs && tile_ref_no_hbm_b rhs && tile_ref_no_hbm_b acc_ref
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with Some sc => tile_scalar_no_hbm_b sc | None => true end
  | TsElemBinary _ lhs rhs _ _ => tile_ref_no_hbm_b lhs && tile_ref_no_hbm_b rhs
  | TsElemScalar _ src _ c0 op1_opt _ _ =>
      tile_ref_no_hbm_b src && tile_scalar_no_hbm_b c0 &&
      match op1_opt with Some (_, c1) => tile_scalar_no_hbm_b c1 | None => true end
  | TsFillScalar _ c0 _ => tile_scalar_no_hbm_b c0
  | TsElemLut _ src _ sc_opt _ _ _ =>
      tile_ref_no_hbm_b src &&
      match sc_opt with Some sc => tile_scalar_no_hbm_b sc | None => true end
  | TsActReduce _ src _ bias_opt _ _ _ _ =>
      tile_ref_no_hbm_b src &&
      match bias_opt with Some b => tile_ref_no_hbm_b b | None => true end
  | TsCausalMask _ src _ _ fv => tile_ref_no_hbm_b src && tile_scalar_no_hbm_b fv
  | TsAffineScan _ a_ref b_ref init_ref _ _ _ _ =>
      tile_ref_no_hbm_b a_ref && tile_ref_no_hbm_b b_ref && tile_ref_no_hbm_b init_ref
  end.

Local Definition tile_stmts_only_load_reads_hbmb (ss : list tile_stmt) : bool :=
  forallb tile_stmt_only_load_reads_hbmb ss.

Local Definition tile_slice_const_range (s : tile_slice) : option (nat * nat) :=
  match s with
  | TisIndex e =>
      match tix_eval_const e with
      | Some z => if (0 <=? z)%Z then Some (Z.to_nat z, 1%nat) else None
      | None => None
      end
  | TisRange lo hi =>
      match tix_eval_const lo, tix_eval_const hi with
      | Some l, Some h =>
          if (0 <=? l)%Z && (l <=? h)%Z then Some (Z.to_nat l, Z.to_nat (h - l))
          else None
      | _, _ => None
      end
  end.

Local Definition tile_stmt_const_hbm_write_cellb (st : tile_stmt) (nm : string) (r c : nat) : bool :=
  match st with
  | TsHbmStore dst _ p f =>
      match tr_id dst with
      | TbrHbm _ dnm =>
          String.eqb dnm nm &&
          match tr_slices dst with
          | [] => (r <? p)%nat && (c <? Nat.max 1%nat f)%nat
          | [s_r; s_c] =>
              match tile_slice_const_range s_r, tile_slice_const_range s_c with
              | Some (r0, rl), Some (c0, cl) =>
                  (r0 <=? r)%nat && (r <? r0 + rl)%nat &&
                  (c0 <=? c)%nat && (c <? c0 + cl)%nat
              | _, _ => false
              end
          | _ => false
          end
      | _ => false
      end
  | _ => false
  end.

Local Definition tile_stmts_const_hbm_writes_cellb (ss : list tile_stmt) (nm : string) (r c : nat) : bool :=
  existsb (fun st => tile_stmt_const_hbm_write_cellb st nm r c) ss.

Local Definition tile_ref_unslicedb (r : tile_ref) : bool :=
  match tr_slices r with [] => true | _ => false end.

Local Definition tile_stmt_compute_dst_unslicedb (st : tile_stmt) : bool :=
  match st with
  | TsAccumDrain dst _ _ _ _ _ _ | TsRowReduce dst _ _ _ _ _
  | TsElemBinary dst _ _ _ _ | TsElemScalar dst _ _ _ _ _ _
  | TsElemLut dst _ _ _ _ _ _ | TsElemUnaryExact dst _ _ _ _ =>
      tile_ref_unslicedb dst
  | TsActReduce dst _ _ _ _ red_dst _ _ =>
      tile_ref_unslicedb dst && tile_ref_unslicedb red_dst
  | _ => true
  end.

Local Definition tile_stmts_compute_dst_unslicedb (ss : list tile_stmt) : bool :=
  forallb tile_stmt_compute_dst_unslicedb ss.

Local Lemma tile_stmts_const_hbm_writes_cellb_app : forall s1 s2 nm r c,
  tile_stmts_const_hbm_writes_cellb (app s1 s2) nm r c =
  tile_stmts_const_hbm_writes_cellb s1 nm r c || tile_stmts_const_hbm_writes_cellb s2 nm r c.
Proof.
  intros s1 s2 nm r c. unfold tile_stmts_const_hbm_writes_cellb. apply existsb_app.
Qed.

Local Lemma tile_slice_const_range_sound : forall env pid s off len,
  tile_slice_const_range s = Some (off, len) ->
  eval_slice_axis env pid s = Some (off, len).
Proof.
  intros env pid [e | lo hi] off len H; cbn in H |- *.
  - destruct (tix_eval_const e) as [z|] eqn:Ez; [|discriminate].
    rewrite (tix_eval_const_sound env pid e z Ez). exact H.
  - destruct (tix_eval_const lo) as [l|] eqn:El; [|discriminate].
    destruct (tix_eval_const hi) as [h|] eqn:Eh; [|discriminate].
    rewrite (tix_eval_const_sound env pid lo l El), (tix_eval_const_sound env pid hi h Eh). exact H.
Qed.

Local Lemma tile_slice_const_range_nat : forall off len,
  tile_slice_const_range (TisRange (TixConst (Z.of_nat off)) (TixConst (Z.of_nat (off + len)))) =
  Some (off, len).
Proof.
  intros off len. cbn [tile_slice_const_range tix_eval_const].
  assert (H0 : (0 <=? Z.of_nat off)%Z = true) by (apply Z.leb_le; lia).
  assert (H1 : (Z.of_nat off <=? Z.of_nat (off + len))%Z = true) by (apply Z.leb_le; lia).
  rewrite H0, H1. cbn [andb].
  f_equal; f_equal; lia.
Qed.

Local Lemma tile_ref_no_hbm_to_avoid : forall skip r,
  tile_ref_no_hbm_b r = true -> tile_ref_hbm_read_avoidb skip r = true.
Proof.
  intros skip [id sls] H; destruct id; cbn in *; try discriminate; reflexivity.
Qed.

Local Lemma tile_scalar_no_hbm_to_avoid : forall skip sc,
  tile_scalar_no_hbm_b sc = true -> tile_scalar_hbm_read_avoidb skip sc = true.
Proof.
  intros skip [| | |r] H; cbn in *; try reflexivity; apply tile_ref_no_hbm_to_avoid; exact H.
Qed.

Local Lemma tile_stmt_hbm_reads_avoidb_go_eq : forall skip xs,
  (fix go (l : list tile_stmt) : bool :=
     match l with [] => true | s :: r => tile_stmt_hbm_reads_avoidb skip s && go r end) xs =
  tile_stmts_hbm_reads_avoidb skip xs.
Proof.
  intros skip xs; induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma tile_stmt_only_load_go_eq : forall xs,
  (fix go (l : list tile_stmt) : bool :=
     match l with [] => true | s :: r => tile_stmt_only_load_reads_hbmb s && go r end) xs =
  tile_stmts_only_load_reads_hbmb xs.
Proof.
  induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma tile_stmt_hbm_read_names_go_eq : forall xs,
  (fix go (l : list tile_stmt) : list string :=
     match l with [] => [] | s :: r => app (tile_stmt_hbm_read_names s) (go r) end) xs =
  tile_stmts_hbm_read_names xs.
Proof.
  induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Fixpoint tile_stmt_only_load_to_avoid_disj (skip : list string) (st : tile_stmt) {struct st} :
  tile_stmt_only_load_reads_hbmb st = true ->
  tile_stmt_hbm_reads_disjointb skip st = true ->
  tile_stmt_hbm_reads_avoidb skip st = true.
Proof.
  destruct st; intros H1 H2; cbn in H1, H2 |- *; try reflexivity;
    try solve [repeat rewrite Bool.andb_true_iff in H1 |- *;
               repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat split;
               try apply tile_ref_no_hbm_to_avoid;
               try apply tile_scalar_no_hbm_to_avoid;
               assumption].
  - (* TsFor *)
    rewrite tile_stmt_only_load_go_eq in H1.
    rewrite tile_stmt_hbm_reads_avoidb_go_eq.
    unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb in *.
    induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H1 as [H1a H1b].
    apply Bool.andb_true_iff in H2 as [H2a H2b].
    rewrite (tile_stmt_only_load_to_avoid_disj skip hd H1a H2a), (IH H1b H2b); reflexivity.
  - (* TsIf *)
    rewrite !tile_stmt_only_load_go_eq in H1.
    rewrite !tile_stmt_hbm_reads_avoidb_go_eq.
    apply Bool.andb_true_iff in H1 as [H1t H1e].
    apply Bool.andb_true_iff in H2 as [H2t H2e].
    apply Bool.andb_true_iff; split; unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb in *.
    + clear H1e H2e else_b.
      induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in H1t as [H1a H1b]; apply Bool.andb_true_iff in H2t as [H2a H2b].
      rewrite (tile_stmt_only_load_to_avoid_disj skip hd H1a H2a), (IH H1b H2b); reflexivity.
    + clear H1t H2t then_b.
      induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in H1e as [H1a H1b]; apply Bool.andb_true_iff in H2e as [H2a H2b].
      rewrite (tile_stmt_only_load_to_avoid_disj skip hd H1a H2a), (IH H1b H2b); reflexivity.
  - (* TsHbmLoad *)
    unfold is_hbm_refb, tile_ref_hbm_read_avoidb in *.
    destruct (tr_id src); try discriminate; exact H2.
  - (* TsAccumDrain *)
    destruct scale_opt as [sc|]; [apply tile_scalar_no_hbm_to_avoid; exact H1 | reflexivity].
  - (* TsElemScalar *)
    apply Bool.andb_true_iff in H1 as [H1a H1b].
    apply Bool.andb_true_iff in H1a as [H1s H1c].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s), (tile_scalar_no_hbm_to_avoid skip c0 H1c).
    destruct op1_opt as [[? c1]|]; [apply tile_scalar_no_hbm_to_avoid; exact H1b | reflexivity].
  - (* TsElemLut *)
    apply Bool.andb_true_iff in H1 as [H1s H1o].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s).
    destruct scale_opt as [sc|]; [apply tile_scalar_no_hbm_to_avoid; exact H1o | reflexivity].
  - (* TsActReduce *)
    apply Bool.andb_true_iff in H1 as [H1s H1b].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s).
    destruct bias_opt as [b|]; [apply tile_ref_no_hbm_to_avoid; exact H1b | reflexivity].
Qed.

Local Lemma tile_stmts_only_load_to_avoid_disj : forall skip ss,
  tile_stmts_only_load_reads_hbmb ss = true ->
  tile_stmts_hbm_reads_disjointb skip ss = true ->
  tile_stmts_hbm_reads_avoidb skip ss = true.
Proof.
  intros skip ss. unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb, tile_stmts_hbm_reads_disjointb.
  induction ss as [|s rest IH]; cbn; [intros; reflexivity|].
  intros H1 H2.
  apply Bool.andb_true_iff in H1 as [H1a H1b].
  apply Bool.andb_true_iff in H2 as [H2a H2b].
  rewrite (tile_stmt_only_load_to_avoid_disj skip s H1a H2a), (IH H1b H2b); reflexivity.
Qed.

Local Fixpoint tile_stmt_only_load_to_avoid_read_names (skip : list string) (st : tile_stmt) {struct st} :
  tile_stmt_only_load_reads_hbmb st = true ->
  (forall nm, In nm skip -> ~ In nm (tile_stmt_hbm_read_names st)) ->
  tile_stmt_hbm_reads_avoidb skip st = true.
Proof.
  destruct st; intros H1 H2; cbn in H1, H2 |- *; try reflexivity;
    try solve [repeat rewrite Bool.andb_true_iff in H1 |- *;
               repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat split;
               try apply tile_ref_no_hbm_to_avoid;
               try apply tile_scalar_no_hbm_to_avoid;
               assumption].
  - (* TsFor *)
    rewrite tile_stmt_only_load_go_eq in H1.
    rewrite tile_stmt_hbm_reads_avoidb_go_eq.
    setoid_rewrite tile_stmt_hbm_read_names_go_eq in H2.
    unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb, tile_stmts_hbm_read_names in *.
    induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H1 as [H1a H1b].
    rewrite (tile_stmt_only_load_to_avoid_read_names skip hd H1a
               (fun nm Hnm Hin => H2 nm Hnm (in_or_app _ _ _ (or_introl Hin)))).
    rewrite (IH H1b (fun nm Hnm Hin => H2 nm Hnm (in_or_app _ _ _ (or_intror Hin)))).
    reflexivity.
  - (* TsIf *)
    rewrite !tile_stmt_only_load_go_eq in H1.
    rewrite !tile_stmt_hbm_reads_avoidb_go_eq.
    setoid_rewrite tile_stmt_hbm_read_names_go_eq in H2.
    apply Bool.andb_true_iff in H1 as [H1t H1e].
    apply Bool.andb_true_iff; split; unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb, tile_stmts_hbm_read_names in *.
    + assert (Ht2 : forall nm, In nm skip -> ~ In nm (flat_map tile_stmt_hbm_read_names then_b))
        by (intros nm Hnm Hin; exact (H2 nm Hnm (in_or_app _ _ _ (or_introl Hin)))).
      clear H1e H2 else_b.
      induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in H1t as [H1a H1b].
      rewrite (tile_stmt_only_load_to_avoid_read_names skip hd H1a
                 (fun nm Hnm Hin => Ht2 nm Hnm (in_or_app _ _ _ (or_introl Hin)))).
      rewrite (IH H1b (fun nm Hnm Hin => Ht2 nm Hnm (in_or_app _ _ _ (or_intror Hin)))).
      reflexivity.
    + assert (He2 : forall nm, In nm skip -> ~ In nm (flat_map tile_stmt_hbm_read_names else_b))
        by (intros nm Hnm Hin; exact (H2 nm Hnm (in_or_app _ _ _ (or_intror Hin)))).
      clear H1t H2 then_b.
      induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in H1e as [H1a H1b].
      rewrite (tile_stmt_only_load_to_avoid_read_names skip hd H1a
                 (fun nm Hnm Hin => He2 nm Hnm (in_or_app _ _ _ (or_introl Hin)))).
      rewrite (IH H1b (fun nm Hnm Hin => He2 nm Hnm (in_or_app _ _ _ (or_intror Hin)))).
      reflexivity.
  - (* TsHbmLoad *)
    unfold is_hbm_refb, tile_ref_hbm_read_avoidb in *.
    destruct (tr_id src); try discriminate.
    destruct (existsb (String.eqb name) skip) eqn:Ee; [|reflexivity].
    exfalso. apply existsb_exists in Ee as [x [Hx Heq]].
    apply String.eqb_eq in Heq; subst x.
    exact (H2 name Hx (or_introl eq_refl)).
  - (* TsAccumDrain *)
    destruct scale_opt as [sc|]; [apply tile_scalar_no_hbm_to_avoid; exact H1 | reflexivity].
  - (* TsElemScalar *)
    apply Bool.andb_true_iff in H1 as [H1a H1b].
    apply Bool.andb_true_iff in H1a as [H1s H1c].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s), (tile_scalar_no_hbm_to_avoid skip c0 H1c).
    destruct op1_opt as [[? c1]|]; [apply tile_scalar_no_hbm_to_avoid; exact H1b | reflexivity].
  - (* TsElemLut *)
    apply Bool.andb_true_iff in H1 as [H1s H1o].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s).
    destruct scale_opt as [sc|]; [apply tile_scalar_no_hbm_to_avoid; exact H1o | reflexivity].
  - (* TsActReduce *)
    apply Bool.andb_true_iff in H1 as [H1s H1b].
    rewrite (tile_ref_no_hbm_to_avoid skip src H1s).
    destruct bias_opt as [b|]; [apply tile_ref_no_hbm_to_avoid; exact H1b | reflexivity].
Qed.

Local Lemma tile_stmts_only_load_to_avoid_read_names : forall skip ss,
  tile_stmts_only_load_reads_hbmb ss = true ->
  (forall nm, In nm skip -> ~ In nm (tile_stmts_hbm_read_names ss)) ->
  tile_stmts_hbm_reads_avoidb skip ss = true.
Proof.
  intros skip ss. unfold tile_stmts_hbm_reads_avoidb, tile_stmts_only_load_reads_hbmb, tile_stmts_hbm_read_names.
  induction ss as [|s rest IH]; cbn; [intros; reflexivity|].
  intros H1 H2.
  apply Bool.andb_true_iff in H1 as [H1a H1b].
  rewrite (tile_stmt_only_load_to_avoid_read_names skip s H1a
             (fun nm Hnm Hin => H2 nm Hnm (in_or_app _ _ _ (or_introl Hin)))).
  rewrite (IH H1b (fun nm Hnm Hin => H2 nm Hnm (in_or_app _ _ _ (or_intror Hin)))).
  reflexivity.
Qed.

Local Lemma is_tile_refb_no_hbm : forall r,
  is_tile_refb r = true -> tile_ref_no_hbm_b r = true.
Proof.
  intros [id sls] H; destruct id; cbn in *; try discriminate; reflexivity.
Qed.

Local Lemma nki_scalar_space_okb_no_hbm : forall sc,
  nki_scalar_space_okb sc = true -> tile_scalar_no_hbm_b sc = true.
Proof.
  intros [| | |r] H; cbn in *; try reflexivity; apply is_tile_refb_no_hbm; exact H.
Qed.

Local Fixpoint lower_stmt_nki_idx_only_load_reads_hbm (pl : trn_tile_placement)
    (st : tile_stmt) {struct st} :
  forall idx res,
    lower_stmt_nki_idx pl idx st = Some res ->
    tile_stmt_only_load_reads_hbmb st = true.
Proof.
  destruct st; intros idx res H; cbn [lower_stmt_nki_idx tile_stmt_only_load_reads_hbmb] in H |- *;
    try reflexivity.
  - (* TsFor *)
    rewrite tile_stmt_only_load_go_eq.
    destruct (tix_no_zero_mulb lo && tix_no_zero_mulb hi && tix_no_zero_mulb step); cbn [negb] in H; [|discriminate].
    set (go := fix go (i : nat) (xs : list tile_stmt) {struct xs} : option (list nki_stmt * nat) :=
      match xs with
      | [] => Some ([], i)
      | s :: rest =>
          match lower_stmt_nki_idx pl i s with
          | None => None
          | Some (ys, i1) =>
              match go i1 rest with
              | None => None
              | Some (zs, i2) => Some (app ys zs, i2)
              end
          end
      end) in H.
    assert (Hgo : forall xs i r0, go i xs = Some r0 -> tile_stmts_only_load_reads_hbmb xs = true).
    { clear -lower_stmt_nki_idx_only_load_reads_hbm.
      unfold tile_stmts_only_load_reads_hbmb.
      induction xs as [|hd tl IH]; intros i r0 Hg; cbn in Hg |- *; [reflexivity|].
      destruct (lower_stmt_nki_idx pl i hd) as [[ys i1]|] eqn:E1; [|discriminate].
      destruct (go i1 tl) as [[zs i2]|] eqn:E2; [|discriminate].
      rewrite (lower_stmt_nki_idx_only_load_reads_hbm pl hd i _ E1), (IH i1 _ E2); reflexivity. }
    destruct (go idx body) as [[b' i']|] eqn:Eg; [|discriminate].
    exact (Hgo body idx _ Eg).
  - (* TsIf *)
    rewrite (tile_stmt_only_load_go_eq then_b), (tile_stmt_only_load_go_eq else_b).
    set (go := fix go (i : nat) (xs : list tile_stmt) {struct xs} : option (list nki_stmt * nat) :=
      match xs with
      | [] => Some ([], i)
      | s :: rest =>
          match lower_stmt_nki_idx pl i s with
          | None => None
          | Some (ys, i1) =>
              match go i1 rest with
              | None => None
              | Some (zs, i2) => Some (app ys zs, i2)
              end
          end
      end) in H.
    assert (Hgo : forall xs i r0, go i xs = Some r0 -> tile_stmts_only_load_reads_hbmb xs = true).
    { clear -lower_stmt_nki_idx_only_load_reads_hbm.
      unfold tile_stmts_only_load_reads_hbmb.
      induction xs as [|hd tl IH]; intros i r0 Hg; cbn in Hg |- *; [reflexivity|].
      destruct (lower_stmt_nki_idx pl i hd) as [[ys i1]|] eqn:E1; [|discriminate].
      destruct (go i1 tl) as [[zs i2]|] eqn:E2; [|discriminate].
      rewrite (lower_stmt_nki_idx_only_load_reads_hbm pl hd i _ E1), (IH i1 _ E2); reflexivity. }
    destruct (go idx then_b) as [[tb' i1]|] eqn:Et; [|discriminate].
    destruct tb'; [discriminate|].
    destruct (go i1 else_b) as [[eb' i2]|] eqn:Ee; [|discriminate].
    rewrite (Hgo then_b idx _ Et), (Hgo else_b i1 _ Ee); reflexivity.
  - (* TsHbmLoad *)
    destruct (is_hbm_refb src && is_tile_refb dst) eqn:E; cbn [negb] in H; [|discriminate].
    apply Bool.andb_true_iff in E as [Hs _]; exact Hs.
  - (* TsHbmStore *)
    destruct (is_hbm_refb dst && is_tile_refb src) eqn:E; [|discriminate].
    apply Bool.andb_true_iff in E as [_ Hs]; exact (is_tile_refb_no_hbm src Hs).
  - (* TsContraction *)
    destruct (is_tile_refb lhs && is_tile_refb rhs) eqn:E; cbn [negb] in H; [|discriminate].
    apply Bool.andb_true_iff in E as [Hl Hr].
    destruct (tile_ref_unsliced_accum_name acc_ref) eqn:Ea; [|discriminate].
    unfold tile_ref_unsliced_accum_name in Ea.
    rewrite (is_tile_refb_no_hbm lhs Hl), (is_tile_refb_no_hbm rhs Hr).
    unfold tile_ref_no_hbm_b; destruct (tr_id acc_ref); try discriminate; reflexivity.
  - (* TsAccumDrain *)
    destruct (is_tile_refb dst); cbn [negb] in H; [|discriminate].
    destruct scale_opt as [sc|]; [|reflexivity].
    destruct (use_se || negb (nki_scalar_space_okb sc)) eqn:E; [discriminate|].
    apply Bool.orb_false_iff in E as [_ En]; apply Bool.negb_false_iff in En.
    exact (nki_scalar_space_okb_no_hbm sc En).
  - (* TsTranspose *)
    destruct (is_tile_refb dst && is_tile_refb src && _ && _ && _ && _) eqn:E; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[[[[_ Hs] _] _] _] _].
    exact (is_tile_refb_no_hbm src Hs).
  - (* TsRowReduce *)
    destruct (is_tile_refb dst && is_tile_refb src && _ && _) eqn:E; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[[_ Hs] _] _].
    exact (is_tile_refb_no_hbm src Hs).
  - (* TsBroadcastRow *)
    destruct (Nat.eqb p 128%nat); cbn [negb] in H; [|discriminate].
    destruct (tile_ref_unsliced_tile_id_name dst) as [[? ?]|]; [|discriminate].
    destruct (tile_ref_unsliced_tile_id_name src) as [[? ?]|] eqn:Es; [|discriminate].
    unfold tile_ref_unsliced_tile_id_name in Es; unfold tile_ref_no_hbm_b.
    destruct (tr_id src); try discriminate; reflexivity.
  - (* TsElemBinary *)
    destruct (is_tile_refb dst && is_tile_refb lhs && is_tile_refb rhs) eqn:E; cbn [negb] in H; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[_ Hl] Hr].
    rewrite (is_tile_refb_no_hbm lhs Hl), (is_tile_refb_no_hbm rhs Hr); reflexivity.
  - (* TsElemScalar *)
    destruct (is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb c0) eqn:E; cbn [negb] in H; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[_ Hs] Hc0].
    rewrite (is_tile_refb_no_hbm src Hs), (nki_scalar_space_okb_no_hbm c0 Hc0).
    destruct op1_opt as [[op1 c1]|]; [|reflexivity].
    destruct op0; cbn [alu_nki] in H; try discriminate;
      (destruct (nki_scalar_space_okb c1) eqn:Ec1; cbn [negb] in H; [|discriminate];
       exact (nki_scalar_space_okb_no_hbm c1 Ec1)).
  - (* TsFillScalar *)
    destruct (is_tile_refb dst); cbn [negb] in H; [|discriminate].
    destruct c0; [reflexivity | reflexivity | reflexivity | discriminate].
  - (* TsElemLut *)
    destruct (is_tile_refb dst && is_tile_refb src && _) eqn:E; cbn [negb] in H; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[_ Hs] Ho].
    rewrite (is_tile_refb_no_hbm src Hs).
    destruct scale_opt as [sc|]; [exact (nki_scalar_space_okb_no_hbm sc Ho) | reflexivity].
  - (* TsElemUnaryExact *)
    destruct (is_tile_refb dst && is_tile_refb src) eqn:E; cbn [negb] in H; [|discriminate].
    apply Bool.andb_true_iff in E as [_ Hs]; exact (is_tile_refb_no_hbm src Hs).
  - (* TsActReduce *)
    destruct (is_tile_refb dst && is_tile_refb src && is_tile_refb red_dst && _) eqn:E; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[[_ Hs] _] Hb].
    rewrite (is_tile_refb_no_hbm src Hs).
    destruct bias_opt as [b|]; [exact (is_tile_refb_no_hbm b Hb) | reflexivity].
  - (* TsCausalMask *)
    destruct (is_tile_refb dst && is_tile_refb src && nki_scalar_space_okb on_false) eqn:E; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[_ Hs] Hf].
    rewrite (is_tile_refb_no_hbm src Hs), (nki_scalar_space_okb_no_hbm on_false Hf); reflexivity.
  - (* TsAffineScan *)
    destruct (is_tile_refb dst && is_tile_refb a_ref && is_tile_refb b_ref && is_tile_refb init_ref) eqn:E;
      cbn [negb] in H; [|discriminate].
    repeat rewrite Bool.andb_true_iff in E. destruct E as [[[_ Ha] Hb] Hi].
    rewrite (is_tile_refb_no_hbm a_ref Ha), (is_tile_refb_no_hbm b_ref Hb), (is_tile_refb_no_hbm init_ref Hi); reflexivity.
Qed.

Local Lemma lower_stmts_nki_idx_only_load_reads_hbm : forall pl ss idx res,
  lower_stmts_nki_idx pl idx ss = Some res ->
  tile_stmts_only_load_reads_hbmb ss = true.
Proof.
  intros pl ss; unfold tile_stmts_only_load_reads_hbmb; induction ss as [|s rest IH]; intros idx res H; cbn in H |- *; [reflexivity|].
  destruct (lower_stmt_nki_idx pl idx s) as [[ys i1]|] eqn:E1; [|discriminate].
  destruct (lower_stmts_nki_idx pl i1 rest) as [[zs i2]|] eqn:E2; [|discriminate].
  rewrite (lower_stmt_nki_idx_only_load_reads_hbm pl s idx _ E1), (IH i1 _ E2); reflexivity.
Qed.

Local Lemma compile_tile_program_to_artifact_nki_hbm_reads_avoid :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
    cta_backend art = "neuron-nki"%string ->
    tile_stmts_hbm_reads_avoidb
      (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) (tp_body tp) = true.
Proof.
  intros target pol tp pl art Hc Hbe.
  unfold compile_tile_program_to_artifact in Hc.
  destruct (tile_program_policy_okb pol tp); cbn [negb] in Hc; [|discriminate].
  destruct (nki_target_gen target) as [gen|], pl as [tpl|mpl]; try discriminate.
  - unfold lower_tile_program_to_nki in Hc.
    destruct (nki_synth_vars_freshb (tp_body tp) &&
              tile_program_nki_hbm_okb tp &&
              tile_stmts_drain_dst_alloced_okb (tp_body tp)) eqn:Hpre; cbn [negb] in Hc; [|discriminate].
    apply Bool.andb_true_iff in Hpre as [Hpre1 _].
    apply Bool.andb_true_iff in Hpre1 as [_ Hhbm_ok].
    unfold tile_program_nki_hbm_okb in Hhbm_ok.
    apply Bool.andb_true_iff in Hhbm_ok as [Hhbm_ok1 _].
    apply Bool.andb_true_iff in Hhbm_ok1 as [Hdisj _].
    destruct (lower_stmts_nki tpl (tp_body tp)) as [body'|] eqn:Elow; [|discriminate].
    unfold lower_stmts_nki in Elow.
    destruct (lower_stmts_nki_idx tpl 0%nat (tp_body tp)) as [res|] eqn:Eidx; [|discriminate].
    apply tile_stmts_only_load_to_avoid_disj; [|exact Hdisj].
    exact (lower_stmts_nki_idx_only_load_reads_hbm tpl (tp_body tp) 0%nat res Eidx).
  - destruct (mosaic_target_gen target); [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic _ tp mpl) as [mk|]; [|discriminate].
    unfold finalize_mosaic_artifact in Hc.
    destruct (mosaic_policy_okb pol (mk_body mk)); [|discriminate].
    destruct (emit_verified_mosaic_kernel target mk) as [[? ?]|]; [|discriminate].
    injection Hc as <-; cbn [cta_backend] in Hbe; discriminate.
Qed.

Local Lemma eval_tix_hbm_agree_outside : forall D s1 s2 e,
  hbm_agree_outside D s1 s2 ->
  eval_tix (tes_env s1) (tes_pid s1) e = eval_tix (tes_env s2) (tes_pid s2) e.
Proof.
  intros D s1 s2 e [Henv [Hpid _]].
  induction e; cbn; try reflexivity; try apply Henv; try (rewrite Hpid; reflexivity);
    repeat match goal with IH : eval_tix _ _ _ = _ |- _ => rewrite IH end; reflexivity.
Qed.

Local Lemma eval_tcond_hbm_agree_outside : forall D s1 s2 c,
  hbm_agree_outside D s1 s2 ->
  eval_tcond (tes_env s1) (tes_pid s1) c = eval_tcond (tes_env s2) (tes_pid s2) c.
Proof.
  intros D s1 s2 c Hag.
  induction c; cbn; [rewrite !(eval_tix_hbm_agree_outside D s1 s2 _ Hag); reflexivity
                    | | ];
    repeat match goal with IH : eval_tcond _ _ _ = _ |- _ => rewrite IH end; reflexivity.
Qed.

Local Lemma eval_slices_all_hbm_agree_outside : forall D s1 s2 sls,
  hbm_agree_outside D s1 s2 ->
  eval_slices_all (tes_env s1) (tes_pid s1) sls = eval_slices_all (tes_env s2) (tes_pid s2) sls.
Proof.
  intros D s1 s2 sls Hag.
  induction sls as [|s rest IH]; cbn; [reflexivity|].
  rewrite IH. destruct s as [e | lo hi]; cbn;
    rewrite !(eval_tix_hbm_agree_outside D s1 s2 _ Hag); reflexivity.
Qed.

Local Lemma eval_ref_read_hbm_agree_outside : forall skip D s1 s2 r g1,
  (forall nm r0 c0, D nm r0 c0 -> In nm skip) ->
  tile_ref_hbm_read_avoidb skip r = true ->
  hbm_agree_outside D s1 s2 ->
  eval_ref_read s1 r = Some g1 ->
  exists g2, eval_ref_read s2 r = Some g2 /\ forall i j, g1 i j = g2 i j.
Proof.
  intros skip D s1 s2 r g1 Hsub Hav Hag Hr1.
  destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  unfold eval_ref_read in *.
  rewrite <- (eval_slices_all_hbm_agree_outside D s1 s2 (tr_slices r)
                (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr))))))).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstride : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]).
  rewrite Hstride in Hr1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  injection Hr1 as <-.
  eexists. split; [reflexivity|].
  intros i j. cbv beta zeta.
  match goal with
  | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [|reflexivity]
  end.
  unfold tile_ref_hbm_read_avoidb in Hav.
  destruct (tr_id r) as [bid nm | tid nm | bank nm | pid nm]; cbn; auto.
  - apply Hhbm. intro Hd. specialize (Hsub nm (r0 + i)%nat (c0 + j)%nat Hd).
    apply Bool.negb_true_iff in Hav.
    assert (Hex : existsb (String.eqb nm) skip = true)
      by (apply existsb_exists; exists nm; split; [exact Hsub | apply String.eqb_refl]).
    congruence.
  - apply Hhbm. intro Hd. specialize (Hsub nm (r0 + i)%nat (c0 + j)%nat Hd).
    apply Bool.negb_true_iff in Hav.
    assert (Hex : existsb (String.eqb nm) skip = true)
      by (apply existsb_exists; exists nm; split; [exact Hsub | apply String.eqb_refl]).
    congruence.
Qed.

Local Lemma eval_ref_write_hbm_agree_outside : forall D s1 s2 r dims g1 g2 s1',
  hbm_agree_outside D s1 s2 ->
  (forall i j, g1 i j = g2 i j) ->
  eval_ref_write s1 r dims g1 = Some s1' ->
  exists s2', eval_ref_write s2 r dims g2 = Some s2' /\ hbm_agree_outside D s1' s2'.
Proof.
  intros D s1 s2 r dims g1 g2 s1' Hag Hg Hw1.
  destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  unfold eval_ref_write in *.
  rewrite <- (eval_slices_all_hbm_agree_outside D s1 s2 (tr_slices r)
                (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr))))))).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstride : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]).
  rewrite Hstride in Hw1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  destruct (tr_id r) as [bid nm | tid nm | bank nm | pid nm]; [| | |discriminate];
    injection Hw1 as <-; eexists;
    (split; [reflexivity|];
     repeat split; cbn; auto; intros nm' i j; try intro Hnd; unfold grid_map_set;
     destruct (String.eqb_spec nm' nm) as [<- | _]; auto; cbv beta zeta;
     match goal with
     | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; auto
     end).
Qed.

Local Lemma eval_ref_write_hbm_store_const_cells :
  forall D s1 s2 dst src p f g1 g2 s1',
    hbm_agree_outside D s1 s2 ->
    (forall i j, g1 i j = g2 i j) ->
    eval_ref_write s1 dst (Some (p, Nat.max 1%nat f)) g1 = Some s1' ->
    exists s2',
      eval_ref_write s2 dst (Some (p, Nat.max 1%nat f)) g2 = Some s2' /\
      hbm_agree_outside
        (fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb (TsHbmStore dst src p f) nm r c = false)
        s1' s2'.
Proof.
  intros D s1 s2 dst src p f g1 g2 s1' Hag Hg Hw1.
  destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  unfold eval_ref_write in *.
  rewrite <- (eval_slices_all_hbm_agree_outside D s1 s2 (tr_slices dst)
                (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr))))))).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices dst)) as [axs|] eqn:Eaxs; [|discriminate].
  assert (Hstride : ref_row_stride s1 (tr_id dst) = ref_row_stride s2 (tr_id dst))
    by (destruct (tr_id dst); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]).
  rewrite Hstride in Hw1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id dst)) 0%nat axs)
    as [[[r0 c0] rl_opt] cl_opt] eqn:Ewin.
  destruct (tr_id dst) as [bid dnm | tid dnm | bank dnm | pid dnm] eqn:Eid; [| | |discriminate];
    injection Hw1 as <-; eexists; (split; [reflexivity|]).
  - (* TbrHbm *)
    repeat split; cbn [hbm_set tes_env tes_pid tes_hbm tes_sbuf tes_psum tes_sbuf_dt tes_hbm_row_stride]; auto.
    intros nm r c Hnd.
    destruct (tile_stmt_const_hbm_write_cellb (TsHbmStore dst src p f) nm r c) eqn:Ew.
    + cbn [tile_stmt_const_hbm_write_cellb] in Ew. rewrite Eid in Ew.
      apply Bool.andb_true_iff in Ew as [Hnm Hsl].
      apply String.eqb_eq in Hnm; subst dnm.
      unfold grid_map_set; rewrite String.eqb_refl.
      destruct (tr_slices dst) as [|sr [|sc [|? ?]]] eqn:Esls; try discriminate.
      * cbn [eval_slices_all] in Eaxs; injection Eaxs as Haxs; subst axs.
        cbn [slices_2d_window_strided] in Ewin; injection Ewin as Hcl Hrl Hc0 Hr0; subst r0 c0 rl_opt cl_opt.
        apply Bool.andb_true_iff in Hsl as [Hr Hc].
        cbv beta iota zeta; cbn [Nat.leb Nat.add]; rewrite Hr;
        try change (match f with 0%nat => 1%nat | S m' => S m' end) with (Nat.max 1%nat f);
        rewrite Hc; cbn [andb]; apply Hg.
      * destruct (tile_slice_const_range sr) as [[r1 rl1]|] eqn:Er1; [|discriminate].
        destruct (tile_slice_const_range sc) as [[c1 cl1]|] eqn:Ec1; [|discriminate].
        cbn [eval_slices_all] in Eaxs.
        rewrite (tile_slice_const_range_sound _ _ sr r1 rl1 Er1) in Eaxs.
        rewrite (tile_slice_const_range_sound _ _ sc c1 cl1 Ec1) in Eaxs.
        injection Eaxs as Haxs; subst axs.
        cbn [slices_2d_window_strided] in Ewin; injection Ewin as Hcl Hrl Hc0 Hr0; subst r0 c0 rl_opt cl_opt.
        repeat rewrite Bool.andb_true_iff in Hsl.
        destruct Hsl as [[[Hr1 Hr2] Hc1] Hc2].
        cbv beta iota zeta; rewrite Hr1, Hr2, Hc1, Hc2; cbn [andb]; apply Hg.
    + assert (Hnd0 : ~ D nm r c) by (intro Hd; apply Hnd; split; [exact Hd | reflexivity]).
      unfold grid_map_set; destruct (String.eqb_spec nm dnm) as [<- | _]; [|apply Hhbm; exact Hnd0].
      cbv beta iota zeta.
      try change (match f with 0%nat => 1%nat | S m' => S m' end) with (Nat.max 1%nat f).
      match goal with
      | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [apply Hg | apply Hhbm; exact Hnd0]
      end.
  - (* TbrTile *)
    repeat split; cbn; auto.
    + intros nm r c Hnd. apply Hhbm. intro Hd; apply Hnd; split; [exact Hd|].
      cbn [tile_stmt_const_hbm_write_cellb]; rewrite Eid; reflexivity.
    + intros nm r c; unfold grid_map_set; destruct (String.eqb nm dnm); [|apply Hsbuf].
      cbv beta zeta; match goal with |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [apply Hg | apply Hsbuf] end.
  - (* TbrAccum *)
    repeat split; cbn; auto.
    + intros nm r c Hnd. apply Hhbm. intro Hd; apply Hnd; split; [exact Hd|].
      cbn [tile_stmt_const_hbm_write_cellb]; rewrite Eid; reflexivity.
    + intros nm r c; unfold grid_map_set; destruct (String.eqb nm dnm); [|apply Hpsum].
      cbv beta zeta; match goal with |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [apply Hg | apply Hpsum] end.
Qed.

Local Lemma eval_tile_scalar_hbm_agree_outside : forall hw skip D s1 s2 sc,
  (forall nm r c, D nm r c -> In nm skip) ->
  tile_scalar_hbm_read_avoidb skip sc = true ->
  hbm_agree_outside D s1 s2 ->
  eval_tile_scalar hw s1 sc = eval_tile_scalar hw s2 sc.
Proof.
  intros hw skip D s1 s2 sc Hsub Hav Hag.
  destruct sc; cbn in *; try reflexivity.
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1.
  - destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 ref g1 Hsub Hav Hag Hr1) as [g2 [Hr2 Hg]].
    rewrite Hr2, Hg; reflexivity.
  - destruct (eval_ref_read s2 ref) as [g2|] eqn:Hr2; [|reflexivity].
    assert (Hsym : hbm_agree_outside D s2 s1)
      by (destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]; repeat split; intros; symmetry; auto).
    destruct (eval_ref_read_hbm_agree_outside skip D s2 s1 ref g2 Hsub Hav Hsym Hr2) as [g1 [Hr1' _]].
    congruence.
Qed.

Local Lemma eval_tile_scalar_row_hbm_agree_outside : forall hw skip D s1 s2 sc f1,
  (forall nm r c, D nm r c -> In nm skip) ->
  tile_scalar_hbm_read_avoidb skip sc = true ->
  hbm_agree_outside D s1 s2 ->
  eval_tile_scalar_row hw s1 sc = Some f1 ->
  exists f2, eval_tile_scalar_row hw s2 sc = Some f2 /\ forall row, f1 row = f2 row.
Proof.
  intros hw skip D s1 s2 sc f1 Hsub Hav Hag H1.
  destruct sc; cbn in Hav, H1 |- *;
    try (destruct (thw_eval_int hw z) || destruct (thw_eval_sci hw mantissa exp10) ||
         destruct (thw_eval_ratio hw num den); [|discriminate];
         injection H1 as <-; eexists; split; [reflexivity | intro; reflexivity]).
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1; [|destruct (tr_id ref); discriminate].
  destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 ref g1 Hsub Hav Hag Hr1) as [g2 [Hr2 Hg]].
  rewrite Hr2; destruct (tr_id ref); injection H1 as <-; eexists; (split; [reflexivity | intro; apply Hg]).
Qed.

Local Lemma eval_tile_scalar_row_opt_hbm_agree_outside : forall hw skip D s1 s2 o f1,
  (forall nm r c, D nm r c -> In nm skip) ->
  (match o with Some sc => tile_scalar_hbm_read_avoidb skip sc | None => true end) = true ->
  hbm_agree_outside D s1 s2 ->
  eval_tile_scalar_row_opt hw s1 o = Some f1 ->
  exists f2, eval_tile_scalar_row_opt hw s2 o = Some f2 /\ forall row, f1 row = f2 row.
Proof.
  intros hw skip D s1 s2 [sc|] f1 Hsub Hav Hag H1; cbn in H1 |- *.
  - destruct (eval_tile_scalar_row hw s1 sc) as [fr1|] eqn:Er1; [|discriminate].
    injection H1 as <-.
    destruct (eval_tile_scalar_row_hbm_agree_outside hw skip D s1 s2 sc fr1 Hsub Hav Hag Er1)
      as [fr2 [Er2 Hfr]].
    rewrite Er2; eexists; split; [reflexivity | intro row; rewrite Hfr; reflexivity].
  - injection H1 as <-; eexists; split; [reflexivity | intro; reflexivity].
Qed.

Local Lemma eval_tile_mut_hbm_alloc_transport : forall hw skip,
  tile_hw_extensional hw ->
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     forall D s2,
       (forall nm r c, D nm r c -> In nm skip) ->
       tile_stmt_hbm_reads_avoidb skip st = true ->
       hbm_agree_outside D s1 s2 ->
       exists s2', eval_tile_stmt hw s2 st s2' /\
                   hbm_agree_outside
                     (fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb st nm r c = false)
                     s1' s2') /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     forall D s2,
       (forall nm r c, D nm r c -> In nm skip) ->
       tile_stmts_hbm_reads_avoidb skip ss = true ->
       hbm_agree_outside D s1 s2 ->
       exists s2', eval_tile_stmts hw s2 ss s2' /\
                   hbm_agree_outside
                     (fun nm r c => D nm r c /\ tile_stmts_const_hbm_writes_cellb ss nm r c = false)
                     s1' s2') /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     forall D s2,
       (forall nm r c, D nm r c -> In nm skip) ->
       tile_stmts_hbm_reads_avoidb skip body = true ->
       hbm_agree_outside D s1 s2 ->
       exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                   hbm_agree_outside D s1' s2').
Proof.
  intros hw skip [Hext_mm [Hext_tr [Hext_bc [Hext_cm Hext_as]]]].
  assert (Hweaken_false : forall (D : string -> nat -> nat -> Prop) s1 s2,
            hbm_agree_outside D s1 s2 ->
            hbm_agree_outside (fun nm r c => D nm r c /\ false = false) s1 s2).
  { intros D s1 s2 H. eapply hbm_agree_outside_weaken; [intros nm r c Hd; split; [exact Hd | reflexivity] | exact H]. }
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ =>
       forall D s2,
         (forall nm r c, D nm r c -> In nm skip) ->
         tile_stmt_hbm_reads_avoidb skip st = true ->
         hbm_agree_outside D s1 s2 ->
         exists s2', eval_tile_stmt hw s2 st s2' /\
                     hbm_agree_outside
                       (fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb st nm r c = false)
                       s1' s2')
    (fun s1 ss s1' _ =>
       forall D s2,
         (forall nm r c, D nm r c -> In nm skip) ->
         tile_stmts_hbm_reads_avoidb skip ss = true ->
         hbm_agree_outside D s1 s2 ->
         exists s2', eval_tile_stmts hw s2 ss s2' /\
                     hbm_agree_outside
                       (fun nm r c => D nm r c /\ tile_stmts_const_hbm_writes_cellb ss nm r c = false)
                       s1' s2')
    (fun iv l s k rem body s1 s1' _ =>
       forall D s2,
         (forall nm r c, D nm r c -> In nm skip) ->
         tile_stmts_hbm_reads_avoidb skip body = true ->
         hbm_agree_outside D s1 s2 ->
         exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                     hbm_agree_outside D s1' s2')).
  - (* AllocTile false *)
    intros st tid nm p f dt D s2 _ _ [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt false); split; [constructor|].
    apply Hweaken_false; repeat split; cbn; auto.
    intro nm'; unfold sbuf_dt_set; destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - (* AllocTile true *)
    intros st tid nm p f dt D s2 _ _ [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt true); split; [constructor|].
    apply Hweaken_false; repeat split; cbn; auto.
    + intros nm' r c; unfold grid_map_set; destruct (String.eqb nm' nm); [reflexivity | apply H4].
    + intro nm'; unfold sbuf_dt_set; destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - (* ZeroTile *)
    intros st tid nm D s2 _ _ [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_set s2 nm tile_grid_zero); split; [constructor|].
    apply Hweaken_false; repeat split; cbn; auto.
    intros nm' r c; unfold grid_map_set; destruct (String.eqb nm' nm); [reflexivity | apply H4].
  - (* FreeTile *)
    intros st tid D s2 _ _ Hag; exists s2; split; [constructor | apply Hweaken_false; exact Hag].
  - (* AllocAccum *)
    intros st bank nm p f D s2 _ _ Hag; exists s2; split; [constructor | apply Hweaken_false; exact Hag].
  - (* Let *)
    intros st iv expr z He D s2 _ _ Hag.
    assert (He2 : eval_tix (tes_env s2) (tes_pid s2) expr = Some z)
      by (rewrite <- (eval_tix_hbm_agree_outside D st s2 expr Hag); exact He).
    exists (state_env_set s2 iv z); split; [constructor; exact He2|].
    destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    apply Hweaken_false; repeat split; cbn; auto.
    intro v; unfold env_set; destruct (String.eqb v iv); [reflexivity | apply H1].
  - (* For *)
    intros st iv lo hi step kind body l h s st' Hlo Hhi Hstep Hs Hiter IH D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; rewrite tile_stmt_hbm_reads_avoidb_go_eq in Hav.
    assert (Hlo2 : eval_tix (tes_env s2) (tes_pid s2) lo = Some l)
      by (rewrite <- (eval_tix_hbm_agree_outside D st s2 lo Hag); exact Hlo).
    assert (Hhi2 : eval_tix (tes_env s2) (tes_pid s2) hi = Some h)
      by (rewrite <- (eval_tix_hbm_agree_outside D st s2 hi Hag); exact Hhi).
    assert (Hstep2 : eval_tix (tes_env s2) (tes_pid s2) step = Some s)
      by (rewrite <- (eval_tix_hbm_agree_outside D st s2 step Hag); exact Hstep).
    destruct (IH D s2 Hsub Hav Hag) as [s2' [Hiter2 Hag']].
    exists s2'; split; [econstructor; eassumption | apply Hweaken_false; exact Hag'].
  - (* IfTrue *)
    intros st cond tb eb st' Hc Htb IH D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; rewrite !tile_stmt_hbm_reads_avoidb_go_eq in Hav.
    apply Bool.andb_true_iff in Hav as [Htb_av _].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some true)
      by (rewrite <- (eval_tcond_hbm_agree_outside D st s2 cond Hag); exact Hc).
    destruct (IH D s2 Hsub Htb_av Hag) as [s2' [Htb2 Hag']].
    exists s2'; split; [apply EvalIfTrue; assumption|].
    eapply hbm_agree_outside_weaken; [|exact Hag']; intros nm r c [Hd _]; split; [exact Hd | reflexivity].
  - (* IfFalse *)
    intros st cond tb eb st' Hc Heb IH D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; rewrite !tile_stmt_hbm_reads_avoidb_go_eq in Hav.
    apply Bool.andb_true_iff in Hav as [_ Heb_av].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some false)
      by (rewrite <- (eval_tcond_hbm_agree_outside D st s2 cond Hag); exact Hc).
    destruct (IH D s2 Hsub Heb_av Hag) as [s2' [Heb2 Hag']].
    exists s2'; split; [apply EvalIfFalse; assumption|].
    eapply hbm_agree_outside_weaken; [|exact Hag']; intros nm r c [Hd _]; split; [exact Hd | reflexivity].
  - (* HbmLoadNoPad *)
    intros st dst src p f g_src st' Hr Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (p, Nat.max 1%nat f)) g_src g2 st' Hag Hg Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalHbmLoadNoPad; eassumption | apply Hweaken_false; exact Hag'].
  - (* HbmLoadZeroPad *)
    intros st dst src p f g_src st' Hr Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpad : forall i j,
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g_src i j else 0%Z) =
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g2 i j else 0%Z))
      by (intros i j; destruct ((i <? p)%nat && (j <? Nat.max 1%nat f)%nat); auto).
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst None _ _ st' Hag Hpad Hw) as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalHbmLoadZeroPad; eassumption | apply Hweaken_false; exact Hag'].
  - (* HbmStore *)
    intros st dst src p f g_src st' Hr Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_hbm_store_const_cells D st s2 dst src p f g_src g2 st' Hag Hg Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalHbmStore; eassumption | exact Hag'].
  - (* Contraction *)
    intros st bank acc_ref lhs rhs m k n in_dt am dr is_acc g_lhs g_rhs g_acc g_out st'
           Ham Hl Hr Ha Hmm Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; repeat rewrite Bool.andb_true_iff in Hav.
    destruct Hav as [[Hl_av Hr_av] Ha_av].
    assert (Ham2 : eval_acc_mode (tes_env s2) am = Some is_acc)
      by (destruct am; cbn in *; try exact Ham; destruct Hag as [Henv _]; rewrite <- Henv; exact Ham).
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 lhs g_lhs Hsub Hl_av Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 rhs g_rhs Hsub Hr_av Hag Hr) as [gr2 [Hr2 Hgr]].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 acc_ref g_acc Hsub Ha_av Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (Hext_mm in_dt dr m k n g_lhs gl2 g_rhs gr2 g_acc ga2 is_acc g_out Hgl Hgr Hga Hmm)
      as [go2 [Hmm2 Hgo]].
    destruct (eval_ref_write_hbm_agree_outside D st s2 acc_ref (Some (m, n)) g_out go2 st' Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalContraction; eassumption | apply Hweaken_false; exact Hag'].
  - (* AccumDrainNoScale *)
    intros st dst bank acc_name m n use_se g_out st' Hpw Hw D s2 _ _ Hag.
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst))
                            (tes_psum s2 acc_name r c)) g_out).
    { intros r c Hr Hc; destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- Hps, <- Hdt; exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (m, n)) g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalAccumDrainNoScale; eassumption | apply Hweaken_false; exact Hag'].
  - (* AccumDrainScaled *)
    intros st dst bank acc_name m n sc use_se s_val g_out st' Hsc Hpw Hw D s2 Hsub Hav Hag.
    assert (Hsc2 : eval_tile_scalar hw s2 sc = Some s_val)
      by (rewrite <- (eval_tile_scalar_hbm_agree_outside hw skip D st s2 sc Hsub Hav Hag); exact Hsc).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c =>
                 match thw_bin_op hw TileBinMul (tes_psum s2 acc_name r c) s_val with
                 | Some scaled => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst)) scaled
                 | None => None
                 end) g_out).
    { intros r c Hr Hc; destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- Hps, <- Hdt; exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (m, n)) g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalAccumDrainScaled; eassumption | apply Hweaken_false; exact Hag'].
  - (* Transpose *)
    intros st tb tn dst src rows cols dt be g_src g_out st' Hr Htr Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (Hext_tr be dt rows cols g_src gs2 g_out Hgs Htr) as [go2 [Htr2 Hgo]].
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (cols, rows)) g_out go2 st' Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalTranspose; eassumption | apply Hweaken_false; exact Hag'].
  - (* RowReduceAxis1 *)
    intros st dst src rop p f g_src g_out st' Hr Hpw Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok (Some (p, 1%nat))
              (fun r _ => eval_reduce_list (thw_red_step hw rop) (map (fun j => gs2 r j) (seq 0 f))) g_out).
    { intros r c Hr0 Hc0.
      replace (map (fun j => gs2 r j) (seq 0 f)) with (map (fun j => g_src r j) (seq 0 f))
        by (apply map_ext; intro j; apply Hgs).
      exact (Hpw r c Hr0 Hc0). }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (p, 1%nat)) g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalRowReduceAxis1; eassumption | apply Hweaken_false; exact Hag'].
  - (* RowReduceAxis0 *)
    intros st dst src rop p f g_src g_out st' Hr Hpw Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok (Some (1%nat, f))
              (fun _ c => eval_reduce_list (thw_red_step hw rop) (map (fun i => gs2 i c) (seq 0 p))) g_out).
    { intros r c Hr0 Hc0.
      replace (map (fun i => gs2 i c) (seq 0 p)) with (map (fun i => g_src i c) (seq 0 p))
        by (apply map_ext; intro i; apply Hgs).
      exact (Hpw r c Hr0 Hc0). }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (1%nat, f)) g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalRowReduceAxis0; eassumption | apply Hweaken_false; exact Hag'].
  - (* BroadcastRow *)
    intros st dst src p f dt g_src st' Hr Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hbc : forall i j, thw_bcast_row hw p f g_src i j = thw_bcast_row hw p f gs2 i j)
      by (intros i j; exact (Hext_bc p f g_src gs2 i j Hgs)).
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (p, f)) _ _ st' Hag Hbc Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalBroadcastRow; eassumption | apply Hweaken_false; exact Hag'].
  - (* ElemBinary *)
    intros st dst lhs rhs bop dims g_l g_r g_out st' Hl Hr Hpw Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; apply Bool.andb_true_iff in Hav as [Hl_av Hr_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 lhs g_l Hsub Hl_av Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 rhs g_r Hsub Hr_av Hag Hr) as [gr2 [Hr2 Hgr]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw bop (gl2 r c) (gr2 r c)) g_out).
    { destruct dims as [[p f]|]; [intros r c Hr0 Hc0 | intros r c]; rewrite <- Hgl, <- Hgr; auto. }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalElemBinary; eassumption | apply Hweaken_false; exact Hag'].
  - (* ElemScalar1 *)
    intros st dst src op0 c0 use_se dims g_src s0 g_out st' Hr Hs0 Hpw Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; repeat rewrite Bool.andb_true_iff in Hav.
    destruct Hav as [[Hr_av Hs0_av] _].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hr_av Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_tile_scalar_row_hbm_agree_outside hw skip D st s2 c0 s0 Hsub Hs0_av Hag Hs0)
      as [s02 [Hs02 Hs0eq]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw op0 (gs2 r c) (s02 r)) g_out).
    { destruct dims as [[p f]|]; [intros r c Hr0 Hc0 | intros r c]; rewrite <- Hgs, <- Hs0eq; auto. }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalElemScalar1; eassumption | apply Hweaken_false; exact Hag'].
  - (* ElemScalar2 *)
    intros st dst src op0 c0 op1 c1 use_se dims g_src s0 s1 g_out st' Hr Hs0 Hs1 Hpw Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; repeat rewrite Bool.andb_true_iff in Hav.
    destruct Hav as [[Hr_av Hs0_av] Hs1_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hr_av Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_tile_scalar_row_hbm_agree_outside hw skip D st s2 c0 s0 Hsub Hs0_av Hag Hs0)
      as [s02 [Hs02 Hs0eq]].
    destruct (eval_tile_scalar_row_hbm_agree_outside hw skip D st s2 c1 s1 Hsub Hs1_av Hag Hs1)
      as [s12 [Hs12 Hs1eq]].
    assert (Hpw2 : grid_pointwise_ok dims
              (fun r c => match thw_bin_op hw op0 (gs2 r c) (s02 r) with
                          | Some mid => thw_bin_op hw op1 mid (s12 r)
                          | None => None end) g_out).
    { destruct dims as [[p f]|]; [intros r c Hr0 Hc0 | intros r c]; rewrite <- Hgs, <- Hs0eq, <- Hs1eq; auto. }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalElemScalar2; eassumption | apply Hweaken_false; exact Hag'].
  - (* FillScalar *)
    intros st dst c0 dims v st' Hsc Hw D s2 Hsub Hav Hag.
    assert (Hsc2 : eval_tile_scalar hw s2 c0 = Some v)
      by (rewrite <- (eval_tile_scalar_hbm_agree_outside hw skip D st s2 c0 Hsub Hav Hag); exact Hsc).
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims _ _ st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalFillScalar; eassumption | apply Hweaken_false; exact Hag'].
  - (* ElemLut *)
    intros st dst src lop sc_opt dom_opt ve dims g_src sc_fn g_out st' Hr Hsc Hpw Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; apply Bool.andb_true_iff in Hav as [Hr_av Hsc_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hr_av Hag Hr) as [gs2 [Hr2 Hgs]].
    destruct (eval_tile_scalar_row_opt_hbm_agree_outside hw skip D st s2 sc_opt sc_fn Hsub Hsc_av Hag Hsc)
      as [sc_fn2 [Hsc2 Hsceq]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_lut_op hw lop (sc_fn2 r) (gs2 r c)) g_out).
    { destruct dims as [[p f]|]; [intros r c Hr0 Hc0 | intros r c]; rewrite <- Hgs, <- Hsceq; auto. }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalElemLut; eassumption | apply Hweaken_false; exact Hag'].
  - (* ElemUnaryExact *)
    intros st dst src uop use_se dims g_src g_out st' Hr Hpw Hw D s2 Hsub Hav Hag.
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hav Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_uop hw uop (gs2 r c)) g_out).
    { destruct dims as [[p f]|]; [intros r c Hr0 Hc0 | intros r c]; rewrite <- Hgs; auto. }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst dims g_out g_out st' Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalElemUnaryExact; eassumption | apply Hweaken_false; exact Hag'].
  - (* ActReduce *)
    intros st dst src act bias_opt rop red_dst p f g_src g_bias_opt g_act g_red st1 st'
           Hr Hb Hpw1 Hw1 Hpw2 Hw2 D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; apply Bool.andb_true_iff in Hav as [Hr_av Hb_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hr_av Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hb2 : exists gb2_opt,
      (match bias_opt, gb2_opt with
       | None, None => True
       | Some b, Some gb => eval_ref_read s2 b = Some gb
       | _, _ => False end) /\
      forall r c, option_map (fun b => b r c) g_bias_opt = option_map (fun b => b r c) gb2_opt).
    { destruct bias_opt as [b|], g_bias_opt as [gb|]; try contradiction.
      - destruct (eval_ref_read_hbm_agree_outside skip D st s2 b gb Hsub Hb_av Hag Hb) as [gb2 [Hrb Hgb]].
        exists (Some gb2); split; [exact Hrb | intros r c; cbn; rewrite Hgb; reflexivity].
      - exists None; split; [exact I | intros; reflexivity]. }
    destruct Hb2 as [gb2_opt [Hrb2 Hgbeq]].
    assert (Hpw1' : grid_pointwise_ok (Some (p, f))
              (fun r c => thw_act_op hw act None (option_map (fun b => b r c) gb2_opt) (gs2 r c)) g_act).
    { intros r c Hr0 Hc0; rewrite <- Hgs, <- Hgbeq; exact (Hpw1 r c Hr0 Hc0). }
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (p, f)) g_act g_act st1 Hag (fun _ _ => eq_refl) Hw1)
      as [s2m [Hw1' Hagm]].
    destruct (eval_ref_write_hbm_agree_outside D st1 s2m red_dst (Some (p, 1%nat)) g_red g_red st' Hagm (fun _ _ => eq_refl) Hw2)
      as [s2' [Hw2' Hag']].
    exists s2'; split; [eapply EvalActReduce; eassumption | apply Hweaken_false; exact Hag'].
  - (* CausalMask *)
    intros st dst src w off_e fv_sc g_src off fv g_out st' Hr Hoff Hfv Hcm Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; apply Bool.andb_true_iff in Hav as [Hr_av Hfv_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 src g_src Hsub Hr_av Hag Hr) as [gs2 [Hr2 Hgs]].
    assert (Hoff2 : eval_tix (tes_env s2) (tes_pid s2) off_e = Some off)
      by (rewrite <- (eval_tix_hbm_agree_outside D st s2 off_e Hag); exact Hoff).
    assert (Hfv2 : eval_tile_scalar hw s2 fv_sc = Some fv)
      by (rewrite <- (eval_tile_scalar_hbm_agree_outside hw skip D st s2 fv_sc Hsub Hfv_av Hag); exact Hfv).
    destruct (Hext_cm w off fv g_src gs2 g_out Hgs Hcm) as [go2 [Hcm2 Hgo]].
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst None g_out go2 st' Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalCausalMask; eassumption | apply Hweaken_false; exact Hag'].
  - (* AffineScan *)
    intros st dst a_ref b_ref init_ref op0 op1 p f g_a g_b g_i g_out st' Ha Hb Hi Has Hw D s2 Hsub Hav Hag.
    cbn [tile_stmt_hbm_reads_avoidb] in Hav; repeat rewrite Bool.andb_true_iff in Hav.
    destruct Hav as [[Ha_av Hb_av] Hi_av].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 a_ref g_a Hsub Ha_av Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 b_ref g_b Hsub Hb_av Hag Hb) as [gb2 [Hb2 Hgb]].
    destruct (eval_ref_read_hbm_agree_outside skip D st s2 init_ref g_i Hsub Hi_av Hag Hi) as [gi2 [Hi2 Hgi]].
    destruct (Hext_as op0 op1 p f g_a ga2 g_b gb2 g_i gi2 g_out Hga Hgb Hgi Has) as [go2 [Has2 Hgo]].
    destruct (eval_ref_write_hbm_agree_outside D st s2 dst (Some (p, f)) g_out go2 st' Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'; split; [eapply EvalAffineScan; eassumption | apply Hweaken_false; exact Hag'].
  - (* CoreBarrier *)
    intros st tid_opt D s2 _ _ Hag; exists s2; split; [constructor | apply Hweaken_false; exact Hag].
  - (* StmtsNil *)
    intros st D s2 _ _ Hag; exists s2; split; [constructor | apply Hweaken_false; exact Hag].
  - (* StmtsCons *)
    intros st s rest st1 st2 Hs IHs Hrest IHrest D s2 Hsub Hav Hag.
    unfold tile_stmts_hbm_reads_avoidb in Hav; cbn [forallb] in Hav.
    apply Bool.andb_true_iff in Hav as [Hav_s Hav_r].
    destruct (IHs D s2 Hsub Hav_s Hag) as [s2m [Hs2 Hagm]].
    set (D1 := fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb s nm r c = false).
    assert (Hsub1 : forall nm r c, D1 nm r c -> In nm skip) by (intros nm r c [Hd _]; exact (Hsub nm r c Hd)).
    destruct (IHrest D1 s2m Hsub1 Hav_r Hagm) as [s2' [Hr2 Hag']].
    exists s2'; split; [econstructor; eassumption|].
    eapply hbm_agree_outside_weaken; [|exact Hag'].
    intros nm r c [[Hd Hw1] Hw2]; split; [exact Hd|].
    unfold tile_stmts_const_hbm_writes_cellb in *; cbn [existsb]; rewrite Hw1, Hw2; reflexivity.
  - (* ForDone *)
    intros iv l s k body st D s2 _ _ Hag; exists s2; split; [constructor | exact Hag].
  - (* ForStep *)
    intros iv l s k rem body st st1 st2 Hbody IHb Hnext IHn D s2 Hsub Hav Hag.
    assert (Hag_iv : hbm_agree_outside D (state_env_set st iv (l + Z.of_nat k * s)%Z)
                                         (state_env_set s2 iv (l + Z.of_nat k * s)%Z)).
    { destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
      repeat split; cbn; auto.
      intro v; unfold env_set; destruct (String.eqb v iv); [reflexivity | apply H1]. }
    destruct (IHb D _ Hsub Hav Hag_iv) as [s2m [Hb2 Hagm]].
    assert (Hagm' : hbm_agree_outside D st1 s2m)
      by (eapply hbm_agree_outside_weaken; [|exact Hagm]; intros nm r c [Hd _]; exact Hd).
    destruct (IHn D s2m Hsub Hav Hagm') as [s2' [Hn2 Hag']].
    exists s2'; split; [econstructor; eassumption | exact Hag'].
Qed.

Local Lemma eval_tile_stmts_hbm_alloc_frame_transport :
  forall hw alloc_nms ss tst0 st0_alloc st_t,
    tile_hw_extensional hw ->
    hbm_alloc_frame alloc_nms tst0 st0_alloc ->
    tile_stmts_hbm_reads_avoidb alloc_nms ss = true ->
    eval_tile_stmts hw st0_alloc ss st_t ->
    exists st_t0,
      eval_tile_stmts hw tst0 ss st_t0 /\
      forall nm r c,
        (~ In nm alloc_nms \/ tile_stmts_const_hbm_writes_cellb ss nm r c = true) ->
        tes_hbm st_t nm r c = tes_hbm st_t0 nm r c.
Proof.
  intros hw alloc_nms ss tst0 st0_alloc st_t Hext Hfr Hav Hev.
  destruct (proj1 (proj2 (eval_tile_mut_hbm_alloc_transport hw alloc_nms Hext))
              st0_alloc ss st_t Hev (fun nm _ _ => In nm alloc_nms) tst0
              (fun _ _ _ H => H) Hav (hbm_alloc_frame_to_agree_outside _ _ _ Hfr))
    as [st_t0 [Hev0 Hag]].
  exists st_t0; split; [exact Hev0|].
  intros nm r c Hc; destruct Hag as [_ [_ [Hhbm _]]].
  apply Hhbm; intros [Hin Hw]; destruct Hc as [Hnin | Hwt]; [contradiction | congruence].
Qed.

Local Lemma eval_ref_write_hbm_agree_outside_unsliced_det :
  forall D s1 s2 dst dims g1 g2 s1' s2',
    tile_ref_unslicedb dst = true ->
    hbm_agree_outside D s1 s2 ->
    (match dims with
     | Some (p, f) => forall r c, (r < p)%nat -> (c < f)%nat -> g1 r c = g2 r c
     | None => forall r c, g1 r c = g2 r c
     end) ->
    eval_ref_write s1 dst dims g1 = Some s1' ->
    eval_ref_write s2 dst dims g2 = Some s2' ->
    hbm_agree_outside D s1' s2'.
Proof.
  intros D s1 s2 [bid sls] dims g1 g2 s1' s2' Huns [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]] Hg Hw1 Hw2.
  unfold tile_ref_unslicedb in Huns; cbn [tr_slices] in Huns; destruct sls; [|discriminate].
  unfold eval_ref_write in Hw1, Hw2; cbn [tr_id tr_slices eval_slices_all slices_2d_window_strided] in Hw1, Hw2.
  assert (Hwrite : forall (old1 old2 : tile_grid) i j,
    old1 i j = old2 i j ->
    (let in_r := (0 <=? i)%nat && match match dims with Some (p, _) => Some p | None => None end with Some rl => (i <? 0 + rl)%nat | None => true end in
     let in_c := (0 <=? j)%nat && match match dims with Some (_, f) => Some f | None => None end with Some cl => (j <? 0 + cl)%nat | None => true end in
     if in_r && in_c then g1 (i - 0)%nat (j - 0)%nat else old1 i j) =
    (let in_r := (0 <=? i)%nat && match match dims with Some (p, _) => Some p | None => None end with Some rl => (i <? 0 + rl)%nat | None => true end in
     let in_c := (0 <=? j)%nat && match match dims with Some (_, f) => Some f | None => None end with Some cl => (j <? 0 + cl)%nat | None => true end in
     if in_r && in_c then g2 (i - 0)%nat (j - 0)%nat else old2 i j)).
  { intros old1 old2 i j Hold.
    destruct dims as [[p f]|]; cbn [Nat.leb Nat.add andb].
    - destruct (i <? p)%nat eqn:Ei, (j <? f)%nat eqn:Ej; cbn [andb]; [|exact Hold|exact Hold|exact Hold].
      rewrite !Nat.sub_0_r; apply Hg; [apply Nat.ltb_lt; exact Ei | apply Nat.ltb_lt; exact Ej].
    - rewrite !Nat.sub_0_r; apply Hg. }
  destruct bid as [bid nm | tid nm | bank nm | pid nm]; [| | |discriminate];
    injection Hw1 as <-; injection Hw2 as <-;
    repeat split; cbn; auto; intros nm' i j; try intro Hnd; unfold grid_map_set;
    destruct (String.eqb_spec nm' nm) as [<- | _]; auto; apply Hwrite; auto.
Qed.

Local Lemma eval_ref_write_hbm_agree_outside_det :
  forall D s1 s2 dst dims g1 g2 s1' s2',
    hbm_agree_outside D s1 s2 ->
    (forall r c, g1 r c = g2 r c) ->
    eval_ref_write s1 dst dims g1 = Some s1' ->
    eval_ref_write s2 dst dims g2 = Some s2' ->
    hbm_agree_outside D s1' s2'.
Proof.
  intros D s1 s2 dst dims g1 g2 s1' s2' Hag Hg Hw1 Hw2.
  destruct (eval_ref_write_hbm_agree_outside D s1 s2 dst dims g1 g2 s1' Hag Hg Hw1) as [s2'' [Hw2'' Hag']].
  rewrite Hw2 in Hw2''; injection Hw2'' as <-; exact Hag'.
Qed.

Local Lemma eval_tile_stmt_exact_flat_hbm_alloc_det :
  forall skip D st s1 s2 s1' s2',
    (forall nm r c, D nm r c -> In nm skip) ->
    tile_stmt_exact_flatb st = true ->
    tile_stmt_compute_dst_unslicedb st = true ->
    tile_stmt_hbm_reads_avoidb skip st = true ->
    hbm_agree_outside D s1 s2 ->
    eval_tile_stmt tile_hw_exact_ieee s1 st s1' ->
    eval_tile_stmt tile_hw_exact_ieee s2 st s2' ->
    hbm_agree_outside
      (fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb st nm r c = false)
      s1' s2'.
Proof.
  intros skip D st s1 s2 s1' s2' Hsub Hfl Huns Hav Hag Hev1 Hev2.
  assert (Hwf : hbm_agree_outside D s1' s2' ->
                hbm_agree_outside (fun nm r c => D nm r c /\ false = false) s1' s2')
    by (intro H; eapply hbm_agree_outside_weaken; [intros nm r c Hd; split; [exact Hd | reflexivity] | exact H]).
  destruct st; cbn [tile_stmt_exact_flatb tile_stmt_exact_okb tile_stmt_compute_dst_unslicedb tile_stmt_hbm_reads_avoidb tile_stmt_const_hbm_write_cellb] in Hfl, Huns, Hav |- *;
    try discriminate.
  - (* TsAllocTile *)
    destruct zeroed; [discriminate|].
    inversion Hev1; subst; inversion Hev2; subst.
    apply Hwf; destruct Hag as [A1 [A2 [A3 [A4 [A5 [A6 A7]]]]]].
    repeat split; cbn; auto.
    intro nm'; unfold sbuf_dt_set; destruct (String.eqb nm' name); [reflexivity | apply A6].
  - (* TsZeroTile *)
    inversion Hev1; subst; inversion Hev2; subst.
    apply Hwf; destruct Hag as [A1 [A2 [A3 [A4 [A5 [A6 A7]]]]]].
    repeat split; cbn; auto.
    intros nm' r c; unfold grid_map_set; destruct (String.eqb nm' name); [reflexivity | apply A4].
  - (* TsFreeTile *)
    inversion Hev1; subst; inversion Hev2; subst; apply Hwf; exact Hag.
  - (* TsLet *)
    inversion Hev1; subst; inversion Hev2; subst.
    rewrite (eval_tix_hbm_agree_outside D s1 s2 expr Hag) in *.
    match goal with Ea1 : eval_tix _ _ _ = Some ?z1, Ea2 : eval_tix _ _ _ = Some ?z2 |- _ =>
      rewrite Ea1 in Ea2; injection Ea2 as ?; subst end.
    apply Hwf; destruct Hag as [A1 [A2 [A3 [A4 [A5 [A6 A7]]]]]].
    repeat split; cbn; auto.
    intro v; unfold env_set; destruct (String.eqb v iv); [reflexivity | apply A1].
  - (* TsHbmLoad *)
    destruct zero_pad;
      inversion Hev1; subst; inversion Hev2; subst;
      match goal with
      | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
        Hw1 : eval_ref_write s1 dst _ _ = Some s1', Hw2 : eval_ref_write s2 dst _ _ = Some s2' |- _ =>
          destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
          rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
          apply Hwf; eapply eval_ref_write_hbm_agree_outside_det; [exact Hag | | exact Hw1 | exact Hw2];
          intros r c; cbv beta; try (destruct ((r <? p_len)%nat && (c <? Nat.max 1%nat f_len)%nat)); auto
      end.
  - (* TsHbmStore *)
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
      Hw1 : eval_ref_write s1 dst _ ?g1 = Some s1', Hw2 : eval_ref_write s2 dst _ ?g2 = Some s2' |- _ =>
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
        rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
        destruct (eval_ref_write_hbm_store_const_cells D s1 s2 dst src p_len f_len g1 g2 s1' Hag Hg Hw1)
          as [s2'' [Hw2'' Hag']];
        rewrite Hw2 in Hw2''; injection Hw2'' as ?; subst s2''; exact Hag'
    end.
  - (* TsTranspose *)
    destruct bit_exact; [|discriminate].
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
      Ht1 : thw_transpose tile_hw_exact_ieee true _ _ _ ?g1 = Some ?go1,
      Ht2 : thw_transpose tile_hw_exact_ieee true _ _ _ ?g2 = Some ?go2,
      Hw1 : eval_ref_write s1 dst _ ?go1 = Some s1', Hw2 : eval_ref_write s2 dst _ ?go2 = Some s2' |- _ =>
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
        rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
        cbn [thw_transpose tile_hw_exact_ieee] in Ht1, Ht2;
        injection Ht1 as ?; injection Ht2 as ?; subst;
        apply Hwf; eapply eval_ref_write_hbm_agree_outside_det;
          [exact Hag | intros r c; cbv beta; apply Hg | exact Hw1 | exact Hw2]
    end.
  - (* TsRowReduce *)
    inversion Hev1; subst; inversion Hev2; subst;
      match goal with
      | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
        Hp1 : grid_pointwise_ok _ _ ?go1, Hp2 : grid_pointwise_ok _ _ ?go2,
        Hw1 : eval_ref_write s1 dst _ ?go1 = Some s1', Hw2 : eval_ref_write s2 dst _ ?go2 = Some s2' |- _ =>
          destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
          rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
          apply Hwf; eapply eval_ref_write_hbm_agree_outside_unsliced_det;
            [exact Huns | exact Hag | | exact Hw1 | exact Hw2];
          cbn [grid_pointwise_ok] in Hp1, Hp2;
          intros r c Hr0 Hc0;
          specialize (Hp1 r c Hr0 Hc0); specialize (Hp2 r c Hr0 Hc0);
          cbv beta in Hp1, Hp2;
          try (replace (map (fun j => g2 r j) (seq 0 f)) with (map (fun j => g1 r j) (seq 0 f)) in Hp2
                 by (apply map_ext; intro j; apply Hg));
          try (replace (map (fun i => g2 i c) (seq 0 p)) with (map (fun i => g1 i c) (seq 0 p)) in Hp2
                 by (apply map_ext; intro i; apply Hg));
          rewrite Hp1 in Hp2; injection Hp2 as Heq; exact Heq
      end.
  - (* TsBroadcastRow *)
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
      Hw1 : eval_ref_write s1 dst _ _ = Some s1', Hw2 : eval_ref_write s2 dst _ _ = Some s2' |- _ =>
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
        rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
        apply Hwf; eapply eval_ref_write_hbm_agree_outside_det;
          [exact Hag | destruct tile_hw_exact_ieee_extensional as [_ [_ [Hext_bc _]]]; exact (fun r c => Hext_bc p f g1 g2 r c Hg) | exact Hw1 | exact Hw2]
    end.
  - (* TsElemBinary *)
    apply Bool.andb_true_iff in Hav as [Hl_av Hr_av].
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | Hl1 : eval_ref_read s1 lhs = Some ?gl1, Hl2 : eval_ref_read s2 lhs = Some ?gl2,
      Hr1 : eval_ref_read s1 rhs = Some ?gr1, Hr2 : eval_ref_read s2 rhs = Some ?gr2,
      Hp1 : grid_pointwise_ok dims_opt _ ?go1, Hp2 : grid_pointwise_ok dims_opt _ ?go2,
      Hw1 : eval_ref_write s1 dst dims_opt ?go1 = Some s1', Hw2 : eval_ref_write s2 dst dims_opt ?go2 = Some s2' |- _ =>
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 lhs gl1 Hsub Hl_av Hag Hl1) as [gl2' [Hl2' Hgl]];
        rewrite Hl2 in Hl2'; injection Hl2' as ?; subst gl2';
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 rhs gr1 Hsub Hr_av Hag Hr1) as [gr2' [Hr2' Hgr]];
        rewrite Hr2 in Hr2'; injection Hr2' as ?; subst gr2';
        apply Hwf; eapply eval_ref_write_hbm_agree_outside_unsliced_det;
          [exact Huns | exact Hag | | exact Hw1 | exact Hw2];
        destruct dims_opt as [[p f]|]; cbn [grid_pointwise_ok] in Hp1, Hp2;
          [intros r c Hr0 Hc0; specialize (Hp1 r c Hr0 Hc0); specialize (Hp2 r c Hr0 Hc0)
          |intros r c; specialize (Hp1 r c); specialize (Hp2 r c)];
        cbv beta in Hp1, Hp2;
        rewrite <- Hgl, <- Hgr, Hp1 in Hp2; injection Hp2 as Heq; exact Heq
    end.
  - (* TsElemScalar *)
    repeat rewrite Bool.andb_true_iff in Hav. destruct Hav as [[Hr_av Hc0_av] Hc1_av].
    destruct op1_opt as [[op1 c1]|]; inversion Hev1; subst; inversion Hev2; subst.
    + match goal with
      | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
        Hs01 : eval_tile_scalar_row _ s1 c0 = Some ?f01, Hs02 : eval_tile_scalar_row _ s2 c0 = Some ?f02,
        Hs11 : eval_tile_scalar_row _ s1 c1 = Some ?f11, Hs12 : eval_tile_scalar_row _ s2 c1 = Some ?f12,
        Hp1 : grid_pointwise_ok dims_opt _ ?go1, Hp2 : grid_pointwise_ok dims_opt _ ?go2,
        Hw1 : eval_ref_write s1 dst dims_opt ?go1 = Some s1', Hw2 : eval_ref_write s2 dst dims_opt ?go2 = Some s2' |- _ =>
          destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hr_av Hag Hr1) as [g2' [Hr2' Hg]];
          rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
          destruct (eval_tile_scalar_row_hbm_agree_outside tile_hw_exact_ieee skip D s1 s2 c0 f01 Hsub Hc0_av Hag Hs01)
            as [f02' [Hs02' Hf0]]; rewrite Hs02 in Hs02'; injection Hs02' as ?; subst f02';
          destruct (eval_tile_scalar_row_hbm_agree_outside tile_hw_exact_ieee skip D s1 s2 c1 f11 Hsub Hc1_av Hag Hs11)
            as [f12' [Hs12' Hf1]]; rewrite Hs12 in Hs12'; injection Hs12' as ?; subst f12';
          apply Hwf; eapply eval_ref_write_hbm_agree_outside_unsliced_det;
            [exact Huns | exact Hag | | exact Hw1 | exact Hw2];
          destruct dims_opt as [[p f]|]; cbn [grid_pointwise_ok] in Hp1, Hp2;
            [intros r c Hr0 Hc0; specialize (Hp1 r c Hr0 Hc0); specialize (Hp2 r c Hr0 Hc0)
            |intros r c; specialize (Hp1 r c); specialize (Hp2 r c)];
          cbv beta in Hp1, Hp2;
          rewrite <- Hg, <- Hf0, <- Hf1, Hp1 in Hp2; injection Hp2 as Heq; exact Heq
      end.
    + match goal with
      | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
        Hs01 : eval_tile_scalar_row _ s1 c0 = Some ?f01, Hs02 : eval_tile_scalar_row _ s2 c0 = Some ?f02,
        Hp1 : grid_pointwise_ok dims_opt _ ?go1, Hp2 : grid_pointwise_ok dims_opt _ ?go2,
        Hw1 : eval_ref_write s1 dst dims_opt ?go1 = Some s1', Hw2 : eval_ref_write s2 dst dims_opt ?go2 = Some s2' |- _ =>
          destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hr_av Hag Hr1) as [g2' [Hr2' Hg]];
          rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
          destruct (eval_tile_scalar_row_hbm_agree_outside tile_hw_exact_ieee skip D s1 s2 c0 f01 Hsub Hc0_av Hag Hs01)
            as [f02' [Hs02' Hf0]]; rewrite Hs02 in Hs02'; injection Hs02' as ?; subst f02';
          apply Hwf; eapply eval_ref_write_hbm_agree_outside_unsliced_det;
            [exact Huns | exact Hag | | exact Hw1 | exact Hw2];
          destruct dims_opt as [[p f]|]; cbn [grid_pointwise_ok] in Hp1, Hp2;
            [intros r c Hr0 Hc0; specialize (Hp1 r c Hr0 Hc0); specialize (Hp2 r c Hr0 Hc0)
            |intros r c; specialize (Hp1 r c); specialize (Hp2 r c)];
          cbv beta in Hp1, Hp2;
          rewrite <- Hg, <- Hf0, Hp1 in Hp2; injection Hp2 as Heq; exact Heq
      end.
  - (* TsFillScalar *)
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | H1 : eval_tile_scalar _ s1 c0 = Some ?v1, H2 : eval_tile_scalar _ s2 c0 = Some ?v2,
      Hw1 : eval_ref_write s1 dst dims_opt _ = Some s1', Hw2 : eval_ref_write s2 dst dims_opt _ = Some s2' |- _ =>
        rewrite (eval_tile_scalar_hbm_agree_outside tile_hw_exact_ieee skip D s1 s2 c0 Hsub Hav Hag) in H1;
        rewrite H1 in H2; injection H2 as ?; subst;
        apply Hwf; eapply eval_ref_write_hbm_agree_outside_det;
          [exact Hag | intros; reflexivity | exact Hw1 | exact Hw2]
    end.
  - (* TsElemUnaryExact *)
    inversion Hev1; subst; inversion Hev2; subst.
    match goal with
    | Hr1 : eval_ref_read s1 src = Some ?g1, Hr2 : eval_ref_read s2 src = Some ?g2,
      Hp1 : grid_pointwise_ok dims_opt _ ?go1, Hp2 : grid_pointwise_ok dims_opt _ ?go2,
      Hw1 : eval_ref_write s1 dst dims_opt ?go1 = Some s1', Hw2 : eval_ref_write s2 dst dims_opt ?go2 = Some s2' |- _ =>
        destruct (eval_ref_read_hbm_agree_outside skip D s1 s2 src g1 Hsub Hav Hag Hr1) as [g2' [Hr2' Hg]];
        rewrite Hr2 in Hr2'; injection Hr2' as ?; subst g2';
        apply Hwf; eapply eval_ref_write_hbm_agree_outside_unsliced_det;
          [exact Huns | exact Hag | | exact Hw1 | exact Hw2];
        destruct dims_opt as [[p f]|]; cbn [grid_pointwise_ok] in Hp1, Hp2;
          [intros r c Hr0 Hc0; specialize (Hp1 r c Hr0 Hc0); specialize (Hp2 r c Hr0 Hc0)
          |intros r c; specialize (Hp1 r c); specialize (Hp2 r c)];
        cbv beta in Hp1, Hp2;
        rewrite <- Hg, Hp1 in Hp2; injection Hp2 as Heq; exact Heq
    end.
  - (* TsCoreBarrier *)
    inversion Hev1; subst; inversion Hev2; subst; apply Hwf; exact Hag.
Qed.

Local Lemma eval_tile_stmts_exact_flat_hbm_alloc_det :
  forall skip ss D s1 s2 s1' s2',
    (forall nm r c, D nm r c -> In nm skip) ->
    tile_stmts_exact_flatb ss = true ->
    tile_stmts_compute_dst_unslicedb ss = true ->
    tile_stmts_hbm_reads_avoidb skip ss = true ->
    hbm_agree_outside D s1 s2 ->
    eval_tile_stmts tile_hw_exact_ieee s1 ss s1' ->
    eval_tile_stmts tile_hw_exact_ieee s2 ss s2' ->
    hbm_agree_outside
      (fun nm r c => D nm r c /\ tile_stmts_const_hbm_writes_cellb ss nm r c = false)
      s1' s2'.
Proof.
  intros skip ss; induction ss as [|s rest IH]; intros D s1 s2 s1' s2' Hsub Hfl Huns Hav Hag Hev1 Hev2.
  - inversion Hev1; subst; inversion Hev2; subst.
    eapply hbm_agree_outside_weaken; [intros nm r c Hd; split; [exact Hd | reflexivity] | exact Hag].
  - cbn [tile_stmts_exact_flatb tile_stmts_compute_dst_unslicedb tile_stmts_hbm_reads_avoidb forallb] in Hfl, Huns, Hav.
    apply Bool.andb_true_iff in Hfl as [Hfl_s Hfl_r].
    apply Bool.andb_true_iff in Huns as [Huns_s Huns_r].
    apply Bool.andb_true_iff in Hav as [Hav_s Hav_r].
    inversion Hev1 as [|? ? ? s1m ? Hs1 Hr1]; subst.
    inversion Hev2 as [|? ? ? s2m ? Hs2 Hr2]; subst.
    pose proof (eval_tile_stmt_exact_flat_hbm_alloc_det skip D s s1 s2 s1m s2m
                  Hsub Hfl_s Huns_s Hav_s Hag Hs1 Hs2) as Hagm.
    set (D1 := fun nm r c => D nm r c /\ tile_stmt_const_hbm_write_cellb s nm r c = false) in *.
    assert (Hsub1 : forall nm r c, D1 nm r c -> In nm skip) by (intros nm r c [Hd _]; exact (Hsub nm r c Hd)).
    pose proof (IH D1 s1m s2m s1' s2' Hsub1 Hfl_r Huns_r Hav_r Hagm Hr1 Hr2) as Hag'.
    eapply hbm_agree_outside_weaken; [|exact Hag'].
    intros nm r c [[Hd Hw1] Hw2]; split; [exact Hd|].
    unfold tile_stmts_const_hbm_writes_cellb in *; cbn [existsb]; rewrite Hw1, Hw2; reflexivity.
Qed.

Local Lemma nki_hbm_alloc_names_in_written_names : forall tp nm,
  In nm (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) ->
  In nm (tp_written_hbm_names tp).
Proof.
  intros tp nm Hin.
  unfold nki_hbm_alloc_names in Hin. apply in_map_iff in Hin as [d [<- Hdf]].
  apply filter_In in Hdf as [Hd Hfr].
  unfold nki_hbm_is_fresh_alloc in Hfr; apply Bool.andb_true_iff in Hfr as [Hout _].
  unfold tp_written_hbm_names; apply in_map_iff; exists d; split; [reflexivity|].
  apply filter_In; split; assumption.
Qed.

Local Lemma nki_target_gen_arch_is_trn : forall target gen,
  nki_target_gen target = Some gen ->
  tile_arch_is_trn (selection_architecture (selected_identity target)) = true.
Proof.
  intros target gen H.
  unfold nki_target_gen in H. unfold tile_arch_is_trn.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string); [reflexivity|].
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string); [reflexivity | discriminate].
Qed.

Local Lemma tile_target_caps_pos : forall arch caps,
  tile_target_caps_of_arch arch = Some caps ->
  (0 < ttc_tile_p caps)%nat /\ (0 < ttc_tile_f caps)%nat /\ (0 < ttc_tile_k caps)%nat /\
  (tile_arch_is_trn arch = true -> ttc_allow_scoped_allocs caps = true).
Proof.
  intros arch caps H.
  unfold tile_target_caps_of_arch in H. unfold tile_arch_is_trn.
  repeat match goal with H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
    try discriminate; injection H as <-; cbn; repeat split; try lia; intros; try reflexivity; try discriminate.
Qed.

Local Lemma emit_dag_input_load_props : forall r_off len_r c_off len_c b fmt lk tid stmts tref tids tid',
  emit_dag_input_load r_off len_r c_off len_c b fmt lk tid = Some (stmts, tref, tids, tid') ->
  tile_stmts_only_load_reads_hbmb stmts = true /\
  tile_stmts_compute_dst_unslicedb stmts = true /\
  tile_ref_no_hbm_b tref = true.
Proof.
  intros r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' H.
  unfold emit_dag_input_load in H; destruct (floating_format_to_tile_dtype fmt); [|discriminate].
  destruct lk; repeat match goal with H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
    injection H as <- <- _ _; repeat split; reflexivity.
Qed.

Local Lemma emit_dag_input_loads_props : forall r_off len_r c_off len_c loads tid stmts env tids tid',
  emit_dag_input_loads r_off len_r c_off len_c loads tid = Some (stmts, env, tids, tid') ->
  tile_stmts_only_load_reads_hbmb stmts = true /\
  tile_stmts_compute_dst_unslicedb stmts = true /\
  forall b fmt lk tref, lookup_load_tile env b fmt lk = Some tref -> tile_ref_no_hbm_b tref = true.
Proof.
  intros r_off len_r c_off len_c loads; induction loads as [|[[b fmt] lk] rest IH];
    intros tid stmts env tids tid' H; cbn in H.
  - injection H as <- <- _ _; repeat split; try reflexivity; intros ? ? ? ? Hlu; discriminate.
  - destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[s1 tr1] ?] tid1]|] eqn:E1; [|discriminate].
    destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[s2 env2] ?] tid2]|] eqn:E2; [|discriminate].
    injection H as <- <- _ _.
    destruct (emit_dag_input_load_props _ _ _ _ _ _ _ _ _ _ _ _ E1) as [H1o [H1u H1r]].
    destruct (IH _ _ _ _ _ E2) as [H2o [H2u H2r]].
    repeat split; unfold tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *;
      try (rewrite forallb_app, H1o, H2o; reflexivity);
      try (rewrite forallb_app, H1u, H2u; reflexivity).
    intros b0 fmt0 lk0 tref Hlu; cbn [lookup_load_tile] in Hlu.
    match goal with Hlu0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
      [injection Hlu as <-; exact H1r | exact (H2r _ _ _ _ Hlu)].
Qed.

Local Lemma compile_dag_expr_exact_props : forall is_2d iv_r iv_c cols_z len_r len_c lenv e tid stmts out tids tid',
  (forall b fmt lk tref, lookup_load_tile lenv b fmt lk = Some tref -> tile_ref_no_hbm_b tref = true) ->
  compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c lenv e tid = Some (stmts, out, tids, tid') ->
  tile_stmts_exact_flatb stmts = true /\
  tile_stmts_only_load_reads_hbmb stmts = true /\
  tile_stmts_compute_dst_unslicedb stmts = true /\
  tile_ref_no_hbm_b out = true.
Proof.
  intros is_2d iv_r iv_c cols_z len_r len_c lenv e;
    induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                    op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                    alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros tid stmts out tids tid' Henv H; cbn [compile_dag_expr] in H; try discriminate.
  - destruct fmt; try discriminate.
    destruct (fp32_raw_to_exact_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    destruct (fp32_raw_to_exact_tile_scalar_sound raw sc Esc) as [_ [Hsc _]].
    injection H as <- <- _ _.
    repeat split; try reflexivity.
    + cbn [tile_stmts_exact_flatb forallb tile_stmt_exact_flatb tile_stmt_exact_okb]; rewrite Hsc; reflexivity.
    + cbn [tile_stmts_only_load_reads_hbmb forallb tile_stmt_only_load_reads_hbmb tile_scalar_no_hbm_b].
      assert (Hbnd : fp32_raw_to_bounded_tile_scalar raw = Some sc)
        by (unfold fp32_raw_to_bounded_tile_scalar; rewrite Esc; reflexivity).
      destruct (fp32_raw_to_bounded_tile_scalar_valid raw sc Hbnd) as [_ [_ [[? [_ ->]] | [? [? [? [_ [_ ->]]]]]]]];
        [reflexivity | destruct (0 <=? _)%Z; reflexivity].
  - destruct (classify_load_index _ _ _ _ _); [|discriminate].
    destruct (lookup_load_tile _ _ _ _) as [tr|] eqn:Elu; [|discriminate].
    injection H as <- <- _ _; repeat split; try reflexivity; exact (Henv _ _ _ _ Elu).
  - destruct (floating_format_eqb src Binary32 && floating_format_eqb dst Binary32 && negb sat); [|discriminate].
    destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ x tid) as [[[[sx rx] ?] ?]|] eqn:Ex; [|discriminate].
    injection H as <- <- _ _.
    destruct (IHx _ _ _ _ _ Henv Ex) as [Hf [Ho [Hu Hr]]].
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    repeat split; try rewrite forallb_app; cbn; rewrite ?Hf, ?Ho, ?Hu, ?Hr; reflexivity.
  - destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ x tid) as [[[[sx rx] ?] ?]|] eqn:Ex; [|discriminate].
    destruct (IHx _ _ _ _ _ Henv Ex) as [Hf [Ho [Hu Hr]]].
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    destruct op; try discriminate; injection H as <- <- _ _;
      repeat split; try rewrite forallb_app; cbn; rewrite ?Hf, ?Ho, ?Hu, ?Hr; reflexivity.
  - destruct op; try discriminate;
      destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ a tid) as [[[[sa ra] ?] tid1]|] eqn:Ea; try discriminate;
      destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ b tid1) as [[[[sb rb] ?] tid2]|] eqn:Eb; try discriminate;
      injection H as <- <- _ _;
      destruct (IHa _ _ _ _ _ Henv Ea) as [Hfa [Hoa [Hua Hra]]];
      destruct (IHb _ _ _ _ _ Henv Eb) as [Hfb [Hob [Hub Hrb]]];
      unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *;
      repeat split; try rewrite !forallb_app; cbn;
      rewrite ?Hfa, ?Hfb, ?Hoa, ?Hob, ?Hua, ?Hub, ?Hra, ?Hrb; reflexivity.
Qed.

Local Lemma lower_elemwise_leaf_exact_props :
  forall caps senv tid lo hi step iv body stmts d tid' specs,
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    lower_elemwise_leaf caps TilePolicyExact senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    tile_stmts_exact_flatb stmts = true /\
    tile_stmts_only_load_reads_hbmb stmts = true /\
    tile_stmts_compute_dst_unslicedb stmts = true /\
    (forall sp, In sp specs -> thss_is_output sp = true ->
       forall r c, (r < thss_rows sp)%nat -> (c < thss_cols sp)%nat ->
         tile_stmts_const_hbm_writes_cellb stmts (tile_hbm_name (thss_buf_pos sp)) r c = true).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs Htp Htf H.
  unfold lower_elemwise_leaf in H.
  destruct (recognize_elemwise_leaf TilePolicyExact senv lo hi step iv body) as [d0|]; [|discriminate].
  set (has_rb := existsb (fun '(_, _, lk) => dag_load_kind_eqb lk DlkRowBcast) (eld_loads d0)) in *.
  set (col_tile := if has_rb then Nat.min (ttc_tile_p caps) (ttc_tile_f caps) else ttc_tile_f caps) in *.
  assert (Hct : (0 < col_tile)%nat) by (subst col_tile; destruct has_rb; lia).
  assert (Hch : forall ro lr co lc t s t',
    emit_elemwise_chunk TilePolicyExact d0 ro lr co lc t = Some (s, t') ->
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall r c, (ro <= r < ro + lr)%nat -> (co <= c < co + lc)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (eld_out_buf d0)) r c = true)).
  { intros ro lr co lc t s t' Hc; unfold emit_elemwise_chunk in Hc.
    destruct (emit_dag_input_loads ro lr co lc (eld_loads d0) t) as [[[[s1 env1] tids1] tid1]|] eqn:E1; [|discriminate].
    destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ env1 _ tid1) as [[[[s2 out2] tids2] tid2]|] eqn:E2; [|discriminate].
    injection Hc as <- _.
    destruct (emit_dag_input_loads_props _ _ _ _ _ _ _ _ _ _ E1) as [H1o [H1u H1env]].
    destruct (compile_dag_expr_exact_props _ _ _ _ _ _ _ _ _ _ _ _ _ H1env E2) as [H2f [H2o [H2u H2r]]].
    assert (H1f : tile_stmts_exact_flatb s1 = true).
    { clear -E1. revert t s1 env1 tids1 tid1 E1.
      induction (eld_loads d0) as [|[[b fmt] lk] rest IH]; intros t s1 env1 tids1 tid1 E1; cbn in E1;
        [injection E1 as <- _ _ _; reflexivity|].
      destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[sa ?] ?] ta]|] eqn:Ea; [|discriminate].
      destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[sb ?] ?] tb]|] eqn:Eb; [|discriminate].
      injection E1 as <- _ _ _.
      unfold tile_stmts_exact_flatb; rewrite forallb_app;
      pose proof (IH _ _ _ _ _ Eb) as Hsb; unfold tile_stmts_exact_flatb in Hsb; rewrite Hsb.
      unfold emit_dag_input_load in Ea; destruct (floating_format_to_tile_dtype fmt); [|discriminate].
      destruct lk; repeat match goal with H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        injection Ea as <- _ _ _; reflexivity. }
    assert (Hfr : forall (f : tile_stmt -> bool) xs, (forall id, f (TsFreeTile id) = true) -> forallb f (map TsFreeTile xs) = true)
      by (intros f xs Hf; induction xs; cbn; [reflexivity | rewrite Hf, IHxs; reflexivity]).
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    repeat split.
    - rewrite !forallb_app, H1f, H2f; cbn; rewrite Hfr; [reflexivity | intro; reflexivity].
    - rewrite !forallb_app, H1o, H2o; cbn; rewrite H2r, Hfr; [reflexivity | intro; reflexivity].
    - rewrite !forallb_app, H1u, H2u; cbn; rewrite Hfr; [reflexivity | intro; reflexivity].
    - intros r c Hr Hc'. rewrite !tile_stmts_const_hbm_writes_cellb_app.
      apply Bool.orb_true_iff; right; apply Bool.orb_true_iff; right; apply Bool.orb_true_iff; left.
      unfold tile_stmts_const_hbm_writes_cellb; cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
      rewrite String.eqb_refl, !tile_slice_const_range_nat.
      assert (Hr1 : (ro <=? r)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hr2 : (r <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
      assert (Hc1 : (co <=? c)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hc2 : (c <? co + lc)%nat = true) by (apply Nat.ltb_lt; lia).
      rewrite Hr1, Hr2, Hc1, Hc2; reflexivity. }
  assert (Hcol : forall ro lr cs t s t',
    emit_elemwise_col_chunks TilePolicyExact d0 ro lr cs t = Some (s, t') ->
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall co lc r c, In (co, lc) cs -> (ro <= r < ro + lr)%nat -> (co <= c < co + lc)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (eld_out_buf d0)) r c = true)).
  { intros ro lr cs; induction cs as [|[co lc] rest IH]; intros t s t' Hc; cbn in Hc.
    - injection Hc as <- _; repeat split; try reflexivity; intros ? ? ? ? [].
    - destruct (emit_elemwise_chunk TilePolicyExact d0 ro lr co lc t) as [[s1 t1]|] eqn:E1; [|discriminate].
      destruct (emit_elemwise_col_chunks TilePolicyExact d0 ro lr rest t1) as [[s2 t2]|] eqn:E2; [|discriminate].
      injection Hc as <- _.
      destruct (Hch _ _ _ _ _ _ _ E1) as [H1f [H1o [H1u H1w]]].
      destruct (IH _ _ _ E2) as [H2f [H2o [H2u H2w]]].
      unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
      repeat split; try (rewrite forallb_app; congruence).
      + rewrite forallb_app, H1f, H2f; reflexivity.
      + rewrite forallb_app, H1o, H2o; reflexivity.
      + rewrite forallb_app, H1u, H2u; reflexivity.
      + intros co' lc' r c Hin Hr Hc'. rewrite tile_stmts_const_hbm_writes_cellb_app.
        destruct Hin as [Heq | Hin].
        * injection Heq as <- <-. rewrite (H1w r c Hr Hc'); reflexivity.
        * rewrite (H2w co' lc' r c Hin Hr Hc'), Bool.orb_true_r; reflexivity. }
  assert (Hrow : forall rs cs t s t',
    emit_elemwise_row_chunks TilePolicyExact d0 rs cs t = Some (s, t') ->
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall ro lr co lc r c, In (ro, lr) rs -> In (co, lc) cs -> (ro <= r < ro + lr)%nat -> (co <= c < co + lc)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (eld_out_buf d0)) r c = true)).
  { intros rs cs; induction rs as [|[ro lr] rest IH]; intros t s t' Hr; cbn in Hr.
    - injection Hr as <- _; repeat split; try reflexivity; intros ? ? ? ? ? ? [].
    - destruct (emit_elemwise_col_chunks TilePolicyExact d0 ro lr cs t) as [[s1 t1]|] eqn:E1; [|discriminate].
      destruct (emit_elemwise_row_chunks TilePolicyExact d0 rest cs t1) as [[s2 t2]|] eqn:E2; [|discriminate].
      injection Hr as <- _.
      destruct (Hcol _ _ _ _ _ _ E1) as [H1f [H1o [H1u H1w]]].
      destruct (IH _ _ _ E2) as [H2f [H2o [H2u H2w]]].
      unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
      repeat split.
      + rewrite forallb_app, H1f, H2f; reflexivity.
      + rewrite forallb_app, H1o, H2o; reflexivity.
      + rewrite forallb_app, H1u, H2u; reflexivity.
      + intros ro' lr' co lc r c Hinr Hinc Hr0 Hc0. rewrite tile_stmts_const_hbm_writes_cellb_app.
        destruct Hinr as [Heq | Hinr].
        * injection Heq as <- <-. rewrite (H1w co lc r c Hinc Hr0 Hc0); reflexivity.
        * rewrite (H2w ro' lr' co lc r c Hinr Hinc Hr0 Hc0), Bool.orb_true_r; reflexivity. }
  destruct (emit_elemwise_row_chunks TilePolicyExact d0 _ _ tid) as [[s0 t0]|] eqn:Er; [|discriminate].
  injection H as <- <- <- <-.
  destruct (Hrow _ _ _ _ _ Er) as [Hf [Ho [Hu Hw]]].
  repeat split; try assumption.
  intros sp Hsp Hout r c Hr Hc.
  unfold elemwise_leaf_shape_specs in Hsp. destruct Hsp as [<- | Hsp].
  - cbn [thss_buf_pos thss_rows thss_cols] in Hr, Hc |- *.
    destruct (tile_peel_chunks_complete (eld_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hinr Hr0]]].
    destruct (tile_peel_chunks_complete (eld_cols d0) col_tile c Hct Hc) as [co [lc [Hinc Hc0]]].
    exact (Hw ro lr co lc r c Hinr Hinc Hr0 Hc0).
  - apply in_map_iff in Hsp as [[[b fmt] lk] [<- _]].
    destruct lk; discriminate.
Qed.

Local Lemma lower_transpose_leaf_exact_props :
  forall caps senv tid lo hi step iv body stmts d tid' specs,
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    lower_transpose_leaf caps TilePolicyExact senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    tile_stmts_exact_flatb stmts = true /\
    tile_stmts_only_load_reads_hbmb stmts = true /\
    tile_stmts_compute_dst_unslicedb stmts = true /\
    (forall sp, In sp specs -> thss_is_output sp = true ->
       forall r c, (r < thss_rows sp)%nat -> (c < thss_cols sp)%nat ->
         tile_stmts_const_hbm_writes_cellb stmts (tile_hbm_name (thss_buf_pos sp)) r c = true).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs Htp Htf H.
  unfold lower_transpose_leaf in H.
  destruct (recognize_transpose_leaf TilePolicyExact senv lo hi step iv body) as [d0|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (tld_fmt d0)) as [dt|]; [|discriminate].
  assert (Htr_pos : (0 < transpose_tile_size caps)%nat)
    by (unfold transpose_tile_size; destruct (ttc_needs_lhs_transpose caps); lia).
  assert (Hcol : forall ro lr cs t,
    let s := fst (emit_transpose_col_chunks d0 dt ro lr cs t) in
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall co lc r c, In (co, lc) cs -> (co <= r < co + lc)%nat -> (ro <= c < ro + lr)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (tld_out_buf d0)) r c = true)).
  { intros ro lr cs; induction cs as [|[co lc] rest IH]; intro t;
      cbn [emit_transpose_col_chunks emit_transpose_chunk fst];
      [repeat split; try reflexivity; intros ? ? ? ? []|].
    destruct (emit_transpose_col_chunks d0 dt ro lr rest (S (S t))) as [s2 t2] eqn:E2.
    specialize (IH (S (S t))); rewrite E2 in IH; cbn [fst] in IH |- *.
    destruct IH as [H2f [H2o [H2u H2w]]].
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    repeat split; try (rewrite forallb_app; cbn; assumption).
    intros co' lc' r c Hin Hr Hc. rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hin as [Heq | Hin].
    - injection Heq as <- <-. apply Bool.orb_true_iff; left.
      unfold tile_stmts_const_hbm_writes_cellb; cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
      rewrite String.eqb_refl, !tile_slice_const_range_nat.
      assert (Hr1 : (co <=? r)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hr2 : (r <? co + lc)%nat = true) by (apply Nat.ltb_lt; lia).
      assert (Hc1 : (ro <=? c)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hc2 : (c <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
      rewrite Hr1, Hr2, Hc1, Hc2; reflexivity.
    - rewrite (H2w co' lc' r c Hin Hr Hc), Bool.orb_true_r; reflexivity. }
  assert (Hrow : forall rs cs t,
    let s := fst (emit_transpose_row_chunks d0 dt rs cs t) in
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall ro lr co lc r c, In (ro, lr) rs -> In (co, lc) cs -> (co <= r < co + lc)%nat -> (ro <= c < ro + lr)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (tld_out_buf d0)) r c = true)).
  { intros rs cs; induction rs as [|[ro lr] rest IH]; intro t;
      cbn [emit_transpose_row_chunks fst];
      [repeat split; try reflexivity; intros ? ? ? ? ? ? []|].
    destruct (emit_transpose_col_chunks d0 dt ro lr cs t) as [s1 t1] eqn:E1.
    destruct (emit_transpose_row_chunks d0 dt rest cs t1) as [s2 t2] eqn:E2.
    pose proof (Hcol ro lr cs t) as H1; rewrite E1 in H1; cbn [fst] in H1.
    specialize (IH t1); rewrite E2 in IH; cbn [fst] in IH |- *.
    destruct H1 as [H1f [H1o [H1u H1w]]]; destruct IH as [H2f [H2o [H2u H2w]]].
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    repeat split; try (rewrite forallb_app, ?H1f, ?H2f, ?H1o, ?H2o, ?H1u, ?H2u; reflexivity).
    intros ro' lr' co lc r c Hinr Hinc Hr Hc. rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hinr as [Heq | Hinr].
    - injection Heq as <- <-. rewrite (H1w co lc r c Hinc Hr Hc); reflexivity.
    - rewrite (H2w ro' lr' co lc r c Hinr Hinc Hr Hc), Bool.orb_true_r; reflexivity. }
  destruct (emit_transpose_row_chunks d0 dt _ _ tid) as [s0 t0] eqn:Er; injection H as <- <- <- <-.
  pose proof (Hrow (tile_peel_chunks (tld_rows d0) (transpose_tile_size caps))
                   (tile_peel_chunks (tld_cols d0) (transpose_tile_size caps)) tid) as Hr.
  rewrite Er in Hr; cbn [fst] in Hr.
  destruct Hr as [Hf [Ho [Hu Hw]]].
  repeat split; try assumption.
  intros sp Hsp Hout r c Hr0 Hc0.
  unfold transpose_leaf_shape_specs in Hsp; destruct Hsp as [<- | [<- | []]]; [|discriminate].
  cbn [thss_buf_pos thss_rows thss_cols] in Hr0, Hc0 |- *.
  destruct (tile_peel_chunks_complete (tld_cols d0) (transpose_tile_size caps) r Htr_pos Hr0) as [co [lc [Hinc Hr1]]].
  destruct (tile_peel_chunks_complete (tld_rows d0) (transpose_tile_size caps) c Htr_pos Hc0) as [ro [lr [Hinr Hc1]]].
  exact (Hw ro lr co lc r c Hinr Hinc Hr1 Hc1).
Qed.

Local Lemma lower_row_max_exact_leaf_exact_props :
  forall caps senv tid lo hi step iv body stmts d tid' specs,
    (0 < ttc_tile_p caps)%nat ->
    lower_row_max_exact_leaf caps TilePolicyExact senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    tile_stmts_exact_flatb stmts = true /\
    tile_stmts_only_load_reads_hbmb stmts = true /\
    tile_stmts_compute_dst_unslicedb stmts = true /\
    (forall sp, In sp specs -> thss_is_output sp = true ->
       forall r c, (r < thss_rows sp)%nat -> (c < thss_cols sp)%nat ->
         tile_stmts_const_hbm_writes_cellb stmts (tile_hbm_name (thss_buf_pos sp)) r c = true).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs Htp H.
  unfold lower_row_max_exact_leaf in H.
  destruct (recognize_row_max_exact_leaf senv lo hi step iv body) as [d0|]; [|discriminate].
  destruct (rmed_cols d0 <=? ttc_tile_f caps)%nat; [|discriminate].
  assert (Hrow : forall rs t,
    let s := fst (emit_row_max_exact_chunks d0 rs t) in
    tile_stmts_exact_flatb s = true /\
    tile_stmts_only_load_reads_hbmb s = true /\
    tile_stmts_compute_dst_unslicedb s = true /\
    (forall ro lr r c, In (ro, lr) rs -> (ro <= r < ro + lr)%nat -> (c < 1)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (rmed_out_buf d0)) r c = true)).
  { intros rs; induction rs as [|[ro lr] rest IH]; intro t;
      cbn [emit_row_max_exact_chunks emit_row_max_exact_chunk fst];
      [repeat split; try reflexivity; intros ? ? ? ? []|].
    destruct (emit_row_max_exact_chunks d0 rest (S (S t))) as [s2 t2] eqn:E2.
    specialize (IH (S (S t))); rewrite E2 in IH; cbn [fst] in IH |- *.
    destruct IH as [H2f [H2o [H2u H2w]]].
    unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
    repeat split; try (rewrite forallb_app; cbn; assumption).
    intros ro' lr' r c Hin Hr Hc. rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hin as [Heq | Hin].
    - injection Heq as <- <-. apply Bool.orb_true_iff; left.
      unfold tile_stmts_const_hbm_writes_cellb; cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
      rewrite String.eqb_refl, tile_slice_const_range_nat.
      change (tile_slice_const_range (TisRange (TixConst 0) (TixConst 1))) with (Some (0%nat, 1%nat)).
      assert (Hr1 : (ro <=? r)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hr2 : (r <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
      assert (Hc2 : (c <? 1)%nat = true) by (apply Nat.ltb_lt; lia).
      cbn [Nat.leb Nat.add]; rewrite Hr1, Hr2, Hc2; reflexivity.
    - rewrite (H2w ro' lr' r c Hin Hr Hc), Bool.orb_true_r; reflexivity. }
  destruct (emit_row_max_exact_chunks d0 _ tid) as [s0 t0] eqn:Er; injection H as <- <- <- <-.
  pose proof (Hrow (tile_peel_chunks (rmed_rows d0) (ttc_tile_p caps)) tid) as Hr.
  rewrite Er in Hr; cbn [fst] in Hr; destruct Hr as [Hf [Ho [Hu Hw]]].
  repeat split; try assumption.
  intros sp Hsp Hout r c Hr0 Hc0.
  unfold row_max_exact_leaf_shape_specs in Hsp; destruct Hsp as [<- | [<- | []]]; [|discriminate].
  cbn [thss_buf_pos thss_rows thss_cols] in Hr0, Hc0 |- *.
  destruct (tile_peel_chunks_complete (rmed_rows d0) (ttc_tile_p caps) r Htp Hr0) as [ro [lr [Hinr Hr1]]].
  exact (Hw ro lr r c Hinr Hr1 Hc0).
Qed.

Local Lemma lower_region_to_tile_exact_props :
  forall fuel caps expected senv tid r stmts cert tid' specs,
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    lower_region_to_tile fuel caps TilePolicyExact expected senv tid r = Some (stmts, cert, tid', specs) ->
    tile_stmts_exact_flatb stmts = true /\
    tile_stmts_only_load_reads_hbmb stmts = true /\
    tile_stmts_compute_dst_unslicedb stmts = true /\
    (forall sp, In sp specs -> thss_is_output sp = true ->
       forall r0 c0, (r0 < thss_rows sp)%nat -> (c0 < thss_cols sp)%nat ->
         tile_stmts_const_hbm_writes_cellb stmts (tile_hbm_name (thss_buf_pos sp)) r0 c0 = true).
Proof.
  induction fuel as [|fuel IH];
    intros caps expected senv tid r stmts cert tid' specs Htp Htf H;
    cbn [lower_region_to_tile] in H; [discriminate|].
  destruct (split_straight_region r) as [pre tail].
  destruct (run_straight_instrs false senv pre) as [senv1|]; [|discriminate].
  destruct tail as [k ids | instr rest].
  - destruct ids; [|discriminate]; destruct (exit_eqb k expected); [|discriminate].
    injection H as <- _ _ <-; repeat split; try reflexivity; intros sp [].
  - destruct instr; try discriminate.
    + destruct results, types; discriminate.
    + destruct arguments, initial, results, types; try discriminate.
      rewrite lower_contraction_leaf_rejects_exact, lower_row_reduce_leaf_rejects_exact,
              lower_affine_scan_leaf_rejects_exact in H.
      assert (Hfinish : forall s1 c1 tid1 sp1,
        tile_stmts_exact_flatb s1 = true ->
        tile_stmts_only_load_reads_hbmb s1 = true ->
        tile_stmts_compute_dst_unslicedb s1 = true ->
        (forall sp, In sp sp1 -> thss_is_output sp = true ->
           forall r0 c0, (r0 < thss_rows sp)%nat -> (c0 < thss_cols sp)%nat ->
             tile_stmts_const_hbm_writes_cellb s1 (tile_hbm_name (thss_buf_pos sp)) r0 c0 = true) ->
        match rest with
        | RegionEnd kr [] => if exit_eqb kr expected then Some (s1, c1, tid1, sp1) else None
        | _ => match lower_region_to_tile fuel caps TilePolicyExact expected (se_keep_mem_independent senv1) tid1 rest with
               | Some (s2, c2, tid2, sp2) => Some (app s1 s2, LrcSeq c1 c2, tid2, app sp1 sp2)
               | None => None
               end
        end = Some (stmts, cert, tid', specs) ->
        tile_stmts_exact_flatb stmts = true /\
        tile_stmts_only_load_reads_hbmb stmts = true /\
        tile_stmts_compute_dst_unslicedb stmts = true /\
        (forall sp, In sp specs -> thss_is_output sp = true ->
           forall r0 c0, (r0 < thss_rows sp)%nat -> (c0 < thss_cols sp)%nat ->
             tile_stmts_const_hbm_writes_cellb stmts (tile_hbm_name (thss_buf_pos sp)) r0 c0 = true)).
      { intros s1 c1 tid1 sp1 Hf1 Ho1 Hu1 Hw1 Hr.
        destruct rest as [kr [|? ?] | ir rr].
        - destruct (exit_eqb kr expected); [injection Hr as <- _ _ <-; repeat split; assumption | discriminate].
        - destruct (lower_region_to_tile fuel caps TilePolicyExact expected _ tid1 (RegionEnd kr (_ :: _)))
            as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
          injection Hr as <- _ _ <-.
          destruct (IH _ _ _ _ _ _ _ _ _ Htp Htf Er) as [Hf2 [Ho2 [Hu2 Hw2]]].
          unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
          repeat split; try (rewrite forallb_app; first [rewrite Hf1, Hf2 | rewrite Ho1, Ho2 | rewrite Hu1, Hu2]; reflexivity).
          intros sp Hsp Hout r0 c0 Hr0 Hc0; rewrite tile_stmts_const_hbm_writes_cellb_app.
          apply in_app_iff in Hsp as [Hsp | Hsp];
            [rewrite (Hw1 sp Hsp Hout r0 c0 Hr0 Hc0); reflexivity
            |rewrite (Hw2 sp Hsp Hout r0 c0 Hr0 Hc0), Bool.orb_true_r; reflexivity].
        - destruct (lower_region_to_tile fuel caps TilePolicyExact expected _ tid1 (RegionDo ir rr))
            as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
          injection Hr as <- _ _ <-.
          destruct (IH _ _ _ _ _ _ _ _ _ Htp Htf Er) as [Hf2 [Ho2 [Hu2 Hw2]]].
          unfold tile_stmts_exact_flatb, tile_stmts_only_load_reads_hbmb, tile_stmts_compute_dst_unslicedb in *.
          repeat split; try (rewrite forallb_app; first [rewrite Hf1, Hf2 | rewrite Ho1, Ho2 | rewrite Hu1, Hu2]; reflexivity).
          intros sp Hsp Hout r0 c0 Hr0 Hc0; rewrite tile_stmts_const_hbm_writes_cellb_app.
          apply in_app_iff in Hsp as [Hsp | Hsp];
            [rewrite (Hw1 sp Hsp Hout r0 c0 Hr0 Hc0); reflexivity
            |rewrite (Hw2 sp Hsp Hout r0 c0 Hr0 Hc0), Bool.orb_true_r; reflexivity]. }
      destruct (lower_elemwise_leaf caps TilePolicyExact senv1 tid lower upper step induction body)
        as [[[[s1 d1] tid1] sp1]|] eqn:Eel.
      * destruct (lower_elemwise_leaf_exact_props _ _ _ _ _ _ _ _ _ _ _ _ Htp Htf Eel) as [Hf1 [Ho1 [Hu1 Hw1]]].
        exact (Hfinish _ _ _ _ Hf1 Ho1 Hu1 Hw1 H).
      * destruct (lower_transpose_leaf caps TilePolicyExact senv1 tid lower upper step induction body)
          as [[[[s1 d1] tid1] sp1]|] eqn:Etr.
        -- destruct (lower_transpose_leaf_exact_props _ _ _ _ _ _ _ _ _ _ _ _ Htp Htf Etr) as [Hf1 [Ho1 [Hu1 Hw1]]].
           exact (Hfinish _ _ _ _ Hf1 Ho1 Hu1 Hw1 H).
        -- destruct (lower_row_max_exact_leaf caps TilePolicyExact senv1 tid lower upper step induction body)
             as [[[[s1 d1] tid1] sp1]|] eqn:Erm; [|discriminate].
           destruct (lower_row_max_exact_leaf_exact_props _ _ _ _ _ _ _ _ _ _ _ _ Htp Erm) as [Hf1 [Ho1 [Hu1 Hw1]]].
           exact (Hfinish _ _ _ _ Hf1 Ho1 Hu1 Hw1 H).
Qed.

Local Lemma build_hbm_decls_output_spec : forall bufs specs decls d,
  build_hbm_decls bufs specs = Some decls ->
  In d decls ->
  thd_is_output d = true ->
  exists sp,
    In sp specs /\
    thss_is_output sp = true /\
    thd_name d = tile_hbm_name (thss_buf_pos sp) /\
    hbm_decl_shape d = (thss_rows sp, thss_cols sp).
Proof.
  intros bufs specs decls d Hb Hd Hout.
  unfold build_hbm_decls in Hb.
  destruct (specs_consistentb specs && forallb _ specs) eqn:Ec; [|discriminate].
  apply Bool.andb_true_iff in Ec as [Hcon _].
  assert (Hpair : forall xs s1 s2,
            specs_consistentb xs = true ->
            In s1 xs -> In s2 xs ->
            thss_buf_pos s1 = thss_buf_pos s2 ->
            thss_rows s1 = thss_rows s2 /\ thss_cols s1 = thss_cols s2).
  { induction xs as [|s rest IH]; intros s1 s2 Hc H1 H2 Hp; [inversion H1|].
    cbn in Hc; apply Bool.andb_true_iff in Hc as [Hall Hrc]; rewrite forallb_forall in Hall.
    destruct H1 as [<-|H1], H2 as [<-|H2]; [split; reflexivity| | |exact (IH s1 s2 Hrc H1 H2 Hp)].
    - specialize (Hall s2 H2); unfold spec_shape_compatible in Hall; rewrite Hp, Nat.eqb_refl in Hall;
        apply Bool.andb_true_iff in Hall as [Hr Hc]; apply Nat.eqb_eq in Hr, Hc; auto.
    - specialize (Hall s1 H1); unfold spec_shape_compatible in Hall; rewrite <- Hp, Nat.eqb_refl in Hall;
        apply Bool.andb_true_iff in Hall as [Hr Hc]; apply Nat.eqb_eq in Hr, Hc; auto. }
  assert (Haux : forall bs ds,
            build_hbm_decls_aux bs specs = Some ds ->
            In d ds ->
            exists sp,
              In sp specs /\ thss_is_output sp = true /\
              thd_name d = tile_hbm_name (thss_buf_pos sp) /\
              hbm_decl_shape d = (thss_rows sp, thss_cols sp)).
  { clear -Hcon Hpair Hout.
    induction bs as [|pbi rest IH]; intros ds Haux Hin; cbn [build_hbm_decls_aux] in Haux;
      [injection Haux as <-; inversion Hin|].
    destruct (lookup_spec_for_buf specs (pbi_pos pbi)) as [sp0|] eqn:Elu.
    - destruct ((0 <? thss_rows sp0)%nat && (0 <? thss_cols sp0)%nat && _); [|discriminate].
      destruct (floating_format_to_tile_dtype (pbi_format pbi)); [|discriminate].
      destruct (build_hbm_decls_aux rest specs) as [ds'|] eqn:Er; [|discriminate].
      injection Haux as <-. destruct Hin as [<- | Hin]; [|exact (IH ds' eq_refl Hin)].
      cbn [thd_is_output thd_name hbm_decl_shape thd_static_shape] in Hout |- *.
      apply existsb_exists in Hout as [sp [Hsp Hcond]].
      apply Bool.andb_true_iff in Hcond as [Hpos Hout_sp]; apply Nat.eqb_eq in Hpos.
      unfold lookup_spec_for_buf in Elu; apply find_some in Elu as [Hsp0 Hpos0]; apply Nat.eqb_eq in Hpos0.
      destruct (Hpair specs sp0 sp Hcon Hsp0 Hsp (eq_trans Hpos0 (eq_sym Hpos))) as [Hr_eq Hc_eq].
      exists sp; rewrite Hpos, Hr_eq, Hc_eq; repeat split; assumption.
    - destruct ((0 <? Z.to_nat (pbi_extent pbi))%nat && (0 <? 1)%nat && _); [|discriminate].
      destruct (floating_format_to_tile_dtype (pbi_format pbi)); [|discriminate].
      destruct (build_hbm_decls_aux rest specs) as [ds'|] eqn:Er; [|discriminate].
      injection Haux as <-. destruct Hin as [<- | Hin]; [|exact (IH ds' eq_refl Hin)].
      cbn [thd_is_output] in Hout. apply existsb_exists in Hout as [sp [Hsp Hcond]].
      apply Bool.andb_true_iff in Hcond as [Hpos _]; apply Nat.eqb_eq in Hpos.
      unfold lookup_spec_for_buf in Elu.
      pose proof (find_none _ _ Elu sp Hsp) as Hnf; cbv beta in Hnf; rewrite Hpos, Nat.eqb_refl in Hnf; discriminate. }
  exact (Haux bufs decls Hb Hd).
Qed.

Local Lemma nki_hbm_alloc_names_not_read_from_filter : forall decls read_nms,
  let params := map thd_name (filter (fun d => negb (thd_is_output d) || existsb (String.eqb (thd_name d)) read_nms) decls) in
  forall nm,
    In nm (nki_hbm_alloc_names params decls) ->
    ~ In nm read_nms /\
    exists d, In d decls /\ thd_name d = nm /\ thd_is_output d = true.
Proof.
  intros decls read_nms params nm Hin.
  unfold nki_hbm_alloc_names in Hin. apply in_map_iff in Hin as [d [Hnm Hdf]].
  apply filter_In in Hdf as [Hd Hfr].
  unfold nki_hbm_is_fresh_alloc in Hfr; apply Bool.andb_true_iff in Hfr as [Hout Hnin].
  apply Bool.negb_true_iff in Hnin.
  split; [|exists d; repeat split; assumption].
  intro Hrd.
  assert (Hp : In (thd_name d) params).
  { subst params; apply in_map_iff; exists d; split; [reflexivity|].
    apply filter_In; split; [exact Hd|].
    apply Bool.orb_true_iff; right; apply existsb_exists; exists nm; split; [exact Hrd|].
    rewrite Hnm; apply String.eqb_refl. }
  assert (Hex : existsb (String.eqb (thd_name d)) params = true)
    by (apply existsb_exists; exists (thd_name d); split; [exact Hp | apply String.eqb_refl]).
  congruence.
Qed.

Local Lemma lower_normalized_to_tile_exact_trn_props :
  forall arch fn tp0,
    tile_arch_is_trn arch = true ->
    lower_normalized_to_tile arch TilePolicyExact fn = Some tp0 ->
    let alloc_nms := nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0) in
    tile_stmts_exact_flatb (tp_body tp0) = true /\
    tile_stmts_only_load_reads_hbmb (tp_body tp0) = true /\
    tile_stmts_compute_dst_unslicedb (tp_body tp0) = true /\
    tile_stmts_hbm_reads_avoidb alloc_nms (tp_body tp0) = true /\
    (forall d, In d (tp_hbm_decls tp0) -> In (thd_name d) alloc_nms ->
       let '(rows, cols) := hbm_decl_shape d in
       forall r c, (r < rows)%nat -> (c < cols)%nat ->
         tile_stmts_const_hbm_writes_cellb (tp_body tp0) (thd_name d) r c = true).
Proof.
  intros arch fn tp0 Htrn Hlow.
  unfold lower_normalized_to_tile, lower_normalized_to_tile_certified in Hlow.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (tile_target_caps_pos arch caps Ecaps) as [Htp [Htf [_ Hsc]]].
  specialize (Hsc Htrn).
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile _ caps TilePolicyExact ReturnExit _ 0%nat _)
    as [[[[stmts cert] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls _ specs) as [decls|] eqn:Ebd; [|discriminate].
  destruct (forallb (fun d => target_supports_tile_dtypeb caps (thd_dt d)) decls); [|discriminate].
  rewrite Hsc in Hlow; cbn [option_map fst] in Hlow; injection Hlow as <-.
  cbn [tp_body tp_param_names tp_hbm_decls].
  destruct (lower_region_to_tile_exact_props _ _ _ _ _ _ _ _ _ _ Htp Htf Elr) as [Hf [Ho [Hu Hw]]].
  repeat split; try assumption.
  - apply tile_stmts_only_load_to_avoid_read_names; [exact Ho|].
    intros nm Hnm.
    exact (proj1 (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names stmts) nm Hnm)).
  - intros d Hd Hnm.
    destruct (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names stmts) (thd_name d) Hnm)
      as [_ [d' [Hd' [Hnm_eq Hout']]]].
    assert (Hout : thd_is_output d = true).
    { (* In build_hbm_decls, decl names correspond to pbi_pos which are distinct via tile_hbm_name_inj?
         Wait: directly from Hnm! If d ∈ decls and thd_is_output d = false, then thd_name d ∈ param_names,
         contradicting thd_name d ∈ nki_hbm_alloc_names! *)
      destruct (thd_is_output d) eqn:Eo; [reflexivity|].
      exfalso.
      unfold nki_hbm_alloc_names in Hnm; apply in_map_iff in Hnm as [dx [Hnx Hfx]].
      apply filter_In in Hfx as [_ Hfr]; unfold nki_hbm_is_fresh_alloc in Hfr.
      apply Bool.andb_true_iff in Hfr as [_ Hnin]; apply Bool.negb_true_iff in Hnin.
      assert (Hp : In (thd_name d) (map thd_name (filter (fun d0 => negb (thd_is_output d0) || existsb (String.eqb (thd_name d0)) (tile_stmts_hbm_read_names stmts)) decls))).
      { apply in_map_iff; exists d; split; [reflexivity|]; apply filter_In; split; [exact Hd | rewrite Eo; reflexivity]. }
      assert (Hex : existsb (String.eqb (thd_name dx)) (map thd_name (filter (fun d0 => negb (thd_is_output d0) || existsb (String.eqb (thd_name d0)) (tile_stmts_hbm_read_names stmts)) decls)) = true)
        by (apply existsb_exists; exists (thd_name d); split; [exact Hp | rewrite Hnx; apply String.eqb_refl]).
      congruence. }
    destruct (build_hbm_decls_output_spec _ _ _ d Ebd Hd Hout) as [sp [Hsp [Hout_sp [Hnm_sp Hsh_sp]]]].
    rewrite Hsh_sp, Hnm_sp.
    intros r c Hr Hc; exact (Hw sp Hsp Hout_sp r c Hr Hc).
Qed.

Local Lemma adapt_exact_tile_program_trn_alloc_eq :
  forall arch sched sym call fn tp0 tp_ad,
    tile_arch_is_trn arch = true ->
    lower_normalized_to_tile arch TilePolicyExact fn = Some tp0 ->
    adapt_exact_tile_program arch sched sym call tp0 = Some tp_ad ->
    nki_hbm_alloc_names (tp_param_names tp_ad) (tp_hbm_decls tp_ad) =
    nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0).
Proof.
  intros arch sched sym call fn tp0 tp_ad Htrn Hlow Had.
  unfold lower_normalized_to_tile, lower_normalized_to_tile_certified in Hlow.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (tile_target_caps_pos arch caps Ecaps) as [_ [_ [_ Hsc]]]; specialize (Hsc Htrn).
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile _ caps TilePolicyExact ReturnExit _ 0%nat _)
    as [[[[stmts cert] tid'] specs]|]; [|discriminate].
  destruct (build_hbm_decls _ specs) as [decls|]; [|discriminate].
  destruct (forallb (fun d => target_supports_tile_dtypeb caps (thd_dt d)) decls); [|discriminate].
  rewrite Hsc in Hlow; cbn [option_map fst] in Hlow; injection Hlow as <-.
  unfold adapt_exact_tile_program in Had.
  rewrite Htrn in Had; cbn [tp_body tp_hbm_decls tp_arg_bufs tp_written_bufs] in Had.
  match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [ab'|]; [|discriminate] end.
  match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [wb'|]; [|discriminate] end.
  destruct (nat_nodupb ab'); [|discriminate].
  injection Had as <-.
  cbn [tp_param_names tp_hbm_decls].
  set (read_nms := tile_stmts_hbm_read_names stmts) in *.
  set (f := adapt_exact_hbm_decl true read_nms).
  assert (Hparams :
    map thd_name (filter (fun d => negb (thd_is_output d) || string_inb (thd_name d) read_nms) (map f decls)) =
    map thd_name (filter (fun d => negb (thd_is_output d) || existsb (String.eqb (thd_name d)) read_nms) decls)).
  { clear.
    assert (Hsin : forall s xs, string_inb s xs = existsb (String.eqb s) xs)
      by (intros s xs; induction xs as [|x xt IHx]; cbn; [reflexivity | rewrite IHx; reflexivity]).
    induction decls as [|d rest IH]; [reflexivity|].
    cbn [map filter].
    replace (negb (thd_is_output (f d)) || string_inb (thd_name (f d)) read_nms)
      with (negb (thd_is_output d) || existsb (String.eqb (thd_name d)) read_nms)
      by (unfold f, adapt_exact_hbm_decl; cbn [thd_is_output thd_name]; rewrite Hsin; reflexivity).
    destruct (negb (thd_is_output d) || existsb (String.eqb (thd_name d)) read_nms); cbn [map];
      [f_equal; exact IH | exact IH]. }
  rewrite Hparams.
  set (params := map thd_name (filter (fun d => negb (thd_is_output d) || existsb (String.eqb (thd_name d)) read_nms) decls)).
  unfold nki_hbm_alloc_names.
  generalize params; intro p0; clear params.
  clear -f. induction decls as [|d rest IH]; [reflexivity|].
  cbn [map filter].
  replace (nki_hbm_is_fresh_alloc p0 (f d)) with (nki_hbm_is_fresh_alloc p0 d)
    by (unfold nki_hbm_is_fresh_alloc, f, adapt_exact_hbm_decl; reflexivity).
  destruct (nki_hbm_is_fresh_alloc p0 d); cbn [map];
    [f_equal; exact IH | exact IH].
Qed.

Local Lemma lower_normalized_contraction_trn_props :
  forall arch fn tp0 d,
    tile_arch_is_trn arch = true ->
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, LrcContraction d) ->
    let alloc_nms := nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0) in
    tile_stmts_hbm_reads_avoidb alloc_nms (tp_body tp0) = true /\
    (forall nm, In nm alloc_nms -> nm = tile_hbm_name (cld_out_buf d)) /\
    (forall r c, (r < cld_m d)%nat -> (c < cld_n d)%nat ->
       tile_stmts_const_hbm_writes_cellb (tp_body tp0) (tile_hbm_name (cld_out_buf d)) r c = true) /\
    (forall d0, In d0 (tp_hbm_decls tp0) -> thd_name d0 = tile_hbm_name (cld_out_buf d) ->
       hbm_decl_shape d0 = (cld_m d, cld_n d)).
Proof.
  intros arch fn tp0 d Htrn Hcert.
  unfold lower_normalized_to_tile_certified in Hcert.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (tile_target_caps_pos arch caps Ecaps) as [Htp [Htf [_ Hsc]]]; specialize (Hsc Htrn).
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile _ caps TilePolicyBounded ReturnExit _ 0%nat _)
    as [[[[stmts cert0] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls _ specs) as [decls|] eqn:Ebd; [|discriminate].
  destruct (forallb (fun d0 => target_supports_tile_dtypeb caps (thd_dt d0)) decls); [|discriminate].
  rewrite Hsc in Hcert; injection Hcert as <- Hc0; subst cert0.
  cbn [tp_body tp_param_names tp_hbm_decls].
  (* Invert lower_region_to_tile for LrcContraction d *)
  assert (Hcl_ex : exists senv1 lo hi step iv body,
            lower_contraction_leaf caps TilePolicyBounded senv1 0%nat lo hi step iv body = Some (stmts, d, tid', specs)).
  { clear -Elr.
    destruct (S (region_depth (decoded_body (decoded_function_region fn)))) as [|fuel]; [discriminate|].
    cbn [lower_region_to_tile] in Elr.
    destruct (split_straight_region _) as [pre tail].
    destruct (run_straight_instrs false _ pre) as [senv1|]; [|discriminate].
    destruct tail as [k ids | instr rest].
    - destruct ids; [destruct (exit_eqb k ReturnExit); discriminate | discriminate].
    - destruct instr; try discriminate.
      + destruct results, types; try discriminate; destruct (ttc_allow_scoped_allocs caps); [|discriminate].
        destruct (se_lookup_bool _ _); [|discriminate]; destruct (bound_bool_to_tile_cond _); [|discriminate].
        destruct (lower_region_to_tile _ _ _ _ _ _ yes) as [[[[? ?] ?] ?]|]; [|discriminate].
        destruct (lower_region_to_tile _ _ _ _ _ _ no) as [[[[? ?] ?] ?]|]; [|discriminate].
        destruct rest as [kr [|? ?]|? ?]; [destruct (exit_eqb kr ReturnExit); discriminate | |];
          destruct (lower_region_to_tile _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; discriminate.
      + destruct arguments, initial, results, types; try discriminate.
        cbv zeta in Elr.
        match goal with
        | H : match ?lo with Some _ => _ | None => None end = Some _ |- _ =>
            destruct lo as [[[[s1 c1] tid1] sp1]|] eqn:Elo; [|discriminate]
        end.
        destruct rest as [kr [|? ?]|? ?];
          [destruct (exit_eqb kr ReturnExit); [injection Elr as Hs1 Hc1 Htid1 Hsp1; subst s1 c1 tid1 sp1 | discriminate]
          |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end
          |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end].
        destruct (lower_contraction_leaf caps TilePolicyBounded senv1 0%nat lower upper step induction body)
          as [[[[? ?] ?] ?]|] eqn:Ec;
          [injection Elo as ? ? ? ?; subst; exists senv1, lower, upper, step, induction, body; exact Ec|].
        repeat match goal with
        | H : match ?e with Some _ => _ | None => _ end = Some _ |- _ =>
            destruct e as [[[[? ?] ?] ?]|]; [discriminate|]
        end.
        destruct (check_unit_for_bounds senv1 lower upper step); [|discriminate].
        destruct (_ <? tile_index_bound); cbn [negb] in Elo; [|discriminate].
        match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end. }
  destruct Hcl_ex as [senv1 [lo [hi [step [iv [body Hcl]]]]]].
  unfold lower_contraction_leaf in Hcl.
  destruct (recognize_contraction_leaf TilePolicyBounded senv1 lo hi step iv body) as [d0|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_in_fmt d0)) as [in_dt|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_out_fmt d0)) as [out_dt|]; [|discriminate].
  destruct (emit_contraction_m_chunks caps d0 in_dt out_dt _ _ _ 0%nat) as [s_em t_em] eqn:Eem.
  injection Hcl as <- <- _ <-.
  assert (Hk_step : forall acc_ref mo lm no ln ko lk isf t,
    tile_ref_no_hbm_b acc_ref = true ->
    tile_stmts_only_load_reads_hbmb (fst (emit_contraction_k_step caps d0 in_dt acc_ref mo lm no ln ko lk isf t)) = true).
  { intros acc_ref mo lm no ln ko lk isf t Ha.
    unfold emit_contraction_k_step; destruct (ttc_needs_lhs_transpose caps), (cld_lhs_transposed d0);
      cbn; rewrite Ha; reflexivity. }
  assert (Hk_ch : forall acc_ref mo lm no ln isf ks t,
    tile_ref_no_hbm_b acc_ref = true ->
    tile_stmts_only_load_reads_hbmb (fst (emit_contraction_k_chunks caps d0 in_dt acc_ref mo lm no ln isf ks t)) = true).
  { intros acc_ref mo lm no ln isf ks; revert isf; induction ks as [|[ko lk] rest IH]; intros isf t Ha;
      cbn [emit_contraction_k_chunks fst]; [reflexivity|].
    destruct (emit_contraction_k_step caps d0 in_dt acc_ref mo lm no ln ko lk isf t) as [s1 t1] eqn:E1.
    destruct (emit_contraction_k_chunks caps d0 in_dt acc_ref mo lm no ln false rest t1) as [s2 t2] eqn:E2.
    pose proof (Hk_step acc_ref mo lm no ln ko lk isf t Ha) as H1; rewrite E1 in H1; cbn [fst] in H1.
    specialize (IH false t1 Ha); rewrite E2 in IH; cbn [fst] in IH |- *.
    unfold tile_stmts_only_load_reads_hbmb in *; rewrite forallb_app, H1, IH; reflexivity. }
  assert (Htile : forall mo lm no ln ks t,
    let s := fst (emit_contraction_tile caps d0 in_dt out_dt mo lm no ln ks t) in
    tile_stmts_only_load_reads_hbmb s = true /\
    (forall r c, (mo <= r < mo + lm)%nat -> (no <= c < no + ln)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (cld_out_buf d0)) r c = true)).
  { intros mo lm no ln ks t. unfold emit_contraction_tile.
    destruct (ttc_needs_lhs_transpose caps);
      match goal with
      | |- context [emit_contraction_k_chunks caps d0 in_dt ?ar mo lm no ln true ks ?t0] =>
          destruct (emit_contraction_k_chunks caps d0 in_dt ar mo lm no ln true ks t0) as [sk tk] eqn:Ek;
          pose proof (Hk_ch ar mo lm no ln true ks t0 eq_refl) as Hsk; rewrite Ek in Hsk; cbn [fst] in Hsk
      end;
      destruct out_dt; cbn [fst];
      (split;
       [unfold tile_stmts_only_load_reads_hbmb in *; cbn [forallb]; rewrite forallb_app, Hsk; reflexivity
       |intros r c Hr Hc;
        unfold tile_stmts_const_hbm_writes_cellb; cbn [existsb]; rewrite !existsb_app;
        apply Bool.orb_true_iff; right; apply Bool.orb_true_iff; right;
        cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices];
        rewrite String.eqb_refl, !tile_slice_const_range_nat;
        assert (Hr1 : (mo <=? r)%nat = true) by (apply Nat.leb_le; lia);
        assert (Hr2 : (r <? mo + lm)%nat = true) by (apply Nat.ltb_lt; lia);
        assert (Hc1 : (no <=? c)%nat = true) by (apply Nat.leb_le; lia);
        assert (Hc2 : (c <? no + ln)%nat = true) by (apply Nat.ltb_lt; lia);
        rewrite Hr1, Hr2, Hc1, Hc2; cbn [andb orb]; rewrite ?Bool.orb_true_r; reflexivity]). }
  assert (Hn : forall mo lm ns ks t,
    let s := fst (emit_contraction_n_chunks caps d0 in_dt out_dt mo lm ns ks t) in
    tile_stmts_only_load_reads_hbmb s = true /\
    (forall no ln r c, In (no, ln) ns -> (mo <= r < mo + lm)%nat -> (no <= c < no + ln)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (cld_out_buf d0)) r c = true)).
  { intros mo lm ns ks; induction ns as [|[no ln] rest IH]; intro t; cbn [emit_contraction_n_chunks fst];
      [split; [reflexivity | intros ? ? ? ? []]|].
    destruct (emit_contraction_tile caps d0 in_dt out_dt mo lm no ln ks t) as [s1 t1] eqn:E1.
    destruct (emit_contraction_n_chunks caps d0 in_dt out_dt mo lm rest ks t1) as [s2 t2] eqn:E2.
    pose proof (Htile mo lm no ln ks t) as H1; rewrite E1 in H1; cbn [fst] in H1.
    specialize (IH t1); rewrite E2 in IH; cbn [fst] in IH |- *.
    destruct H1 as [H1o H1w]; destruct IH as [H2o H2w].
    split; [unfold tile_stmts_only_load_reads_hbmb in *; rewrite forallb_app, H1o, H2o; reflexivity|].
    intros no' ln' r c Hin Hr Hc; rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hin as [Heq | Hin]; [injection Heq as <- <-; rewrite (H1w r c Hr Hc); reflexivity
                                 |rewrite (H2w no' ln' r c Hin Hr Hc), Bool.orb_true_r; reflexivity]. }
  assert (Hm : forall ms ns ks t,
    let s := fst (emit_contraction_m_chunks caps d0 in_dt out_dt ms ns ks t) in
    tile_stmts_only_load_reads_hbmb s = true /\
    (forall mo lm no ln r c, In (mo, lm) ms -> In (no, ln) ns -> (mo <= r < mo + lm)%nat -> (no <= c < no + ln)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (cld_out_buf d0)) r c = true)).
  { intros ms ns ks; induction ms as [|[mo lm] rest IH]; intro t; cbn [emit_contraction_m_chunks fst];
      [split; [reflexivity | intros ? ? ? ? ? ? []]|].
    destruct (emit_contraction_n_chunks caps d0 in_dt out_dt mo lm ns ks t) as [s1 t1] eqn:E1.
    destruct (emit_contraction_m_chunks caps d0 in_dt out_dt rest ns ks t1) as [s2 t2] eqn:E2.
    pose proof (Hn mo lm ns ks t) as H1; rewrite E1 in H1; cbn [fst] in H1.
    specialize (IH t1); rewrite E2 in IH; cbn [fst] in IH |- *.
    destruct H1 as [H1o H1w]; destruct IH as [H2o H2w].
    split; [unfold tile_stmts_only_load_reads_hbmb in *; rewrite forallb_app, H1o, H2o; reflexivity|].
    intros mo' lm' no ln r c Hinm Hinn Hr Hc; rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hinm as [Heq | Hinm]; [injection Heq as <- <-; rewrite (H1w no ln r c Hinn Hr Hc); reflexivity
                                   |rewrite (H2w mo' lm' no ln r c Hinm Hinn Hr Hc), Bool.orb_true_r; reflexivity]. }
  pose proof (Hm (tile_peel_chunks (cld_m d0) (ttc_tile_p caps))
                 (tile_peel_chunks (cld_n d0) (ttc_tile_f caps))
                 (tile_peel_chunks (cld_k d0) (ttc_tile_k caps)) 0%nat) as Hres.
  rewrite Eem in Hres; cbn [fst] in Hres; destruct Hres as [Honly Hcov].
  repeat split.
  - apply tile_stmts_only_load_to_avoid_read_names; [exact Honly|].
    intros nm Hnm; exact (proj1 (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names s_em) nm Hnm)).
  - intros nm Hnm.
    destruct (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names s_em) nm Hnm)
      as [_ [dx [Hdx [Hdx_nm Hdx_out]]]].
    destruct (build_hbm_decls_output_spec _ _ _ dx Ebd Hdx Hdx_out) as [sp [Hsp [Hout_sp [Hnm_sp _]]]].
    unfold contraction_leaf_shape_specs in Hsp.
    destruct (cld_lhs_transposed d0); cbn [In] in Hsp;
      destruct Hsp as [<- | [<- | [<- | []]]]; try discriminate;
      rewrite <- Hdx_nm, Hnm_sp; reflexivity.
  - intros r c Hr Hc.
    destruct (tile_peel_chunks_complete (cld_m d0) (ttc_tile_p caps) r Htp Hr) as [mo [lm [Hinm Hr0]]].
    destruct (tile_peel_chunks_complete (cld_n d0) (ttc_tile_f caps) c Htf Hc) as [no [ln [Hinn Hc0]]].
    exact (Hcov mo lm no ln r c Hinm Hinn Hr0 Hc0).
  - intros d1 Hd1 Hnm1.
    assert (Hout1 : thd_is_output d1 = true).
    { clear -Ebd Hd1 Hnm1.
      unfold build_hbm_decls in Ebd.
      destruct (specs_consistentb _ && forallb _ _); [|discriminate].
      induction (extract_param_bufs (decoded_function_parameters fn)) as [|pbi rest IH] in decls, Ebd, Hd1 |- *;
        cbn [build_hbm_decls_aux] in Ebd; [injection Ebd as <-; inversion Hd1|].
      destruct (lookup_spec_for_buf _ (pbi_pos pbi)) as [sp0|];
        destruct (_ && _ && _); try discriminate;
        destruct (floating_format_to_tile_dtype (pbi_format pbi)); try discriminate;
        destruct (build_hbm_decls_aux rest _) as [ds'|] eqn:Er; try discriminate;
        injection Ebd as <-; destruct Hd1 as [<- | Hd1]; [|exact (IH ds' eq_refl Hd1)| |exact (IH ds' eq_refl Hd1)];
        cbn [thd_name thd_is_output] in Hnm1 |- *;
        apply tile_hbm_name_inj in Hnm1;
        unfold contraction_leaf_shape_specs; cbv zeta; cbn [existsb thss_buf_pos thss_is_output];
        rewrite Hnm1, Nat.eqb_refl; reflexivity. }
    destruct (build_hbm_decls_output_spec _ _ _ d1 Ebd Hd1 Hout1) as [sp [Hsp [Hout_sp [_ Hsh]]]].
    unfold contraction_leaf_shape_specs in Hsp.
    destruct (cld_lhs_transposed d0); cbn [In] in Hsp;
      destruct Hsp as [<- | [<- | [<- | []]]]; try discriminate; exact Hsh.
Qed.

Local Lemma lower_normalized_row_reduce_trn_props :
  forall arch fn tp0 d,
    tile_arch_is_trn arch = true ->
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, LrcRowReduce d) ->
    let alloc_nms := nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0) in
    tile_stmts_hbm_reads_avoidb alloc_nms (tp_body tp0) = true /\
    (forall nm, In nm alloc_nms -> nm = tile_hbm_name (rrd_out_buf d)) /\
    (forall r c, (r < rrd_rows d)%nat -> (c < rrd_cols d)%nat ->
       tile_stmts_const_hbm_writes_cellb (tp_body tp0) (tile_hbm_name (rrd_out_buf d)) r c = true).
Proof.
  intros arch fn tp0 d Htrn Hcert.
  unfold lower_normalized_to_tile_certified in Hcert.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (tile_target_caps_pos arch caps Ecaps) as [Htp [_ [_ Hsc]]]; specialize (Hsc Htrn).
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile _ caps TilePolicyBounded ReturnExit _ 0%nat _)
    as [[[[stmts cert0] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls _ specs) as [decls|] eqn:Ebd; [|discriminate].
  destruct (forallb (fun d0 => target_supports_tile_dtypeb caps (thd_dt d0)) decls); [|discriminate].
  rewrite Hsc in Hcert; injection Hcert as <- Hc0; subst cert0.
  cbn [tp_body tp_param_names tp_hbm_decls].
  assert (Hrr_ex : exists senv1 lo hi step iv body,
            lower_row_reduce_leaf caps TilePolicyBounded senv1 0%nat lo hi step iv body = Some (stmts, d, tid', specs)).
  { clear -Elr.
    destruct (S (region_depth (decoded_body (decoded_function_region fn)))) as [|fuel]; [discriminate|].
    cbn [lower_region_to_tile] in Elr.
    destruct (split_straight_region _) as [pre tail].
    destruct (run_straight_instrs false _ pre) as [senv1|]; [|discriminate].
    destruct tail as [k ids | instr rest].
    - destruct ids; [destruct (exit_eqb k ReturnExit); discriminate | discriminate].
    - destruct instr; try discriminate.
      + destruct results, types; try discriminate; destruct (ttc_allow_scoped_allocs caps); [|discriminate].
        destruct (se_lookup_bool _ _); [|discriminate]; destruct (bound_bool_to_tile_cond _); [|discriminate].
        destruct (lower_region_to_tile _ _ _ _ _ _ yes) as [[[[? ?] ?] ?]|]; [|discriminate].
        destruct (lower_region_to_tile _ _ _ _ _ _ no) as [[[[? ?] ?] ?]|]; [|discriminate].
        destruct rest as [kr [|? ?]|? ?]; [destruct (exit_eqb kr ReturnExit); discriminate | |];
          destruct (lower_region_to_tile _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; discriminate.
      + destruct arguments, initial, results, types; try discriminate.
        cbv zeta in Elr.
        match goal with
        | H : match ?lo with Some _ => _ | None => None end = Some _ |- _ =>
            destruct lo as [[[[s1 c1] tid1] sp1]|] eqn:Elo; [|discriminate]
        end.
        destruct rest as [kr [|? ?]|? ?];
          [destruct (exit_eqb kr ReturnExit); [injection Elr as Hs1 Hc1 Htid1 Hsp1; subst s1 c1 tid1 sp1 | discriminate]
          |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end
          |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end].
        destruct (lower_contraction_leaf caps TilePolicyBounded senv1 0%nat lower upper step induction body)
          as [[[[? ?] ?] ?]|]; [discriminate|].
        destruct (lower_row_reduce_leaf caps TilePolicyBounded senv1 0%nat lower upper step induction body)
          as [[[[? ?] ?] ?]|] eqn:Err;
          [injection Elo as ? ? ? ?; subst; exists senv1, lower, upper, step, induction, body; exact Err|].
        repeat match goal with
        | H : match ?e with Some _ => _ | None => _ end = Some _ |- _ =>
            destruct e as [[[[? ?] ?] ?]|]; [discriminate|]
        end.
        destruct (check_unit_for_bounds senv1 lower upper step); [|discriminate].
        destruct (_ <? tile_index_bound); cbn [negb] in Elo; [|discriminate].
        match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end. }
  destruct Hrr_ex as [senv1 [lo [hi [step [iv [body Hrr]]]]]].
  unfold lower_row_reduce_leaf in Hrr.
  destruct (recognize_row_reduce_leaf TilePolicyBounded senv1 lo hi step iv body) as [d0|]; [|discriminate].
  destruct (rrd_cols d0 <=? ttc_tile_f caps)%nat; [|discriminate].
  destruct (emit_row_reduce_chunks d0 _ 0%nat) as [[s_em t_em]|] eqn:Eem; [|discriminate].
  injection Hrr as <- <- _ <-.
  assert (Hch : forall ro lr t s t',
    emit_row_reduce_chunk d0 ro lr t = Some (s, t') ->
    tile_stmts_only_load_reads_hbmb s = true /\
    (forall r c, (ro <= r < ro + lr)%nat -> (c < rrd_cols d0)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (rrd_out_buf d0)) r c = true)).
  { intros ro lr t s t' Hc; unfold emit_row_reduce_chunk in Hc.
    destruct (rrd_kind d0).
    - destruct (fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d0)) as [eps_sc|] eqn:Eeps; [|discriminate].
      assert (Heps_nh : tile_scalar_no_hbm_b eps_sc = true).
      { destruct (fp32_raw_to_bounded_tile_scalar_valid _ _ Eeps) as [_ [_ [[? [_ ->]] | [? [? [? [_ [_ ->]]]]]]]];
          [reflexivity | destruct (0 <=? _)%Z; reflexivity]. }
      destruct (rrd_weight_buf d0) as [wb|]; injection Hc as <- _; split.
      + unfold tile_stmts_only_load_reads_hbmb; cbn; rewrite Heps_nh; reflexivity.
      + intros r c Hr Hc'.
        unfold tile_stmts_const_hbm_writes_cellb; cbn [app existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
        rewrite String.eqb_refl, tile_slice_const_range_nat.
        change (TisRange (TixConst 0) (TixConst (Z.of_nat (rrd_cols d0))))
          with (TisRange (TixConst (Z.of_nat 0)) (TixConst (Z.of_nat (0 + rrd_cols d0)))).
        rewrite tile_slice_const_range_nat.
        assert (Hr1 : (ro <=? r)%nat = true) by (apply Nat.leb_le; lia).
        assert (Hr2 : (r <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
        assert (Hc2 : (c <? 0 + rrd_cols d0)%nat = true) by (apply Nat.ltb_lt; lia).
        cbn [Nat.leb]; rewrite Hr1, Hr2, Hc2; cbn [andb orb]; rewrite ?Bool.orb_true_r; reflexivity.
      + unfold tile_stmts_only_load_reads_hbmb; cbn; rewrite Heps_nh; reflexivity.
      + intros r c Hr Hc'.
        unfold tile_stmts_const_hbm_writes_cellb; cbn [app existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
        rewrite String.eqb_refl, tile_slice_const_range_nat.
        change (TisRange (TixConst 0) (TixConst (Z.of_nat (rrd_cols d0))))
          with (TisRange (TixConst (Z.of_nat 0)) (TixConst (Z.of_nat (0 + rrd_cols d0)))).
        rewrite tile_slice_const_range_nat.
        assert (Hr1 : (ro <=? r)%nat = true) by (apply Nat.leb_le; lia).
        assert (Hr2 : (r <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
        assert (Hc2 : (c <? 0 + rrd_cols d0)%nat = true) by (apply Nat.ltb_lt; lia).
        cbn [Nat.leb]; rewrite Hr1, Hr2, Hc2; cbn [andb orb]; rewrite ?Bool.orb_true_r; reflexivity.
    - injection Hc as <- _; split; [reflexivity|].
      intros r c Hr Hc'.
      unfold tile_stmts_const_hbm_writes_cellb; cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
      rewrite String.eqb_refl, tile_slice_const_range_nat.
      change (TisRange (TixConst 0) (TixConst (Z.of_nat (rrd_cols d0))))
        with (TisRange (TixConst (Z.of_nat 0)) (TixConst (Z.of_nat (0 + rrd_cols d0)))).
      rewrite tile_slice_const_range_nat.
      assert (Hr1 : (ro <=? r)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hr2 : (r <? ro + lr)%nat = true) by (apply Nat.ltb_lt; lia).
      assert (Hc2 : (c <? 0 + rrd_cols d0)%nat = true) by (apply Nat.ltb_lt; lia).
      cbn [Nat.leb]; rewrite Hr1, Hr2, Hc2; cbn [andb orb]; rewrite ?Bool.orb_true_r; reflexivity. }
  assert (Hrows : forall rs t s t',
    emit_row_reduce_chunks d0 rs t = Some (s, t') ->
    tile_stmts_only_load_reads_hbmb s = true /\
    (forall ro lr r c, In (ro, lr) rs -> (ro <= r < ro + lr)%nat -> (c < rrd_cols d0)%nat ->
       tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (rrd_out_buf d0)) r c = true)).
  { induction rs as [|[ro lr] rest IH]; intros t s t' Hr; cbn in Hr;
      [injection Hr as <- _; split; [reflexivity | intros ? ? ? ? []]|].
    destruct (emit_row_reduce_chunk d0 ro lr t) as [[s1 t1]|] eqn:E1; [|discriminate].
    destruct (emit_row_reduce_chunks d0 rest t1) as [[s2 t2]|] eqn:E2; [|discriminate].
    injection Hr as <- _.
    destruct (Hch _ _ _ _ _ E1) as [H1o H1w]; destruct (IH _ _ _ E2) as [H2o H2w].
    split; [unfold tile_stmts_only_load_reads_hbmb in *; rewrite forallb_app, H1o, H2o; reflexivity|].
    intros ro' lr' r c Hin Hr0 Hc0; rewrite tile_stmts_const_hbm_writes_cellb_app.
    destruct Hin as [Heq | Hin]; [injection Heq as <- <-; rewrite (H1w r c Hr0 Hc0); reflexivity
                                 |rewrite (H2w ro' lr' r c Hin Hr0 Hc0), Bool.orb_true_r; reflexivity]. }
  destruct (Hrows _ _ _ _ Eem) as [Honly Hcov].
  repeat split.
  - apply tile_stmts_only_load_to_avoid_read_names; [exact Honly|].
    intros nm Hnm; exact (proj1 (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names s_em) nm Hnm)).
  - intros nm Hnm.
    destruct (nki_hbm_alloc_names_not_read_from_filter decls (tile_stmts_hbm_read_names s_em) nm Hnm)
      as [_ [dx [Hdx [Hdx_nm Hdx_out]]]].
    destruct (build_hbm_decls_output_spec _ _ _ dx Ebd Hdx Hdx_out) as [sp [Hsp [Hout_sp [Hnm_sp _]]]].
    unfold row_reduce_leaf_shape_specs in Hsp.
    destruct (rrd_weight_buf d0) as [wb|]; cbn [app In] in Hsp;
      [destruct Hsp as [<- | [<- | [<- | []]]] | destruct Hsp as [<- | [<- | []]]];
      try discriminate; rewrite <- Hdx_nm, Hnm_sp; reflexivity.
  - intros r c Hr Hc.
    destruct (tile_peel_chunks_complete (rrd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hr0]]].
    exact (Hcov ro lr r c Hin Hr0 Hc).
Qed.

Local Lemma emit_online_sdpa_trn_props :
  forall arch d tp_sdpa,
    tile_arch_is_trn arch = true ->
    emit_online_sdpa_tile_program arch d = Some tp_sdpa ->
    let alloc_nms := nki_hbm_alloc_names (tp_param_names tp_sdpa) (tp_hbm_decls tp_sdpa) in
    (forall nm, In nm alloc_nms -> nm = tile_hbm_name (osd_out_buf d)) /\
    (forall r c, (r < osd_sq d)%nat -> (c < osd_dv d)%nat ->
       tile_stmts_const_hbm_writes_cellb (tp_body tp_sdpa) (tile_hbm_name (osd_out_buf d)) r c = true).
Proof.
  intros arch d tp_sdpa Htrn Hsdpa.
  unfold emit_online_sdpa_tile_program in Hsdpa.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (tile_target_caps_pos arch caps Ecaps) as [Htp [_ [_ Hsc]]]; specialize (Hsc Htrn).
  destruct (online_sdpa_desc_validb caps d); cbn [negb] in Hsdpa; [|discriminate].
  destruct (emit_online_sdpa_q_chunks caps d _ _ 0%nat) as [[stmts tid']|] eqn:Eqc; [|discriminate].
  rewrite Hsc in Hsdpa; injection Hsdpa as <-.
  cbn [tp_param_names tp_hbm_decls tp_body].
  split.
  - intros nm Hnm. unfold nki_hbm_alloc_names, online_sdpa_hbm_decls, nki_hbm_is_fresh_alloc in Hnm.
    cbn [filter map thd_is_output thd_name andb] in Hnm.
    destruct (negb (existsb (String.eqb (tile_hbm_name (osd_out_buf d))) _)); cbn in Hnm;
      [destruct Hnm as [<- | []]; reflexivity | contradiction].
  - assert (Hch : forall qo lq kvs t s t',
      emit_online_sdpa_q_chunk caps d qo lq kvs t = Some (s, t') ->
      forall r c, (qo <= r < qo + lq)%nat -> (c < osd_dv d)%nat ->
        tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (osd_out_buf d)) r c = true).
    { intros qo lq kvs t s t' Hc; unfold emit_online_sdpa_q_chunk in Hc.
      destruct kvs as [|[kv0 lkv0] kvr]; [discriminate|].
      destruct (emit_online_sdpa_kv_first caps d t lq kv0 lkv0 (S t)) as [[[[sf tm0] tl0] to0] tid1].
      destruct (emit_online_sdpa_kv_rest caps d t lq kvr tm0 tl0 to0 tid1) as [[[[sr tmf] tlf] tof] tid2].
      injection Hc as <- _.
      intros r c Hr Hc'.
      unfold tile_stmts_const_hbm_writes_cellb; cbn [app existsb]; rewrite !existsb_app;
      cbn [existsb tile_stmt_const_hbm_write_cellb tr_id tr_slices].
      rewrite String.eqb_refl, tile_slice_const_range_nat.
      change (TisRange (TixConst 0) (TixConst (Z.of_nat (osd_dv d))))
        with (TisRange (TixConst (Z.of_nat 0)) (TixConst (Z.of_nat (0 + osd_dv d)))).
      rewrite tile_slice_const_range_nat.
      assert (Hr1 : (qo <=? r)%nat = true) by (apply Nat.leb_le; lia).
      assert (Hr2 : (r <? qo + lq)%nat = true) by (apply Nat.ltb_lt; lia).
      assert (Hc2 : (c <? 0 + osd_dv d)%nat = true) by (apply Nat.ltb_lt; lia).
      cbn [Nat.leb]; rewrite Hr1, Hr2, Hc2; cbn [andb orb]; rewrite !Bool.orb_true_r; reflexivity. }
    assert (Hqs : forall qs kvs t s t',
      emit_online_sdpa_q_chunks caps d qs kvs t = Some (s, t') ->
      forall qo lq r c, In (qo, lq) qs -> (qo <= r < qo + lq)%nat -> (c < osd_dv d)%nat ->
        tile_stmts_const_hbm_writes_cellb s (tile_hbm_name (osd_out_buf d)) r c = true).
    { induction qs as [|[qo lq] rest IH]; intros kvs t s t' Hq; cbn in Hq;
        [injection Hq as <- _; intros ? ? ? ? []|].
      destruct (emit_online_sdpa_q_chunk caps d qo lq kvs t) as [[s1 t1]|] eqn:E1; [|discriminate].
      destruct (emit_online_sdpa_q_chunks caps d rest kvs t1) as [[s2 t2]|] eqn:E2; [|discriminate].
      injection Hq as <- _.
      intros qo' lq' r c Hin Hr Hc; rewrite tile_stmts_const_hbm_writes_cellb_app.
      destruct Hin as [Heq | Hin]; [injection Heq as <- <-; rewrite (Hch _ _ _ _ _ _ E1 r c Hr Hc); reflexivity
                                   |rewrite (IH _ _ _ _ E2 qo' lq' r c Hin Hr Hc), Bool.orb_true_r; reflexivity]. }
    intros r c Hr Hc.
    destruct (tile_peel_chunks_complete (osd_sq d) (ttc_tile_p caps) r Htp Hr) as [qo [lq [Hin Hr0]]].
    exact (Hqs _ _ _ _ _ Eqc qo lq r c Hin Hr0 Hc).
Qed.

(** ** 5. End-to-End Tier 1 + Tier 2A-2D Refinement Theorems (Trainium NKI & TPU Mosaic) *)

Local Lemma nki_target_gen_arch : forall target gen,
  nki_target_gen target = Some gen ->
  selection_architecture (selected_identity target) =
  match gen with TrnNCv2 => "nc_v2"%string | TrnNCv3 => "nc_v3"%string end.
Proof.
  intros target gen H. unfold nki_target_gen in H.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string) eqn:E2.
  - apply String.eqb_eq in E2. injection H as <-. exact E2.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string) eqn:E3.
    + apply String.eqb_eq in E3. injection H as <-. exact E3.
    + discriminate.
Qed.

Local Lemma mosaic_target_gen_arch : forall target gen,
  mosaic_target_gen target = Some gen ->
  selection_architecture (selected_identity target) =
  match gen with TpuV5e => "tpu_v5e"%string | TpuV6e => "tpu_v6e"%string end.
Proof.
  intros target gen H. unfold mosaic_target_gen in H.
  destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v5e"%string) eqn:E5.
  - apply String.eqb_eq in E5. injection H as <-. exact E5.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v6e"%string) eqn:E6.
    + apply String.eqb_eq in E6. injection H as <-. exact E6.
    + discriminate.
Qed.

(** End-to-end master refinement theorem for AWS Trainium NKI ([trn1@v0] & [trn2@v0]).
    Connects ANY Tier 1 [SourceApi] session handle (in [SerialSourceStage checked])
    through Tier 2A ([lower_normalized_to_tile]), Tier 2B ([run_tile_target_passes]),
    Tier 2C ([allocate_tile_program]), and Tier 2D ([compile_tile_program_to_artifact]
    + [emit_verified_nki_kernel]) back to [SourceGuarantee.source_outcome] of the
    ORIGINAL untouched admitted source module:
    - Exact mode ([pol_str = "exact"]): ZERO extra hardware-law hypotheses,
      bit-for-bit IEEE-754 binary32 HBM correspondence against [final_mem] (a proved
      outcome of [session_original]).
    - Bounded mode ([pol_str = "bounded"]): big-step operational refinement from
      emitted NKI AST back to [tp0] with identical [tes_hbm], direct
      [cert_bounded_hbm_step] on [tes_hbm tst0 -> tes_hbm st_tile] tied to the
      caller's [listed_memory entries] via [hbm_mem_state_rel], and
      [tile_program_refines_source]. *)
Theorem source_api_tile_nki_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked pol_str sched art values entries,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle pol_str sched = Some art ->
    cta_backend art = "neuron-nki"%string ->
    source_api_input_check target session handle values entries = true ->
    exists arguments final_mem pol tp0 tp trn_pl nk gen st_s,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let arch := selection_architecture (selected_identity target) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      (* 1. Tier 1 Original Source Guarantee *)
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      (* 2. Tier 2A-2D Compilation, Port Legality, & All-Paths Lifecycle / Physical Disjointness *)
      parse_tile_numerical_policy pol_str = Some pol /\
      lower_normalized_to_tile arch pol fn = Some tp0 /\
      tp = run_tile_target_passes sched pol tp0 /\
      allocate_tile_program arch tp = Some (PlTrn trn_pl) /\
      allocate_trn_tile_program gen tp = Some trn_pl /\
      trn_tile_program_sound_prop gen tp trn_pl /\
      emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
      nki_target_gen target = Some gen /\
      nki_stmts_ports_legalb gen (nk_body nk) = true /\
      nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
        (nk_body nk) trn_lifecycle_init
        (fun _ st_end =>
           trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
           forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
      nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
        trn_lifecycle_init = Some st_s /\
      (forall st id1 r1 z1 id2 r2 z2,
         trn_lifecycle_inv (trn_sbuf_part_bytes gen) st ->
         In (id1, r1, z1) (tls_sbuf_live st) ->
         In (id2, r2, z2) (tls_sbuf_live st) ->
         id1 <> id2 ->
         sbuf_rect_disjointb r1 r2 = true /\
         (forall p f, ~ (sbuf_rect_contains r1 p f /\ sbuf_rect_contains r2 p f))) /\
      cta_policy art = tile_numerical_policy_name pol /\
      cta_lnc_cores art = tp_lnc_cores tp /\
      (pol = TilePolicyExact -> cta_premises art = []) /\
      (* 3. Exact-Mode End-to-End Bit-for-Bit Operational Refinement (ZERO Extra Hypotheses!) *)
      (pol_str = "exact"%string ->
       forall tst0 tst1,
         hbm_mem_state_rel iw cfg (execution_access_context ctx)
           (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
           (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
         eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
         hbm_mem_state_rel iw cfg (execution_access_context ctx)
           (argument_environment arguments) final_mem (tes_hbm tst1)
           (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn))) /\
      (* 4. Bounded-Mode End-to-End Operational + Compositional HBM Step Refinement *)
      (pol_str = "bounded"%string ->
       forall hw tst0 tst1,
         nki_hw_laws TilePolicyBounded hw ->
         tile_target_pass_hw_laws TilePolicyBounded hw ->
         nki_neg_nan_ok hw (tp_body tp) ->
         eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
         exists st0_alloc st_tile caps cert,
           tile_target_caps_of_arch arch = Some caps /\
           lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, cert) /\
           hbm_alloc_frame (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) tst0 st0_alloc /\
           eval_tile_stmts hw st0_alloc (tp_body tp0) st_tile /\
           (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
           cert_bounded_hbm_step caps hw cert (tes_hbm st0_alloc) (tes_hbm st_tile) /\
           (hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            Forall2 (hbm_buf_corresponds iw cfg (execution_access_context ctx)
                       (argument_environment arguments) (listed_memory entries) (tes_hbm tst0))
              (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn))) /\
           tile_program_refines_source arch hw TilePolicyBounded fn tp0).
Proof.
  intros target session handle checked pol_str sched art values entries
         Hser Hcomp Hbe Hcheck.
  destruct (source_api_serial_stage_bridge target session handle checked values entries Hser Hcheck)
    as [arguments [final_mem [Hatt [Hpwt [Hexec [Hreg [_ Horig]]]]]]].
  unfold compile_verified_tile_stage, compile_verified_tile_decoded in Hcomp.
  set (fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) in *.
  set (arch := selection_architecture (selected_identity target)) in *.
  destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Hpol; [|discriminate].
  destruct (lower_normalized_to_tile arch pol fn) as [tp0|] eqn:Hlow; [|discriminate].
  set (tp := run_tile_target_passes sched pol tp0) in *.
  destruct (match pol, nki_target_gen target with
            | TilePolicyExact, Some _ => negb (tile_stmts_has_unary_negb (tp_body tp))
            | _, _ => true
            end) eqn:Hnki_ex; [|discriminate].
  destruct (allocate_tile_program arch tp) as [pl|] eqn:Halloc; [|discriminate].
  pose proof (compile_tile_program_to_artifact_sound target pol tp pl art Hcomp)
    as [Hcta_pol [_ [_ [Hprem_ex [Hnki | Hmos]]]]].
  - destruct Hnki as [_ [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    pose proof (nki_target_gen_arch target gen Hgen) as Harch_gen.
    assert (Htrn_pl : exists trn_pl,
              pl = PlTrn trn_pl /\ allocate_trn_tile_program gen tp = Some trn_pl).
    { unfold allocate_tile_program, arch in Halloc.
      destruct gen; rewrite Harch_gen in Halloc; cbn in Halloc;
        destruct (allocate_trn_tile_program _ tp) as [tpl|] eqn:Etr;
        cbn in Halloc; try discriminate; injection Halloc as <-; exists tpl; split; reflexivity. }
    destruct Htrn_pl as [trn_pl [-> Hal_trn]].
    pose proof (allocate_trn_tile_program_sound gen tp trn_pl Hal_trn) as Hal_sound.
    pose proof (proj2 (allocate_trn_disjoint_live_tiles gen tp trn_pl Hal_trn)) as Hdisj.
    exists arguments, final_mem, pol, tp0, tp, trn_pl, nk, gen, st_s.
    refine (conj Hatt (conj Hexec (conj Horig (conj eq_refl (conj Hlow (conj eq_refl
      (conj Halloc (conj Hal_trn (conj Hal_sound (conj Hemit (conj Hgen (conj Hports
      (conj Hpaths (conj Hrun (conj Hdisj (conj Hcta_pol (conj Hlnc (conj Hprem_ex (conj _ _))))))))))))))))))).
    + (* Exact-mode bit-for-bit operational refinement *)
      intros -> tst0 tst1 Hrel0 Hev_nki.
      cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
      injection Hpol as <-.
      rewrite Hgen in Hnki_ex. apply Bool.negb_true_iff in Hnki_ex.
      destruct (Hsem tile_hw_exact_ieee tst0 tst1 tile_nki_hw_laws_exact_ieee (or_introl Hnki_ex) Hev_nki)
        as [st0_alloc [st_t [Hfr [Hev_tp Hag_t]]]].
      destruct (run_tile_target_passes_sound sched TilePolicyExact tp0 tile_hw_exact_ieee st0_alloc st_t
                  tile_target_pass_hw_laws_exact_ieee Hev_tp)
        as [st_orig [Hev_tp0 Hhbm_o]].
      pose proof (lower_normalized_to_tile_exact_trn_props arch fn tp0
                    (nki_target_gen_arch_is_trn target gen Hgen) Hlow)
        as [_ [_ [_ [Hav Hcov]]]].
      assert (Halloc_eq : nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp) =
                          nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0)) by reflexivity.
      rewrite Halloc_eq in Hfr.
      destruct (eval_tile_stmts_hbm_alloc_frame_transport tile_hw_exact_ieee
                  (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))
                  (tp_body tp0) tst0 st0_alloc st_orig
                  tile_hw_exact_ieee_extensional Hfr Hav Hev_tp0)
        as [st_orig0 [Hev_tp0_0 Hcell_eq]].
      assert (Hdecls_eq : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
      rewrite Hdecls_eq in Hrel0 |- *.
      pose proof (lower_normalized_to_tile_exact_refines arch fn tp0
                    (source_contract_index target) (source_contract_memory target)
                    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
                    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)))
                    (argument_environment arguments) (listed_memory entries) final_mem tst0 st_orig0
                    Hlow Hpwt Hrel0 Hreg Hev_tp0_0) as Hrel1.
      eapply hbm_mem_state_rel_inbounds_frame; [|exact Hrel1].
      intros d Hd. destruct (hbm_decl_shape d) as [rows cols] eqn:Esh.
      intros r c Hr Hc.
      destruct Hag_t as [_ [_ [Hhbm_n _]]].
      rewrite Hhbm_n, Hhbm_o. symmetry. apply Hcell_eq.
      destruct (existsb (String.eqb (thd_name d))
                  (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))) eqn:Ein.
      * right. apply existsb_exists in Ein as [nm [Hnm Heq]].
        apply String.eqb_eq in Heq; subst nm.
        specialize (Hcov d Hd Hnm); rewrite Esh in Hcov; exact (Hcov r c Hr Hc).
      * left. intro Hnm.
        assert (Ht : existsb (String.eqb (thd_name d))
                       (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0)) = true)
          by (apply existsb_exists; exists (thd_name d); split; [exact Hnm | apply String.eqb_refl]).
        congruence.
    + (* Bounded-mode operational + compositional HBM step refinement *)
      intros -> hw tst0 tst1 Hnki_laws Htp_laws Hneg_ok Hev_nki.
      cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
      injection Hpol as <-.
      destruct (Hsem hw tst0 tst1 Hnki_laws Hneg_ok Hev_nki) as [st0_alloc [st_t [Hfr [Hev_tp Hag_t]]]].
      destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw st0_alloc st_t Htp_laws Hev_tp)
        as [st_tile [Hev_tp0 Hhbm_o]].
      destruct (lower_normalized_to_tile_refines arch hw TilePolicyBounded fn tp0 Hlow)
        as [_ [_ Href_src]].
      destruct Href_src as [caps [cert [Hcaps [Hcert Hstep]]]].
      exists st0_alloc, st_tile, caps, cert.
      split; [exact Hcaps|].
      split; [exact Hcert|].
      split; [exact Hfr|].
      split; [exact Hev_tp0|].
      split.
      * intros nm r c. destruct Hag_t as [_ [_ [Hhbm_n _]]]. rewrite Hhbm_n, Hhbm_o. reflexivity.
      * split; [exact (Hstep st0_alloc st_tile Hev_tp0)|].
        split.
        -- intro Hrel0.
           assert (Hdecls_eq : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
           rewrite Hdecls_eq in Hrel0.
           exact (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel0).
        -- exists caps, cert; split; [exact Hcaps | split; [exact Hcert | exact Hstep]].
  - destruct Hmos as [Hbe_m _]. rewrite Hbe in Hbe_m. discriminate.
Qed.

Theorem source_api_tile_nki_exact_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked sched art values entries,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle "exact"%string sched = Some art ->
    cta_backend art = "neuron-nki"%string ->
    source_api_input_check target session handle values entries = true ->
    exists arguments final_mem tp0 tp trn_pl nk gen st_s,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
      nki_target_gen target = Some gen /\
      nki_stmts_ports_legalb gen (nk_body nk) = true /\
      trn_tile_program_sound_prop gen tp trn_pl /\
      nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
        trn_lifecycle_init = Some st_s /\
      tp = run_tile_target_passes sched TilePolicyExact tp0 /\
      forall tst0 tst1,
        hbm_mem_state_rel iw cfg (execution_access_context ctx)
          (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
        eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx)
          (argument_environment arguments) final_mem (tes_hbm tst1)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)).
Proof.
  intros target session handle checked sched art values entries Hser Hcomp Hbe Hcheck.
  destruct (source_api_tile_nki_refinement target session handle checked "exact"%string sched art
              values entries Hser Hcomp Hbe Hcheck)
    as [arguments [final_mem [pol [tp0 [tp [trn_pl [nk [gen [st_s
          [Hatt [Hexec [Horig [Hpol [_ [Htp [_ [_ [Htr_s [Hemit [Hgen [Hports [_ [Hrun [_ [Hcp [_ [Hprem [Hex _]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
  injection Hpol as <-.
  exists arguments, final_mem, tp0, tp, trn_pl, nk, gen, st_s.
  refine (conj Hatt (conj Hexec (conj Horig (conj Hcp (conj (Hprem eq_refl)
    (conj Hemit (conj Hgen (conj Hports (conj Htr_s (conj Hrun (conj Htp (Hex eq_refl)))))))))))).
Qed.

(** End-to-end master refinement theorem for Google TPU Mosaic ([tpu_v5e@v0] & [tpu_v6e@v0]).
    Symmetric to [source_api_tile_nki_refinement]:
    - Exact mode ([pol_str = "exact"]): ZERO extra hypotheses, bit-for-bit IEEE-754
      binary32 HBM correspondence against [final_mem] (a proved outcome of [session_original]).
    - Bounded mode ([pol_str = "bounded"]): big-step operational refinement from
      emitted Mosaic MLIR AST back to [tp0] with identical [tes_hbm], direct
      [cert_bounded_hbm_step] on [tes_hbm tst0 -> tes_hbm st_tile] tied to the
      caller's [listed_memory entries] via [hbm_mem_state_rel], and
      [tile_program_refines_source]. *)
Theorem source_api_tile_mosaic_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked pol_str sched art values entries,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle pol_str sched = Some art ->
    cta_backend art = "mosaic-tpu"%string ->
    source_api_input_check target session handle values entries = true ->
    exists arguments final_mem pol tp0 tp tpu_pl mk gen st_s,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let arch := selection_architecture (selected_identity target) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      (* 1. Tier 1 Original Source Guarantee *)
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      (* 2. Tier 2A-2D Compilation, MXU Geometry, & All-Paths VMEM/DMA Disjointness *)
      parse_tile_numerical_policy pol_str = Some pol /\
      lower_normalized_to_tile arch pol fn = Some tp0 /\
      tp = run_tile_target_passes sched pol tp0 /\
      allocate_tile_program arch tp = Some (PlTpu tpu_pl) /\
      allocate_tpu_tile_program gen tp = Some tpu_pl /\
      tpu_tile_program_sound_prop gen tp tpu_pl /\
      emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
      mosaic_target_gen target = Some gen /\
      mosaic_stmts_geom_okb gen (mk_body mk) = true /\
      mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
        (fun st_end =>
           tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
           forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
      mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
      (forall id1 b1 id2 b2,
         In (id1, b1) tpu_pl -> In (id2, b2) tpu_pl -> id1 <> id2 ->
         tpu_vmem_disjointb b1 b2 = true /\
         (forall addr, ~ (tpu_vmem_contains b1 addr /\ tpu_vmem_contains b2 addr))) /\
      cta_policy art = tile_numerical_policy_name pol /\
      cta_lnc_cores art = 1%Z /\
      (pol = TilePolicyExact -> cta_premises art = []) /\
      (* 3. Exact-Mode End-to-End Bit-for-Bit Operational Refinement (ZERO Extra Hypotheses!) *)
      (pol_str = "exact"%string ->
       forall tst0 tst1,
         hbm_mem_state_rel iw cfg (execution_access_context ctx)
           (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
           (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
         eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
         hbm_mem_state_rel iw cfg (execution_access_context ctx)
           (argument_environment arguments) final_mem (tes_hbm tst1)
           (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn))) /\
      (* 4. Bounded-Mode End-to-End Operational + Compositional HBM Step Refinement *)
      (pol_str = "bounded"%string ->
       forall hw tst0 tst1,
         mosaic_hw_laws TilePolicyBounded hw ->
         tile_target_pass_hw_laws TilePolicyBounded hw ->
         eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) hw tst0 (mk_body mk) tst1 ->
         exists st_tile caps cert,
           tile_target_caps_of_arch arch = Some caps /\
           lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, cert) /\
           eval_tile_stmts hw tst0 (tp_body tp0) st_tile /\
           (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
           cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm st_tile) /\
           (hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            Forall2 (hbm_buf_corresponds iw cfg (execution_access_context ctx)
                       (argument_environment arguments) (listed_memory entries) (tes_hbm tst0))
              (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn))) /\
           tile_program_refines_source arch hw TilePolicyBounded fn tp0).
Proof.
  intros target session handle checked pol_str sched art values entries
         Hser Hcomp Hbe Hcheck.
  destruct (source_api_serial_stage_bridge target session handle checked values entries Hser Hcheck)
    as [arguments [final_mem [Hatt [Hpwt [Hexec [Hreg [_ Horig]]]]]]].
  unfold compile_verified_tile_stage, compile_verified_tile_decoded in Hcomp.
  set (fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) in *.
  set (arch := selection_architecture (selected_identity target)) in *.
  destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Hpol; [|discriminate].
  destruct (lower_normalized_to_tile arch pol fn) as [tp0|] eqn:Hlow; [|discriminate].
  set (tp := run_tile_target_passes sched pol tp0) in *.
  destruct (match pol, nki_target_gen target with
            | TilePolicyExact, Some _ => negb (tile_stmts_has_unary_negb (tp_body tp))
            | _, _ => true
            end) eqn:Hnki_ex; [|discriminate].
  destruct (allocate_tile_program arch tp) as [pl|] eqn:Halloc; [|discriminate].
  pose proof (compile_tile_program_to_artifact_sound target pol tp pl art Hcomp)
    as [Hcta_pol [_ [_ [Hprem_ex [Hnki | Hmos]]]]].
  - destruct Hnki as [Hbe_n _]. rewrite Hbe in Hbe_n. discriminate.
  - destruct Hmos as [_ [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    pose proof (mosaic_target_gen_arch target gen Hgen) as Harch_gen.
    assert (Htpu_pl : exists tpu_pl,
              pl = PlTpu tpu_pl /\ allocate_tpu_tile_program gen tp = Some tpu_pl).
    { unfold allocate_tile_program, arch in Halloc.
      destruct gen; rewrite Harch_gen in Halloc; cbn in Halloc;
        destruct (allocate_tpu_tile_program _ tp) as [tpl|] eqn:Etp;
        cbn in Halloc; try discriminate; injection Halloc as <-; exists tpl; split; reflexivity. }
    destruct Htpu_pl as [tpu_pl [-> Hal_tpu]].
    pose proof (allocate_tpu_tile_program_sound gen tp tpu_pl Hal_tpu) as Hal_sound.
    exists arguments, final_mem, pol, tp0, tp, tpu_pl, mk, gen, st_s.
    refine (conj Hatt (conj Hexec (conj Horig (conj eq_refl (conj Hlow (conj eq_refl
      (conj Halloc (conj Hal_tpu (conj Hal_sound (conj Hemit (conj Hgen (conj Hgeom
      (conj Hpaths (conj Hrun (conj _ (conj Hcta_pol (conj Hlnc (conj Hprem_ex (conj _ _))))))))))))))))))).
    + intros id1 b1 id2 b2 Hin1 Hin2 Hne.
      eapply allocate_tpu_disjoint_live_tiles; eassumption.
    + (* Exact-mode bit-for-bit operational refinement *)
      intros -> tst0 tst1 Hrel0 Hev_mos.
      cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
      injection Hpol as <-.
      destruct (Hsem tile_hw_exact_ieee tst0 tst1 tile_mosaic_hw_laws_exact_ieee Hev_mos)
        as [st_t [Hev_tp Heq_t]].
      destruct (run_tile_target_passes_sound sched TilePolicyExact tp0 tile_hw_exact_ieee tst0 st_t
                  tile_target_pass_hw_laws_exact_ieee Hev_tp)
        as [st_orig [Hev_tp0 Hhbm_o]].
      assert (Hdecls_eq : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
      rewrite Hdecls_eq in Hrel0 |- *.
      pose proof (lower_normalized_to_tile_exact_refines arch fn tp0
                    (source_contract_index target) (source_contract_memory target)
                    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
                    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked)))
                    (argument_environment arguments) (listed_memory entries) final_mem tst0 st_orig
                    Hlow Hpwt Hrel0 Hreg Hev_tp0) as Hrel1.
      eapply hbm_mem_state_rel_tile_frame; [|exact Hrel1].
      intros nm r c.
      destruct Heq_t as [_ [_ [Hhbm_m _]]].
      rewrite Hhbm_m, Hhbm_o. reflexivity.
    + (* Bounded-mode operational + compositional HBM step refinement *)
      intros -> hw tst0 tst1 Hmos_laws Htp_laws Hev_mos.
      cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
      injection Hpol as <-.
      destruct (Hsem hw tst0 tst1 Hmos_laws Hev_mos) as [st_t [Hev_tp Heq_t]].
      destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw tst0 st_t Htp_laws Hev_tp)
        as [st_tile [Hev_tp0 Hhbm_o]].
      destruct (lower_normalized_to_tile_refines arch hw TilePolicyBounded fn tp0 Hlow)
        as [_ [_ Href_src]].
      destruct Href_src as [caps [cert [Hcaps [Hcert Hstep]]]].
      exists st_tile, caps, cert.
      split; [exact Hcaps|].
      split; [exact Hcert|].
      split; [exact Hev_tp0|].
      split.
      * intros nm r c. destruct Heq_t as [_ [_ [Hhbm_m _]]]. rewrite Hhbm_m, Hhbm_o. reflexivity.
      * split; [exact (Hstep tst0 st_tile Hev_tp0)|].
        split.
        -- intro Hrel0.
           assert (Hdecls_eq : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
           rewrite Hdecls_eq in Hrel0.
           exact (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel0).
        -- exists caps, cert; split; [exact Hcaps | split; [exact Hcert | exact Hstep]].
Qed.

Theorem source_api_tile_mosaic_exact_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked sched art values entries,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle "exact"%string sched = Some art ->
    cta_backend art = "mosaic-tpu"%string ->
    source_api_input_check target session handle values entries = true ->
    exists arguments final_mem tp0 tp tpu_pl mk gen st_s,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
      mosaic_target_gen target = Some gen /\
      mosaic_stmts_geom_okb gen (mk_body mk) = true /\
      tpu_tile_program_sound_prop gen tp tpu_pl /\
      mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
      tp = run_tile_target_passes sched TilePolicyExact tp0 /\
      forall tst0 tst1,
        hbm_mem_state_rel iw cfg (execution_access_context ctx)
          (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
        eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx)
          (argument_environment arguments) final_mem (tes_hbm tst1)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)).
Proof.
  intros target session handle checked sched art values entries Hser Hcomp Hbe Hcheck.
  destruct (source_api_tile_mosaic_refinement target session handle checked "exact"%string sched art
              values entries Hser Hcomp Hbe Hcheck)
    as [arguments [final_mem [pol [tp0 [tp [tpu_pl [mk [gen [st_s
          [Hatt [Hexec [Horig [Hpol [_ [Htp [_ [_ [Htp_s [Hemit [Hgen [Hgeom [_ [Hrun [_ [Hcp [_ [Hprem [Hex _]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
  injection Hpol as <-.
  exists arguments, final_mem, tp0, tp, tpu_pl, mk, gen, st_s.
  refine (conj Hatt (conj Hexec (conj Horig (conj Hcp (conj (Hprem eq_refl)
    (conj Hemit (conj Hgen (conj Hgeom (conj Htp_s (conj Hrun (conj Htp (Hex eq_refl)))))))))))).
Qed.

(** ** 6. Multi-Stage Pipeline Fusion Composition (PR 3 [PipelineTileFusion] + PR 4 Tile Compiler) *)

(** Composes PR 3's verified 2-stage pipeline fusion checker ([pipeline_tile_stage_check])
    with PR 4's verified exact-mode tile compiler ([compile_verified_tile_stage]) on
    EITHER AWS Trainium NKI or Google TPU Mosaic:
    any exact-mode NKI or Mosaic execution of the fused component [cF] produces an HBM
    state bit-for-bit identical (via [hbm_mem_state_rel]) to a proved complete outcome
    [memory_orig] of the ORIGINAL UN-FUSED 2-stage source pipeline [[cA; cB]]! *)
Theorem source_pipeline_fused_tile_refinement :
  forall target (cA cB cF : source_pipeline_component target) plan
         checkedF sched art values entries argsA argsB argsF,
    pipeline_tile_stage_check target cA cB cF = Some plan ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    stage_checked _ _ _ _ _ (pipeline_handle _ cF) = SerialSourceStage checkedF ->
    source_api_input_check target (pipeline_session _ cF) (pipeline_handle _ cF) argsF entries = true ->
    compile_verified_tile_stage target (pipeline_session _ cF) (pipeline_handle _ cF) "exact"%string sched = Some art ->
    exists argumentsF memory_orig tp0 tp,
      let fnF := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ (pipeline_handle _ cF)) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fnF) argsF = Returned argumentsF /\
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory_orig /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      tp = run_tile_target_passes sched TilePolicyExact tp0 /\
      ((cta_backend art = "neuron-nki"%string /\
        exists nk gen,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        exists mk gen,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))).
Proof.
  intros target cA cB cF plan checkedF sched art values entries argsA argsB argsF
         Hfuse HargsAB HargsF HcallAB HserF HchkF HcompF.
  destruct (source_api_checked_input_contract target (pipeline_session _ cF) (pipeline_handle _ cF)
              argsF entries HchkF) as [HiF HglobF].
  assert (HcallF : pipeline_component_callers target cF argsF entries).
  { unfold pipeline_component_callers, pipeline_original_stage.
    apply (proj2 (source_stage_same_signature _ _ _ _ _
                    (SerialSourceStage (session_admission _ (pipeline_session _ cF)))
                    (stage_checked _ _ _ _ _ (pipeline_handle _ cF))
                    (stage_parameters _ _ _ _ _ (pipeline_handle _ cF))
                    (serial_input argsF entries))).
    exists argsF, entries; split; [reflexivity | split; assumption]. }
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checkedF)) as [_ [HndF _]].
  assert (Hbe_cases : cta_backend art = "neuron-nki"%string \/ cta_backend art = "mosaic-tpu"%string).
  { unfold compile_verified_tile_stage, compile_verified_tile_decoded in HcompF.
    destruct (tile_schedule_target_legalb _ sched); [|discriminate].
    cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in HcompF.
    destruct (lower_normalized_to_tile _ TilePolicyExact _); [|discriminate].
    match goal with H : (if ?c then _ else None) = Some art |- _ => destruct c; [|discriminate] end.
    destruct (allocate_tile_program _ _); [|discriminate].
    destruct (compile_tile_program_to_artifact_sound _ _ _ _ _ HcompF)
      as [_ [_ [_ [_ [[Hbe _] | [Hbe _]]]]]]; [left | right]; exact Hbe. }
  destruct Hbe_cases as [Hbe_nki | Hbe_mos].
  - destruct (source_api_tile_nki_exact_refinement target (pipeline_session _ cF) (pipeline_handle _ cF)
                checkedF sched art argsF entries HserF HcompF Hbe_nki HchkF)
      as [argumentsF [finalF [tp0 [tp [_ [nk [gen [_
            [HattF [HexecF [_ [HpolF [HpremF [HemitF [HgenF [_ [_ [_ [HtpF HrefF]]]]]]]]]]]]]]]]]]].
    pose proof (source_api_execute_outcome target (pipeline_session _ cF) (pipeline_handle _ cF)
                  argsF entries finalF HexecF) as HoutF.
    destruct (pipeline_tile_stage_check_candidate_sound target cA cB cF plan
                values entries argsA argsB argsF (caller_result (serial_input argsF entries) finalF)
                Hfuse HargsAB HargsF HcallAB HcallF HoutF)
      as [memory_orig [Hpipe_orig Hequiv_orig]].
    exists argumentsF, memory_orig, tp0, tp.
    split; [exact HattF | split; [exact Hpipe_orig | split; [exact HpolF | split; [exact HpremF | split; [exact HtpF|]]]]].
    left. split; [exact Hbe_nki|]. exists nk, gen.
    split; [exact HemitF | split; [exact HgenF|]].
    intros tst0 tst1 Hrel0 Hev.
    pose proof (HrefF tst0 tst1 Hrel0 Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
  - destruct (source_api_tile_mosaic_exact_refinement target (pipeline_session _ cF) (pipeline_handle _ cF)
                checkedF sched art argsF entries HserF HcompF Hbe_mos HchkF)
      as [argumentsF [finalF [tp0 [tp [_ [mk [gen [_
            [HattF [HexecF [_ [HpolF [HpremF [HemitF [HgenF [_ [_ [_ [HtpF HrefF]]]]]]]]]]]]]]]]]]].
    pose proof (source_api_execute_outcome target (pipeline_session _ cF) (pipeline_handle _ cF)
                  argsF entries finalF HexecF) as HoutF.
    destruct (pipeline_tile_stage_check_candidate_sound target cA cB cF plan
                values entries argsA argsB argsF (caller_result (serial_input argsF entries) finalF)
                Hfuse HargsAB HargsF HcallAB HcallF HoutF)
      as [memory_orig [Hpipe_orig Hequiv_orig]].
    exists argumentsF, memory_orig, tp0, tp.
    split; [exact HattF | split; [exact Hpipe_orig | split; [exact HpolF | split; [exact HpremF | split; [exact HtpF|]]]]].
    right. split; [exact Hbe_mos|]. exists mk, gen.
    split; [exact HemitF | split; [exact HgenF|]].
    intros tst0 tst1 Hrel0 Hev.
    pose proof (HrefF tst0 tst1 Hrel0 Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
Qed.

(** Symmetric 3-stage sibling + consumer fusion composition ([pipeline_tile_sibling_check]
    + [compile_verified_tile_stage] in exact mode on NKI or TPU Mosaic). *)
Theorem source_pipeline_sibling_fused_tile_refinement :
  forall target (cA1 cA2 cB cF : source_pipeline_component target) plan
         checkedF sched art values entries args1 args2 argsB argsF,
    pipeline_tile_sibling_check target cA1 cA2 cB cF = Some plan ->
    source_pipeline_arguments target [cA1; cA2; cB] values = Some [args1; args2; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA1; cA2; cB] [args1; args2; argsB] entries ->
    stage_checked _ _ _ _ _ (pipeline_handle _ cF) = SerialSourceStage checkedF ->
    source_api_input_check target (pipeline_session _ cF) (pipeline_handle _ cF) argsF entries = true ->
    compile_verified_tile_stage target (pipeline_session _ cF) (pipeline_handle _ cF) "exact"%string sched = Some art ->
    exists argumentsF memory_orig view1 view2 tp0 tp,
      let fnF := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ (pipeline_handle _ cF)) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fnF) argsF = Returned argumentsF /\
      source_pipeline_outcome target false [cA1; cA2; cB] [args1; args2; argsB] entries memory_orig /\
      argument_view args1 (tssp_posT1 plan) = Some view1 /\
      argument_view args2 (tssp_posT2 plan) = Some view2 /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      tp = run_tile_target_passes sched TilePolicyExact tp0 /\
      ((cta_backend art = "neuron-nki"%string /\
        exists nk gen,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        exists mk gen,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))).
Proof.
  intros target cA1 cA2 cB cF plan checkedF sched art values entries args1 args2 argsB argsF
         Hfuse Hargs12B HargsF Hcall12B HserF HchkF HcompF.
  destruct (source_api_checked_input_contract target (pipeline_session _ cF) (pipeline_handle _ cF)
              argsF entries HchkF) as [HiF HglobF].
  assert (HcallF : pipeline_component_callers target cF argsF entries).
  { unfold pipeline_component_callers, pipeline_original_stage.
    apply (proj2 (source_stage_same_signature _ _ _ _ _
                    (SerialSourceStage (session_admission _ (pipeline_session _ cF)))
                    (stage_checked _ _ _ _ _ (pipeline_handle _ cF))
                    (stage_parameters _ _ _ _ _ (pipeline_handle _ cF))
                    (serial_input argsF entries))).
    exists argsF, entries; split; [reflexivity | split; assumption]. }
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checkedF)) as [_ [HndF _]].
  assert (Hbe_cases : cta_backend art = "neuron-nki"%string \/ cta_backend art = "mosaic-tpu"%string).
  { unfold compile_verified_tile_stage, compile_verified_tile_decoded in HcompF.
    destruct (tile_schedule_target_legalb _ sched); [|discriminate].
    cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in HcompF.
    destruct (lower_normalized_to_tile _ TilePolicyExact _); [|discriminate].
    match goal with H : (if ?c then _ else None) = Some art |- _ => destruct c; [|discriminate] end.
    destruct (allocate_tile_program _ _); [|discriminate].
    destruct (compile_tile_program_to_artifact_sound _ _ _ _ _ HcompF)
      as [_ [_ [_ [_ [[Hbe _] | [Hbe _]]]]]]; [left | right]; exact Hbe. }
  destruct Hbe_cases as [Hbe_nki | Hbe_mos].
  - destruct (source_api_tile_nki_exact_refinement target (pipeline_session _ cF) (pipeline_handle _ cF)
                checkedF sched art argsF entries HserF HcompF Hbe_nki HchkF)
      as [argumentsF [finalF [tp0 [tp [_ [nk [gen [_
            [HattF [HexecF [_ [HpolF [HpremF [HemitF [HgenF [_ [_ [_ [HtpF HrefF]]]]]]]]]]]]]]]]]]].
    pose proof (source_api_execute_outcome target (pipeline_session _ cF) (pipeline_handle _ cF)
                  argsF entries finalF HexecF) as HoutF_cur.
    pose proof (pipeline_component_exact target cF argsF entries
                  (caller_result (serial_input argsF entries) finalF) HcallF HoutF_cur) as HoutF_orig.
    destruct (pipeline_tile_sibling_check_sound target cA1 cA2 cB cF plan
                values entries args1 args2 argsB argsF (caller_result (serial_input argsF entries) finalF)
                Hfuse Hargs12B HargsF Hcall12B HcallF HoutF_orig)
      as [memory_orig [view1 [view2 [Hpipe_orig [Hv1 [Hv2 Hequiv_orig]]]]]].
    exists argumentsF, memory_orig, view1, view2, tp0, tp.
    split; [exact HattF | split; [exact Hpipe_orig | split; [exact Hv1 | split; [exact Hv2 | split; [exact HpolF | split; [exact HpremF | split; [exact HtpF|]]]]]]].
    left. split; [exact Hbe_nki|]. exists nk, gen.
    split; [exact HemitF | split; [exact HgenF|]].
    intros tst0 tst1 Hrel0 Hev.
    pose proof (HrefF tst0 tst1 Hrel0 Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
  - destruct (source_api_tile_mosaic_exact_refinement target (pipeline_session _ cF) (pipeline_handle _ cF)
                checkedF sched art argsF entries HserF HcompF Hbe_mos HchkF)
      as [argumentsF [finalF [tp0 [tp [_ [mk [gen [_
            [HattF [HexecF [_ [HpolF [HpremF [HemitF [HgenF [_ [_ [_ [HtpF HrefF]]]]]]]]]]]]]]]]]]].
    pose proof (source_api_execute_outcome target (pipeline_session _ cF) (pipeline_handle _ cF)
                  argsF entries finalF HexecF) as HoutF_cur.
    pose proof (pipeline_component_exact target cF argsF entries
                  (caller_result (serial_input argsF entries) finalF) HcallF HoutF_cur) as HoutF_orig.
    destruct (pipeline_tile_sibling_check_sound target cA1 cA2 cB cF plan
                values entries args1 args2 argsB argsF (caller_result (serial_input argsF entries) finalF)
                Hfuse Hargs12B HargsF Hcall12B HcallF HoutF_orig)
      as [memory_orig [view1 [view2 [Hpipe_orig [Hv1 [Hv2 Hequiv_orig]]]]]].
    exists argumentsF, memory_orig, view1, view2, tp0, tp.
    split; [exact HattF | split; [exact Hpipe_orig | split; [exact Hv1 | split; [exact Hv2 | split; [exact HpolF | split; [exact HpremF | split; [exact HtpF|]]]]]]].
    right. split; [exact Hbe_mos|]. exists mk, gen.
    split; [exact HemitF | split; [exact HgenF|]].
    intros tst0 tst1 Hrel0 Hev.
    pose proof (HrefF tst0 tst1 Hrel0 Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
Qed.

(** ** 7. Concrete [vm_compute] End-to-End Compilation Controls *)

Definition tile_artifact_check_summary (o : option compiled_tile_artifact)
    : option (string * string * Z * list string * bool) :=
  match o with
  | None => None
  | Some a =>
      Some (cta_backend a, cta_policy a, cta_lnc_cores a, cta_premises a,
            negb (String.eqb (cta_code a) ""%string) &&
            negb (String.eqb (cta_manifest_json a) ""%string))
  end.

Local Definition tnr_1d_buf_ty (fmt : floating_format) (ext : Z) : runtime_type :=
  FloatingMemrefType fmt
    {| constraint_element := floating_format_storage fmt;
       constraint_space := GlobalSpace;
       constraint_offset := Some 0;
       constraint_extents := [Some ext];
       constraint_strides := [Some 1];
       constraint_identity := true |}.

Local Definition tnr_mk_fn (name : string) (params : list (nat * runtime_type))
    (body : structured_region) : decoded_function :=
  {| decoded_function_symbol := name;
     decoded_function_role := ReferenceFunction;
     decoded_function_parameters := params;
     decoded_function_returns := [];
     decoded_function_attributions := [];
     decoded_function_properties :=
       {| property_visibility := None;
          property_known_block := None;
          property_known_grid := None |};
     decoded_function_region :=
       {| decoded_argument_ids := map fst params;
          decoded_argument_types := map snd params;
          decoded_local_environment := fun _ => None;
          decoded_body := body |} |}.

Local Definition tnr_idx_const (z : Z) : scalar_operation :=
  {| scalar_instruction := Constant z;
     scalar_operands := [];
     scalar_result := Index;
     scalar_properties := [] |}.

Local Definition tnr_idx_bin (op : binary_opcode) : scalar_operation :=
  {| scalar_instruction := Binary op;
     scalar_operands := [Index; Index];
     scalar_result := Index;
     scalar_properties := [] |}.

Local Definition tnr_fn_exact_elemwise : decoded_function :=
  tnr_mk_fn "tnr_exact_elemwise"%string
    [(0%nat, tnr_1d_buf_ty Binary32 256);
     (1%nat, tnr_1d_buf_ty Binary32 256);
     (2%nat, tnr_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [14%nat; 15%nat])
       (RegionDo (FloatingInstruction 17%nat (FloatBinary Binary32 NearestEven ComputeAdd) [16%nat; 14%nat])
       (RegionDo (StoreInstruction 2%nat 17%nat [13%nat])
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

Local Definition tnr_fn_bf16_matmul : decoded_function :=
  tnr_mk_fn "tnr_bf16_matmul"%string
    [(0%nat, tnr_1d_buf_ty BFloat16 4096);
     (1%nat, tnr_1d_buf_ty BFloat16 4096);
     (2%nat, tnr_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (tnr_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (tnr_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (tnr_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (tnr_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

Local Definition tnr_fn_bf16_matmul_km : decoded_function :=
  tnr_mk_fn "tnr_bf16_matmul_km"%string
    [(0%nat, tnr_1d_buf_ty BFloat16 4096);
     (1%nat, tnr_1d_buf_ty BFloat16 4096);
     (2%nat, tnr_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (tnr_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (tnr_idx_bin Add) [26%nat; 20%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (tnr_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (tnr_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (tnr_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

Local Definition tnr_fp32_inv_64 : Z := 1015021568.
Local Definition tnr_fp32_1em5 : Z := 925353388.

Local Definition tnr_fn_rmsnorm : decoded_function :=
  tnr_mk_fn "tnr_rmsnorm_128x64"%string
    [(0%nat, tnr_1d_buf_ty Binary32 8192);
     (1%nat, tnr_1d_buf_ty Binary32 64);
     (2%nat, tnr_1d_buf_ty Binary32 8192)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ScalarInstruction 13%nat (tnr_idx_const 128) [])
    (RegionDo (ForInstruction 10%nat 13%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (tnr_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 tnr_fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 tnr_fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (tnr_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (LoadInstruction 41%nat 1%nat [37%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (FloatingInstruction 43%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [42%nat; 41%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [39%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit [])))))).

Local Definition tnr_fn_online_softmax : decoded_function :=
  tnr_mk_fn "tnr_softmax_64x64"%string
    [(0%nat, tnr_1d_buf_ty Binary32 4096);
     (1%nat, tnr_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_neg_inf) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (tnr_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatCompare Binary32 FloatOrderedGreater) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatSelect Binary32) [28%nat; 27%nat; 23%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 31%nat [32%nat] [30%nat] [33%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 34%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 35%nat (tnr_idx_bin Add) [34%nat; 31%nat])
          (RegionDo (LoadInstruction 36%nat 0%nat [35%nat])
          (RegionDo (FloatingInstruction 37%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [36%nat; 24%nat])
          (RegionDo (FloatingInstruction 38%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [37%nat])
          (RegionDo (FloatingInstruction 39%nat (FloatBinary Binary32 NearestEven ComputeAdd) [32%nat; 38%nat])
          (RegionEnd YieldExit [39%nat]))))))))
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 40%nat [] [] [] []
          (RegionDo (ScalarInstruction 41%nat (tnr_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 42%nat (tnr_idx_bin Add) [41%nat; 40%nat])
          (RegionDo (LoadInstruction 43%nat 0%nat [42%nat])
          (RegionDo (FloatingInstruction 44%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [43%nat; 24%nat])
          (RegionDo (FloatingInstruction 45%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [44%nat])
          (RegionDo (FloatingInstruction 46%nat (FloatBinary Binary32 NearestEven ComputeDivide) [45%nat; 33%nat])
          (RegionDo (StoreInstruction 1%nat 46%nat [42%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

Local Definition tnr_fn_affine_scan : decoded_function :=
  tnr_mk_fn "tnr_affine_scan_32x16"%string
    [(0%nat, tnr_1d_buf_ty Binary32 512);
     (1%nat, tnr_1d_buf_ty Binary32 512);
     (2%nat, tnr_1d_buf_ty Binary32 32);
     (3%nat, tnr_1d_buf_ty Binary32 512)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 32) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 16) [])
    (RegionDo (ScalarInstruction 13%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 13%nat 20%nat [] [] [] []
       (RegionDo (LoadInstruction 21%nat 2%nat [20%nat])
       (RegionDo (ForInstruction 10%nat 12%nat 13%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (tnr_idx_bin Mul) [20%nat; 12%nat])
          (RegionDo (ScalarInstruction 26%nat (tnr_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (LoadInstruction 28%nat 1%nat [26%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 30%nat (FloatBinary Binary32 NearestEven ComputeAdd) [29%nat; 28%nat])
          (RegionDo (StoreInstruction 3%nat 30%nat [26%nat])
          (RegionEnd YieldExit [30%nat])))))))))
       (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])))))).

Local Definition tnr_fn_two_stage_exact : decoded_function :=
  tnr_mk_fn "tnr_two_stage_exact"%string
    [(0%nat, tnr_1d_buf_ty Binary32 256);
     (1%nat, tnr_1d_buf_ty Binary32 256);
     (2%nat, tnr_1d_buf_ty Binary32 256);
     (3%nat, tnr_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (tnr_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (tnr_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (tnr_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeAdd) [14%nat; 15%nat])
       (RegionDo (StoreInstruction 2%nat 16%nat [13%nat])
       (RegionEnd YieldExit []))))))
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [] [] [] []
       (RegionDo (LoadInstruction 24%nat 2%nat [23%nat])
       (RegionDo (LoadInstruction 25%nat 0%nat [23%nat])
       (RegionDo (FloatingInstruction 26%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 25%nat])
       (RegionDo (StoreInstruction 3%nat 26%nat [23%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit [])))))).

Theorem compile_verified_tile_e2e_controls :
  (* Exact elemwise compiles end-to-end with zero premises on all 4 tile targets *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn1_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_exact_elemwise)
    = Some ("neuron-nki"%string, "exact"%string, 1%Z, [], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn2_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_exact_elemwise)
    = Some ("neuron-nki"%string, "exact"%string, 1%Z, [], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v5e_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_exact_elemwise)
    = Some ("mosaic-tpu"%string, "exact"%string, 1%Z, [], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v6e_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_exact_elemwise)
    = Some ("mosaic-tpu"%string, "exact"%string, 1%Z, [], true) /\
  (* Bounded BF16 matmul (A @ B) compiles end-to-end with explicit hardware premises on all 4 tile targets *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn1_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, ["trn_nc_matmul_bf16_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn2_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, ["trn_nc_matmul_bf16_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v5e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, ["tpu_mxu_bf16_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v6e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, ["tpu_mxu_bf16_conformance"%string], true) /\
  (* Pre-transposed BF16 A^T @ B compiles end-to-end on all 4 targets *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn1_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul_km)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, ["trn_nc_matmul_bf16_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v5e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_bf16_matmul_km)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, ["tpu_mxu_bf16_conformance"%string], true) /\
  (* RowReduce RMSNorm (128x64) & OnlineSoftmax (64x64) compile end-to-end on Trainium NKI & TPU Mosaic *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn1_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_rmsnorm)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, ["trn_activation_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v5e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_rmsnorm)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, ["tpu_vpu_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn2_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_online_softmax)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, ["trn_activation_conformance"%string], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v6e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_online_softmax)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, ["tpu_vpu_conformance"%string], true) /\
  (* AffineScan compiles end-to-end on Trainium NKI and TPU Mosaic *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn1_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_affine_scan)
    = Some ("neuron-nki"%string, "bounded"%string, 1%Z, [], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v6e_default_target "dev"%string) "bounded"%string
       default_tile_schedule_spec tnr_fn_affine_scan)
    = Some ("mosaic-tpu"%string, "bounded"%string, 1%Z, [], true) /\
  (* 2-stage fused exact sequence compiles end-to-end with zero premises on NKI and Mosaic *)
  tile_artifact_check_summary
    (compile_verified_tile_decoded (trn2_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_two_stage_exact)
    = Some ("neuron-nki"%string, "exact"%string, 1%Z, [], true) /\
  tile_artifact_check_summary
    (compile_verified_tile_decoded (tpu_v5e_default_target "dev"%string) "exact"%string
       default_tile_schedule_spec tnr_fn_two_stage_exact)
    = Some ("mosaic-tpu"%string, "exact"%string, 1%Z, [], true) /\
  (* Negative controls: CUDA rejected; bad policy rejected; exact mode rejects matmul *)
  compile_verified_tile_decoded (a100_default_target "dev"%string) "exact"%string
    default_tile_schedule_spec tnr_fn_exact_elemwise = None /\
  compile_verified_tile_decoded (h100_default_target "dev"%string) "bounded"%string
    default_tile_schedule_spec tnr_fn_bf16_matmul = None /\
  compile_verified_tile_decoded (trn1_default_target "dev"%string) "fast"%string
    default_tile_schedule_spec tnr_fn_exact_elemwise = None /\
  compile_verified_tile_decoded (trn1_default_target "dev"%string) "exact"%string
    default_tile_schedule_spec tnr_fn_bf16_matmul = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 8. Unified Verified Pipeline Slice Compiler & Closed Refinement Theorems *)

Definition mk_tile_schedule_spec
    (sbm sbn : nat) (db : bool) (pb : nat) (hoist : bool)
    (dual : option Z) (offload pack128 fexp lnc2 fp8 unpin : bool)
    : tile_schedule_spec :=
  {| tss_superblock_m := sbm;
     tss_superblock_n := sbn;
     tss_double_buffer := db;
     tss_psum_banks := pb;
     tss_hoist_readonly := hoist;
     tss_dual_engine_split := dual;
     tss_offload_ve_to_se := offload;
     tss_pack_128 := pack128;
     tss_fuse_exp_scale := fexp;
     tss_spmd_lnc2 := lnc2;
     tss_fp8_double_row := fp8;
     tss_sbuf_ssa_unpin := unpin |}.

Definition tile_exact_nki_neg_gateb
    (target : baseline_target) (pol : tile_numerical_policy) (tp : tile_program) : bool :=
  match pol, nki_target_gen target with
  | TilePolicyExact, Some _ => negb (tile_stmts_has_unary_negb (tp_body tp))
  | _, _ => true
  end.

Definition compile_verified_tile_slice_decoded
    (target : baseline_target) (pol_str : string) (sched : tile_schedule_spec)
    (sym : string) (prog : pipeline_program) (funcs : list decoded_function)
    (slice_ids : list nat) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  if tile_schedule_target_legalb arch sched then
    match parse_tile_numerical_policy pol_str with
    | None => None
    | Some pol =>
        match compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live_after_slice with
        | None => None
        | Some (tp, pl, disc) =>
            if negb (tile_exact_nki_neg_gateb target pol tp) then None
            else
              match compile_tile_program_to_artifact target pol tp pl with
              | None => None
              | Some art =>
                  if dead_intermediates_okb (cta_discarded_bufs art) live_after_slice &&
                     dead_intermediates_okb (cta_discarded_bufs art) (cta_arg_bufs art)
                  then Some art
                  else None
              end
        end
    end
  else None.

Definition compile_verified_tile_slice
    (target : baseline_target) (pol_str : string) (sched : tile_schedule_spec)
    (sym : string) (prog : pipeline_program) (funcs : list normalized_function)
    (slice_ids : list nat) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  match map_option (decode_normalized_function (source_contract_index target)) funcs with
  | None => None
  | Some decoded =>
      compile_verified_tile_slice_decoded target pol_str sched sym prog decoded slice_ids live_after_slice
  end.

Local Lemma compile_verified_tile_slice_ir_exact_discarded_nil :
  forall arch sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch TilePolicyExact sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    tp_discarded_bufs tp = [].
Proof.
  intros arch sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 [|s1 sr]]; try discriminate.
  destruct (nth_error (pp_stages prog) s0); [|discriminate].
  destruct (find_decoded_function funcs _); [|discriminate].
  destruct (lower_exact_fn_to_tile arch _) as [[tp0 ?]|]; [|discriminate].
  destruct (adapt_exact_tile_program arch sched sym _ tp0) as [tp_ad|] eqn:Had; [|discriminate].
  destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
  unfold verify_and_alloc_candidate in H.
  destruct (discarded_disjoint_from_argsb _ _ &&
            (nat_nodupb _ && nat_nodupb _) &&
            (tile_program_policy_okb _ _ && tile_stmts_hbm_writes_inb _ _)); [|discriminate].
  destruct (allocate_tile_program arch _); [|discriminate].
  injection H as <- _ _.
  destruct (adapt_exact_tile_program_spec _ _ _ _ _ _ Had) as [_ [_ [Hdisc _]]].
  exact Hdisc.
Qed.

Theorem compile_verified_tile_slice_rejects_cuda :
  forall dev pol_str sched sym prog funcs slice_ids live,
    compile_verified_tile_slice (a100_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_verified_tile_slice (a100_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_verified_tile_slice (h100_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_verified_tile_slice (h100_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros dev pol_str sched sym prog funcs slice_ids live.
  destruct (tile_schedule_target_legalb_rejects_cuda sched) as [H80 H90].
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded.
  repeat split;
    destruct (map_option _ funcs) as [dec|]; try reflexivity;
    cbn [a100_default_target a100_floating_default_target
         h100_default_target h100_floating_default_target
         selected_identity a100_selection a100_floating_selection
         h100_selection h100_floating_selection selection_architecture];
    first [rewrite H80 | rewrite H90]; reflexivity.
Qed.

Theorem compile_verified_tile_slice_rejects_bad_policy :
  forall target pol_str sched sym prog funcs slice_ids live,
    pol_str <> "exact"%string ->
    pol_str <> "bounded"%string ->
    compile_verified_tile_slice target pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros target pol_str sched sym prog funcs slice_ids live H1 H2.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded.
  destruct (map_option _ funcs) as [dec|]; [|reflexivity].
  rewrite (parse_tile_numerical_policy_rejects_other pol_str H1 H2).
  destruct (tile_schedule_target_legalb _ sched); reflexivity.
Qed.

Theorem compile_verified_tile_slice_trn2_flags_rejected_on_trn1 :
  forall dev pol_str sched sym prog funcs slice_ids live,
    (tss_spmd_lnc2 sched = true \/ tss_fp8_double_row sched = true) ->
    compile_verified_tile_slice (trn1_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_verified_tile_slice (trn1_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros dev pol_str sched sym prog funcs slice_ids live [Hflag | Hflag];
    unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded,
           tile_schedule_target_legalb, tile_arch_supported, tile_arch_is_trn, tile_arch_is_tpu;
    rewrite Hflag;
    split;
    destruct (map_option _ funcs) as [dec|]; try reflexivity;
    cbn [trn1_default_target trn1_floating_default_target selected_identity
         trn1_selection trn1_floating_selection selection_architecture
         String.eqb Ascii.eqb Bool.eqb orb andb negb];
    rewrite ?Bool.andb_false_r, ?Bool.andb_false_l;
    reflexivity.
Qed.

Theorem compile_verified_tile_slice_rejects_live_intermediate :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_verified_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    forall b, In b (cta_discarded_bufs art) -> ~ In b live.
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art Hc b Hin.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded in Hc.
  destruct (map_option _ funcs) as [dec|]; [|discriminate].
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|]; [|discriminate].
  destruct (compile_verified_tile_slice_ir _ pol sched sym prog dec slice_ids live)
    as [[[tp pl] disc]|]; [|discriminate].
  destruct (negb (tile_exact_nki_neg_gateb target pol tp)); [discriminate|].
  destruct (compile_tile_program_to_artifact target pol tp pl) as [a|]; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live &&
            dead_intermediates_okb (cta_discarded_bufs a) (cta_arg_bufs a)) eqn:Edead; [|discriminate].
  apply Bool.andb_true_iff in Edead as [Edead_l _].
  injection Hc as <-.
  exact (dead_intermediates_okb_sound (cta_discarded_bufs a) live Edead_l b Hin).
Qed.

Theorem compile_verified_tile_slice_rejects_discarded_arg :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_verified_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    (forall b, In b (cta_discarded_bufs art) -> ~ In b (cta_arg_bufs art)) /\
    exists decoded pol tp pl disc,
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      parse_tile_numerical_policy pol_str = Some pol /\
      compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
        pol sched sym prog decoded slice_ids live = Some (tp, pl, disc) /\
      (forall b, In b (tp_arg_bufs tp) -> ~ In b disc) /\
      (forall d, In d (tp_hbm_decls tp) -> ~ In (thd_buf_id d) disc).
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art Hc.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded in Hc.
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [dec|] eqn:Edec; [|discriminate].
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Epol; [|discriminate].
  destruct (compile_verified_tile_slice_ir _ pol sched sym prog dec slice_ids live)
    as [[[tp pl] disc]|] eqn:Eir; [|discriminate].
  destruct (negb (tile_exact_nki_neg_gateb target pol tp)); [discriminate|].
  destruct (compile_tile_program_to_artifact target pol tp pl) as [a|]; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live &&
            dead_intermediates_okb (cta_discarded_bufs a) (cta_arg_bufs a)) eqn:Edead; [|discriminate].
  apply Bool.andb_true_iff in Edead as [_ Edead_a].
  injection Hc as <-.
  split; [exact (dead_intermediates_okb_sound (cta_discarded_bufs a) (cta_arg_bufs a) Edead_a)|].
  destruct (compile_verified_tile_slice_ir_rejects_discarded_arg
              (selection_architecture (selected_identity target))
              pol sched sym prog dec slice_ids live tp pl disc Eir) as [Hda Hdd].
  exists dec, pol, tp, pl, disc.
  repeat split; assumption.
Qed.

Theorem compile_verified_tile_slice_exact_refinement :
  forall target sched sym prog funcs slice_ids live art,
    compile_verified_tile_slice target "exact"%string sched sym prog funcs slice_ids live = Some art ->
    exists decoded tp pl sid call fn,
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      slice_ids = [sid] /\
      nth_error (pp_stages prog) sid = Some call /\
      find_decoded_function decoded (psc_symbol call) = Some fn /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      cta_discarded_bufs art = [] /\
      tile_program_alloc_sound_prop (selection_architecture (selected_identity target)) tp pl /\
      ((cta_backend art = "neuron-nki"%string /\
        cta_lnc_cores art = tp_lnc_cores tp /\
        exists nk gen st_s,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          nki_stmts_ports_legalb gen (nk_body nk) = true /\
          nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
            (nk_body nk) trn_lifecycle_init
            (fun _ st_end =>
               trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
               forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
          nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
            trn_lifecycle_init = Some st_s /\
          forall iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1,
            params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_region_in_context fuel iw cfg ctx ReturnExit []
              (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], mem1) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)))
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        cta_lnc_cores art = 1%Z /\
        exists mk gen st_s,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          mosaic_stmts_geom_okb gen (mk_body mk) = true /\
          mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
            (fun st_end =>
               tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
               forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
          mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
          forall iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1,
            params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_region_in_context fuel iw cfg ctx ReturnExit []
              (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], mem1) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
              tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)))).
Proof.
  intros target sched sym prog funcs slice_ids live art Hc.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded in Hc.
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Edec; [|discriminate].
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Eleg; [|discriminate].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hc.
  destruct (compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
              TilePolicyExact sched sym prog decoded slice_ids live)
    as [[[tp pl] disc]|] eqn:Eir; [|discriminate].
  destruct (tile_exact_nki_neg_gateb target TilePolicyExact tp) eqn:Eneg;
    cbn [negb] in Hc; [|discriminate].
  destruct (compile_tile_program_to_artifact target TilePolicyExact tp pl)
    as [a|] eqn:Eart; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live &&
            dead_intermediates_okb (cta_discarded_bufs a) (cta_arg_bufs a)); [|discriminate].
  injection Hc as <-.
  pose proof (compile_verified_tile_slice_ir_exact_refines
                (selection_architecture (selected_identity target))
                sched sym prog decoded slice_ids live tp pl disc Eir)
    as [_ [_ [Halloc [sid [call [fn [Hsl [Hnth [Hfn Href_ir]]]]]]]]].
  pose proof (compile_verified_tile_slice_ir_exact_discarded_nil
                (selection_architecture (selected_identity target))
                sched sym prog decoded slice_ids live tp pl disc Eir) as Htp_disc.
  pose proof (compile_tile_program_to_artifact_sound target TilePolicyExact tp pl a Eart)
    as [Hpol [Hdisc [_ [Hprem Hbe_or]]]].
  rewrite Htp_disc in Hdisc.
  exists decoded, tp, pl, sid, call, fn.
  refine (conj eq_refl (conj Hsl (conj Hnth (conj Hfn (conj Hpol
    (conj (Hprem eq_refl) (conj Hdisc (conj Halloc _)))))))).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hpwt Hrel0 Hsrc Hev_nki.
    unfold tile_exact_nki_neg_gateb in Eneg.
    rewrite Hgen in Eneg.
    apply Bool.negb_true_iff in Eneg.
    destruct (Hsem tile_hw_exact_ieee tst0 tst1 tile_nki_hw_laws_exact_ieee (or_introl Eneg) Hev_nki)
      as [st0_alloc [st_t [Hfr [Hev_tp Hag]]]].
    pose proof (compile_tile_program_to_artifact_nki_hbm_reads_avoid target TilePolicyExact tp pl a Eart Hbe) as Hav_tp.
    destruct (eval_tile_stmts_hbm_alloc_frame_transport tile_hw_exact_ieee
                (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp))
                (tp_body tp) tst0 st0_alloc st_t
                tile_hw_exact_ieee_extensional Hfr Hav_tp Hev_tp)
      as [st_t0 [Hev_tp0 _]].
    pose proof (Href_ir iw cfg ctx fuel renv0 mem0 mem1 tst0 st_t0 Hpwt Hrel0 Hsrc Hev_tp0) as Hrel1.
    (* Extract underlying tp0/tp_ad from Eir to verify exact output cell coverage across run_tile_target_passes *)
    assert (Hir_unfold : exists fn' tp0 tp_ad,
              lower_normalized_to_tile (selection_architecture (selected_identity target)) TilePolicyExact fn' = Some tp0 /\
              adapt_exact_tile_program (selection_architecture (selected_identity target)) sched sym call tp0 = Some tp_ad /\
              tp = run_tile_target_passes sched TilePolicyExact tp_ad).
    { clear -Eir Hsl Hnth Hfn.
      unfold compile_verified_tile_slice_ir in Eir.
      destruct (tile_schedule_target_legalb _ sched); [|discriminate].
      destruct (pipeline_program_wfb prog); [|discriminate].
      destruct (tile_target_caps_of_arch _); [|discriminate].
      subst slice_ids; rewrite Hnth, Hfn in Eir.
      destruct (lower_exact_fn_to_tile _ fn) as [[tp0 sk]|] eqn:Elo; [|discriminate].
      destruct (adapt_exact_tile_program _ sched sym call tp0) as [tp_ad|] eqn:Ead; [|discriminate].
      destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
      unfold verify_and_alloc_candidate in Eir.
      destruct ((discarded_disjoint_from_argsb _ _ && _) && _); [|discriminate].
      destruct (allocate_tile_program _ _); [|discriminate].
      injection Eir as Htp_eq _ _; symmetry in Htp_eq.
      unfold lower_exact_fn_to_tile in Elo.
      destruct (lower_normalized_to_tile _ TilePolicyExact fn) as [tp_d|] eqn:Ed.
      - injection Elo as <- _; exists fn, tp_d, tp_ad; repeat split; assumption.
      - destruct (lower_normalized_to_tile _ TilePolicyExact (sink_2d_scalar_prelude_fn fn)) as [tp_s|] eqn:Es; [|discriminate].
        injection Elo as <- _; exists (sink_2d_scalar_prelude_fn fn), tp_s, tp_ad; repeat split; assumption. }
    destruct Hir_unfold as [fn' [tp0 [tp_ad [Hlow0 [Had Htp_eq]]]]].
    destruct (adapt_exact_tile_program_spec _ sched sym call tp0 tp_ad Had) as [Hbody_ad [Hdecls_ad _]].
    pose proof (nki_target_gen_arch_is_trn target gen Hgen) as Htrn.
    pose proof (adapt_exact_tile_program_trn_alloc_eq _ sched sym call fn' tp0 tp_ad Htrn Hlow0 Had) as Halloc_ad.
    pose proof (lower_normalized_to_tile_exact_trn_props _ fn' tp0 Htrn Hlow0)
      as [Hfl0 [_ [Huns0 [Hav0 Hcov0]]]].
    rewrite Htp_eq in Hev_tp, Hev_tp0, Hfr |- *.
    destruct (run_tile_target_passes_sound sched TilePolicyExact tp_ad tile_hw_exact_ieee st0_alloc st_t
                tile_target_pass_hw_laws_exact_ieee Hev_tp) as [st_orig [Hev_orig Hhbm_o]].
    destruct (run_tile_target_passes_sound sched TilePolicyExact tp_ad tile_hw_exact_ieee tst0 st_t0
                tile_target_pass_hw_laws_exact_ieee Hev_tp0) as [st_orig0 [Hev_orig0 Hhbm_o0]].
    rewrite Hbody_ad in Hev_orig, Hev_orig0.
    assert (Halloc_tp : nki_hbm_alloc_names (tp_param_names (run_tile_target_passes sched TilePolicyExact tp_ad))
                                            (tp_hbm_decls (run_tile_target_passes sched TilePolicyExact tp_ad)) =
                        nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))
      by (cbn [run_tile_target_passes tp_param_names tp_hbm_decls]; exact Halloc_ad).
    rewrite Halloc_tp in Hfr.
    pose proof (eval_tile_stmts_exact_flat_hbm_alloc_det
                  (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))
                  (tp_body tp0)
                  (fun nm _ _ => In nm (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0)))
                  st0_alloc tst0 st_orig st_orig0
                  (fun _ _ _ H => H) Hfl0 Huns0 Hav0
                  (hbm_alloc_frame_to_agree_outside _ _ _ Hfr)
                  Hev_orig Hev_orig0) as Hdet.
    eapply hbm_mem_state_rel_inbounds_frame; [|rewrite Htp_eq in Hrel1; exact Hrel1].
    intros d Hd.
    cbn [run_tile_target_passes tp_hbm_decls] in Hd.
    rewrite Hdecls_ad in Hd.
    apply in_map_iff in Hd as [d0 [<- Hd0]].
    unfold adapt_exact_hbm_decl, hbm_decl_shape; cbn [thd_name thd_static_shape].
    destruct (hbm_decl_shape d0) as [rows cols] eqn:Esh0.
    change (match thd_static_shape d0 with [r; c] => (r, c) | [r] => (r, 1%nat) | _ => (0%nat, 0%nat) end)
      with (hbm_decl_shape d0); rewrite Esh0.
    intros r c Hr Hc.
    destruct Hag as [_ [_ [Hhbm_n _]]].
    rewrite Hhbm_n, Hhbm_o, Hhbm_o0. symmetry.
    destruct Hdet as [_ [_ [Hhbm_det _]]]. apply Hhbm_det.
    intros [Hnm Hnw].
    specialize (Hcov0 d0 Hd0 Hnm); rewrite Esh0 in Hcov0.
    rewrite (Hcov0 r c Hr Hc) in Hnw; discriminate.
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    right. refine (conj Hbe (conj Hlnc _)).
    exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hpwt Hrel0 Hsrc Hev_mos.
    destruct (Hsem tile_hw_exact_ieee tst0 tst1 tile_mosaic_hw_laws_exact_ieee Hev_mos)
      as [st_t [Hev_tp Heq]].
    pose proof (Href_ir iw cfg ctx fuel renv0 mem0 mem1 tst0 st_t Hpwt Hrel0 Hsrc Hev_tp) as Hrel1.
    eapply hbm_mem_state_rel_tile_frame; [|exact Hrel1].
    intros nm r c. destruct Heq as [_ [_ [Hhbm _]]]. symmetry; exact (Hhbm nm r c).
Qed.

Theorem compile_verified_tile_slice_nki_refinement :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_verified_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    cta_backend art = "neuron-nki"%string ->
    exists decoded pol tp pl disc nk gen st_s,
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      parse_tile_numerical_policy pol_str = Some pol /\
      compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
        pol sched sym prog decoded slice_ids live = Some (tp, pl, disc) /\
      cta_policy art = tile_numerical_policy_name pol /\
      cta_lnc_cores art = tp_lnc_cores tp /\
      (pol = TilePolicyExact -> cta_premises art = []) /\
      dead_intermediates_okb (cta_discarded_bufs art) live = true /\
      (forall b, In b (cta_discarded_bufs art) -> ~ In b live) /\
      (forall b, In b (cta_discarded_bufs art) -> ~ In b (cta_arg_bufs art)) /\
      tile_program_alloc_sound_prop (selection_architecture (selected_identity target)) tp pl /\
      emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
      nki_target_gen target = Some gen /\
      nki_stmts_ports_legalb gen (nk_body nk) = true /\
      nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
        (nk_body nk) trn_lifecycle_init
        (fun _ st_end =>
           trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
           forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
      nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
        trn_lifecycle_init = Some st_s /\
      tile_stmts_hbm_reads_disjointb
        (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) (tp_body tp) = true /\
      (forall hw tst0 tst1,
         nki_hw_laws pol hw ->
         nki_neg_nan_ok hw (tp_body tp) ->
         eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
         exists st0_alloc st_t,
           hbm_alloc_frame (nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp)) tst0 st0_alloc /\
           eval_tile_stmts hw st0_alloc (tp_body tp) st_t /\
           tile_state_agree_except_list (nki_synth_vars (tp_body tp)) tst1 st_t /\
           (pol = TilePolicyBounded ->
            forall nm, ~ In nm (tp_written_hbm_names tp) ->
              forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c)) /\
      (pol = TilePolicyBounded ->
       pipeline_program_wfb prog = true /\
       slice_ids <> [] /\
       (tss_spmd_lnc2 sched = true ->
          selection_architecture (selected_identity target) = "nc_v3"%string /\
          forall m : Z, 0 <= m ->
            let '(s0, l0) := tile_trn2_lnc2_slice 0 m in
            let '(s1, l1) := tile_trn2_lnc2_slice 1 m in
            s0 = 0 /\ s1 = s0 + l0 /\ s1 + l1 = m /\
            forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)) /\
       (tss_fp8_double_row sched = true ->
          selection_architecture (selected_identity target) = "nc_v3"%string /\
          forall kp a_stat b_mov m n,
            (kp <= 256)%nat ->
            (trn2_double_row_lo_kp kp <= 128)%nat /\
            (trn2_double_row_hi_kp kp <= 128)%nat /\
            trn2_double_row_split_dot kp a_stat b_mov m n =
              trn_systolic_dot kp a_stat b_mov m n) /\
       (tss_pack_128 sched = true ->
          forall tile_f chunk p f,
            (p < 64)%nat -> (f < tile_f)%nat ->
            let '(P, f') := tile_pack_128_fwd chunk p f in
            (P < 128)%nat /\ (f' < tile_f)%nat /\
            tile_pack_128_inv P f' = (chunk, p, f))).
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art Hc Hbe.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded in Hc.
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Edec; [|discriminate].
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Eleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Epol; [|discriminate].
  destruct (compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
              pol sched sym prog decoded slice_ids live)
    as [[[tp pl] disc]|] eqn:Eir; [|discriminate].
  destruct (tile_exact_nki_neg_gateb target pol tp) eqn:Eneg;
    cbn [negb] in Hc; [|discriminate].
  destruct (compile_tile_program_to_artifact target pol tp pl)
    as [a|] eqn:Eart; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live &&
            dead_intermediates_okb (cta_discarded_bufs a) (cta_arg_bufs a)) eqn:Edead; [|discriminate].
  apply Bool.andb_true_iff in Edead as [Edead_l Edead_a].
  injection Hc as <-.
  pose proof (compile_verified_tile_slice_ir_alloc_sound
                (selection_architecture (selected_identity target))
                pol sched sym prog decoded slice_ids live tp pl disc Eir) as Halloc.
  pose proof (compile_tile_program_to_artifact_sound target pol tp pl a Eart)
    as [Hpol_name [_ [_ [Hprem [Hnki | Hmos]]]]].
  - destruct Hnki as [_ [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    exists decoded, pol, tp, pl, disc, nk, gen, st_s.
    refine (conj eq_refl (conj eq_refl (conj Eir (conj Hpol_name (conj Hlnc (conj Hprem
      (conj Edead_l (conj (dead_intermediates_okb_sound _ _ Edead_l)
      (conj (dead_intermediates_okb_sound _ _ Edead_a) (conj Halloc
      (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun (conj Hdisj_reads (conj _ _))))))))))))))))).
    + intros hw tst0 tst1 Hlaws Hneg_ok Hev.
      destruct (Hsem hw tst0 tst1 Hlaws Hneg_ok Hev) as [st0_alloc [st_t [Hfr [Hev_t Hag]]]].
      exists st0_alloc, st_t. split; [exact Hfr | split; [exact Hev_t | split; [exact Hag|]]].
      intros Hp nm Hnin r c. subst pol.
      destruct (compile_verified_tile_slice_ir_bounded_hbm_sound
                  (selection_architecture (selected_identity target))
                  sched sym prog decoded slice_ids live tp pl disc Eir)
        as [_ [_ [_ [_ [_ [_ [Hframe _]]]]]]].
      destruct Hag as [_ [_ [Hhbm _]]].
      destruct Hfr as [_ [_ [Hfr_hbm _]]].
      rewrite Hhbm, (Hframe hw st0_alloc st_t Hev_t nm Hnin).
      symmetry; apply Hfr_hbm.
      intro Hin; exact (Hnin (nki_hbm_alloc_names_in_written_names tp nm Hin)).
    + intro Hp. subst pol.
      destruct (compile_verified_tile_slice_ir_bounded_hbm_sound
                  (selection_architecture (selected_identity target))
                  sched sym prog decoded slice_ids live tp pl disc Eir)
        as [Hwf [Hne [_ [_ [_ [_ [_ [Hlnc2 [Hfp8 Hpack]]]]]]]]].
      exact (conj Hwf (conj Hne (conj Hlnc2 (conj Hfp8 Hpack)))).
  - destruct Hmos as [Hbe_m _]. rewrite Hbe in Hbe_m. discriminate.
Qed.

Theorem compile_verified_tile_slice_mosaic_refinement :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_verified_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    cta_backend art = "mosaic-tpu"%string ->
    exists decoded pol tp pl disc mk gen st_s,
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      parse_tile_numerical_policy pol_str = Some pol /\
      compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
        pol sched sym prog decoded slice_ids live = Some (tp, pl, disc) /\
      cta_policy art = tile_numerical_policy_name pol /\
      cta_lnc_cores art = 1%Z /\
      (pol = TilePolicyExact -> cta_premises art = []) /\
      dead_intermediates_okb (cta_discarded_bufs art) live = true /\
      (forall b, In b (cta_discarded_bufs art) -> ~ In b live) /\
      (forall b, In b (cta_discarded_bufs art) -> ~ In b (cta_arg_bufs art)) /\
      tile_program_alloc_sound_prop (selection_architecture (selected_identity target)) tp pl /\
      emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
      mosaic_target_gen target = Some gen /\
      mosaic_stmts_geom_okb gen (mk_body mk) = true /\
      mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
        (fun st_end =>
           tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
           forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
      mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
      (forall hw tst0 tst1,
         mosaic_hw_laws pol hw ->
         eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
           hw tst0 (mk_body mk) tst1 ->
         exists st_t,
           eval_tile_stmts hw tst0 (tp_body tp) st_t /\
           tile_state_equiv tst1 st_t /\
           (pol = TilePolicyBounded ->
            forall nm, ~ In nm (tp_written_hbm_names tp) ->
              forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c)) /\
      (pol = TilePolicyBounded ->
       pipeline_program_wfb prog = true /\
       slice_ids <> []).
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art Hc Hbe.
  unfold compile_verified_tile_slice, compile_verified_tile_slice_decoded in Hc.
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Edec; [|discriminate].
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Eleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Epol; [|discriminate].
  destruct (compile_verified_tile_slice_ir (selection_architecture (selected_identity target))
              pol sched sym prog decoded slice_ids live)
    as [[[tp pl] disc]|] eqn:Eir; [|discriminate].
  destruct (tile_exact_nki_neg_gateb target pol tp) eqn:Eneg;
    cbn [negb] in Hc; [|discriminate].
  destruct (compile_tile_program_to_artifact target pol tp pl)
    as [a|] eqn:Eart; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live &&
            dead_intermediates_okb (cta_discarded_bufs a) (cta_arg_bufs a)) eqn:Edead; [|discriminate].
  apply Bool.andb_true_iff in Edead as [Edead_l Edead_a].
  injection Hc as <-.
  pose proof (compile_verified_tile_slice_ir_alloc_sound
                (selection_architecture (selected_identity target))
                pol sched sym prog decoded slice_ids live tp pl disc Eir) as Halloc.
  pose proof (compile_tile_program_to_artifact_sound target pol tp pl a Eart)
    as [Hpol_name [_ [_ [Hprem [Hnki | Hmos]]]]].
  - destruct Hnki as [Hbe_n _]. rewrite Hbe in Hbe_n. discriminate.
  - destruct Hmos as [_ [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    exists decoded, pol, tp, pl, disc, mk, gen, st_s.
    refine (conj eq_refl (conj eq_refl (conj Eir (conj Hpol_name (conj Hlnc (conj Hprem
      (conj Edead_l (conj (dead_intermediates_okb_sound _ _ Edead_l)
      (conj (dead_intermediates_okb_sound _ _ Edead_a) (conj Halloc
      (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun (conj _ _)))))))))))))))).
    + intros hw tst0 tst1 Hlaws Hev.
      destruct (Hsem hw tst0 tst1 Hlaws Hev) as [st_t [Hev_t Heq]].
      exists st_t. split; [exact Hev_t | split; [exact Heq|]].
      intros Hp nm Hnin r c. subst pol.
      destruct (compile_verified_tile_slice_ir_bounded_hbm_sound
                  (selection_architecture (selected_identity target))
                  sched sym prog decoded slice_ids live tp pl disc Eir)
        as [_ [_ [_ [_ [_ [_ [Hframe _]]]]]]].
      destruct Heq as [_ [_ [Hhbm _]]].
      rewrite Hhbm, (Hframe hw tst0 st_t Hev_t nm Hnin). reflexivity.
    + intro Hp. subst pol.
      destruct (compile_verified_tile_slice_ir_bounded_hbm_sound
                  (selection_architecture (selected_identity target))
                  sched sym prog decoded slice_ids live tp pl disc Eir)
        as [Hwf [Hne _]].
      split; assumption.
Qed.

(** ** 9. Multi-Stage Exact Slice Composition & Closed Bounded Source-to-Native Refinement

    Closes the remaining Layer 7 formal proof gaps (0 axioms, 0 [Reals], 0 [Admitted],
    100% [Closed under the global context]):
    - [source_pipeline_exact_tile_slice_refinement]: connects [PipelineTileFusion]
      2-stage fusion ([pipeline_tile_stage_check]) to the unified exact-mode slice
      compiler ([compile_verified_tile_slice] / [compile_verified_tile_slice_exact_refinement]),
      proving end-to-end bit-exact IEEE-754 binary32 refinement (covering fused elementwise
      DAGs, 2D transposes, 2D row broadcasts, and 2D row-max reductions) with ZERO device premises!
    - [source_api_tile_contraction_bounded_refinement]: lifts [lower_normalized_contraction_bounded_refines]
      across [run_tile_target_passes_sound] and [compile_tile_program_to_artifact_sound]
      for BOTH Trainium NKI ([eval_nki_stmts]) and Google TPU Mosaic ([eval_mosaic_stmts]),
      exposing non-vacuous input-guarded ([contraction_chunks_guarded]) concrete computable
      [MmaEnvelope] error bounds ([contraction_chunks_mma_error_bound]) under per-chunk-length
      [trn_nc_matmul_bf16_conformance] / [tpu_mxu_bf16_conformance] hypotheses, lifted to
      [floating_budget_equiv] and [hbm_mem_state_budget_rel] when combined with [src_err].
    - [source_api_tile_row_reduce_bounded_refinement]: lifts [lower_normalized_row_reduce_bounded_refines]
      across [run_tile_target_passes_sound] and [compile_tile_program_to_artifact_sound]
      for [TileCompositionalLowering.RrkRmsNorm] and [TileCompositionalLowering.RrkOnlineSoftmax]
      on BOTH NKI and Mosaic with out-of-bounds write-set containment on [rrd_out_buf d] and
      per-op [trn_activation_conformance] / [tpu_vpu_conformance] tied directly to [tes_hbm tst1].
    - [source_api_tile_sdpa_bounded_refinement]: lifts [lower_normalized_online_sdpa_bounded_refines]
      across [allocate_tile_program_sound] and [compile_tile_program_to_artifact_sound],
      connecting a genuinely wired 3-stage sequential source reference
      [[bmm_qk (mem_qk0 -> mem_qk1); online_softmax (mem_qk1 -> mem_sm1); FP32->BF16 cast -> bmm_pv (mem_pv0 -> mem_pv1)]]
      to [eval_nki_stmts] / [eval_mosaic_stmts] with derived inter-stage HBM equalities,
      all-Q/all-KV-chunk hardware conformance tied directly to [tes_hbm tst1], and companion
      constructive [QArith] exact-rational algebraic chunk-invariance. *)

Theorem source_pipeline_exact_tile_slice_refinement :
  forall target (cA cB cF : source_pipeline_component target) plan
         checkedF sched sym prog funcs slice_ids live art
         values entries argsA argsB argsF,
    pipeline_tile_stage_check target cA cB cF = Some plan ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    stage_checked _ _ _ _ _ (pipeline_handle _ cF) = SerialSourceStage checkedF ->
    source_api_input_check target (pipeline_session _ cF) (pipeline_handle _ cF) argsF entries = true ->
    compile_verified_tile_slice target "exact"%string sched sym prog funcs slice_ids live = Some art ->
    (forall decoded sid call fn,
       map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded ->
       slice_ids = [sid] ->
       nth_error (pp_stages prog) sid = Some call ->
       find_decoded_function decoded (psc_symbol call) = Some fn ->
       fn = checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ (pipeline_handle _ cF))) ->
    exists argumentsF memory_orig decoded tp pl sid call,
      let fnF := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ (pipeline_handle _ cF)) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      slice_ids = [sid] /\
      nth_error (pp_stages prog) sid = Some call /\
      find_decoded_function decoded (psc_symbol call) = Some fnF /\
      attach_arguments (decoded_function_parameters fnF) argsF = Returned argumentsF /\
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory_orig /\
      cta_policy art = "exact"%string /\
      cta_premises art = [] /\
      cta_discarded_bufs art = [] /\
      tile_program_alloc_sound_prop (selection_architecture (selected_identity target)) tp pl /\
      ((cta_backend art = "neuron-nki"%string /\
        cta_lnc_cores art = tp_lnc_cores tp /\
        exists nk gen st_s,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          nki_stmts_ports_legalb gen (nk_body nk) = true /\
          nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
            (nk_body nk) trn_lifecycle_init
            (fun _ st_end =>
               trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
               forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
          nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
            trn_lifecycle_init = Some st_s /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee tst0 (nk_body nk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        cta_lnc_cores art = 1%Z /\
        exists mk gen st_s,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          mosaic_stmts_geom_okb gen (mk_body mk) = true /\
          mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
            (fun st_end =>
               tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
               forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
          mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
          forall tst0 tst1,
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
              tile_hw_exact_ieee tst0 (mk_body mk) tst1 ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment argumentsF) memory_orig (tes_hbm tst1)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fnF)))).
Proof.
  intros target cA cB cF plan checkedF sched sym prog funcs slice_ids live art
         values entries argsA argsB argsF
         Hfuse HargsAB HargsF HcallAB HserF HchkF Hslice Hlink.
  destruct (source_api_checked_input_contract target (pipeline_session _ cF) (pipeline_handle _ cF)
              argsF entries HchkF) as [HiF HglobF].
  assert (HcallF : pipeline_component_callers target cF argsF entries).
  { unfold pipeline_component_callers, pipeline_original_stage.
    apply (proj2 (source_stage_same_signature _ _ _ _ _
                    (SerialSourceStage (session_admission _ (pipeline_session _ cF)))
                    (stage_checked _ _ _ _ _ (pipeline_handle _ cF))
                    (stage_parameters _ _ _ _ _ (pipeline_handle _ cF))
                    (serial_input argsF entries))).
    exists argsF, entries; split; [reflexivity | split; assumption]. }
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checkedF)) as [_ [HndF _]].
  destruct (source_api_serial_stage_bridge target (pipeline_session _ cF) (pipeline_handle _ cF)
              checkedF argsF entries HserF HchkF)
    as [argumentsF [finalF [HattF [HpwtF [HexecF [HregF [HoutF _]]]]]]].
  destruct (pipeline_tile_stage_check_candidate_sound target cA cB cF plan
              values entries argsA argsB argsF (caller_result (serial_input argsF entries) finalF)
              Hfuse HargsAB HargsF HcallAB HcallF HoutF)
    as [memory_orig [Hpipe_orig Hequiv_orig]].
  destruct (compile_verified_tile_slice_exact_refinement target sched sym prog funcs slice_ids live art Hslice)
    as [decoded [tp [pl [sid [call [fn [Hdec [Hsl [Hnth [Hfn [Hpol [Hprem [Hdisc [Halloc Hbe_or]]]]]]]]]]]]]].
  pose proof (Hlink decoded sid call fn Hdec Hsl Hnth Hfn) as Hfn_eq.
  subst fn.
  exists argumentsF, memory_orig, decoded, tp, pl, sid, call.
  refine (conj Hdec (conj Hsl (conj Hnth (conj Hfn (conj HattF (conj Hpipe_orig
    (conj Hpol (conj Hprem (conj Hdisc (conj Halloc _)))))))))).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Href]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros tst0 tst1 Hrel0 Hev.
    pose proof (Href (source_contract_index target) (source_contract_memory target)
                  (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
                  (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checkedF)))
                  (argument_environment argumentsF) (listed_memory entries) finalF tst0 tst1
                  HpwtF Hrel0 HregF Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Href]]]]]]]]]].
    right. refine (conj Hbe (conj Hlnc _)).
    exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros tst0 tst1 Hrel0 Hev.
    pose proof (Href (source_contract_index target) (source_contract_memory target)
                  (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)
                  (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checkedF)))
                  (argument_environment argumentsF) (listed_memory entries) finalF tst0 tst1
                  HpwtF Hrel0 HregF Hev) as Hrel_fin.
    apply (hbm_mem_state_rel_byte_memory_equiv _ _ _ _ (caller_result (serial_input argsF entries) finalF)
             memory_orig _ _ _ (byte_memory_equiv_sym _ _ Hequiv_orig)).
    eapply hbm_mem_state_rel_caller_result;
      [rewrite HserF; exact HndF | exact HiF | exact HattF | exact Hrel_fin].
Qed.

(** Shared backend-independent bounded contraction postcondition lifted to [tes_hbm tst1]. *)
Definition tile_contraction_bounded_post
    (arch : string) (hw : tile_hw_ops) (fn : decoded_function) (tp0 : tile_program)
    (d : contraction_leaf_desc) (iw : index_width) (cfg : byte_memory_config)
    (ctx : thread_execution_context) (renv0 : runtime_environment) (final_mem : byte_memory)
    (tst0 tst1 : tile_exec_state) : Prop :=
  exists st_tile caps hbm_src,
    tile_target_caps_of_arch arch = Some caps /\
    eval_tile_stmts hw tst0 (tp_body tp0) st_tile /\
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
    (forall r c, (r < cld_m d)%nat -> (c < cld_n d)%nat ->
       tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) r c =
       tes_hbm st_tile (tile_hbm_name (cld_out_buf d)) r c) /\
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 final_mem hbm_src
      (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)) /\
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) ->
       (forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c) /\ hbm_src nm = tes_hbm tst0 nm) /\
    contraction_source_hbm_spec d (tes_hbm tst0) hbm_src /\
    contraction_bounded_hbm_spec caps hw d (tes_hbm tst0) (tes_hbm st_tile) /\
    (* BF16 -> FP32 End-to-End Chained MMA Envelope with CONCRETE Computable Bound *)
    (forall (params_of_len : nat -> mma_envelope_parameters),
       cld_in_fmt d = BFloat16 ->
       cld_out_fmt d = Binary32 ->
       bounded_tile_layout_hw_ok hw ->
       (forall k_off len_k,
          In (k_off, len_k) (tile_peel_chunks (cld_k d) (ttc_tile_k caps)) ->
          if ttc_needs_lhs_transpose caps
          then tile_hw_trn_conforms (params_of_len len_k) hw
          else tile_hw_tpu_conforms (params_of_len len_k) hw) ->
       (forall i j, (i < cld_m d)%nat -> (j < cld_n d)%nat ->
          contraction_chunks_guarded params_of_len d (tes_hbm tst0) i j
            (tile_peel_chunks (cld_k d) (ttc_tile_k caps)) = true) ->
       (forall i j, (i < cld_m d)%nat -> (j < cld_n d)%nat ->
          let native_err :=
            contraction_chunks_mma_error_bound params_of_len d (tes_hbm tst0) i j
              (tile_peel_chunks (cld_k d) (ttc_tile_k caps)) in
          exists ideal u_tile,
            0 <= native_err /\
            contraction_bf16_exact_ideal d (tes_hbm tst0) i j = Some ideal /\
            floating_raw_valid Binary32 (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j) /\
            floating_finite_units Binary32 (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j) = Some u_tile /\
            Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) u_tile - ideal) <= native_err) /\
       (forall (src_err : nat -> nat -> Z),
          (forall i j ideal,
             (i < cld_m d)%nat -> (j < cld_n d)%nat ->
             contraction_bf16_exact_ideal d (tes_hbm tst0) i j = Some ideal ->
             0 <= src_err i j /\
             exists u_src,
               floating_finite_units Binary32 (hbm_src (tile_hbm_name (cld_out_buf d)) i j) = Some u_src /\
               Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) u_src - ideal) <= src_err i j) ->
          (forall i j, (i < cld_m d)%nat -> (j < cld_n d)%nat ->
             floating_budget_equiv Binary32
               (budget_ceil
                  (src_err i j +
                   contraction_chunks_mma_error_bound params_of_len d (tes_hbm tst0) i j
                     (tile_peel_chunks (cld_k d) (ttc_tile_k caps)))
                  (mma_seed_scale bf16_mma_normal_spec))
               (hbm_src (tile_hbm_name (cld_out_buf d)) i j)
               (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j)) /\
          hbm_mem_state_budget_rel iw cfg (execution_access_context ctx) renv0 final_mem (tes_hbm tst1)
            (fun nm r c =>
               if String.eqb nm (tile_hbm_name (cld_out_buf d))
               then budget_ceil
                      (src_err r c +
                       contraction_chunks_mma_error_bound params_of_len d (tes_hbm tst0) r c
                         (tile_peel_chunks (cld_k d) (ttc_tile_k caps)))
                      (mma_seed_scale bf16_mma_normal_spec)
               else 0)
            (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)))).

Local Lemma lift_contraction_bounded_post :
  forall arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1,
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, LrcContraction d) ->
    params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
      (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)) ->
    eval_region_in_context fuel iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], final_mem) ->
    eval_tile_stmts hw tst0 (tp_body tp0) st_tile ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
    (forall r c, (r < cld_m d)%nat -> (c < cld_n d)%nat ->
       tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) r c =
       tes_hbm st_tile (tile_hbm_name (cld_out_buf d)) r c) ->
    (forall d0, In d0 (tp_hbm_decls tp0) ->
       thd_name d0 = tile_hbm_name (cld_out_buf d) ->
       hbm_decl_shape d0 = (cld_m d, cld_n d)) ->
    tile_contraction_bounded_post arch hw fn tp0 d iw cfg ctx renv0 final_mem tst0 tst1.
Proof.
  intros arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1
         Hcert Hpwt Hrel0 Hreg Hev_tp0 Hhbm_oth Hhbm_in Hout_sh.
  destruct (lower_normalized_contraction_bounded_refines arch hw fn tp0 d iw cfg ctx fuel
              renv0 mem0 final_mem tst0 st_tile Hcert Hpwt Hrel0 Hreg Hev_tp0)
    as [caps [hbm_src [Hcaps [Hrel_src [Hoth [Hsrc_spec [Hbd_spec Hmma]]]]]]].
  exists st_tile, caps, hbm_src.
  refine (conj Hcaps (conj Hev_tp0 (conj Hhbm_oth (conj Hhbm_in (conj Hrel_src (conj _ (conj Hsrc_spec (conj Hbd_spec _)))))))).
  - intros nm Hne; destruct (Hoth nm Hne) as [Ht Hs].
    split; [intros r c; rewrite (Hhbm_oth nm Hne r c), Ht; reflexivity | exact Hs].
  - intros params_of_len Hinf Houtf Hlay Hconf Hguard.
    destruct (Hmma params_of_len Hinf Houtf Hlay Hconf Hguard) as [Hnative Hcomb].
    split.
    + intros i j Hi Hj; destruct (Hnative i j Hi Hj) as [ideal [u_tile Hrest]].
      exists ideal, u_tile; rewrite (Hhbm_in i j Hi Hj); exact Hrest.
    + intros src_err Hsrc_b.
      destruct (Hcomb src_err Hsrc_b) as [Hpt Hbrel].
      split.
      * intros i j Hi Hj; rewrite (Hhbm_in i j Hi Hj); exact (Hpt i j Hi Hj).
      * eapply hbm_mem_state_budget_rel_inbounds_frame; [|exact Hbrel].
        intros d0 Hd0. destruct (hbm_decl_shape d0) as [rows cols] eqn:Esh.
        intros r c Hr Hc.
        destruct (String.eqb_spec (thd_name d0) (tile_hbm_name (cld_out_buf d))) as [Heq | Hne].
        -- pose proof (Hout_sh d0 Hd0 Heq) as Hsh0. rewrite Esh in Hsh0; injection Hsh0 as -> ->.
           rewrite Heq; symmetry; exact (Hhbm_in r c Hr Hc).
        -- symmetry; exact (Hhbm_oth (thd_name d0) Hne r c).
Qed.

Theorem source_api_tile_contraction_bounded_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked sched art values entries tp0 d,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle "bounded"%string sched = Some art ->
    source_api_input_check target session handle values entries = true ->
    lower_normalized_to_tile_certified (selection_architecture (selected_identity target)) TilePolicyBounded
      (checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) = Some (tp0, LrcContraction d) ->
    exists arguments final_mem tp pl,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let arch := selection_architecture (selected_identity target) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      tp = run_tile_target_passes sched TilePolicyBounded tp0 /\
      allocate_tile_program arch tp = Some pl /\
      tile_program_alloc_sound_prop arch tp pl /\
      cta_policy art = "bounded"%string /\
      ((cta_backend art = "neuron-nki"%string /\
        cta_lnc_cores art = tp_lnc_cores tp /\
        exists nk gen st_s,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          nki_stmts_ports_legalb gen (nk_body nk) = true /\
          nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
            (nk_body nk) trn_lifecycle_init
            (fun _ st_end =>
               trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
               forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
          nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
            trn_lifecycle_init = Some st_s /\
          forall hw tst0 tst1,
            nki_hw_laws TilePolicyBounded hw ->
            tile_target_pass_hw_laws TilePolicyBounded hw ->
            nki_neg_nan_ok hw (tp_body tp) ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
            tile_contraction_bounded_post arch hw fn tp0 d iw cfg ctx
              (argument_environment arguments) final_mem tst0 tst1)
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        cta_lnc_cores art = 1%Z /\
        exists mk gen st_s,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          mosaic_stmts_geom_okb gen (mk_body mk) = true /\
          mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
            (fun st_end =>
               tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
               forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
          mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
          forall hw tst0 tst1,
            mosaic_hw_laws TilePolicyBounded hw ->
            tile_target_pass_hw_laws TilePolicyBounded hw ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
              hw tst0 (mk_body mk) tst1 ->
            tile_contraction_bounded_post arch hw fn tp0 d iw cfg ctx
              (argument_environment arguments) final_mem tst0 tst1)).
Proof.
  intros target session handle checked sched art values entries tp0 d Hser Hcomp Hcheck Hcert.
  destruct (source_api_serial_stage_bridge target session handle checked values entries Hser Hcheck)
    as [arguments [final_mem [Hatt [Hpwt [Hexec [Hreg [_ Horig]]]]]]].
  unfold compile_verified_tile_stage, compile_verified_tile_decoded in Hcomp.
  set (fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) in *.
  set (arch := selection_architecture (selected_identity target)) in *.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hcomp.
  unfold lower_normalized_to_tile in Hcomp; rewrite Hcert in Hcomp; cbn [option_map fst] in Hcomp.
  set (tp := run_tile_target_passes sched TilePolicyBounded tp0) in *.
  destruct (allocate_tile_program arch tp) as [pl|] eqn:Halloc; [|discriminate].
  pose proof (allocate_tile_program_sound arch tp pl Halloc) as Hal_sound.
  pose proof (compile_tile_program_to_artifact_sound target TilePolicyBounded tp pl art Hcomp)
    as [Hpol [_ [_ [_ Hbe_or]]]].
  exists arguments, final_mem, tp, pl.
  refine (conj Hatt (conj Hexec (conj Horig (conj eq_refl (conj Halloc (conj Hal_sound (conj Hpol _))))))).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Htp_laws Hneg Hrel0 Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st0_alloc [st_t [Hfr [Hev_tp Hag]]]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw st0_alloc st_t Htp_laws Hev_tp)
      as [st_orig [Hev_orig Hhbm_o]].
    pose proof (lower_normalized_contraction_trn_props arch fn tp0 d
                  (nki_target_gen_arch_is_trn target gen Hgen) Hcert)
      as [Hav [Hall_out [Hcov Hout_sh]]].
    assert (Halloc_eq : nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp) =
                        nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0)) by reflexivity.
    rewrite Halloc_eq in Hfr.
    destruct (eval_tile_stmts_hbm_alloc_frame_transport hw
                (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))
                (tp_body tp0) tst0 st0_alloc st_orig
                (nhl_ext _ _ Hnki_laws) Hfr Hav Hev_orig)
      as [st_tile [Hev_tp0 Hcell_eq]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    eapply lift_contraction_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0| | |exact Hout_sh].
    + intros nm Hne r c; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; apply Hcell_eq.
      left; intro Hin; exact (Hne (Hall_out nm Hin)).
    + intros r c Hr Hc; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; apply Hcell_eq.
      right; exact (Hcov r c Hr Hc).
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    right. refine (conj Hbe (conj Hlnc _)).
    exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hmos_laws Htp_laws Hrel0 Hev_mos.
    destruct (Hsem hw tst0 tst1 Hmos_laws Hev_mos) as [st_t [Hev_tp Heq]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw tst0 st_t Htp_laws Hev_tp)
      as [st_tile [Hev_tp0 Hhbm_o]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    assert (Hout_sh : forall d0, In d0 (tp_hbm_decls tp0) ->
                        thd_name d0 = tile_hbm_name (cld_out_buf d) ->
                        hbm_decl_shape d0 = (cld_m d, cld_n d)).
    { clear -Hcert; intros d0 Hd0 Hnm.
      unfold lower_normalized_to_tile_certified in Hcert.
      destruct (tile_target_caps_of_arch arch) as [caps|]; [|discriminate].
      destruct (decoded_function_returns fn); [|discriminate].
      destruct (lower_region_to_tile _ caps TilePolicyBounded ReturnExit _ 0%nat _) as [[[[stmts cert0] tid'] specs]|] eqn:Elr; [|discriminate].
      destruct (build_hbm_decls _ specs) as [decls|] eqn:Ebd; [|discriminate].
      destruct (forallb _ decls); [|discriminate].
      destruct (if ttc_allow_scoped_allocs caps then Some stmts else hoist_allocs_for_tpu stmts); [|discriminate].
      injection Hcert as <- Hc0; subst cert0; cbn [tp_hbm_decls] in Hd0.
      assert (Hsp : specs = contraction_leaf_shape_specs d).
      { clear -Elr; destruct (S (region_depth (decoded_body (decoded_function_region fn)))) as [|fuel]; [discriminate|].
        cbn [lower_region_to_tile] in Elr; destruct (split_straight_region _) as [pre tail];
        destruct (run_straight_instrs false _ pre) as [senv1|]; [|discriminate].
        destruct tail as [k ids | instr rest]; [destruct ids; [destruct (exit_eqb k ReturnExit); discriminate | discriminate]|].
        destruct instr; try discriminate.
        - destruct results, types; try discriminate; destruct (ttc_allow_scoped_allocs caps); [|discriminate].
          destruct (se_lookup_bool _ _); [|discriminate]; destruct (bound_bool_to_tile_cond _); [|discriminate].
          destruct (lower_region_to_tile _ _ _ _ _ _ yes) as [[[[? ?] ?] ?]|]; [|discriminate].
          destruct (lower_region_to_tile _ _ _ _ _ _ no) as [[[[? ?] ?] ?]|]; [|discriminate].
          destruct rest as [kr [|? ?]|? ?]; [destruct (exit_eqb kr ReturnExit); discriminate | |];
            destruct (lower_region_to_tile _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; discriminate.
        - destruct arguments, initial, results, types; try discriminate.
          cbv zeta in Elr.
          match goal with H0 : match ?lo with Some _ => _ | None => None end = Some _ |- _ => destruct lo as [[[[s1 c1] tid1] sp1]|] eqn:Elo; [|discriminate] end.
          destruct rest as [kr [|? ?]|? ?];
            [destruct (exit_eqb kr ReturnExit); [injection Elr as Hs1 Hc1 Htid1 Hsp1; subst s1 c1 tid1 sp1 | discriminate]
            |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end
            |match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end].
          destruct (lower_contraction_leaf caps TilePolicyBounded senv1 0%nat lower upper step induction body) as [[[[? ?] ?] ?]|] eqn:Ec.
          + injection Elo as ? ? ? ?; subst.
            unfold lower_contraction_leaf in Ec; destruct (recognize_contraction_leaf _ _ _ _ _ _ _) as [d2|]; [|discriminate].
            destruct (floating_format_to_tile_dtype (cld_in_fmt d2)), (floating_format_to_tile_dtype (cld_out_fmt d2)); try discriminate.
            destruct (emit_contraction_m_chunks _ _ _ _ _ _ _ _); injection Ec as _ ? _ ?; subst; reflexivity.
          + repeat match goal with H0 : match ?e with Some _ => _ | None => _ end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; [discriminate|] end.
            destruct (check_unit_for_bounds senv1 lower upper step); [|discriminate].
            destruct (_ <? tile_index_bound); cbn [negb] in Elo; [|discriminate].
            match goal with H0 : match ?e with Some _ => _ | None => None end = Some _ |- _ => destruct e as [[[[? ?] ?] ?]|]; discriminate end. }
      subst specs.
      assert (Hout : thd_is_output d0 = true).
      { clear -Ebd Hd0 Hnm. unfold build_hbm_decls in Ebd; destruct (specs_consistentb _ && forallb _ _); [|discriminate].
        induction (extract_param_bufs (decoded_function_parameters fn)) as [|pbi rest IH] in decls, Ebd, Hd0 |- *;
          cbn [build_hbm_decls_aux] in Ebd; [injection Ebd as <-; inversion Hd0|].
        destruct (lookup_spec_for_buf _ (pbi_pos pbi)); destruct (_ && _ && _); try discriminate;
          destruct (floating_format_to_tile_dtype (pbi_format pbi)); try discriminate;
          destruct (build_hbm_decls_aux rest _) as [ds'|] eqn:Er; try discriminate;
          injection Ebd as <-; destruct Hd0 as [<- | Hd0]; [|exact (IH ds' eq_refl Hd0)| |exact (IH ds' eq_refl Hd0)];
          cbn [thd_name thd_is_output] in Hnm |- *; apply tile_hbm_name_inj in Hnm;
          unfold contraction_leaf_shape_specs; cbv zeta; cbn [existsb thss_buf_pos thss_is_output]; rewrite Hnm, Nat.eqb_refl; reflexivity. }
      destruct (build_hbm_decls_output_spec _ _ _ d0 Ebd Hd0 Hout) as [sp [Hin [Ho [_ Hsh]]]].
      unfold contraction_leaf_shape_specs in Hin; destruct (cld_lhs_transposed d); cbn [In] in Hin;
        destruct Hin as [<- | [<- | [<- | []]]]; try discriminate; exact Hsh. }
    eapply lift_contraction_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0| | |exact Hout_sh];
      intros; destruct Heq as [_ [_ [Hhbm_m _]]]; rewrite Hhbm_m, Hhbm_o; reflexivity.
Qed.

(** Shared backend-independent bounded RowReduce ([TileCompositionalLowering.RrkRmsNorm] & [TileCompositionalLowering.RrkOnlineSoftmax]) postcondition. *)
Definition tile_row_reduce_bounded_post
    (arch : string) (hw : tile_hw_ops) (fn : decoded_function) (tp0 : tile_program)
    (d : row_reduce_leaf_desc) (iw : index_width) (cfg : byte_memory_config)
    (ctx : thread_execution_context) (renv0 : runtime_environment) (final_mem : byte_memory)
    (tst0 tst1 : tile_exec_state) : Prop :=
  exists st_tile caps hbm_src,
    tile_target_caps_of_arch arch = Some caps /\
    eval_tile_stmts hw tst0 (tp_body tp0) st_tile /\
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
    (forall r c, (r < rrd_rows d)%nat -> (c < rrd_cols d)%nat ->
       tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c =
       tes_hbm st_tile (tile_hbm_name (rrd_out_buf d)) r c) /\
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 final_mem hbm_src
      (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)) /\
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) ->
       (forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c) /\ hbm_src nm = tes_hbm tst0 nm) /\
    (forall r c, ((rrd_rows d <= r)%nat \/ (rrd_cols d <= c)%nat) ->
       tes_hbm st_tile (tile_hbm_name (rrd_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (rrd_out_buf d)) r c) /\
    row_reduce_source_hbm_spec cfg d (tes_hbm tst0) hbm_src /\
    row_reduce_bounded_hbm_spec hw d (tes_hbm tst0) (tes_hbm st_tile) /\
    (* Instantiated Trainium LUT Activation Conformance tied directly to [tes_hbm tst0] & [tes_hbm tst1] *)
    (forall trn_p x_den ideal_rsqrt ideal_exp ideal_recip,
       (rrd_kind d = TileCompositionalLowering.RrkRmsNorm ->
        tile_hw_trn_act_conforms trn_p hw TrnActRsqrt x_den ideal_rsqrt ->
        forall r, (r < rrd_rows d)%nat ->
          exists eps_sc s_inv_c s_eps (sq_row : nat -> Z) ss mean den inv,
            fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d) = Some eps_sc /\
            thw_eval_ratio hw 1 (Z.of_nat (rrd_cols d)) = Some s_inv_c /\
            eval_const_tile_scalar hw eps_sc = Some s_eps /\
            (forall j, (j < rrd_cols d)%nat ->
               thw_uop hw TileUnarySquare (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) = Some (sq_row j)) /\
            eval_reduce_list (thw_red_step hw TileRedAdd) (map sq_row (seq 0 (rrd_cols d))) = Some ss /\
            thw_bin_op hw TileBinMul ss s_inv_c = Some mean /\
            thw_bin_op hw TileBinAdd mean s_eps = Some den /\
            thw_lut_op hw TileLutRsqrt None den = Some inv /\
            (forall den_u,
               floating_finite_units Binary32 den = Some den_u ->
               trn_in_domain_q (trn_p TrnActRsqrt) den_u x_den ->
               exists inv_u,
                 floating_raw_valid Binary32 inv /\
                 floating_finite_units Binary32 inv = Some inv_u /\
                 0 < tde_rel_err_den (trn_p TrnActRsqrt) /\
                 Z.abs (inv_u - ideal_rsqrt den_u) * tde_rel_err_den (trn_p TrnActRsqrt) <=
                   tde_rel_err_num (trn_p TrnActRsqrt) * Z.abs (ideal_rsqrt den_u)) /\
            match rrd_weight_buf d with
            | None =>
                forall c, (c < rrd_cols d)%nat ->
                  thw_bin_op hw TileBinMul (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r c) inv =
                  Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)
            | Some wb =>
                bounded_tile_layout_hw_ok hw ->
                forall c, (c < rrd_cols d)%nat ->
                  exists y_norm,
                    thw_bin_op hw TileBinMul (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r c) inv = Some y_norm /\
                    thw_bin_op hw TileBinMul y_norm (tes_hbm tst0 (tile_hbm_name wb) 0%nat c) =
                    Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)
            end) /\
       (rrd_kind d = TileCompositionalLowering.RrkOnlineSoftmax ->
        tile_hw_trn_act_conforms trn_p hw TrnActExp x_den ideal_exp ->
        tile_hw_trn_act_conforms trn_p hw TrnActRecipVector x_den ideal_recip ->
        forall r, (r < rrd_rows d)%nat ->
          exists m_val s_val inv_val (sh_row ex_row : nat -> Z),
            eval_reduce_list (thw_red_step hw TileRedMax)
              (map (fun j => tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) (seq 0 (rrd_cols d))) = Some m_val /\
            (forall j, (j < rrd_cols d)%nat ->
               thw_bin_op hw TileBinSub (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) m_val = Some (sh_row j) /\
               thw_lut_op hw TileLutExp None (sh_row j) = Some (ex_row j) /\
               forall sh_u,
                 floating_finite_units Binary32 (sh_row j) = Some sh_u ->
                 trn_in_domain_q (trn_p TrnActExp) sh_u x_den ->
                 exists ex_u,
                   floating_raw_valid Binary32 (ex_row j) /\
                   floating_finite_units Binary32 (ex_row j) = Some ex_u /\
                   0 < tde_rel_err_den (trn_p TrnActExp) /\
                   Z.abs (ex_u - ideal_exp sh_u) * tde_rel_err_den (trn_p TrnActExp) <=
                     tde_rel_err_num (trn_p TrnActExp) * Z.abs (ideal_exp sh_u)) /\
            eval_reduce_list (thw_red_step hw TileRedAdd) (map ex_row (seq 0 (rrd_cols d))) = Some s_val /\
            thw_lut_op hw TileLutRecip None s_val = Some inv_val /\
            (forall s_u,
               floating_finite_units Binary32 s_val = Some s_u ->
               trn_in_domain_q (trn_p TrnActRecipVector) s_u x_den ->
               exists inv_u,
                 floating_raw_valid Binary32 inv_val /\
                 floating_finite_units Binary32 inv_val = Some inv_u /\
                 0 < tde_rel_err_den (trn_p TrnActRecipVector) /\
                 Z.abs (inv_u - ideal_recip s_u) * tde_rel_err_den (trn_p TrnActRecipVector) <=
                   tde_rel_err_num (trn_p TrnActRecipVector) * Z.abs (ideal_recip s_u)) /\
            (forall c, (c < rrd_cols d)%nat ->
               thw_bin_op hw TileBinMul (ex_row c) inv_val =
               Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)))) /\
    (* Instantiated TPU VPU Activation Conformance tied directly to [tes_hbm tst0] & [tes_hbm tst1] *)
    (forall tpu_p x_den ideal_rsqrt ideal_exp ideal_recip,
       (rrd_kind d = TileCompositionalLowering.RrkRmsNorm ->
        tile_hw_tpu_vpu_conforms tpu_p hw TpuVpuRsqrt x_den ideal_rsqrt ->
        forall r, (r < rrd_rows d)%nat ->
          exists eps_sc s_inv_c s_eps (sq_row : nat -> Z) ss mean den inv,
            fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d) = Some eps_sc /\
            thw_eval_ratio hw 1 (Z.of_nat (rrd_cols d)) = Some s_inv_c /\
            eval_const_tile_scalar hw eps_sc = Some s_eps /\
            (forall j, (j < rrd_cols d)%nat ->
               thw_uop hw TileUnarySquare (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) = Some (sq_row j)) /\
            eval_reduce_list (thw_red_step hw TileRedAdd) (map sq_row (seq 0 (rrd_cols d))) = Some ss /\
            thw_bin_op hw TileBinMul ss s_inv_c = Some mean /\
            thw_bin_op hw TileBinAdd mean s_eps = Some den /\
            thw_lut_op hw TileLutRsqrt None den = Some inv /\
            (forall den_u,
               floating_finite_units Binary32 den = Some den_u ->
               tpu_in_domain_q (tpu_p TpuVpuRsqrt) den_u x_den ->
               exists inv_u,
                 floating_raw_valid Binary32 inv /\
                 floating_finite_units Binary32 inv = Some inv_u /\
                 0 < tpu_rel_err_den (tpu_p TpuVpuRsqrt) /\
                 Z.abs (inv_u - ideal_rsqrt den_u) * tpu_rel_err_den (tpu_p TpuVpuRsqrt) <=
                   tpu_rel_err_num (tpu_p TpuVpuRsqrt) * Z.abs (ideal_rsqrt den_u)) /\
            match rrd_weight_buf d with
            | None =>
                forall c, (c < rrd_cols d)%nat ->
                  thw_bin_op hw TileBinMul (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r c) inv =
                  Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)
            | Some wb =>
                bounded_tile_layout_hw_ok hw ->
                forall c, (c < rrd_cols d)%nat ->
                  exists y_norm,
                    thw_bin_op hw TileBinMul (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r c) inv = Some y_norm /\
                    thw_bin_op hw TileBinMul y_norm (tes_hbm tst0 (tile_hbm_name wb) 0%nat c) =
                    Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)
            end) /\
       (rrd_kind d = TileCompositionalLowering.RrkOnlineSoftmax ->
        tile_hw_tpu_vpu_conforms tpu_p hw TpuVpuExp x_den ideal_exp ->
        tile_hw_tpu_vpu_conforms tpu_p hw TpuVpuRecip x_den ideal_recip ->
        forall r, (r < rrd_rows d)%nat ->
          exists m_val s_val inv_val (sh_row ex_row : nat -> Z),
            eval_reduce_list (thw_red_step hw TileRedMax)
              (map (fun j => tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) (seq 0 (rrd_cols d))) = Some m_val /\
            (forall j, (j < rrd_cols d)%nat ->
               thw_bin_op hw TileBinSub (tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) r j) m_val = Some (sh_row j) /\
               thw_lut_op hw TileLutExp None (sh_row j) = Some (ex_row j) /\
               forall sh_u,
                 floating_finite_units Binary32 (sh_row j) = Some sh_u ->
                 tpu_in_domain_q (tpu_p TpuVpuExp) sh_u x_den ->
                 exists ex_u,
                   floating_raw_valid Binary32 (ex_row j) /\
                   floating_finite_units Binary32 (ex_row j) = Some ex_u /\
                   0 < tpu_rel_err_den (tpu_p TpuVpuExp) /\
                   Z.abs (ex_u - ideal_exp sh_u) * tpu_rel_err_den (tpu_p TpuVpuExp) <=
                     tpu_rel_err_num (tpu_p TpuVpuExp) * Z.abs (ideal_exp sh_u)) /\
            eval_reduce_list (thw_red_step hw TileRedAdd) (map ex_row (seq 0 (rrd_cols d))) = Some s_val /\
            thw_lut_op hw TileLutRecip None s_val = Some inv_val /\
            (forall s_u,
               floating_finite_units Binary32 s_val = Some s_u ->
               tpu_in_domain_q (tpu_p TpuVpuRecip) s_u x_den ->
               exists inv_u,
                 floating_raw_valid Binary32 inv_val /\
                 floating_finite_units Binary32 inv_val = Some inv_u /\
                 0 < tpu_rel_err_den (tpu_p TpuVpuRecip) /\
                 Z.abs (inv_u - ideal_recip s_u) * tpu_rel_err_den (tpu_p TpuVpuRecip) <=
                   tpu_rel_err_num (tpu_p TpuVpuRecip) * Z.abs (ideal_recip s_u)) /\
            (forall c, (c < rrd_cols d)%nat ->
               thw_bin_op hw TileBinMul (ex_row c) inv_val =
               Some (tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c)))).

Local Lemma lift_row_reduce_bounded_post :
  forall arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1,
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp0, LrcRowReduce d) ->
    params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
      (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)) ->
    eval_region_in_context fuel iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], final_mem) ->
    eval_tile_stmts hw tst0 (tp_body tp0) st_tile ->
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
    (forall r c, (r < rrd_rows d)%nat -> (c < rrd_cols d)%nat ->
       tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c =
       tes_hbm st_tile (tile_hbm_name (rrd_out_buf d)) r c) ->
    tile_row_reduce_bounded_post arch hw fn tp0 d iw cfg ctx renv0 final_mem tst0 tst1.
Proof.
  intros arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1
         Hcert Hpwt Hrel0 Hreg Hev_tp0 Hhbm_oth Hhbm_in.
  destruct (lower_normalized_row_reduce_bounded_refines arch hw fn tp0 d iw cfg ctx fuel
              renv0 mem0 final_mem tst0 st_tile Hcert Hpwt Hrel0 Hreg Hev_tp0)
    as [caps [hbm_src [Hcaps [Hrel_src [Hoth [Hoob [Hsrc_spec [Hbd_spec [Htrn Htpu]]]]]]]]].
  exists st_tile, caps, hbm_src.
  refine (conj Hcaps (conj Hev_tp0 (conj Hhbm_oth (conj Hhbm_in (conj Hrel_src (conj _ (conj Hoob (conj Hsrc_spec (conj Hbd_spec
    (conj _ _)))))))))).
  - intros nm Hne; destruct (Hoth nm Hne) as [Ht Hs].
    split; [intros r c; rewrite (Hhbm_oth nm Hne r c), Ht; reflexivity | exact Hs].
  - intros trn_p x_den ideal_rsqrt ideal_exp ideal_recip.
    destruct (Htrn trn_p x_den ideal_rsqrt ideal_exp ideal_recip) as [Hrms Hsm].
    split.
    + intros Hk Hc r Hr.
      destruct (Hrms Hk Hc r Hr) as [eps_sc [s_inv_c [s_eps [sq_row [ss [mean [den [inv
        [Heps [Hinv_c [Hseps [Hsq [Hss [Hmean [Hden [Hinv [Hinv_err Hout]]]]]]]]]]]]]]]]].
      exists eps_sc, s_inv_c, s_eps, sq_row, ss, mean, den, inv.
      refine (conj Heps (conj Hinv_c (conj Hseps (conj Hsq (conj Hss (conj Hmean (conj Hden (conj Hinv (conj Hinv_err _))))))))).
      destruct (rrd_weight_buf d) as [wb|].
      * intros Hlay c Hc'.
        destruct (Hout Hlay c Hc') as [y_norm [Hy1 Hy2]].
        exists y_norm; rewrite (Hhbm_in r c Hr Hc'); split; assumption.
      * intros c Hc'; rewrite (Hhbm_in r c Hr Hc'); exact (Hout c Hc').
    + intros Hk Hce Hcr r Hr.
      destruct (Hsm Hk Hce Hcr r Hr) as [m_val [s_val [inv_val [sh_row [ex_row
        [Hm [Hsh [Hs [Hinv [Hinv_err Hout]]]]]]]]]].
      exists m_val, s_val, inv_val, sh_row, ex_row.
      refine (conj Hm (conj Hsh (conj Hs (conj Hinv (conj Hinv_err _))))).
      intros c Hc'; rewrite (Hhbm_in r c Hr Hc'); exact (Hout c Hc').
  - intros tpu_p x_den ideal_rsqrt ideal_exp ideal_recip.
    destruct (Htpu tpu_p x_den ideal_rsqrt ideal_exp ideal_recip) as [Hrms Hsm].
    split.
    + intros Hk Hc r Hr.
      destruct (Hrms Hk Hc r Hr) as [eps_sc [s_inv_c [s_eps [sq_row [ss [mean [den [inv
        [Heps [Hinv_c [Hseps [Hsq [Hss [Hmean [Hden [Hinv [Hinv_err Hout]]]]]]]]]]]]]]]]].
      exists eps_sc, s_inv_c, s_eps, sq_row, ss, mean, den, inv.
      refine (conj Heps (conj Hinv_c (conj Hseps (conj Hsq (conj Hss (conj Hmean (conj Hden (conj Hinv (conj Hinv_err _))))))))).
      destruct (rrd_weight_buf d) as [wb|].
      * intros Hlay c Hc'.
        destruct (Hout Hlay c Hc') as [y_norm [Hy1 Hy2]].
        exists y_norm; rewrite (Hhbm_in r c Hr Hc'); split; assumption.
      * intros c Hc'; rewrite (Hhbm_in r c Hr Hc'); exact (Hout c Hc').
    + intros Hk Hce Hcr r Hr.
      destruct (Hsm Hk Hce Hcr r Hr) as [m_val [s_val [inv_val [sh_row [ex_row
        [Hm [Hsh [Hs [Hinv [Hinv_err Hout]]]]]]]]]].
      exists m_val, s_val, inv_val, sh_row, ex_row.
      refine (conj Hm (conj Hsh (conj Hs (conj Hinv (conj Hinv_err _))))).
      intros c Hc'; rewrite (Hhbm_in r c Hr Hc'); exact (Hout c Hc').
Qed.

Theorem source_api_tile_row_reduce_bounded_refinement :
  forall target (session : source_session target) (handle : source_handle target session)
         checked sched art values entries tp0 d,
    stage_checked _ _ _ _ _ handle = SerialSourceStage checked ->
    compile_verified_tile_stage target session handle "bounded"%string sched = Some art ->
    source_api_input_check target session handle values entries = true ->
    lower_normalized_to_tile_certified (selection_architecture (selected_identity target)) TilePolicyBounded
      (checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) = Some (tp0, LrcRowReduce d) ->
    exists arguments final_mem tp pl,
      let fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle) in
      let arch := selection_architecture (selected_identity target) in
      let iw := source_contract_index target in
      let cfg := source_contract_memory target in
      let ctx := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context in
      attach_arguments (decoded_function_parameters fn) values = Returned arguments /\
      source_api_execute target session handle values entries = Returned ([], final_mem) /\
      SourceGuarantee.source_outcome target (session_original target session) (session_selector target session)
        serial_source_launch_plan (serial_input values entries)
        (caller_result (serial_input values entries) final_mem) /\
      tp = run_tile_target_passes sched TilePolicyBounded tp0 /\
      allocate_tile_program arch tp = Some pl /\
      tile_program_alloc_sound_prop arch tp pl /\
      cta_policy art = "bounded"%string /\
      ((cta_backend art = "neuron-nki"%string /\
        cta_lnc_cores art = tp_lnc_cores tp /\
        exists nk gen st_s,
          emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
          nki_target_gen target = Some gen /\
          nki_stmts_ports_legalb gen (nk_body nk) = true /\
          nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
            (nk_body nk) trn_lifecycle_init
            (fun _ st_end =>
               trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
               forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
          nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
            trn_lifecycle_init = Some st_s /\
          forall hw tst0 tst1,
            nki_hw_laws TilePolicyBounded hw ->
            tile_target_pass_hw_laws TilePolicyBounded hw ->
            nki_neg_nan_ok hw (tp_body tp) ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
            tile_row_reduce_bounded_post arch hw fn tp0 d iw cfg ctx
              (argument_environment arguments) final_mem tst0 tst1)
       \/
       (cta_backend art = "mosaic-tpu"%string /\
        cta_lnc_cores art = 1%Z /\
        exists mk gen st_s,
          emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
          mosaic_target_gen target = Some gen /\
          mosaic_stmts_geom_okb gen (mk_body mk) = true /\
          mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
            (fun st_end =>
               tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
               forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
          mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
          forall hw tst0 tst1,
            mosaic_hw_laws TilePolicyBounded hw ->
            tile_target_pass_hw_laws TilePolicyBounded hw ->
            hbm_mem_state_rel iw cfg (execution_access_context ctx)
              (argument_environment arguments) (listed_memory entries) (tes_hbm tst0)
              (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
            eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
              hw tst0 (mk_body mk) tst1 ->
            tile_row_reduce_bounded_post arch hw fn tp0 d iw cfg ctx
              (argument_environment arguments) final_mem tst0 tst1)).
Proof.
  intros target session handle checked sched art values entries tp0 d Hser Hcomp Hcheck Hcert.
  destruct (source_api_serial_stage_bridge target session handle checked values entries Hser Hcheck)
    as [arguments [final_mem [Hatt [Hpwt [Hexec [Hreg [_ Horig]]]]]]].
  unfold compile_verified_tile_stage, compile_verified_tile_decoded in Hcomp.
  set (fn := checked_kernel _ _ _ _ (stage_checked _ _ _ _ _ handle)) in *.
  set (arch := selection_architecture (selected_identity target)) in *.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hcomp.
  unfold lower_normalized_to_tile in Hcomp; rewrite Hcert in Hcomp; cbn [option_map fst] in Hcomp.
  set (tp := run_tile_target_passes sched TilePolicyBounded tp0) in *.
  destruct (allocate_tile_program arch tp) as [pl|] eqn:Halloc; [|discriminate].
  pose proof (allocate_tile_program_sound arch tp pl Halloc) as Hal_sound.
  pose proof (compile_tile_program_to_artifact_sound target TilePolicyBounded tp pl art Hcomp)
    as [Hpol [_ [_ [_ Hbe_or]]]].
  exists arguments, final_mem, tp, pl.
  refine (conj Hatt (conj Hexec (conj Horig (conj eq_refl (conj Halloc (conj Hal_sound (conj Hpol _))))))).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Htp_laws Hneg Hrel0 Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st0_alloc [st_t [Hfr [Hev_tp Hag]]]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw st0_alloc st_t Htp_laws Hev_tp)
      as [st_orig [Hev_orig Hhbm_o]].
    pose proof (lower_normalized_row_reduce_trn_props arch fn tp0 d
                  (nki_target_gen_arch_is_trn target gen Hgen) Hcert)
      as [Hav [Hall_out Hcov]].
    assert (Halloc_eq : nki_hbm_alloc_names (tp_param_names tp) (tp_hbm_decls tp) =
                        nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0)) by reflexivity.
    rewrite Halloc_eq in Hfr.
    destruct (eval_tile_stmts_hbm_alloc_frame_transport hw
                (nki_hbm_alloc_names (tp_param_names tp0) (tp_hbm_decls tp0))
                (tp_body tp0) tst0 st0_alloc st_orig
                (nhl_ext _ _ Hnki_laws) Hfr Hav Hev_orig)
      as [st_tile [Hev_tp0 Hcell_eq]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    eapply lift_row_reduce_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0| |].
    + intros nm Hne r c; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; apply Hcell_eq.
      left; intro Hin; exact (Hne (Hall_out nm Hin)).
    + intros r c Hr Hc; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; apply Hcell_eq.
      right; exact (Hcov r c Hr Hc).
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    right. refine (conj Hbe (conj Hlnc _)).
    exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hmos_laws Htp_laws Hrel0 Hev_mos.
    destruct (Hsem hw tst0 tst1 Hmos_laws Hev_mos) as [st_t [Hev_tp Heq]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw tst0 st_t Htp_laws Hev_tp)
      as [st_tile [Hev_tp0 Hhbm_o]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    eapply lift_row_reduce_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0| |];
      intros; destruct Heq as [_ [_ [Hhbm_m _]]]; rewrite Hhbm_m, Hhbm_o; reflexivity.
Qed.

(** Shared backend-independent wired 3-stage Fused Online SDPA postcondition lifted to [tes_hbm tst1]. *)
Definition tile_sdpa_bounded_post
    (arch : string) (hw : tile_hw_ops) (d : online_sdpa_desc) (tp_sdpa : tile_program)
    (fn_qk : decoded_function) (tp_qk : tile_program) (d_qk : contraction_leaf_desc)
    (fn_sm : decoded_function) (tp_sm : tile_program) (d_sm : row_reduce_leaf_desc)
    (fn_pv : decoded_function) (tp_pv : tile_program) (d_pv : contraction_leaf_desc)
    (iw : index_width) (cfg : byte_memory_config) (ctx : thread_execution_context)
    (renv_qk : runtime_environment) (mem_qk1 : byte_memory) (hbm_qk0 : string -> tile_grid)
    (renv_sm : runtime_environment) (mem_sm1 : byte_memory) (hbm_sm0 : string -> tile_grid)
    (renv_pv : runtime_environment) (mem_pv1 : byte_memory) (hbm_pv0 : string -> tile_grid)
    (tst0 tst1 : tile_exec_state) : Prop :=
  exists st_tile caps hbm_qk1 hbm_sm1 hbm_pv1,
    let b_kv := Nat.min (ttc_tile_k caps) (ttc_tile_f caps) in
    tile_target_caps_of_arch arch = Some caps /\
    online_sdpa_desc_validb caps d = true /\
    eval_tile_stmts hw tst0 (tp_body tp_sdpa) st_tile /\
    (forall nm, nm <> tile_hbm_name (osd_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
    (forall r c, (r < osd_sq d)%nat -> (c < osd_dv d)%nat ->
       tes_hbm tst1 (tile_hbm_name (osd_out_buf d)) r c =
       tes_hbm st_tile (tile_hbm_name (osd_out_buf d)) r c) /\
    (* 1. Wired 3-stage unchunked source reference specifications *)
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_qk mem_qk1 hbm_qk1
      (tp_hbm_decls tp_qk) (extract_param_bufs (decoded_function_parameters fn_qk)) /\
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_sm mem_sm1 hbm_sm1
      (tp_hbm_decls tp_sm) (extract_param_bufs (decoded_function_parameters fn_sm)) /\
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_pv mem_pv1 hbm_pv1
      (tp_hbm_decls tp_pv) (extract_param_bufs (decoded_function_parameters fn_pv)) /\
    contraction_source_hbm_spec d_qk hbm_qk0 hbm_qk1 /\
    row_reduce_source_hbm_spec cfg d_sm hbm_sm0 hbm_sm1 /\
    contraction_source_hbm_spec d_pv hbm_pv0 hbm_pv1 /\
    (forall r c, (r < osd_sq d)%nat -> (c < osd_skv d)%nat ->
       hbm_sm0 (tile_hbm_name (rrd_in_buf d_sm)) r c =
       hbm_qk1 (tile_hbm_name (cld_out_buf d_qk)) r c) /\
    (forall r c, (r < osd_sq d)%nat -> (c < osd_skv d)%nat ->
       floating_compute_format_sat Binary32 BFloat16 NearestEven false
         (hbm_sm1 (tile_hbm_name (rrd_out_buf d_sm)) r c) =
       Some (hbm_pv0 (tile_hbm_name (cld_lhs_buf d_pv)) r c)) /\
    (* 2. Non-output HBM framing & 3. Chunked Online SDPA operational trace *)
    (forall nm, nm <> tile_hbm_name (osd_out_buf d) ->
       forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c) /\
    online_sdpa_tile_bounded_hbm_spec caps hw d (tes_hbm tst0) (tes_hbm st_tile) /\
    (* 4. Explicit Hardware Conformance Envelopes Tied Directly Across ALL Q- and KV-Chunks to [tes_hbm tst1] *)
    (forall (mma_params_of_len : nat -> mma_envelope_parameters)
            act_p_trn act_p_tpu x_den ideal_exp ideal_recip,
       (if ttc_needs_lhs_transpose caps
        then (forall len_k, (len_k = osd_dk d \/ exists k_off, In (k_off, len_k) (tile_peel_chunks (osd_skv d) b_kv)) ->
                tile_hw_trn_conforms (mma_params_of_len len_k) hw) /\
             tile_hw_trn_act_conforms act_p_trn hw TrnActExp x_den ideal_exp /\
             tile_hw_trn_act_conforms act_p_trn hw TrnActRecipVector x_den ideal_recip
        else (forall len_k, (len_k = osd_dk d \/ exists k_off, In (k_off, len_k) (tile_peel_chunks (osd_skv d) b_kv)) ->
                tile_hw_tpu_conforms (mma_params_of_len len_k) hw) /\
             tile_hw_tpu_vpu_conforms act_p_tpu hw TpuVpuExp x_den ideal_exp /\
             tile_hw_tpu_vpu_conforms act_p_tpu hw TpuVpuRecip x_den ideal_recip) ->
       forall q_off len_q,
         In (q_off, len_q) (tile_peel_chunks (osd_sq d) (ttc_tile_p caps)) ->
         exists kv0 len_kv0 kv_rest g_q m0 l0 o0 mf lf of_ inv_l,
           tile_peel_chunks (osd_skv d) b_kv = (kv0, len_kv0) :: kv_rest /\
           (forall i p, (i < len_q)%nat -> (p < osd_dk d)%nat ->
              g_q i p = tes_hbm tst0 (tile_hbm_name (osd_q_buf d)) (q_off + i)%nat p) /\
           online_sdpa_kv_first_conforms_rel caps hw mma_params_of_len act_p_trn act_p_tpu
             x_den ideal_exp d (tes_hbm tst0) q_off len_q kv0 len_kv0 g_q m0 l0 o0 /\
           online_sdpa_kv_rest_conforms_rel caps hw mma_params_of_len act_p_trn act_p_tpu
             x_den ideal_exp d (tes_hbm tst0) q_off len_q g_q kv_rest m0 l0 o0 mf lf of_ /\
           (forall i, (i < len_q)%nat ->
              thw_lut_op hw TileLutRecip None (lf i 0%nat) = Some (inv_l i 0%nat) /\
              sdpa_recip_conforms_cell caps act_p_trn act_p_tpu x_den ideal_recip (lf i 0%nat) (inv_l i 0%nat)) /\
           (forall i c, (i < len_q)%nat -> (c < osd_dv d)%nat ->
              thw_bin_op hw TileBinMul (of_ i c) (inv_l i 0%nat) =
                Some (tes_hbm tst1 (tile_hbm_name (osd_out_buf d)) (q_off + i)%nat c))) /\
    (* 5. Companion Constructive QArith Algebraic Chunk-Invariance over [tile_peel_chunks (osd_skv d) b_kv] *)
    (forall (ea : q_exp_algebra) (s v : nat -> Q),
       let '(m_f, l_f, o_f) := online_sdpa_chunked_run ea s v (tile_peel_chunks (osd_skv d) b_kv) in
       (m_f == q_max_list (s 0%nat) (map s (seq 0%nat (osd_skv d))))%Q /\
       (l_f == sdpa_exact_l ea s m_f (seq 0%nat (osd_skv d)))%Q /\
       (o_f == sdpa_exact_o ea s v m_f (seq 0%nat (osd_skv d)))%Q /\
       (0 < l_f)%Q /\
       forall mu : Q,
         (o_f / l_f == sdpa_exact_o ea s v mu (seq 0%nat (osd_skv d)) /
                       sdpa_exact_l ea s mu (seq 0%nat (osd_skv d)))%Q).

Theorem source_api_tile_sdpa_bounded_refinement :
  forall target d tp_sdpa pl art
         fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
         iw cfg ctx fuel_qk fuel_sm fuel_pv
         renv_qk mem_qk0 mem_qk1 hbm_qk0
         renv_sm mem_sm1 hbm_sm0
         renv_pv mem_pv0 mem_pv1 hbm_pv0,
    let arch := selection_architecture (selected_identity target) in
    emit_online_sdpa_tile_program arch d = Some tp_sdpa ->
    allocate_tile_program arch tp_sdpa = Some pl ->
    compile_tile_program_to_artifact target TilePolicyBounded tp_sdpa pl = Some art ->
    lower_normalized_to_tile_certified arch TilePolicyBounded fn_qk = Some (tp_qk, LrcContraction d_qk) ->
    lower_normalized_to_tile_certified arch TilePolicyBounded fn_sm = Some (tp_sm, LrcRowReduce d_sm) ->
    lower_normalized_to_tile_certified arch TilePolicyBounded fn_pv = Some (tp_pv, LrcContraction d_pv) ->
    cld_m d_qk = osd_sq d /\ cld_k d_qk = osd_dk d /\ cld_n d_qk = osd_skv d /\
      cld_in_fmt d_qk = BFloat16 /\ cld_out_fmt d_qk = Binary32 /\ cld_lhs_transposed d_qk = false ->
    rrd_kind d_sm = TileCompositionalLowering.RrkOnlineSoftmax /\ rrd_rows d_sm = osd_sq d /\ rrd_cols d_sm = osd_skv d ->
    cld_m d_pv = osd_sq d /\ cld_k d_pv = osd_skv d /\ cld_n d_pv = osd_dv d /\
      cld_in_fmt d_pv = BFloat16 /\ cld_out_fmt d_pv = Binary32 /\ cld_lhs_transposed d_pv = false ->
    params_well_typed_in_renv iw (decoded_function_parameters fn_qk) renv_qk ->
    params_well_typed_in_renv iw (decoded_function_parameters fn_sm) renv_sm ->
    params_well_typed_in_renv iw (decoded_function_parameters fn_pv) renv_pv ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_qk mem_qk0 hbm_qk0
      (tp_hbm_decls tp_qk) (extract_param_bufs (decoded_function_parameters fn_qk)) ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_sm mem_qk1 hbm_sm0
      (tp_hbm_decls tp_sm) (extract_param_bufs (decoded_function_parameters fn_sm)) ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv_pv mem_pv0 hbm_pv0
      (tp_hbm_decls tp_pv) (extract_param_bufs (decoded_function_parameters fn_pv)) ->
    eval_region_in_context fuel_qk iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn_qk)) renv_qk mem_qk0 = Returned ([], mem_qk1) ->
    eval_region_in_context fuel_sm iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn_sm)) renv_sm mem_qk1 = Returned ([], mem_sm1) ->
    eval_region_in_context fuel_pv iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn_pv)) renv_pv mem_pv0 = Returned ([], mem_pv1) ->
    (* Inter-stage wiring: Stage 1 output [S] in [mem_qk1] feeds Stage 2 input [S] directly;
       Stage 2 FP32 output [P_f32] in [mem_sm1] casts via nearest-even FP32->BF16 to Stage 3 [P_bf16] in [mem_pv0] *)
    (forall qk_out_p sm_in_p,
       lookup_param_buf_by_pos (extract_param_bufs (decoded_function_parameters fn_qk)) (cld_out_buf d_qk) = Some qk_out_p ->
       lookup_param_buf_by_pos (extract_param_bufs (decoded_function_parameters fn_sm)) (rrd_in_buf d_sm) = Some sm_in_p ->
       renv_sm (pbi_ssa_id sm_in_p) = renv_qk (pbi_ssa_id qk_out_p)) ->
    (forall sm_out_p pv_lhs_p v_sm v_pv r c p_f32 p_bf16,
       lookup_param_buf_by_pos (extract_param_bufs (decoded_function_parameters fn_sm)) (rrd_out_buf d_sm) = Some sm_out_p ->
       lookup_param_buf_by_pos (extract_param_bufs (decoded_function_parameters fn_pv)) (cld_lhs_buf d_pv) = Some pv_lhs_p ->
       renv_sm (pbi_ssa_id sm_out_p) = Some (FloatingMemrefBinding Binary32 v_sm) ->
       renv_pv (pbi_ssa_id pv_lhs_p) = Some (FloatingMemrefBinding BFloat16 v_pv) ->
       (r < osd_sq d)%nat -> (c < osd_skv d)%nat ->
       eval_runtime_memref_load iw cfg (execution_access_context ctx) mem_sm1
         (FloatingMemrefBinding Binary32 v_sm) [Bits Index (Z.of_nat (r * osd_skv d + c))] =
         Returned (FloatingBinding (FloatBits Binary32 p_f32)) ->
       eval_runtime_memref_load iw cfg (execution_access_context ctx) mem_pv0
         (FloatingMemrefBinding BFloat16 v_pv) [Bits Index (Z.of_nat (r * osd_skv d + c))] =
         Returned (FloatingBinding (FloatBits BFloat16 p_bf16)) ->
       floating_compute_format_sat Binary32 BFloat16 NearestEven false p_f32 = Some p_bf16) ->
    cta_policy art = "bounded"%string /\
    tile_program_alloc_sound_prop arch tp_sdpa pl /\
    ((cta_backend art = "neuron-nki"%string /\
      cta_lnc_cores art = tp_lnc_cores tp_sdpa /\
      exists nk gen st_s,
        emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
        nki_target_gen target = Some gen /\
        nki_stmts_ports_legalb gen (nk_body nk) = true /\
        nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
          (nk_body nk) trn_lifecycle_init
          (fun _ st_end =>
             trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
             forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
        nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
          trn_lifecycle_init = Some st_s /\
        forall hw tst0 tst1,
          nki_hw_laws TilePolicyBounded hw ->
          nki_neg_nan_ok hw (tp_body tp_sdpa) ->
          hbm_qk0 (tile_hbm_name (cld_lhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_q_buf d)) ->
          hbm_qk0 (tile_hbm_name (cld_rhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_kt_buf d)) ->
          hbm_pv0 (tile_hbm_name (cld_rhs_buf d_pv)) = tes_hbm tst0 (tile_hbm_name (osd_v_buf d)) ->
          eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
          tile_sdpa_bounded_post arch hw d tp_sdpa fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
            iw cfg ctx renv_qk mem_qk1 hbm_qk0 renv_sm mem_sm1 hbm_sm0 renv_pv mem_pv1 hbm_pv0 tst0 tst1)
     \/
     (cta_backend art = "mosaic-tpu"%string /\
      cta_lnc_cores art = 1%Z /\
      exists mk gen st_s,
        emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
        mosaic_target_gen target = Some gen /\
        mosaic_stmts_geom_okb gen (mk_body mk) = true /\
        mosaic_all_paths_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init
          (fun st_end =>
             tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
             forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle) /\
        mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
        forall hw tst0 tst1,
          mosaic_hw_laws TilePolicyBounded hw ->
          hbm_qk0 (tile_hbm_name (cld_lhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_q_buf d)) ->
          hbm_qk0 (tile_hbm_name (cld_rhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_kt_buf d)) ->
          hbm_pv0 (tile_hbm_name (cld_rhs_buf d_pv)) = tes_hbm tst0 (tile_hbm_name (osd_v_buf d)) ->
          eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk))
            hw tst0 (mk_body mk) tst1 ->
          tile_sdpa_bounded_post arch hw d tp_sdpa fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
            iw cfg ctx renv_qk mem_qk1 hbm_qk0 renv_sm mem_sm1 hbm_sm0 renv_pv mem_pv1 hbm_pv0 tst0 tst1)).
Proof.
  intros target d tp_sdpa pl art
         fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
         iw cfg ctx fuel_qk fuel_sm fuel_pv
         renv_qk mem_qk0 mem_qk1 hbm_qk0
         renv_sm mem_sm1 hbm_sm0
         renv_pv mem_pv0 mem_pv1 hbm_pv0 arch
         Hsdpa Halloc Hcomp Hqk Hsm Hpv Hdqk Hdsm Hdpv
         Hpwt_qk Hpwt_sm Hpwt_pv Hrel_qk0 Hrel_sm0 Hrel_pv0
         Hsrc_qk Hsrc_sm Hsrc_pv Hwire_12 Hwire_23.
  pose proof (allocate_tile_program_sound arch tp_sdpa pl Halloc) as Hal_sound.
  pose proof (compile_tile_program_to_artifact_sound target TilePolicyBounded tp_sdpa pl art Hcomp)
    as [Hpol [_ [_ [_ Hbe_or]]]].
  assert (Hlift_sdpa : forall hw tst0 st_tile tst1,
            hbm_qk0 (tile_hbm_name (cld_lhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_q_buf d)) ->
            hbm_qk0 (tile_hbm_name (cld_rhs_buf d_qk)) = tes_hbm tst0 (tile_hbm_name (osd_kt_buf d)) ->
            hbm_pv0 (tile_hbm_name (cld_rhs_buf d_pv)) = tes_hbm tst0 (tile_hbm_name (osd_v_buf d)) ->
            eval_tile_stmts hw tst0 (tp_body tp_sdpa) st_tile ->
            (forall nm, nm <> tile_hbm_name (osd_out_buf d) ->
               forall r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
            (forall r c, (r < osd_sq d)%nat -> (c < osd_dv d)%nat ->
               tes_hbm tst1 (tile_hbm_name (osd_out_buf d)) r c =
               tes_hbm st_tile (tile_hbm_name (osd_out_buf d)) r c) ->
            tile_sdpa_bounded_post arch hw d tp_sdpa fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
              iw cfg ctx renv_qk mem_qk1 hbm_qk0 renv_sm mem_sm1 hbm_sm0 renv_pv mem_pv1 hbm_pv0 tst0 tst1).
  { intros hw tst0 st_tile tst1 Hq_al Hkt_al Hv_al Hev_t Hhbm_oth Hhbm_in.
    destruct (lower_normalized_online_sdpa_bounded_refines arch hw d tp_sdpa
                fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
                iw cfg ctx fuel_qk fuel_sm fuel_pv
                renv_qk mem_qk0 mem_qk1 hbm_qk0
                renv_sm mem_sm1 hbm_sm0
                renv_pv mem_pv0 mem_pv1 hbm_pv0
                tst0 st_tile Hsdpa Hev_t Hqk Hsm Hpv Hdqk Hdsm Hdpv
                Hpwt_qk Hpwt_sm Hpwt_pv Hrel_qk0 Hrel_sm0 Hrel_pv0
                Hsrc_qk Hsrc_sm Hsrc_pv Hwire_12 Hwire_23 Hq_al Hkt_al Hv_al)
      as [caps [hbm_qk1 [hbm_sm1 [hbm_pv1 [Hcaps [Hval [Hrel_qk1 [Hrel_sm1 [Hrel_pv1
           [Hs_qk [Hs_sm [Hs_pv [Hs_w12 [Hs_w23 [Hoth [Htspec [Hconf Halg]]]]]]]]]]]]]]]]].
    destruct (tile_target_caps_pos arch caps Hcaps) as [Htp _].
    exists st_tile, caps, hbm_qk1, hbm_sm1, hbm_pv1.
    refine (conj Hcaps (conj Hval (conj Hev_t (conj Hhbm_oth (conj Hhbm_in (conj Hrel_qk1 (conj Hrel_sm1
      (conj Hrel_pv1 (conj Hs_qk (conj Hs_sm (conj Hs_pv (conj Hs_w12 (conj Hs_w23
      (conj _ (conj Htspec (conj _ Halg)))))))))))))))).
    - intros nm Hne r c; rewrite (Hhbm_oth nm Hne r c), (Hoth nm Hne); reflexivity.
    - intros mma_params_of_len act_p_trn act_p_tpu x_den ideal_exp ideal_recip Hc q_off len_q Hq_in.
      destruct (Hconf mma_params_of_len act_p_trn act_p_tpu x_den ideal_exp ideal_recip Hc q_off len_q Hq_in)
        as [kv0 [len_kv0 [kv_rest [g_q [m0 [l0 [o0 [mf [lf [of_ [inv_l
           [Hkv_eq [Hgq [Hfirst [Hrest [Hrecip Hout]]]]]]]]]]]]]]]].
      exists kv0, len_kv0, kv_rest, g_q, m0, l0, o0, mf, lf, of_, inv_l.
      refine (conj Hkv_eq (conj Hgq (conj Hfirst (conj Hrest (conj Hrecip _))))).
      intros i c Hi Hc'.
      assert (Hq_lt : (q_off + i < osd_sq d)%nat).
      { pose proof (tile_peel_chunks_concat_seq (osd_sq d) (ttc_tile_p caps) Htp) as Hcs.
        assert (Hin_s : In (q_off + i)%nat (seq 0%nat (osd_sq d))).
        { rewrite <- Hcs; apply in_concat; exists (seq q_off len_q); split;
            [apply in_map_iff; exists (q_off, len_q); split; [reflexivity | exact Hq_in]
            |apply in_seq; lia]. }
        apply in_seq in Hin_s; lia. }
      rewrite (Hhbm_in (q_off + i)%nat c Hq_lt Hc'); exact (Hout i c Hi Hc'). }
  refine (conj Hpol (conj Hal_sound _)).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun [Hdisj_reads Hsem]]]]]]]]]]].
    left; refine (conj Hbe (conj Hlnc _)); exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Hneg Hq_al Hkt_al Hv_al Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st0_alloc [st_t [Hfr [Hev_t Hag]]]].
    pose proof (compile_tile_program_to_artifact_nki_hbm_reads_avoid target TilePolicyBounded tp_sdpa pl art Hcomp Hbe) as Hav.
    pose proof (emit_online_sdpa_trn_props arch d tp_sdpa (nki_target_gen_arch_is_trn target gen Hgen) Hsdpa)
      as [Hall_out Hcov].
    destruct (eval_tile_stmts_hbm_alloc_frame_transport hw
                (nki_hbm_alloc_names (tp_param_names tp_sdpa) (tp_hbm_decls tp_sdpa))
                (tp_body tp_sdpa) tst0 st0_alloc st_t
                (nhl_ext _ _ Hnki_laws) Hfr Hav Hev_t)
      as [st_tile [Hev_tile Hcell_eq]].
    eapply Hlift_sdpa; [exact Hq_al | exact Hkt_al | exact Hv_al | exact Hev_tile| |].
    + intros nm Hne r c; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n; apply Hcell_eq.
      left; intro Hin; exact (Hne (Hall_out nm Hin)).
    + intros r c Hr Hc; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n; apply Hcell_eq.
      right; exact (Hcov r c Hr Hc).
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    right; refine (conj Hbe (conj Hlnc _)); exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hmos_laws Hq_al Hkt_al Hv_al Hev_mos.
    destruct (Hsem hw tst0 tst1 Hmos_laws Hev_mos) as [st_t [Hev_t Heq]].
    eapply Hlift_sdpa; [exact Hq_al | exact Hkt_al | exact Hv_al | exact Hev_t| |];
      intros; destruct Heq as [_ [_ [Hhbm_m _]]]; exact (Hhbm_m _ _ _).
Qed.
