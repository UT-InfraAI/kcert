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
  - intro H. discriminate.
  - intro H. discriminate.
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
  - destruct Hnki as [_ [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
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
        as [st_t [Hev_tp Hag_t]].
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
      destruct Hag_t as [_ [_ [Hhbm_n _]]].
      rewrite Hhbm_n, Hhbm_o. reflexivity.
    + (* Bounded-mode operational + compositional HBM step refinement *)
      intros -> hw tst0 tst1 Hnki_laws Htp_laws Hneg_ok Hev_nki.
      cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in Hpol.
      injection Hpol as <-.
      destruct (Hsem hw tst0 tst1 Hnki_laws Hneg_ok Hev_nki) as [st_t [Hev_tp Hag_t]].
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
      * intros nm r c. destruct Hag_t as [_ [_ [Hhbm_n _]]]. rewrite Hhbm_n, Hhbm_o. reflexivity.
      * split; [exact (Hstep tst0 st_tile Hev_tp0)|].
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
                  if dead_intermediates_okb (cta_discarded_bufs art) live_after_slice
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
  unfold verify_and_alloc_candidate in H.
  destruct (tile_program_policy_okb _ _ && tile_stmts_hbm_writes_inb _ _); [|discriminate].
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
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live) eqn:Edead; [|discriminate].
  injection Hc as <-.
  exact (dead_intermediates_okb_sound (cta_discarded_bufs a) live Edead b Hin).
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
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live); [|discriminate].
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
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hpwt Hrel0 Hsrc Hev_nki.
    unfold tile_exact_nki_neg_gateb in Eneg.
    rewrite Hgen in Eneg.
    apply Bool.negb_true_iff in Eneg.
    destruct (Hsem tile_hw_exact_ieee tst0 tst1 tile_nki_hw_laws_exact_ieee (or_introl Eneg) Hev_nki)
      as [st_t [Hev_tp Hag]].
    pose proof (Href_ir iw cfg ctx fuel renv0 mem0 mem1 tst0 st_t Hpwt Hrel0 Hsrc Hev_tp) as Hrel1.
    eapply hbm_mem_state_rel_tile_frame; [|exact Hrel1].
    intros nm r c. destruct Hag as [_ [_ [Hhbm _]]]. symmetry; exact (Hhbm nm r c).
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
      (forall hw tst0 tst1,
         nki_hw_laws pol hw ->
         nki_neg_nan_ok hw (tp_body tp) ->
         eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) hw tst0 (nk_body nk) tst1 ->
         exists st_t,
           eval_tile_stmts hw tst0 (tp_body tp) st_t /\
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
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live) eqn:Edead; [|discriminate].
  injection Hc as <-.
  pose proof (compile_verified_tile_slice_ir_alloc_sound
                (selection_architecture (selected_identity target))
                pol sched sym prog decoded slice_ids live tp pl disc Eir) as Halloc.
  pose proof (compile_tile_program_to_artifact_sound target pol tp pl a Eart)
    as [Hpol_name [_ [_ [Hprem [Hnki | Hmos]]]]].
  - destruct Hnki as [_ [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
    exists decoded, pol, tp, pl, disc, nk, gen, st_s.
    refine (conj eq_refl (conj eq_refl (conj Eir (conj Hpol_name (conj Hlnc (conj Hprem
      (conj Edead (conj (dead_intermediates_okb_sound _ _ Edead) (conj Halloc
      (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun (conj _ _))))))))))))))).
    + intros hw tst0 tst1 Hlaws Hneg_ok Hev.
      destruct (Hsem hw tst0 tst1 Hlaws Hneg_ok Hev) as [st_t [Hev_t Hag]].
      exists st_t. split; [exact Hev_t | split; [exact Hag|]].
      intros Hp nm Hnin r c. subst pol.
      destruct (compile_verified_tile_slice_ir_bounded_hbm_sound
                  (selection_architecture (selected_identity target))
                  sched sym prog decoded slice_ids live tp pl disc Eir)
        as [_ [_ [_ [_ [_ [_ [Hframe _]]]]]]].
      destruct Hag as [_ [_ [Hhbm _]]].
      rewrite Hhbm, (Hframe hw tst0 st_t Hev_t nm Hnin). reflexivity.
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
  destruct (dead_intermediates_okb (cta_discarded_bufs a) live) eqn:Edead; [|discriminate].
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
      (conj Edead (conj (dead_intermediates_okb_sound _ _ Edead) (conj Halloc
      (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun (conj _ _))))))))))))))).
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
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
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
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
    tile_contraction_bounded_post arch hw fn tp0 d iw cfg ctx renv0 final_mem tst0 tst1.
Proof.
  intros arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1
         Hcert Hpwt Hrel0 Hreg Hev_tp0 Hhbm_eq.
  destruct (lower_normalized_contraction_bounded_refines arch hw fn tp0 d iw cfg ctx fuel
              renv0 mem0 final_mem tst0 st_tile Hcert Hpwt Hrel0 Hreg Hev_tp0)
    as [caps [hbm_src [Hcaps [Hrel_src [Hoth [Hsrc_spec [Hbd_spec Hmma]]]]]]].
  exists st_tile, caps, hbm_src.
  refine (conj Hcaps (conj Hev_tp0 (conj Hhbm_eq (conj Hrel_src (conj _ (conj Hsrc_spec (conj Hbd_spec _))))))).
  - intros nm Hne; destruct (Hoth nm Hne) as [Ht Hs].
    split; [intros r c; rewrite (Hhbm_eq nm r c), Ht; reflexivity | exact Hs].
  - intros params_of_len Hinf Houtf Hlay Hconf Hguard.
    destruct (Hmma params_of_len Hinf Houtf Hlay Hconf Hguard) as [Hnative Hcomb].
    split.
    + intros i j Hi Hj; destruct (Hnative i j Hi Hj) as [ideal [u_tile Hrest]].
      exists ideal, u_tile; rewrite (Hhbm_eq _ i j); exact Hrest.
    + intros src_err Hsrc_b.
      destruct (Hcomb src_err Hsrc_b) as [Hpt Hbrel].
      split.
      * intros i j Hi Hj; rewrite (Hhbm_eq _ i j); exact (Hpt i j Hi Hj).
      * eapply hbm_mem_state_budget_rel_tile_frame; [|exact Hbrel].
        intros nm r c; symmetry; exact (Hhbm_eq nm r c).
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
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Htp_laws Hneg Hrel0 Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st_t [Hev_tp Hag]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw tst0 st_t Htp_laws Hev_tp)
      as [st_tile [Hev_tp0 Hhbm_o]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    eapply lift_contraction_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0|].
    intros nm r c; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; reflexivity.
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
    eapply lift_contraction_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0|].
    intros nm r c; destruct Heq as [_ [_ [Hhbm_m _]]]; rewrite Hhbm_m, Hhbm_o; reflexivity.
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
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 final_mem hbm_src
      (tp_hbm_decls tp0) (extract_param_bufs (decoded_function_parameters fn)) /\
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) ->
       (forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c) /\ hbm_src nm = tes_hbm tst0 nm) /\
    (forall r c, ((rrd_rows d <= r)%nat \/ (rrd_cols d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c =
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
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
    tile_row_reduce_bounded_post arch hw fn tp0 d iw cfg ctx renv0 final_mem tst0 tst1.
Proof.
  intros arch hw fn tp0 d iw cfg ctx fuel renv0 mem0 final_mem tst0 st_tile tst1
         Hcert Hpwt Hrel0 Hreg Hev_tp0 Hhbm_eq.
  destruct (lower_normalized_row_reduce_bounded_refines arch hw fn tp0 d iw cfg ctx fuel
              renv0 mem0 final_mem tst0 st_tile Hcert Hpwt Hrel0 Hreg Hev_tp0)
    as [caps [hbm_src [Hcaps [Hrel_src [Hoth [Hoob [Hsrc_spec [Hbd_spec [Htrn Htpu]]]]]]]]].
  exists st_tile, caps, hbm_src.
  refine (conj Hcaps (conj Hev_tp0 (conj Hhbm_eq (conj Hrel_src (conj _ (conj _ (conj Hsrc_spec (conj Hbd_spec
    (conj _ _))))))))).
  - intros nm Hne; destruct (Hoth nm Hne) as [Ht Hs].
    split; [intros r c; rewrite (Hhbm_eq nm r c), Ht; reflexivity | exact Hs].
  - intros r c Hout; rewrite (Hhbm_eq _ r c); exact (Hoob r c Hout).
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
        exists y_norm; rewrite (Hhbm_eq _ r c); split; assumption.
      * intros c Hc'; rewrite (Hhbm_eq _ r c); exact (Hout c Hc').
    + intros Hk Hce Hcr r Hr.
      destruct (Hsm Hk Hce Hcr r Hr) as [m_val [s_val [inv_val [sh_row [ex_row
        [Hm [Hsh [Hs [Hinv [Hinv_err Hout]]]]]]]]]].
      exists m_val, s_val, inv_val, sh_row, ex_row.
      refine (conj Hm (conj Hsh (conj Hs (conj Hinv (conj Hinv_err _))))).
      intros c Hc'; rewrite (Hhbm_eq _ r c); exact (Hout c Hc').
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
        exists y_norm; rewrite (Hhbm_eq _ r c); split; assumption.
      * intros c Hc'; rewrite (Hhbm_eq _ r c); exact (Hout c Hc').
    + intros Hk Hce Hcr r Hr.
      destruct (Hsm Hk Hce Hcr r Hr) as [m_val [s_val [inv_val [sh_row [ex_row
        [Hm [Hsh [Hs [Hinv [Hinv_err Hout]]]]]]]]]].
      exists m_val, s_val, inv_val, sh_row, ex_row.
      refine (conj Hm (conj Hsh (conj Hs (conj Hinv (conj Hinv_err _))))).
      intros c Hc'; rewrite (Hhbm_eq _ r c); exact (Hout c Hc').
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
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
    left. refine (conj Hbe (conj Hlnc _)).
    exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Htp_laws Hneg Hrel0 Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st_t [Hev_tp Hag]].
    destruct (run_tile_target_passes_sound sched TilePolicyBounded tp0 hw tst0 st_t Htp_laws Hev_tp)
      as [st_tile [Hev_tp0 Hhbm_o]].
    assert (Hdecls : tp_hbm_decls tp = tp_hbm_decls tp0) by reflexivity.
    rewrite Hdecls in Hrel0.
    eapply lift_row_reduce_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0|].
    intros nm r c; destruct Hag as [_ [_ [Hhbm_n _]]]; rewrite Hhbm_n, Hhbm_o; reflexivity.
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
    eapply lift_row_reduce_bounded_post; [exact Hcert | exact Hpwt | exact Hrel0 | exact Hreg | exact Hev_tp0|].
    intros nm r c; destruct Heq as [_ [_ [Hhbm_m _]]]; rewrite Hhbm_m, Hhbm_o; reflexivity.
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
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) /\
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
            (forall nm r c, tes_hbm tst1 nm r c = tes_hbm st_tile nm r c) ->
            tile_sdpa_bounded_post arch hw d tp_sdpa fn_qk tp_qk d_qk fn_sm tp_sm d_sm fn_pv tp_pv d_pv
              iw cfg ctx renv_qk mem_qk1 hbm_qk0 renv_sm mem_sm1 hbm_sm0 renv_pv mem_pv1 hbm_pv0 tst0 tst1).
  { intros hw tst0 st_tile tst1 Hq_al Hkt_al Hv_al Hev_t Hhbm_eq.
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
    exists st_tile, caps, hbm_qk1, hbm_sm1, hbm_pv1.
    refine (conj Hcaps (conj Hval (conj Hev_t (conj Hhbm_eq (conj Hrel_qk1 (conj Hrel_sm1
      (conj Hrel_pv1 (conj Hs_qk (conj Hs_sm (conj Hs_pv (conj Hs_w12 (conj Hs_w23
      (conj _ (conj Htspec (conj _ Halg))))))))))))))).
    - intros nm Hne r c; rewrite (Hhbm_eq nm r c), (Hoth nm Hne); reflexivity.
    - intros mma_params_of_len act_p_trn act_p_tpu x_den ideal_exp ideal_recip Hc q_off len_q Hq_in.
      destruct (Hconf mma_params_of_len act_p_trn act_p_tpu x_den ideal_exp ideal_recip Hc q_off len_q Hq_in)
        as [kv0 [len_kv0 [kv_rest [g_q [m0 [l0 [o0 [mf [lf [of_ [inv_l
           [Hkv_eq [Hgq [Hfirst [Hrest [Hrecip Hout]]]]]]]]]]]]]]]].
      exists kv0, len_kv0, kv_rest, g_q, m0, l0, o0, mf, lf, of_, inv_l.
      refine (conj Hkv_eq (conj Hgq (conj Hfirst (conj Hrest (conj Hrecip _))))).
      intros i c Hi Hc'; rewrite (Hhbm_eq _ (q_off + i)%nat c); exact (Hout i c Hi Hc'). }
  refine (conj Hpol (conj Hal_sound _)).
  destruct Hbe_or as [Hnki | Hmos].
  - destruct Hnki as [Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [Hports [Hpaths [Hrun Hsem]]]]]]]]]].
    left; refine (conj Hbe (conj Hlnc _)); exists nk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hports (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hnki_laws Hneg Hq_al Hkt_al Hv_al Hev_nki.
    destruct (Hsem hw tst0 tst1 Hnki_laws Hneg Hev_nki) as [st_t [Hev_t Hag]].
    eapply Hlift_sdpa; [exact Hq_al | exact Hkt_al | exact Hv_al | exact Hev_t|].
    intros nm r c; destruct Hag as [_ [_ [Hhbm_n _]]]; exact (Hhbm_n nm r c).
  - destruct Hmos as [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [Hgeom [Hpaths [Hrun Hsem]]]]]]]]]].
    right; refine (conj Hbe (conj Hlnc _)); exists mk, gen, st_s.
    refine (conj Hemit (conj Hgen (conj Hgeom (conj Hpaths (conj Hrun _))))).
    intros hw tst0 tst1 Hmos_laws Hq_al Hkt_al Hv_al Hev_mos.
    destruct (Hsem hw tst0 tst1 Hmos_laws Hev_mos) as [st_t [Hev_t Heq]].
    eapply Hlift_sdpa; [exact Hq_al | exact Hkt_al | exact Hv_al | exact Hev_t|].
    intros nm r c; destruct Heq as [_ [_ [Hhbm_m _]]]; exact (Hhbm_m nm r c).
Qed.
