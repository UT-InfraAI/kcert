(** * Derived theory for PTX packed [f16x2] / [bf16x2] SIMD ALU (sm_80 & sm_90a)

    Proves derived algebraic and refinement properties of
    [Kcert.Spec.target.PtxPackedFp16Alu]:
    - Exact [u32 <-> (lo16, hi16)] pack/unpack round-trip and injectivity laws;
    - Exact [sm_80] vs [sm_90a] instruction gating (showing [add/sub/mul/tanh.bf16x2]
      require [sm_90a] while [f16x2] ops and [fma/max/min.bf16x2] hold on both);
    - Exact lane equivalence and zero cross-lane interference
      ([packed_fp16_alu_lane_equiv], [packed_fp16_alu_lane_independence]);
    - Single-step and multi-element SIMD stream refinement of one packed op
      against two independent scalar [f16]/[bf16] operations
      ([packed_fp16_alu_two_scalar_refines]);
    - Non-vacuity satisfiability witness ([packed_fp16_alu_conformance_satisfiable])
      and lane-swap counterexample ([packed_lane_swap_violates_conformance]). *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import PtxPackedFp16Alu.
Import ListNotations.
Open Scope Z_scope.

(** ** Pack / unpack validity and inverse laws *)

Lemma packed_fp16_unpack_lo_valid : forall w,
  packed_u16_valid (unpack_fp16_lo w).
Proof.
  intros w. unfold packed_u16_valid, unpack_fp16_lo, packed_u16_mod.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma packed_fp16_unpack_hi_valid : forall w,
  packed_u16_valid (unpack_fp16_hi w).
Proof.
  intros w. unfold packed_u16_valid, unpack_fp16_hi, packed_u16_mod.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma packed_fp16_unpack_lane_valid : forall w lane,
  packed_u16_valid (unpack_fp16_lane w lane).
Proof.
  intros w lane. unfold unpack_fp16_lane.
  destruct (Nat.eqb lane 0); [apply packed_fp16_unpack_lo_valid | apply packed_fp16_unpack_hi_valid].
Qed.

Lemma packed_fp16_pack_valid : forall lo hi,
  packed_u32_valid (pack_fp16x2 lo hi).
Proof.
  intros lo hi. unfold packed_u32_valid, pack_fp16x2, packed_u32_mod, packed_u16_mod.
  pose proof (Z.mod_pos_bound lo 65536 ltac:(lia)).
  pose proof (Z.mod_pos_bound hi 65536 ltac:(lia)).
  lia.
Qed.

Theorem packed_fp16_pack_unpack_mod : forall w,
  pack_fp16x2 (unpack_fp16_lo w) (unpack_fp16_hi w) = w mod packed_u32_mod.
Proof.
  intros w.
  unfold pack_fp16x2, unpack_fp16_lo, unpack_fp16_hi, packed_u16_mod, packed_u32_mod.
  rewrite !Z.mod_mod by lia.
  pose proof (Z.div_mod w 65536 ltac:(lia)) as H1.
  pose proof (Z.div_mod (w / 65536) 65536 ltac:(lia)) as H2.
  pose proof (Z.mod_pos_bound w 65536 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound (w / 65536) 65536 ltac:(lia)) as B2.
  assert (Ew : w = (w mod 65536 + 65536 * ((w / 65536) mod 65536)) +
                   ((w / 65536) / 65536) * 4294967296) by lia.
  rewrite Ew at 3.
  rewrite Z.mod_add by lia.
  symmetry. apply Z.mod_small. lia.
Qed.

Theorem packed_fp16_pack_unpack_inv : forall w,
  packed_u32_valid w ->
  pack_fp16x2 (unpack_fp16_lo w) (unpack_fp16_hi w) = w.
Proof.
  intros w Hw. rewrite packed_fp16_pack_unpack_mod.
  apply Z.mod_small. exact Hw.
Qed.

Theorem packed_fp16_unpack_lo_pack : forall lo hi,
  unpack_fp16_lo (pack_fp16x2 lo hi) = lo mod packed_u16_mod.
Proof.
  intros lo hi. unfold unpack_fp16_lo, pack_fp16x2, packed_u16_mod.
  rewrite Z.mul_comm, Z.mod_add by lia.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Theorem packed_fp16_unpack_hi_pack : forall lo hi,
  unpack_fp16_hi (pack_fp16x2 lo hi) = hi mod packed_u16_mod.
Proof.
  intros lo hi. unfold unpack_fp16_hi, pack_fp16x2, packed_u16_mod.
  pose proof (Z.mod_pos_bound lo 65536 ltac:(lia)).
  rewrite Z.mul_comm, Z.div_add by lia.
  rewrite Z.div_small by lia.
  rewrite Z.add_0_l, Z.mod_mod by lia. reflexivity.
Qed.

Corollary packed_fp16_unpack_pack_inv : forall lo hi,
  packed_u16_valid lo -> packed_u16_valid hi ->
  unpack_fp16_lo (pack_fp16x2 lo hi) = lo /\
  unpack_fp16_hi (pack_fp16x2 lo hi) = hi.
Proof.
  intros lo hi Hlo Hhi.
  rewrite packed_fp16_unpack_lo_pack, packed_fp16_unpack_hi_pack.
  split; apply Z.mod_small; assumption.
Qed.

Theorem packed_fp16_pack_injective : forall lo1 hi1 lo2 hi2,
  packed_u16_valid lo1 -> packed_u16_valid hi1 ->
  packed_u16_valid lo2 -> packed_u16_valid hi2 ->
  pack_fp16x2 lo1 hi1 = pack_fp16x2 lo2 hi2 ->
  lo1 = lo2 /\ hi1 = hi2.
Proof.
  intros lo1 hi1 lo2 hi2 Hlo1 Hhi1 Hlo2 Hhi2 Heq.
  destruct (packed_fp16_unpack_pack_inv lo1 hi1 Hlo1 Hhi1) as [Elo1 Ehi1].
  destruct (packed_fp16_unpack_pack_inv lo2 hi2 Hlo2 Hhi2) as [Elo2 Ehi2].
  split; [rewrite <- Elo1, <- Elo2 | rewrite <- Ehi1, <- Ehi2]; rewrite Heq; reflexivity.
Qed.

(** ** Architecture capability gating ([sm_80] vs [sm_90a]) *)

Theorem packed_f16_all_ops_sm80_sm90a : forall op,
  ptx_packed_fp16_arch_okb "sm_80"%string PackedF16 op = true /\
  ptx_packed_fp16_arch_okb "sm_90a"%string PackedF16 op = true.
Proof.
  destruct op; split; reflexivity.
Qed.

Theorem packed_bf16_fma_minmax_sm80_sm90a : forall op,
  In op [PackedFma; PackedMax; PackedMin] ->
  ptx_packed_fp16_arch_okb "sm_80"%string PackedBF16 op = true /\
  ptx_packed_fp16_arch_okb "sm_90a"%string PackedBF16 op = true.
Proof.
  intros op Hin.
  repeat (destruct Hin as [<-|Hin]; [split; reflexivity|]); contradiction.
Qed.

Theorem packed_bf16_add_requires_sm90a : forall op,
  In op [PackedAdd; PackedSub; PackedMul; PackedTanhApprox] ->
  ptx_packed_fp16_arch_okb "sm_80"%string PackedBF16 op = false /\
  ptx_packed_fp16_arch_okb "sm_90a"%string PackedBF16 op = true.
Proof.
  intros op Hin.
  repeat (destruct Hin as [<-|Hin]; [split; reflexivity|]); contradiction.
Qed.

Theorem packed_fp16_unknown_arch_rejected : forall arch fmt op,
  arch <> "sm_80"%string -> arch <> "sm_90a"%string ->
  ptx_packed_fp16_arch_okb arch fmt op = false.
Proof.
  intros arch fmt op H80 H90.
  unfold ptx_packed_fp16_arch_okb.
  destruct (String.eqb_spec arch "sm_90a"%string); [contradiction|].
  destruct (String.eqb_spec arch "sm_80"%string); [contradiction|].
  reflexivity.
Qed.

(** ** Deterministic scalar model, lane equivalence, and zero cross-lane interference *)

Definition deterministic_scalar_device (f : scalar_fp16_call -> Z) : scalar_fp16_device :=
  fun sc res => res = f sc mod packed_u16_mod.

Theorem packed_fp16_alu_lane_equiv : forall arch (f : scalar_fp16_call -> Z) packed_dev call out,
  packed_fp16_alu_conformance arch (deterministic_scalar_device f) packed_dev ->
  ptx_packed_fp16_arch_okb arch (pf_fmt call) (pf_op call) = true ->
  packed_dev call out ->
  unpack_fp16_lane out 0%nat = f (packed_call_lane call 0%nat) mod packed_u16_mod /\
  unpack_fp16_lane out 1%nat = f (packed_call_lane call 1%nat) mod packed_u16_mod /\
  out = pack_fp16x2 (f (packed_call_lane call 0%nat)) (f (packed_call_lane call 1%nat)).
Proof.
  intros arch f packed_dev call out Hconf Hok Hrun.
  destruct (Hconf call out Hok Hrun) as [Hval [Hlo Hhi]].
  unfold deterministic_scalar_device in Hlo, Hhi.
  unfold unpack_fp16_lane; cbn [Nat.eqb].
  repeat split; [exact Hlo | exact Hhi |].
  rewrite <- (packed_fp16_pack_unpack_inv out Hval).
  rewrite Hlo, Hhi.
  unfold pack_fp16x2, packed_u16_mod. rewrite !Z.mod_mod by lia. reflexivity.
Qed.

Theorem packed_fp16_alu_lane_independence :
  forall arch (f : scalar_fp16_call -> Z) packed_dev fmt op a_lo b_lo c_lo
         a_hi1 b_hi1 c_hi1 a_hi2 b_hi2 c_hi2 out1 out2,
    packed_fp16_alu_conformance arch (deterministic_scalar_device f) packed_dev ->
    ptx_packed_fp16_arch_okb arch fmt op = true ->
    packed_dev (mk_packed_fp16_call fmt op
                  (pack_fp16x2 a_lo a_hi1) (pack_fp16x2 b_lo b_hi1) (pack_fp16x2 c_lo c_hi1)) out1 ->
    packed_dev (mk_packed_fp16_call fmt op
                  (pack_fp16x2 a_lo a_hi2) (pack_fp16x2 b_lo b_hi2) (pack_fp16x2 c_lo c_hi2)) out2 ->
    unpack_fp16_lo out1 = unpack_fp16_lo out2.
Proof.
  intros arch f packed_dev fmt op a_lo b_lo c_lo
         a_hi1 b_hi1 c_hi1 a_hi2 b_hi2 c_hi2 out1 out2 Hconf Hok H1 H2.
  pose proof (packed_fp16_alu_lane_equiv arch f packed_dev
    (mk_packed_fp16_call fmt op (pack_fp16x2 a_lo a_hi1) (pack_fp16x2 b_lo b_hi1) (pack_fp16x2 c_lo c_hi1))
    out1 Hconf Hok H1) as [E1 _].
  pose proof (packed_fp16_alu_lane_equiv arch f packed_dev
    (mk_packed_fp16_call fmt op (pack_fp16x2 a_lo a_hi2) (pack_fp16x2 b_lo b_hi2) (pack_fp16x2 c_lo c_hi2))
    out2 Hconf Hok H2) as [E2 _].
  unfold unpack_fp16_lane, packed_call_lane in E1, E2; cbn in E1, E2.
  rewrite !packed_fp16_unpack_lo_pack in E1, E2.
  rewrite E1, E2. reflexivity.
Qed.

Theorem packed_fp16_alu_hi_lane_independence :
  forall arch (f : scalar_fp16_call -> Z) packed_dev fmt op a_hi b_hi c_hi
         a_lo1 b_lo1 c_lo1 a_lo2 b_lo2 c_lo2 out1 out2,
    packed_fp16_alu_conformance arch (deterministic_scalar_device f) packed_dev ->
    ptx_packed_fp16_arch_okb arch fmt op = true ->
    packed_dev (mk_packed_fp16_call fmt op
                  (pack_fp16x2 a_lo1 a_hi) (pack_fp16x2 b_lo1 b_hi) (pack_fp16x2 c_lo1 c_hi)) out1 ->
    packed_dev (mk_packed_fp16_call fmt op
                  (pack_fp16x2 a_lo2 a_hi) (pack_fp16x2 b_lo2 b_hi) (pack_fp16x2 c_lo2 c_hi)) out2 ->
    unpack_fp16_hi out1 = unpack_fp16_hi out2.
Proof.
  intros arch f packed_dev fmt op a_hi b_hi c_hi
         a_lo1 b_lo1 c_lo1 a_lo2 b_lo2 c_lo2 out1 out2 Hconf Hok H1 H2.
  pose proof (packed_fp16_alu_lane_equiv arch f packed_dev
    (mk_packed_fp16_call fmt op (pack_fp16x2 a_lo1 a_hi) (pack_fp16x2 b_lo1 b_hi) (pack_fp16x2 c_lo1 c_hi))
    out1 Hconf Hok H1) as [_ [E1 _]].
  pose proof (packed_fp16_alu_lane_equiv arch f packed_dev
    (mk_packed_fp16_call fmt op (pack_fp16x2 a_lo2 a_hi) (pack_fp16x2 b_lo2 b_hi) (pack_fp16x2 c_lo2 c_hi))
    out2 Hconf Hok H2) as [_ [E2 _]].
  unfold unpack_fp16_lane, packed_call_lane in E1, E2; cbn in E1, E2.
  rewrite !packed_fp16_unpack_hi_pack in E1, E2.
  rewrite E1, E2. reflexivity.
Qed.

(** ** Exact equivalence of one packed op to two independent scalar ops *)

Theorem packed_fp16_alu_two_scalar_refines :
  forall arch scalar_dev packed_dev fmt op a_lo a_hi b_lo b_hi c_lo c_hi out,
    packed_fp16_alu_conformance arch scalar_dev packed_dev ->
    ptx_packed_fp16_arch_okb arch fmt op = true ->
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
  intros arch scalar_dev packed_dev fmt op a_lo a_hi b_lo b_hi c_lo c_hi out
    Hconf Hok Halo Hahi Hblo Hbhi Hclo Hchi Hrun.
  pose proof (Hconf (mk_packed_fp16_call fmt op
                      (pack_fp16x2 a_lo a_hi) (pack_fp16x2 b_lo b_hi) (pack_fp16x2 c_lo c_hi))
                out Hok Hrun) as [Hval [Hlo Hhi]].
  unfold packed_call_lane, unpack_fp16_lane in Hlo, Hhi; cbn in Hlo, Hhi.
  destruct (packed_fp16_unpack_pack_inv a_lo a_hi Halo Hahi) as [Ealo Eahi].
  destruct (packed_fp16_unpack_pack_inv b_lo b_hi Hblo Hbhi) as [Eblo Ebhi].
  destruct (packed_fp16_unpack_pack_inv c_lo c_hi Hclo Hchi) as [Eclo Echi].
  rewrite Ealo, Eblo, Eclo in Hlo.
  rewrite Eahi, Ebhi, Echi in Hhi.
  exists (unpack_fp16_lo out), (unpack_fp16_hi out).
  split; [apply packed_fp16_unpack_lo_valid|].
  split; [apply packed_fp16_unpack_hi_valid|].
  split; [symmetry; apply packed_fp16_pack_unpack_inv; exact Hval|].
  split; [exact Hlo | exact Hhi].
Qed.

Corollary a100_packed_fp16_alu_two_scalar_refines :
  forall scalar_dev packed_dev fmt op a_lo a_hi b_lo b_hi c_lo c_hi out,
    a100_packed_fp16_alu_conformance scalar_dev packed_dev ->
    ptx_packed_fp16_arch_okb "sm_80"%string fmt op = true ->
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
  intros; eapply packed_fp16_alu_two_scalar_refines; eassumption.
Qed.

Corollary h100_packed_fp16_alu_two_scalar_refines :
  forall scalar_dev packed_dev fmt op a_lo a_hi b_lo b_hi c_lo c_hi out,
    h100_packed_fp16_alu_conformance scalar_dev packed_dev ->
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
  intros. eapply packed_fp16_alu_two_scalar_refines; [eassumption | reflexivity | eauto..].
Qed.

(** ** Multi-element packed SIMD stream refinement *)

Inductive packed_stream_exec (packed_dev : packed_fp16_device)
    : list packed_fp16_call -> list Z -> Prop :=
| PseNil : packed_stream_exec packed_dev [] []
| PseCons : forall c cs out outs,
    packed_dev c out ->
    packed_stream_exec packed_dev cs outs ->
    packed_stream_exec packed_dev (c :: cs) (out :: outs).

Inductive scalar_stream_exec (scalar_dev : scalar_fp16_device)
    : list scalar_fp16_call -> list Z -> Prop :=
| SseNil : scalar_stream_exec scalar_dev [] []
| SseCons : forall c cs out outs,
    scalar_dev c out ->
    scalar_stream_exec scalar_dev cs outs ->
    scalar_stream_exec scalar_dev (c :: cs) (out :: outs).

Theorem packed_fp16_stream_refines_two_scalar_streams :
  forall arch scalar_dev packed_dev calls outs,
    packed_fp16_alu_conformance arch scalar_dev packed_dev ->
    Forall (fun c => ptx_packed_fp16_arch_okb arch (pf_fmt c) (pf_op c) = true) calls ->
    packed_stream_exec packed_dev calls outs ->
    scalar_stream_exec scalar_dev (map (fun c => packed_call_lane c 0%nat) calls) (map unpack_fp16_lo outs) /\
    scalar_stream_exec scalar_dev (map (fun c => packed_call_lane c 1%nat) calls) (map unpack_fp16_hi outs) /\
    outs = map (fun p => pack_fp16x2 (fst p) (snd p))
               (combine (map unpack_fp16_lo outs) (map unpack_fp16_hi outs)).
Proof.
  intros arch scalar_dev packed_dev calls outs Hconf Hadm Hexec.
  induction Hexec as [|c cs out outs Hc Hcs IH].
  - repeat split; constructor.
  - inversion Hadm as [|? ? Hok Hrest]; subst.
    destruct (Hconf c out Hok Hc) as [Hval [Hlo Hhi]].
    destruct (IH Hrest) as [Ilo [Ihi Ieq]].
    repeat split.
    + cbn. constructor; [exact Hlo | exact Ilo].
    + cbn. constructor; [exact Hhi | exact Ihi].
    + cbn. f_equal; [symmetry; apply packed_fp16_pack_unpack_inv; exact Hval | exact Ieq].
Qed.

(** ** Non-vacuity satisfiability witness and lane-swap negative control *)

Definition ref_packed_device_from_scalar (f : scalar_fp16_call -> Z) : packed_fp16_device :=
  fun call out =>
    out = pack_fp16x2 (f (packed_call_lane call 0%nat)) (f (packed_call_lane call 1%nat)).

Theorem packed_fp16_alu_conformance_satisfiable :
  exists scalar_dev packed_dev,
    a100_packed_fp16_alu_conformance scalar_dev packed_dev /\
    h100_packed_fp16_alu_conformance scalar_dev packed_dev /\
    (forall call, exists out, packed_dev call out).
Proof.
  set (f := fun sc => (sf_a sc + sf_b sc + sf_c sc) mod packed_u16_mod).
  exists (deterministic_scalar_device f), (ref_packed_device_from_scalar f).
  assert (Hgen : forall arch,
    packed_fp16_alu_conformance arch (deterministic_scalar_device f) (ref_packed_device_from_scalar f)).
  { intros arch call out _ ->.
    split; [apply packed_fp16_pack_valid|].
    split; [unfold deterministic_scalar_device; apply packed_fp16_unpack_lo_pack
           |unfold deterministic_scalar_device; apply packed_fp16_unpack_hi_pack]. }
  split; [apply Hgen|].
  split; [apply Hgen|].
  intros call. eexists. reflexivity.
Qed.

(** Negative control: swapping the two 16-bit output lanes violates conformance. *)
Theorem packed_lane_swap_violates_conformance :
  let f := fun sc => sf_a sc mod packed_u16_mod in
  let swapped_dev : packed_fp16_device :=
    fun call out =>
      out = pack_fp16x2 (f (packed_call_lane call 1%nat)) (f (packed_call_lane call 0%nat)) in
  ~ a100_packed_fp16_alu_conformance (deterministic_scalar_device f) swapped_dev.
Proof.
  intros f swapped_dev Hconf.
  set (c := mk_packed_fp16_call PackedF16 PackedAdd (pack_fp16x2 1 2) 0 0).
  specialize (Hconf c (pack_fp16x2 (f (packed_call_lane c 1%nat)) (f (packed_call_lane c 0%nat)))
                eq_refl eq_refl) as [_ [Hlo _]].
  unfold deterministic_scalar_device, f, c in Hlo.
  vm_compute in Hlo. discriminate.
Qed.
