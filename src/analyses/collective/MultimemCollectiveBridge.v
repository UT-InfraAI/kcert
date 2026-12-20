(** * Hopper/Blackwell NVSwitch [multimem] ([P_M3]) Collective Bridge Proof
      (Layer 1 — Kcert.Analyses, 0 TCB)

    Isolated Layer 1 bridge module linking NVSwitch SHARP [multimem.ld_reduce] /
    [multimem.st] collective specs ([mm_collective_spec], [ckir_multimem_p_m3_ok])
    to [Kcert.Spec.target.PtxMultimemPremise.multimem_nvls_conformance] ([P_M3])
    while keeping [CollectiveKernelIR.v] strictly free of hardware-premise imports.

    Provides (zero custom axioms, zero [Admitted]):
    1. Structured NVSwitch multicast collective spec [mm_collective_spec],
       dtype-to-[multimem_format] mapper [ckir_dtype_to_multimem_format], and
       decidable validator [ckir_multimem_p_m3_ok] checking world size ([2..8]),
       launch geometry, [CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1], pre- and
       post-reduction [.sys] barriers, supported SHARP reduction dtypes, and the
       exact binary16 [65504] + Higham rounding-headroom no-overflow bound.
    2. Hardware-premise-free protocol soundness theorem
       [ckir_multimem_p_m3_ok_implies_drf_protocol]: lowering any valid
       [mm_collective_spec] to [ckir_allreduce] yields [ckir_ok = true] and
       [protocol_semantic_ok].
    3. End-to-end [P_M3] discharge theorem [ckir_multimem_ok_discharges_p_m3]
       connecting [ckir_multimem_p_m3_ok] and per-element magnitude bounds to
       [PtxMultimemPremise.multimem_nvls_conformance], proving the exact
       [mm_reduction_envelope] bound, overflow-freedom ([<= mm_format_max_finite],
       including [<= 65504] for [CkF16]), and multicast broadcast agreement.
    4. Executable [vm_compute] negative & positive controls.

    Zero custom axioms. Zero [Admitted]. Strict Layer 1 ([Kcert.Analyses]). *)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith
                           QArith.QArith QArith.Qabs Bool.Bool Lia Lqa.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultimemPremise.
From Kcert.Analyses.collective Require Import
  CollectiveEmitterRefinement CollectiveKernelIR.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Structured NVSwitch [multimem] Collective Spec & Decidable Validator *)

Record mm_collective_spec : Type := mk_mm_collective_spec {
  mm_world_size : nat;
  mm_nelems : nat;
  mm_blocks : nat;
  mm_threads : nat;
  mm_dtype : ckir_dtype;
  mm_fp16_max_abs : Z;
  mm_multicast_supported : bool;
  mm_has_pre_sys_barrier : bool;
  mm_has_post_sys_barrier : bool
}.

Definition ckir_dtype_to_multimem_format (dt : ckir_dtype)
    : option multimem_format :=
  match dt with
  | CkF32  => Some MmF32
  | CkBF16 => Some MmBF16
  | CkF16  => Some MmF16
  | CkI32  => Some MmS32
  | _      => None
  end.

(** Exact integer no-overflow guard for [CkF16] NVSwitch SHARP reduction across
    [W] ranks with per-element bound [|x_r| <= fp16_max]:
    - [0 <= fp16_max]
    - [W * fp16_max <= 65504]
    - [2048 * (W * fp16_max) < (2048 - (W - 1)) * 65504 - 2048], leaving exact
      headroom for Higham factor [gamma(W - 1)] and FTZ term [(2 * W) / 16384]. *)
Definition ckir_multimem_f16_bound_ok (W : nat) (fp16_max : Z) : bool :=
  ((0 <=? fp16_max) &&
   (Z.of_nat W * fp16_max <=? 65504) &&
   (2048 * (Z.of_nat W * fp16_max) <?
    (2048 - Z.of_nat (W - 1)) * 65504 - 2048))%Z.

Definition ckir_multimem_dtype_ok (W : nat) (dt : ckir_dtype) (fp16_max : Z)
    : bool :=
  match ckir_dtype_to_multimem_format dt with
  | Some MmF16 => ckir_multimem_f16_bound_ok W fp16_max
  | Some _ => true
  | None => false
  end.

Definition ckir_multimem_p_m3_ok (sp : mm_collective_spec) : bool :=
  (2 <=? mm_world_size sp) &&
  (mm_world_size sp <=? 8) &&
  (1 <=? mm_blocks sp) &&
  (32 <=? mm_threads sp) &&
  (mm_threads sp <=? 1024) &&
  mm_multicast_supported sp &&
  mm_has_pre_sys_barrier sp &&
  mm_has_post_sys_barrier sp &&
  ckir_multimem_dtype_ok (mm_world_size sp) (mm_dtype sp) (mm_fp16_max_abs sp).

Lemma ckir_multimem_p_m3_ok_iff : forall sp,
  ckir_multimem_p_m3_ok sp = true <->
  2 <= mm_world_size sp /\
  mm_world_size sp <= 8 /\
  1 <= mm_blocks sp /\
  32 <= mm_threads sp /\
  mm_threads sp <= 1024 /\
  mm_multicast_supported sp = true /\
  mm_has_pre_sys_barrier sp = true /\
  mm_has_post_sys_barrier sp = true /\
  ckir_multimem_dtype_ok (mm_world_size sp) (mm_dtype sp) (mm_fp16_max_abs sp) = true.
Proof.
  intro sp. unfold ckir_multimem_p_m3_ok.
  rewrite !andb_true_iff, !Nat.leb_le.
  tauto.
Qed.

(** ** 2. Hardware-Premise-Free DRF-RA Protocol Lowering Soundness *)

Definition mm_spec_to_ckir (sp : mm_collective_spec) : ckir_program :=
  ckir_allreduce
    (mm_world_size sp)
    (mm_nelems sp)
    (mm_blocks sp)
    (mm_threads sp)
    (mm_dtype sp)
    CkSum
    (mm_fp16_max_abs sp).

(** Lowering any [ckir_multimem_p_m3_ok]-accepted spec to [ckir_allreduce]
    produces a fully certified [ckir_ok] program satisfying Layer 0
    [protocol_semantic_ok] with ZERO hardware premises. *)
Theorem ckir_multimem_p_m3_ok_implies_drf_protocol :
  forall sp,
    ckir_multimem_p_m3_ok sp = true ->
    let K := mm_spec_to_ckir sp in
    ckir_ok K = true /\
    protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K)).
Proof.
  intros [W N blocks threads dt fp16_max mc pre post] Hok K.
  apply ckir_multimem_p_m3_ok_iff in Hok
    as [HW_lo [HW_hi [HB [HT_lo [HT_hi [_ [_ [_ Hdt]]]]]]]].
  cbn [mm_world_size mm_nelems mm_blocks mm_threads mm_dtype mm_fp16_max_abs
       mm_multicast_supported mm_has_pre_sys_barrier mm_has_post_sys_barrier]
    in HW_lo, HW_hi, HB, HT_lo, HT_hi, Hdt.
  assert (Hck : ckir_ok K = true).
  { unfold K, mm_spec_to_ckir.
    cbn [mm_world_size mm_nelems mm_blocks mm_threads mm_dtype mm_fp16_max_abs].
    apply ckir_allreduce_ok_all_W; try lia.
    unfold ckir_fp16_bound_ok, ckir_fp16_max_finite_Z.
    cbn [ck_spec ckir_allreduce ck_dtype ck_reduce_op ck_kind
         ck_fp16_max_abs ck_world_size ckir_kind_is_reduction].
    destruct dt; try reflexivity.
    cbn [ckir_kind_is_reduction].
    cbn [ckir_multimem_dtype_ok ckir_dtype_to_multimem_format] in Hdt.
    unfold ckir_multimem_f16_bound_ok in Hdt.
    apply andb_true_iff in Hdt as [Hdt1 Hhigham].
    apply andb_true_iff in Hdt1 as [Hnonneg _].
    apply Z.leb_le in Hnonneg.
    apply Z.ltb_lt in Hhigham.
    apply andb_true_iff. split.
    - apply Z.leb_le. exact Hnonneg.
    - apply Z.ltb_lt. nia. }
  split; [exact Hck |].
  destruct (ckir_ok_implies_certified_drf_ra K Hck) as [Hsem _].
  exact Hsem.
Qed.

(** ** 3. Per-Element Bounds, Overflow Exclusion & End-to-End [P_M3] Discharge *)

(** Safe per-element magnitude bound per SHARP format:
    - [MmF16]: user-supplied [mm_fp16_max_abs] (guarded by [ckir_multimem_f16_bound_ok])
    - [MmBF16] / [MmF32]: [4e37] (leaves headroom below [~3.39e38] for [W <= 8])
    - [MmS32]: [2^28 - 1 = 268435455] (exact sum of [<= 8] elements [<= 2^31 - 1]) *)
Definition mm_elem_bound_Z (fmt : multimem_format) (fp16_max : Z) : Z :=
  match fmt with
  | MmF16  => fp16_max
  | MmBF16 => 40000000000000000000000000000000000000%Z
  | MmF32  => 40000000000000000000000000000000000000%Z
  | MmS32  => 268435455%Z
  end.

Definition mm_spec_to_nvls_contract
    (sp : mm_collective_spec) (fmt : multimem_format)
    (P_bound P_va P_align : Prop) : multimem_nvls_contract :=
  mk_multimem_nvls_contract
    (mm_world_size sp)
    (if mm_multicast_supported sp then 1 else 0)
    P_bound P_va P_align fmt.

Lemma mm_spec_to_nvls_contract_ok :
  forall sp fmt (P_bound P_va P_align : Prop),
    ckir_multimem_p_m3_ok sp = true ->
    P_bound -> P_va -> P_align ->
    multimem_nvls_contract_ok (mm_spec_to_nvls_contract sp fmt P_bound P_va P_align).
Proof.
  intros sp fmt P_bound P_va P_align Hok Hb Hv Ha.
  apply ckir_multimem_p_m3_ok_iff in Hok as [HW [_ [_ [_ [_ [Hmc _]]]]]].
  unfold multimem_nvls_contract_ok, mm_spec_to_nvls_contract; cbn.
  rewrite Hmc. repeat split; try assumption; lia.
Qed.

Lemma q_sum_abs_le_len_bound : forall (xs : list Q) (B : Q),
  (0 <= B)%Q ->
  Forall (fun x => (Qabs x <= B)%Q) xs ->
  (q_sum_abs xs <= (Z.of_nat (length xs) # 1) * B)%Q.
Proof.
  intros xs B HB. induction xs as [|x rest IH]; intro Hall; cbn [q_sum_abs length].
  - cbn [Z.of_nat]. lra.
  - inversion Hall as [|? ? Hx Hrest]; subst.
    specialize (IH Hrest).
    assert (Hsucc : (Z.of_nat (S (length rest)) # 1 == (1 # 1) + (Z.of_nat (length rest) # 1))%Q).
    { unfold Qeq; cbn [Qnum Qden Qplus Z.mul Pos.mul]. rewrite Nat2Z.inj_succ. lia. }
    assert (Hmul : ((Z.of_nat (S (length rest)) # 1) * B == B + (Z.of_nat (length rest) # 1) * B)%Q).
    { rewrite Hsucc. ring. }
    lra.
Qed.

Lemma multimem_format_guard_excludes_overflow : forall fmt W xs y,
  mm_format_no_overflow_guard fmt W xs ->
  (Qabs (y - q_sum xs) <= mm_reduction_envelope fmt W xs)%Q ->
  (Qabs y <= mm_format_max_finite fmt)%Q.
Proof.
  intros fmt W xs y Hguard Herr.
  destruct fmt; unfold mm_format_no_overflow_guard, mm_f16_no_overflow_guard in Hguard;
    destruct Hguard as [_ Hbound];
    assert (Hsplit : (y == q_sum xs + (y - q_sum xs))%Q) by ring;
    assert (Habs_eq : (Qabs y == Qabs (q_sum xs + (y - q_sum xs)))%Q)
      by (apply Qabs_wd; exact Hsplit);
    pose proof (Qabs_triangle (q_sum xs) (y - q_sum xs)) as Htri;
    pose proof (q_abs_sum_le_sum_abs xs) as Hsum;
    cbn [mm_format_max_finite] in *; lra.
Qed.

Local Lemma z_le_to_Q : forall a b : Z,
  (a <= b)%Z -> (a # 1 <= b # 1)%Q.
Proof.
  intros a b Hab. unfold Qle; cbn. lia.
Qed.

Local Lemma z_lt_to_Q : forall a b : Z,
  (a < b)%Z -> (a # 1 < b # 1)%Q.
Proof.
  intros a b Hab. unfold Qlt; cbn. lia.
Qed.

Local Lemma q_mul_Z_eq : forall a b : Z,
  ((a * b)%Z # 1 == (a # 1) * (b # 1))%Q.
Proof.
  intros a b. unfold Qeq; cbn. lia.
Qed.

Lemma mm_elem_bound_implies_no_overflow_guard : forall sp fmt xs,
  ckir_multimem_p_m3_ok sp = true ->
  ckir_dtype_to_multimem_format (mm_dtype sp) = Some fmt ->
  length xs = mm_world_size sp ->
  Forall (fun x => (Qabs x <= (mm_elem_bound_Z fmt (mm_fp16_max_abs sp) # 1))%Q) xs ->
  mm_format_no_overflow_guard fmt (mm_world_size sp) xs.
Proof.
  intros sp fmt xs Hok Hfmt Hlen Hxs.
  apply ckir_multimem_p_m3_ok_iff in Hok
    as [HW_lo [HW_hi [_ [_ [_ [_ [_ [_ Hdt]]]]]]]].
  pose proof (q_sum_abs_nonneg xs) as Hnn.
  remember (mm_world_size sp) as W eqn:EW.
  clear EW.
  assert (HWc : W = 2 \/ W = 3 \/ W = 4 \/ W = 5 \/ W = 6 \/ W = 7 \/ W = 8) by lia.
  destruct fmt.
  - (* MmF32 *)
    pose proof (q_sum_abs_le_len_bound xs (mm_elem_bound_Z MmF32 (mm_fp16_max_abs sp) # 1)
                  ltac:(unfold mm_elem_bound_Z, Qle; cbn; lia) Hxs) as Hsum.
    rewrite Hlen in Hsum.
    destruct HWc as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
      unfold mm_format_no_overflow_guard, mm_reduction_envelope,
             mm_format_max_finite, mm_elem_bound_Z in *;
      (split;
       [unfold Qlt, mm_unit_roundoff; vm_compute; reflexivity
       | set (g := mm_higham_gamma _ _); set (f := mm_ftz_bound _ _);
         vm_compute in (value of g), (value of f); subst g f; simpl in Hsum; lra]).
  - (* MmBF16 *)
    pose proof (q_sum_abs_le_len_bound xs (mm_elem_bound_Z MmBF16 (mm_fp16_max_abs sp) # 1)
                  ltac:(unfold mm_elem_bound_Z, Qle; cbn; lia) Hxs) as Hsum.
    rewrite Hlen in Hsum.
    destruct HWc as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
      unfold mm_format_no_overflow_guard, mm_reduction_envelope,
             mm_format_max_finite, mm_elem_bound_Z in *;
      (split;
       [unfold Qlt, mm_unit_roundoff; vm_compute; reflexivity
       | set (g := mm_higham_gamma _ _); set (f := mm_ftz_bound _ _);
         vm_compute in (value of g), (value of f); subst g f; simpl in Hsum; lra]).
  - (* MmF16 *)
    unfold ckir_multimem_dtype_ok in Hdt. rewrite Hfmt in Hdt.
    unfold ckir_multimem_f16_bound_ok in Hdt.
    apply andb_true_iff in Hdt as [Hdt1 Hhigham].
    apply andb_true_iff in Hdt1 as [Hnonneg _].
    apply Z.leb_le in Hnonneg.
    apply Z.ltb_lt in Hhigham.
    assert (HB0 : (0 <= mm_fp16_max_abs sp # 1)%Q) by (apply z_le_to_Q; exact Hnonneg).
    pose proof (q_sum_abs_le_len_bound xs (mm_elem_bound_Z MmF16 (mm_fp16_max_abs sp) # 1)
                  HB0 Hxs) as Hsum.
    rewrite Hlen in Hsum.
    destruct HWc as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
      apply z_lt_to_Q in Hhigham;
      rewrite !q_mul_Z_eq in Hhigham;
      unfold mm_format_no_overflow_guard, mm_f16_no_overflow_guard,
             mm_reduction_envelope, mm_f16_max_finite, mm_elem_bound_Z in *;
      (split;
       [unfold Qlt, mm_unit_roundoff; vm_compute; reflexivity
       | set (g := mm_higham_gamma _ _); set (f := mm_ftz_bound _ _);
         vm_compute in (value of g), (value of f); subst g f;
         simpl in Hsum, Hhigham; lra]).
  - (* MmS32 *)
    pose proof (q_sum_abs_le_len_bound xs (mm_elem_bound_Z MmS32 (mm_fp16_max_abs sp) # 1)
                  ltac:(unfold mm_elem_bound_Z, Qle; cbn; lia) Hxs) as Hsum.
    rewrite Hlen in Hsum.
    destruct HWc as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
      unfold mm_format_no_overflow_guard, mm_reduction_envelope,
             mm_format_max_finite, mm_elem_bound_Z in *;
      (split;
       [unfold Qlt, mm_unit_roundoff; vm_compute; reflexivity
       | set (g := mm_higham_gamma _ _); set (f := mm_ftz_bound _ _);
         vm_compute in (value of g), (value of f); subst g f; simpl in Hsum; lra]).
Qed.

(** End-to-End [P_M3] Discharge Theorem:
    Assuming [PtxMultimemPremise.multimem_nvls_conformance] ([P_M3]), multicast
    handle/VA/alignment runtime binding, and per-element magnitude bounds
    ([|x_r| <= fp16_max] for [CkF16], or finite format bounds for [CkF32]/
    [CkBF16]/[CkI32]), any spec accepted by [ckir_multimem_p_m3_ok sp = true]
    discharges [P_M3] to guarantee:
    1. [multimem.ld_reduce] satisfies the exact [mm_reduction_envelope fmt W xs];
    2. the reduction output [y] cannot overflow ([Qabs y <= mm_format_max_finite fmt],
       i.e. [<= 65504] for [CkF16]); and
    3. [multimem.st] broadcasts [y] identically to every rank [g < W]. *)
Theorem ckir_multimem_ok_discharges_p_m3 :
  forall sp fmt hw_ld_reduce hw_mc_store
    (P_bound P_va P_align : Prop) (xs : list Q) (y : Q) (obs : nat -> Q),
    ckir_multimem_p_m3_ok sp = true ->
    ckir_dtype_to_multimem_format (mm_dtype sp) = Some fmt ->
    multimem_nvls_conformance hw_ld_reduce hw_mc_store ->
    P_bound -> P_va -> P_align ->
    length xs = mm_world_size sp ->
    Forall (fun x => (Qabs x <= (mm_elem_bound_Z fmt (mm_fp16_max_abs sp) # 1))%Q) xs ->
    let C := mm_spec_to_nvls_contract sp fmt P_bound P_va P_align in
    hw_ld_reduce C xs y ->
    hw_mc_store C y obs ->
    (Qabs (y - q_sum xs) <= mm_reduction_envelope fmt (mm_world_size sp) xs)%Q /\
    (Qabs y <= mm_format_max_finite fmt)%Q /\
    (forall g, g < mm_world_size sp -> (obs g == y)%Q).
Proof.
  intros sp fmt hw_ld_reduce hw_mc_store P_bound P_va P_align xs y obs
         Hok Hfmt [Hred Hst] Hb Hv Ha Hlen Hxs C Hld Hmc.
  assert (Hc : multimem_nvls_contract_ok C)
    by (apply mm_spec_to_nvls_contract_ok; assumption).
  assert (Hguard : mm_format_no_overflow_guard fmt (mm_world_size sp) xs)
    by (eapply mm_elem_bound_implies_no_overflow_guard; eassumption).
  assert (Herr : (Qabs (y - q_sum xs) <= mm_reduction_envelope fmt (mm_world_size sp) xs)%Q).
  { apply (Hred C xs y Hc Hlen Hguard Hld). }
  repeat split.
  - exact Herr.
  - exact (multimem_format_guard_excludes_overflow fmt (mm_world_size sp) xs y Hguard Herr).
  - intros g Hg.
    apply (Hst C y obs Hc Hmc g Hg).
Qed.

(** ** 4. Executable Negative & Positive Controls ([vm_compute]) *)

Theorem mm_neg_multicast_unsupported_rejected :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkBF16 0%Z false true true) = false.
Proof. vm_compute; reflexivity. Qed.

Theorem mm_neg_missing_pre_barrier_rejected :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkBF16 0%Z true false true) = false.
Proof. vm_compute; reflexivity. Qed.

Theorem mm_neg_missing_post_barrier_rejected :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkBF16 0%Z true true false) = false.
Proof. vm_compute; reflexivity. Qed.

Theorem mm_neg_fp16_overflow_rejected :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkF16 8188%Z true true true) = false.
Proof. vm_compute; reflexivity. Qed.

Theorem mm_pos_hopper_bf16_accepted :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkBF16 0%Z true true true) = true.
Proof. vm_compute; reflexivity. Qed.

Theorem mm_pos_hopper_fp16_safe_accepted :
  ckir_multimem_p_m3_ok
    (mk_mm_collective_spec 8 4096 16 256 CkF16 8000%Z true true true) = true.
Proof. vm_compute; reflexivity. Qed.
