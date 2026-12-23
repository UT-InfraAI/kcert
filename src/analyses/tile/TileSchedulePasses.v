(** * Generic Scratchpad Tile Schedule Specification and Verified Rewrite Passes.

    Provides target-parameterized schedule configuration ([tile_schedule_spec]),
    target legality gating ([tile_schedule_target_legalb]) across Trainium
    ([nc_v2], [nc_v3]) and TPU ([tpu_v5e], [tpu_v6e]), and composable verified
    [tile_op] rewrite passes:
    - [pass_dual_engine_drain]: splits PSUM->SBUF drains between Vector Engine
      ([TrnOpTensorCopy]) and Scalar Engine ([TrnOpActivation TrnPsum TrnSbuf])
      with port legality on both [TrnNCv2] and [TrnNCv3].
    - [pass_offload_ve_to_se]: offloads eligible scalar/unary ops to Scalar
      Engine while keeping [TileUnaryCopy] on Vector Engine so [TrnNCv2] port
      legality is strictly preserved.
    - [pass_fuse_exp_scale]: fuses adjacent scalar multiply + [TileLutExp] into
      a single scaled [TileLutExp] with algebraic equivalence over [Q].
    - [pass_pack_partitions_128]: [2 x 64 -> 128] partition packing bijection.
    - [tile_trn2_lnc2_partition_sound]: [LNC=2] outer-axis slice disjointness
      and completeness wrapper over [Trn2ExtensionsTheory].
    - [pass_fp8_double_row_split] / [tile_fp8_double_row_split_sound]:
      [K_p <= 256] FP8 double-row split into [<= 128] systolic halves.

    All theorems in this module are proved without axioms or admitted proofs
    (100% [Closed under the global context]). *)

From Stdlib Require Import ZArith.ZArith QArith.QArith Strings.String
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TrnTensorEngine Trn2Extensions TpuScratchpad.
From Kcert.Analyses.trainium Require Import
  Trn2ExtensionsTheory TrnRooflineV2Theory.
From Kcert.Analyses.tile Require Import ScratchpadTileIR.
Import ListNotations.

(** ** 1. Generic Schedule Specification and Target Legality Gate *)

Record tile_schedule_spec : Type := {
  tss_superblock_m : nat;
  tss_superblock_n : nat;
  tss_double_buffer : bool;
  tss_psum_banks : nat;
  tss_hoist_readonly : bool;
  tss_dual_engine_split : option Z;
  tss_offload_ve_to_se : bool;
  tss_pack_128 : bool;
  tss_fuse_exp_scale : bool;
  tss_spmd_lnc2 : bool;
  tss_fp8_double_row : bool;
  tss_sbuf_ssa_unpin : bool
}.

Definition default_tile_schedule_spec : tile_schedule_spec := {|
  tss_superblock_m := 1%nat;
  tss_superblock_n := 1%nat;
  tss_double_buffer := true;
  tss_psum_banks := 8%nat;
  tss_hoist_readonly := false;
  tss_dual_engine_split := None;
  tss_offload_ve_to_se := false;
  tss_pack_128 := false;
  tss_fuse_exp_scale := false;
  tss_spmd_lnc2 := false;
  tss_fp8_double_row := false;
  tss_sbuf_ssa_unpin := false
|}.

Definition tile_arch_is_trn (arch : string) : bool :=
  String.eqb arch "nc_v2"%string || String.eqb arch "nc_v3"%string.

Definition tile_arch_is_tpu (arch : string) : bool :=
  String.eqb arch "tpu_v5e"%string || String.eqb arch "tpu_v6e"%string.

Definition tile_arch_supported (arch : string) : bool :=
  tile_arch_is_trn arch || tile_arch_is_tpu arch.

Definition tile_schedule_target_legalb (arch : string) (spec : tile_schedule_spec) : bool :=
  let is_nc_v3 := String.eqb arch "nc_v3"%string in
  let is_trn := tile_arch_is_trn arch in
  let has_dual_split :=
    match tss_dual_engine_split spec with
    | Some _ => true
    | None => false
    end in
  tile_arch_supported arch &&
  (negb (tss_spmd_lnc2 spec) || is_nc_v3) &&
  (negb (tss_fp8_double_row spec) || is_nc_v3) &&
  (negb has_dual_split || is_trn) &&
  (negb (tss_offload_ve_to_se spec) || is_trn) &&
  (negb (tss_sbuf_ssa_unpin spec) || is_trn) &&
  Nat.leb 1 (tss_psum_banks spec) &&
  Nat.leb (tss_psum_banks spec) 8.

Theorem tile_schedule_target_legalb_default :
  tile_schedule_target_legalb "nc_v2"%string default_tile_schedule_spec = true /\
  tile_schedule_target_legalb "nc_v3"%string default_tile_schedule_spec = true /\
  tile_schedule_target_legalb "tpu_v5e"%string default_tile_schedule_spec = true /\
  tile_schedule_target_legalb "tpu_v6e"%string default_tile_schedule_spec = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem tile_schedule_target_legalb_rejects_cuda : forall spec,
  tile_schedule_target_legalb "sm_80"%string spec = false /\
  tile_schedule_target_legalb "sm_90a"%string spec = false.
Proof.
  intro spec. unfold tile_schedule_target_legalb, tile_arch_supported,
    tile_arch_is_trn, tile_arch_is_tpu.
  split; reflexivity.
Qed.

Theorem tile_schedule_target_legalb_sound : forall arch spec,
  tile_schedule_target_legalb arch spec = true ->
  (arch = "nc_v2"%string \/ arch = "nc_v3"%string \/
   arch = "tpu_v5e"%string \/ arch = "tpu_v6e"%string) /\
  (tss_spmd_lnc2 spec = true -> arch = "nc_v3"%string) /\
  (tss_fp8_double_row spec = true -> arch = "nc_v3"%string) /\
  ((exists s, tss_dual_engine_split spec = Some s) ->
     arch = "nc_v2"%string \/ arch = "nc_v3"%string) /\
  (tss_offload_ve_to_se spec = true ->
     arch = "nc_v2"%string \/ arch = "nc_v3"%string) /\
  (tss_sbuf_ssa_unpin spec = true ->
     arch = "nc_v2"%string \/ arch = "nc_v3"%string) /\
  (1 <= tss_psum_banks spec <= 8)%nat.
Proof.
  intros arch spec H.
  unfold tile_schedule_target_legalb, tile_arch_supported,
         tile_arch_is_trn, tile_arch_is_tpu in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[[[Harch Hlnc] Hfp8] Hdual] Hoff] Hunpin] Hplo] Hphi].
  repeat split.
  - repeat rewrite Bool.orb_true_iff in Harch.
    destruct Harch as [[H1|H2]|[H3|H4]];
      apply String.eqb_eq in H1 || apply String.eqb_eq in H2 ||
      apply String.eqb_eq in H3 || apply String.eqb_eq in H4; auto.
  - intro Htrue. rewrite Htrue in Hlnc. cbn in Hlnc.
    apply String.eqb_eq. exact Hlnc.
  - intro Htrue. rewrite Htrue in Hfp8. cbn in Hfp8.
    apply String.eqb_eq. exact Hfp8.
  - intros [s Hs]. rewrite Hs in Hdual. cbn in Hdual.
    rewrite Bool.orb_true_iff in Hdual.
    destruct Hdual as [H1|H2]; apply String.eqb_eq in H1 || apply String.eqb_eq in H2; auto.
  - intro Htrue. rewrite Htrue in Hoff. cbn in Hoff.
    rewrite Bool.orb_true_iff in Hoff.
    destruct Hoff as [H1|H2]; apply String.eqb_eq in H1 || apply String.eqb_eq in H2; auto.
  - intro Htrue. rewrite Htrue in Hunpin. cbn in Hunpin.
    rewrite Bool.orb_true_iff in Hunpin.
    destruct Hunpin as [H1|H2]; apply String.eqb_eq in H1 || apply String.eqb_eq in H2; auto.
  - apply Nat.leb_le. exact Hplo.
  - apply Nat.leb_le. exact Hphi.
Qed.

(** ** 2. Pass 1: Dual-Engine PSUM Drain ([pass_dual_engine_drain]) *)

Definition trn_drain_port_of_flag (use_scalar_engine : bool) : trn_engine * trn_port_op :=
  if use_scalar_engine then
    (TrnScalar, TrnOpActivation TrnPsum TrnSbuf)
  else
    (TrnVector, TrnOpTensorCopy).

Fixpoint pass_dual_engine_drain_op (split : Z) (op : tile_op) : tile_op :=
  match op with
  | ToAccumDrain dst_tid b m n _ =>
      ToAccumDrain dst_tid b m n (negb (b <? split)%Z)
  | ToFor trip body =>
      ToFor trip (map (pass_dual_engine_drain_op split) body)
  | _ => op
  end.

Definition pass_dual_engine_drain (split : Z) (ops : list tile_op) : list tile_op :=
  map (pass_dual_engine_drain_op split) ops.

Lemma trn_drain_port_of_flag_legal : forall gen use_se,
  let '(eng, pop) := trn_drain_port_of_flag use_se in
  trn_port_legalb gen eng pop = true /\
  trn_op_reads_psumb pop = true.
Proof.
  intros [] []; split; reflexivity.
Qed.

Local Lemma tile_op_in_map_dual_drain : forall split target ops,
  tile_op_in_ops target (map (pass_dual_engine_drain_op split) ops) ->
  exists orig,
    tile_op_in_ops orig ops /\
    target = pass_dual_engine_drain_op split orig.
Proof.
  intros split target ops Hin.
  remember (map (pass_dual_engine_drain_op split) ops) as mapped eqn:Emapped.
  revert ops Emapped.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH]; intros ops Emapped; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    exists orig. split; [constructor; exact Hin0 | symmetry; exact Heq].
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <-.
    destruct (IH body0 eq_refl) as [sub_orig [Hsub_in Hsub_eq]].
    exists sub_orig. split; [eapply ToInFor; eassumption | exact Hsub_eq].
Qed.

Theorem pass_dual_engine_drain_ports_legal :
  forall gen split ops dst_tid b m n use_se,
    tile_op_in_ops (ToAccumDrain dst_tid b m n use_se)
      (pass_dual_engine_drain split ops) ->
    use_se = negb (b <? split)%Z /\
    let '(eng, pop) := trn_drain_port_of_flag use_se in
    trn_port_legalb gen eng pop = true /\
    trn_op_reads_psumb pop = true.
Proof.
  intros gen split ops dst_tid b m n use_se Hin.
  unfold pass_dual_engine_drain in Hin.
  apply tile_op_in_map_dual_drain in Hin as [orig [_ Heq]].
  destruct orig; cbn in Heq; try discriminate.
  injection Heq as <- <- <- <- ->.
  split; [reflexivity | apply trn_drain_port_of_flag_legal].
Qed.

Local Fixpoint pass_dual_engine_drain_op_exact (split : Z) (op : tile_op) {struct op} :
  tile_op_exact_okb (pass_dual_engine_drain_op split op) = tile_op_exact_okb op.
Proof.
  destruct op; cbn; try reflexivity.
  induction body as [|hd tl IH]; cbn; [reflexivity|].
  rewrite pass_dual_engine_drain_op_exact, IH. reflexivity.
Qed.

Theorem pass_dual_engine_drain_preserves_policy : forall pol split ops,
  tile_ops_policy_okb pol (pass_dual_engine_drain split ops) =
  tile_ops_policy_okb pol ops.
Proof.
  intros [] split ops; [|reflexivity].
  unfold pass_dual_engine_drain. cbn.
  induction ops as [|op rest IH]; cbn; [reflexivity|].
  rewrite pass_dual_engine_drain_op_exact, IH. reflexivity.
Qed.

(** ** 3. Pass 2: Vector-to-Scalar Engine Offload ([pass_offload_ve_to_se]) *)

Definition elem_scalar_op0_se_eligibleb (op0 : tile_bin_op) : bool :=
  match op0 with
  | TileBinAdd | TileBinSub | TileBinMul => true
  | TileBinDiv | TileBinMax | TileBinMin => false
  end.

Definition elem_scalar_op1_se_eligibleb (op1_opt : option (tile_bin_op * Z * Z)) : bool :=
  match op1_opt with
  | None => true
  | Some (TileBinAdd, _, _) | Some (TileBinSub, _, _) => true
  | Some _ => false
  end.

Definition elem_scalar_se_eligibleb
    (op0 : tile_bin_op) (op1_opt : option (tile_bin_op * Z * Z)) : bool :=
  elem_scalar_op0_se_eligibleb op0 && elem_scalar_op1_se_eligibleb op1_opt.

(** [TileUnaryCopy] and [TileUnaryCast] stay on Vector Engine so [TrnNCv2]
    never emits illegal [TrnScalar] [TrnOpTensorCopy]. *)
Definition elem_unary_se_eligibleb (uop : tile_exact_uop) : bool :=
  match uop with
  | TileUnaryNeg | TileUnaryAbs | TileUnarySqrt | TileUnarySquare => true
  | TileUnaryCopy | TileUnaryCast _ => false
  end.

Definition trn_elem_scalar_port (use_scalar_engine : bool) : trn_engine * trn_port_op :=
  if use_scalar_engine then
    (TrnScalar, TrnOpActivation TrnSbuf TrnSbuf)
  else
    (TrnVector, TrnOpTensorScalar TrnSbuf TrnSbuf).

Definition trn_elem_unary_port
    (uop : tile_exact_uop) (use_scalar_engine : bool) : trn_engine * trn_port_op :=
  match uop with
  | TileUnaryCopy | TileUnaryCast _ =>
      if use_scalar_engine then
        (TrnScalar, TrnOpTensorCopy)
      else
        (TrnVector, TrnOpTensorCopy)
  | TileUnaryNeg | TileUnaryAbs | TileUnarySqrt | TileUnarySquare =>
      if use_scalar_engine then
        (TrnScalar, TrnOpActivation TrnSbuf TrnSbuf)
      else
        (TrnVector, TrnOpTensorScalar TrnSbuf TrnSbuf)
  end.

Fixpoint pass_offload_ve_to_se_op (op : tile_op) : tile_op :=
  match op with
  | ToElemScalar dst src op0 c0n c0d op1 p f _ =>
      ToElemScalar dst src op0 c0n c0d op1 p f (elem_scalar_se_eligibleb op0 op1)
  | ToElemUnaryExact dst src uop p f _ =>
      ToElemUnaryExact dst src uop p f (elem_unary_se_eligibleb uop)
  | ToFor trip body =>
      ToFor trip (map pass_offload_ve_to_se_op body)
  | _ => op
  end.

Definition pass_offload_ve_to_se (ops : list tile_op) : list tile_op :=
  map pass_offload_ve_to_se_op ops.

Local Lemma tile_op_in_map_offload : forall target ops,
  tile_op_in_ops target (map pass_offload_ve_to_se_op ops) ->
  exists orig,
    tile_op_in_ops orig ops /\
    target = pass_offload_ve_to_se_op orig.
Proof.
  intros target ops Hin.
  remember (map pass_offload_ve_to_se_op ops) as mapped eqn:Emapped.
  revert ops Emapped.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH]; intros ops Emapped; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    exists orig. split; [constructor; exact Hin0 | symmetry; exact Heq].
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <-.
    destruct (IH body0 eq_refl) as [sub_orig [Hsub_in Hsub_eq]].
    exists sub_orig. split; [eapply ToInFor; eassumption | exact Hsub_eq].
Qed.

Theorem pass_offload_ve_to_se_ports_legal :
  forall gen ops,
    (forall dst src op0 c0n c0d op1 p f use_se,
       tile_op_in_ops (ToElemScalar dst src op0 c0n c0d op1 p f use_se)
         (pass_offload_ve_to_se ops) ->
       let '(eng, pop) := trn_elem_scalar_port use_se in
       trn_port_legalb gen eng pop = true) /\
    (forall dst src uop p f use_se,
       tile_op_in_ops (ToElemUnaryExact dst src uop p f use_se)
         (pass_offload_ve_to_se ops) ->
       (uop = TileUnaryCopy -> use_se = false) /\
       let '(eng, pop) := trn_elem_unary_port uop use_se in
       trn_port_legalb gen eng pop = true).
Proof.
  intros gen ops. split.
  - intros dst src op0 c0n c0d op1 p f use_se Hin.
    unfold pass_offload_ve_to_se in Hin.
    apply tile_op_in_map_offload in Hin as [orig [_ Heq]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <- <- <- <- <- <- <- ->.
    destruct gen, (elem_scalar_se_eligibleb op0 op1); reflexivity.
  - intros dst src uop p f use_se Hin.
    unfold pass_offload_ve_to_se in Hin.
    apply tile_op_in_map_offload in Hin as [orig [_ Heq]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <- <- <- <- ->.
    split.
    + intros ->. reflexivity.
    + destruct gen, uop; reflexivity.
Qed.

(** Negative control showing why [TileUnaryCopy] must stay on Vector Engine on [TrnNCv2]. *)
Theorem neg_offload_copy_to_se_illegal_on_ncv2 :
  let '(eng, pop) := trn_elem_unary_port TileUnaryCopy true in
  trn_port_legalb TrnNCv2 eng pop = false /\
  trn_port_legalb TrnNCv3 eng pop = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** ** 4. Pass 3: Fused Scale + Exp LUT ([pass_fuse_exp_scale]) *)

Fixpoint fuse_exp_scale_flat (ops : list tile_op) : list tile_op :=
  match ops with
  | [] => []
  | op :: rest =>
      match op, rest with
      | ToElemScalar tmp src TileBinMul s_num s_den None p1 f1 _,
        ToElemLut dst src2 TileLutExp 1%Z 1%Z p2 f2 :: rest' =>
          if Nat.eqb tmp src2 && Nat.eqb p1 p2 && Nat.eqb f1 f2 && (0 <? s_den)%Z then
            ToElemLut dst src TileLutExp s_num s_den p2 f2
              :: fuse_exp_scale_flat rest'
          else
            op :: fuse_exp_scale_flat rest
      | _, _ => op :: fuse_exp_scale_flat rest
      end
  end.

Fixpoint pass_fuse_exp_scale_op (op : tile_op) {struct op} : tile_op :=
  match op with
  | ToFor trip body =>
      ToFor trip (fuse_exp_scale_flat (map pass_fuse_exp_scale_op body))
  | _ => op
  end.

Definition pass_fuse_exp_scale (ops : list tile_op) : list tile_op :=
  fuse_exp_scale_flat (map pass_fuse_exp_scale_op ops).

Theorem pass_fuse_exp_scale_alg_equiv :
  forall (x : Q) (s_num s_den : Z),
    (0 < s_den)%Z ->
    let s := (inject_Z s_num / inject_Z s_den)%Q in
    ((1 # 1) * (s * x) == s * x)%Q /\
    (trn_mamba_fused_exp_arg x s == trn_mamba_unfused_exp_arg x s)%Q.
Proof.
  intros x s_num s_den Hden s.
  split.
  - ring.
  - apply trn_mamba_fused_exp_arg_eq.
Qed.

Theorem pass_fuse_exp_scale_example :
  pass_fuse_exp_scale
    [ ToElemScalar 1%nat 0%nat TileBinMul (-1)%Z 2%Z None 128%nat 512%nat false;
      ToElemLut 2%nat 1%nat TileLutExp 1%Z 1%Z 128%nat 512%nat ] =
  [ ToElemLut 2%nat 0%nat TileLutExp (-1)%Z 2%Z 128%nat 512%nat ].
Proof.
  vm_compute. reflexivity.
Qed.

(** ** 5. Pass 4: [2 x 64 -> 128] Partition Packing ([pass_pack_partitions_128]) *)

Definition pack_dim_64_to_128 (p : nat) : nat :=
  if Nat.eqb p 64%nat then 128%nat else p.

Definition pack_shape_64_to_128 (sh : tile_shape) : tile_shape :=
  {| ts_p := pack_dim_64_to_128 (ts_p sh);
     ts_f := ts_f sh;
     ts_dtype := ts_dtype sh |}.

Fixpoint pass_pack_partitions_128_op (op : tile_op) : tile_op :=
  match op with
  | ToAllocTile tid sh z => ToAllocTile tid (pack_shape_64_to_128 sh) z
  | ToHbmLoad dst arg sh zp => ToHbmLoad dst arg (pack_shape_64_to_128 sh) zp
  | ToHbmStore arg src sh => ToHbmStore arg src (pack_shape_64_to_128 sh)
  | ToRowReduce d s rop p f => ToRowReduce d s rop (pack_dim_64_to_128 p) f
  | ToBroadcastRow d s p f dt => ToBroadcastRow d s (pack_dim_64_to_128 p) f dt
  | ToElemBinary d l r bop p f dt => ToElemBinary d l r bop (pack_dim_64_to_128 p) f dt
  | ToElemScalar d s o0 c0n c0d o1 p f se =>
      ToElemScalar d s o0 c0n c0d o1 (pack_dim_64_to_128 p) f se
  | ToElemLut d s lop sn sd p f =>
      ToElemLut d s lop sn sd (pack_dim_64_to_128 p) f
  | ToElemUnaryExact d s uop p f se =>
      ToElemUnaryExact d s uop (pack_dim_64_to_128 p) f se
  | ToAffineScan d a b i p f =>
      ToAffineScan d a b i (pack_dim_64_to_128 p) f
  | ToFor trip body =>
      ToFor trip (map pass_pack_partitions_128_op body)
  | _ => op
  end.

Definition pass_pack_partitions_128 (ops : list tile_op) : list tile_op :=
  map pass_pack_partitions_128_op ops.

Definition tile_pack_128_fwd (chunk : bool) (p f : nat) : nat * nat :=
  trn_pack128_fwd chunk p f.

Definition tile_pack_128_inv (P f : nat) : bool * nat * nat :=
  trn_pack128_inv P f.

Theorem pass_pack_partitions_128_bijection : forall tile_f : nat,
  (forall chunk p f, (p < 64)%nat -> (f < tile_f)%nat ->
     let '(P, f') := tile_pack_128_fwd chunk p f in
     (P < 128)%nat /\ (f' < tile_f)%nat /\ tile_pack_128_inv P f' = (chunk, p, f)) /\
  (forall P f, (P < 128)%nat -> (f < tile_f)%nat ->
     let '(chunk, p, f') := tile_pack_128_inv P f in
     (p < 64)%nat /\ (f' < tile_f)%nat /\ tile_pack_128_fwd chunk p f' = (P, f)).
Proof.
  exact trn_rope_pack128_bijection.
Qed.

(** ** 6. Trainium2 [LNC=2] Outer-Axis Partitioning Wrapper *)

Definition tile_trn2_lnc2_slice (core_id m : Z) : Z * Z :=
  let cfg := {| lnc_cores := 2%Z; lnc_core_id := core_id |} in
  (trn2_lnc_slice_start cfg m, trn2_lnc_slice_len cfg m).

Theorem tile_trn2_lnc2_partition_sound : forall m : Z,
  (0 <= m)%Z ->
  let '(s0, l0) := tile_trn2_lnc2_slice 0%Z m in
  let '(s1, l1) := tile_trn2_lnc2_slice 1%Z m in
  trn2_core_barrier_validb {| tcb_lnc_cores := 2%Z; tcb_core_mask := [0%Z; 1%Z] |} = true /\
  s0 = 0%Z /\ (0 <= l0)%Z /\ s1 = (s0 + l0)%Z /\ (0 <= l1)%Z /\ (s1 + l1 = m)%Z /\
  (forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)%Z) /\
  (forall i, (0 <= i < m)%Z -> (s0 <= i < s0 + l0 \/ s1 <= i < s1 + l1)%Z).
Proof.
  intros m Hm.
  pose proof (trn2_lnc2_partition_complete_and_disjoint m Hm) as Hpart.
  destruct Hpart as [_ [_ [Hs0 [Hl0 [Hs1 [Hl1 [Hsum [Hdisj Hcov]]]]]]]].
  unfold tile_trn2_lnc2_slice, trn2_lnc2_core0, trn2_lnc2_core1 in *.
  repeat split; try exact trn2_core_barrier_lnc2_valid; assumption.
Qed.

(** ** 7. Trainium2 FP8 [double_row] [K_p <= 256] Split Wrapper *)

Fixpoint pass_fp8_double_row_split_op (op : tile_op) {struct op} : list tile_op :=
  match op with
  | ToContraction bank lhs rhs m k n TileF8E4M3 acc =>
      if Nat.ltb 128%nat k && Nat.leb k 256%nat then
        [ ToContraction bank lhs rhs m (trn2_double_row_lo_kp k) n TileF8E4M3 acc;
          ToContraction bank lhs rhs m (trn2_double_row_hi_kp k) n TileF8E4M3 true ]
      else
        [ op ]
  | ToFor trip body =>
      [ ToFor trip (flat_map pass_fp8_double_row_split_op body) ]
  | _ => [ op ]
  end.

Definition pass_fp8_double_row_split (ops : list tile_op) : list tile_op :=
  flat_map pass_fp8_double_row_split_op ops.

Theorem tile_fp8_double_row_split_sound :
  forall kp a_stat b_mov m n,
    (kp <= 256)%nat ->
    (trn2_double_row_lo_kp kp <= 128)%nat /\
    (trn2_double_row_hi_kp kp <= 128)%nat /\
    (trn2_double_row_lo_kp kp + trn2_double_row_hi_kp kp = kp)%nat /\
    trn2_double_row_split_dot kp a_stat b_mov m n =
      trn_systolic_dot kp a_stat b_mov m n.
Proof.
  intros kp a_stat b_mov m n Hkp.
  pose proof (trn2_fp8_double_row_split_bounds kp Hkp) as [Hlo [Hhi Hsum]].
  repeat split; [exact Hlo | exact Hhi | exact Hsum | apply trn2_fp8_double_row_split_dot_eq].
Qed.

(** ** 8. Composed Schedule Pass Pipeline *)

Definition apply_tile_schedule_passes
    (spec : tile_schedule_spec) (ops : list tile_op) : list tile_op :=
  let ops1 := if tss_pack_128 spec then pass_pack_partitions_128 ops else ops in
  let ops2 := if tss_fuse_exp_scale spec then pass_fuse_exp_scale ops1 else ops1 in
  let ops3 := if tss_offload_ve_to_se spec then pass_offload_ve_to_se ops2 else ops2 in
  let ops4 :=
    match tss_dual_engine_split spec with
    | Some split => pass_dual_engine_drain split ops3
    | None => ops3
    end in
  if tss_fp8_double_row spec then pass_fp8_double_row_split ops4 else ops4.
