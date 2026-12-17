(** * Derived Theory for Hopper Warpgroup 2:4 Sparse MMA (sm_90a)

    Zero-axiom proofs ([Closed under the global context]) over
    [Kcert.Spec.target.WgmmaSparse]:
    1. Legal [N] shape reflection and swizzle alignment checks (1024B for 128B
       swizzle, 128B for non-128B swizzle across all 4 legal PTX modes);
    2. 4-bit ordered metadata [(idx0 < idx1 < 4)] pack/unpack round-trip,
       injectivity, and complete 6-pair enumeration;
    3. Format-parametric [e] register packing (32-bit / 8 groups for F16/BF16
       [m64nNk32]; 64-bit / 16 groups for E4M3 [m64nNk64]) round-trip, validity,
       and injectivity;
    4. Exact-semiring sparse-to-dense matrix equivalence for all 3 Hopper
       formats ([WgmmaSpF16] K=32, [WgmmaSpBf16] K=32, [WgmmaSpE4m3] K=64) and
       both SMEM/RS compressed-A sources;
    5. Non-vacuous satisfiability witness with totality
       ([h100_wgmma_sparse_conformance_satisfiable]) and concrete valid calls;
    6. Concrete wrong-metadata refutation counterexample
       ([wgmma_sparse_wrong_meta_refutes]) and unordered/misaligned rejections. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import MmaSparseAndInt4 WgmmaRsAndFp16Acc WgmmaSparse.
From Kcert.Analyses.ordered_gemm Require Import MmaSparseAndInt4Theory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Legal [N] Shape & Descriptor Swizzle Alignment Validation *)

Theorem wgmma_sp_n_validb_spec : forall N,
  wgmma_sp_n_validb N = true <-> wgmma_sp_n_valid N.
Proof.
  intro N. unfold wgmma_sp_n_validb, wgmma_sp_n_valid.
  rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq. lia.
Qed.

Theorem wgmma_sp_n_valid_edges :
  wgmma_sp_n_validb 8 = true /\ wgmma_sp_n_validb 16 = true /\
  wgmma_sp_n_validb 64 = true /\ wgmma_sp_n_validb 256 = true /\
  wgmma_sp_n_validb 0 = false /\ wgmma_sp_n_validb 12 = false /\
  wgmma_sp_n_validb 264 = false.
Proof. repeat split; reflexivity. Qed.

Theorem wgmma_sp_k_eq_4_groups : forall fmt,
  wgmma_sp_k fmt = (4 * wgmma_sp_groups fmt)%nat.
Proof. destruct fmt; reflexivity. Qed.

Theorem wgmma_sp_b_swizzle_alignment_edges :
  (* 128B swizzle (mode 1) requires 1024B alignment; 512B is rejected, 1024B accepted *)
  wgmma_sp_b_desc_validb WgmmaSpF16 16 (mk_wgmma_sp_smem_desc 512 16 1024 1) = false /\
  wgmma_sp_b_desc_validb WgmmaSpF16 16 (mk_wgmma_sp_smem_desc 1024 16 1024 1) = true /\
  (* Non-128B swizzle modes (0, 2, 3) accept 128B alignment and reject 64B *)
  wgmma_sp_b_desc_validb WgmmaSpE4m3 16 (mk_wgmma_sp_smem_desc 128 16 1024 0) = true /\
  wgmma_sp_b_desc_validb WgmmaSpE4m3 16 (mk_wgmma_sp_smem_desc 128 16 1024 2) = true /\
  wgmma_sp_b_desc_validb WgmmaSpE4m3 16 (mk_wgmma_sp_smem_desc 128 16 1024 3) = true /\
  wgmma_sp_b_desc_validb WgmmaSpE4m3 16 (mk_wgmma_sp_smem_desc 64 16 1024 0) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** 2. 4-Bit Ordered Metadata Pack/Unpack Round-Trip & Injectivity *)

Theorem wgmma_sp_meta4_bounds : forall idx0 idx1,
  0 <= wgmma_sp_meta4_pack idx0 idx1 < 16.
Proof.
  intros idx0 idx1. unfold wgmma_sp_meta4_pack.
  pose proof (Z.mod_pos_bound idx0 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound idx1 4 ltac:(lia)). lia.
Qed.

Theorem wgmma_sp_meta4_roundtrip : forall idx0 idx1,
  0 <= idx0 < 4 -> 0 <= idx1 < 4 ->
  let nib := wgmma_sp_meta4_pack idx0 idx1 in
  wgmma_sp_meta4_idx0 nib = idx0 /\ wgmma_sp_meta4_idx1 nib = idx1.
Proof.
  intros idx0 idx1 H0 H1.
  unfold wgmma_sp_meta4_pack, wgmma_sp_meta4_idx0, wgmma_sp_meta4_idx1.
  rewrite (Z.mod_small idx0 4) by lia. rewrite (Z.mod_small idx1 4) by lia.
  split.
  - replace (idx0 + 4 * idx1) with (idx0 + idx1 * 4) by ring.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
  - replace (idx0 + 4 * idx1) with (idx0 + idx1 * 4) by ring.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia.
    rewrite Z.add_0_l, Z.mod_small by lia. reflexivity.
Qed.

Theorem wgmma_sp_meta4_pack_injective : forall a0 a1 b0 b1,
  0 <= a0 < 4 -> 0 <= a1 < 4 ->
  0 <= b0 < 4 -> 0 <= b1 < 4 ->
  wgmma_sp_meta4_pack a0 a1 = wgmma_sp_meta4_pack b0 b1 ->
  a0 = b0 /\ a1 = b1.
Proof.
  intros a0 a1 b0 b1 Ha0 Ha1 Hb0 Hb1 Heq.
  destruct (wgmma_sp_meta4_roundtrip a0 a1 Ha0 Ha1) as [Ha0r Ha1r].
  destruct (wgmma_sp_meta4_roundtrip b0 b1 Hb0 Hb1) as [Hb0r Hb1r].
  rewrite Heq in Ha0r, Ha1r. split; congruence.
Qed.

Theorem wgmma_sp_meta4_validb_spec : forall nib,
  wgmma_sp_meta4_validb nib = true <->
  0 <= nib < 16 /\ meta_2_4_valid (wgmma_sp_meta4_idx0 nib) (wgmma_sp_meta4_idx1 nib).
Proof.
  intro nib. unfold wgmma_sp_meta4_validb, meta_2_4_valid, wgmma_sp_meta4_idx0, wgmma_sp_meta4_idx1.
  rewrite !Bool.andb_true_iff, Z.leb_le, !Z.ltb_lt.
  pose proof (Z.mod_pos_bound nib 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (nib / 4) 4 ltac:(lia)). lia.
Qed.

Theorem wgmma_sp_meta4_pack_valid : forall idx0 idx1,
  meta_2_4_valid idx0 idx1 ->
  wgmma_sp_meta4_validb (wgmma_sp_meta4_pack idx0 idx1) = true.
Proof.
  intros idx0 idx1 [H0 [H01 H1]].
  apply wgmma_sp_meta4_validb_spec.
  destruct (wgmma_sp_meta4_roundtrip idx0 idx1 ltac:(lia) ltac:(lia)) as [R0 R1].
  pose proof (wgmma_sp_meta4_bounds idx0 idx1).
  split; [assumption | unfold meta_2_4_valid; lia].
Qed.

Theorem wgmma_sp_meta4_valid_six :
  map (fun p => (wgmma_sp_meta4_pack (fst p) (snd p),
                 wgmma_sp_meta4_validb (wgmma_sp_meta4_pack (fst p) (snd p))))
      [(0, 1); (0, 2); (0, 3); (1, 2); (1, 3); (2, 3)] =
  [(4, true); (8, true); (12, true); (9, true); (13, true); (14, true)].
Proof. reflexivity. Qed.

(** ** 3. Format-Parametric [e] Register Pack/Unpack Round-Trip & Injectivity *)

Lemma wgmma_sp_pack_e_aux_bound : forall groups n,
  0 <= wgmma_sp_pack_e_aux groups n < 2 ^ (4 * Z.of_nat n).
Proof.
  intros groups n. induction n as [|n IH].
  - cbn. lia.
  - cbn [wgmma_sp_pack_e_aux].
    destruct (groups (Z.of_nat n)) as [i0 i1].
    pose proof (wgmma_sp_meta4_bounds i0 i1) as Hnb.
    replace (4 * Z.of_nat (S n)) with (4 * Z.of_nat n + 4) by lia.
    rewrite Z.pow_add_r by lia.
    change (2 ^ 4) with 16.
    set (P := 2 ^ (4 * Z.of_nat n)) in *.
    assert (HP : 0 < P) by (unfold P; apply Z.pow_pos_nonneg; lia).
    assert (H1 : 0 <= wgmma_sp_meta4_pack i0 i1 * P) by (apply Z.mul_nonneg_nonneg; lia).
    assert (H2 : wgmma_sp_meta4_pack i0 i1 * P <= 15 * P) by (apply Z.mul_le_mono_nonneg_r; lia).
    lia.
Qed.

Lemma wgmma_sp_pack_e_aux_unpack_nib : forall groups n g,
  0 <= g < Z.of_nat n ->
  wgmma_sp_unpack_e_nib (wgmma_sp_pack_e_aux groups n) g =
  let '(i0, i1) := groups g in wgmma_sp_meta4_pack i0 i1.
Proof.
  intros groups n. induction n as [|n IH]; intros g Hg; [lia|].
  cbn [wgmma_sp_pack_e_aux].
  destruct (groups (Z.of_nat n)) as [j0 j1] eqn:Ej.
  pose proof (wgmma_sp_pack_e_aux_bound groups n) as Hlow.
  pose proof (wgmma_sp_meta4_bounds j0 j1) as Hnb.
  destruct (Z.eq_dec g (Z.of_nat n)) as [-> | Hne].
  - unfold wgmma_sp_unpack_e_nib.
    rewrite Ej.
    pose proof (Z.pow_pos_nonneg 2 (4 * Z.of_nat n) ltac:(lia) ltac:(lia)).
    rewrite Z.div_add by lia.
    rewrite Z.div_small by lia.
    rewrite Z.add_0_l, Z.mod_small by lia. reflexivity.
  - assert (Hlt : g < Z.of_nat n) by lia.
    unfold wgmma_sp_unpack_e_nib in *.
    assert (Hpow : 2 ^ (4 * Z.of_nat n) = 2 ^ (4 * g) * (16 * 2 ^ (4 * (Z.of_nat n - g - 1)))).
    { change 16 with (2 ^ 4).
      rewrite <- !Z.pow_add_r by lia. f_equal; lia. }
    set (q := 2 ^ (4 * (Z.of_nat n - g - 1))).
    assert (Hq : 0 < q) by (unfold q; apply Z.pow_pos_nonneg; lia).
    pose proof (Z.pow_pos_nonneg 2 (4 * g) ltac:(lia) ltac:(lia)).
    replace (wgmma_sp_pack_e_aux groups n + wgmma_sp_meta4_pack j0 j1 * 2 ^ (4 * Z.of_nat n))
      with (wgmma_sp_pack_e_aux groups n + (wgmma_sp_meta4_pack j0 j1 * (16 * q)) * 2 ^ (4 * g))
      by (rewrite Hpow; unfold q; ring).
    rewrite Z.div_add by lia.
    replace (wgmma_sp_meta4_pack j0 j1 * (16 * q)) with ((wgmma_sp_meta4_pack j0 j1 * q) * 16) by ring.
    rewrite Z.mod_add by lia.
    apply IH; lia.
Qed.

Theorem wgmma_sp_e_roundtrip : forall fmt groups g,
  0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
  let '(i0, i1) := groups g in
  0 <= i0 < 4 -> 0 <= i1 < 4 ->
  wgmma_sp_unpack_e (wgmma_sp_pack_e fmt groups) g = (i0, i1).
Proof.
  intros fmt groups g Hg. destruct (groups g) as [i0 i1] eqn:Eg. intros H0 H1.
  unfold wgmma_sp_unpack_e, wgmma_sp_pack_e.
  rewrite (wgmma_sp_pack_e_aux_unpack_nib groups (wgmma_sp_groups fmt) g Hg).
  rewrite Eg.
  destruct (wgmma_sp_meta4_roundtrip i0 i1 H0 H1) as [R0 R1].
  rewrite R0, R1. reflexivity.
Qed.

Theorem wgmma_sp_pack_e_valid : forall fmt groups,
  (forall g, 0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
     let '(i0, i1) := groups g in meta_2_4_valid i0 i1) ->
  wgmma_sp_e_validb fmt (wgmma_sp_pack_e fmt groups) = true.
Proof.
  intros fmt groups Hval. unfold wgmma_sp_e_validb, wgmma_sp_pack_e, wgmma_sp_e_bits.
  pose proof (wgmma_sp_pack_e_aux_bound groups (wgmma_sp_groups fmt)) as Hb.
  rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt.
  repeat split; try lia.
  assert (Haux : forall n, (n <= wgmma_sp_groups fmt)%nat ->
    wgmma_sp_e_groups_validb (wgmma_sp_pack_e_aux groups (wgmma_sp_groups fmt)) n = true).
  { induction n as [|n IH]; intro Hn; [reflexivity|].
    cbn [wgmma_sp_e_groups_validb].
    rewrite Bool.andb_true_iff. split; [|apply IH; lia].
    rewrite wgmma_sp_pack_e_aux_unpack_nib by lia.
    specialize (Hval (Z.of_nat n) ltac:(lia)).
    destruct (groups (Z.of_nat n)) as [i0 i1].
    apply wgmma_sp_meta4_pack_valid; assumption. }
  apply Haux; lia.
Qed.

Theorem wgmma_sp_pack_e_injective : forall fmt g1 g2,
  (forall g, 0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
     let '(a0, a1) := g1 g in 0 <= a0 < 4 /\ 0 <= a1 < 4) ->
  (forall g, 0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
     let '(b0, b1) := g2 g in 0 <= b0 < 4 /\ 0 <= b1 < 4) ->
  wgmma_sp_pack_e fmt g1 = wgmma_sp_pack_e fmt g2 ->
  forall g, 0 <= g < Z.of_nat (wgmma_sp_groups fmt) -> g1 g = g2 g.
Proof.
  intros fmt g1 g2 H1 H2 Heq g Hg.
  specialize (H1 g Hg). specialize (H2 g Hg).
  destruct (g1 g) as [a0 a1] eqn:E1. destruct (g2 g) as [b0 b1] eqn:E2.
  destruct H1 as [Ha0 Ha1], H2 as [Hb0 Hb1].
  pose proof (wgmma_sp_e_roundtrip fmt g1 g Hg) as R1. rewrite E1 in R1.
  pose proof (wgmma_sp_e_roundtrip fmt g2 g Hg) as R2. rewrite E2 in R2.
  rewrite Heq in R1. rewrite R1 in R2 by assumption.
  apply R2; assumption.
Qed.

(** ** 4. Exact-Semiring Sparse-to-Dense Equivalence Across All 3 Formats *)

Theorem wgmma_sp_matrix_eval_eq_dense :
  forall {V : Type} (fmt : wgmma_sp_format) (v0 : V) (vadd vmul : V -> V -> V),
    (forall x, vadd v0 x = x) ->
    (forall x, vadd x v0 = x) ->
    (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
    (forall y, vmul v0 y = v0) ->
    forall (A B C : Z -> Z -> V) (compA : Z -> Z -> V)
           (metaGroups : Z -> Z -> Z * Z) (metaE : Z -> Z) (row col : Z),
      metaE row = wgmma_sp_pack_e fmt (metaGroups row) ->
      (forall g, 0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
         let '(i0, i1) := metaGroups row g in
         group_is_2_4_sparse v0 (fun j => A row (4 * g + j)) i0 i1 /\
         compA row (2 * g) = A row (4 * g + i0) /\
         compA row (2 * g + 1) = A row (4 * g + i1)) ->
      wgmma_sp_matrix_eval fmt v0 vadd vmul compA B C metaE row col =
      vadd (C row col) (dense_dot_k v0 vadd vmul (wgmma_sp_k fmt) (A row) (fun k => B k col)).
Proof.
  intros V fmt v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l A B C compA metaGroups metaE row col He Hrow.
  unfold wgmma_sp_matrix_eval, wgmma_sp_row_dot. f_equal.
  rewrite wgmma_sp_k_eq_4_groups.
  apply (sparse_groups_dot_eq_dense v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l
           (wgmma_sp_groups fmt) (A row) (fun k => B k col)
           (fun g => (compA row (2 * g), compA row (2 * g + 1)))
           (wgmma_sp_unpack_e (metaE row))).
  intros g Hg.
  specialize (Hrow g Hg).
  destruct (metaGroups row g) as [i0 i1] eqn:Eg.
  destruct Hrow as [Hsp [Hc0 Hc1]].
  destruct Hsp as [[H0 [H01 H1]] Hzero].
  rewrite He.
  pose proof (wgmma_sp_e_roundtrip fmt (metaGroups row) g Hg) as R.
  rewrite Eg in R. rewrite R by lia.
  split; [split; [unfold meta_2_4_valid; lia | exact Hzero] |].
  unfold compress_2_4_group. f_equal; assumption.
Qed.

Theorem wgmma_sp_exact_dense_all_formats :
  forall (device : wgmma_sp_device) (fmt : wgmma_sp_format) (a_src : wgmma_sp_a_source)
         (N : Z) (a_desc b_desc : wgmma_sp_smem_desc)
         (A B C compA : Z -> Z -> Z) (metaGroups : Z -> Z -> Z * Z) (D_out : Z -> Z -> Z),
    h100_wgmma_sparse_conformance device ->
    wgmma_sp_n_valid N ->
    (a_src = WgmmaSpASmem -> wgmma_sp_a_desc_validb fmt a_desc = true) ->
    wgmma_sp_b_desc_validb fmt N b_desc = true ->
    (forall row g, 0 <= row < 64 -> 0 <= g < Z.of_nat (wgmma_sp_groups fmt) ->
       let '(i0, i1) := metaGroups row g in
       group_is_2_4_sparse 0 (fun j => A row (4 * g + j)) i0 i1 /\
       compA row (2 * g) = A row (4 * g + i0) /\
       compA row (2 * g + 1) = A row (4 * g + i1)) ->
    let metaE := fun row => wgmma_sp_pack_e fmt (metaGroups row) in
    let call := mk_wgmma_sp_call fmt N a_src a_desc b_desc compA metaE B C in
    device call D_out ->
    forall row col, 0 <= row < 64 -> 0 <= col < N ->
      D_out row col = C row col + dense_dot_k 0 Z.add Z.mul (wgmma_sp_k fmt) (A row) (fun k => B k col).
Proof.
  intros device fmt a_src N a_desc b_desc A B C compA metaGroups D_out
         Hconf HN Ha Hb Hsparse metaE call Hdev row col Hrow Hcol.
  assert (Hvalid : wgmma_sp_call_validb call = true).
  { unfold call, wgmma_sp_call_validb; cbn [wsp_fmt wsp_n wsp_a_src wsp_a_desc wsp_b_desc wsp_metaE].
    rewrite !Bool.andb_true_iff. repeat split.
    - apply wgmma_sp_n_validb_spec; exact HN.
    - destruct a_src; [apply Ha; reflexivity | reflexivity].
    - exact Hb.
    - assert (Hrows : forall n, (n <= 64)%nat -> wgmma_sp_rows_e_validb fmt metaE n = true).
      { induction n as [|n IH]; intro Hn; [reflexivity|].
        cbn [wgmma_sp_rows_e_validb].
        rewrite Bool.andb_true_iff. split; [|apply IH; lia].
        unfold metaE. apply wgmma_sp_pack_e_valid.
        intros g Hg. specialize (Hsparse (Z.of_nat n) g ltac:(lia) Hg).
        destruct (metaGroups (Z.of_nat n) g) as [i0 i1].
        destruct Hsparse as [[Hm _] _]. exact Hm. }
      apply Hrows; lia. }
  rewrite (Hconf call D_out Hvalid Hdev row col Hrow Hcol).
  cbn [wsp_fmt wsp_compA wsp_B wsp_C wsp_metaE call].
  apply (wgmma_sp_matrix_eval_eq_dense fmt 0 Z.add Z.mul
           Z.add_0_l Z.add_0_r (fun x y z => eq_sym (Z.add_assoc x y z)) Z.mul_0_l
           A B C compA metaGroups metaE row col eq_refl).
  intros g Hg. apply Hsparse; assumption.
Qed.

Corollary wgmma_sp_f16_exact_dense :
  forall device a_src N a_desc b_desc A B C compA metaGroups D_out,
    h100_wgmma_sparse_conformance device -> wgmma_sp_n_valid N ->
    (a_src = WgmmaSpASmem -> wgmma_sp_a_desc_validb WgmmaSpF16 a_desc = true) ->
    wgmma_sp_b_desc_validb WgmmaSpF16 N b_desc = true ->
    (forall row g, 0 <= row < 64 -> 0 <= g < 8 ->
       let '(i0, i1) := metaGroups row g in
       group_is_2_4_sparse 0 (fun j => A row (4 * g + j)) i0 i1 /\
       compA row (2 * g) = A row (4 * g + i0) /\
       compA row (2 * g + 1) = A row (4 * g + i1)) ->
    device (mk_wgmma_sp_call WgmmaSpF16 N a_src a_desc b_desc compA
              (fun r => wgmma_sp_pack_e WgmmaSpF16 (metaGroups r)) B C) D_out ->
    forall row col, 0 <= row < 64 -> 0 <= col < N ->
      D_out row col = C row col + dense_dot_k 0 Z.add Z.mul 32%nat (A row) (fun k => B k col).
Proof. intros; eapply (wgmma_sp_exact_dense_all_formats _ WgmmaSpF16); eassumption. Qed.

Corollary wgmma_sp_bf16_exact_dense :
  forall device a_src N a_desc b_desc A B C compA metaGroups D_out,
    h100_wgmma_sparse_conformance device -> wgmma_sp_n_valid N ->
    (a_src = WgmmaSpASmem -> wgmma_sp_a_desc_validb WgmmaSpBf16 a_desc = true) ->
    wgmma_sp_b_desc_validb WgmmaSpBf16 N b_desc = true ->
    (forall row g, 0 <= row < 64 -> 0 <= g < 8 ->
       let '(i0, i1) := metaGroups row g in
       group_is_2_4_sparse 0 (fun j => A row (4 * g + j)) i0 i1 /\
       compA row (2 * g) = A row (4 * g + i0) /\
       compA row (2 * g + 1) = A row (4 * g + i1)) ->
    device (mk_wgmma_sp_call WgmmaSpBf16 N a_src a_desc b_desc compA
              (fun r => wgmma_sp_pack_e WgmmaSpBf16 (metaGroups r)) B C) D_out ->
    forall row col, 0 <= row < 64 -> 0 <= col < N ->
      D_out row col = C row col + dense_dot_k 0 Z.add Z.mul 32%nat (A row) (fun k => B k col).
Proof. intros; eapply (wgmma_sp_exact_dense_all_formats _ WgmmaSpBf16); eassumption. Qed.

Corollary wgmma_sp_e4m3_exact_dense :
  forall device a_src N a_desc b_desc A B C compA metaGroups D_out,
    h100_wgmma_sparse_conformance device -> wgmma_sp_n_valid N ->
    (a_src = WgmmaSpASmem -> wgmma_sp_a_desc_validb WgmmaSpE4m3 a_desc = true) ->
    wgmma_sp_b_desc_validb WgmmaSpE4m3 N b_desc = true ->
    (forall row g, 0 <= row < 64 -> 0 <= g < 16 ->
       let '(i0, i1) := metaGroups row g in
       group_is_2_4_sparse 0 (fun j => A row (4 * g + j)) i0 i1 /\
       compA row (2 * g) = A row (4 * g + i0) /\
       compA row (2 * g + 1) = A row (4 * g + i1)) ->
    device (mk_wgmma_sp_call WgmmaSpE4m3 N a_src a_desc b_desc compA
              (fun r => wgmma_sp_pack_e WgmmaSpE4m3 (metaGroups r)) B C) D_out ->
    forall row col, 0 <= row < 64 -> 0 <= col < N ->
      D_out row col = C row col + dense_dot_k 0 Z.add Z.mul 64%nat (A row) (fun k => B k col).
Proof. intros; eapply (wgmma_sp_exact_dense_all_formats _ WgmmaSpE4m3); eassumption. Qed.

(** ** 5. Non-Vacuous Satisfiability Witness (with Totality) *)

Definition wgmma_sp_ref_device : wgmma_sp_device :=
  fun c D_out =>
    forall row col,
      D_out row col =
      wgmma_sp_matrix_eval (wsp_fmt c) 0 Z.add Z.mul (wsp_compA c) (wsp_B c) (wsp_C c) (wsp_metaE c) row col.

Theorem h100_wgmma_sparse_conformance_satisfiable :
  exists dev : wgmma_sp_device,
    (forall c, wgmma_sp_call_validb c = true -> exists D_out, dev c D_out) /\
    h100_wgmma_sparse_conformance dev.
Proof.
  exists wgmma_sp_ref_device. split.
  - intros c _.
    exists (wgmma_sp_matrix_eval (wsp_fmt c) 0 Z.add Z.mul (wsp_compA c) (wsp_B c) (wsp_C c) (wsp_metaE c)).
    intros row col. reflexivity.
  - intros c D_out _ Hdev row col _ _. apply Hdev.
Qed.

Theorem wgmma_sp_valid_call_witnesses_all_formats :
  let a_desc := mk_wgmma_sp_smem_desc 0 256 1024 1 in
  let b_desc := mk_wgmma_sp_smem_desc 4096 256 1024 1 in
  let metaE16 := fun _ => wgmma_sp_pack_e WgmmaSpF16 (fun _ => (0, 2)) in
  let metaE8 := fun _ => wgmma_sp_pack_e WgmmaSpE4m3 (fun _ => (0, 2)) in
  let z0 := fun _ _ => 0 in
  wgmma_sp_call_validb (mk_wgmma_sp_call WgmmaSpF16 16 WgmmaSpASmem a_desc b_desc z0 metaE16 z0 z0) = true /\
  wgmma_sp_call_validb (mk_wgmma_sp_call WgmmaSpBf16 64 WgmmaSpAReg a_desc b_desc z0 metaE16 z0 z0) = true /\
  wgmma_sp_call_validb (mk_wgmma_sp_call WgmmaSpE4m3 256 WgmmaSpASmem a_desc b_desc z0 metaE8 z0 z0) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** 6. Concrete Wrong-Metadata Refutation Counterexamples (F16 K=32 & E4M3 K=64) *)

Theorem wgmma_sparse_wrong_meta_refutes :
  let A_row := fun k => if k =? 0 then 3 else if k =? 2 then 5 else 0 in
  let B_col := fun k => k + 1 in
  let compA_row := fun ck => if ck =? 0 then 3 else if ck =? 1 then 5 else 0 in
  let e_good16 := wgmma_sp_pack_e WgmmaSpF16 (fun _ => (0, 2)) in
  let e_wrong16 := wgmma_sp_pack_e WgmmaSpF16 (fun _ => (0, 3)) in
  let e_good8 := wgmma_sp_pack_e WgmmaSpE4m3 (fun _ => (0, 2)) in
  let e_wrong8 := wgmma_sp_pack_e WgmmaSpE4m3 (fun _ => (0, 3)) in
  wgmma_sp_e_validb WgmmaSpF16 e_good16 = true /\
  wgmma_sp_e_validb WgmmaSpF16 e_wrong16 = true /\
  wgmma_sp_row_dot WgmmaSpF16 0 Z.add Z.mul compA_row e_good16 B_col =
    dense_dot_k 0 Z.add Z.mul 32%nat A_row B_col /\
  wgmma_sp_row_dot WgmmaSpF16 0 Z.add Z.mul compA_row e_wrong16 B_col <>
    dense_dot_k 0 Z.add Z.mul 32%nat A_row B_col /\
  wgmma_sp_e_validb WgmmaSpE4m3 e_good8 = true /\
  wgmma_sp_e_validb WgmmaSpE4m3 e_wrong8 = true /\
  wgmma_sp_row_dot WgmmaSpE4m3 0 Z.add Z.mul compA_row e_good8 B_col =
    dense_dot_k 0 Z.add Z.mul 64%nat A_row B_col /\
  wgmma_sp_row_dot WgmmaSpE4m3 0 Z.add Z.mul compA_row e_wrong8 B_col <>
    dense_dot_k 0 Z.add Z.mul 64%nat A_row B_col.
Proof.
  repeat split; try (vm_compute; reflexivity); vm_compute; discriminate.
Qed.

Theorem wgmma_sparse_unordered_meta_rejected :
  wgmma_sp_meta4_validb (wgmma_sp_meta4_pack 0 0) = false /\
  wgmma_sp_meta4_validb (wgmma_sp_meta4_pack 2 1) = false /\
  wgmma_sp_meta4_validb (wgmma_sp_meta4_pack 3 0) = false /\
  wgmma_sp_e_validb WgmmaSpF16 (wgmma_sp_pack_e WgmmaSpF16 (fun g => if g =? 3 then (2, 1) else (0, 2))) = false /\
  wgmma_sp_e_validb WgmmaSpE4m3 (wgmma_sp_pack_e WgmmaSpE4m3 (fun g => if g =? 15 then (3, 1) else (0, 2))) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
