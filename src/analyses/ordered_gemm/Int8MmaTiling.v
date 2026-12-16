(** * K-Tiled INT8 GEMM Refinement for Ampere A100 MMA and Hopper GH200 WGMMA.

    Formalizes K-tiled INT8 GEMM ([M x N x K], [K mod 32 = 0]) using:
    - Ampere A100 [mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32]
      tiles ([16 x 8 x 32]);
    - Hopper H100/GH200 [wgmma.mma_async.sync.aligned.m64nNk32.s32.{s8,u8}.{s8,u8}]
      tiles ([64 x tile_n x 32], [(8 <= tile_n <= 32 /\ tile_n mod 8 = 0) \/
      (32 < tile_n <= 256 /\ tile_n mod 16 = 0)]).

    Provides the decidable overflow and geometry guard
    [int8_gemm_tile_guard_ok] (together with target tile guards
    [int8_mma_tile_guard_ok] and [int8_wgmma_tile_guard_ok]) and proves
    end-to-end bitwise-exact refinement: when the guard holds and all initial
    accumulators satisfy [|C[row, col]| <= acc0_bound], the s32-wrapping
    tiled hardware schedule produces the exact mathematical Z GEMM output
    at every output coordinate [(row, col)] with zero intermediate or final
    s32 overflow.

    Zero custom axioms: every theorem is closed under the global context. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import MmaInt8Numerics.
From Kcert.Analyses.ordered_gemm Require Import MmaInt8Theory.
Open Scope Z_scope.

(** ** 1. Reference mathematical Z GEMM and decidable overflow/geometry guards *)

Definition int8_gemm_ref_Z (sa sb : int8_sign) (K : Z) (A B C : Z -> Z -> Z)
    (row col : Z) : Z :=
  C row col + int8_dot_Z sa sb (Z.to_nat K) (A row) (fun j => B j col).

Definition int8_gemm_tile_guard_ok (sa sb : int8_sign) (M N K acc0_bound : Z) : bool :=
  (0 <? M) &&
  (0 <? N) &&
  (0 <=? K) &&
  (K mod 32 =? 0) &&
  (0 <=? acc0_bound) &&
  (acc0_bound + K * int8_max_prod sa sb <=? s32_max).

Definition int8_mma_tile_guard_ok (sa sb : int8_sign) (M N K acc0_bound : Z) : bool :=
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound &&
  (M mod 16 =? 0) &&
  (N mod 8 =? 0).

Definition int8_wgmma_tile_guard_ok (sa sb : int8_sign) (tile_n M N K acc0_bound : Z) : bool :=
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound &&
  wgmma_int8_n_validb tile_n &&
  (M mod 64 =? 0) &&
  (N mod tile_n =? 0).

Record int8_gemm_guard_spec (sa sb : int8_sign) (M N K acc0_bound : Z) : Prop := {
  igg_M_pos : 0 < M;
  igg_N_pos : 0 < N;
  igg_K_nonneg : 0 <= K;
  igg_K_mod32 : K mod 32 = 0;
  igg_acc0_nonneg : 0 <= acc0_bound;
  igg_s32_headroom : acc0_bound + K * int8_max_prod sa sb <= s32_max
}.

Theorem int8_gemm_tile_guard_ok_spec : forall sa sb M N K acc0_bound,
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound = true <->
  int8_gemm_guard_spec sa sb M N K acc0_bound.
Proof.
  intros sa sb M N K acc0_bound; unfold int8_gemm_tile_guard_ok.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le, Z.eqb_eq.
  split.
  - intros [[[[[HM HN] HK] HK32] Hacc] Hhead].
    constructor; assumption.
  - intros [HM HN HK HK32 Hacc Hhead]; repeat split; assumption.
Qed.

Lemma int8_k_tiles_exact : forall K,
  0 <= K -> K mod 32 = 0 ->
  (32 * Z.to_nat (K / 32))%nat = Z.to_nat K.
Proof.
  intros K HK HK32.
  pose proof (Z.div_mod K 32 ltac:(lia)) as Hdm.
  assert (Hdiv : 0 <= K / 32) by (apply Z.div_pos; lia).
  apply Nat2Z.inj.
  rewrite Nat2Z.inj_mul, !Z2Nat.id by lia; lia.
Qed.

(** ** 2. Ampere A100 16x8x32 tiled GEMM schedule and exact refinement *)

Definition mma_tile_A (A : Z -> Z -> Z) (tm : Z) (r k : Z) : Z :=
  A (16 * tm + r) k.

Definition mma_tile_B (B : Z -> Z -> Z) (tn : Z) (k c : Z) : Z :=
  B k (8 * tn + c).

Definition mma_tile_C (C : Z -> Z -> Z) (tm tn : Z) (r c : Z) : Z :=
  C (16 * tm + r) (8 * tn + c).

(** Execute the tiled s32-wrapping A100 MMA schedule for tile [(tm, tn)], warp lane [lane],
    and accumulator register [reg]. *)
Definition int8_mma_tile_frag_s32 (sa sb : int8_sign) (K : Z) (A B C : Z -> Z -> Z)
    (tm tn lane reg : Z) : Z :=
  mma_int8_chain_s32 sa sb
    (mma_tile_A A tm) (mma_tile_B B tn) (mma_tile_C C tm tn)
    (Z.to_nat (K / 32)) lane reg.

(** Global coordinate of a warp tile fragment cell [(tm, tn, lane, reg)]. *)
Definition int8_mma_tile_coord (tm tn lane reg : Z) : Z * Z :=
  let '(lr, lc) := mma_int8_d_lane lane reg in
  (16 * tm + lr, 8 * tn + lc).

(** Inverse map from global output coordinate [(row, col)] to [(tm, tn, lane, reg)]. *)
Definition int8_mma_tile_inv (row col : Z) : Z * Z * Z * Z :=
  let '(lane, reg) := mma_int8_d_inv (row mod 16) (col mod 8) in
  (row / 16, col / 8, lane, reg).

(** Global output matrix produced by the tiled A100 MMA schedule. *)
Definition int8_mma_gemm_tile_exec_s32 (sa sb : int8_sign) (K : Z) (A B C : Z -> Z -> Z)
    (row col : Z) : Z :=
  let '(tm, tn, lane, reg) := int8_mma_tile_inv row col in
  int8_mma_tile_frag_s32 sa sb K A B C tm tn lane reg.

Theorem int8_mma_tile_partition_bijective : forall M N,
  0 < M -> 0 < N -> M mod 16 = 0 -> N mod 8 = 0 ->
  (forall tm tn lane reg,
     0 <= tm < M / 16 -> 0 <= tn < N / 8 -> 0 <= lane < 32 -> 0 <= reg < 4 ->
     let '(row, col) := int8_mma_tile_coord tm tn lane reg in
     0 <= row < M /\ 0 <= col < N /\ int8_mma_tile_inv row col = (tm, tn, lane, reg)) /\
  (forall row col,
     0 <= row < M -> 0 <= col < N ->
     let '(tm, tn, lane, reg) := int8_mma_tile_inv row col in
     0 <= tm < M / 16 /\ 0 <= tn < N / 8 /\ 0 <= lane < 32 /\ 0 <= reg < 4 /\
     int8_mma_tile_coord tm tn lane reg = (row, col)).
Proof.
  intros M N HM HN HM16 HN8.
  pose proof (Z.div_mod M 16 ltac:(lia)) as HDM.
  pose proof (Z.div_mod N 8 ltac:(lia)) as HDN.
  split.
  - intros tm tn lane reg Htm Htn Hlane Hreg.
    unfold int8_mma_tile_coord, int8_mma_tile_inv.
    pose proof (proj1 mma_int8_d_lane_bijective lane reg Hlane Hreg) as Hbij.
    destruct (mma_int8_d_lane lane reg) as [lr lc] eqn:Ed.
    destruct Hbij as [Hlr [Hlc Hinv]].
    assert (Hrow : 0 <= 16 * tm + lr < M) by lia.
    assert (Hcol : 0 <= 8 * tn + lc < N) by lia.
    split; [exact Hrow | split; [exact Hcol |]].
    assert (Hrdiv : (16 * tm + lr) / 16 = tm).
    { replace (16 * tm + lr) with (lr + tm * 16) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod : (16 * tm + lr) mod 16 = lr).
    { replace (16 * tm + lr) with (lr + tm * 16) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hcdiv : (8 * tn + lc) / 8 = tn).
    { replace (8 * tn + lc) with (lc + tn * 8) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcmod : (8 * tn + lc) mod 8 = lc).
    { replace (8 * tn + lc) with (lc + tn * 8) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hrdiv, Hrmod, Hcdiv, Hcmod, Hinv; reflexivity.
  - intros row col Hrow Hcol.
    unfold int8_mma_tile_inv, int8_mma_tile_coord.
    pose proof (Z.div_mod row 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound row 16 ltac:(lia)) as Hrm.
    pose proof (Z.div_mod col 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound col 8 ltac:(lia)) as Hcm.
    pose proof (proj2 mma_int8_d_lane_bijective (row mod 16) (col mod 8) Hrm Hcm) as Hbij.
    destruct (mma_int8_d_inv (row mod 16) (col mod 8)) as [lane reg] eqn:Einv.
    destruct Hbij as [Hl [Hr Hback]].
    rewrite Hback.
    repeat split; try lia.
    f_equal; lia.
Qed.

(** Tile-fragment exactness: every warp tile [(tm, tn)] and every lane/reg
    computes the exact Z GEMM output without overflow at any intermediate K-step. *)
Theorem int8_mma_tile_frag_exact_refines : forall sa sb M N K acc0_bound A B C,
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound = true ->
  M mod 16 = 0 -> N mod 8 = 0 ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall tm tn lane reg,
    0 <= tm < M / 16 -> 0 <= tn < N / 8 -> 0 <= lane < 32 -> 0 <= reg < 4 ->
    let '(row, col) := int8_mma_tile_coord tm tn lane reg in
    0 <= row < M /\ 0 <= col < N /\
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_mma_tile_frag_s32 sa sb K A B C tm tn lane reg =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb M N K acc0_bound A B C Hguard HM16 HN8 HCbound tm tn lane reg Htm Htn Hlane Hreg.
  apply int8_gemm_tile_guard_ok_spec in Hguard;
    destruct Hguard as [HM HN HK HK32 Hacc Hhead].
  pose proof (proj1 (int8_mma_tile_partition_bijective M N HM HN HM16 HN8)
                tm tn lane reg Htm Htn Hlane Hreg) as Hpart.
  unfold int8_mma_tile_coord in *.
  destruct (mma_int8_d_lane lane reg) as [lr lc] eqn:Ed.
  destruct Hpart as [Hrow [Hcol _]].
  assert (Hkt : (32 * Z.to_nat (K / 32))%nat = Z.to_nat K)
    by (apply int8_k_tiles_exact; assumption).
  assert (Hcell_bound :
    Z.abs (mma_tile_C C tm tn lr lc) +
    Z.of_nat (32 * Z.to_nat (K / 32)) * int8_max_prod sa sb <= s32_max).
  { unfold mma_tile_C; rewrite Hkt, Z2Nat.id by lia.
    pose proof (HCbound (16 * tm + lr) (8 * tn + lc) Hrow Hcol); lia. }
  pose proof (int8_mma_chain_no_overflow sa sb
                (mma_tile_A A tm) (mma_tile_B B tn) (mma_tile_C C tm tn)
                (Z.to_nat (K / 32)) lane reg Hlane Hreg) as Hno.
  rewrite Ed in Hno; specialize (Hno Hcell_bound).
  destruct Hno as [Hall Hfinal].
  pose proof (proj1 (Hall (Z.to_nat (K / 32)) (Nat.le_refl _))) as Hin.
  unfold int8_mma_tile_frag_s32, int8_gemm_ref_Z, mma_tile_A, mma_tile_B, mma_tile_C in *.
  rewrite Hkt in Hin, Hfinal.
  split; [exact Hrow | split; [exact Hcol | split; [exact Hin | exact Hfinal]]].
Qed.

(** End-to-end Ampere A100 INT8 MMA tiled GEMM refinement theorem. *)
Theorem int8_mma_gemm_tile_exact_refines : forall sa sb M N K acc0_bound A B C,
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound = true ->
  M mod 16 = 0 -> N mod 8 = 0 ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall row col,
    0 <= row < M -> 0 <= col < N ->
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_mma_gemm_tile_exec_s32 sa sb K A B C row col =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb M N K acc0_bound A B C Hguard HM16 HN8 HCbound row col Hrow Hcol.
  pose proof (proj1 (int8_gemm_tile_guard_ok_spec _ _ _ _ _ _) Hguard) as Hg.
  pose proof (proj2 (int8_mma_tile_partition_bijective M N
                       (igg_M_pos _ _ _ _ _ _ Hg) (igg_N_pos _ _ _ _ _ _ Hg) HM16 HN8)
                row col Hrow Hcol) as Hinv.
  unfold int8_mma_gemm_tile_exec_s32.
  destruct (int8_mma_tile_inv row col) as [[[tm tn] lane] reg] eqn:Einv.
  destruct Hinv as [Htm [Htn [Hlane [Hreg Hcoord]]]].
  pose proof (int8_mma_tile_frag_exact_refines sa sb M N K acc0_bound A B C
                Hguard HM16 HN8 HCbound tm tn lane reg Htm Htn Hlane Hreg) as Href.
  rewrite Hcoord in Href; destruct Href as [_ [_ [Hin Heq]]]; split; assumption.
Qed.

Theorem int8_mma_guarded_exact_refines : forall sa sb M N K acc0_bound A B C,
  int8_mma_tile_guard_ok sa sb M N K acc0_bound = true ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall row col,
    0 <= row < M -> 0 <= col < N ->
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_mma_gemm_tile_exec_s32 sa sb K A B C row col =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb M N K acc0_bound A B C Hguard HCbound row col Hrow Hcol.
  unfold int8_mma_tile_guard_ok in Hguard.
  rewrite !Bool.andb_true_iff, !Z.eqb_eq in Hguard.
  destruct Hguard as [[Hg HM16] HN8].
  exact (int8_mma_gemm_tile_exact_refines sa sb M N K acc0_bound A B C
           Hg HM16 HN8 HCbound row col Hrow Hcol).
Qed.

(** ** 3. Hopper H100/GH200 64xNx32 tiled WGMMA schedule and exact refinement *)

Definition wgmma_tile_A (A : Z -> Z -> Z) (tm : Z) (r k : Z) : Z :=
  A (64 * tm + r) k.

Definition wgmma_tile_B (tile_n : Z) (B : Z -> Z -> Z) (tn : Z) (k c : Z) : Z :=
  B k (tile_n * tn + c).

Definition wgmma_tile_C (tile_n : Z) (C : Z -> Z -> Z) (tm tn : Z) (r c : Z) : Z :=
  C (64 * tm + r) (tile_n * tn + c).

Definition int8_wgmma_tile_frag_s32 (sa sb : int8_sign) (tile_n K : Z)
    (A B C : Z -> Z -> Z) (tm tn tid reg : Z) : Z :=
  wgmma_int8_chain_s32 sa sb
    (wgmma_tile_A A tm) (wgmma_tile_B tile_n B tn) (wgmma_tile_C tile_n C tm tn)
    (Z.to_nat (K / 32)) tid reg.

Definition int8_wgmma_tile_coord (tile_n tm tn tid reg : Z) : Z * Z :=
  let '(lr, lc) := wgmma_int8_d_lane tid reg in
  (64 * tm + lr, tile_n * tn + lc).

Definition int8_wgmma_tile_inv (tile_n row col : Z) : Z * Z * Z * Z :=
  let '(tid, reg) := wgmma_int8_d_inv (row mod 64) (col mod tile_n) in
  (row / 64, col / tile_n, tid, reg).

Definition int8_wgmma_gemm_tile_exec_s32 (sa sb : int8_sign) (tile_n K : Z)
    (A B C : Z -> Z -> Z) (row col : Z) : Z :=
  let '(tm, tn, tid, reg) := int8_wgmma_tile_inv tile_n row col in
  int8_wgmma_tile_frag_s32 sa sb tile_n K A B C tm tn tid reg.

Theorem int8_wgmma_tile_partition_bijective : forall tile_n M N,
  wgmma_int8_n_valid tile_n ->
  0 < M -> 0 < N -> M mod 64 = 0 -> N mod tile_n = 0 ->
  (forall tm tn tid reg,
     0 <= tm < M / 64 -> 0 <= tn < N / tile_n -> 0 <= tid < 128 -> 0 <= reg < tile_n / 2 ->
     let '(row, col) := int8_wgmma_tile_coord tile_n tm tn tid reg in
     0 <= row < M /\ 0 <= col < N /\
     int8_wgmma_tile_inv tile_n row col = (tm, tn, tid, reg)) /\
  (forall row col,
     0 <= row < M -> 0 <= col < N ->
     let '(tm, tn, tid, reg) := int8_wgmma_tile_inv tile_n row col in
     0 <= tm < M / 64 /\ 0 <= tn < N / tile_n /\ 0 <= tid < 128 /\ 0 <= reg < tile_n / 2 /\
     int8_wgmma_tile_coord tile_n tm tn tid reg = (row, col)).
Proof.
  intros tile_n M N HTN HM HN HM64 HNTN.
  pose proof (wgmma_int8_n_valid_mod8 tile_n HTN) as [HTNrange HTNmod].
  pose proof (Z.div_mod M 64 ltac:(lia)) as HDM.
  pose proof (Z.div_mod N tile_n ltac:(lia)) as HDN.
  split.
  - intros tm tn tid reg Htm Htn Htid Hreg.
    unfold int8_wgmma_tile_coord, int8_wgmma_tile_inv.
    pose proof (proj1 (wgmma_int8_d_lane_bijective tile_n HTN) tid reg Htid Hreg) as Hbij.
    destruct (wgmma_int8_d_lane tid reg) as [lr lc] eqn:Ed.
    destruct Hbij as [Hlr [Hlc Hinv]].
    assert (Hrow : 0 <= 64 * tm + lr < M) by lia.
    assert (Hcol : 0 <= tile_n * tn + lc < N) by nia.
    split; [exact Hrow | split; [exact Hcol |]].
    assert (Hrdiv : (64 * tm + lr) / 64 = tm).
    { replace (64 * tm + lr) with (lr + tm * 64) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod : (64 * tm + lr) mod 64 = lr).
    { replace (64 * tm + lr) with (lr + tm * 64) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hcdiv : (tile_n * tn + lc) / tile_n = tn).
    { replace (tile_n * tn + lc) with (lc + tn * tile_n) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcmod : (tile_n * tn + lc) mod tile_n = lc).
    { replace (tile_n * tn + lc) with (lc + tn * tile_n) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hrdiv, Hrmod, Hcdiv, Hcmod, Hinv; reflexivity.
  - intros row col Hrow Hcol.
    unfold int8_wgmma_tile_inv, int8_wgmma_tile_coord.
    pose proof (Z.div_mod row 64 ltac:(lia)).
    pose proof (Z.mod_pos_bound row 64 ltac:(lia)) as Hrm.
    pose proof (Z.div_mod col tile_n ltac:(lia)).
    pose proof (Z.mod_pos_bound col tile_n ltac:(lia)) as Hcm.
    pose proof (proj2 (wgmma_int8_d_lane_bijective tile_n HTN)
                  (row mod 64) (col mod tile_n) Hrm Hcm) as Hbij.
    destruct (wgmma_int8_d_inv (row mod 64) (col mod tile_n)) as [tid reg] eqn:Einv.
    destruct Hbij as [Htid [Hreg Hback]].
    rewrite Hback.
    assert (Htn_bound : 0 <= col / tile_n < N / tile_n).
    { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    repeat split; try lia.
    f_equal; lia.
Qed.

Theorem int8_wgmma_tile_frag_exact_refines : forall sa sb tile_n M N K acc0_bound A B C,
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound = true ->
  wgmma_int8_n_valid tile_n ->
  M mod 64 = 0 -> N mod tile_n = 0 ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall tm tn tid reg,
    0 <= tm < M / 64 -> 0 <= tn < N / tile_n -> 0 <= tid < 128 -> 0 <= reg < tile_n / 2 ->
    let '(row, col) := int8_wgmma_tile_coord tile_n tm tn tid reg in
    0 <= row < M /\ 0 <= col < N /\
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_wgmma_tile_frag_s32 sa sb tile_n K A B C tm tn tid reg =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb tile_n M N K acc0_bound A B C Hguard HTN HM64 HNTN HCbound tm tn tid reg
    Htm Htn Htid Hreg.
  apply int8_gemm_tile_guard_ok_spec in Hguard;
    destruct Hguard as [HM HN HK HK32 Hacc Hhead].
  pose proof (proj1 (int8_wgmma_tile_partition_bijective tile_n M N HTN
                       HM HN HM64 HNTN)
                tm tn tid reg Htm Htn Htid Hreg) as Hpart.
  unfold int8_wgmma_tile_coord in *.
  destruct (wgmma_int8_d_lane tid reg) as [lr lc] eqn:Ed.
  destruct Hpart as [Hrow [Hcol _]].
  assert (Hkt : (32 * Z.to_nat (K / 32))%nat = Z.to_nat K)
    by (apply int8_k_tiles_exact; assumption).
  assert (Hcell_bound :
    Z.abs (wgmma_tile_C tile_n C tm tn lr lc) +
    Z.of_nat (32 * Z.to_nat (K / 32)) * int8_max_prod sa sb <= s32_max).
  { unfold wgmma_tile_C; rewrite Hkt, Z2Nat.id by lia.
    pose proof (HCbound (64 * tm + lr) (tile_n * tn + lc) Hrow Hcol); lia. }
  pose proof (int8_wgmma_chain_no_overflow tile_n sa sb
                (wgmma_tile_A A tm) (wgmma_tile_B tile_n B tn) (wgmma_tile_C tile_n C tm tn)
                (Z.to_nat (K / 32)) tid reg HTN Htid Hreg) as Hno.
  rewrite Ed in Hno; specialize (Hno Hcell_bound).
  destruct Hno as [_ [_ [Hall Hfinal]]].
  pose proof (proj1 (Hall (Z.to_nat (K / 32)) (Nat.le_refl _))) as Hin.
  unfold int8_wgmma_tile_frag_s32, int8_gemm_ref_Z,
    wgmma_tile_A, wgmma_tile_B, wgmma_tile_C in *.
  rewrite Hkt in Hin, Hfinal.
  split; [exact Hrow | split; [exact Hcol | split; [exact Hin | exact Hfinal]]].
Qed.

(** End-to-end Hopper H100/GH200 INT8 WGMMA tiled GEMM refinement theorem. *)
Theorem int8_wgmma_gemm_tile_exact_refines : forall sa sb tile_n M N K acc0_bound A B C,
  int8_gemm_tile_guard_ok sa sb M N K acc0_bound = true ->
  wgmma_int8_n_valid tile_n ->
  M mod 64 = 0 -> N mod tile_n = 0 ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall row col,
    0 <= row < M -> 0 <= col < N ->
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_wgmma_gemm_tile_exec_s32 sa sb tile_n K A B C row col =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb tile_n M N K acc0_bound A B C Hguard HTN HM64 HNTN HCbound row col Hrow Hcol.
  pose proof (proj1 (int8_gemm_tile_guard_ok_spec _ _ _ _ _ _) Hguard) as Hg.
  pose proof (proj2 (int8_wgmma_tile_partition_bijective tile_n M N HTN
                       (igg_M_pos _ _ _ _ _ _ Hg) (igg_N_pos _ _ _ _ _ _ Hg) HM64 HNTN)
                row col Hrow Hcol) as Hinv.
  unfold int8_wgmma_gemm_tile_exec_s32.
  destruct (int8_wgmma_tile_inv tile_n row col) as [[[tm tn] tid] reg] eqn:Einv.
  destruct Hinv as [Htm [Htn [Htid [Hreg Hcoord]]]].
  pose proof (int8_wgmma_tile_frag_exact_refines sa sb tile_n M N K acc0_bound A B C
                Hguard HTN HM64 HNTN HCbound tm tn tid reg Htm Htn Htid Hreg) as Href.
  rewrite Hcoord in Href; destruct Href as [_ [_ [Hin Heq]]]; split; assumption.
Qed.

Theorem int8_wgmma_guarded_exact_refines : forall sa sb tile_n M N K acc0_bound A B C,
  int8_wgmma_tile_guard_ok sa sb tile_n M N K acc0_bound = true ->
  (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
  forall row col,
    0 <= row < M -> 0 <= col < N ->
    in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
    int8_wgmma_gemm_tile_exec_s32 sa sb tile_n K A B C row col =
    int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros sa sb tile_n M N K acc0_bound A B C Hguard HCbound row col Hrow Hcol.
  unfold int8_wgmma_tile_guard_ok in Hguard.
  rewrite !Bool.andb_true_iff, wgmma_int8_n_validb_spec, !Z.eqb_eq in Hguard.
  destruct Hguard as [[[Hg HTN] HM64] HNTN].
  exact (int8_wgmma_gemm_tile_exact_refines sa sb tile_n M N K acc0_bound A B C
           Hg HTN HM64 HNTN HCbound row col Hrow Hcol).
Qed.

(** Zero-accumulator convenience corollary linking directly to [int8_safe_k_threshold]. *)
Corollary int8_gemm_zero_acc_guard_from_threshold : forall sa sb M N K,
  0 < M -> 0 < N -> 0 <= K -> K mod 32 = 0 ->
  K <= int8_safe_k_threshold sa sb ->
  int8_gemm_tile_guard_ok sa sb M N K 0 = true.
Proof.
  intros sa sb M N K HM HN HK HK32 Hthr.
  apply int8_gemm_tile_guard_ok_spec; constructor; try assumption; try lia.
  destruct sa, sb; simpl in Hthr;
    unfold int8_max_prod, int8_max_abs, s32_max;
    change (2 ^ 31) with 2147483648; lia.
Qed.

Lemma int8_wgmma_tile_guard_rejects_n40 : forall sa sb M N K acc0_bound,
  int8_wgmma_tile_guard_ok sa sb 40 M N K acc0_bound = false.
Proof.
  intros sa sb M N K acc0_bound.
  unfold int8_wgmma_tile_guard_ok.
  rewrite wgmma_int8_n_40_rejected, Bool.andb_false_r. reflexivity.
Qed.
