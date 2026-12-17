(** * Hopper Warpgroup 2:4 Sparse MMA ISA Specification (sm_90a)
    Minimal TCB target specification (zero proofs, zero axioms) for
    [wgmma.mma_async.sp.sync.aligned.m64nNk32.{f32.f16.f16, f32.bf16.bf16}] and
    [wgmma.mma_async.sp.sync.aligned.m64nNk64.f32.e4m3.e4m3].
    Derived proofs, witnesses, and counterexamples live in
    [Kcert.Analyses.wgmma.WgmmaSparseTheory]. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.target Require Import MmaSparseAndInt4 WgmmaRsAndFp16Acc.
Open Scope Z_scope.

(** ** 1. Formats, Instruction Names, Dimensions, and Legal [N] Shapes *)

Inductive wgmma_sp_format : Type :=
| WgmmaSpF16 | WgmmaSpBf16 | WgmmaSpE4m3.

Definition wgmma_sp_instruction (fmt : wgmma_sp_format) : string :=
  match fmt with
  | WgmmaSpF16 => "wgmma.mma_async.sp.sync.aligned.m64nNk32.f32.f16.f16"%string
  | WgmmaSpBf16 => "wgmma.mma_async.sp.sync.aligned.m64nNk32.f32.bf16.bf16"%string
  | WgmmaSpE4m3 => "wgmma.mma_async.sp.sync.aligned.m64nNk64.f32.e4m3.e4m3"%string
  end.

Definition wgmma_sp_k (fmt : wgmma_sp_format) : nat :=
  match fmt with WgmmaSpF16 | WgmmaSpBf16 => 32%nat | WgmmaSpE4m3 => 64%nat end.

Definition wgmma_sp_groups (fmt : wgmma_sp_format) : nat :=
  match fmt with WgmmaSpF16 | WgmmaSpBf16 => 8%nat | WgmmaSpE4m3 => 16%nat end.

Definition wgmma_sp_comp_k (fmt : wgmma_sp_format) : Z :=
  Z.of_nat (2 * wgmma_sp_groups fmt).

Definition wgmma_sp_elem_bytes (fmt : wgmma_sp_format) : Z :=
  match fmt with WgmmaSpF16 | WgmmaSpBf16 => 2 | WgmmaSpE4m3 => 1 end.

Definition wgmma_sp_n_valid (N : Z) : Prop := 8 <= N <= 256 /\ N mod 8 = 0.
Definition wgmma_sp_n_validb (N : Z) : bool :=
  (8 <=? N) && (N <=? 256) && (N mod 8 =? 0).

(** ** 2. Compressed [A] (SMEM/RS) and Dense [B] (Swizzled SMEM) Descriptors *)

Inductive wgmma_sp_a_source : Type := WgmmaSpASmem | WgmmaSpAReg.

Record wgmma_sp_smem_desc : Type := mk_wgmma_sp_smem_desc {
  wsd_base : Z; wsd_lbo : Z; wsd_sbo : Z; wsd_swizzle : Z
}.

Definition wgmma_sp_swizzle_128b : Z := 1.
Definition wgmma_sp_smem_limit : Z := 2 ^ 18.

Definition wgmma_sp_a_desc_validb (fmt : wgmma_sp_format) (d : wgmma_sp_smem_desc) : bool :=
  let bytes := 64 * wgmma_sp_comp_k fmt * wgmma_sp_elem_bytes fmt in
  let align := if wsd_swizzle d =? wgmma_sp_swizzle_128b then 1024 else 16 in
  (0 <=? wsd_base d) && (wsd_base d mod align =? 0) &&
  (0 <? wsd_lbo d) && (wsd_lbo d mod 16 =? 0) &&
  (0 <? wsd_sbo d) && (wsd_sbo d mod 16 =? 0) &&
  (0 <=? wsd_swizzle d) && (wsd_swizzle d <? 4) &&
  (wsd_base d + bytes <=? wgmma_sp_smem_limit).

Definition wgmma_sp_b_desc_validb (fmt : wgmma_sp_format) (N : Z) (d : wgmma_sp_smem_desc) : bool :=
  let bytes := Z.of_nat (wgmma_sp_k fmt) * N * wgmma_sp_elem_bytes fmt in
  let align := if wsd_swizzle d =? wgmma_sp_swizzle_128b then 1024 else 128 in
  (0 <=? wsd_base d) && (wsd_base d mod align =? 0) &&
  (0 <? wsd_lbo d) && (wsd_lbo d mod 16 =? 0) &&
  (0 <? wsd_sbo d) && (wsd_sbo d mod 16 =? 0) &&
  (0 <=? wsd_swizzle d) && (wsd_swizzle d <? 4) &&
  (wsd_base d + bytes <=? wgmma_sp_smem_limit).

Definition wgmma_sp_rs_a_lane (fmt : wgmma_sp_format) (tid reg lane_el : Z) : Z * Z :=
  match fmt with
  | WgmmaSpF16 | WgmmaSpBf16 => wgmma_rs_a16_lane tid reg lane_el
  | WgmmaSpE4m3 => wgmma_rs_a8_lane tid reg lane_el
  end.

Definition wgmma_sp_rs_a_inv (fmt : wgmma_sp_format) (row ck : Z) : Z * Z * Z :=
  match fmt with
  | WgmmaSpF16 | WgmmaSpBf16 => wgmma_rs_a16_inv row ck
  | WgmmaSpE4m3 => wgmma_rs_a8_inv row ck
  end.

(** ** 3. 4-Bit Strictly Ordered 2:4 Metadata [e] Register Packing (32b F16/BF16, 64b E4M3) *)

Definition wgmma_sp_meta4_pack (idx0 idx1 : Z) : Z := (idx0 mod 4) + 4 * (idx1 mod 4).
Definition wgmma_sp_meta4_idx0 (nib : Z) : Z := nib mod 4.
Definition wgmma_sp_meta4_idx1 (nib : Z) : Z := (nib / 4) mod 4.

Definition wgmma_sp_meta4_validb (nib : Z) : bool :=
  (0 <=? nib) && (nib <? 16) && (wgmma_sp_meta4_idx0 nib <? wgmma_sp_meta4_idx1 nib).

Fixpoint wgmma_sp_pack_e_aux (groups : Z -> Z * Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S n' =>
      let g := Z.of_nat n' in let '(i0, i1) := groups g in
      wgmma_sp_pack_e_aux groups n' + wgmma_sp_meta4_pack i0 i1 * 2 ^ (4 * g)
  end.

Definition wgmma_sp_pack_e (fmt : wgmma_sp_format) (groups : Z -> Z * Z) : Z :=
  wgmma_sp_pack_e_aux groups (wgmma_sp_groups fmt).

Definition wgmma_sp_unpack_e_nib (e g : Z) : Z := (e / 2 ^ (4 * g)) mod 16.
Definition wgmma_sp_unpack_e (e g : Z) : Z * Z :=
  let nib := wgmma_sp_unpack_e_nib e g in (wgmma_sp_meta4_idx0 nib, wgmma_sp_meta4_idx1 nib).

Fixpoint wgmma_sp_e_groups_validb (e : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => wgmma_sp_meta4_validb (wgmma_sp_unpack_e_nib e (Z.of_nat n')) && wgmma_sp_e_groups_validb e n'
  end.

Definition wgmma_sp_e_bits (fmt : wgmma_sp_format) : Z := 4 * Z.of_nat (wgmma_sp_groups fmt).

Definition wgmma_sp_e_validb (fmt : wgmma_sp_format) (e : Z) : bool :=
  (0 <=? e) && (e <? 2 ^ wgmma_sp_e_bits fmt) && wgmma_sp_e_groups_validb e (wgmma_sp_groups fmt).

Fixpoint wgmma_sp_rows_e_validb (fmt : wgmma_sp_format) (metaE : Z -> Z) (rows : nat) : bool :=
  match rows with
  | O => true
  | S r' => wgmma_sp_e_validb fmt (metaE (Z.of_nat r')) && wgmma_sp_rows_e_validb fmt metaE r'
  end.

(** ** 4. Exact Semiring Evaluation and Conditional Hopper Conformance Premise *)

Definition wgmma_sp_row_dot {V : Type} (fmt : wgmma_sp_format) (v0 : V) (vadd vmul : V -> V -> V)
    (compA_row : Z -> V) (e : Z) (bcol : Z -> V) : V :=
  sparse_groups_dot v0 vadd vmul (wgmma_sp_groups fmt)
    (fun g => (compA_row (2 * g), compA_row (2 * g + 1))) (wgmma_sp_unpack_e e) bcol.

Definition wgmma_sp_matrix_eval {V : Type} (fmt : wgmma_sp_format) (v0 : V) (vadd vmul : V -> V -> V)
    (compA B C : Z -> Z -> V) (metaE : Z -> Z) (row col : Z) : V :=
  vadd (C row col) (wgmma_sp_row_dot fmt v0 vadd vmul (compA row) (metaE row) (fun k => B k col)).

Record wgmma_sp_call : Type := mk_wgmma_sp_call {
  wsp_fmt : wgmma_sp_format; wsp_n : Z; wsp_a_src : wgmma_sp_a_source;
  wsp_a_desc : wgmma_sp_smem_desc; wsp_b_desc : wgmma_sp_smem_desc;
  wsp_compA : Z -> Z -> Z; wsp_metaE : Z -> Z; wsp_B : Z -> Z -> Z; wsp_C : Z -> Z -> Z
}.

Definition wgmma_sp_call_validb (c : wgmma_sp_call) : bool :=
  wgmma_sp_n_validb (wsp_n c) &&
  (match wsp_a_src c with
   | WgmmaSpASmem => wgmma_sp_a_desc_validb (wsp_fmt c) (wsp_a_desc c)
   | WgmmaSpAReg => true
   end) &&
  wgmma_sp_b_desc_validb (wsp_fmt c) (wsp_n c) (wsp_b_desc c) &&
  wgmma_sp_rows_e_validb (wsp_fmt c) (wsp_metaE c) 64%nat.

Definition wgmma_sp_device : Type := wgmma_sp_call -> (Z -> Z -> Z) -> Prop.

Definition h100_wgmma_sparse_conformance (device : wgmma_sp_device) : Prop :=
  forall c D_out,
    wgmma_sp_call_validb c = true ->
    device c D_out ->
    forall row col, 0 <= row < 64 -> 0 <= col < wsp_n c ->
      D_out row col =
      wgmma_sp_matrix_eval (wsp_fmt c) 0 Z.add Z.mul (wsp_compA c) (wsp_B c) (wsp_C c) (wsp_metaE c) row col.
