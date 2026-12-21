(** * Unified Minimal-TCB Tile Backend Codegen for AWS Trainium & Google TPU (Layer 2 — Kcert.Emit)

    Structural lowering from verified [TileSourceBinders] bound [scf.for]
    single-stage and multi-stage [@pipeline] slices into typed
    [NkiAtomicPrinter.nki_kernel] (AWS Trainium [trn1@v0] / [trn2@v0]) and
    [MosaicAtomicPrinter.mosaic_kernel] (Google TPU [tpu_v5e@v0] / [tpu_v6e@v0])
    ASTs.

    Minimal-TCB invariant:
    - ZERO raw NKI Python strings and ZERO raw Mosaic MLIR strings are
      constructed in this module.
    - All code and JSON manifests are emitted EXCLUSIVELY via
      [emit_verified_nki_kernel] and [emit_verified_mosaic_kernel].
    - Generic expression DAG codegen compiles arbitrary [bound_scalar_expr]
      trees (both standalone [BoundElementwiseDag] and post-contraction
      [bc_epilogue]s) while honoring target-verified schedule passes
      ([tss_superblock_m/n], [tss_dual_engine_split], [tss_offload_ve_to_se],
       [tss_pack_128], [tss_fuse_exp_scale], [tss_spmd_lnc2],
       [tss_fp8_double_row], [tss_sbuf_ssa_unpin]).

    Zero axioms. Zero [Admitted]. Zero [Reals]. Strict Layer 2 compliance. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith
  Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import
  Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.ir Require Import FloatingValue ScalarOps.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScalarDag TileSourceBinders.
From Kcert.Emit Require Import
  NormalizedPrinter NkiAtomicPrinter MosaicAtomicPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** ** 1. Compiled Artifact Record & Shared Utilities *)

Record compiled_tile_artifact : Type := mk_compiled_tile_artifact {
  cta_backend : string;
  cta_artifact_ext : string;
  cta_code : string;
  cta_manifest_json : string;
  cta_policy : string;
  cta_premises : list string;
  cta_discarded_bufs : list nat;
  cta_arg_bufs : list nat;
  cta_write_bufs : list nat
}.

Definition buf_var (bid : nat) : string :=
  String.append "b" (normalized_natural bid).

Definition scalar_param_var (pos : nat) : string :=
  String.append "sp" (normalized_natural pos).

Definition tmp_var (idx : nat) : string :=
  String.append "tmp_" (normalized_natural idx).

Definition load_var (idx : nat) : string :=
  String.append "ld_" (normalized_natural idx).

Definition nat_list_diff (xs ys : list nat) : list nat :=
  filter (fun x => negb (nat_inb x ys)) xs.

Definition stage_buf (st : bound_pipeline_stage) (p : nat) : option nat :=
  lookup_arg_buf (bps_arg_bufs st) p.

Definition stage_buf_opt (st : bound_pipeline_stage) (po : option nat) : option (option nat) :=
  match po with
  | None => Some None
  | Some p =>
      match stage_buf st p with
      | Some b => Some (Some b)
      | None => None
      end
  end.

Definition dead_intermediates_okb (inter live_after : list nat) : bool :=
  forallb (fun b => negb (nat_inb b live_after)) inter.

Fixpoint nat_insert_sorted (x : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => [x]
  | y :: rest =>
      if Nat.eqb x y then y :: rest
      else if Nat.ltb x y then x :: y :: rest
      else y :: nat_insert_sorted x rest
  end.

Fixpoint nat_sort_dedup (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => nat_insert_sorted x (nat_sort_dedup rest)
  end.

Definition order_bufs_by_stage (st : bound_pipeline_stage) (bs : list nat) : list nat :=
  let ordered := filter (fun b => nat_inb b bs) (map snd (bps_arg_bufs st)) in
  let extras := filter (fun b => negb (nat_inb b ordered)) bs in
  ordered ++ nat_sort_dedup extras.

Definition floating_to_nki_dtype (f : floating_format) : nki_dtype :=
  match f with
  | BFloat16 => NkiBF16
  | Float8E4M3FN | Float8E5M2 => NkiF8E4M3
  | Binary32 | Binary16 => NkiF32
  end.

Definition floating_to_mosaic_dtype (f : floating_format) : mosaic_dtype :=
  match f with
  | BFloat16 => MosBf16
  | _ => MosF32
  end.

Definition ceil_div_z (a b : Z) : Z :=
  ((a + b - 1) / b)%Z.

Definition ceil_div_nat (a b : nat) : nat :=
  Nat.div (a + b - 1) b.

Definition pad_up_z (a b : Z) : Z :=
  (ceil_div_z a b * b)%Z.

(** ** 2. Exact IEEE-754 FP32 Bit Decoding to Typed NKI / Mosaic Literals *)

Section Fp32Decode.
Local Open Scope Z_scope.

Definition fp32_bits_to_nki_scalar (raw : Z) : option nki_scalar_val :=
  let sign := Z.testbit raw 31 in
  let exp  := Z.land (Z.shiftr raw 23) 255 in
  let frac := Z.land raw 8388607 in
  if (exp =? 0) && (frac =? 0) then
    Some (NsvInt 0)
  else if exp =? 255 then
    if frac =? 0 then
      Some (NsvSci (if sign then -1 else 1) 30)
    else None
  else if exp =? 0 then
    let sfrac := if sign then -frac else frac in
    Some (NsvRatio sfrac (Z.shiftl 1 149))
  else
    let sig := Z.shiftl 1 23 + frac in
    let ssig := if sign then -sig else sig in
    if 150 <=? exp then
      Some (NsvInt (Z.shiftl ssig (exp - 150)))
    else
      Some (NsvRatio ssig (Z.shiftl 1 (150 - exp))).

Definition fp32_bits_to_mosaic_float (raw : Z) : option mosaic_float :=
  if raw =? fp32_pos_zero then Some (MfltInt 0)
  else if raw =? fp32_neg_zero then Some (MfltInt 0)
  else if raw =? fp32_pos_one then Some (MfltInt 1)
  else if raw =? fp32_neg_one then Some (MfltInt (-1))
  else
    let sign := Z.testbit raw 31 in
    let exp  := Z.land (Z.shiftr raw 23) 255 in
    let frac := Z.land raw 8388607 in
    if exp =? 255 then
      if frac =? 0 then Some (MfltSci (if sign then -1 else 1) 30)
      else None
    else if (exp =? 0) && (frac =? 0) then
      Some (MfltInt 0)
    else
      let e2  := if exp =? 0 then -149 else exp - 150 in
      let sig := if exp =? 0 then frac else Z.shiftl 1 23 + frac in
      if 0 <=? e2 then
        let v := Z.shiftl sig e2 in
        Some (MfltInt (if sign then -v else v))
      else
        let e10 := ((e2 + 23) * 30103) / 100000 - 9 in
        let p10 := -e10 in
        let p2  := e2 + p10 in
        let num0 := if 0 <=? p10 then sig * Z.pow 5 p10 else sig in
        let den0 := if 0 <=? p10 then 1 else Z.pow 5 (-p10) in
        let num  := if 0 <=? p2 then Z.shiftl num0 p2 else num0 in
        let den  := if 0 <=? p2 then den0 else Z.shiftl den0 (-p2) in
        let m    := (num + den / 2) / den in
        Some (MfltSci (if sign then -m else m) e10).

Definition ratio_to_mosaic_float (num den : Z) : mosaic_float :=
  let scale12 : Z := 1000000000000 in
  let scaled : Z := (num * scale12 + den / 2) / den in
  MfltSci scaled (-12).

End Fp32Decode.

(** ** 3. Policy Gates & Premise Extraction Directly Over Lowered ASTs *)

Fixpoint nki_stmt_has_matmul (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_matmul s || go r end in
  match st with
  | NsMatmul _ _ _ _ _ _ | NsMatmulLoopStep _ _ _ _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Fixpoint nki_stmt_has_fp8_matmul (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_fp8_matmul s || go r end in
  match st with
  | NsMatmul _ _ _ _ _ true | NsMatmulLoopStep _ _ _ _ _ true => true
  | NsSbufAlloc _ _ _ NkiF8E4M3 _ | NsSbufAllocNd _ _ _ _ NkiF8E4M3 _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Fixpoint nki_stmt_has_lut (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_lut s || go r end in
  match st with
  | NsActivation _ _ op _ =>
      match op with
      | NkiActCopy | NkiActSquare => false
      | _ => true
      end
  | NsReciprocal _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Fixpoint nki_stmt_has_non_exact_ops (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_non_exact_ops s || go r end in
  match st with
  | NsMatmul _ _ _ _ _ _ | NsMatmulLoopStep _ _ _ _ _ _ => true
  | NsTranspose _ _ _ _ true => true
  | NsTensorReduce _ _ NkiAdd => true
  | NsReciprocal _ _ _ => true
  | NsActivation _ _ op _ =>
      match op with
      | NkiActCopy | NkiActSquare => false
      | _ => true
      end
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition nki_stmts_has_matmul (xs : list nki_stmt) : bool :=
  existsb nki_stmt_has_matmul xs.

Definition nki_stmts_has_fp8_matmul (xs : list nki_stmt) : bool :=
  nki_stmts_has_matmul xs && existsb nki_stmt_has_fp8_matmul xs.

Definition nki_stmts_has_bf16_matmul (xs : list nki_stmt) : bool :=
  nki_stmts_has_matmul xs && negb (existsb nki_stmt_has_fp8_matmul xs).

Definition nki_stmts_has_lut (xs : list nki_stmt) : bool :=
  existsb nki_stmt_has_lut xs.

Definition nki_policy_okb (pol : tile_numerical_policy) (stmts : list nki_stmt) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => negb (existsb nki_stmt_has_non_exact_ops stmts)
  end.

Definition nki_premises_for (pol : tile_numerical_policy) (stmts : list nki_stmt) : list string :=
  match pol with
  | TilePolicyExact => []
  | TilePolicyBounded =>
      (if nki_stmts_has_bf16_matmul stmts then ["trn_nc_matmul_bf16_conformance"] else []) ++
      (if nki_stmts_has_fp8_matmul stmts then ["trn2_nc_matmul_fp8_conformance"] else []) ++
      (if nki_stmts_has_lut stmts then ["trn_activation_conformance"] else [])
  end.

Fixpoint mosaic_stmt_has_mxu (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_mxu s || go r end in
  match st with
  | MsMatmul _ _ _ _ _ _ _ _ _ _ => true
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

Fixpoint mosaic_stmt_has_vpu_approx (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_vpu_approx s || go r end in
  match st with
  | MsVpuUnary _ _ _ _ op _ _ =>
      match op with
      | MunExp | MunTanh | MunRsqrt | MunReciprocal | MunSqrt => true
      | MunNeg | MunAbs | MunCastBf16 | MunCastF32 | MunCopy => false
      end
  | MsVpuBinary _ _ _ _ _ _ MbinDiv _ => true
  | MsVpuScalar _ _ _ MscDiv _ _ => true
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

Fixpoint mosaic_stmt_has_non_exact_ops (st : mosaic_stmt) {struct st} : bool :=
  let fix go (xs : list mosaic_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => mosaic_stmt_has_non_exact_ops s || go r end in
  match st with
  | MsMatmul _ _ _ _ _ _ _ _ _ _ => true
  | MsVpuReduce _ _ _ _ MredAdd _ _ _ => true
  | MsVpuUnary _ _ _ _ op _ _ =>
      match op with
      | MunExp | MunTanh | MunRsqrt | MunReciprocal | MunSqrt => true
      | MunNeg | MunAbs | MunCastBf16 | MunCastF32 | MunCopy => false
      end
  | MsVpuBinary _ _ _ _ _ _ MbinDiv _ => true
  | MsVpuScalar _ _ _ MscDiv _ _ => true
  | MsFor _ _ _ _ body => go body
  | _ => false
  end.

Definition mosaic_policy_okb (pol : tile_numerical_policy) (stmts : list mosaic_stmt) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => negb (existsb mosaic_stmt_has_non_exact_ops stmts)
  end.

Definition mosaic_premises_for (pol : tile_numerical_policy) (stmts : list mosaic_stmt) : list string :=
  match pol with
  | TilePolicyExact => []
  | TilePolicyBounded =>
      (if existsb mosaic_stmt_has_mxu stmts then ["tpu_mxu_bf16_conformance"] else []) ++
      (if existsb mosaic_stmt_has_vpu_approx stmts then ["tpu_vpu_conformance"] else [])
  end.

(** ** 4. Generic Scalar DAG Load Classification & Temp-Depth Analysis *)

Inductive dag_load_kind : Type :=
| DlkFull
| DlkSplitLo
| DlkSplitHi
| DlkRowBcast
| DlkColBcast.

Definition dag_load_kind_eqb (a b : dag_load_kind) : bool :=
  match a, b with
  | DlkFull, DlkFull | DlkSplitLo, DlkSplitLo | DlkSplitHi, DlkSplitHi
  | DlkRowBcast, DlkRowBcast | DlkColBcast, DlkColBcast => true
  | _, _ => false
  end.

Record dag_load_key : Type := mk_dag_load_key {
  dlk_buf : nat;
  dlk_fmt : floating_format;
  dlk_kind : dag_load_kind
}.

Definition dag_load_key_eqb (a b : dag_load_key) : bool :=
  Nat.eqb (dlk_buf a) (dlk_buf b) && dag_load_kind_eqb (dlk_kind a) (dlk_kind b).

Fixpoint dedup_load_keys (xs : list dag_load_key) : list dag_load_key :=
  match xs with
  | [] => []
  | k :: rest =>
      if existsb (dag_load_key_eqb k) rest then dedup_load_keys rest
      else k :: dedup_load_keys rest
  end.

(** Classify an [SELoad] affine index for elementwise / epilogue / scan contexts. *)
Definition classify_load_index
    (is_2d split_half : bool) (n_dim : Z) (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (c, terms) =>
      if negb is_2d then DlkFull
      else if split_half then
        match terms with
        | [(_, k1); (_, k2)] =>
            if Z.eqb c n_dim && (Z.eqb k1 (2 * n_dim)%Z || Z.eqb k2 (2 * n_dim)%Z) then DlkSplitHi
            else if Z.eqb c 0%Z && (Z.eqb k1 (2 * n_dim)%Z || Z.eqb k2 (2 * n_dim)%Z) then DlkSplitLo
            else DlkFull
        | [(_, _)] => DlkRowBcast
        | _ => DlkFull
        end
      else
        match terms with
        | [(_, _)] => DlkRowBcast
        | _ => DlkFull
        end
  end.

(** Classify a load index inside [BoundAffineScan] ([(D, L)], [(D, S)], or [(S, L)]). *)
Definition classify_scan_load_index
    (d_dim s_dim l_dim : Z) (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (_, terms) =>
      match terms with
      | [(_, k1); (_, k2)] =>
          if Z.eqb k1 l_dim || Z.eqb k2 l_dim then DlkFull
          else if Z.eqb k1 s_dim || Z.eqb k2 s_dim then DlkColBcast
          else DlkFull
      | [(_, _)] => DlkRowBcast
      | _ => DlkFull
      end
  end.

Fixpoint collect_expr_loads_raw (clf : index_expr -> dag_load_kind) (e : bound_scalar_expr)
    : list dag_load_key :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ => []
  | SELoad b fmt idx => [mk_dag_load_key b fmt (clf idx)]
  | SEConvert _ _ _ x | SEUnary _ x => collect_expr_loads_raw clf x
  | SEBinary _ a b => collect_expr_loads_raw clf a ++ collect_expr_loads_raw clf b
  | SEFma a b c =>
      collect_expr_loads_raw clf a ++ collect_expr_loads_raw clf b ++ collect_expr_loads_raw clf c
  | SESelect _ y n => collect_expr_loads_raw clf y ++ collect_expr_loads_raw clf n
  end.

Fixpoint collect_expr_param_floats_raw (e : bound_scalar_expr) : list nat :=
  match e with
  | SEParamFloat p _ => [p]
  | SEConstF _ _ | SECarry _ | SELoad _ _ _ => []
  | SEConvert _ _ _ x | SEUnary _ x => collect_expr_param_floats_raw x
  | SEBinary _ a b => collect_expr_param_floats_raw a ++ collect_expr_param_floats_raw b
  | SEFma a b c =>
      collect_expr_param_floats_raw a ++ collect_expr_param_floats_raw b ++ collect_expr_param_floats_raw c
  | SESelect _ y n => collect_expr_param_floats_raw y ++ collect_expr_param_floats_raw n
  end.

Fixpoint expr_temp_need (e : bound_scalar_expr) : nat :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ | SELoad _ _ _ => 1%nat
  | SEConvert _ _ _ x => expr_temp_need x
  | SEUnary UnaryAbs x => Nat.max 2%nat (expr_temp_need x)
  | SEUnary UnarySilu x => Nat.max 2%nat (expr_temp_need x)
  | SEUnary _ x => expr_temp_need x
  | SEBinary _ a b => Nat.max (expr_temp_need a) (S (expr_temp_need b))
  | SEFma a b c => Nat.max (expr_temp_need a) (Nat.max (S (expr_temp_need b)) (S (expr_temp_need c)))
  | SESelect _ y n => Nat.max (expr_temp_need y) (S (expr_temp_need n))
  end.

Definition unwrap_cast_expr (e : bound_scalar_expr) : bound_scalar_expr :=
  match e with
  | SEConvert _ _ _ x => x
  | _ => e
  end.

Definition expr_is_trivial_carry (cid : nat) (e : bound_scalar_expr) : bool :=
  match unwrap_cast_expr e with
  | SECarry c => Nat.eqb c cid
  | _ => false
  end.

(** Extract optional constant scale from [dot * scale] or [scale * dot] (possibly wrapped in causal mask). *)
Definition extract_epilogue_scale (dot_id : nat) (e : bound_scalar_expr) : option Z :=
  let e0 := unwrap_cast_expr e in
  let inner :=
    match e0 with
    | SESelect _ yes _ => unwrap_cast_expr yes
    | _ => e0
    end in
  match inner with
  | SEBinary BinMul (SECarry c) (SEConstF Binary32 s)
  | SEBinary BinMul (SEConstF Binary32 s) (SECarry c) =>
      if Nat.eqb c dot_id then Some s else None
  | _ => None
  end.

(** ** 5. NKI SBUF Bump Allocator & Typed AST Builder Helpers *)

Record nki_sbuf_builder : Type := mk_nsb {
  nsb_next_id : nat;
  nsb_next_f_off : Z;
  nsb_allocs_rev : list nki_stmt;
  nsb_frees_rev : list nki_stmt
}.

Definition nsb_init : nki_sbuf_builder :=
  mk_nsb 0%nat 0%Z [] [].

Definition align64_z (n : Z) : Z :=
  (((n + 63) / 64) * 64)%Z.

Definition nsb_alloc (st : nki_sbuf_builder) (var : string) (p_len f_elems : nat)
    (dt : nki_dtype) (zeroed : bool) : nat * nki_sbuf_builder :=
  let bid := nsb_next_id st in
  let f_bytes := (Z.of_nat f_elems * nki_dtype_bytes dt)%Z in
  let rect := {| sbuf_p_start := 0%Z;
                 sbuf_p_len := Z.of_nat p_len;
                 sbuf_f_byte_start := nsb_next_f_off st;
                 sbuf_f_byte_len := f_bytes |} in
  let step := align64_z (Z.max 64%Z f_bytes) in
  (bid, mk_nsb (S bid) (nsb_next_f_off st + step)%Z
               (NsSbufAlloc bid var rect dt zeroed :: nsb_allocs_rev st)
               (NsSbufFree bid :: nsb_frees_rev st)).

Definition nsb_alloc_nd (st : nki_sbuf_builder) (var : string) (p_len : nat)
    (f_dims : list nat) (dt : nki_dtype) (zeroed : bool) : nat * nki_sbuf_builder :=
  let bid := nsb_next_id st in
  let f_bytes := (Z.of_nat (nat_list_prod f_dims) * nki_dtype_bytes dt)%Z in
  let rect := {| sbuf_p_start := 0%Z;
                 sbuf_p_len := Z.of_nat p_len;
                 sbuf_f_byte_start := nsb_next_f_off st;
                 sbuf_f_byte_len := f_bytes |} in
  let step := align64_z (Z.max 64%Z f_bytes) in
  (bid, mk_nsb (S bid) (nsb_next_f_off st + step)%Z
               (NsSbufAllocNd bid var rect f_dims dt zeroed :: nsb_allocs_rev st)
               (NsSbufFree bid :: nsb_frees_rev st)).

Fixpoint nsb_alloc_temps_aux (st : nki_sbuf_builder) (idx count p_len f_elems : nat)
    : list (nat * string) * nki_sbuf_builder :=
  match count with
  | 0%nat => ([], st)
  | S c' =>
      let v := tmp_var idx in
      let '(bid, st1) := nsb_alloc st v p_len f_elems NkiF32 false in
      let '(rest, st2) := nsb_alloc_temps_aux st1 (S idx) c' p_len f_elems in
      ((bid, v) :: rest, st2)
  end.

Definition nsb_finish (st : nki_sbuf_builder) (pre_stmts body_stmts : list nki_stmt) : list nki_stmt :=
  rev (nsb_allocs_rev st) ++ pre_stmts ++ body_stmts ++ nsb_frees_rev st.

Definition nki_ref2 (v : string) (r0 r1 c0 c1 : nki_index_expr) : nki_tensor_ref :=
  mk_nki_tensor_ref v [NdsRange r0 r1; NdsRange c0 c1].

Definition nki_ref3_idx (v : string) (b0 r0 r1 c0 c1 : nki_index_expr) : nki_tensor_ref :=
  mk_nki_tensor_ref v [NdsIndex b0; NdsRange r0 r1; NdsRange c0 c1].

Definition nki_ref3_mid (v : string) (r0 r1 mid c0 c1 : nki_index_expr) : nki_tensor_ref :=
  mk_nki_tensor_ref v [NdsRange r0 r1; NdsIndex mid; NdsRange c0 c1].

Definition nki_ref4_idx (v : string) (b0 h0 r0 r1 c0 c1 : nki_index_expr) : nki_tensor_ref :=
  mk_nki_tensor_ref v [NdsIndex b0; NdsIndex h0; NdsRange r0 r1; NdsRange c0 c1].

Definition nki_dual_drain_flag (sched : tile_schedule_spec) (bank : Z) : bool :=
  match tss_dual_engine_split sched with
  | Some sp => negb (bank <? sp)%Z
  | None => false
  end.

Definition nki_bin_alu (op : bound_binary_op) : option nki_alu_op :=
  match op with
  | BinAdd => Some NkiAdd
  | BinSub => Some NkiSub
  | BinMul => Some NkiMul
  | BinMax => Some NkiMax
  | BinMin => Some NkiMin
  | BinDiv => None
  end.

Definition nki_alu_se_okb (op : nki_alu_op) : bool :=
  match op with
  | NkiAdd | NkiSub | NkiMul => true
  | NkiMax | NkiMin => false
  end.

(** ** 6. Generic [bound_scalar_expr] DAG Codegen for NKI *)

Record nki_dag_env : Type := mk_nki_dag_env {
  nde_use_se : bool;
  nde_fuse_exp : bool;
  nde_clf : index_expr -> dag_load_kind;
  nde_loads : list (dag_load_key * string);
  nde_carries : list (nat * string);
  nde_temps : list (nat * string)
}.

Definition nde_lookup_load (env : nki_dag_env) (k : dag_load_key) : option string :=
  option_map snd (find (fun p => dag_load_key_eqb (fst p) k) (nde_loads env)).

Definition nde_lookup_carry (env : nki_dag_env) (cid : nat) : option string :=
  env_find (nde_carries env) cid.

Definition nde_temp (env : nki_dag_env) (slot : nat) : option (nat * string) :=
  nth_error (nde_temps env) slot.

Definition nki_expr_as_scalar (env : nki_dag_env) (e : bound_scalar_expr) : option nki_scalar_val :=
  match unwrap_cast_expr e with
  | SEConstF Binary32 raw => fp32_bits_to_nki_scalar raw
  | SEParamFloat p _ => Some (NsvTensor (nki_var_ref (scalar_param_var p)))
  | SELoad b fmt idx =>
      let k := mk_dag_load_key b fmt (nde_clf env idx) in
      match dlk_kind k with
      | DlkColBcast =>
          option_map (fun v => NsvTensor (nki_var_ref v)) (nde_lookup_load env k)
      | _ => None
      end
  | _ => None
  end.

Definition nki_expr_as_direct_tile (env : nki_dag_env) (e : bound_scalar_expr) : option string :=
  match unwrap_cast_expr e with
  | SECarry cid => nde_lookup_carry env cid
  | SELoad b fmt idx =>
      let k := mk_dag_load_key b fmt (nde_clf env idx) in
      match dlk_kind k with
      | DlkColBcast => None
      | _ => nde_lookup_load env k
      end
  | _ => None
  end.

Fixpoint compile_expr_nki (env : nki_dag_env) (slot : nat) (e : bound_scalar_expr)
    : option (list nki_stmt) :=
  match nde_temp env slot with
  | None => None
  | Some (dst_id, dst_v) =>
      let dst := nki_var_ref dst_v in
      let use_se := nde_use_se env in
      match e with
      | SEConstF Binary32 raw =>
          match fp32_bits_to_nki_scalar raw with
          | Some sv =>
              if Z.eqb raw fp32_pos_zero || Z.eqb raw fp32_neg_zero then
                Some [NsSbufZero dst_id dst_v]
              else
                Some [NsSbufZero dst_id dst_v;
                      NsTensorScalar dst dst NkiAdd sv None use_se]
          | None => None
          end
      | SEConstF _ _ => None
      | SEParamFloat p _ =>
          Some [NsSbufZero dst_id dst_v;
                NsTensorScalar dst dst NkiAdd (NsvTensor (nki_var_ref (scalar_param_var p))) None use_se]
      | SECarry cid =>
          match nde_lookup_carry env cid with
          | Some cv => Some [NsSbufCopy dst (nki_var_ref cv)]
          | None => None
          end
      | SELoad b fmt idx =>
          let k := mk_dag_load_key b fmt (nde_clf env idx) in
          match nde_lookup_load env k with
          | Some lv =>
              match dlk_kind k with
              | DlkColBcast =>
                  Some [NsSbufZero dst_id dst_v;
                        NsTensorScalar dst dst NkiAdd (NsvTensor (nki_var_ref lv)) None false]
              | _ => Some [NsSbufCopy dst (nki_var_ref lv)]
              end
          | None => None
          end
      | SEConvert _ _ _ x => compile_expr_nki env slot x
      | SEUnary op x =>
          match compile_expr_nki env slot x with
          | None => None
          | Some sx =>
              match op with
              | UnaryNeg =>
                  Some (sx ++ [NsTensorScalar dst dst NkiMul (NsvInt (-1)%Z) None use_se])
              | UnaryAbs =>
                  match nde_temp env (S slot) with
                  | Some (_, tv) =>
                      let tr := nki_var_ref tv in
                      Some (sx ++ [NsTensorScalar tr dst NkiMul (NsvInt (-1)%Z) None use_se;
                                   NsTensorBinary dst dst tr NkiMax])
                  | None => None
                  end
              | UnarySqrt => Some (sx ++ [NsActivation dst dst NkiActSqrt None])
              | UnaryRsqrt => Some (sx ++ [NsActivation dst dst NkiActRsqrt None])
              | UnaryExp => Some (sx ++ [NsActivation dst dst NkiActExp None])
              | UnaryExpScaled s_bits =>
                  match fp32_bits_to_nki_scalar s_bits with
                  | Some sv =>
                      if nde_fuse_exp env then
                        Some (sx ++ [NsActivation dst dst NkiActExp (Some sv)])
                      else
                        Some (sx ++ [NsTensorScalar dst dst NkiMul sv None use_se;
                                     NsActivation dst dst NkiActExp None])
                  | None => None
                  end
              | UnaryTanh => Some (sx ++ [NsActivation dst dst NkiActTanh None])
              | UnaryRecip => Some (sx ++ [NsReciprocal dst dst (negb use_se)])
              | UnarySilu => Some (sx ++ [NsActivation dst dst NkiActSilu None])
              | UnaryLog | UnaryLog1p | UnaryErf => None
              end
          end
      | SEBinary BinDiv a b =>
          match nde_temp env (S slot), compile_expr_nki env slot a, compile_expr_nki env (S slot) b with
          | Some (_, bv), Some sa, Some sb =>
              let br := nki_var_ref bv in
              Some (sa ++ sb ++ [NsReciprocal br br (negb use_se);
                                 NsTensorBinary dst dst br NkiMul])
          | _, _, _ => None
          end
      | SEBinary op a b =>
          match nki_bin_alu op with
          | None => None
          | Some alu =>
              let se_here := use_se && nki_alu_se_okb alu in
              match nki_expr_as_scalar env b with
              | Some sv =>
                  match compile_expr_nki env slot a with
                  | Some sa => Some (sa ++ [NsTensorScalar dst dst alu sv None se_here])
                  | None => None
                  end
              | None =>
                  let comm := match op with BinAdd | BinMul | BinMax | BinMin => true | _ => false end in
                  match if comm then nki_expr_as_scalar env a else None with
                  | Some sv =>
                      match compile_expr_nki env slot b with
                      | Some sb => Some (sb ++ [NsTensorScalar dst dst alu sv None se_here])
                      | None => None
                      end
                  | None =>
                      match op, nki_expr_as_scalar env a with
                      | BinSub, Some sv =>
                          match compile_expr_nki env slot b with
                          | Some sb =>
                              Some (sb ++ [NsTensorScalar dst dst NkiMul (NsvInt (-1)%Z)
                                             (Some (NkiAdd, sv)) use_se])
                          | None => None
                          end
                      | _, _ =>
                          match nki_expr_as_direct_tile env b with
                          | Some bv =>
                              match compile_expr_nki env slot a with
                              | Some sa => Some (sa ++ [NsTensorBinary dst dst (nki_var_ref bv) alu])
                              | None => None
                              end
                          | None =>
                              match nde_temp env (S slot),
                                    compile_expr_nki env slot a,
                                    compile_expr_nki env (S slot) b with
                              | Some (_, bv), Some sa, Some sb =>
                                  Some (sa ++ sb ++ [NsTensorBinary dst dst (nki_var_ref bv) alu])
                              | _, _, _ => None
                              end
                          end
                      end
                  end
              end
          end
      | SEFma a b c =>
          match nde_temp env (S slot),
                compile_expr_nki env slot a,
                compile_expr_nki env (S slot) b,
                compile_expr_nki env (S slot) c with
          | Some (_, tv), Some sa, Some sb, Some sc =>
              let tr := nki_var_ref tv in
              Some (sa ++ sb ++ [NsTensorBinary dst dst tr NkiMul] ++
                    sc ++ [NsTensorBinary dst dst tr NkiAdd])
          | _, _, _, _ => None
          end
      | SESelect _ _ _ => None
      end
  end.

(** ** 7. NKI Single-Stage Lowerers *)

Definition nki_tile_load_2d (bid : nat) (sbuf_v hbm_v : string)
    (tile_p tile_f : Z) (r0 r_cur c0 c_cur : nki_index_expr)
    (batch_prefix : list nki_dim_slice) : nki_stmt :=
  let s_slice := nki_ref2 sbuf_v (NixConst 0%Z) r_cur (NixConst 0%Z) c_cur in
  let h_slice := mk_nki_tensor_ref hbm_v
    (batch_prefix ++ [NdsRange r0 (NixAdd r0 r_cur); NdsRange c0 (NixAdd c0 c_cur)]) in
  let h_full := mk_nki_tensor_ref hbm_v
    (batch_prefix ++ [NdsRange r0 (NixAdd r0 (NixConst tile_p));
                      NdsRange c0 (NixAdd c0 (NixConst tile_f))]) in
  NsIfGuard
    (NcondOr (NcondCmp NcmpLt r_cur (NixConst tile_p))
             (NcondCmp NcmpLt c_cur (NixConst tile_f)))
    [NsSbufZero bid sbuf_v; NsDmaLoad s_slice h_slice]
    [NsDmaLoad (nki_var_ref sbuf_v) h_full].

Definition nki_tile_load_row1 (bid : nat) (sbuf_v hbm_v : string)
    (tile_f : Z) (row_idx c0 c_cur : nki_index_expr) : nki_stmt :=
  let s_slice := nki_ref2 sbuf_v (NixConst 0%Z) (NixConst 1%Z) (NixConst 0%Z) c_cur in
  let h_slice := nki_ref2 hbm_v row_idx (NixAdd row_idx (NixConst 1%Z)) c0 (NixAdd c0 c_cur) in
  let h_full := nki_ref2 hbm_v row_idx (NixAdd row_idx (NixConst 1%Z)) c0 (NixAdd c0 (NixConst tile_f)) in
  NsIfGuard
    (NcondCmp NcmpLt c_cur (NixConst tile_f))
    [NsSbufZero bid sbuf_v; NsDmaLoad s_slice h_slice]
    [NsDmaLoad (nki_var_ref sbuf_v) h_full].

Definition nki_tile_load_col1 (bid : nat) (sbuf_v hbm_v : string)
    (tile_p : Z) (r0 r_cur col_idx : nki_index_expr) : nki_stmt :=
  let s_slice := nki_ref2 sbuf_v (NixConst 0%Z) r_cur (NixConst 0%Z) (NixConst 1%Z) in
  let h_slice := nki_ref2 hbm_v r0 (NixAdd r0 r_cur) col_idx (NixAdd col_idx (NixConst 1%Z)) in
  let h_full := nki_ref2 hbm_v r0 (NixAdd r0 (NixConst tile_p)) col_idx (NixAdd col_idx (NixConst 1%Z)) in
  NsIfGuard
    (NcondCmp NcmpLt r_cur (NixConst tile_p))
    [NsSbufZero bid sbuf_v; NsDmaLoad s_slice h_slice]
    [NsDmaLoad (nki_var_ref sbuf_v) h_full].

Definition nki_fill_const (bid : nat) (var : string) (sv : nki_scalar_val) : list nki_stmt :=
  [NsSbufZero bid var;
   NsTensorScalar (nki_var_ref var) (nki_var_ref var) NkiAdd sv None false].

Definition nki_fill_slice_const (r : nki_tensor_ref) (sv : nki_scalar_val) : nki_stmt :=
  NsTensorScalar r r NkiMul (NsvInt 0%Z) (Some (NkiAdd, sv)) false.

(** Helper: allocate & load all extra DAG loads for elementwise / epilogue. *)
Record nki_loaded_buf : Type := mk_nlb {
  nlb_key : dag_load_key;
  nlb_sbuf_id : nat;
  nlb_sbuf_var : string;
  nlb_row_id_opt : option (nat * string)
}.

Fixpoint nki_alloc_dag_loads (sb : nki_sbuf_builder) (idx tile_p tile_f : nat)
    (keys : list dag_load_key) : list nki_loaded_buf * nki_sbuf_builder :=
  match keys with
  | [] => ([], sb)
  | k :: rest =>
      match dlk_kind k with
      | DlkRowBcast =>
          let rv := String.append "rb_" (normalized_natural idx) in
          let bv := load_var idx in
          let '(rid, sb1) := nsb_alloc sb rv 1%nat tile_f NkiF32 false in
          let '(bid, sb2) := nsb_alloc sb1 bv 128%nat tile_f NkiF32 false in
          let '(more, sb3) := nki_alloc_dag_loads sb2 (S idx) tile_p tile_f rest in
          (mk_nlb k bid bv (Some (rid, rv)) :: more, sb3)
      | DlkColBcast =>
          let cv := load_var idx in
          let '(cid, sb1) := nsb_alloc sb cv tile_p 1%nat NkiF32 false in
          let '(more, sb2) := nki_alloc_dag_loads sb1 (S idx) tile_p tile_f rest in
          (mk_nlb k cid cv None :: more, sb2)
      | _ =>
          let lv := load_var idx in
          let '(lid, sb1) := nsb_alloc sb lv tile_p tile_f NkiF32 false in
          let '(more, sb2) := nki_alloc_dag_loads sb1 (S idx) tile_p tile_f rest in
          (mk_nlb k lid lv None :: more, sb2)
      end
  end.

Definition nki_emit_dag_load_stmts (st : bound_pipeline_stage)
    (tile_p tile_f : nat) (half_d : Z)
    (r0 r_cur c0 c_cur : nki_index_expr) (col_idx_for_colbcast row_idx_for_rowbcast : nki_index_expr)
    (batch_prefix : list nki_dim_slice)
    (lbs : list nki_loaded_buf) : option (list nki_stmt) :=
  let emit_one lb :=
    match stage_buf st (dlk_buf (nlb_key lb)) with
    | None => None
    | Some hbm_id =>
        let hv := buf_var hbm_id in
        match dlk_kind (nlb_key lb), nlb_row_id_opt lb with
        | DlkFull, _ =>
            Some [nki_tile_load_2d (nlb_sbuf_id lb) (nlb_sbuf_var lb) hv
                    (Z.of_nat tile_p) (Z.of_nat tile_f) r0 r_cur c0 c_cur batch_prefix]
        | DlkSplitLo, _ =>
            Some [nki_tile_load_2d (nlb_sbuf_id lb) (nlb_sbuf_var lb) hv
                    (Z.of_nat tile_p) (Z.of_nat tile_f) r0 r_cur c0 c_cur batch_prefix]
        | DlkSplitHi, _ =>
            Some [nki_tile_load_2d (nlb_sbuf_id lb) (nlb_sbuf_var lb) hv
                    (Z.of_nat tile_p) (Z.of_nat tile_f) r0 r_cur
                    (NixAdd (NixConst half_d) c0) c_cur batch_prefix]
        | DlkRowBcast, Some (rid, rv) =>
            Some [nki_tile_load_row1 rid rv hv (Z.of_nat tile_f) row_idx_for_rowbcast c0 c_cur;
                  NsStreamShuffleBcastRow (nlb_sbuf_var lb) rv tile_f]
        | DlkColBcast, _ =>
            Some [nki_tile_load_col1 (nlb_sbuf_id lb) (nlb_sbuf_var lb) hv
                    (Z.of_nat tile_p) r0 r_cur col_idx_for_colbcast]
        | _, _ => None
        end
    end in
  option_map (@List.concat nki_stmt) (map_option emit_one lbs).

(** *** 7.1 NKI Contraction Lowerer (GEMM / 2x2 Superblock / Transposed / BMM / LNC=2 / FP8 Double-Row / Generic Epilogue) *)

Definition build_nki_contraction_2x2 (gen : trn_nc_gen) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let tn : nat := if (n mod 1024 =? 0)%Z then 512%nat else 128%nat in
      let tn_z : Z := Z.of_nat tn in
      let tn2_z : Z := (2 * tn_z)%Z in
      let out_dt := floating_to_nki_dtype (bc_out_dtype c) in
      let lhs_tr := bc_lhs_transposed c in
      let sb0 := nsb_init in
      let '(id_ar0, sb1) := if lhs_tr then (0%nat, sb0) else nsb_alloc sb0 "a_raw_0" 128%nat 128%nat NkiBF16 false in
      let '(id_ar1, sb2) := if lhs_tr then (0%nat, sb1) else nsb_alloc sb1 "a_raw_1" 128%nat 128%nat NkiBF16 false in
      let '(id_at0, sb3) := nsb_alloc sb2 "a_t_0" 128%nat 128%nat NkiBF16 false in
      let '(id_at1, sb4) := nsb_alloc sb3 "a_t_1" 128%nat 128%nat NkiBF16 false in
      let '(id_b0,  sb5) := nsb_alloc sb4 "b_0" 128%nat tn NkiBF16 false in
      let '(id_b1,  sb6) := nsb_alloc sb5 "b_1" 128%nat tn NkiBF16 false in
      let '(id_c00, sb7) := nsb_alloc sb6 "c_sbuf_00" 128%nat tn out_dt false in
      let '(id_c01, sb8) := nsb_alloc sb7 "c_sbuf_01" 128%nat tn out_dt false in
      let '(id_c10, sb9) := nsb_alloc sb8 "c_sbuf_10" 128%nat tn out_dt false in
      let '(id_c11, sb10) := nsb_alloc sb9 "c_sbuf_11" 128%nat tn out_dt false in
      let pre := [
        NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
        NsPsumAlloc 0%Z "psum_00" 128%nat tn;
        NsPsumAlloc 1%Z "psum_01" 128%nat tn;
        NsPsumAlloc 2%Z "psum_10" 128%nat tn;
        NsPsumAlloc 3%Z "psum_11" 128%nat tn
      ] ++ (if lhs_tr then [] else [NsPsumAlloc 4%Z "t_psum" 128%nat 128%nat]) in
      let lv := buf_var lb in let rv := buf_var rb in
      let m0 := NixVar "m0" in let m1 := NixVar "m1" in
      let n0 := NixVar "n0" in let n1 := NixVar "n1" in
      let k0 := NixVar "k0" in
      let load_a_stmts :=
        if lhs_tr then [
          NsDmaLoad (nki_var_ref "a_t_0") (nki_ref2 lv k0 (NixAdd k0 (NixConst 128%Z)) m0 (NixAdd m0 (NixConst 128%Z)));
          NsDmaLoad (nki_var_ref "a_t_1") (nki_ref2 lv k0 (NixAdd k0 (NixConst 128%Z)) m1 (NixAdd m1 (NixConst 128%Z)))
        ] else [
          NsDmaLoad (nki_var_ref "a_raw_0") (nki_ref2 lv m0 (NixAdd m0 (NixConst 128%Z)) k0 (NixAdd k0 (NixConst 128%Z)));
          NsTranspose 4%Z "t_psum" "a_t_0" "a_raw_0" true;
          NsDmaLoad (nki_var_ref "a_raw_1") (nki_ref2 lv m1 (NixAdd m1 (NixConst 128%Z)) k0 (NixAdd k0 (NixConst 128%Z)));
          NsTranspose 4%Z "t_psum" "a_t_1" "a_raw_1" true
        ] in
      let k_body := [
        NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z))
      ] ++ load_a_stmts ++ [
        NsDmaLoad (nki_var_ref "b_0") (nki_ref2 rv k0 (NixAdd k0 (NixConst 128%Z)) n0 (NixAdd n0 (NixConst tn_z)));
        NsDmaLoad (nki_var_ref "b_1") (nki_ref2 rv k0 (NixAdd k0 (NixConst 128%Z)) n1 (NixAdd n1 (NixConst tn_z)));
        NsMatmulLoopStep 0%Z "ki" "psum_00" "a_t_0" "b_0" false;
        NsMatmulLoopStep 1%Z "ki" "psum_01" "a_t_0" "b_1" false;
        NsMatmulLoopStep 2%Z "ki" "psum_10" "a_t_1" "b_0" false;
        NsMatmulLoopStep 3%Z "ki" "psum_11" "a_t_1" "b_1" false
      ] in
      let body := [
        NsFor "mg" (NixConst (m / 256)%Z) [
          NsLetIndex "m0" (NixMul (NixVar "mg") (NixConst 256%Z));
          NsLetIndex "m1" (NixAdd (NixVar "m0") (NixConst 128%Z));
          NsFor "ng" (NixConst (n / tn2_z)%Z) [
            NsLetIndex "n0" (NixMul (NixVar "ng") (NixConst tn2_z));
            NsLetIndex "n1" (NixAdd (NixVar "n0") (NixConst tn_z));
            NsFor "ki" (NixConst (k / 128)%Z) k_body;
            NsPsumDrain 0%Z "c_sbuf_00" "psum_00" (nki_dual_drain_flag sched 0%Z);
            NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 (NixConst 128%Z)) n0 (NixAdd n0 (NixConst tn_z))) (nki_var_ref "c_sbuf_00");
            NsPsumDrain 1%Z "c_sbuf_01" "psum_01" (nki_dual_drain_flag sched 1%Z);
            NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 (NixConst 128%Z)) n1 (NixAdd n1 (NixConst tn_z))) (nki_var_ref "c_sbuf_01");
            NsPsumDrain 2%Z "c_sbuf_10" "psum_10" (nki_dual_drain_flag sched 2%Z);
            NsDmaStore (nki_ref2 "out_hbm" m1 (NixAdd m1 (NixConst 128%Z)) n0 (NixAdd n0 (NixConst tn_z))) (nki_var_ref "c_sbuf_10");
            NsPsumDrain 3%Z "c_sbuf_11" "psum_11" (nki_dual_drain_flag sched 3%Z);
            NsDmaStore (nki_ref2 "out_hbm" m1 (NixAdd m1 (NixConst 128%Z)) n1 (NixAdd n1 (NixConst tn_z))) (nki_var_ref "c_sbuf_11")
          ]
        ]
      ] in
      let nk := mk_nki_kernel sym [lv; rv] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb10 pre body) in
      Some (nk, [], [lb; rb; ob], [ob])
  | _, _, _ => None
  end.

Definition build_nki_contraction_dual_engine (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let out_dt := floating_to_nki_dtype (bc_out_dtype c) in
      let sb0 := nsb_init in
      let '(id_ar, sb1) := nsb_alloc sb0 "a_raw" 128%nat 128%nat NkiBF16 false in
      let '(id_at, sb2) := nsb_alloc sb1 "a_t" 128%nat 128%nat NkiBF16 false in
      let '(id_b0, sb3) := nsb_alloc sb2 "b_0" 128%nat 64%nat NkiBF16 false in
      let '(id_b1, sb4) := nsb_alloc sb3 "b_1" 128%nat 64%nat NkiBF16 false in
      let '(id_c0, sb5) := nsb_alloc sb4 "c_sbuf_0" 128%nat 64%nat out_dt false in
      let '(id_c1, sb6) := nsb_alloc sb5 "c_sbuf_1" 128%nat 64%nat out_dt false in
      let pre := [
        NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
        NsPsumAlloc 0%Z "psum_0" 128%nat 64%nat;
        NsPsumAlloc 1%Z "psum_1" 128%nat 64%nat;
        NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
      ] in
      let lv := buf_var lb in let rv := buf_var rb in
      let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
      let n0 := NixVar "n0" in let n1 := NixVar "n1" in
      let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
      let k_body := [
        NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
        NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
        nki_tile_load_2d id_ar "a_raw" lv 128%Z 128%Z m0 m_cur k0 k_cur [];
        NsTranspose 7%Z "t_psum" "a_t" "a_raw" true;
        nki_tile_load_2d id_b0 "b_0" rv 128%Z 64%Z k0 k_cur n0 (NixConst 64%Z) [];
        nki_tile_load_2d id_b1 "b_1" rv 128%Z 64%Z k0 k_cur n1 (NixConst 64%Z) [];
        NsMatmulLoopStep 0%Z "ki" "psum_0" "a_t" "b_0" false;
        NsMatmulLoopStep 1%Z "ki" "psum_1" "a_t" "b_1" false
      ] in
      let body := [
        NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
          NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
          NsFor "ni" (NixConst (n / 128)%Z) [
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst 128%Z));
            NsLetIndex "n1" (NixAdd n0 (NixConst 64%Z));
            NsFor "ki" (NixConst (ceil_div_z k 128%Z)) k_body;
            NsPsumDrain 0%Z "c_sbuf_0" "psum_0" false;
            NsPsumDrain 1%Z "c_sbuf_1" "psum_1" true;
            NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 (NixConst 64%Z)))
                       (nki_ref2 "c_sbuf_0" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 64%Z));
            NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n1 (NixAdd n1 (NixConst 64%Z)))
                       (nki_ref2 "c_sbuf_1" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 64%Z))
          ]
        ]
      ] in
      let nk := mk_nki_kernel sym [lv; rv] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb6 pre body) in
      Some (nk, [], [lb; rb; ob], [ob])
  | _, _, _ => None
  end.

Definition build_nki_fp8_double_row_gemm (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_n_z := Z.of_nat tile_n in
      let out_dt := floating_to_nki_dtype (bc_out_dtype c) in
      let sb0 := nsb_init in
      let '(id_ar_lo, sb1) := nsb_alloc sb0 "a_raw_lo" 128%nat 128%nat NkiF8E4M3 false in
      let '(id_ar_hi, sb2) := nsb_alloc sb1 "a_raw_hi" 128%nat 128%nat NkiF8E4M3 false in
      let '(id_at_tmp, sb3) := nsb_alloc sb2 "a_t_tmp" 128%nat 128%nat NkiF8E4M3 false in
      let '(id_at, sb4) := nsb_alloc_nd sb3 "a_t" 128%nat [2%nat; 128%nat] NkiF8E4M3 false in
      let '(id_b, sb5) := nsb_alloc_nd sb4 "b_tile" 128%nat [2%nat; tile_n] NkiF8E4M3 false in
      let '(id_c, sb6) := nsb_alloc sb5 "c_sbuf" 128%nat tile_n out_dt false in
      let pre := [
        NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
        NsPsumAlloc 0%Z "c_psum" 128%nat tile_n;
        NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
      ] in
      let lv := buf_var lb in let rv := buf_var rb in
      let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
      let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
      let k0 := NixVar "k0" in let k_lo := NixVar "k_lo" in let k_hi := NixVar "k_hi" in
      let load_a_lo :=
        if bc_lhs_transposed c then
          [NsDmaLoad (nki_ref3_mid "a_t" (NixConst 0%Z) k_lo (NixConst 0%Z) (NixConst 0%Z) m_cur)
                     (nki_ref2 lv k0 (NixAdd k0 k_lo) m0 (NixAdd m0 m_cur))]
        else
          [NsSbufZero id_ar_lo "a_raw_lo";
           NsDmaLoad (nki_ref2 "a_raw_lo" (NixConst 0%Z) m_cur (NixConst 0%Z) k_lo)
                     (nki_ref2 lv m0 (NixAdd m0 m_cur) k0 (NixAdd k0 k_lo));
           NsTranspose 7%Z "t_psum" "a_t_tmp" "a_raw_lo" true;
           NsSbufCopy (nki_ref3_mid "a_t" (NixConst 0%Z) (NixConst 128%Z) (NixConst 0%Z) (NixConst 0%Z) (NixConst 128%Z))
                      (nki_var_ref "a_t_tmp")] in
      let load_a_hi :=
        if bc_lhs_transposed c then
          [NsDmaLoad (nki_ref3_mid "a_t" (NixConst 0%Z) k_hi (NixConst 1%Z) (NixConst 0%Z) m_cur)
                     (nki_ref2 lv (NixAdd k0 (NixConst 128%Z)) (NixAdd (NixAdd k0 (NixConst 128%Z)) k_hi) m0 (NixAdd m0 m_cur))]
        else
          [NsSbufZero id_ar_hi "a_raw_hi";
           NsDmaLoad (nki_ref2 "a_raw_hi" (NixConst 0%Z) m_cur (NixConst 0%Z) k_hi)
                     (nki_ref2 lv m0 (NixAdd m0 m_cur) (NixAdd k0 (NixConst 128%Z)) (NixAdd (NixAdd k0 (NixConst 128%Z)) k_hi));
           NsTranspose 7%Z "t_psum" "a_t_tmp" "a_raw_hi" true;
           NsSbufCopy (nki_ref3_mid "a_t" (NixConst 0%Z) (NixConst 128%Z) (NixConst 1%Z) (NixConst 0%Z) (NixConst 128%Z))
                      (nki_var_ref "a_t_tmp")] in
      let k_body := [
        NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 256%Z));
        NsLetIndex "k_rem" (NixSub (NixConst k) k0);
        NsLetIndex "k_lo" (NixMin (NixConst 128%Z) (NixVar "k_rem"));
        NsSbufZero id_at "a_t";
        NsSbufZero id_b "b_tile"
      ] ++ load_a_lo ++ [
        NsDmaLoad (nki_ref3_mid "b_tile" (NixConst 0%Z) k_lo (NixConst 0%Z) (NixConst 0%Z) n_cur)
                  (nki_ref2 rv k0 (NixAdd k0 k_lo) n0 (NixAdd n0 n_cur));
        NsIfGuard (NcondCmp NcmpGt (NixVar "k_rem") (NixConst 128%Z))
          ([NsLetIndex "k_hi" (NixMin (NixConst 128%Z) (NixSub (NixVar "k_rem") (NixConst 128%Z)))] ++
           load_a_hi ++
           [NsDmaLoad (nki_ref3_mid "b_tile" (NixConst 0%Z) k_hi (NixConst 1%Z) (NixConst 0%Z) n_cur)
                      (nki_ref2 rv (NixAdd k0 (NixConst 128%Z)) (NixAdd (NixAdd k0 (NixConst 128%Z)) k_hi) n0 (NixAdd n0 n_cur))])
          [];
        NsMatmulLoopStep 0%Z "ki" "c_psum" "a_t" "b_tile" true
      ] in
      let body := [
        NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
          NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
          NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) [
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
            NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0));
            NsFor "ki" (NixConst (ceil_div_z k 256%Z)) k_body;
            NsPsumDrain 0%Z "c_sbuf" "c_psum" (nki_dual_drain_flag sched 0%Z);
            NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                       (nki_ref2 "c_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
          ]
        ]
      ] in
      let nk := mk_nki_kernel sym [lv; rv] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb6 pre body) in
      Some (nk, [], [lb; rb; ob], [ob])
  | _, _, _ => None
  end.

Definition build_nki_contraction (gen : trn_nc_gen) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option (nki_kernel * list nat * list nat * list nat) :=
  let m := bc_m c in let n := bc_n c in let k := bc_k c in
  let bsz := bc_batch c in let nqh := bc_n_q_heads c in let nkvh := bc_n_kv_heads c in
  let trivial_epi := expr_is_trivial_carry (bc_dot_id c) (bsd_expr (bc_epilogue c)) in
  let is_fp8 :=
    tss_fp8_double_row sched ||
    (floating_format_eqb (bc_lhs_dtype c) Float8E4M3FN &&
     floating_format_eqb (bc_rhs_dtype c) Float8E4M3FN) in
  if is_fp8 && (bsz =? 1)%Z && (nqh =? 1)%Z && negb (bc_rhs_transposed c) && trivial_epi then
    match gen with
    | TrnNCv3 => build_nki_fp8_double_row_gemm sched sym st c
    | TrnNCv2 => None
    end
  else if (2 <=? tss_superblock_m sched)%nat && (2 <=? tss_superblock_n sched)%nat &&
          (bsz =? 1)%Z && (nqh =? 1)%Z && negb (bc_rhs_transposed c) &&
          negb (tss_spmd_lnc2 sched) && trivial_epi &&
          (m mod 256 =? 0)%Z && ((n mod 1024 =? 0)%Z || (n mod 256 =? 0)%Z) && (k mod 128 =? 0)%Z then
    build_nki_contraction_2x2 gen sched sym st c
  else if (match tss_dual_engine_split sched with Some _ => true | None => false end) &&
          (bsz =? 1)%Z && (nqh =? 1)%Z && negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
          negb (tss_spmd_lnc2 sched) && trivial_epi && (n mod 128 =? 0)%Z then
    build_nki_contraction_dual_engine sched sym st c
  else
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let tile_n : nat :=
        if bc_rhs_transposed c then 128%nat
        else if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_n_z := Z.of_nat tile_n in
      let out_dt := floating_to_nki_dtype (bc_out_dtype c) in
      let epi_expr := bsd_expr (bc_epilogue c) in
      let epi_clf := classify_load_index true false n in
      let epi_loads := if trivial_epi then [] else dedup_load_keys (collect_expr_loads_raw epi_clf epi_expr) in
      let epi_s_params := if trivial_epi then [] else nat_dedup (collect_expr_param_floats_raw epi_expr) in
      let n_temps := if trivial_epi then 0%nat else Nat.max 2%nat (expr_temp_need epi_expr) in
      let sb0 := nsb_init in
      let '(id_ar, sb1) := nsb_alloc sb0 "a_raw" 128%nat 128%nat NkiBF16 false in
      let '(id_at, sb2) := nsb_alloc sb1 "a_t" 128%nat 128%nat NkiBF16 false in
      let '(id_br, sb3) := nsb_alloc sb2 "b_raw" 128%nat 128%nat NkiBF16 false in
      let '(id_bt, sb4) := nsb_alloc sb3 "b_tile" 128%nat tile_n NkiBF16 false in
      let '(id_c,  sb5) := nsb_alloc sb4 "c_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_co, sb6) := nsb_alloc sb5 "c_out_bf" 128%nat tile_n NkiBF16 false in
      let '(lbs,   sb7) := nki_alloc_dag_loads sb6 0%nat 128%nat tile_n epi_loads in
      let '(tmps,  sb8) := nsb_alloc_temps_aux sb7 0%nat n_temps 128%nat tile_n in
      let lv := buf_var lb in let rv := buf_var rb in
      let extra_hbm_ids_opt := map_option (fun lk => stage_buf st (dlk_buf lk)) epi_loads in
      match extra_hbm_ids_opt with
      | None => None
      | Some extra_ids =>
          let all_in_ids := nat_dedup (lb :: rb :: extra_ids) in
          let out_shape :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [NixConst bsz; NixConst nqh; NixConst m; NixConst n]
            else if (1 <? bsz)%Z then [NixConst bsz; NixConst m; NixConst n]
            else if (1 <? nqh)%Z then [NixConst nqh; NixConst m; NixConst n]
            else [NixConst m; NixConst n] in
          let lhs_pref :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [NdsIndex (NixVar "bi"); NdsIndex (NixVar "qh")]
            else if (1 <? bsz)%Z then [NdsIndex (NixVar "bi")]
            else if (1 <? nqh)%Z then [NdsIndex (NixVar "qh")]
            else [] in
          let rhs_pref :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [NdsIndex (NixVar "bi"); NdsIndex (NixVar "kvh")]
            else if (1 <? bsz)%Z then [NdsIndex (NixVar "bi")]
            else if (1 <? nqh)%Z then [NdsIndex (NixVar "kvh")]
            else [] in
          let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
          let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
          let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
          let load_a :=
            if bc_lhs_transposed c then
              [nki_tile_load_2d id_at "a_t" lv 128%Z 128%Z k0 k_cur m0 m_cur lhs_pref]
            else
              [nki_tile_load_2d id_ar "a_raw" lv 128%Z 128%Z m0 m_cur k0 k_cur lhs_pref;
               NsTranspose 7%Z "t_psum" "a_t" "a_raw" true] in
          let load_b :=
            if bc_rhs_transposed c then
              [nki_tile_load_2d id_br "b_raw" rv 128%Z 128%Z n0 n_cur k0 k_cur rhs_pref;
               NsTranspose 7%Z "t_psum" "b_tile" "b_raw" true]
            else
              [nki_tile_load_2d id_bt "b_tile" rv 128%Z tile_n_z k0 k_cur n0 n_cur rhs_pref] in
          let k_body := [
            NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
            NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0))
          ] ++ load_a ++ load_b ++ [
            NsMatmulLoopStep 0%Z "ki" "c_psum" "a_t" "b_tile" false
          ] in
          let epi_stmts_opt :=
            if trivial_epi then Some ("c_sbuf", [])
            else
              match nki_emit_dag_load_stmts st 128%nat tile_n 0%Z m0 m_cur n0 n_cur (NixConst 0%Z) (NixConst 0%Z) lhs_pref lbs with
              | None => None
              | Some ld_stmts =>
                  let denv := mk_nki_dag_env (tss_offload_ve_to_se sched) (tss_fuse_exp_scale sched)
                                epi_clf (map (fun lb => (nlb_key lb, nlb_sbuf_var lb)) lbs)
                                [(bc_dot_id c, "c_sbuf")] tmps in
                  match compile_expr_nki denv 0%nat epi_expr with
                  | Some estmts => Some (tmp_var 0%nat, ld_stmts ++ estmts)
                  | None => None
                  end
              end in
          match epi_stmts_opt with
          | None => None
          | Some (res_v, epi_stmts) =>
              let store_stmts :=
                match out_dt with
                | NkiBF16 =>
                    [NsSbufCopy (nki_ref2 "c_out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                (nki_ref2 res_v (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
                     NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                   (lhs_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange n0 (NixAdd n0 n_cur)]))
                                (nki_ref2 "c_out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
                | _ =>
                    [NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                   (lhs_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange n0 (NixAdd n0 n_cur)]))
                                (nki_ref2 res_v (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
                end in
              let n_loop :=
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0));
                  NsFor "ki" (NixConst (ceil_div_z k 128%Z)) k_body;
                  NsPsumDrain 0%Z "c_sbuf" "c_psum" (nki_dual_drain_flag sched 0%Z)
                ] ++ epi_stmts ++ store_stmts) in
              let lnc_mode := tss_spmd_lnc2 sched && (bsz =? 1)%Z && (nqh =? 1)%Z in
              let m_loop :=
                if lnc_mode then
                  let m_half := (m / 2)%Z in
                  [NsLetIndex "cid" (NixProgramId 0%nat);
                   NsIfGuard (NcondCmp NcmpEq (NixVar "cid") (NixConst 0%Z))
                     [NsLetIndex "m_start" (NixConst 0%Z); NsLetIndex "m_slice" (NixConst m_half)]
                     [NsLetIndex "m_start" (NixConst m_half); NsLetIndex "m_slice" (NixConst (m - m_half)%Z)];
                   NsLetIndex "m_tiles" (NixFloorDiv (NixAdd (NixVar "m_slice") (NixConst 127%Z)) (NixConst 128%Z));
                   NsFor "mi" (NixVar "m_tiles") [
                     NsLetIndex "m0" (NixAdd (NixVar "m_start") (NixMul (NixVar "mi") (NixConst 128%Z)));
                     NsLetIndex "m_cur" (NixMin (NixConst 128%Z)
                                           (NixSub (NixAdd (NixVar "m_start") (NixVar "m_slice")) m0));
                     n_loop
                   ];
                   NsCoreBarrier (Some "c_sbuf")]
                else
                  [NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
                     NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                     NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                     n_loop
                   ]] in
              let wrapped :=
                let with_qh :=
                  if (1 <? nqh)%Z then
                    [NsFor "qh" (NixConst nqh)
                       (NsLetIndex "kvh" (NixFloorDiv (NixVar "qh") (NixConst (bc_group_ratio c))) :: m_loop)]
                  else m_loop in
                if (1 <? bsz)%Z then [NsFor "bi" (NixConst bsz) with_qh]
                else with_qh in
              let pre := [
                NsHbmAlloc "out_hbm" out_shape out_dt true;
                NsPsumAlloc 0%Z "c_psum" 128%nat tile_n;
                NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
              ] in
              let params := map buf_var all_in_ids ++ map scalar_param_var epi_s_params in
              let nk := mk_nki_kernel sym params ["out_hbm"] (tss_sbuf_ssa_unpin sched)
                          (if lnc_mode then 2%Z else 1%Z) (nsb_finish sb8 pre wrapped) in
              Some (nk, [], nat_dedup (all_in_ids ++ [ob]), [ob])
          end
      end
  | _, _, _ => None
  end.

(** *** 7.2 NKI RowReduce Lowerer (RMSNorm + Optional Residual & Weight, Online Softmax) *)

Definition build_nki_rmsnorm (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (brr_input_buf r),
        stage_buf_opt st (brr_residual_buf r),
        stage_buf_opt st (brr_weight_buf r),
        stage_buf st (brr_out_buf r),
        stage_buf_opt st (brr_residual_out_buf r) with
  | Some ib, Some rb_opt, Some wb_opt, Some ob, Some rob_opt =>
      let m := brr_m r in let n := brr_n r in
      let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_n_z := Z.of_nat tile_n in
      let out_dt := floating_to_nki_dtype (brr_out_dtype r) in
      let eps_sv :=
        match brr_eps_bits r with
        | Some bits =>
            match fp32_bits_to_nki_scalar bits with
            | Some sv => sv
            | None => NsvSci 1%Z (-6)%Z
            end
        | None => NsvSci 1%Z (-6)%Z
        end in
      let inv_n_sv := NsvRatio 1%Z n in
      let sb0 := nsb_init in
      let '(id_x,   sb1) := nsb_alloc sb0 "x_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_res, sb2) := nsb_alloc sb1 "res_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_sq,  sb3) := nsb_alloc sb2 "sq_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_ps,  sb4) := nsb_alloc sb3 "part_sum" 128%nat 1%nat NkiF32 false in
      let '(id_ts,  sb5) := nsb_alloc sb4 "tot_sum" 128%nat 1%nat NkiF32 false in
      let '(id_rms, sb6) := nsb_alloc sb5 "rms_sbuf" 128%nat 1%nat NkiF32 false in
      let '(id_inv, sb7) := nsb_alloc sb6 "inv_rms" 128%nat 1%nat NkiF32 false in
      let '(id_g,   sb8) := nsb_alloc sb7 "g_sbuf" 1%nat tile_n NkiF32 false in
      let '(id_gb,  sb9) := nsb_alloc sb8 "g_bcast" 128%nat tile_n NkiF32 false in
      let '(id_y,   sb10) := nsb_alloc sb9 "y_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_ybf, sb11) := nsb_alloc sb10 "y_bf" 128%nat tile_n NkiBF16 false in
      let iv := buf_var ib in
      let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
      let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
      let load_and_add :=
        match rb_opt with
        | None =>
            [NsSbufZero id_x "x_sbuf";
             NsDmaLoad (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                       (nki_ref2 iv m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))]
        | Some rb =>
            [NsSbufZero id_x "x_sbuf";
             NsSbufZero id_res "res_sbuf";
             NsDmaLoad (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                       (nki_ref2 iv m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur));
             NsDmaLoad (nki_ref2 "res_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                       (nki_ref2 (buf_var rb) m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur));
             NsTensorBinary (nki_var_ref "x_sbuf") (nki_var_ref "x_sbuf") (nki_var_ref "res_sbuf") NkiAdd]
        end in
      let apply_w :=
        match wb_opt with
        | None => []
        | Some wb =>
            [nki_tile_load_row1 id_g "g_sbuf" (buf_var wb) tile_n_z (NixConst 0%Z) n0 n_cur;
             NsStreamShuffleBcastRow "g_bcast" "g_sbuf" tile_n;
             NsTensorBinary (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                            (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                            (nki_ref2 "g_bcast" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur) NkiMul]
        end in
      let out_hbm_v := "out_hbm" in
      let store_res_out :=
        match rob_opt with
        | Some _ =>
            [NsDmaStore (nki_ref2 "res_out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                        (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
        | None => []
        end in
      let store_y :=
        match out_dt with
        | NkiBF16 =>
            [NsSbufCopy (nki_ref2 "y_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                        (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
             NsDmaStore (nki_ref2 out_hbm_v m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                        (nki_ref2 "y_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
        | _ =>
            [NsDmaStore (nki_ref2 out_hbm_v m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                        (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
        end in
      let body := [
        NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
          NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
          NsSbufZero id_ts "tot_sum";
          NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
            NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
          ] ++ load_and_add ++ [
            NsTensorBinary (nki_var_ref "sq_sbuf") (nki_var_ref "x_sbuf") (nki_var_ref "x_sbuf") NkiMul;
            NsTensorReduce (nki_var_ref "part_sum") (nki_var_ref "sq_sbuf") NkiAdd;
            NsTensorBinary (nki_var_ref "tot_sum") (nki_var_ref "tot_sum") (nki_var_ref "part_sum") NkiAdd
          ]);
          NsTensorScalar (nki_var_ref "rms_sbuf") (nki_var_ref "tot_sum")
            NkiMul inv_n_sv (Some (NkiAdd, eps_sv)) (tss_offload_ve_to_se sched);
          NsActivation (nki_var_ref "inv_rms") (nki_var_ref "rms_sbuf") NkiActRsqrt None;
          NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
            NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
          ] ++ load_and_add ++ store_res_out ++ [
            NsTensorScalar (nki_var_ref "y_sbuf") (nki_var_ref "x_sbuf")
              NkiMul (NsvTensor (nki_var_ref "inv_rms")) None false
          ] ++ apply_w ++ store_y)
        ]
      ] in
      let in_ids :=
        nat_dedup (ib :: (match rb_opt with Some b => [b] | None => [] end) ++
                         (match wb_opt with Some w => [w] | None => [] end)) in
      let out_ids := ob :: match rob_opt with Some ro => [ro] | None => [] end in
      let pre :=
        NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true ::
        match rob_opt with
        | Some _ => [NsHbmAlloc "res_out_hbm" [NixConst m; NixConst n] NkiF32 true]
        | None => []
        end in
      let ret_vars :=
        "out_hbm" :: match rob_opt with Some _ => ["res_out_hbm"] | None => [] end in
      let params := map buf_var in_ids in
      let nk := mk_nki_kernel sym params ret_vars (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb11 pre body) in
      Some (nk, [], nat_dedup (in_ids ++ out_ids), out_ids)
  | _, _, _, _, _ => None
  end.

Definition build_nki_online_softmax (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (brr_input_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let tile_n : nat := 128%nat in
      let tile_n_z := 128%Z in
      let out_dt := floating_to_nki_dtype (brr_out_dtype r) in
      let scale_opt :=
        match brr_scale_bits r with
        | Some bits => fp32_bits_to_nki_scalar bits
        | None => None
        end in
      let neg_big := NsvSci (-1)%Z 30%Z in
      let sb0 := nsb_init in
      let '(id_x,    sb1)  := nsb_alloc sb0 "x_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_sh,   sb2)  := nsb_alloc sb1 "shifted" 128%nat tile_n NkiF32 false in
      let '(id_exp,  sb3)  := nsb_alloc sb2 "exp_sbuf" 128%nat tile_n NkiF32 false in
      let '(id_obf,  sb4)  := nsb_alloc sb3 "out_bf" 128%nat tile_n NkiBF16 false in
      let '(id_mcur, sb5)  := nsb_alloc sb4 "m_cur_buf" 128%nat 1%nat NkiF32 false in
      let '(id_mrun, sb6)  := nsb_alloc sb5 "m_run" 128%nat 1%nat NkiF32 false in
      let '(id_mnew, sb7)  := nsb_alloc sb6 "m_new" 128%nat 1%nat NkiF32 false in
      let '(id_mdif, sb8)  := nsb_alloc sb7 "m_diff" 128%nat 1%nat NkiF32 false in
      let '(id_alp,  sb9)  := nsb_alloc sb8 "alpha" 128%nat 1%nat NkiF32 false in
      let '(id_lt,   sb10) := nsb_alloc sb9 "l_tile" 128%nat 1%nat NkiF32 false in
      let '(id_lr,   sb11) := nsb_alloc sb10 "l_run" 128%nat 1%nat NkiF32 false in
      let '(id_invl, sb12) := nsb_alloc sb11 "inv_l" 128%nat 1%nat NkiF32 false in
      let iv := buf_var ib in
      let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
      let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
      let maybe_scale :=
        match scale_opt with
        | Some sv =>
            [NsTensorScalar (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                            (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                            NkiMul sv None (tss_offload_ve_to_se sched)]
        | None => []
        end in
      let load_x :=
        nki_fill_const id_x "x_sbuf" neg_big ++
        [NsDmaLoad (nki_ref2 "x_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                   (nki_ref2 iv m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))] ++ maybe_scale in
      let store_y :=
        match out_dt with
        | NkiBF16 =>
            [NsSbufCopy (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                        (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
             NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                        (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
        | _ =>
            [NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                        (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
        end in
      let body := [
        NsFor "mi" (NixConst (ceil_div_z m 128%Z)) ([
          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
          NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0))
        ] ++ nki_fill_const id_mrun "m_run" neg_big ++ [
          NsSbufZero id_lr "l_run";
          NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
            NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
          ] ++ load_x ++ [
            NsTensorReduce (nki_var_ref "m_cur_buf") (nki_var_ref "x_sbuf") NkiMax;
            NsTensorBinary (nki_var_ref "m_new") (nki_var_ref "m_run") (nki_var_ref "m_cur_buf") NkiMax;
            NsTensorBinary (nki_var_ref "m_diff") (nki_var_ref "m_run") (nki_var_ref "m_new") NkiSub;
            NsActivation (nki_var_ref "alpha") (nki_var_ref "m_diff") NkiActExp None;
            NsTensorScalar (nki_var_ref "shifted") (nki_var_ref "x_sbuf")
              NkiSub (NsvTensor (nki_var_ref "m_new")) None false;
            NsActivation (nki_var_ref "exp_sbuf") (nki_var_ref "shifted") NkiActExp None;
            NsTensorReduce (nki_ref2 "l_tile" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                           (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur) NkiAdd;
            NsTensorBinary (nki_var_ref "l_run") (nki_var_ref "l_run") (nki_var_ref "alpha") NkiMul;
            NsTensorBinary (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                           (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                           (nki_ref2 "l_tile" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z)) NkiAdd;
            NsSbufCopy (nki_var_ref "m_run") (nki_var_ref "m_new")
          ]);
          NsReciprocal (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                       (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z)) true;
          NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
            NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
          ] ++ load_x ++ [
            NsTensorScalar (nki_var_ref "shifted") (nki_var_ref "x_sbuf")
              NkiSub (NsvTensor (nki_var_ref "m_run")) None false;
            NsActivation (nki_var_ref "exp_sbuf") (nki_var_ref "shifted") NkiActExp None;
            NsTensorScalar (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                           (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                           NkiMul (NsvTensor (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))) None false
          ] ++ store_y)
        ])
      ] in
      let pre := [NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true] in
      let nk := mk_nki_kernel sym [iv] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb12 pre body) in
      Some (nk, [], [ib; ob], [ob])
  | _, _ => None
  end.

Definition build_nki_row_reduce (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match brr_kind r with
  | RowSoftmax => build_nki_online_softmax sched sym st r
  | RowNormSumSq | RowNormSum => build_nki_rmsnorm sched sym st r
  end.

(** *** 7.3 NKI Generic Elementwise DAG Lowerer (SiLU, RoPE + [pack_128], AdamW + [offload_ve_to_se], Arbitrary DAGs) *)

(** Check if a split-half [bound_elementwise_dag] is standard RoPE:
    [y_lo = x_lo*cos - x_hi*sin], [y_hi = x_lo*sin + x_hi*cos]. *)
Definition match_rope_packed_args (e : bound_elementwise_dag) : option (nat * nat * nat * nat * floating_format) :=
  if negb (bed_split_half e) then None
  else
    let clf := classify_load_index true true (bed_n e) in
    match bed_stores e with
    | [s1; s2] =>
        match bes_addr s1, bes_addr s2 with
        | EwAddrSplitLo _, EwAddrSplitHi _ =>
            if Nat.eqb (bes_out_buf s1) (bes_out_buf s2) then
              match unwrap_cast_expr (bsd_expr (bes_expr s1)),
                    unwrap_cast_expr (bsd_expr (bes_expr s2)) with
              | SEBinary BinSub (SEBinary BinMul e_xlo1 e_cos1) (SEBinary BinMul e_xhi1 e_sin1),
                SEBinary BinAdd (SEBinary BinMul e_xlo2 e_sin2) (SEBinary BinMul e_xhi2 e_cos2) =>
                  match unwrap_cast_expr e_xlo1, unwrap_cast_expr e_xhi1,
                        unwrap_cast_expr e_cos1, unwrap_cast_expr e_sin1 with
                  | SELoad bx _ ilo, SELoad bx2 _ ihi, SELoad bc _ _, SELoad bs _ _ =>
                      if Nat.eqb bx bx2 &&
                         dag_load_kind_eqb (clf ilo) DlkSplitLo &&
                         dag_load_kind_eqb (clf ihi) DlkSplitHi &&
                         bound_scalar_expr_eqb e_xlo1 e_xlo2 &&
                         bound_scalar_expr_eqb e_xhi1 e_xhi2 &&
                         bound_scalar_expr_eqb e_cos1 e_cos2 &&
                         bound_scalar_expr_eqb e_sin1 e_sin2
                      then Some (bx, bc, bs, bes_out_buf s1, bes_out_dtype s1)
                      else None
                  | _, _, _, _ => None
                  end
              | _, _ => None
              end
            else None
        | _, _ => None
        end
    | _ => None
    end.

(** [pack_128] RoPE schedule: packs [x_lo] into partitions [[0..64)] and [x_hi] into [[64..128)]
    so all 128 partitions execute simultaneously in 3 Vector ops (2x64 -> 128 bijection). *)
Definition build_nki_rope_packed128 (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (m half_d : Z) (px pc ps po : nat) (out_fmt : floating_format)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st px, stage_buf st pc, stage_buf st ps, stage_buf st po with
  | Some bx, Some bc, Some bs, Some bo =>
      let tile_h : nat := if (half_d <=? 256)%Z then 256%nat else 256%nat in
      let tile_h_z := 256%Z in
      let out_dt := floating_to_nki_dtype out_fmt in
      let sb0 := nsb_init in
      let '(id_xp, sb1) := nsb_alloc sb0 "x_pack" 128%nat tile_h NkiF32 false in
      let '(id_xs, sb2) := nsb_alloc sb1 "x_swap" 128%nat tile_h NkiF32 false in
      let '(id_cp, sb3) := nsb_alloc sb2 "cos_pack" 128%nat tile_h NkiF32 false in
      let '(id_sp, sb4) := nsb_alloc sb3 "sin_pack" 128%nat tile_h NkiF32 false in
      let '(id_t1, sb5) := nsb_alloc sb4 "t1_pack" 128%nat tile_h NkiF32 false in
      let '(id_t2, sb6) := nsb_alloc sb5 "t2_pack" 128%nat tile_h NkiF32 false in
      let '(id_yp, sb7) := nsb_alloc sb6 "y_pack" 128%nat tile_h NkiF32 false in
      let '(id_yb, sb8) := nsb_alloc sb7 "y_bf" 128%nat tile_h NkiBF16 false in
      let vx := buf_var bx in let vc := buf_var bc in let vs := buf_var bs in
      let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
      let h0 := NixVar "h0" in let h_cur := NixVar "h_cur" in
      let m_hi_lo := NixConst 64%Z in
      let m_hi_hi := NixAdd (NixConst 64%Z) m_cur in
      let h_hi0 := NixAdd (NixConst half_d) h0 in
      let h_hi1 := NixAdd h_hi0 h_cur in
      let store_stmts :=
        match out_dt with
        | NkiBF16 =>
            [NsSbufCopy (nki_var_ref "y_bf") (nki_var_ref "y_pack");
             NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur))
                        (nki_ref2 "y_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur);
             NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) h_hi0 h_hi1)
                        (nki_ref2 "y_bf" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)]
        | _ =>
            [NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur))
                        (nki_ref2 "y_pack" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur);
             NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) h_hi0 h_hi1)
                        (nki_ref2 "y_pack" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)]
        end in
      let body := [
        NsFor "mi" (NixConst (ceil_div_z m 64%Z)) [
          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 64%Z));
          NsLetIndex "m_cur" (NixMin (NixConst 64%Z) (NixSub (NixConst m) m0));
          NsFor "hi" (NixConst (ceil_div_z half_d tile_h_z)) ([
            NsLetIndex "h0" (NixMul (NixVar "hi") (NixConst tile_h_z));
            NsLetIndex "h_cur" (NixMin (NixConst tile_h_z) (NixSub (NixConst half_d) h0));
            NsSbufZero id_xp "x_pack";
            NsSbufZero id_xs "x_swap";
            NsSbufZero id_cp "cos_pack";
            NsSbufZero id_sp "sin_pack";
            NsDmaLoad (nki_ref2 "x_pack" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                      (nki_ref2 vx m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsDmaLoad (nki_ref2 "x_pack" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)
                      (nki_ref2 vx m0 (NixAdd m0 m_cur) h_hi0 h_hi1);
            NsDmaLoad (nki_ref2 "x_swap" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                      (nki_ref2 vx m0 (NixAdd m0 m_cur) h_hi0 h_hi1);
            NsTensorScalar (nki_ref2 "x_swap" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                           (nki_ref2 "x_swap" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                           NkiMul (NsvInt (-1)%Z) None (tss_offload_ve_to_se sched);
            NsDmaLoad (nki_ref2 "x_swap" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)
                      (nki_ref2 vx m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsDmaLoad (nki_ref2 "cos_pack" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                      (nki_ref2 vc m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsDmaLoad (nki_ref2 "cos_pack" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)
                      (nki_ref2 vc m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsDmaLoad (nki_ref2 "sin_pack" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                      (nki_ref2 vs m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsDmaLoad (nki_ref2 "sin_pack" m_hi_lo m_hi_hi (NixConst 0%Z) h_cur)
                      (nki_ref2 vs m0 (NixAdd m0 m_cur) h0 (NixAdd h0 h_cur));
            NsTensorBinary (nki_var_ref "t1_pack") (nki_var_ref "x_pack") (nki_var_ref "cos_pack") NkiMul;
            NsTensorBinary (nki_var_ref "t2_pack") (nki_var_ref "x_swap") (nki_var_ref "sin_pack") NkiMul;
            NsTensorBinary (nki_var_ref "y_pack") (nki_var_ref "t1_pack") (nki_var_ref "t2_pack") NkiAdd
          ] ++ store_stmts)
        ]
      ] in
      let pre := [NsHbmAlloc "out_hbm" [NixConst m; NixConst (2 * half_d)%Z] out_dt true] in
      let nk := mk_nki_kernel sym [vx; vc; vs] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                  (nsb_finish sb8 pre body) in
      Some (nk, [], [bx; bc; bs; bo], [bo])
  | _, _, _, _ => None
  end.

Definition build_nki_elementwise (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (e : bound_elementwise_dag)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match if tss_pack_128 sched then match_rope_packed_args e else None with
  | Some (px, pc, ps, po, odt) =>
      build_nki_rope_packed128 sched sym st (bed_m e) (bed_n e) px pc ps po odt
  | None =>
      let m := bed_m e in let n := bed_n e in
      let is_2d := bed_is_2d e in let split_h := bed_split_half e in
      let tile_p : nat := if negb is_2d then 1%nat else 128%nat in
      let tile_f : nat :=
        if split_h then 256%nat
        else if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_p_z := Z.of_nat tile_p in
      let tile_f_z := Z.of_nat tile_f in
      let clf := classify_load_index is_2d split_h n in
      let all_exprs := map (fun s => bsd_expr (bes_expr s)) (bed_stores e) in
      let load_keys := dedup_load_keys (flat_map (collect_expr_loads_raw clf) all_exprs) in
      let s_params := nat_sort_dedup (flat_map collect_expr_param_floats_raw all_exprs) in
      let n_temps := fold_left Nat.max (map expr_temp_need all_exprs) 2%nat in
      match map_option (fun s => stage_buf st (bes_out_buf s)) (bed_stores e),
            map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
      | Some raw_out_ids, Some raw_in_ids =>
          let out_ids := order_bufs_by_stage st raw_out_ids in
          let in_ids := order_bufs_by_stage st raw_in_ids in
          let multi_out := Nat.ltb 1 (length out_ids) in
          match out_ids, bed_stores e with
          | ob0 :: _, st0 :: _ =>
              let out_hbm_for (bid : nat) :=
                if multi_out then String.append "out_hbm_" (normalized_natural bid)
                else "out_hbm" in
              let sb0 := nsb_init in
              let '(lbs, sb1) := nki_alloc_dag_loads sb0 0%nat tile_p tile_f load_keys in
              let '(tmps, sb2) := nsb_alloc_temps_aux sb1 0%nat n_temps tile_p tile_f in
              let '(id_obf, sb3) := nsb_alloc sb2 "out_bf" tile_p tile_f NkiBF16 false in
              let denv := mk_nki_dag_env (tss_offload_ve_to_se sched) (tss_fuse_exp_scale sched)
                            clf (map (fun lb => (nlb_key lb, nlb_sbuf_var lb)) lbs) [] tmps in
              let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
              let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
              match nki_emit_dag_load_stmts st tile_p tile_f n m0 m_cur n0 n_cur
                      (NixConst 0%Z) (NixConst 0%Z) [] lbs with
              | None => None
              | Some ld_stmts =>
                  let compile_store (bs : bound_ew_store) : option (list nki_stmt) :=
                    match stage_buf st (bes_out_buf bs),
                          compile_expr_nki denv 0%nat (bsd_expr (bes_expr bs)) with
                    | Some bid, Some eval_stmts =>
                        let hv := out_hbm_for bid in
                        let c_lo := match bes_addr bs with
                                    | EwAddrSplitHi h => NixAdd (NixConst h) n0
                                    | _ => n0 end in
                        let c_hi := NixAdd c_lo n_cur in
                        let odt := floating_to_nki_dtype (bes_out_dtype bs) in
                        let st_code :=
                          match odt with
                          | NkiBF16 =>
                              [NsSbufCopy (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                          (nki_ref2 (tmp_var 0%nat) (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
                               NsDmaStore (nki_ref2 hv m0 (NixAdd m0 m_cur) c_lo c_hi)
                                          (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
                          | _ =>
                              [NsDmaStore (nki_ref2 hv m0 (NixAdd m0 m_cur) c_lo c_hi)
                                          (nki_ref2 (tmp_var 0%nat) (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
                          end in
                        Some (eval_stmts ++ st_code)
                    | _, _ => None
                    end in
                  match map_option compile_store (bed_stores e) with
                  | None => None
                  | Some st_blocks =>
                      let out_cols := if split_h then (2 * n)%Z else n in
                      let out_dt0 := floating_to_nki_dtype (bes_out_dtype st0) in
                      let lookup_out_dt (bid : nat) : nki_dtype :=
                        let fix find (xs : list bound_ew_store) : nki_dtype :=
                          match xs with
                          | [] => out_dt0
                          | s :: rest =>
                              match stage_buf st (bes_out_buf s) with
                              | Some b =>
                                  if Nat.eqb b bid then floating_to_nki_dtype (bes_out_dtype s)
                                  else find rest
                              | None => find rest
                              end
                          end in
                        find (bed_stores e) in
                      let pre :=
                        map (fun bid =>
                               NsHbmAlloc (out_hbm_for bid) [NixConst m; NixConst out_cols]
                                 (lookup_out_dt bid) true)
                            out_ids in
                      let body := [
                        NsFor "mi" (NixConst (ceil_div_z m tile_p_z)) [
                          NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst tile_p_z));
                          NsLetIndex "m_cur" (NixMin (NixConst tile_p_z) (NixSub (NixConst m) m0));
                          NsFor "ni" (NixConst (ceil_div_z n tile_f_z)) ([
                            NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_f_z));
                            NsLetIndex "n_cur" (NixMin (NixConst tile_f_z) (NixSub (NixConst n) n0))
                          ] ++ ld_stmts ++ List.concat st_blocks)
                        ]
                      ] in
                      let params :=
                        map buf_var in_ids ++
                        map scalar_param_var s_params in
                      let ret_vars := map out_hbm_for out_ids in
                      let nk := mk_nki_kernel sym params ret_vars (tss_sbuf_ssa_unpin sched) 1%Z
                                  (nsb_finish sb3 pre body) in
                      Some (nk, [], nat_dedup (in_ids ++ out_ids), out_ids)
                  end
              end
          | _, _ => None
          end
      | _, _ => None
      end
  end.

(** *** 7.4 NKI Affine Scan Lowerer (Mamba Selective Scan via [NsTensorScan]) *)

(** Substitute the affine recurrence expression [a*carry + b] (or [SECarry carry_id]) inside [y_expr]
    with a synthetic carry ID [scan_res_id] referring to [scan_sbuf]. *)
Fixpoint subst_scan_state_expr (carry_id scan_res_id : nat) (e : bound_scalar_expr)
    : bound_scalar_expr :=
  match extract_affine_raw carry_id e with
  | Some _ => SECarry scan_res_id
  | None =>
      match e with
      | SEConstF f r => SEConstF f r
      | SEParamFloat p f => SEParamFloat p f
      | SECarry id => if Nat.eqb id carry_id then SECarry scan_res_id else SECarry id
      | SELoad b f i => SELoad b f i
      | SEConvert s d sat x => SEConvert s d sat (subst_scan_state_expr carry_id scan_res_id x)
      | SEUnary op x => SEUnary op (subst_scan_state_expr carry_id scan_res_id x)
      | SEBinary op a b =>
          SEBinary op (subst_scan_state_expr carry_id scan_res_id a)
                      (subst_scan_state_expr carry_id scan_res_id b)
      | SEFma a b c =>
          SEFma (subst_scan_state_expr carry_id scan_res_id a)
                (subst_scan_state_expr carry_id scan_res_id b)
                (subst_scan_state_expr carry_id scan_res_id c)
      | SESelect k y n =>
          SESelect k (subst_scan_state_expr carry_id scan_res_id y)
                     (subst_scan_state_expr carry_id scan_res_id n)
      end
  end.

(** Strip the outer accumulation [y_old + term] when [bas_accumulates_out = true]. *)
Definition extract_scan_y_contrib (out_buf : nat) (e : bound_scalar_expr) : bound_scalar_expr :=
  let inner := unwrap_cast_expr e in
  match inner with
  | SEBinary BinAdd lhs rhs =>
      match unwrap_cast_expr lhs with
      | SELoad b _ _ => if Nat.eqb b out_buf then rhs else inner
      | _ =>
          match unwrap_cast_expr rhs with
          | SELoad b _ _ => if Nat.eqb b out_buf then lhs else inner
          | _ => inner
          end
      end
  | _ => inner
  end.

(** Classify a scan load index into [(D, L)] full, [(D, S)] col-bcast, or [(S, L)] row-bcast. *)
Definition classify_mamba_load (d_dim s_dim l_dim : Z) (out_buf : nat) (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (_, terms) =>
      match terms with
      | [(_, k1); (_, k2)] =>
          if Z.eqb k1 s_dim || Z.eqb k2 s_dim then DlkColBcast
          else DlkFull
      | _ => DlkFull
      end
  end.

(** Detect [(S, L)] vs [(D, L)] loads by checking which variable appears with coeff [l_dim]
    vs which variable appears with coeff [s_dim]. *)
Fixpoint find_var_with_coeff (target : Z) (ts : list (index_atom * Z)) : option nat :=
  match ts with
  | [] => None
  | (AtomVar v, k) :: rest => if Z.eqb k target then Some v else find_var_with_coeff target rest
  | _ :: rest => find_var_with_coeff target rest
  end.

Fixpoint find_d_var_in_expr (s_dim : Z) (e : bound_scalar_expr) : option nat :=
  match e with
  | SELoad _ _ idx =>
      match index_expr_to_affine idx with
      | Some (_, ts) => find_var_with_coeff s_dim ts
      | None => None
      end
  | SEConvert _ _ _ x | SEUnary _ x => find_d_var_in_expr s_dim x
  | SEBinary _ a b =>
      match find_d_var_in_expr s_dim a with Some v => Some v | None => find_d_var_in_expr s_dim b end
  | SEFma a b c =>
      match find_d_var_in_expr s_dim a with
      | Some v => Some v
      | None => match find_d_var_in_expr s_dim b with Some v => Some v | None => find_d_var_in_expr s_dim c end
      end
  | _ => None
  end.

Definition classify_scan_load_smart (s_dim l_dim : Z) (d_var_opt : option nat) (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (_, ts) =>
      if negb (Z.eqb s_dim 1%Z) then
        match find_var_with_coeff s_dim ts with
        | Some _ => DlkColBcast
        | None =>
            match d_var_opt, find_var_with_coeff l_dim ts with
            | Some dv, Some v => if Nat.eqb v dv then DlkFull else DlkRowBcast
            | _, _ => DlkFull
            end
        end
      else DlkFull
  end.

Definition build_nki_affine_scan (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (sc : bound_affine_scan)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st (bas_out_buf sc) with
  | None => None
  | Some ob =>
      let bsz := bas_batch sc in let d_dim := bas_d sc in
      let l_dim := bas_seq_len sc in let s_dim := bas_state_dim sc in
      if negb (Z.eqb bsz 1%Z) then None
      else
      let tile_d : nat := 128%nat in
      let tile_l : nat := if (l_dim <=? 128)%Z then 128%nat else 512%nat in
      let tile_l_z := Z.of_nat tile_l in
      let out_dt := floating_to_nki_dtype (bas_out_dtype sc) in
      let a_e := bsd_expr (bas_a_expr sc) in
      let b_e := bsd_expr (bas_b_expr sc) in
      let scan_res_id : nat := 4096%nat in
      let y_sub := subst_scan_state_expr (bas_carry_id sc) scan_res_id (bsd_expr (bas_y_expr sc)) in
      let y_contrib :=
        if bas_accumulates_out sc then extract_scan_y_contrib (bas_out_buf sc) y_sub
        else unwrap_cast_expr y_sub in
      let d_var_opt :=
        match find_d_var_in_expr s_dim a_e with
        | Some v => Some v
        | None => match find_d_var_in_expr s_dim b_e with Some v => Some v | None => find_d_var_in_expr s_dim y_contrib end
        end in
      let clf := classify_scan_load_smart s_dim l_dim d_var_opt in
      let load_keys := dedup_load_keys
        (collect_expr_loads_raw clf a_e ++ collect_expr_loads_raw clf b_e ++
         collect_expr_loads_raw clf y_contrib) in
      let s_params := nat_sort_dedup
        (collect_expr_param_floats_raw a_e ++ collect_expr_param_floats_raw b_e ++
         collect_expr_param_floats_raw y_contrib) in
      let n_temps := Nat.max 2%nat (Nat.max (expr_temp_need a_e)
                                    (Nat.max (expr_temp_need b_e) (expr_temp_need y_contrib))) in
      match map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
      | None => None
      | Some raw_in_ids =>
          let in_ids := order_bufs_by_stage st raw_in_ids in
          let sb0 := nsb_init in
          let '(lbs,     sb1) := nki_alloc_dag_loads sb0 0%nat tile_d tile_l load_keys in
          let '(id_da,   sb2) := nsb_alloc sb1 "dA_sbuf" tile_d tile_l NkiF32 false in
          let '(id_db,   sb3) := nsb_alloc sb2 "dB_sbuf" tile_d tile_l NkiF32 false in
          let '(id_scan, sb4) := nsb_alloc sb3 "scan_sbuf" tile_d tile_l NkiF32 false in
          let '(id_car,  sb5) := nsb_alloc sb4 "carry_sbuf" tile_d 1%nat NkiF32 false in
          let '(id_acc,  sb6) := nsb_alloc sb5 "acc_sbuf" tile_d tile_l NkiF32 false in
          let '(id_obf,  sb7) := nsb_alloc sb6 "out_bf" tile_d tile_l NkiBF16 false in
          let '(tmps,    sb8) := nsb_alloc_temps_aux sb7 0%nat n_temps tile_d tile_l in
          let denv := mk_nki_dag_env (tss_offload_ve_to_se sched) (tss_fuse_exp_scale sched)
                        clf (map (fun lb => (nlb_key lb, nlb_sbuf_var lb)) lbs)
                        [(scan_res_id, "scan_sbuf")] tmps in
          let d0 := NixVar "d0" in let d_cur := NixVar "d_cur" in
          let l0 := NixVar "l0" in let l_cur := NixVar "l_cur" in
          let si := NixVar "si" in
          match nki_emit_dag_load_stmts st tile_d tile_l 0%Z d0 d_cur l0 l_cur si si [] lbs,
                compile_expr_nki denv 0%nat a_e,
                compile_expr_nki denv 0%nat b_e,
                compile_expr_nki denv 0%nat y_contrib with
          | Some ld_stmts, Some a_stmts, Some b_stmts, Some y_stmts =>
              let init_carry :=
                match bas_init_const sc with
                | Some raw =>
                    match fp32_bits_to_nki_scalar raw with
                    | Some sv =>
                        if Z.eqb raw fp32_pos_zero || Z.eqb raw fp32_neg_zero
                        then [NsSbufZero id_car "carry_sbuf"]
                        else nki_fill_const id_car "carry_sbuf" sv
                    | None => [NsSbufZero id_car "carry_sbuf"]
                    end
                | None => [NsSbufZero id_car "carry_sbuf"]
                end in
              let accum_store :=
                let store_acc :=
                  match out_dt with
                  | NkiBF16 =>
                      [NsSbufCopy (nki_ref2 "out_bf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)
                                  (nki_ref2 "acc_sbuf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur);
                       NsDmaStore (nki_ref2 "out_hbm" d0 (NixAdd d0 d_cur) l0 (NixAdd l0 l_cur))
                                  (nki_ref2 "out_bf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)]
                  | _ =>
                      [NsDmaStore (nki_ref2 "out_hbm" d0 (NixAdd d0 d_cur) l0 (NixAdd l0 l_cur))
                                  (nki_ref2 "acc_sbuf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)]
                  end in
                let load_prev_acc :=
                  match out_dt with
                  | NkiBF16 =>
                      [NsSbufZero id_obf "out_bf";
                       NsDmaLoad (nki_ref2 "out_bf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)
                                 (nki_ref2 "out_hbm" d0 (NixAdd d0 d_cur) l0 (NixAdd l0 l_cur));
                       NsSbufZero id_acc "acc_sbuf";
                       NsSbufCopy (nki_ref2 "acc_sbuf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)
                                  (nki_ref2 "out_bf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)]
                  | _ =>
                      [NsSbufZero id_acc "acc_sbuf";
                       NsDmaLoad (nki_ref2 "acc_sbuf" (NixConst 0%Z) d_cur (NixConst 0%Z) l_cur)
                                 (nki_ref2 "out_hbm" d0 (NixAdd d0 d_cur) l0 (NixAdd l0 l_cur))]
                  end in
                if bas_accumulates_out sc then
                  [NsIfGuard (NcondCmp NcmpEq si (NixConst 0%Z))
                     [NsSbufCopy (nki_var_ref "acc_sbuf") (nki_var_ref (tmp_var 0%nat))]
                     (load_prev_acc ++ [
                       NsTensorBinary (nki_var_ref "acc_sbuf") (nki_var_ref "acc_sbuf")
                                      (nki_var_ref (tmp_var 0%nat)) NkiAdd])] ++ store_acc
                else
                  [NsSbufCopy (nki_var_ref "acc_sbuf") (nki_var_ref (tmp_var 0%nat))] ++ store_acc in
              let l_loop :=
                NsFor "li" (NixConst (ceil_div_z l_dim tile_l_z)) ([
                  NsLetIndex "l0" (NixMul (NixVar "li") (NixConst tile_l_z));
                  NsLetIndex "l_cur" (NixMin (NixConst tile_l_z) (NixSub (NixConst l_dim) l0))
                ] ++ ld_stmts ++ a_stmts ++ [
                  NsSbufCopy (nki_var_ref "dA_sbuf") (nki_var_ref (tmp_var 0%nat))
                ] ++ b_stmts ++ [
                  NsSbufCopy (nki_var_ref "dB_sbuf") (nki_var_ref (tmp_var 0%nat));
                  NsTensorScan (nki_var_ref "scan_sbuf") (nki_var_ref "dA_sbuf")
                               (nki_var_ref "dB_sbuf") (nki_var_ref "carry_sbuf") NkiMul NkiAdd;
                  NsSbufCopy (nki_var_ref "carry_sbuf")
                             (nki_ref2 "scan_sbuf" (NixConst 0%Z) (NixConst 128%Z)
                                       (NixSub l_cur (NixConst 1%Z)) l_cur)
                ] ++ y_stmts ++ accum_store) in
              let body := [
                NsFor "di" (NixConst (ceil_div_z d_dim 128%Z)) [
                  NsLetIndex "d0" (NixMul (NixVar "di") (NixConst 128%Z));
                  NsLetIndex "d_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst d_dim) d0));
                  NsFor "si" (NixConst s_dim) (init_carry ++ [l_loop])
                ]
              ] in
              let pre := [NsHbmAlloc "out_hbm" [NixConst d_dim; NixConst l_dim] out_dt true] in
              let params := map buf_var in_ids ++ map scalar_param_var s_params in
              let nk := mk_nki_kernel sym params ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                          (nsb_finish sb8 pre body) in
              Some (nk, [], nat_dedup (in_ids ++ [ob]), [ob])
          | _, _, _, _ => None
          end
      end
  end.

(** ** 8. NKI Multi-Stage Fused Slice Lowerers *)

(** Match a pure binary-add elementwise stage [out = a + b] (1D or 2D). *)
Definition match_elem_add_stage (st : bound_pipeline_stage) : option (nat * nat * nat * Z) :=
  match bps_bound st with
  | BoundElementwiseDag e =>
      match bed_stores e with
      | [bs] =>
          match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
          | SEBinary BinAdd e1 e2 =>
              match unwrap_cast_expr e1, unwrap_cast_expr e2 with
              | SELoad p1 _ _, SELoad p2 _ _ =>
                  match stage_buf st p1, stage_buf st p2, stage_buf st (bes_out_buf bs) with
                  | Some b1, Some b2, Some bo => Some (b1, b2, bo, (bed_m e * bed_n e)%Z)
                  | _, _, _ => None
                  end
              | _, _ => None
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** Match a [silu(gate) * up] or [up * silu(gate)] elementwise stage. *)
Definition match_elem_silu_mul_stage (st : bound_pipeline_stage) : option (nat * nat * nat * floating_format) :=
  match bps_bound st with
  | BoundElementwiseDag e =>
      match bed_stores e with
      | [bs] =>
          let check_pair e_gate e_up :=
            match unwrap_cast_expr e_gate, unwrap_cast_expr e_up with
            | SEUnary UnarySilu eg, eu =>
                match unwrap_cast_expr eg, unwrap_cast_expr eu with
                | SELoad pg _ _, SELoad pu _ _ =>
                    match stage_buf st pg, stage_buf st pu, stage_buf st (bes_out_buf bs) with
                    | Some bg, Some bu, Some bo => Some (bg, bu, bo, bes_out_dtype bs)
                    | _, _, _ => None
                    end
                | _, _ => None
                end
            | _, _ => None
            end in
          match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
          | SEBinary BinMul e1 e2 =>
              match check_pair e1 e2 with
              | Some r => Some r
              | None => check_pair e2 e1
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** *** 8.1 Fused [[add?; rmsnorm; contraction]] *)

Definition build_nki_fused_add_rmsnorm_gemm (sched : tile_schedule_spec) (sym : string)
    (add_opt : option (nat * nat * nat))
    (st_rms : bound_pipeline_stage) (r : bound_row_reduce)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match brr_kind r with
  | RowNormSumSq =>
      match stage_buf st_rms (brr_input_buf r), stage_buf_opt st_rms (brr_residual_buf r),
            stage_buf_opt st_rms (brr_weight_buf r), stage_buf st_rms (brr_out_buf r),
            stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c) with
      | Some rms_in, Some rms_res_opt, Some wb_opt, Some rms_out, Some mm_lhs, Some mm_rhs, Some mm_out =>
          let m := bc_m c in let n := bc_n c in let k := bc_k c in
          let add_ok :=
            match add_opt with
            | Some (a0, a1, a_out) =>
                Nat.eqb a_out rms_in &&
                match rms_res_opt with None => true | Some _ => false end
            | None => true
            end in
          let inter_bufs :=
            rms_out :: match add_opt with Some (_, _, ao) => [ao] | None => [] end in
          if add_ok && Nat.eqb rms_out mm_lhs && (brr_m r =? m)%Z && (brr_n r =? k)%Z &&
             (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
             negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
             dead_intermediates_okb inter_bufs live_after then
            let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
            let tile_n_z := Z.of_nat tile_n in
            let out_dt := floating_to_nki_dtype (bc_out_dtype c) in
            let eps_sv :=
              match brr_eps_bits r with
              | Some bits => match fp32_bits_to_nki_scalar bits with Some sv => sv | None => NsvSci 1%Z (-6)%Z end
              | None => NsvSci 1%Z (-6)%Z
              end in
            let inv_k_sv := NsvRatio 1%Z k in
            let '(in_a, in_b_opt) :=
              match add_opt with
              | Some (a0, a1, _) => (a0, Some a1)
              | None => (rms_in, rms_res_opt)
              end in
            let sb0 := nsb_init in
            let '(id_a,  sb1)  := nsb_alloc sb0 "a_sbuf" 128%nat 128%nat NkiF32 false in
            let '(id_b,  sb2)  := nsb_alloc sb1 "b_sbuf" 128%nat 128%nat NkiF32 false in
            let '(id_h,  sb3)  := nsb_alloc sb2 "h_fp32" 128%nat 128%nat NkiF32 false in
            let '(id_sq, sb4)  := nsb_alloc sb3 "sq_fp32" 128%nat 128%nat NkiF32 false in
            let '(id_xn, sb5)  := nsb_alloc sb4 "x_norm_bf" 128%nat 128%nat NkiBF16 false in
            let '(id_xt, sb6)  := nsb_alloc sb5 "x_t_bf" 128%nat 128%nat NkiBF16 false in
            let '(id_g,  sb7)  := nsb_alloc sb6 "g_sbuf" 1%nat 128%nat NkiF32 false in
            let '(id_gb, sb8)  := nsb_alloc sb7 "g_bcast" 128%nat 128%nat NkiF32 false in
            let '(id_w,  sb9)  := nsb_alloc sb8 "w_tile" 128%nat tile_n NkiBF16 false in
            let '(id_c,  sb10) := nsb_alloc sb9 "c_sbuf" 128%nat tile_n out_dt false in
            let '(id_ps, sb11) := nsb_alloc sb10 "part_sum" 128%nat 1%nat NkiF32 false in
            let '(id_ts, sb12) := nsb_alloc sb11 "tot_sum" 128%nat 1%nat NkiF32 false in
            let '(id_rm, sb13) := nsb_alloc sb12 "rms_sbuf" 128%nat 1%nat NkiF32 false in
            let '(id_ir, sb14) := nsb_alloc sb13 "inv_rms" 128%nat 1%nat NkiF32 false in
            let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
            let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
            let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
            let load_h :=
              match in_b_opt with
              | Some b1 =>
                  [nki_tile_load_2d id_a "a_sbuf" (buf_var in_a) 128%Z 128%Z m0 m_cur k0 k_cur [];
                   nki_tile_load_2d id_b "b_sbuf" (buf_var b1) 128%Z 128%Z m0 m_cur k0 k_cur [];
                   NsTensorBinary (nki_var_ref "h_fp32") (nki_var_ref "a_sbuf") (nki_var_ref "b_sbuf") NkiAdd]
              | None =>
                  [nki_tile_load_2d id_h "h_fp32" (buf_var in_a) 128%Z 128%Z m0 m_cur k0 k_cur []]
              end in
            let apply_w :=
              match wb_opt with
              | Some wb =>
                  [nki_tile_load_row1 id_g "g_sbuf" (buf_var wb) 128%Z (NixConst 0%Z) k0 k_cur;
                   NsStreamShuffleBcastRow "g_bcast" "g_sbuf" 128%nat;
                   NsTensorBinary (nki_var_ref "h_fp32") (nki_var_ref "h_fp32") (nki_var_ref "g_bcast") NkiMul]
              | None => []
              end in
            let body := [
              NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
                NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                NsSbufZero id_ts "tot_sum";
                NsFor "ki" (NixConst (ceil_div_z k 128%Z)) ([
                  NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                  NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0))
                ] ++ load_h ++ [
                  NsTensorBinary (nki_var_ref "sq_fp32") (nki_var_ref "h_fp32") (nki_var_ref "h_fp32") NkiMul;
                  NsTensorReduce (nki_var_ref "part_sum") (nki_var_ref "sq_fp32") NkiAdd;
                  NsTensorBinary (nki_var_ref "tot_sum") (nki_var_ref "tot_sum") (nki_var_ref "part_sum") NkiAdd
                ]);
                NsTensorScalar (nki_var_ref "rms_sbuf") (nki_var_ref "tot_sum")
                  NkiMul inv_k_sv (Some (NkiAdd, eps_sv)) (tss_offload_ve_to_se sched);
                NsActivation (nki_var_ref "inv_rms") (nki_var_ref "rms_sbuf") NkiActRsqrt None;
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) [
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0));
                  NsFor "ki" (NixConst (ceil_div_z k 128%Z)) ([
                    NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                    NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0))
                  ] ++ load_h ++ [
                    NsTensorScalar (nki_var_ref "h_fp32") (nki_var_ref "h_fp32")
                      NkiMul (NsvTensor (nki_var_ref "inv_rms")) None false
                  ] ++ apply_w ++ [
                    NsSbufCopy (nki_var_ref "x_norm_bf") (nki_var_ref "h_fp32");
                    NsTranspose 7%Z "t_psum" "x_t_bf" "x_norm_bf" true;
                    nki_tile_load_2d id_w "w_tile" (buf_var mm_rhs) 128%Z tile_n_z k0 k_cur n0 n_cur [];
                    NsMatmulLoopStep 0%Z "ki" "c_psum" "x_t_bf" "w_tile" false
                  ]);
                  NsPsumDrain 0%Z "c_sbuf" "c_psum" (nki_dual_drain_flag sched 0%Z);
                  NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                             (nki_ref2 "c_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                ]
              ]
            ] in
            let pre := [
              NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
              NsPsumAlloc 0%Z "c_psum" 128%nat tile_n;
              NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
            ] in
            let in_ids := nat_dedup
              (in_a :: (match in_b_opt with Some b => [b] | None => [] end) ++
                       (match wb_opt with Some w => [w] | None => [] end) ++ [mm_rhs]) in
            let nk := mk_nki_kernel sym (map buf_var in_ids) ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                        (nsb_finish sb14 pre body) in
            Some (nk, nat_dedup inter_bufs, nat_dedup (in_ids ++ [mm_out]), [mm_out])
          else None
      | _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 8.2 Fused [[contraction; add?; rmsnorm]] *)

Definition build_nki_fused_gemm_add_rmsnorm (sched : tile_schedule_spec) (sym : string)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (add_opt : option (nat * nat * nat))
    (st_rms : bound_pipeline_stage) (r : bound_row_reduce)
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match brr_kind r with
  | RowNormSumSq =>
      match stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c),
            stage_buf st_rms (brr_input_buf r), stage_buf_opt st_rms (brr_residual_buf r),
            stage_buf_opt st_rms (brr_weight_buf r), stage_buf st_rms (brr_out_buf r) with
      | Some mm_lhs, Some mm_rhs, Some mm_out, Some rms_in, Some rms_res_opt, Some wb_opt, Some rms_out =>
          let m := bc_m c in let n := bc_n c in let k := bc_k c in
          let '(chain_ok, c_res_opt, inter_bufs) :=
            match add_opt with
            | Some (a0, a1, a_out) =>
                let c_other :=
                  if Nat.eqb a0 mm_out then Some a1
                  else if Nat.eqb a1 mm_out then Some a0
                  else None in
                match c_other with
                | Some cb => (Nat.eqb a_out rms_in, Some cb, [mm_out; a_out])
                | None => (false, None, [])
                end
            | None =>
                if Nat.eqb mm_out rms_in then (true, rms_res_opt, [mm_out])
                else match rms_res_opt with
                     | Some rb => if Nat.eqb mm_out rb then (true, Some rms_in, [mm_out]) else (false, None, [])
                     | None => (false, None, [])
                     end
            end in
          if chain_ok && (brr_m r =? m)%Z && (brr_n r =? n)%Z &&
             (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
             negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
             dead_intermediates_okb inter_bufs live_after then
            let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
            let tile_n_z := Z.of_nat tile_n in
            let out_dt := floating_to_nki_dtype (brr_out_dtype r) in
            let eps_sv :=
              match brr_eps_bits r with
              | Some bits => match fp32_bits_to_nki_scalar bits with Some sv => sv | None => NsvSci 1%Z (-6)%Z end
              | None => NsvSci 1%Z (-6)%Z
              end in
            let inv_n_sv := NsvRatio 1%Z n in
            let sb0 := nsb_init in
            let '(id_ar, sb1)  := nsb_alloc sb0 "a_raw" 128%nat 128%nat NkiBF16 false in
            let '(id_at, sb2)  := nsb_alloc sb1 "a_t" 128%nat 128%nat NkiBF16 false in
            let '(id_bt, sb3)  := nsb_alloc sb2 "b_tile" 128%nat tile_n NkiBF16 false in
            let '(id_ab, sb4)  := nsb_alloc sb3 "ab_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_cs, sb5)  := nsb_alloc sb4 "c_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_h,  sb6)  := nsb_alloc sb5 "h_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_sq, sb7)  := nsb_alloc sb6 "sq_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_g,  sb8)  := nsb_alloc sb7 "g_sbuf" 1%nat tile_n NkiF32 false in
            let '(id_gb, sb9)  := nsb_alloc sb8 "g_bcast" 128%nat tile_n NkiF32 false in
            let '(id_y,  sb10) := nsb_alloc sb9 "y_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_yb, sb11) := nsb_alloc sb10 "y_bf" 128%nat tile_n NkiBF16 false in
            let '(id_ps, sb12) := nsb_alloc sb11 "part_sum" 128%nat 1%nat NkiF32 false in
            let '(id_ts, sb13) := nsb_alloc sb12 "tot_sum" 128%nat 1%nat NkiF32 false in
            let '(id_rm, sb14) := nsb_alloc sb13 "rms_sbuf" 128%nat 1%nat NkiF32 false in
            let '(id_ir, sb15) := nsb_alloc sb14 "inv_rms" 128%nat 1%nat NkiF32 false in
            let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
            let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
            let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
            let compute_h := [
              NsFor "ki" (NixConst (ceil_div_z k 128%Z)) [
                NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                nki_tile_load_2d id_ar "a_raw" (buf_var mm_lhs) 128%Z 128%Z m0 m_cur k0 k_cur [];
                nki_tile_load_2d id_bt "b_tile" (buf_var mm_rhs) 128%Z tile_n_z k0 k_cur n0 n_cur [];
                NsTranspose 7%Z "t_psum" "a_t" "a_raw" true;
                NsMatmulLoopStep 0%Z "ki" "c_psum" "a_t" "b_tile" false
              ];
              NsPsumDrain 0%Z "ab_sbuf" "c_psum" (nki_dual_drain_flag sched 0%Z);
              NsSbufZero id_h "h_sbuf"
            ] ++ match c_res_opt with
                 | Some cb =>
                     [NsSbufZero id_cs "c_sbuf";
                      NsDmaLoad (nki_ref2 "c_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                (nki_ref2 (buf_var cb) m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur));
                      NsTensorBinary (nki_ref2 "h_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                     (nki_ref2 "ab_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                     (nki_ref2 "c_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur) NkiAdd]
                 | None =>
                     [NsSbufCopy (nki_ref2 "h_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                 (nki_ref2 "ab_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
                 end in
            let apply_w :=
              match wb_opt with
              | Some wb =>
                  [nki_tile_load_row1 id_g "g_sbuf" (buf_var wb) tile_n_z (NixConst 0%Z) n0 n_cur;
                   NsStreamShuffleBcastRow "g_bcast" "g_sbuf" tile_n;
                   NsTensorBinary (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                  (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                  (nki_ref2 "g_bcast" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur) NkiMul]
              | None => []
              end in
            let store_y :=
              match out_dt with
              | NkiBF16 =>
                  [NsSbufCopy (nki_ref2 "y_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                              (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
                   NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                              (nki_ref2 "y_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
              | _ =>
                  [NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                              (nki_ref2 "y_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
              end in
            let body := [
              NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
                NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                NsSbufZero id_ts "tot_sum";
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
                ] ++ compute_h ++ [
                  NsTensorBinary (nki_var_ref "sq_sbuf") (nki_var_ref "h_sbuf") (nki_var_ref "h_sbuf") NkiMul;
                  NsTensorReduce (nki_var_ref "part_sum") (nki_var_ref "sq_sbuf") NkiAdd;
                  NsTensorBinary (nki_var_ref "tot_sum") (nki_var_ref "tot_sum") (nki_var_ref "part_sum") NkiAdd
                ]);
                NsTensorScalar (nki_var_ref "rms_sbuf") (nki_var_ref "tot_sum")
                  NkiMul inv_n_sv (Some (NkiAdd, eps_sv)) (tss_offload_ve_to_se sched);
                NsActivation (nki_var_ref "inv_rms") (nki_var_ref "rms_sbuf") NkiActRsqrt None;
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
                ] ++ compute_h ++ [
                  NsTensorScalar (nki_var_ref "y_sbuf") (nki_var_ref "h_sbuf")
                    NkiMul (NsvTensor (nki_var_ref "inv_rms")) None false
                ] ++ apply_w ++ store_y)
              ]
            ] in
            let pre := [
              NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
              NsPsumAlloc 0%Z "c_psum" 128%nat tile_n;
              NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
            ] in
            let in_ids := nat_dedup
              ([mm_lhs; mm_rhs] ++ (match c_res_opt with Some cb => [cb] | None => [] end) ++
               (match wb_opt with Some w => [w] | None => [] end)) in
            let nk := mk_nki_kernel sym (map buf_var in_ids) ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                        (nsb_finish sb15 pre body) in
            Some (nk, nat_dedup inter_bufs, nat_dedup (in_ids ++ [rms_out]), [rms_out])
          else None
      | _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 8.3 Fused [[contraction; softmax]] (BMM/GEMM + Online Softmax) *)

Definition build_nki_fused_bmm_softmax (sched : tile_schedule_spec) (sym : string)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (st_sm : bound_pipeline_stage) (r : bound_row_reduce)
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match brr_kind r with
  | RowSoftmax =>
      match stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c),
            stage_buf st_sm (brr_input_buf r), stage_buf st_sm (brr_out_buf r) with
      | Some qb, Some kb, Some sb_mid, Some sm_in, Some ob =>
          let bsz := bc_batch c in let m := bc_m c in let n := bc_n c in let k := bc_k c in
          if Nat.eqb sb_mid sm_in && (brr_m r =? (bsz * m)%Z)%Z && (brr_n r =? n)%Z &&
             (bc_n_q_heads c =? 1)%Z && negb (bc_lhs_transposed c) &&
             dead_intermediates_okb [sb_mid] live_after then
            let tile_n : nat :=
              if bc_rhs_transposed c then 128%nat
              else if (n <=? 128)%Z then 128%nat else 512%nat in
            let tile_n_z := Z.of_nat tile_n in
            let out_dt := floating_to_nki_dtype (brr_out_dtype r) in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id c) (bsd_expr (bc_epilogue c)) with
              | Some bits => fp32_bits_to_nki_scalar bits
              | None =>
                  match brr_scale_bits r with
                  | Some bits => fp32_bits_to_nki_scalar bits
                  | None => None
                  end
              end in
            let neg_big := NsvSci (-1)%Z 30%Z in
            let sb0 := nsb_init in
            let '(id_qr,  sb1)  := nsb_alloc sb0 "q_raw" 128%nat 128%nat NkiBF16 false in
            let '(id_qt,  sb2)  := nsb_alloc sb1 "q_t" 128%nat 128%nat NkiBF16 false in
            let '(id_kr,  sb3)  := nsb_alloc sb2 "k_raw" 128%nat 128%nat NkiBF16 false in
            let '(id_kt,  sb4)  := nsb_alloc sb3 "k_tile" 128%nat tile_n NkiBF16 false in
            let '(id_s,   sb5)  := nsb_alloc sb4 "s_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_sh,  sb6)  := nsb_alloc sb5 "shifted" 128%nat tile_n NkiF32 false in
            let '(id_exp, sb7)  := nsb_alloc sb6 "exp_sbuf" 128%nat tile_n NkiF32 false in
            let '(id_obf, sb8)  := nsb_alloc sb7 "out_bf" 128%nat tile_n NkiBF16 false in
            let '(id_mr,  sb9)  := nsb_alloc sb8 "m_run" 128%nat 1%nat NkiF32 false in
            let '(id_mc,  sb10) := nsb_alloc sb9 "m_cur_buf" 128%nat 1%nat NkiF32 false in
            let '(id_mn,  sb11) := nsb_alloc sb10 "m_new" 128%nat 1%nat NkiF32 false in
            let '(id_md,  sb12) := nsb_alloc sb11 "m_diff" 128%nat 1%nat NkiF32 false in
            let '(id_al,  sb13) := nsb_alloc sb12 "alpha" 128%nat 1%nat NkiF32 false in
            let '(id_lt,  sb14) := nsb_alloc sb13 "l_tile" 128%nat 1%nat NkiF32 false in
            let '(id_lr,  sb15) := nsb_alloc sb14 "l_run" 128%nat 1%nat NkiF32 false in
            let '(id_il,  sb16) := nsb_alloc sb15 "inv_l" 128%nat 1%nat NkiF32 false in
            let b_pref := if (1 <? bsz)%Z then [NdsIndex (NixVar "bi")] else [] in
            let out_shape := if (1 <? bsz)%Z then [NixConst bsz; NixConst m; NixConst n]
                             else [NixConst m; NixConst n] in
            let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
            let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
            let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
            let load_k :=
              if bc_rhs_transposed c then
                [nki_tile_load_2d id_kr "k_raw" (buf_var kb) 128%Z 128%Z n0 n_cur k0 k_cur b_pref;
                 NsTranspose 7%Z "t_psum" "k_tile" "k_raw" true]
              else
                [nki_tile_load_2d id_kt "k_tile" (buf_var kb) 128%Z tile_n_z k0 k_cur n0 n_cur b_pref] in
            let compute_s := [
              NsFor "ki" (NixConst (ceil_div_z k 128%Z)) ([
                NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                nki_tile_load_2d id_qr "q_raw" (buf_var qb) 128%Z 128%Z m0 m_cur k0 k_cur b_pref;
                NsTranspose 7%Z "t_psum" "q_t" "q_raw" true
              ] ++ load_k ++ [
                NsMatmulLoopStep 0%Z "ki" "s_psum" "q_t" "k_tile" false
              ]);
              NsPsumDrain 0%Z "s_sbuf" "s_psum" (nki_dual_drain_flag sched 0%Z)
            ] ++ match scale_opt with
                 | Some sv => [NsTensorScalar (nki_var_ref "s_sbuf") (nki_var_ref "s_sbuf")
                                 NkiMul sv None (tss_offload_ve_to_se sched)]
                 | None => []
                 end ++ [
              NsIfGuard (NcondCmp NcmpLt n_cur (NixConst tile_n_z))
                [nki_fill_slice_const (nki_ref2 "s_sbuf" (NixConst 0%Z) (NixConst 128%Z) n_cur (NixConst tile_n_z)) neg_big]
                []
            ] in
            let store_y :=
              match out_dt with
              | NkiBF16 =>
                  [NsSbufCopy (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                              (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur);
                   NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                 (b_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange n0 (NixAdd n0 n_cur)]))
                              (nki_ref2 "out_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
              | _ =>
                  [NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                 (b_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange n0 (NixAdd n0 n_cur)]))
                              (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)]
              end in
            let m_loop := [
              NsFor "mi" (NixConst (ceil_div_z m 128%Z)) ([
                NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0))
              ] ++ nki_fill_const id_mr "m_run" neg_big ++ [
                NsSbufZero id_lr "l_run";
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
                ] ++ compute_s ++ [
                  NsTensorReduce (nki_var_ref "m_cur_buf") (nki_var_ref "s_sbuf") NkiMax;
                  NsTensorBinary (nki_var_ref "m_new") (nki_var_ref "m_run") (nki_var_ref "m_cur_buf") NkiMax;
                  NsTensorBinary (nki_var_ref "m_diff") (nki_var_ref "m_run") (nki_var_ref "m_new") NkiSub;
                  NsActivation (nki_var_ref "alpha") (nki_var_ref "m_diff") NkiActExp None;
                  NsTensorScalar (nki_var_ref "shifted") (nki_var_ref "s_sbuf")
                    NkiSub (NsvTensor (nki_var_ref "m_new")) None false;
                  NsActivation (nki_var_ref "exp_sbuf") (nki_var_ref "shifted") NkiActExp None;
                  NsTensorReduce (nki_ref2 "l_tile" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                                 (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur) NkiAdd;
                  NsTensorBinary (nki_var_ref "l_run") (nki_var_ref "l_run") (nki_var_ref "alpha") NkiMul;
                  NsTensorBinary (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                                 (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                                 (nki_ref2 "l_tile" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z)) NkiAdd;
                  NsSbufCopy (nki_var_ref "m_run") (nki_var_ref "m_new")
                ]);
                NsReciprocal (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                             (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z)) true;
                NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) ([
                  NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                  NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0))
                ] ++ compute_s ++ [
                  NsTensorScalar (nki_var_ref "shifted") (nki_var_ref "s_sbuf")
                    NkiSub (NsvTensor (nki_var_ref "m_run")) None false;
                  NsActivation (nki_var_ref "exp_sbuf") (nki_var_ref "shifted") NkiActExp None;
                  NsTensorScalar (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                 (nki_ref2 "exp_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                                 NkiMul (NsvTensor (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))) None false
                ] ++ store_y)
              ])
            ] in
            let body := if (1 <? bsz)%Z then [NsFor "bi" (NixConst bsz) m_loop] else m_loop in
            let pre := [
              NsHbmAlloc "out_hbm" out_shape out_dt true;
              NsPsumAlloc 0%Z "s_psum" 128%nat tile_n;
              NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
            ] in
            let nk := mk_nki_kernel sym [buf_var qb; buf_var kb] ["out_hbm"] (tss_sbuf_ssa_unpin sched) 1%Z
                        (nsb_finish sb16 pre body) in
            Some (nk, [sb_mid], [qb; kb; ob], [ob])
          else None
      | _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 8.4 Fused SwiGLU (3-stage [gate; up; silu*mul] and 4-stage [+ down_proj]) *)

Definition build_nki_fused_swiglu (sched : tile_schedule_spec) (sym : string)
    (st_g : bound_pipeline_stage) (cg : bound_contraction)
    (st_u : bound_pipeline_stage) (cu : bound_contraction)
    (st_e : bound_pipeline_stage)
    (down_opt : option (bound_pipeline_stage * bound_contraction))
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st_g (bc_lhs_buf cg), stage_buf st_g (bc_rhs_buf cg), stage_buf st_g (bc_out_buf cg),
        stage_buf st_u (bc_lhs_buf cu), stage_buf st_u (bc_rhs_buf cu), stage_buf st_u (bc_out_buf cu),
        match_elem_silu_mul_stage st_e with
  | Some xg, Some wg, Some g_out, Some xu, Some wu, Some u_out, Some (eg, eu, e_out, e_dt) =>
      let m := bc_m cg in let n := bc_n cg in let k := bc_k cg in
      if Nat.eqb xg xu && Nat.eqb g_out eg && Nat.eqb u_out eu &&
         (bc_m cu =? m)%Z && (bc_n cu =? n)%Z && (bc_k cu =? k)%Z &&
         (bc_batch cg =? 1)%Z && (bc_batch cu =? 1)%Z &&
         negb (bc_lhs_transposed cg) && negb (bc_rhs_transposed cg) &&
         negb (bc_lhs_transposed cu) && negb (bc_rhs_transposed cu) then
        match down_opt with
        | None =>
            let inter := [g_out; u_out] in
            if dead_intermediates_okb inter live_after then
              let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
              let tile_n_z := Z.of_nat tile_n in
              let out_dt := floating_to_nki_dtype e_dt in
              let sb0 := nsb_init in
              let '(id_xr, sb1) := nsb_alloc sb0 "x_raw" 128%nat 128%nat NkiBF16 false in
              let '(id_xt, sb2) := nsb_alloc sb1 "x_t" 128%nat 128%nat NkiBF16 false in
              let '(id_wg, sb3) := nsb_alloc sb2 "w_gate" 128%nat tile_n NkiBF16 false in
              let '(id_wu, sb4) := nsb_alloc sb3 "w_up" 128%nat tile_n NkiBF16 false in
              let '(id_gs, sb5) := nsb_alloc sb4 "gate_sbuf" 128%nat tile_n NkiF32 false in
              let '(id_us, sb6) := nsb_alloc sb5 "up_sbuf" 128%nat tile_n NkiF32 false in
              let '(id_si, sb7) := nsb_alloc sb6 "silu_sbuf" 128%nat tile_n NkiF32 false in
              let '(id_os, sb8) := nsb_alloc sb7 "out_sbuf" 128%nat tile_n out_dt false in
              let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
              let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
              let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
              let body := [
                NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
                  NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                  NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                  NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) [
                    NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
                    NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0));
                    NsFor "ki" (NixConst (ceil_div_z k 128%Z)) [
                      NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                      NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                      nki_tile_load_2d id_xr "x_raw" (buf_var xg) 128%Z 128%Z m0 m_cur k0 k_cur [];
                      NsTranspose 7%Z "t_psum" "x_t" "x_raw" true;
                      nki_tile_load_2d id_wg "w_gate" (buf_var wg) 128%Z tile_n_z k0 k_cur n0 n_cur [];
                      nki_tile_load_2d id_wu "w_up" (buf_var wu) 128%Z tile_n_z k0 k_cur n0 n_cur [];
                      NsMatmulLoopStep 0%Z "ki" "gate_psum" "x_t" "w_gate" false;
                      NsMatmulLoopStep 1%Z "ki" "up_psum" "x_t" "w_up" false
                    ];
                    NsPsumDrain 0%Z "gate_sbuf" "gate_psum" (nki_dual_drain_flag sched 0%Z);
                    NsPsumDrain 1%Z "up_sbuf" "up_psum" (nki_dual_drain_flag sched 1%Z);
                    NsActivation (nki_var_ref "silu_sbuf") (nki_var_ref "gate_sbuf") NkiActSilu None;
                    NsTensorBinary (nki_var_ref "silu_sbuf") (nki_var_ref "silu_sbuf") (nki_var_ref "up_sbuf") NkiMul;
                    NsSbufCopy (nki_var_ref "out_sbuf") (nki_var_ref "silu_sbuf");
                    NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                               (nki_ref2 "out_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
                  ]
                ]
              ] in
              let pre := [
                NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
                NsPsumAlloc 0%Z "gate_psum" 128%nat tile_n;
                NsPsumAlloc 1%Z "up_psum" 128%nat tile_n;
                NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
              ] in
              let nk := mk_nki_kernel sym [buf_var xg; buf_var wg; buf_var wu] ["out_hbm"]
                          (tss_sbuf_ssa_unpin sched) 1%Z (nsb_finish sb8 pre body) in
              Some (nk, inter, [xg; wg; wu; e_out], [e_out])
            else None
        | Some (st_d, cd) =>
            match stage_buf st_d (bc_lhs_buf cd), stage_buf st_d (bc_rhs_buf cd), stage_buf st_d (bc_out_buf cd) with
            | Some d_lhs, Some wd, Some d_out =>
                let d_n := bc_n cd in
                let inter := [g_out; u_out; e_out] in
                if Nat.eqb e_out d_lhs && (bc_m cd =? m)%Z && (bc_k cd =? n)%Z &&
                   (bc_batch cd =? 1)%Z && negb (bc_lhs_transposed cd) && negb (bc_rhs_transposed cd) &&
                   dead_intermediates_okb inter live_after then
                  let tile_dn : nat := if (d_n <=? 128)%Z then 128%nat else 512%nat in
                  let tile_dn_z := Z.of_nat tile_dn in
                  let out_dt := floating_to_nki_dtype (bc_out_dtype cd) in
                  let sb0 := nsb_init in
                  let '(id_xr, sb1) := nsb_alloc sb0 "x_raw" 128%nat 128%nat NkiBF16 false in
                  let '(id_xt, sb2) := nsb_alloc sb1 "x_t" 128%nat 128%nat NkiBF16 false in
                  let '(id_wg, sb3) := nsb_alloc sb2 "w_gate" 128%nat 128%nat NkiBF16 false in
                  let '(id_wu, sb4) := nsb_alloc sb3 "w_up" 128%nat 128%nat NkiBF16 false in
                  let '(id_gs, sb5) := nsb_alloc sb4 "gate_sbuf" 128%nat 128%nat NkiF32 false in
                  let '(id_us, sb6) := nsb_alloc sb5 "up_sbuf" 128%nat 128%nat NkiF32 false in
                  let '(id_hb, sb7) := nsb_alloc sb6 "h_bf" 128%nat 128%nat NkiBF16 false in
                  let '(id_ht, sb8) := nsb_alloc sb7 "h_t" 128%nat 128%nat NkiBF16 false in
                  let '(id_wd, sb9) := nsb_alloc sb8 "w_down" 128%nat tile_dn NkiBF16 false in
                  let '(id_os, sb10) := nsb_alloc sb9 "out_sbuf" 128%nat tile_dn out_dt false in
                  let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
                  let dn0 := NixVar "dn0" in let dn_cur := NixVar "dn_cur" in
                  let h0 := NixVar "h0" in let h_cur := NixVar "h_cur" in
                  let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
                  let body := [
                    NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
                      NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                      NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                      NsFor "dni" (NixConst (ceil_div_z d_n tile_dn_z)) [
                        NsLetIndex "dn0" (NixMul (NixVar "dni") (NixConst tile_dn_z));
                        NsLetIndex "dn_cur" (NixMin (NixConst tile_dn_z) (NixSub (NixConst d_n) dn0));
                        NsFor "hi" (NixConst (ceil_div_z n 128%Z)) [
                          NsLetIndex "h0" (NixMul (NixVar "hi") (NixConst 128%Z));
                          NsLetIndex "h_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst n) h0));
                          NsFor "ki" (NixConst (ceil_div_z k 128%Z)) [
                            NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                            NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                            nki_tile_load_2d id_xr "x_raw" (buf_var xg) 128%Z 128%Z m0 m_cur k0 k_cur [];
                            NsTranspose 7%Z "t_psum" "x_t" "x_raw" true;
                            nki_tile_load_2d id_wg "w_gate" (buf_var wg) 128%Z 128%Z k0 k_cur h0 h_cur [];
                            nki_tile_load_2d id_wu "w_up" (buf_var wu) 128%Z 128%Z k0 k_cur h0 h_cur [];
                            NsMatmulLoopStep 0%Z "ki" "gate_psum" "x_t" "w_gate" false;
                            NsMatmulLoopStep 1%Z "ki" "up_psum" "x_t" "w_up" false
                          ];
                          NsPsumDrain 0%Z "gate_sbuf" "gate_psum" (nki_dual_drain_flag sched 0%Z);
                          NsPsumDrain 1%Z "up_sbuf" "up_psum" (nki_dual_drain_flag sched 1%Z);
                          NsActivation (nki_var_ref "gate_sbuf") (nki_var_ref "gate_sbuf") NkiActSilu None;
                          NsTensorBinary (nki_var_ref "gate_sbuf") (nki_var_ref "gate_sbuf") (nki_var_ref "up_sbuf") NkiMul;
                          NsSbufZero id_hb "h_bf";
                          NsSbufCopy (nki_ref2 "h_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur)
                                     (nki_ref2 "gate_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) h_cur);
                          NsTranspose 7%Z "t_psum" "h_t" "h_bf" true;
                          nki_tile_load_2d id_wd "w_down" (buf_var wd) 128%Z tile_dn_z h0 h_cur dn0 dn_cur [];
                          NsMatmulLoopStep 2%Z "hi" "out_psum" "h_t" "w_down" false
                        ];
                        NsPsumDrain 2%Z "out_sbuf" "out_psum" (nki_dual_drain_flag sched 2%Z);
                        NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) dn0 (NixAdd dn0 dn_cur))
                                   (nki_ref2 "out_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) dn_cur)
                      ]
                    ]
                  ] in
                  let pre := [
                    NsHbmAlloc "out_hbm" [NixConst m; NixConst d_n] out_dt true;
                    NsPsumAlloc 0%Z "gate_psum" 128%nat 128%nat;
                    NsPsumAlloc 1%Z "up_psum" 128%nat 128%nat;
                    NsPsumAlloc 2%Z "out_psum" 128%nat tile_dn;
                    NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
                  ] in
                  let nk := mk_nki_kernel sym [buf_var xg; buf_var wg; buf_var wu; buf_var wd] ["out_hbm"]
                              (tss_sbuf_ssa_unpin sched) 1%Z (nsb_finish sb10 pre body) in
                  Some (nk, inter, [xg; wg; wu; wd; d_out], [d_out])
                else None
            | _, _, _ => None
            end
        end
      else None
  | _, _, _, _, _, _, _ => None
  end.

(** *** 8.5 Fused LoRA ([Y = X@W + (X@A)@B] sharing [y_psum] on-chip) *)

Definition build_nki_fused_lora (sched : tile_schedule_spec) (sym : string)
    (st_w : bound_pipeline_stage) (cw : bound_contraction)
    (st_a : bound_pipeline_stage) (ca : bound_contraction)
    (st_b : bound_pipeline_stage) (cb : bound_contraction)
    (add_opt : option bound_pipeline_stage)
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stage_buf st_w (bc_lhs_buf cw), stage_buf st_w (bc_rhs_buf cw), stage_buf st_w (bc_out_buf cw),
        stage_buf st_a (bc_lhs_buf ca), stage_buf st_a (bc_rhs_buf ca), stage_buf st_a (bc_out_buf ca),
        stage_buf st_b (bc_lhs_buf cb), stage_buf st_b (bc_rhs_buf cb), stage_buf st_b (bc_out_buf cb) with
  | Some xw, Some wb, Some w_out, Some xa, Some ab, Some a_out, Some blhs, Some bb, Some b_out =>
      let m := bc_m cw in let n := bc_n cw in let k := bc_k cw in let r_dim := bc_n ca in
      let '(chain_ok, final_out, out_fmt, inter) :=
        match add_opt with
        | Some st_add =>
            match match_elem_add_stage st_add with
            | Some (e1, e2, e_out, _) =>
                let ok :=
                  (Nat.eqb e1 w_out && Nat.eqb e2 b_out) ||
                  (Nat.eqb e1 b_out && Nat.eqb e2 w_out) in
                (ok, e_out, bc_out_dtype cb, [w_out; a_out; b_out])
            | None => (false, 0%nat, Binary32, [])
            end
        | None =>
            (* 3-stage: cb's epilogue adds w_out to dot(h, B) *)
            let reads_w := existsb (fun p => match stage_buf st_b p with Some b => Nat.eqb b w_out | None => false end)
                                   (bc_epilogue_extra_reads cb) in
            (reads_w, b_out, bc_out_dtype cb, [w_out; a_out])
        end in
      if chain_ok && Nat.eqb xw xa && Nat.eqb a_out blhs &&
         (bc_m ca =? m)%Z && (bc_k ca =? k)%Z &&
         (bc_m cb =? m)%Z && (bc_k cb =? r_dim)%Z && (bc_n cb =? n)%Z &&
         (bc_batch cw =? 1)%Z && (bc_batch ca =? 1)%Z && (bc_batch cb =? 1)%Z &&
         negb (bc_lhs_transposed cw) && negb (bc_rhs_transposed cw) &&
         negb (bc_lhs_transposed ca) && negb (bc_rhs_transposed ca) &&
         negb (bc_lhs_transposed cb) && negb (bc_rhs_transposed cb) &&
         dead_intermediates_okb inter live_after then
        let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
        let tile_n_z := Z.of_nat tile_n in
        let out_dt := floating_to_nki_dtype out_fmt in
        let sb0 := nsb_init in
        let '(id_xr, sb1) := nsb_alloc sb0 "x_raw" 128%nat 128%nat NkiBF16 false in
        let '(id_xt, sb2) := nsb_alloc sb1 "x_t" 128%nat 128%nat NkiBF16 false in
        let '(id_at, sb3) := nsb_alloc sb2 "a_tile" 128%nat 128%nat NkiBF16 false in
        let '(id_hs, sb4) := nsb_alloc sb3 "h_sbuf" 128%nat 128%nat NkiBF16 false in
        let '(id_ht, sb5) := nsb_alloc sb4 "h_t" 128%nat 128%nat NkiBF16 false in
        let '(id_bt, sb6) := nsb_alloc sb5 "b_tile" 128%nat tile_n NkiBF16 false in
        let '(id_wt, sb7) := nsb_alloc sb6 "w_tile" 128%nat tile_n NkiBF16 false in
        let '(id_os, sb8) := nsb_alloc sb7 "out_sbuf" 128%nat tile_n out_dt false in
        let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
        let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
        let r0 := NixVar "r0" in let r_cur := NixVar "r_cur" in
        let k0 := NixVar "k0" in let k_cur := NixVar "k_cur" in
        let body := [
          NsFor "mi" (NixConst (ceil_div_z m 128%Z)) [
            NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
            NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
            NsFor "ni" (NixConst (ceil_div_z n tile_n_z)) [
              NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst tile_n_z));
              NsLetIndex "n_cur" (NixMin (NixConst tile_n_z) (NixSub (NixConst n) n0));
              NsFor "ri" (NixConst (ceil_div_z r_dim 128%Z)) [
                NsLetIndex "r0" (NixMul (NixVar "ri") (NixConst 128%Z));
                NsLetIndex "r_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst r_dim) r0));
                NsFor "ki" (NixConst (ceil_div_z k 128%Z)) [
                  NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                  NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                  nki_tile_load_2d id_xr "x_raw" (buf_var xw) 128%Z 128%Z m0 m_cur k0 k_cur [];
                  nki_tile_load_2d id_at "a_tile" (buf_var ab) 128%Z 128%Z k0 k_cur r0 r_cur [];
                  NsTranspose 7%Z "t_psum" "x_t" "x_raw" true;
                  NsMatmulLoopStep 0%Z "ki" "h_psum" "x_t" "a_tile" false
                ];
                NsPsumDrain 0%Z "h_sbuf" "h_psum" (nki_dual_drain_flag sched 0%Z);
                NsTranspose 7%Z "t_psum" "h_t" "h_sbuf" true;
                nki_tile_load_2d id_bt "b_tile" (buf_var bb) 128%Z tile_n_z r0 r_cur n0 n_cur [];
                NsMatmulLoopStep 1%Z "ri" "y_psum" "h_t" "b_tile" false
              ];
              NsFor "ki" (NixConst (ceil_div_z k 128%Z)) [
                NsLetIndex "k0" (NixMul (NixVar "ki") (NixConst 128%Z));
                NsLetIndex "k_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst k) k0));
                nki_tile_load_2d id_xr "x_raw" (buf_var xw) 128%Z 128%Z m0 m_cur k0 k_cur [];
                nki_tile_load_2d id_wt "w_tile" (buf_var wb) 128%Z tile_n_z k0 k_cur n0 n_cur [];
                NsTranspose 7%Z "t_psum" "x_t" "x_raw" true;
                NsMatmul 1%Z "y_psum" "x_t" "w_tile" true false
              ];
              NsPsumDrain 1%Z "out_sbuf" "y_psum" (nki_dual_drain_flag sched 1%Z);
              NsDmaStore (nki_ref2 "out_hbm" m0 (NixAdd m0 m_cur) n0 (NixAdd n0 n_cur))
                         (nki_ref2 "out_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) n_cur)
            ]
          ]
        ] in
        let pre := [
          NsHbmAlloc "out_hbm" [NixConst m; NixConst n] out_dt true;
          NsPsumAlloc 0%Z "h_psum" 128%nat 128%nat;
          NsPsumAlloc 1%Z "y_psum" 128%nat tile_n;
          NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
        ] in
        let nk := mk_nki_kernel sym [buf_var xw; buf_var wb; buf_var ab; buf_var bb] ["out_hbm"]
                    (tss_sbuf_ssa_unpin sched) 1%Z (nsb_finish sb8 pre body) in
        Some (nk, inter, [xw; wb; ab; bb; final_out], [final_out])
      else None
  | _, _, _, _, _, _, _, _, _ => None
  end.

(** *** 8.6 Fused Online SDPA & GQA Causal SDPA ([[contraction_qk; softmax; contraction_pv]]) *)

Definition build_nki_fused_sdpa (sched : tile_schedule_spec) (sym : string)
    (st_qk : bound_pipeline_stage) (cqk : bound_contraction)
    (st_sm : bound_pipeline_stage) (rsm : bound_row_reduce)
    (st_pv : bound_pipeline_stage) (cpv : bound_contraction)
    (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match brr_kind rsm with
  | RowSoftmax =>
      match stage_buf st_qk (bc_lhs_buf cqk), stage_buf st_qk (bc_rhs_buf cqk), stage_buf st_qk (bc_out_buf cqk),
            stage_buf st_sm (brr_input_buf rsm), stage_buf st_sm (brr_out_buf rsm),
            stage_buf st_pv (bc_lhs_buf cpv), stage_buf st_pv (bc_rhs_buf cpv), stage_buf st_pv (bc_out_buf cpv) with
      | Some qb, Some kb, Some s_buf, Some sm_in, Some p_buf, Some pv_lhs, Some vb, Some ob =>
          let bsz := bc_batch cqk in
          let nqh := bc_n_q_heads cqk in
          let nkvh := bc_n_kv_heads cqk in
          let gr := bc_group_ratio cqk in
          let m := bc_m cqk in let n := bc_n cqk in let d_head := bc_k cqk in
          let inter := [s_buf; p_buf] in
          let is_causal :=
            match bc_mask cqk with
            | CMaskCausalLower _ => true
            | _ => false
            end in
          if Nat.eqb s_buf sm_in && Nat.eqb p_buf pv_lhs &&
             (d_head <=? 128)%Z &&
             (brr_m rsm =? (bsz * nqh * m)%Z)%Z && (brr_n rsm =? n)%Z &&
             (bc_batch cpv =? bsz)%Z && (bc_n_q_heads cpv =? nqh)%Z &&
             (bc_n_kv_heads cpv =? nkvh)%Z && (bc_group_ratio cpv =? gr)%Z &&
             (bc_m cpv =? m)%Z && (bc_k cpv =? n)%Z && (bc_n cpv =? d_head)%Z &&
             negb (bc_lhs_transposed cqk) && negb (bc_lhs_transposed cpv) && negb (bc_rhs_transposed cpv) &&
             dead_intermediates_okb inter live_after then
            let kv_w : nat := if (512 <=? n)%Z && (n mod 512 =? 0)%Z && negb is_causal then 512%nat else 128%nat in
            let kv_w_z := Z.of_nat kv_w in
            let num_subs : Z := (kv_w_z / 128)%Z in
            let out_dt := floating_to_nki_dtype (bc_out_dtype cpv) in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id cqk) (bsd_expr (bc_epilogue cqk)) with
              | Some bits => fp32_bits_to_nki_scalar bits
              | None =>
                  match brr_scale_bits rsm with
                  | Some bits => fp32_bits_to_nki_scalar bits
                  | None => None
                  end
              end in
            let neg_big := NsvSci (-1)%Z 30%Z in
            let sb0 := nsb_init in
            let '(id_q,   sb1)  := nsb_alloc sb0 "q_sbuf" 128%nat 128%nat NkiBF16 false in
            let '(id_qt,  sb2)  := nsb_alloc sb1 "q_t_sbuf" 128%nat 128%nat NkiBF16 false in
            let '(id_ks,  sb3)  := nsb_alloc sb2 "k_sub" 128%nat 128%nat NkiBF16 false in
            let '(id_kt,  sb4)  := nsb_alloc sb3 "k_t_sub" 128%nat 128%nat NkiBF16 false in
            let '(id_vs,  sb5)  := nsb_alloc sb4 "v_sub" 128%nat 128%nat NkiBF16 false in
            let '(id_s,   sb6)  := nsb_alloc sb5 "s_sbuf" 128%nat kv_w NkiF32 false in
            let '(id_sh,  sb7)  := nsb_alloc sb6 "s_shift" 128%nat kv_w NkiF32 false in
            let '(id_pbf, sb8)  := nsb_alloc sb7 "p_bf" 128%nat kv_w NkiBF16 false in
            let '(id_ps,  sb9)  := nsb_alloc sb8 "p_sub" 128%nat 128%nat NkiBF16 false in
            let '(id_pt,  sb10) := nsb_alloc sb9 "p_t_sub" 128%nat 128%nat NkiBF16 false in
            let '(id_pv,  sb11) := nsb_alloc sb10 "pv_sbuf" 128%nat 128%nat NkiF32 false in
            let '(id_oa,  sb12) := nsb_alloc sb11 "o_acc" 128%nat 128%nat NkiF32 false in
            let '(id_obf, sb13) := nsb_alloc sb12 "o_bf" 128%nat 128%nat NkiBF16 false in
            let '(id_mr,  sb14) := nsb_alloc sb13 "m_run" 128%nat 1%nat NkiF32 false in
            let '(id_mc,  sb15) := nsb_alloc sb14 "m_tile" 128%nat 1%nat NkiF32 false in
            let '(id_mn,  sb16) := nsb_alloc sb15 "m_new" 128%nat 1%nat NkiF32 false in
            let '(id_md,  sb17) := nsb_alloc sb16 "m_diff" 128%nat 1%nat NkiF32 false in
            let '(id_al,  sb18) := nsb_alloc sb17 "alpha" 128%nat 1%nat NkiF32 false in
            let '(id_lt,  sb19) := nsb_alloc sb18 "l_tile" 128%nat 1%nat NkiF32 false in
            let '(id_lr,  sb20) := nsb_alloc sb19 "l_run" 128%nat 1%nat NkiF32 false in
            let '(id_il,  sb21) := nsb_alloc sb20 "inv_l" 128%nat 1%nat NkiF32 false in
            let has_bh := (1 <? bsz)%Z || (1 <? nqh)%Z in
            let q_pref :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [NdsIndex (NixVar "bi"); NdsIndex (NixVar "qh")]
              else if (1 <? bsz)%Z then [NdsIndex (NixVar "bi")]
              else if (1 <? nqh)%Z then [NdsIndex (NixVar "qh")]
              else [] in
            let kv_pref :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [NdsIndex (NixVar "bi"); NdsIndex (NixVar "kvh")]
              else if (1 <? bsz)%Z then [NdsIndex (NixVar "bi")]
              else if (1 <? nqh)%Z then [NdsIndex (NixVar "kvh")]
              else [] in
            let out_shape :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [NixConst bsz; NixConst nqh; NixConst m; NixConst d_head]
              else if (1 <? bsz)%Z then [NixConst bsz; NixConst m; NixConst d_head]
              else if (1 <? nqh)%Z then [NixConst nqh; NixConst m; NixConst d_head]
              else [NixConst m; NixConst d_head] in
            let m0 := NixVar "m0" in let m_cur := NixVar "m_cur" in
            let n0 := NixVar "n0" in let n_cur := NixVar "n_cur" in
            let sn0 := NixVar "sub_n0" in let slen := NixVar "sub_len" in
            let j_off := NixMul (NixVar "ji") (NixConst 128%Z) in
            let load_k_t :=
              if bc_rhs_transposed cqk then
                [NsSbufZero id_ks "k_sub";
                 NsDmaLoad (nki_ref2 "k_sub" (NixConst 0%Z) slen (NixConst 0%Z) (NixConst d_head))
                           (mk_nki_tensor_ref (buf_var kb)
                              (kv_pref ++ [NdsRange sn0 (NixAdd sn0 slen); NdsRange (NixConst 0%Z) (NixConst d_head)]));
                 NsTranspose 7%Z "t_psum" "k_t_sub" "k_sub" true]
              else
                [NsSbufZero id_kt "k_t_sub";
                 NsDmaLoad (nki_ref2 "k_t_sub" (NixConst 0%Z) (NixConst d_head) (NixConst 0%Z) slen)
                           (mk_nki_tensor_ref (buf_var kb)
                              (kv_pref ++ [NdsRange (NixConst 0%Z) (NixConst d_head); NdsRange sn0 (NixAdd sn0 slen)]))] in
            let qk_loop :=
              NsFor "ji" (NixConst num_subs) ([
                NsLetIndex "sub_n0" (NixAdd n0 j_off);
                NsLetIndex "sub_len" (NixMin (NixConst 128%Z) (NixSub (NixConst n) sn0))
              ] ++ load_k_t ++ [
                NsMatmul 0%Z "s_psum" "q_t_sbuf" "k_t_sub" false false;
                NsPsumDrain 0%Z "pv_sbuf" "s_psum" (nki_dual_drain_flag sched 0%Z);
                NsSbufCopy (nki_ref2 "s_sbuf" (NixConst 0%Z) (NixConst 128%Z) j_off (NixAdd j_off (NixConst 128%Z)))
                           (nki_var_ref "pv_sbuf")
              ]) in
            let maybe_scale :=
              match scale_opt with
              | Some sv => [NsTensorScalar (nki_var_ref "s_sbuf") (nki_var_ref "s_sbuf")
                              NkiMul sv None (tss_offload_ve_to_se sched)]
              | None => []
              end in
            let causal_mask_s :=
              if is_causal then
                [NsIfGuard (NcondCmp NcmpGt (NixSub (NixAdd n0 n_cur) (NixConst 1%Z)) m0)
                   [NsFor "ri" m_cur [
                      NsLetIndex "c_raw" (NixSub (NixAdd (NixAdd m0 (NixVar "ri")) (NixConst 1%Z)) n0);
                      NsIfGuard (NcondCmp NcmpLt (NixVar "c_raw") (NixConst 0%Z))
                        [NsLetIndex "c_start" (NixConst 0%Z)]
                        [NsLetIndex "c_start" (NixVar "c_raw")];
                      NsIfGuard (NcondCmp NcmpLt (NixVar "c_start") (NixConst kv_w_z))
                        [nki_fill_slice_const
                           (nki_ref2 "s_sbuf" (NixVar "ri") (NixAdd (NixVar "ri") (NixConst 1%Z))
                                     (NixVar "c_start") (NixConst kv_w_z)) neg_big]
                        []
                    ]]
                   []]
              else [] in
            let causal_zero_p :=
              if is_causal then
                [NsIfGuard (NcondCmp NcmpGt (NixSub (NixAdd n0 n_cur) (NixConst 1%Z)) m0)
                   [NsFor "ri" m_cur [
                      NsLetIndex "c_raw" (NixSub (NixAdd (NixAdd m0 (NixVar "ri")) (NixConst 1%Z)) n0);
                      NsIfGuard (NcondCmp NcmpLt (NixVar "c_raw") (NixConst 0%Z))
                        [NsLetIndex "c_start" (NixConst 0%Z)]
                        [NsLetIndex "c_start" (NixVar "c_raw")];
                      NsIfGuard (NcondCmp NcmpLt (NixVar "c_start") (NixConst kv_w_z))
                        [nki_fill_slice_const
                           (nki_ref2 "s_sbuf" (NixVar "ri") (NixAdd (NixVar "ri") (NixConst 1%Z))
                                     (NixVar "c_start") (NixConst kv_w_z)) (NsvInt 0%Z)]
                        []
                    ]]
                   []]
              else [] in
            let pv_loop :=
              NsFor "ji" (NixConst num_subs) [
                NsLetIndex "sub_n0" (NixAdd n0 j_off);
                NsLetIndex "sub_len" (NixMin (NixConst 128%Z) (NixSub (NixConst n) sn0));
                NsSbufCopy (nki_var_ref "p_sub")
                           (nki_ref2 "p_bf" (NixConst 0%Z) (NixConst 128%Z) j_off (NixAdd j_off (NixConst 128%Z)));
                NsTranspose 7%Z "t_psum" "p_t_sub" "p_sub" true;
                NsSbufZero id_vs "v_sub";
                NsDmaLoad (nki_ref2 "v_sub" (NixConst 0%Z) slen (NixConst 0%Z) (NixConst d_head))
                          (mk_nki_tensor_ref (buf_var vb)
                             (kv_pref ++ [NdsRange sn0 (NixAdd sn0 slen); NdsRange (NixConst 0%Z) (NixConst d_head)]));
                NsMatmulLoopStep 1%Z "ji" "pv_psum" "p_t_sub" "v_sub" false
              ] in
            let store_o :=
              match out_dt with
              | NkiBF16 =>
                  [NsSbufCopy (nki_ref2 "o_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))
                              (nki_ref2 "o_acc" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head));
                   NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                 (q_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange (NixConst 0%Z) (NixConst d_head)]))
                              (nki_ref2 "o_bf" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))]
              | _ =>
                  [NsDmaStore (mk_nki_tensor_ref "out_hbm"
                                 (q_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange (NixConst 0%Z) (NixConst d_head)]))
                              (nki_ref2 "o_acc" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))]
              end in
            let kv_step_body :=
              [qk_loop] ++ maybe_scale ++ [
                NsIfGuard (NcondCmp NcmpLt n_cur (NixConst kv_w_z))
                  [nki_fill_slice_const (nki_ref2 "s_sbuf" (NixConst 0%Z) (NixConst 128%Z) n_cur (NixConst kv_w_z)) neg_big]
                  []
              ] ++ causal_mask_s ++ [
                NsTensorReduce (nki_var_ref "m_tile") (nki_var_ref "s_sbuf") NkiMax;
                NsTensorBinary (nki_var_ref "m_new") (nki_var_ref "m_run") (nki_var_ref "m_tile") NkiMax;
                NsTensorBinary (nki_var_ref "m_diff") (nki_var_ref "m_run") (nki_var_ref "m_new") NkiSub;
                NsActivation (nki_var_ref "alpha") (nki_var_ref "m_diff") NkiActExp None;
                NsTensorScalar (nki_var_ref "s_shift") (nki_var_ref "s_sbuf")
                  NkiSub (NsvTensor (nki_var_ref "m_new")) None false;
                NsActivation (nki_var_ref "s_sbuf") (nki_var_ref "s_shift") NkiActExp None;
                NsIfGuard (NcondCmp NcmpLt n_cur (NixConst kv_w_z))
                  [nki_fill_slice_const (nki_ref2 "s_sbuf" (NixConst 0%Z) (NixConst 128%Z) n_cur (NixConst kv_w_z)) (NsvInt 0%Z)]
                  []
              ] ++ causal_zero_p ++ [
                NsTensorReduce (nki_var_ref "l_tile") (nki_var_ref "s_sbuf") NkiAdd;
                NsTensorBinary (nki_var_ref "l_run") (nki_var_ref "l_run") (nki_var_ref "alpha") NkiMul;
                NsTensorBinary (nki_var_ref "l_run") (nki_var_ref "l_run") (nki_var_ref "l_tile") NkiAdd;
                NsSbufCopy (nki_var_ref "m_run") (nki_var_ref "m_new");
                NsSbufCopy (nki_var_ref "p_bf") (nki_var_ref "s_sbuf");
                pv_loop;
                NsPsumDrain 1%Z "pv_sbuf" "pv_psum" (nki_dual_drain_flag sched 1%Z);
                NsTensorScalar (nki_var_ref "o_acc") (nki_var_ref "o_acc")
                  NkiMul (NsvTensor (nki_var_ref "alpha")) None false;
                NsTensorBinary (nki_var_ref "o_acc") (nki_var_ref "o_acc") (nki_var_ref "pv_sbuf") NkiAdd
              ] in
            let kv_iter :=
              if is_causal then
                [NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst kv_w_z));
                 NsLetIndex "n_cur" (NixMin (NixConst kv_w_z) (NixSub (NixConst n) n0));
                 NsIfGuard (NcondCmp NcmpLe n0 (NixSub (NixAdd m0 m_cur) (NixConst 1%Z)))
                   kv_step_body []]
              else
                [NsLetIndex "n0" (NixMul (NixVar "ni") (NixConst kv_w_z));
                 NsLetIndex "n_cur" (NixMin (NixConst kv_w_z) (NixSub (NixConst n) n0))] ++ kv_step_body in
            let m_loop := [
              NsFor "mi" (NixConst (ceil_div_z m 128%Z)) ([
                NsLetIndex "m0" (NixMul (NixVar "mi") (NixConst 128%Z));
                NsLetIndex "m_cur" (NixMin (NixConst 128%Z) (NixSub (NixConst m) m0));
                NsSbufZero id_q "q_sbuf";
                NsDmaLoad (nki_ref2 "q_sbuf" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))
                          (mk_nki_tensor_ref (buf_var qb)
                             (q_pref ++ [NdsRange m0 (NixAdd m0 m_cur); NdsRange (NixConst 0%Z) (NixConst d_head)]));
                NsTranspose 7%Z "t_psum" "q_t_sbuf" "q_sbuf" true
              ] ++ nki_fill_const id_mr "m_run" neg_big ++ [
                NsSbufZero id_lr "l_run";
                NsSbufZero id_oa "o_acc";
                NsFor "ni" (NixConst (ceil_div_z n kv_w_z)) kv_iter;
                NsReciprocal (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))
                             (nki_ref2 "l_run" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z)) true;
                NsTensorScalar (nki_ref2 "o_acc" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))
                               (nki_ref2 "o_acc" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst d_head))
                               NkiMul (NsvTensor (nki_ref2 "inv_l" (NixConst 0%Z) m_cur (NixConst 0%Z) (NixConst 1%Z))) None false
              ] ++ store_o)
            ] in
            let wrapped :=
              let with_qh :=
                if (1 <? nqh)%Z then
                  [NsFor "qh" (NixConst nqh)
                     (NsLetIndex "kvh" (NixFloorDiv (NixVar "qh") (NixConst gr)) :: m_loop)]
                else m_loop in
              if (1 <? bsz)%Z then [NsFor "bi" (NixConst bsz) with_qh]
              else with_qh in
            let pre := [
              NsHbmAlloc "out_hbm" out_shape out_dt true;
              NsPsumAlloc 0%Z "s_psum" 128%nat 128%nat;
              NsPsumAlloc 1%Z "pv_psum" 128%nat 128%nat;
              NsPsumAlloc 7%Z "t_psum" 128%nat 128%nat
            ] in
            let nk := mk_nki_kernel sym [buf_var qb; buf_var kb; buf_var vb] ["out_hbm"]
                        (tss_sbuf_ssa_unpin sched) 1%Z (nsb_finish sb21 pre wrapped) in
            Some (nk, inter, [qb; kb; vb; ob], [ob])
          else None
      | _, _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 8.7 NKI Top-Level Slice Dispatcher *)

Definition build_nki_single_stage (gen : trn_nc_gen) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match bps_bound st with
  | BoundContraction c => build_nki_contraction gen sched sym st c
  | BoundRowReduce r => build_nki_row_reduce sched sym st r
  | BoundElementwiseDag e => build_nki_elementwise sched sym st e
  | BoundAffineScan sc => build_nki_affine_scan sched sym st sc
  end.

Definition build_nki_tile_slice (gen : trn_nc_gen) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (nki_kernel * list nat * list nat * list nat) :=
  match stages with
  | [] => None
  | [st] => build_nki_single_stage gen sched sym st
  | [st0; st1] =>
      match bps_bound st0, bps_bound st1 with
      | BoundRowReduce r, BoundContraction c =>
          build_nki_fused_add_rmsnorm_gemm sched sym None st0 r st1 c live_after
      | BoundContraction c, BoundRowReduce r =>
          match brr_kind r with
          | RowSoftmax => build_nki_fused_bmm_softmax sched sym st0 c st1 r live_after
          | RowNormSumSq | RowNormSum =>
              build_nki_fused_gemm_add_rmsnorm sched sym st0 c None st1 r live_after
          end
      | _, _ => None
      end
  | [st0; st1; st2] =>
      match bps_bound st0, bps_bound st1, bps_bound st2 with
      | BoundElementwiseDag _, BoundRowReduce r, BoundContraction c =>
          match match_elem_add_stage st0 with
          | Some (a0, a1, ao, _) =>
              build_nki_fused_add_rmsnorm_gemm sched sym (Some (a0, a1, ao)) st1 r st2 c live_after
          | None => None
          end
      | BoundContraction c, BoundElementwiseDag _, BoundRowReduce r =>
          match match_elem_add_stage st1 with
          | Some (a0, a1, ao, _) =>
              build_nki_fused_gemm_add_rmsnorm sched sym st0 c (Some (a0, a1, ao)) st2 r live_after
          | None => None
          end
      | BoundContraction cg, BoundContraction cu, BoundElementwiseDag _ =>
          build_nki_fused_swiglu sched sym st0 cg st1 cu st2 None live_after
      | BoundContraction cw, BoundContraction ca, BoundContraction cb =>
          build_nki_fused_lora sched sym st0 cw st1 ca st2 cb None live_after
      | BoundContraction cqk, BoundRowReduce rsm, BoundContraction cpv =>
          build_nki_fused_sdpa sched sym st0 cqk st1 rsm st2 cpv live_after
      | _, _, _ => None
      end
  | [st0; st1; st2; st3] =>
      match bps_bound st0, bps_bound st1, bps_bound st2, bps_bound st3 with
      | BoundContraction cg, BoundContraction cu, BoundElementwiseDag _, BoundContraction cd =>
          build_nki_fused_swiglu sched sym st0 cg st1 cu st2 (Some (st3, cd)) live_after
      | BoundContraction cw, BoundContraction ca, BoundContraction cb, BoundElementwiseDag _ =>
          build_nki_fused_lora sched sym st0 cw st1 ca st2 cb (Some st3) live_after
      | _, _, _, _ => None
      end
  | _ => None
  end.

(** ** 9. Mosaic VMEM Bump Allocator & Generic [bound_scalar_expr] DAG Codegen *)

Record mos_vmem_builder : Type := mk_mvb {
  mvb_next_id : nat;
  mvb_next_off : Z;
  mvb_allocs_rev : list mosaic_stmt;
  mvb_frees_rev : list mosaic_stmt
}.

Definition mvb_init : mos_vmem_builder :=
  mk_mvb 0%nat 0%Z [] [].

Definition align4096_z (n : Z) : Z :=
  if (n <=? 0)%Z then 4096%Z
  else (((n + 4095) / 4096) * 4096)%Z.

Definition mvb_alloc (st : mos_vmem_builder) (var : string) (sh : list nat)
    (dt : mosaic_dtype) (zeroed : bool) : nat * Z * mos_vmem_builder :=
  let bid := mvb_next_id st in
  let raw_bytes := (Z.of_nat (mosaic_shape_elems sh) * mosaic_dtype_bytes dt)%Z in
  let blen := align4096_z raw_bytes in
  let buf := {| tvb_byte_start := mvb_next_off st; tvb_byte_len := blen |} in
  (bid, blen,
   mk_mvb (S bid) (mvb_next_off st + blen)%Z
          (MsVmemAlloc bid var sh dt buf zeroed :: mvb_allocs_rev st)
          (MsVmemFree bid :: mvb_frees_rev st)).

Fixpoint mvb_alloc_temps_aux (st : mos_vmem_builder) (idx count rows cols : nat)
    : list (nat * string) * mos_vmem_builder :=
  match count with
  | 0%nat => ([], st)
  | S c' =>
      let v := tmp_var idx in
      let '(bid, _, st1) := mvb_alloc st v [rows; cols] MosF32 false in
      let '(rest, st2) := mvb_alloc_temps_aux st1 (S idx) c' rows cols in
      ((bid, v) :: rest, st2)
  end.

Definition mvb_finish (st : mos_vmem_builder) (body : list mosaic_stmt) : list mosaic_stmt :=
  rev (mvb_allocs_rev st) ++ body ++ mvb_frees_rev st.

Definition mos_mxu_tile_nat (gen : tpu_gen) : nat :=
  match gen with TpuV5e => 128%nat | TpuV6e => 256%nat end.

Definition mos_bin_op (op : bound_binary_op) : mosaic_binary_op :=
  match op with
  | BinAdd => MbinAdd | BinSub => MbinSub | BinMul => MbinMul
  | BinDiv => MbinDiv | BinMax => MbinMax | BinMin => MbinMin
  end.

Definition mos_scalar_op (op : bound_binary_op) : mosaic_scalar_op :=
  match op with
  | BinAdd => MscAdd | BinSub => MscSub | BinMul => MscMul
  | BinDiv => MscDiv | BinMax => MscMax | BinMin => MscMin
  end.

Record mos_dag_env : Type := mk_mos_dag_env {
  mde_clf : index_expr -> dag_load_kind;
  mde_loads : list (dag_load_key * (nat * string));
  mde_carries : list (nat * (nat * string));
  mde_temps : list (nat * string);
  mde_dims : option (nat * nat)
}.

Definition mde_lookup_load (env : mos_dag_env) (k : dag_load_key) : option (nat * string) :=
  option_map snd (find (fun p => dag_load_key_eqb (fst p) k) (mde_loads env)).

Definition mde_lookup_carry (env : mos_dag_env) (cid : nat) : option (nat * string) :=
  env_find (mde_carries env) cid.

Definition mde_temp (env : mos_dag_env) (slot : nat) : option (nat * string) :=
  nth_error (mde_temps env) slot.

Fixpoint compile_expr_mosaic (env : mos_dag_env) (slot : nat) (e : bound_scalar_expr)
    : option (list mosaic_stmt) :=
  match mde_temp env slot with
  | None => None
  | Some (dst_id, dst_v) =>
      let dims := mde_dims env in
      match e with
      | SEConstF Binary32 raw =>
          match fp32_bits_to_mosaic_float raw with
          | Some mf => Some [MsVpuScalar None dst_id dst_v MscFill mf dims]
          | None => None
          end
      | SEConstF _ _ => None
      | SEParamFloat _ _ => None
      | SECarry cid =>
          match mde_lookup_carry env cid with
          | Some (cid_b, cv) => Some [MsVpuUnary cid_b dst_id cv dst_v MunCopy None dims]
          | None => None
          end
      | SELoad b fmt idx =>
          let k := mk_dag_load_key b fmt (mde_clf env idx) in
          match mde_lookup_load env k with
          | Some (lid, lv) => Some [MsVpuUnary lid dst_id lv dst_v MunCopy None dims]
          | None => None
          end
      | SEConvert _ _ _ x => compile_expr_mosaic env slot x
      | SEUnary op x =>
          match compile_expr_mosaic env slot x with
          | None => None
          | Some sx =>
              match op with
              | UnaryNeg => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunNeg None dims])
              | UnaryAbs => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunAbs None dims])
              | UnarySqrt => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunSqrt None dims])
              | UnaryRsqrt => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunRsqrt None dims])
              | UnaryExp => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunExp None dims])
              | UnaryExpScaled s_bits =>
                  match fp32_bits_to_mosaic_float s_bits with
                  | Some mf =>
                      Some (sx ++ [MsVpuScalar (Some (dst_id, dst_v)) dst_id dst_v MscMul mf dims;
                                   MsVpuUnary dst_id dst_id dst_v dst_v MunExp None dims])
                  | None => None
                  end
              | UnaryTanh => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunTanh None dims])
              | UnaryRecip => Some (sx ++ [MsVpuUnary dst_id dst_id dst_v dst_v MunReciprocal None dims])
              | UnarySilu =>
                  match mde_temp env (S slot) with
                  | Some (tid, tv) =>
                      Some (sx ++ [MsVpuUnary dst_id tid dst_v tv MunNeg None dims;
                                   MsVpuUnary tid tid tv tv MunExp None dims;
                                   MsVpuScalar (Some (tid, tv)) tid tv MscAdd (MfltInt 1%Z) dims;
                                   MsVpuBinary dst_id tid dst_id dst_v tv dst_v MbinDiv dims])
                  | None => None
                  end
              | UnaryLog | UnaryLog1p | UnaryErf => None
              end
          end
      | SEBinary op a b =>
          let bop := mos_bin_op op in
          match unwrap_cast_expr b with
          | SEConstF Binary32 raw =>
              match fp32_bits_to_mosaic_float raw, compile_expr_mosaic env slot a with
              | Some mf, Some sa =>
                  Some (sa ++ [MsVpuScalar (Some (dst_id, dst_v)) dst_id dst_v (mos_scalar_op op) mf dims])
              | _, _ => None
              end
          | _ =>
              match mde_temp env (S slot),
                    compile_expr_mosaic env slot a,
                    compile_expr_mosaic env (S slot) b with
              | Some (bid, bv), Some sa, Some sb =>
                  Some (sa ++ sb ++ [MsVpuBinary dst_id bid dst_id dst_v bv dst_v bop dims])
              | _, _, _ => None
              end
          end
      | SEFma a b c =>
          match mde_temp env (S slot),
                compile_expr_mosaic env slot a,
                compile_expr_mosaic env (S slot) b,
                compile_expr_mosaic env (S slot) c with
          | Some (tid, tv), Some sa, Some sb, Some sc =>
              Some (sa ++ sb ++ [MsVpuBinary dst_id tid dst_id dst_v tv dst_v MbinMul dims] ++
                    sc ++ [MsVpuBinary dst_id tid dst_id dst_v tv dst_v MbinAdd dims])
          | _, _, _, _ => None
          end
      | SESelect _ _ _ => None
      end
  end.

(** ** 10. Mosaic Single-Stage & Multi-Stage Lowerers (TPU v5e / v6e) *)

Record mos_loaded_buf : Type := mk_mlb {
  mlb_key : dag_load_key;
  mlb_vmem_id : nat;
  mlb_vmem_var : string;
  mlb_bytes : Z;
  mlb_dt : mosaic_dtype
}.

Fixpoint mos_alloc_dag_loads (vb : mos_vmem_builder) (idx rows cols : nat)
    (keys : list dag_load_key) : list mos_loaded_buf * mos_vmem_builder :=
  match keys with
  | [] => ([], vb)
  | k :: rest =>
      let dt := floating_to_mosaic_dtype (dlk_fmt k) in
      let sh := match dlk_kind k with DlkRowBcast => [1%nat; cols] | _ => [rows; cols] end in
      let lv := load_var idx in
      let '(lid, lbytes, vb1) := mvb_alloc vb lv sh dt false in
      let '(more, vb2) := mos_alloc_dag_loads vb1 (S idx) rows cols rest in
      (mk_mlb k lid lv lbytes dt :: more, vb2)
  end.

(** *** 10.1 Mosaic BF16 GEMM (128x128 v5e / 256x256 v6e, Aligned & Ragged, Optional Epilogue) *)

Definition build_mosaic_contraction (gen : tpu_gen) (sym : string)
    (st : bound_pipeline_stage) (c : bound_contraction)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  if negb ((bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z) then None
  else
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
      let tile := mos_mxu_tile_nat gen in
      let tile_z := Z.of_nat tile in
      let m_pad := pad_up_z m tile_z in
      let n_pad := pad_up_z n tile_z in
      let k_pad := pad_up_z k tile_z in
      let lhs_hbm_dt := floating_to_mosaic_dtype (bc_lhs_dtype c) in
      let rhs_hbm_dt := floating_to_mosaic_dtype (bc_rhs_dtype c) in
      let out_hbm_dt := floating_to_mosaic_dtype (bc_out_dtype c) in
      let trivial_epi := expr_is_trivial_carry (bc_dot_id c) (bsd_expr (bc_epilogue c)) in
      let epi_expr := bsd_expr (bc_epilogue c) in
      let epi_clf := classify_load_index true false n in
      let epi_loads := if trivial_epi then [] else dedup_load_keys (collect_expr_loads_raw epi_clf epi_expr) in
      let n_temps := if trivial_epi then 0%nat else Nat.max 2%nat (expr_temp_need epi_expr) in
      match map_option (fun lk => stage_buf st (dlk_buf lk)) epi_loads with
      | None => None
      | Some extra_ids =>
          let vb0 := mvb_init in
          let '(id_ar, bl_ar, vb1) := mvb_alloc vb0 "a_raw" [tile; tile] lhs_hbm_dt false in
          let '(id_a,  bl_a,  vb2) := mvb_alloc vb1 "a_tile" [tile; tile] MosBf16 false in
          let '(id_br, bl_br, vb3) := mvb_alloc vb2 "b_raw" [tile; tile] rhs_hbm_dt false in
          let '(id_b,  bl_b,  vb4) := mvb_alloc vb3 "b_tile" [tile; tile] MosBf16 false in
          let '(id_c,  bl_c,  vb5) := mvb_alloc vb4 "c_tile" [tile; tile] MosF32 false in
          let '(id_cb, bl_cb, vb6) := mvb_alloc vb5 "c_bf16" [tile; tile] MosBf16 false in
          let '(lbs,   vb7) := mos_alloc_dag_loads vb6 0%nat tile tile epi_loads in
          let '(tmps,  vb8) := mvb_alloc_temps_aux vb7 0%nat n_temps tile tile in
          let lv := buf_var lb in let rv := buf_var rb in let ov := buf_var ob in
          let a_shape := if bc_lhs_transposed c then [k_nat; m_nat] else [m_nat; k_nat] in
          let b_shape := if bc_rhs_transposed c then [n_nat; k_nat] else [k_nat; n_nat] in
          let load_a :=
            let '(dst_id, dst_v, bl, post) :=
              match lhs_hbm_dt, bc_lhs_transposed c with
              | MosBf16, false => (id_a, "a_tile", bl_a, [])
              | MosBf16, true  => (id_ar, "a_raw", bl_ar, [MsXluTranspose id_ar id_a "a_raw" "a_tile" tile tile])
              | _, false       => (id_ar, "a_raw", bl_ar, [MsVpuUnary id_ar id_a "a_raw" "a_tile" MunCastBf16 None None])
              | _, true        => (id_ar, "a_raw", bl_ar,
                                   [MsVpuUnary id_ar id_a "a_raw" "a_tile" MunCastBf16 None None;
                                    MsXluTranspose id_a id_a "a_tile" "a_tile" tile tile])
              end in
            let src_idx := if bc_lhs_transposed c then [MidxVar "ki"; MidxVar "mi"]
                           else [MidxVar "mi"; MidxVar "ki"] in
            ([MsVmemZero dst_id dst_v;
              MsEnqueueDma 0%Z dst_id bl lv src_idx dst_v [MidxConst 0%Z; MidxConst 0%Z] tile tile;
              MsWaitDma 0%Z] ++ post) in
          let load_b :=
            let '(dst_id, dst_v, bl, post) :=
              match rhs_hbm_dt, bc_rhs_transposed c with
              | MosBf16, false => (id_b, "b_tile", bl_b, [])
              | MosBf16, true  => (id_br, "b_raw", bl_br, [MsXluTranspose id_br id_b "b_raw" "b_tile" tile tile])
              | _, false       => (id_br, "b_raw", bl_br, [MsVpuUnary id_br id_b "b_raw" "b_tile" MunCastBf16 None None])
              | _, true        => (id_br, "b_raw", bl_br,
                                   [MsVpuUnary id_br id_b "b_raw" "b_tile" MunCastBf16 None None;
                                    MsXluTranspose id_b id_b "b_tile" "b_tile" tile tile])
              end in
            let src_idx := if bc_rhs_transposed c then [MidxVar "ni"; MidxVar "ki"]
                           else [MidxVar "ki"; MidxVar "ni"] in
            ([MsVmemZero dst_id dst_v;
              MsEnqueueDma 1%Z dst_id bl rv src_idx dst_v [MidxConst 0%Z; MidxConst 0%Z] tile tile;
              MsWaitDma 1%Z] ++ post) in
          let emit_extra_load (ml : mos_loaded_buf) : option (list mosaic_stmt) :=
            match stage_buf st (dlk_buf (mlb_key ml)) with
            | None => None
            | Some hid =>
                let hv := buf_var hid in
                match dlk_kind (mlb_key ml) with
                | DlkRowBcast =>
                    Some [MsVmemZero (mlb_vmem_id ml) (mlb_vmem_var ml);
                          MsEnqueueDma 3%Z (mlb_vmem_id ml) (mlb_bytes ml)
                            hv [MidxConst 0%Z; MidxVar "ni"]
                            (mlb_vmem_var ml) [MidxConst 0%Z; MidxConst 0%Z] 1%nat tile;
                          MsWaitDma 3%Z]
                | _ =>
                    Some [MsVmemZero (mlb_vmem_id ml) (mlb_vmem_var ml);
                          MsEnqueueDma 3%Z (mlb_vmem_id ml) (mlb_bytes ml)
                            hv [MidxVar "mi"; MidxVar "ni"]
                            (mlb_vmem_var ml) [MidxConst 0%Z; MidxConst 0%Z] tile tile;
                          MsWaitDma 3%Z]
                end
            end in
          let epi_opt :=
            if trivial_epi then Some (id_c, "c_tile", bl_c, [])
            else
              match map_option emit_extra_load lbs with
              | None => None
              | Some ld_lists =>
                  let denv := mk_mos_dag_env epi_clf
                                (map (fun ml => (mlb_key ml, (mlb_vmem_id ml, mlb_vmem_var ml))) lbs)
                                [(bc_dot_id c, (id_c, "c_tile"))] tmps None in
                  match compile_expr_mosaic denv 0%nat epi_expr, tmps with
                  | Some estmts, (t0_id, t0_v) :: _ =>
                      Some (t0_id, t0_v, bl_c, List.concat ld_lists ++ estmts)
                  | _, _ => None
                  end
              end in
          match epi_opt with
          | None => None
          | Some (res_id, res_v, res_bl, epi_stmts) =>
              let store_c :=
                match out_hbm_dt with
                | MosBf16 =>
                    [MsVpuUnary res_id id_cb res_v "c_bf16" MunCastBf16 None None;
                     MsEnqueueDma 2%Z id_cb bl_cb "c_bf16" [MidxConst 0%Z; MidxConst 0%Z]
                       ov [MidxVar "mi"; MidxVar "ni"] tile tile;
                     MsWaitDma 2%Z]
                | _ =>
                    [MsEnqueueDma 2%Z res_id res_bl res_v [MidxConst 0%Z; MidxConst 0%Z]
                       ov [MidxVar "mi"; MidxVar "ni"] tile tile;
                     MsWaitDma 2%Z]
                end in
              let body := [
                MsFor "mi" 0%Z m_pad tile_z [
                  MsFor "ni" 0%Z n_pad tile_z ([
                    MsVmemZero id_c "c_tile";
                    MsFor "ki" 0%Z k_pad tile_z (load_a ++ load_b ++ [
                      MsMatmul id_a id_b id_c "a_tile" "b_tile" "c_tile" tile tile tile MaccTrue
                    ])
                  ] ++ epi_stmts ++ store_c)
                ]
              ] in
              let extra_args_opt :=
                map_option (fun ml =>
                  match stage_buf st (dlk_buf (mlb_key ml)) with
                  | Some hid =>
                      let sh := match dlk_kind (mlb_key ml) with
                                | DlkRowBcast => [1%nat; n_nat]
                                | _ => [m_nat; n_nat] end in
                      Some (mk_mosaic_hbm_arg (buf_var hid) sh (mlb_dt ml))
                  | None => None
                  end) lbs in
              match extra_args_opt with
              | None => None
              | Some extra_args =>
                  let hbm_args :=
                    [mk_mosaic_hbm_arg lv a_shape lhs_hbm_dt;
                     mk_mosaic_hbm_arg rv b_shape rhs_hbm_dt] ++ extra_args ++
                    [mk_mosaic_hbm_arg ov [m_nat; n_nat] out_hbm_dt] in
                  let mk := mk_mosaic_kernel sym hbm_args (mvb_finish vb8 body) in
                  Some (mk, [], nat_dedup (lb :: rb :: extra_ids ++ [ob]), [ob])
              end
          end
      end
  | _, _, _ => None
  end.

(** *** 10.2 Mosaic RowReduce Lowerers (RMSNorm & Online Softmax) *)

Definition mos_rmsnorm_tile_m (gen : tpu_gen) (rows : nat) : nat :=
  let tile := mos_mxu_tile_nat gen in
  if Nat.ltb tile rows then tile
  else Nat.min tile (Nat.max 8%nat (ceil_div_nat rows 8%nat * 8%nat)).

Definition build_mosaic_rmsnorm (gen : tpu_gen) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  match stage_buf st (brr_input_buf r), stage_buf_opt st (brr_residual_buf r),
        stage_buf_opt st (brr_weight_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some rb_opt, Some wb_opt, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let tm := mos_rmsnorm_tile_m gen m_nat in
      let tm_z := Z.of_nat tm in
      let m_pad := pad_up_z m tm_z in
      let inv_d_mf := ratio_to_mosaic_float 1%Z n in
      let eps_mf :=
        match brr_eps_bits r with
        | Some bits => match fp32_bits_to_mosaic_float bits with Some mf => mf | None => MfltSci 1%Z (-6)%Z end
        | None => MfltSci 1%Z (-6)%Z
        end in
      let vb0 := mvb_init in
      let '(id_x,  bl_x,  vb1) := mvb_alloc vb0 "x_tile" [tm; n_nat] MosF32 false in
      let '(id_r,  bl_r,  vb2) := mvb_alloc vb1 "r_tile" [tm; n_nat] MosF32 false in
      let '(id_w,  bl_w,  vb3) := mvb_alloc vb2 "w_tile" [1%nat; n_nat] MosF32 false in
      let '(id_sq, _,     vb4) := mvb_alloc vb3 "x_sq" [tm; n_nat] MosF32 false in
      let '(id_rs, _,     vb5) := mvb_alloc vb4 "row_sum" [tm; 1%nat] MosF32 false in
      let '(id_rm, _,     vb6) := mvb_alloc vb5 "row_mean" [tm; 1%nat] MosF32 false in
      let '(id_rv, _,     vb7) := mvb_alloc vb6 "row_var" [tm; 1%nat] MosF32 false in
      let '(id_ir, _,     vb8) := mvb_alloc vb7 "inv_rms" [tm; 1%nat] MosF32 false in
      let '(id_nm, _,     vb9) := mvb_alloc vb8 "normed" [tm; n_nat] MosF32 false in
      let '(id_y,  bl_y,  vb10) := mvb_alloc vb9 "y_tile" [tm; n_nat] MosF32 false in
      let iv := buf_var ib in let ov := buf_var ob in
      let load_w :=
        match wb_opt with
        | Some wb =>
            [MsVmemZero id_w "w_tile";
             MsEnqueueDma 0%Z id_w bl_w (buf_var wb) [MidxConst 0%Z; MidxConst 0%Z]
               "w_tile" [MidxConst 0%Z; MidxConst 0%Z] 1%nat n_nat;
             MsWaitDma 0%Z]
        | None => []
        end in
      let add_res :=
        match rb_opt with
        | Some rb =>
            [MsVmemZero id_r "r_tile";
             MsEnqueueDma 3%Z id_r bl_r (buf_var rb) [MidxVar "mi"; MidxConst 0%Z]
               "r_tile" [MidxConst 0%Z; MidxConst 0%Z] tm n_nat;
             MsWaitDma 3%Z;
             MsVpuBinary id_x id_r id_x "x_tile" "r_tile" "x_tile" MbinAdd None]
        | None => []
        end in
      let apply_w :=
        match wb_opt with
        | Some _ => [MsVpuBinary id_nm id_w id_y "normed" "w_tile" "y_tile" MbinMul None]
        | None => [MsVpuUnary id_nm id_y "normed" "y_tile" MunCopy None None]
        end in
      let body := load_w ++ [
        MsFor "mi" 0%Z m_pad tm_z ([
          MsVmemZero id_x "x_tile";
          MsEnqueueDma 1%Z id_x bl_x iv [MidxVar "mi"; MidxConst 0%Z]
            "x_tile" [MidxConst 0%Z; MidxConst 0%Z] tm n_nat;
          MsWaitDma 1%Z
        ] ++ add_res ++ [
          MsVpuBinary id_x id_x id_sq "x_tile" "x_tile" "x_sq" MbinMul None;
          MsVpuReduce id_sq id_rs "x_sq" "row_sum" MredAdd 1%nat tm n_nat;
          MsVpuScalar (Some (id_rs, "row_sum")) id_rm "row_mean" MscMul inv_d_mf None;
          MsVpuScalar (Some (id_rm, "row_mean")) id_rv "row_var" MscAdd eps_mf None;
          MsVpuUnary id_rv id_ir "row_var" "inv_rms" MunRsqrt
            (Some (MfltSci 1%Z (-6)%Z, MfltSci 1%Z 6%Z)) None;
          MsVpuBinary id_x id_ir id_nm "x_tile" "inv_rms" "normed" MbinMul None
        ] ++ apply_w ++ [
          MsEnqueueDma 2%Z id_y bl_y "y_tile" [MidxConst 0%Z; MidxConst 0%Z]
            ov [MidxVar "mi"; MidxConst 0%Z] tm n_nat;
          MsWaitDma 2%Z
        ])
      ] in
      let hbm_args :=
        [mk_mosaic_hbm_arg iv [m_nat; n_nat] MosF32] ++
        (match rb_opt with Some rb => [mk_mosaic_hbm_arg (buf_var rb) [m_nat; n_nat] MosF32] | None => [] end) ++
        (match wb_opt with Some wb => [mk_mosaic_hbm_arg (buf_var wb) [1%nat; n_nat] MosF32] | None => [] end) ++
        [mk_mosaic_hbm_arg ov [m_nat; n_nat] MosF32] in
      let all_ids := nat_dedup
        ([ib] ++ (match rb_opt with Some b => [b] | None => [] end) ++
         (match wb_opt with Some w => [w] | None => [] end) ++ [ob]) in
      let mk := mk_mosaic_kernel sym hbm_args (mvb_finish vb10 body) in
      Some (mk, [], all_ids, [ob])
  | _, _, _, _ => None
  end.

Definition build_mosaic_online_softmax (gen : tpu_gen) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  match stage_buf st (brr_input_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let tile := mos_mxu_tile_nat gen in
      let tm := Nat.min tile m_nat in
      let tn := Nat.min tile n_nat in
      let tm_z := Z.of_nat tm in let tn_z := Z.of_nat tn in
      let m_pad := pad_up_z m tm_z in
      let full_n := ((n / tn_z) * tn_z)%Z in
      let rem_n := Z.to_nat (n - full_n)%Z in
      let scale_opt :=
        match brr_scale_bits r with
        | Some bits => fp32_bits_to_mosaic_float bits
        | None => None
        end in
      let vb0 := mvb_init in
      let '(id_x,   bl_x,   vb1)  := mvb_alloc vb0 "x_tile" [tm; tn] MosF32 false in
      let '(id_mr,  _,      vb2)  := mvb_alloc vb1 "m_run" [tm; 1%nat] MosF32 false in
      let '(id_mt,  _,      vb3)  := mvb_alloc vb2 "m_tile" [tm; 1%nat] MosF32 false in
      let '(id_mn,  _,      vb4)  := mvb_alloc vb3 "m_new" [tm; 1%nat] MosF32 false in
      let '(id_md,  _,      vb5)  := mvb_alloc vb4 "m_diff" [tm; 1%nat] MosF32 false in
      let '(id_al,  _,      vb6)  := mvb_alloc vb5 "alpha" [tm; 1%nat] MosF32 false in
      let '(id_lr,  _,      vb7)  := mvb_alloc vb6 "l_run" [tm; 1%nat] MosF32 false in
      let '(id_ls,  _,      vb8)  := mvb_alloc vb7 "l_scaled" [tm; 1%nat] MosF32 false in
      let '(id_lt,  _,      vb9)  := mvb_alloc vb8 "l_tile" [tm; 1%nat] MosF32 false in
      let '(id_il,  _,      vb10) := mvb_alloc vb9 "inv_l" [tm; 1%nat] MosF32 false in
      let '(id_sh,  _,      vb11) := mvb_alloc vb10 "shifted" [tm; tn] MosF32 false in
      let '(id_ex,  _,      vb12) := mvb_alloc vb11 "exp_tile" [tm; tn] MosF32 false in
      let '(id_out, bl_out, vb13) := mvb_alloc vb12 "out_tile" [tm; tn] MosF32 false in
      let iv := buf_var ib in let ov := buf_var ob in
      let maybe_sc ac :=
        match scale_opt with
        | Some mf => [MsVpuScalar (Some (id_x, "x_tile")) id_x "x_tile" MscMul mf (Some (tm, ac))]
        | None => []
        end in
      let pass1 (col_idx : mosaic_idx) (ac : nat) :=
        [MsVmemZero id_x "x_tile";
         MsEnqueueDma 0%Z id_x bl_x iv [MidxVar "mi"; col_idx] "x_tile" [MidxConst 0%Z; MidxConst 0%Z] tm ac;
         MsWaitDma 0%Z] ++ maybe_sc ac ++ [
         MsVpuReduce id_x id_mt "x_tile" "m_tile" MredMax 1%nat tm ac;
         MsVpuBinary id_mr id_mt id_mn "m_run" "m_tile" "m_new" MbinMax None;
         MsVpuBinary id_mr id_mn id_md "m_run" "m_new" "m_diff" MbinSub None;
         MsVpuUnary id_md id_al "m_diff" "alpha" MunExp None None;
         MsVpuBinary id_lr id_al id_ls "l_run" "alpha" "l_scaled" MbinMul None;
         MsVpuBinary id_x id_mn id_sh "x_tile" "m_new" "shifted" MbinSub (Some (tm, ac));
         MsVpuUnary id_sh id_ex "shifted" "exp_tile" MunExp None (Some (tm, ac));
         MsVpuReduce id_ex id_lt "exp_tile" "l_tile" MredAdd 1%nat tm ac;
         MsVpuBinary id_ls id_lt id_lr "l_scaled" "l_tile" "l_run" MbinAdd None;
         MsVpuUnary id_mn id_mr "m_new" "m_run" MunCopy None None] in
      let pass2 (col_idx : mosaic_idx) (ac : nat) :=
        [MsVmemZero id_x "x_tile";
         MsEnqueueDma 1%Z id_x bl_x iv [MidxVar "mi"; col_idx] "x_tile" [MidxConst 0%Z; MidxConst 0%Z] tm ac;
         MsWaitDma 1%Z] ++ maybe_sc ac ++ [
         MsVpuBinary id_x id_mr id_sh "x_tile" "m_run" "shifted" MbinSub (Some (tm, ac));
         MsVpuUnary id_sh id_ex "shifted" "exp_tile" MunExp None (Some (tm, ac));
         MsVpuBinary id_ex id_il id_out "exp_tile" "inv_l" "out_tile" MbinMul (Some (tm, ac));
         MsEnqueueDma 2%Z id_out bl_out "out_tile" [MidxConst 0%Z; MidxConst 0%Z] ov [MidxVar "mi"; col_idx] tm ac;
         MsWaitDma 2%Z] in
      let p1_full := if (0 <? full_n)%Z then [MsFor "ni" 0%Z full_n tn_z (pass1 (MidxVar "ni") tn)] else [] in
      let p1_rem  := if Nat.ltb 0%nat rem_n then pass1 (MidxConst full_n) rem_n else [] in
      let p2_full := if (0 <? full_n)%Z then [MsFor "ni" 0%Z full_n tn_z (pass2 (MidxVar "ni") tn)] else [] in
      let p2_rem  := if Nat.ltb 0%nat rem_n then pass2 (MidxConst full_n) rem_n else [] in
      let body := [
        MsFor "mi" 0%Z m_pad tm_z ([
          MsVpuScalar None id_mr "m_run" MscFill (MfltSci (-1)%Z 30%Z) None;
          MsVmemZero id_lr "l_run"
        ] ++ p1_full ++ p1_rem ++ [
          MsVpuUnary id_lr id_il "l_run" "inv_l" MunReciprocal
            (Some (MfltSci 1%Z (-6)%Z, MfltSci 1%Z 6%Z)) None
        ] ++ p2_full ++ p2_rem)
      ] in
      let hbm_args := [mk_mosaic_hbm_arg iv [m_nat; n_nat] MosF32;
                       mk_mosaic_hbm_arg ov [m_nat; n_nat] MosF32] in
      let mk := mk_mosaic_kernel sym hbm_args (mvb_finish vb13 body) in
      Some (mk, [], [ib; ob], [ob])
  | _, _ => None
  end.

(** *** 10.3 Mosaic Generic Elementwise DAG Lowerer (Arbitrary VPU DAGs on TPU) *)

Definition build_mosaic_elementwise (gen : tpu_gen) (sym : string)
    (st : bound_pipeline_stage) (e : bound_elementwise_dag)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  if bed_split_half e then None
  else
  let m := bed_m e in let n := bed_n e in
  let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
  let tile := mos_mxu_tile_nat gen in
  let tm := Nat.min tile m_nat in
  let tn := Nat.min tile n_nat in
  let tm_z := Z.of_nat tm in let tn_z := Z.of_nat tn in
  let m_pad := pad_up_z m tm_z in
  let n_pad := pad_up_z n tn_z in
  let clf := classify_load_index (bed_is_2d e) false n in
  let all_exprs := map (fun s => bsd_expr (bes_expr s)) (bed_stores e) in
  let load_keys := dedup_load_keys (flat_map (collect_expr_loads_raw clf) all_exprs) in
  let n_temps := fold_left Nat.max (map expr_temp_need all_exprs) 2%nat in
  match map_option (fun s => stage_buf st (bes_out_buf s)) (bed_stores e),
        map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
  | Some raw_out_ids, Some raw_in_ids =>
      let out_ids := nat_dedup raw_out_ids in
      let in_ids := nat_dedup raw_in_ids in
      let vb0 := mvb_init in
      let '(lbs,  vb1) := mos_alloc_dag_loads vb0 0%nat tm tn load_keys in
      let '(tmps, vb2) := mvb_alloc_temps_aux vb1 0%nat n_temps tm tn in
      let '(id_obf, bl_obf, vb3) := mvb_alloc vb2 "out_bf16" [tm; tn] MosBf16 false in
      let t0_bytes := align4096_z (Z.of_nat (tm * tn) * 4%Z)%Z in
      let denv := mk_mos_dag_env clf
                    (map (fun ml => (mlb_key ml, (mlb_vmem_id ml, mlb_vmem_var ml))) lbs)
                    [] tmps None in
      let emit_ld (ml : mos_loaded_buf) : option (list mosaic_stmt) :=
        match stage_buf st (dlk_buf (mlb_key ml)) with
        | None => None
        | Some hid =>
            let hv := buf_var hid in
            match dlk_kind (mlb_key ml) with
            | DlkRowBcast =>
                Some [MsVmemZero (mlb_vmem_id ml) (mlb_vmem_var ml);
                      MsEnqueueDma 0%Z (mlb_vmem_id ml) (mlb_bytes ml)
                        hv [MidxConst 0%Z; MidxVar "ni"]
                        (mlb_vmem_var ml) [MidxConst 0%Z; MidxConst 0%Z] 1%nat tn;
                      MsWaitDma 0%Z]
            | _ =>
                Some [MsVmemZero (mlb_vmem_id ml) (mlb_vmem_var ml);
                      MsEnqueueDma 0%Z (mlb_vmem_id ml) (mlb_bytes ml)
                        hv [MidxVar "mi"; MidxVar "ni"]
                        (mlb_vmem_var ml) [MidxConst 0%Z; MidxConst 0%Z] tm tn;
                      MsWaitDma 0%Z]
            end
        end in
      let compile_st (bs : bound_ew_store) : option (list mosaic_stmt) :=
        match stage_buf st (bes_out_buf bs),
              compile_expr_mosaic denv 0%nat (bsd_expr (bes_expr bs)),
              tmps with
        | Some bid, Some ev, (t0_id, t0_v) :: _ =>
            let ov := buf_var bid in
            let odt := floating_to_mosaic_dtype (bes_out_dtype bs) in
            let store_s :=
              match odt with
              | MosBf16 =>
                  [MsVpuUnary t0_id id_obf t0_v "out_bf16" MunCastBf16 None None;
                   MsEnqueueDma 2%Z id_obf bl_obf "out_bf16" [MidxConst 0%Z; MidxConst 0%Z]
                     ov [MidxVar "mi"; MidxVar "ni"] tm tn;
                   MsWaitDma 2%Z]
              | _ =>
                  [MsEnqueueDma 2%Z t0_id t0_bytes t0_v [MidxConst 0%Z; MidxConst 0%Z]
                     ov [MidxVar "mi"; MidxVar "ni"] tm tn;
                   MsWaitDma 2%Z]
              end in
            Some (ev ++ store_s)
        | _, _, _ => None
        end in
      let in_args_opt :=
        map_option (fun ml =>
          match stage_buf st (dlk_buf (mlb_key ml)) with
          | Some hid =>
              let sh := match dlk_kind (mlb_key ml) with
                        | DlkRowBcast => [1%nat; n_nat]
                        | _ => [m_nat; n_nat] end in
              Some (mk_mosaic_hbm_arg (buf_var hid) sh (mlb_dt ml))
          | None => None
          end) lbs in
      let out_args_opt :=
        map_option (fun bs =>
          match stage_buf st (bes_out_buf bs) with
          | Some bid => Some (mk_mosaic_hbm_arg (buf_var bid) [m_nat; n_nat]
                                (floating_to_mosaic_dtype (bes_out_dtype bs)))
          | None => None
          end) (bed_stores e) in
      match map_option emit_ld lbs, map_option compile_st (bed_stores e), in_args_opt, out_args_opt with
      | Some ld_lists, Some st_lists, Some in_args, Some out_args =>
          let body := [
            MsFor "mi" 0%Z m_pad tm_z [
              MsFor "ni" 0%Z n_pad tn_z (List.concat ld_lists ++ List.concat st_lists)
            ]
          ] in
          let mk := mk_mosaic_kernel sym (in_args ++ out_args) (mvb_finish vb3 body) in
          Some (mk, [], nat_dedup (in_ids ++ out_ids), out_ids)
      | _, _, _, _ => None
      end
  | _, _ => None
  end.

(** *** 10.4 Mosaic Multi-Stage Fused Online SDPA ([[contraction_qk; softmax; contraction_pv]]) *)

Definition build_mosaic_fused_sdpa (gen : tpu_gen) (sym : string)
    (st_qk : bound_pipeline_stage) (cqk : bound_contraction)
    (st_sm : bound_pipeline_stage) (rsm : bound_row_reduce)
    (st_pv : bound_pipeline_stage) (cpv : bound_contraction)
    (live_after : list nat)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  match brr_kind rsm with
  | RowSoftmax =>
      match stage_buf st_qk (bc_lhs_buf cqk), stage_buf st_qk (bc_rhs_buf cqk), stage_buf st_qk (bc_out_buf cqk),
            stage_buf st_sm (brr_input_buf rsm), stage_buf st_sm (brr_out_buf rsm),
            stage_buf st_pv (bc_lhs_buf cpv), stage_buf st_pv (bc_rhs_buf cpv), stage_buf st_pv (bc_out_buf cpv) with
      | Some qb, Some kb, Some s_buf, Some sm_in, Some p_buf, Some pv_lhs, Some vb, Some ob =>
          let tile := mos_mxu_tile_nat gen in
          let q_len := bc_m cqk in let kv_len := bc_n cqk in let d_head := bc_k cqk in
          let q_nat := Z.to_nat q_len in let kv_nat := Z.to_nat kv_len in let hd_nat := Z.to_nat d_head in
          let inter := [s_buf; p_buf] in
          if Nat.eqb s_buf sm_in && Nat.eqb p_buf pv_lhs &&
             (bc_batch cqk =? 1)%Z && (bc_n_q_heads cqk =? 1)%Z &&
             (bc_batch cpv =? 1)%Z && (bc_n_q_heads cpv =? 1)%Z &&
             (d_head <=? Z.of_nat tile)%Z &&
             (brr_m rsm =? q_len)%Z && (brr_n rsm =? kv_len)%Z &&
             (bc_m cpv =? q_len)%Z && (bc_k cpv =? kv_len)%Z && (bc_n cpv =? d_head)%Z &&
             negb (bc_lhs_transposed cqk) && negb (bc_lhs_transposed cpv) && negb (bc_rhs_transposed cpv) &&
             dead_intermediates_okb inter live_after then
            let tq := Nat.min tile q_nat in
            let tkv := Nat.min tile kv_nat in
            let tq_z := Z.of_nat tq in let tkv_z := Z.of_nat tkv in
            let q_pad := pad_up_z q_len tq_z in
            let full_kv := ((kv_len / tkv_z) * tkv_z)%Z in
            let rem_kv := Z.to_nat (kv_len - full_kv)%Z in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id cqk) (bsd_expr (bc_epilogue cqk)) with
              | Some bits => fp32_bits_to_mosaic_float bits
              | None =>
                  match brr_scale_bits rsm with
                  | Some bits => fp32_bits_to_mosaic_float bits
                  | None => None
                  end
              end in
            let vb0 := mvb_init in
            let '(id_q,   bl_q,   vb1)  := mvb_alloc vb0 "q_tile" [tq; hd_nat] MosBf16 false in
            let '(id_k,   bl_k,   vb2)  := mvb_alloc vb1 "k_tile" [tkv; hd_nat] MosBf16 false in
            let '(id_kt,  bl_kt,  vb3)  := mvb_alloc vb2 "kt_tile" [hd_nat; tkv] MosBf16 false in
            let '(id_v,   bl_v,   vb4)  := mvb_alloc vb3 "v_tile" [tkv; hd_nat] MosBf16 false in
            let '(id_s,   _,      vb5)  := mvb_alloc vb4 "s_tile" [tq; tkv] MosF32 false in
            let '(id_pf,  _,      vb6)  := mvb_alloc vb5 "p_f32" [tq; tkv] MosF32 false in
            let '(id_pb,  _,      vb7)  := mvb_alloc vb6 "p_bf16" [tq; tkv] MosBf16 false in
            let '(id_oa,  _,      vb8)  := mvb_alloc vb7 "o_acc" [tq; hd_nat] MosF32 false in
            let '(id_oo,  bl_oo,  vb9)  := mvb_alloc vb8 "o_out" [tq; hd_nat] MosF32 false in
            let '(id_mr,  _,      vb10) := mvb_alloc vb9 "m_run" [tq; 1%nat] MosF32 false in
            let '(id_mt,  _,      vb11) := mvb_alloc vb10 "m_tile" [tq; 1%nat] MosF32 false in
            let '(id_mn,  _,      vb12) := mvb_alloc vb11 "m_new" [tq; 1%nat] MosF32 false in
            let '(id_md,  _,      vb13) := mvb_alloc vb12 "m_diff" [tq; 1%nat] MosF32 false in
            let '(id_al,  _,      vb14) := mvb_alloc vb13 "alpha" [tq; 1%nat] MosF32 false in
            let '(id_lr,  _,      vb15) := mvb_alloc vb14 "l_run" [tq; 1%nat] MosF32 false in
            let '(id_ls,  _,      vb16) := mvb_alloc vb15 "l_scaled" [tq; 1%nat] MosF32 false in
            let '(id_lt,  _,      vb17) := mvb_alloc vb16 "l_tile" [tq; 1%nat] MosF32 false in
            let '(id_il,  _,      vb18) := mvb_alloc vb17 "inv_l" [tq; 1%nat] MosF32 false in
            let qv := buf_var qb in let kv := buf_var kb in let vv := buf_var vb in let ov := buf_var ob in
            let kv_block (kv_idx : mosaic_idx) (akv : nat) :=
              let load_k :=
                if bc_rhs_transposed cqk then
                  [MsVmemZero id_k "k_tile";
                   MsEnqueueDma 1%Z id_k bl_k kv [kv_idx; MidxConst 0%Z] "k_tile" [MidxConst 0%Z; MidxConst 0%Z] akv hd_nat;
                   MsWaitDma 1%Z;
                   MsXluTranspose id_k id_kt "k_tile" "kt_tile" akv hd_nat]
                else
                  [MsVmemZero id_kt "kt_tile";
                   MsEnqueueDma 1%Z id_kt bl_kt kv [MidxConst 0%Z; kv_idx] "kt_tile" [MidxConst 0%Z; MidxConst 0%Z] hd_nat akv;
                   MsWaitDma 1%Z] in
              load_k ++ [
                MsVmemZero id_v "v_tile";
                MsEnqueueDma 2%Z id_v bl_v vv [kv_idx; MidxConst 0%Z] "v_tile" [MidxConst 0%Z; MidxConst 0%Z] akv hd_nat;
                MsWaitDma 2%Z;
                MsMatmul id_q id_kt id_s "q_tile" "kt_tile" "s_tile" tq akv hd_nat MaccFalse
              ] ++ match scale_opt with
                   | Some mf => [MsVpuScalar (Some (id_s, "s_tile")) id_s "s_tile" MscMul mf (Some (tq, akv))]
                   | None => []
                   end ++ [
                MsVpuReduce id_s id_mt "s_tile" "m_tile" MredMax 1%nat tq akv;
                MsVpuBinary id_mr id_mt id_mn "m_run" "m_tile" "m_new" MbinMax None;
                MsVpuBinary id_mr id_mn id_md "m_run" "m_new" "m_diff" MbinSub None;
                MsVpuUnary id_md id_al "m_diff" "alpha" MunExp None None;
                MsVpuBinary id_lr id_al id_ls "l_run" "alpha" "l_scaled" MbinMul None;
                MsVpuBinary id_oa id_al id_oa "o_acc" "alpha" "o_acc" MbinMul None;
                MsVpuBinary id_s id_mn id_pf "s_tile" "m_new" "p_f32" MbinSub (Some (tq, akv));
                MsVpuUnary id_pf id_pf "p_f32" "p_f32" MunExp None (Some (tq, akv));
                MsVpuReduce id_pf id_lt "p_f32" "l_tile" MredAdd 1%nat tq akv;
                MsVpuBinary id_ls id_lt id_lr "l_scaled" "l_tile" "l_run" MbinAdd None;
                MsVpuUnary id_mn id_mr "m_new" "m_run" MunCopy None None;
                MsVmemZero id_pb "p_bf16";
                MsVpuUnary id_pf id_pb "p_f32" "p_bf16" MunCastBf16 None (Some (tq, akv));
                MsMatmul id_pb id_v id_oa "p_bf16" "v_tile" "o_acc" tq hd_nat akv MaccTrue
              ] in
            let kv_full := if (0 <? full_kv)%Z then [MsFor "kvi" 0%Z full_kv tkv_z (kv_block (MidxVar "kvi") tkv)] else [] in
            let kv_rem  := if Nat.ltb 0%nat rem_kv then kv_block (MidxConst full_kv) rem_kv else [] in
            let body := [
              MsFor "qi" 0%Z q_pad tq_z ([
                MsVmemZero id_q "q_tile";
                MsEnqueueDma 0%Z id_q bl_q qv [MidxVar "qi"; MidxConst 0%Z] "q_tile" [MidxConst 0%Z; MidxConst 0%Z] tq hd_nat;
                MsWaitDma 0%Z;
                MsVmemZero id_oa "o_acc";
                MsVpuScalar None id_mr "m_run" MscFill (MfltSci (-1)%Z 30%Z) None;
                MsVmemZero id_lr "l_run"
              ] ++ kv_full ++ kv_rem ++ [
                MsVpuUnary id_lr id_il "l_run" "inv_l" MunReciprocal
                  (Some (MfltSci 1%Z (-6)%Z, MfltSci 1%Z 6%Z)) None;
                MsVpuBinary id_oa id_il id_oo "o_acc" "inv_l" "o_out" MbinMul None;
                MsEnqueueDma 3%Z id_oo bl_oo "o_out" [MidxConst 0%Z; MidxConst 0%Z]
                  ov [MidxVar "qi"; MidxConst 0%Z] tq hd_nat;
                MsWaitDma 3%Z
              ])
            ] in
            let k_shape := if bc_rhs_transposed cqk then [kv_nat; hd_nat] else [hd_nat; kv_nat] in
            let hbm_args := [
              mk_mosaic_hbm_arg qv [q_nat; hd_nat] MosBf16;
              mk_mosaic_hbm_arg kv k_shape MosBf16;
              mk_mosaic_hbm_arg vv [kv_nat; hd_nat] MosBf16;
              mk_mosaic_hbm_arg ov [q_nat; hd_nat] MosF32
            ] in
            let mk := mk_mosaic_kernel sym hbm_args (mvb_finish vb18 body) in
            Some (mk, inter, [qb; kb; vb; ob], [ob])
          else None
      | _, _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

Definition build_mosaic_tile_slice (gen : tpu_gen) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (mosaic_kernel * list nat * list nat * list nat) :=
  match stages with
  | [st] =>
      match bps_bound st with
      | BoundContraction c => build_mosaic_contraction gen sym st c
      | BoundRowReduce r =>
          match brr_kind r with
          | RowSoftmax => build_mosaic_online_softmax gen sym st r
          | RowNormSumSq | RowNormSum => build_mosaic_rmsnorm gen sym st r
          end
      | BoundElementwiseDag e => build_mosaic_elementwise gen sym st e
      | BoundAffineScan _ => None
      end
  | [st0; st1; st2] =>
      match bps_bound st0, bps_bound st1, bps_bound st2 with
      | BoundContraction cqk, BoundRowReduce rsm, BoundContraction cpv =>
          build_mosaic_fused_sdpa gen sym st0 cqk st1 rsm st2 cpv live_after
      | _, _, _ => None
      end
  | _ => None
  end.

(** ** 11. Minimal-TCB Verified Finalizers & Unified Entry Point *)

Definition finalize_nki_artifact (target : baseline_target) (pol : tile_numerical_policy)
    (discarded arg_bufs write_bufs : list nat) (nk : nki_kernel)
    : option compiled_tile_artifact :=
  if nki_policy_okb pol (nk_body nk) then
    match emit_verified_nki_kernel target nk with
    | Some (code, manifest) =>
        Some {| cta_backend := "neuron-nki";
                cta_artifact_ext := ".nki.py";
                cta_code := code;
                cta_manifest_json := manifest;
                cta_policy := tile_numerical_policy_name pol;
                cta_premises := nki_premises_for pol (nk_body nk);
                cta_discarded_bufs := discarded;
                cta_arg_bufs := arg_bufs;
                cta_write_bufs := write_bufs |}
    | None => None
    end
  else None.

Definition finalize_mosaic_artifact (target : baseline_target) (pol : tile_numerical_policy)
    (discarded arg_bufs write_bufs : list nat) (mk : mosaic_kernel)
    : option compiled_tile_artifact :=
  if mosaic_policy_okb pol (mk_body mk) then
    match emit_verified_mosaic_kernel target mk with
    | Some (code, manifest) =>
        Some {| cta_backend := "mosaic-tpu";
                cta_artifact_ext := ".tpu.mlir";
                cta_code := code;
                cta_manifest_json := manifest;
                cta_policy := tile_numerical_policy_name pol;
                cta_premises := mosaic_premises_for pol (mk_body mk);
                cta_discarded_bufs := discarded;
                cta_arg_bufs := arg_bufs;
                cta_write_bufs := write_bufs |}
    | None => None
    end
  else None.

Definition compile_bound_tile_slice
    (target : baseline_target) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (sym : string)
    (stages : list bound_pipeline_stage) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  if tile_schedule_target_legalb arch sched then
    match nki_target_gen target with
    | Some gen =>
        match build_nki_tile_slice gen sched sym stages live_after_slice with
        | Some (nk, discarded, arg_bufs, write_bufs) =>
            finalize_nki_artifact target pol discarded arg_bufs write_bufs nk
        | None => None
        end
    | None =>
        match mosaic_target_gen target with
        | Some gen =>
            match build_mosaic_tile_slice gen sched sym stages live_after_slice with
            | Some (mk, discarded, arg_bufs, write_bufs) =>
                finalize_mosaic_artifact target pol discarded arg_bufs write_bufs mk
            | None => None
            end
        | None => None
        end
    end
  else None.

(** ** 12. Closed Soundness Theorems (Zero Axioms, Zero [Admitted]) *)

Theorem compile_bound_tile_slice_rejects_cuda :
  forall dev pol sched sym stages live,
    compile_bound_tile_slice (a100_default_target dev) pol sched sym stages live = None /\
    compile_bound_tile_slice (h100_default_target dev) pol sched sym stages live = None.
Proof.
  intros dev pol sched sym stages live.
  pose proof (tile_schedule_target_legalb_rejects_cuda sched) as [Ha Hh].
  unfold compile_bound_tile_slice.
  split.
  - change (selection_architecture (selected_identity (a100_default_target dev))) with "sm_80"%string.
    rewrite Ha. reflexivity.
  - change (selection_architecture (selected_identity (h100_default_target dev))) with "sm_90a"%string.
    rewrite Hh. reflexivity.
Qed.

Local Lemma finalize_nki_artifact_sound :
  forall target pol disc args writes nk art,
    finalize_nki_artifact target pol disc args writes nk = Some art ->
    cta_backend art = "neuron-nki"%string /\
    emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes nk art H.
  unfold finalize_nki_artifact in H.
  destruct (nki_policy_okb pol (nk_body nk)); [|discriminate].
  destruct (emit_verified_nki_kernel target nk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  split; [reflexivity | split; [reflexivity | intros ->; reflexivity]].
Qed.

Local Lemma finalize_mosaic_artifact_sound :
  forall target pol disc args writes mk art,
    finalize_mosaic_artifact target pol disc args writes mk = Some art ->
    cta_backend art = "mosaic-tpu"%string /\
    emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes mk art H.
  unfold finalize_mosaic_artifact in H.
  destruct (mosaic_policy_okb pol (mk_body mk)); [|discriminate].
  destruct (emit_verified_mosaic_kernel target mk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  split; [reflexivity | split; [reflexivity | intros ->; reflexivity]].
Qed.

Theorem compile_bound_tile_slice_nki_lifecycle_sound :
  forall target pol sched sym stages live art,
    compile_bound_tile_slice target pol sched sym stages live = Some art ->
    cta_backend art = "neuron-nki"%string ->
    exists nk gen st',
      emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
      nki_target_gen target = Some gen /\
      nki_stmts_ports_legalb gen (nk_body nk) = true /\
      trn_lifecycle_run gen (nki_target_sbuf_bytes gen) trn_lifecycle_init
        (extract_nki_lifecycle (nk_body nk)) = Some st' /\
      trn_lifecycle_inv (nki_target_sbuf_bytes gen) st' /\
      (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros target pol sched sym stages live art Hc Hbe.
  unfold compile_bound_tile_slice in Hc.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (nki_target_gen target) as [gen|] eqn:Hgen.
  - destruct (build_nki_tile_slice gen sched sym stages live) as [[[[nk disc] args] writes]|]; [|discriminate].
    apply finalize_nki_artifact_sound in Hc as [_ [Hemit _]].
    destruct (emit_verified_nki_lifecycle_sound _ _ _ _ Hemit) as [gen1 [st' [Hgen1 [Hrun [Hinv Hempty]]]]].
    destruct (emit_verified_nki_ports_legal _ _ _ _ Hemit) as [gen2 [Hgen2 Hports]].
    rewrite Hgen in Hgen1, Hgen2. injection Hgen1 as <-. injection Hgen2 as <-.
    exists nk, gen, st'.
    split; [exact Hemit | split; [reflexivity | split; [exact Hports | split; [exact Hrun | split; [exact Hinv | exact Hempty]]]]].
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (build_mosaic_tile_slice mgen sched sym stages live) as [[[[mk disc] args] writes]|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in Hc as [Hmb _].
    rewrite Hmb in Hbe. discriminate.
Qed.

Theorem compile_bound_tile_slice_mosaic_dma_sound :
  forall target pol sched sym stages live art,
    compile_bound_tile_slice target pol sched sym stages live = Some art ->
    cta_backend art = "mosaic-tpu"%string ->
    exists mk gen st',
      emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
      mosaic_target_gen target = Some gen /\
      mosaic_stmts_geom_okb gen (mk_body mk) = true /\
      tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
        (extract_mosaic_dma (mk_body mk)) = Some st' /\
      tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
      (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle).
Proof.
  intros target pol sched sym stages live art Hc Hbe.
  unfold compile_bound_tile_slice in Hc.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (nki_target_gen target) as [ngen|].
  - destruct (build_nki_tile_slice ngen sched sym stages live) as [[[[nk disc] args] writes]|]; [|discriminate].
    apply finalize_nki_artifact_sound in Hc as [Hnb _].
    rewrite Hnb in Hbe. discriminate.
  - destruct (mosaic_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
    destruct (build_mosaic_tile_slice gen sched sym stages live) as [[[[mk disc] args] writes]|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in Hc as [_ [Hemit _]].
    destruct (emit_verified_mosaic_dma_sound _ _ _ _ Hemit) as [gen1 [st' [Hgen1 [Hrun [Hinv Hidle]]]]].
    pose proof Hemit as Hemit'.
    unfold emit_verified_mosaic_kernel in Hemit'.
    rewrite Hgen in Hemit', Hgen1. injection Hgen1 as <-.
    destruct (mosaic_kernel_validb gen mk) eqn:Hv; [|discriminate].
    apply mosaic_kernel_validb_parts in Hv as [Hgeom _].
    exists mk, gen, st'.
    split; [exact Hemit | split; [reflexivity | split; [exact Hgeom | split; [exact Hrun | split; [exact Hinv | exact Hidle]]]]].
Qed.

Theorem compile_bound_tile_slice_exact_no_premises :
  forall target sched sym stages live art,
    compile_bound_tile_slice target TilePolicyExact sched sym stages live = Some art ->
    cta_premises art = [].
Proof.
  intros target sched sym stages live art Hc.
  unfold compile_bound_tile_slice in Hc.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (nki_target_gen target) as [ngen|].
  - destruct (build_nki_tile_slice ngen sched sym stages live) as [[[[nk disc] args] writes]|]; [|discriminate].
    apply finalize_nki_artifact_sound in Hc as [_ [_ Hexact]].
    exact (Hexact eq_refl).
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (build_mosaic_tile_slice mgen sched sym stages live) as [[[[mk disc] args] writes]|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in Hc as [_ [_ Hexact]].
    exact (Hexact eq_refl).
Qed.
