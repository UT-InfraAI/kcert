(** * Thin Mechanical Tile Backend Translator for AWS Trainium & Google TPU (Layer 2 — Kcert.Emit)

    Pure mechanical 1-to-1 translation from verified, allocated Layer 1
    [TileProgramIR.tile_program] + [TileProgramAlloc.tile_program_placement]
    into typed [NkiAtomicPrinter.nki_kernel] (AWS Trainium [trn1@v0] / [trn2@v0])
    and [MosaicAtomicPrinter.mosaic_kernel] (Google TPU [tpu_v5e@v0] / [tpu_v6e@v0])
    ASTs.

    Minimal-TCB & architectural invariants:
    - ZERO workload-specific builders, fusion logic, or scheduling heuristics.
    - ZERO raw NKI Python strings and ZERO raw Mosaic MLIR strings are
      constructed in this module.
    - All code and JSON manifests are emitted EXCLUSIVELY via
      [emit_verified_nki_kernel] and [emit_verified_mosaic_kernel].
    - Policy validation and premise extraction run directly over the lowered
      atomic backend ASTs.

    Zero axioms. Zero [Admitted]. Zero [Reals]. Strict Layer 2 compliance. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith
  Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import
  Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileSourceBinders
  TileProgramIR TileProgramAlloc TileProgramLowering TilePipelineCompile.
From Kcert.Emit Require Import
  NkiAtomicPrinter MosaicAtomicPrinter.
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

Definition dead_intermediates_okb (inter live_after : list nat) : bool :=
  TileProgramLowering.dead_intermediates_okb inter live_after.

Definition ratio_to_mosaic_float (num den : Z) : mosaic_float :=
  let scale12 : Z := 1000000000000%Z in
  let neg := xorb (num <? 0)%Z (den <? 0)%Z in
  let anum := Z.abs num in
  let aden := Z.abs den in
  let mag : Z := ((anum * scale12 + aden / 2) / aden)%Z in
  let scaled : Z := if neg then (-mag)%Z else mag in
  MfltSci scaled (-12)%Z.

Lemma ratio_to_mosaic_float_neg_half :
  ratio_to_mosaic_float (-1)%Z 2%Z = MfltSci (-500000000000)%Z (-12)%Z /\
  ratio_to_mosaic_float 1%Z (-2)%Z = MfltSci (-500000000000)%Z (-12)%Z /\
  ratio_to_mosaic_float (-2)%Z 3%Z = MfltSci (-666666666667)%Z (-12)%Z /\
  render_mosaic_float (ratio_to_mosaic_float (-1)%Z 2%Z) = "-500000000000e-12"%string.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition tile_buf_ref_name (b : tile_buf_ref) : string :=
  match b with
  | TbrHbm _ v | TbrTile _ v | TbrAccum _ v | TbrScalarParam _ v => v
  end.

Definition tile_ref_tile_id_name (r : tile_ref) : option (nat * string) :=
  match tr_id r with
  | TbrTile tid v => Some (tid, v)
  | _ => None
  end.

Definition tile_ref_unsliced_tile_id_name (r : tile_ref) : option (nat * string) :=
  match tr_id r, tr_slices r with
  | TbrTile tid v, [] => Some (tid, v)
  | _, _ => None
  end.

(** ** 2. Policy Gates & Premise Extraction Directly Over Lowered Atomic ASTs *)

Fixpoint nki_stmt_has_matmul (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_matmul s || go r end in
  match st with
  | NsMatmul _ _ _ _ _ _ | NsMatmulLoopStep _ _ _ _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition ratio_is_dyadicb (num den : Z) : bool :=
  if Z.eqb den 0%Z then false
  else
    let g := Z.gcd num den in
    let d := Z.abs (Z.div den g) in
    (0 <? d)%Z && (Z.land d (d - 1) =? 0)%Z.

Definition ratio_exact_12_decb (num den : Z) : bool :=
  ratio_is_dyadicb num den &&
  (Z.modulo (Z.abs num * 1000000000000%Z) (Z.abs den) =? 0)%Z.

Definition nki_scalar_exact_okb (sv : nki_scalar_val) : bool :=
  match sv with
  | NsvRatio num den => ratio_is_dyadicb num den
  | _ => true
  end.

Definition tile_scalar_mos_exact_okb (sc : tile_scalar) : bool :=
  match sc with
  | TscRatio num den => ratio_exact_12_decb num den
  | _ => true
  end.

Fixpoint tile_stmt_mos_exact_okb (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsFor _ _ _ _ _ body => forallb tile_stmt_mos_exact_okb body
  | TsIf _ tb eb => forallb tile_stmt_mos_exact_okb tb && forallb tile_stmt_mos_exact_okb eb
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      match sc_opt with Some sc => tile_scalar_mos_exact_okb sc | None => true end
  | TsElemScalar _ _ _ c0 op1_opt _ _ =>
      tile_scalar_mos_exact_okb c0 &&
      match op1_opt with Some (_, c1) => tile_scalar_mos_exact_okb c1 | None => true end
  | TsFillScalar _ c0 _ => tile_scalar_mos_exact_okb c0
  | TsElemLut _ _ _ sc_opt dom_opt _ _ =>
      match sc_opt with Some sc => tile_scalar_mos_exact_okb sc | None => true end &&
      match dom_opt with
      | Some (lo, hi) => tile_scalar_mos_exact_okb lo && tile_scalar_mos_exact_okb hi
      | None => true
      end
  | TsCausalMask _ _ _ _ fv => tile_scalar_mos_exact_okb fv
  | _ => true
  end.

Fixpoint nki_lookup_sbuf_dtype (env : list (string * nki_dtype)) (v : string)
    : option nki_dtype :=
  match env with
  | [] => None
  | (k, dt) :: rest => if String.eqb k v then Some dt else nki_lookup_sbuf_dtype rest v
  end.

Definition nki_dtype_is_fp8b (dt : nki_dtype) : bool :=
  match dt with NkiF8E4M3 => true | _ => false end.

Definition nki_ref_is_fp8b (env : list (string * nki_dtype)) (r : nki_tensor_ref) : bool :=
  match nki_lookup_sbuf_dtype env (ntr_var r) with
  | Some dt => nki_dtype_is_fp8b dt
  | None => false
  end.

Definition nki_matmul_is_fp8b (env : list (string * nki_dtype))
    (stat mov : nki_tensor_ref) (dr : bool) : bool :=
  dr || nki_ref_is_fp8b env stat || nki_ref_is_fp8b env mov.

Fixpoint nki_stmt_matmul_kinds (env : list (string * nki_dtype)) (st : nki_stmt)
    {struct st} : bool * bool * list (string * nki_dtype) :=
  let fix go (e : list (string * nki_dtype)) (xs : list nki_stmt) {struct xs}
      : bool * bool * list (string * nki_dtype) :=
    match xs with
    | [] => (false, false, e)
    | s :: r =>
        let '(bf1, fp1, e1) := nki_stmt_matmul_kinds e s in
        let '(bf2, fp2, e2) := go e1 r in
        (bf1 || bf2, fp1 || fp2, e2)
    end in
  match st with
  | NsSbufAlloc _ var _ dt _ | NsSbufAllocNd _ var _ _ dt _ =>
      (false, false, (var, dt) :: env)
  | NsMatmul _ _ stat mov _ dr | NsMatmulLoopStep _ _ _ stat mov dr =>
      let is_fp8 := nki_matmul_is_fp8b env stat mov dr in
      (negb is_fp8, is_fp8, env)
  | NsFor _ _ body =>
      let '(bf, fp, _) := go env body in (bf, fp, env)
  | NsIfGuard _ tb eb =>
      let '(bf1, fp1, _) := go env tb in
      let '(bf2, fp2, _) := go env eb in
      (bf1 || bf2, fp1 || fp2, env)
  | _ => (false, false, env)
  end.

Fixpoint nki_stmts_matmul_kinds (env : list (string * nki_dtype)) (xs : list nki_stmt)
    : bool * bool * list (string * nki_dtype) :=
  match xs with
  | [] => (false, false, env)
  | s :: r =>
      let '(bf1, fp1, e1) := nki_stmt_matmul_kinds env s in
      let '(bf2, fp2, e2) := nki_stmts_matmul_kinds e1 r in
      (bf1 || bf2, fp1 || fp2, e2)
  end.

Fixpoint nki_stmt_has_lut (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with [] => false | s :: r => nki_stmt_has_lut s || go r end in
  match st with
  | NsActivation _ _ op _ | NsActivationReduce _ _ op _ _ _ =>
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
  | NsActivationReduce _ _ _ _ _ _ => true
  | NsReciprocal _ _ _ => true
  | NsAffineSelectCausal _ _ _ _ _ => true
  | NsActivation _ _ op sc_opt =>
      match op with
      | NkiActCopy | NkiActSquare =>
          match sc_opt with Some sc => negb (nki_scalar_exact_okb sc) | None => false end
      | _ => true
      end
  | NsPsumDrain _ _ _ _ => false
  | NsPsumDrainScaled _ _ _ sc => negb (nki_scalar_exact_okb sc)
  | NsTensorScalar _ _ _ c0 op1_opt _ =>
      negb (nki_scalar_exact_okb c0) ||
      match op1_opt with Some (_, c1) => negb (nki_scalar_exact_okb c1) | None => false end
  | NsMemset _ val => negb (nki_scalar_exact_okb val)
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition nki_stmts_has_matmul (xs : list nki_stmt) : bool :=
  existsb nki_stmt_has_matmul xs.

Definition nki_stmts_has_fp8_matmul (xs : list nki_stmt) : bool :=
  snd (fst (nki_stmts_matmul_kinds [] xs)).

Definition nki_stmts_has_bf16_matmul (xs : list nki_stmt) : bool :=
  fst (fst (nki_stmts_matmul_kinds [] xs)).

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
  | MsVpuReduce _ _ _ _ MredAdd _ _ cols => Nat.ltb 1%nat cols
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

(** ** 3. Pure Mechanical 1-to-1 AWS Trainium NKI Translator *)

Definition dt_nki (dt : tile_dtype) : nki_dtype :=
  match dt with
  | TileF32 => NkiF32
  | TileBF16 => NkiBF16
  | TileF8E4M3 => NkiF8E4M3
  end.

Definition alu_nki (op : tile_bin_op) : option nki_alu_op :=
  match op with
  | TileBinAdd => Some NkiAdd
  | TileBinSub => Some NkiSub
  | TileBinMul => Some NkiMul
  | TileBinMax => Some NkiMax
  | TileBinMin => Some NkiMin
  | TileBinDiv => None
  end.

Definition red_nki (rop : tile_reduce_op) : nki_alu_op :=
  match rop with
  | TileRedAdd => NkiAdd
  | TileRedMax => NkiMax
  end.

Definition act_nki (act : tile_act_kind) : nki_act_op :=
  match act with
  | TactExp => NkiActExp
  | TactTanh => NkiActTanh
  | TactSilu => NkiActSilu
  | TactRsqrt => NkiActRsqrt
  | TactSqrt => NkiActSqrt
  | TactSquare => NkiActSquare
  | TactRecip => NkiActReciprocal
  | TactCopy => NkiActCopy
  end.

Definition lut_act_nki (lop : tile_lut_op) : nki_act_op :=
  match lop with
  | TileLutExp => NkiActExp
  | TileLutTanh => NkiActTanh
  | TileLutSilu => NkiActSilu
  | TileLutRsqrt => NkiActRsqrt
  | TileLutRecip => NkiActReciprocal
  end.

Definition cmp_nki (op : tile_cmp_op) : nki_cmp_op :=
  match op with
  | TcmpLt => NcmpLt
  | TcmpLe => NcmpLe
  | TcmpEq => NcmpEq
  | TcmpNe => NcmpNe
  | TcmpGt => NcmpGt
  | TcmpGe => NcmpGe
  end.

Fixpoint lower_tix_nki (e : tix_expr) : nki_index_expr :=
  match e with
  | TixConst z => NixConst z
  | TixVar v => NixVar v
  | TixAdd a b => NixAdd (lower_tix_nki a) (lower_tix_nki b)
  | TixSub a b => NixSub (lower_tix_nki a) (lower_tix_nki b)
  | TixMul a b => NixMul (lower_tix_nki a) (lower_tix_nki b)
  | TixFloorDiv a b => NixFloorDiv (lower_tix_nki a) (lower_tix_nki b)
  | TixMin a b => NixMin (lower_tix_nki a) (lower_tix_nki b)
  | TixProgramId ax => NixProgramId ax
  end.

Definition lower_slice_nki (s : tile_slice) : nki_dim_slice :=
  match s with
  | TisIndex e => NdsIndex (lower_tix_nki e)
  | TisRange lo hi => NdsRange (lower_tix_nki lo) (lower_tix_nki hi)
  end.

Definition lower_ref_nki (r : tile_ref) : nki_tensor_ref :=
  mk_nki_tensor_ref (tile_buf_ref_name (tr_id r)) (map lower_slice_nki (tr_slices r)).

Definition lower_scalar_nki (sc : tile_scalar) : nki_scalar_val :=
  match sc with
  | TscInt z => NsvInt z
  | TscSci m e => NsvSci m e
  | TscRatio n d => NsvRatio n d
  | TscRef r => NsvTensor (lower_ref_nki r)
  end.

Fixpoint lower_cond_nki (c : tile_cond) : nki_cond :=
  match c with
  | TcondCmp op l r => NcondCmp (cmp_nki op) (lower_tix_nki l) (lower_tix_nki r)
  | TcondAnd a b => NcondAnd (lower_cond_nki a) (lower_cond_nki b)
  | TcondOr a b => NcondOr (lower_cond_nki a) (lower_cond_nki b)
  end.

Definition tile_scalar_is_zero (sc : tile_scalar) : bool :=
  match sc with
  | TscInt 0%Z => true
  | TscSci 0%Z _ => true
  | _ => false
  end.

(** Fold adjacent [NsSbufAlloc ... false; NsSbufZero tid v] into [NsSbufAlloc ... true]
    so the emitted AST always matches the single-statement [zeroed] lookahead
    contract in [runtime/backend/neuron_nki.py]. *)
Fixpoint fold_nki_alloc_zero_stmt (st : nki_stmt) {struct st} : nki_stmt :=
  let fix go (xs : list nki_stmt) {struct xs} : list nki_stmt :=
    match xs with
    | [] => []
    | NsSbufAlloc tid v r dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
        if Nat.eqb tid tid' && String.eqb v v' then
          NsSbufAlloc tid v r dt true :: go rest
        else
          NsSbufAlloc tid v r dt false :: go tl
    | NsSbufAllocNd tid v r fdims dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
        if Nat.eqb tid tid' && String.eqb v v' then
          NsSbufAllocNd tid v r fdims dt true :: go rest
        else
          NsSbufAllocNd tid v r fdims dt false :: go tl
    | s :: rest => fold_nki_alloc_zero_stmt s :: go rest
    end in
  match st with
  | NsFor iv trip body => NsFor iv trip (go body)
  | NsIfGuard c tb eb => NsIfGuard c (go tb) (go eb)
  | _ => st
  end.

Fixpoint fold_nki_alloc_zero_stmts (xs : list nki_stmt) : list nki_stmt :=
  match xs with
  | [] => []
  | NsSbufAlloc tid v r dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
      if Nat.eqb tid tid' && String.eqb v v' then
        NsSbufAlloc tid v r dt true :: fold_nki_alloc_zero_stmts rest
      else
        NsSbufAlloc tid v r dt false :: fold_nki_alloc_zero_stmts tl
  | NsSbufAllocNd tid v r fdims dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
      if Nat.eqb tid tid' && String.eqb v v' then
        NsSbufAllocNd tid v r fdims dt true :: fold_nki_alloc_zero_stmts rest
      else
        NsSbufAllocNd tid v r fdims dt false :: fold_nki_alloc_zero_stmts tl
  | s :: rest => fold_nki_alloc_zero_stmt s :: fold_nki_alloc_zero_stmts rest
  end.

Fixpoint lower_stmt_nki (pl : trn_tile_placement) (st : tile_stmt) {struct st}
    : option (list nki_stmt) :=
  let fix go (xs : list tile_stmt) {struct xs} : option (list nki_stmt) :=
    match xs with
    | [] => Some []
    | s :: rest =>
        match lower_stmt_nki pl s, go rest with
        | Some ys, Some zs => Some (ys ++ zs)
        | _, _ => None
        end
    end in
  match st with
  | TsAllocTile tid name _ f_dims dt zeroed =>
      match lookup_trn_placement pl tid with
      | None => None
      | Some rect =>
          match f_dims with
          | [] => None
          | [_] => Some [NsSbufAlloc tid name rect (dt_nki dt) zeroed]
          | _ :: _ :: _ => Some [NsSbufAllocNd tid name rect f_dims (dt_nki dt) zeroed]
          end
      end
  | TsZeroTile tid name => Some [NsSbufZero tid name]
  | TsFreeTile tid => Some [NsSbufFree tid]
  | TsAllocAccum bank name p_dim f_dim => Some [NsPsumAlloc bank name p_dim f_dim]
  | TsLet iv expr => Some [NsLetIndex iv (lower_tix_nki expr)]
  | TsFor iv lo hi step _ body =>
      match go body with
      | None => None
      | Some [] => Some []
      | Some body' =>
          match tix_simplify lo, tix_simplify step with
          | TixConst 0%Z, TixConst 1%Z =>
              Some [NsFor iv (lower_tix_nki (tix_simplify hi)) body']
          | lo', step' =>
              let iv_i := String.append iv "_i" in
              let trip :=
                tix_simplify
                  (TixFloorDiv
                     (TixAdd (TixSub hi lo') (TixSub step' (TixConst 1%Z)))
                     step') in
              let iv_val :=
                tix_simplify (TixAdd lo' (TixMul (TixVar iv_i) step')) in
              Some [NsFor iv_i (lower_tix_nki trip)
                      (NsLetIndex iv (lower_tix_nki iv_val) :: body')]
          end
      end
  | TsIf cond tb eb =>
      match go tb, go eb with
      | Some [], Some [] => Some []
      | Some [], Some _ => None
      | Some tb', Some eb' => Some [NsIfGuard (lower_cond_nki cond) tb' eb']
      | _, _ => None
      end
  | TsHbmLoad dst src _ _ zero_pad =>
      let load_s := NsDmaLoad (lower_ref_nki dst) (lower_ref_nki src) in
      if zero_pad then
        match tr_id dst, tr_slices dst with
        | TbrTile tid var, [] => Some [NsSbufZero tid var; load_s]
        | _, _ => None
        end
      else Some [load_s]
  | TsHbmStore dst src _ _ =>
      Some [NsDmaStore (lower_ref_nki dst) (lower_ref_nki src)]
  | TsContraction bank acc_ref lhs rhs _ _ _ _ acc dr =>
      let p := tile_buf_ref_name (tr_id acc_ref) in
      let l := lower_ref_nki lhs in
      let r := lower_ref_nki rhs in
      match acc with
      | TamOverwrite => Some [NsMatmul bank p l r false dr]
      | TamAccum => Some [NsMatmul bank p l r true dr]
      | TamOnLoopIv ki => Some [NsMatmulLoopStep bank ki p l r dr]
      end
  | TsAccumDrain dst bank acc_name _ _ scale_opt use_se =>
      let d := lower_ref_nki dst in
      match scale_opt with
      | Some sc =>
          if use_se then None
          else Some [NsPsumDrainScaled bank d acc_name (lower_scalar_nki sc)]
      | None => Some [NsPsumDrain bank d acc_name use_se]
      end
  | TsTranspose tmp_bank tmp_name dst src _ _ _ bit_exact =>
      Some [NsTranspose tmp_bank tmp_name (lower_ref_nki dst) (lower_ref_nki src)
              (negb bit_exact)]
  | TsRowReduce dst src rop axis _ f =>
      if Nat.eqb axis 1%nat && Nat.ltb 0%nat f then
        if Nat.eqb f 1%nat then
          Some [NsSbufCopy (lower_ref_nki dst) (lower_ref_nki src)]
        else
          Some [NsTensorReduce (lower_ref_nki dst) (lower_ref_nki src) (red_nki rop)]
      else None
  | TsBroadcastRow dst src _ f _ =>
      Some [NsStreamShuffleBcastRow
              (tile_buf_ref_name (tr_id dst)) (tile_buf_ref_name (tr_id src)) f]
  | TsElemBinary dst lhs rhs bop _ =>
      match alu_nki bop with
      | Some op =>
          Some [NsTensorBinary (lower_ref_nki dst) (lower_ref_nki lhs) (lower_ref_nki rhs) op]
      | None => None
      end
  | TsElemScalar dst src op0 c0 op1_opt use_se _ =>
      match op0, op1_opt, use_se, c0 with
      | TileBinMul, None, true, TscInt _
      | TileBinMul, None, true, TscSci _ _
      | TileBinMul, None, true, TscRatio _ _ =>
          Some [NsActivation (lower_ref_nki dst) (lower_ref_nki src)
                  NkiActCopy (Some (lower_scalar_nki c0))]
      | _, _, _, _ =>
          match alu_nki op0 with
          | None => None
          | Some a0 =>
              match op1_opt with
              | None =>
                  Some [NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                          a0 (lower_scalar_nki c0) None use_se]
              | Some (op1, c1) =>
                  match alu_nki op1 with
                  | Some a1 =>
                      Some [NsTensorScalar (lower_ref_nki dst) (lower_ref_nki src)
                              a0 (lower_scalar_nki c0) (Some (a1, lower_scalar_nki c1)) use_se]
                  | None => None
                  end
              end
          end
      end
  | TsFillScalar dst c0 _ =>
      match c0 with
      | TscRef _ => None
      | _ =>
          match tr_id dst, tr_slices dst with
          | TbrTile tid var, [] =>
              if tile_scalar_is_zero c0 then Some [NsSbufZero tid var]
              else Some [NsMemset (nki_var_ref var) (lower_scalar_nki c0)]
          | _, _ =>
              Some [NsMemset (lower_ref_nki dst) (lower_scalar_nki c0)]
          end
      end
  | TsElemLut dst src lop sc_opt _ use_ve_recip _ =>
      let d := lower_ref_nki dst in
      let s := lower_ref_nki src in
      match lop, sc_opt with
      | TileLutRecip, None => Some [NsReciprocal d s use_ve_recip]
      | _, _ => Some [NsActivation d s (lut_act_nki lop) (option_map lower_scalar_nki sc_opt)]
      end
  | TsElemUnaryExact dst src uop use_se _ =>
      let d := lower_ref_nki dst in
      let s := lower_ref_nki src in
      match uop with
      | TileUnaryCopy | TileUnaryCast _ => Some [NsSbufCopy d s]
      | TileUnaryNeg =>
          if use_se then
            Some [NsActivation d s NkiActCopy (Some (NsvInt (-1)%Z))]
          else
            Some [NsTensorScalar d s NkiMul (NsvInt (-1)%Z) None false]
      | TileUnarySqrt => Some [NsActivation d s NkiActSqrt None]
      | TileUnarySquare => Some [NsActivation d s NkiActSquare None]
      | TileUnaryAbs => None
      end
  | TsActReduce dst src act bias_opt rop red_dst =>
      Some [NsActivationReduce (lower_ref_nki dst) (lower_ref_nki src)
              (act_nki act) (option_map lower_ref_nki bias_opt)
              (red_nki rop) (lower_ref_nki red_dst)]
  | TsCausalMask dst src width offset_expr on_false =>
      Some [NsAffineSelectCausal (lower_ref_nki dst) (lower_ref_nki src)
              width (lower_tix_nki offset_expr) (lower_scalar_nki on_false)]
  | TsAffineScan dst a_ref b_ref init_ref op0 op1 _ _ =>
      match alu_nki op0, alu_nki op1 with
      | Some a0, Some a1 =>
          Some [NsTensorScan (lower_ref_nki dst) (lower_ref_nki a_ref)
                  (lower_ref_nki b_ref) (lower_ref_nki init_ref) a0 a1]
      | _, _ => None
      end
  | TsCoreBarrier tid_opt =>
      Some [NsCoreBarrier (option_map snd tid_opt)]
  end.

Fixpoint lower_stmts_nki (pl : trn_tile_placement) (stmts : list tile_stmt)
    : option (list nki_stmt) :=
  match stmts with
  | [] => Some []
  | s :: rest =>
      match lower_stmt_nki pl s, lower_stmts_nki pl rest with
      | Some ys, Some zs => Some (ys ++ zs)
      | _, _ => None
      end
  end.

Definition lower_output_hbm_decls_nki (decls : list tile_hbm_decl) : list nki_stmt :=
  flat_map (fun d =>
    if thd_is_output d then
      [NsHbmAlloc (thd_name d) (map lower_tix_nki (thd_shape d))
         (dt_nki (thd_dt d)) (thd_shared d)]
    else []) decls.

Definition lower_tile_program_to_nki (_gen : trn_nc_gen)
    (tp : tile_program) (pl : trn_tile_placement) : option nki_kernel :=
  match lower_stmts_nki pl (tp_body tp) with
  | None => None
  | Some body' =>
      let hbm_allocs := lower_output_hbm_decls_nki (tp_hbm_decls tp) in
      let full_body := fold_nki_alloc_zero_stmts (hbm_allocs ++ body') in
      Some (mk_nki_kernel
              (tp_name tp) (tp_param_names tp) (tp_return_names tp)
              (tp_sbuf_ssa_unpin tp) (tp_lnc_cores tp) full_body)
  end.

(** ** 4. Pure Mechanical 1-to-1 Google TPU Mosaic MLIR Translator *)

Definition dt_mos (dt : tile_dtype) : option mosaic_dtype :=
  match dt with
  | TileBF16 => Some MosBf16
  | TileF32 => Some MosF32
  | TileF8E4M3 => None
  end.

Definition bin_mos (op : tile_bin_op) : mosaic_binary_op :=
  match op with
  | TileBinAdd => MbinAdd
  | TileBinSub => MbinSub
  | TileBinMul => MbinMul
  | TileBinDiv => MbinDiv
  | TileBinMax => MbinMax
  | TileBinMin => MbinMin
  end.

Definition sc_mos (op : tile_bin_op) : mosaic_scalar_op :=
  match op with
  | TileBinAdd => MscAdd
  | TileBinSub => MscSub
  | TileBinMul => MscMul
  | TileBinDiv => MscDiv
  | TileBinMax => MscMax
  | TileBinMin => MscMin
  end.

Definition red_mos (rop : tile_reduce_op) : mosaic_reduce_op :=
  match rop with
  | TileRedAdd => MredAdd
  | TileRedMax => MredMax
  end.

Definition lut_mos (lop : tile_lut_op) : option mosaic_unary_op :=
  match lop with
  | TileLutExp => Some MunExp
  | TileLutTanh => Some MunTanh
  | TileLutRsqrt => Some MunRsqrt
  | TileLutRecip => Some MunReciprocal
  | TileLutSilu => None
  end.

Definition uop_mos (uop : tile_exact_uop) : option mosaic_unary_op :=
  match uop with
  | TileUnaryCopy => Some MunCopy
  | TileUnaryNeg => Some MunNeg
  | TileUnaryAbs => Some MunAbs
  | TileUnarySqrt => Some MunSqrt
  | TileUnarySquare => None
  | TileUnaryCast TileBF16 => Some MunCastBf16
  | TileUnaryCast TileF32 => Some MunCastF32
  | TileUnaryCast TileF8E4M3 => None
  end.

Definition acc_mos (am : tile_acc_mode) : mosaic_accum_mode :=
  match am with
  | TamOverwrite => MaccFalse
  | TamAccum => MaccTrue
  | TamOnLoopIv iv => MaccGtZero iv
  end.

Definition lower_tix_mos (e : tix_expr) : option mosaic_idx :=
  let e' := tix_simplify e in
  match e' with
  | TixConst z => Some (MidxConst z)
  | TixVar iv => Some (MidxVar iv)
  | TixAdd (TixVar iv) (TixConst d) | TixAdd (TixConst d) (TixVar iv) =>
      if (0 <=? d)%Z then Some (MidxVarAdd iv d)
      else Some (MidxVarSub iv (-d)%Z)
  | TixSub (TixVar iv) (TixConst d) =>
      if (0 <=? d)%Z then Some (MidxVarSub iv d)
      else Some (MidxVarAdd iv (-d)%Z)
  | _ => option_map MidxConst (tix_eval_const e')
  end.

Definition lower_slice_mos (s : tile_slice) : option mosaic_idx :=
  match s with
  | TisIndex e => lower_tix_mos e
  | TisRange lo _ => lower_tix_mos lo
  end.

Definition lower_vmem_idx_mos (r : tile_ref) (f_len : nat) : option (list mosaic_idx) :=
  match tr_slices r with
  | [] =>
      Some (if Nat.eqb f_len 0%nat then [MidxConst 0%Z] else [MidxConst 0%Z; MidxConst 0%Z])
  | sls => map_option lower_slice_mos sls
  end.

Definition lower_scalar_mos (sc : tile_scalar) : option mosaic_float :=
  match sc with
  | TscInt z => Some (MfltInt z)
  | TscSci m e => Some (MfltSci m e)
  | TscRatio num den =>
      if Z.eqb den 0%Z then None else Some (ratio_to_mosaic_float num den)
  | TscRef _ => None
  end.

Definition lower_dom_mos (dom_opt : option (tile_scalar * tile_scalar))
    : option (option (mosaic_float * mosaic_float)) :=
  match dom_opt with
  | None => Some None
  | Some (lo, hi) =>
      match lower_scalar_mos lo, lower_scalar_mos hi with
      | Some l, Some h => Some (Some (l, h))
      | _, _ => None
      end
  end.

Fixpoint lower_stmt_mos (pl : tpu_tile_placement) (sem_next : Z) (st : tile_stmt)
    {struct st} : option (list mosaic_stmt * Z) :=
  let fix go (sn : Z) (xs : list tile_stmt) {struct xs}
      : option (list mosaic_stmt * Z) :=
    match xs with
    | [] => Some ([], sn)
    | s :: rest =>
        match lower_stmt_mos pl sn s with
        | None => None
        | Some (ys, sn1) =>
            match go sn1 rest with
            | None => None
            | Some (zs, sn2) => Some (ys ++ zs, sn2)
            end
        end
    end in
  match st with
  | TsAllocTile tid name p_dim f_dims dt zeroed =>
      match lookup_tpu_placement pl tid, dt_mos dt with
      | Some buf, Some mdt =>
          Some ([MsVmemAlloc tid name (p_dim :: f_dims) mdt buf zeroed], sem_next)
      | _, _ => None
      end
  | TsZeroTile tid name => Some ([MsVmemZero tid name], sem_next)
  | TsFreeTile tid => Some ([MsVmemFree tid], sem_next)
  | TsAllocAccum _ _ _ _ | TsLet _ _ => Some ([], sem_next)
  | TsFor iv lo hi step _ body =>
      match tix_eval_const lo, tix_eval_const hi, tix_eval_const step, go sem_next body with
      | Some l, Some h, Some s, Some ([], sn') => Some ([], sn')
      | Some l, Some h, Some s, Some (body', sn') =>
          Some ([MsFor iv l h s body'], sn')
      | _, _, _, _ => None
      end
  | TsHbmLoad dst src p_len f_len zero_pad =>
      match tile_ref_tile_id_name dst with
      | None => None
      | Some (dst_tid, dst_v) =>
          match lookup_tpu_placement pl dst_tid,
                map_option lower_slice_mos (tr_slices src),
                lower_vmem_idx_mos dst f_len with
          | Some buf, Some src_idx, Some dst_idx =>
              let hbm_v := tile_buf_ref_name (tr_id src) in
              let sem := Z.modulo sem_next 8%Z in
              let pre := if zero_pad then [MsVmemZero dst_tid dst_v] else [] in
              Some (pre ++
                    [MsEnqueueDma sem dst_tid (tvb_byte_len buf)
                       hbm_v src_idx dst_v dst_idx p_len f_len;
                     MsWaitDma sem],
                    (sem_next + 1)%Z)
          | _, _, _ => None
          end
      end
  | TsHbmStore dst src p_len f_len =>
      match tile_ref_tile_id_name src with
      | None => None
      | Some (src_tid, src_v) =>
          match lookup_tpu_placement pl src_tid,
                lower_vmem_idx_mos src f_len,
                map_option lower_slice_mos (tr_slices dst) with
          | Some buf, Some src_idx, Some dst_idx =>
              let hbm_v := tile_buf_ref_name (tr_id dst) in
              let sem := Z.modulo sem_next 8%Z in
              Some ([MsEnqueueDma sem src_tid (tvb_byte_len buf)
                       src_v src_idx hbm_v dst_idx p_len f_len;
                     MsWaitDma sem],
                    (sem_next + 1)%Z)
          | _, _, _ => None
          end
      end
  | TsContraction _ acc_ref lhs rhs m k n _ acc _ =>
      match tile_ref_unsliced_tile_id_name lhs, tile_ref_unsliced_tile_id_name rhs,
            tile_ref_unsliced_tile_id_name acc_ref with
      | Some (lid, lv), Some (rid, rv), Some (aid, av) =>
          (* TsContraction carries (m, k, n); MsMatmul takes (m, n, k). *)
          Some ([MsMatmul lid rid aid lv rv av m n k (acc_mos acc)], sem_next)
      | _, _, _ => None
      end
  | TsTranspose _ _ dst src rows cols _ _ =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some (sid, sv), Some (did, dv) =>
          Some ([MsXluTranspose sid did sv dv rows cols], sem_next)
      | _, _ => None
      end
  | TsRowReduce dst src rop axis p f =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some (sid, sv), Some (did, dv) =>
          Some ([MsVpuReduce sid did sv dv (red_mos rop) axis p f], sem_next)
      | _, _ => None
      end
  | TsElemBinary dst lhs rhs bop dims_opt =>
      match tile_ref_unsliced_tile_id_name lhs, tile_ref_unsliced_tile_id_name rhs,
            tile_ref_unsliced_tile_id_name dst with
      | Some (lid, lv), Some (rid, rv), Some (did, dv) =>
          Some ([MsVpuBinary lid rid did lv rv dv (bin_mos bop) dims_opt], sem_next)
      | _, _, _ => None
      end
  | TsElemScalar dst src op0 c0 op1_opt _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst, lower_scalar_mos c0 with
      | Some (sid, sv), Some (did, dv), Some mf0 =>
          match op1_opt with
          | None =>
              Some ([MsVpuScalar (Some (sid, sv)) did dv (sc_mos op0) mf0 dims_opt], sem_next)
          | Some (op1, c1) =>
              match lower_scalar_mos c1 with
              | Some mf1 =>
                  Some ([MsVpuScalar (Some (sid, sv)) did dv (sc_mos op0) mf0 dims_opt;
                         MsVpuScalar (Some (did, dv)) did dv (sc_mos op1) mf1 dims_opt],
                        sem_next)
              | None => None
              end
          end
      | _, _, _ => None
      end
  | TsFillScalar dst c0 dims_opt =>
      match tile_ref_unsliced_tile_id_name dst, lower_scalar_mos c0 with
      | Some (did, dv), Some mf0 =>
          Some ([MsVpuScalar None did dv MscFill mf0 dims_opt], sem_next)
      | _, _ => None
      end
  | TsElemLut dst src lop sc_opt domain_opt _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst,
            lut_mos lop, lower_dom_mos domain_opt with
      | Some (sid, sv), Some (did, dv), Some muop, Some dom' =>
          match sc_opt with
          | None => Some ([MsVpuUnary sid did sv dv muop dom' dims_opt], sem_next)
          | Some sc =>
              match lower_scalar_mos sc with
              | Some mf =>
                  Some ([MsVpuScalar (Some (sid, sv)) did dv MscMul mf dims_opt;
                         MsVpuUnary did did dv dv muop dom' dims_opt], sem_next)
              | None => None
              end
          end
      | _, _, _, _ => None
      end
  | TsElemUnaryExact dst src uop _ dims_opt =>
      match tile_ref_unsliced_tile_id_name src, tile_ref_unsliced_tile_id_name dst with
      | Some (sid, sv), Some (did, dv) =>
          match uop with
          | TileUnarySquare =>
              Some ([MsVpuBinary sid sid did sv sv dv MbinMul dims_opt], sem_next)
          | _ =>
              match uop_mos uop with
              | Some muop => Some ([MsVpuUnary sid did sv dv muop None dims_opt], sem_next)
              | None => None
              end
          end
      | _, _ => None
      end
  | TsAccumDrain _ _ _ _ _ _ _ | TsBroadcastRow _ _ _ _ _
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => None
  end.

Fixpoint lower_stmts_mos (pl : tpu_tile_placement) (sem_next : Z)
    (stmts : list tile_stmt) : option (list mosaic_stmt * Z) :=
  match stmts with
  | [] => Some ([], sem_next)
  | s :: rest =>
      match lower_stmt_mos pl sem_next s with
      | None => None
      | Some (ys, sn1) =>
          match lower_stmts_mos pl sn1 rest with
          | None => None
          | Some (zs, sn2) => Some (ys ++ zs, sn2)
          end
      end
  end.

Definition lower_hbm_arg_mos (d : tile_hbm_decl) : option mosaic_hbm_arg :=
  match dt_mos (thd_dt d) with
  | Some mdt => Some (mk_mosaic_hbm_arg (thd_name d) (thd_static_shape d) mdt)
  | None => None
  end.

Definition lower_tile_program_to_mosaic (_gen : tpu_gen)
    (tp : tile_program) (pl : tpu_tile_placement) : option mosaic_kernel :=
  match map_option lower_hbm_arg_mos (tp_hbm_decls tp),
        lower_stmts_mos pl 0%Z (tp_body tp) with
  | Some args, Some (body', _) =>
      Some (mk_mosaic_kernel (tp_name tp) args body')
  | _, _ => None
  end.

(** ** 5. Minimal-TCB Verified Finalizers & Unified Artifact Compiler *)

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

Definition compile_tile_program_to_artifact
    (target : baseline_target) (pol : tile_numerical_policy)
    (tp : tile_program) (pl : tile_program_placement)
    : option compiled_tile_artifact :=
  match nki_target_gen target, pl with
  | Some gen, PlTrn trn_pl =>
      match lower_tile_program_to_nki gen tp trn_pl with
      | Some nk =>
          finalize_nki_artifact target pol
            (tp_discarded_bufs tp) (tp_arg_bufs tp) (tp_written_bufs tp) nk
      | None => None
      end
  | None, PlTpu tpu_pl =>
      match mosaic_target_gen target with
      | Some gen =>
          let mos_ratio_ok :=
            match pol with
            | TilePolicyBounded => true
            | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp)
            end in
          if mos_ratio_ok then
            match lower_tile_program_to_mosaic gen tp tpu_pl with
            | Some mk =>
                finalize_mosaic_artifact target pol
                  (tp_discarded_bufs tp) (tp_arg_bufs tp) (tp_written_bufs tp) mk
            | None => None
            end
          else None
      | None => None
      end
  | _, _ => None
  end.

Definition compile_bound_tile_slice
    (target : baseline_target) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (sym : string)
    (stages : list bound_pipeline_stage) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  match compile_slice_to_verified_tile_program arch pol sched sym stages live_after_slice with
  | None => None
  | Some (_, tp, pl, _) => compile_tile_program_to_artifact target pol tp pl
  end.

(** ** 6. Closed Soundness Theorems (Zero Axioms, Zero [Admitted]) *)

Local Lemma finalize_nki_artifact_sound :
  forall target pol disc args writes nk art,
    finalize_nki_artifact target pol disc args writes nk = Some art ->
    cta_backend art = "neuron-nki"%string /\
    cta_policy art = tile_numerical_policy_name pol /\
    cta_discarded_bufs art = disc /\
    emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes nk art H.
  unfold finalize_nki_artifact in H.
  destruct (nki_policy_okb pol (nk_body nk)); [|discriminate].
  destruct (emit_verified_nki_kernel target nk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  repeat split; try reflexivity.
  intros ->. reflexivity.
Qed.

Local Lemma finalize_mosaic_artifact_sound :
  forall target pol disc args writes mk art,
    finalize_mosaic_artifact target pol disc args writes mk = Some art ->
    cta_backend art = "mosaic-tpu"%string /\
    cta_policy art = tile_numerical_policy_name pol /\
    cta_discarded_bufs art = disc /\
    emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
    (pol = TilePolicyExact -> cta_premises art = []).
Proof.
  intros target pol disc args writes mk art H.
  unfold finalize_mosaic_artifact in H.
  destruct (mosaic_policy_okb pol (mk_body mk)); [|discriminate].
  destruct (emit_verified_mosaic_kernel target mk) as [[code man]|] eqn:Hemit; [|discriminate].
  injection H as <-. cbn.
  repeat split; try reflexivity.
  intros ->. reflexivity.
Qed.

Lemma compile_tile_program_to_artifact_policy_name :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
    cta_policy art = tile_numerical_policy_name pol.
Proof.
  intros target pol tp pl art H.
  unfold compile_tile_program_to_artifact in H.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in H as [_ [Hpol _]]. exact Hpol.
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in H as [_ [Hpol _]]. exact Hpol.
Qed.

Lemma compile_tile_program_to_artifact_discarded_bufs :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
    cta_discarded_bufs art = tp_discarded_bufs tp.
Proof.
  intros target pol tp pl art H.
  unfold compile_tile_program_to_artifact in H.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in H as [_ [_ [Hdisc _]]]. exact Hdisc.
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in H as [_ [_ [Hdisc _]]]. exact Hdisc.
Qed.

Lemma compile_tile_program_to_artifact_exact_no_premises :
  forall target tp pl art,
    compile_tile_program_to_artifact target TilePolicyExact tp pl = Some art ->
    cta_premises art = [].
Proof.
  intros target tp pl art H.
  unfold compile_tile_program_to_artifact in H.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in H as [_ [_ [_ [_ Hex]]]]. exact (Hex eq_refl).
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (forallb tile_stmt_mos_exact_okb (tp_body tp)); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in H as [_ [_ [_ [_ Hex]]]]. exact (Hex eq_refl).
Qed.

Lemma compile_tile_program_to_artifact_nki_lifecycle_sound :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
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
  intros target pol tp pl art Hc Hbe.
  unfold compile_tile_program_to_artifact in Hc.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen, pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki gen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in Hc as [_ [_ [_ [Hemit _]]]].
    destruct (emit_verified_nki_lifecycle_sound _ _ _ _ Hemit) as [gen1 [st' [Hgen1 [Hrun [Hinv Hempty]]]]].
    destruct (emit_verified_nki_ports_legal _ _ _ _ Hemit) as [gen2 [Hgen2 Hports]].
    rewrite Hgen in Hgen1, Hgen2. injection Hgen1 as <-. injection Hgen2 as <-.
    exists nk, gen, st'.
    split; [exact Hemit | split; [reflexivity | split; [exact Hports | split; [exact Hrun | split; [exact Hinv | exact Hempty]]]]].
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic mgen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in Hc as [Hmb _].
    rewrite Hmb in Hbe. discriminate.
Qed.

Lemma compile_tile_program_to_artifact_mosaic_dma_sound :
  forall target pol tp pl art,
    compile_tile_program_to_artifact target pol tp pl = Some art ->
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
  intros target pol tp pl art Hc Hbe.
  unfold compile_tile_program_to_artifact in Hc.
  destruct (nki_target_gen target) as [ngen|], pl as [tpl|mpl]; try discriminate.
  - destruct (lower_tile_program_to_nki ngen tp tpl) as [nk|]; [|discriminate].
    apply finalize_nki_artifact_sound in Hc as [Hnb _].
    rewrite Hnb in Hbe. discriminate.
  - destruct (mosaic_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
    destruct (match pol with TilePolicyBounded => true | TilePolicyExact => forallb tile_stmt_mos_exact_okb (tp_body tp) end); [|discriminate].
    destruct (lower_tile_program_to_mosaic gen tp mpl) as [mk|]; [|discriminate].
    apply finalize_mosaic_artifact_sound in Hc as [_ [_ [_ [Hemit _]]]].
    destruct (emit_verified_mosaic_dma_sound _ _ _ _ Hemit) as [gen1 [st' [Hgen1 [Hrun [Hinv Hidle]]]]].
    pose proof Hemit as Hemit'.
    unfold emit_verified_mosaic_kernel in Hemit'.
    rewrite Hgen in Hemit', Hgen1. injection Hgen1 as <-.
    destruct (mosaic_kernel_validb gen mk) eqn:Hv; [|discriminate].
    apply mosaic_kernel_validb_parts in Hv as [Hgeom _].
    exists mk, gen, st'.
    split; [exact Hemit | split; [reflexivity | split; [exact Hgeom | split; [exact Hrun | split; [exact Hinv | exact Hidle]]]]].
Qed.

Theorem compile_bound_tile_slice_rejects_cuda :
  forall dev pol sched sym stages live,
    compile_bound_tile_slice (a100_default_target dev) pol sched sym stages live = None /\
    compile_bound_tile_slice (h100_default_target dev) pol sched sym stages live = None.
Proof.
  intros dev pol sched sym stages live.
  pose proof (compile_slice_to_verified_tile_program_rejects_cuda pol sched sym stages live)
    as [Ha Hh].
  unfold compile_bound_tile_slice.
  split.
  - change (selection_architecture (selected_identity (a100_default_target dev))) with "sm_80"%string.
    rewrite Ha. reflexivity.
  - change (selection_architecture (selected_identity (h100_default_target dev))) with "sm_90a"%string.
    rewrite Hh. reflexivity.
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
  destruct (compile_slice_to_verified_tile_program _ pol sched sym stages live)
    as [[[[plan tp] pl] disc]|]; [|discriminate].
  eapply compile_tile_program_to_artifact_nki_lifecycle_sound; eassumption.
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
  destruct (compile_slice_to_verified_tile_program _ pol sched sym stages live)
    as [[[[plan tp] pl] disc]|]; [|discriminate].
  eapply compile_tile_program_to_artifact_mosaic_dma_sound; eassumption.
Qed.

Theorem compile_bound_tile_slice_exact_no_premises :
  forall target sched sym stages live art,
    compile_bound_tile_slice target TilePolicyExact sched sym stages live = Some art ->
    cta_premises art = [].
Proof.
  intros target sched sym stages live art Hc.
  unfold compile_bound_tile_slice in Hc.
  destruct (compile_slice_to_verified_tile_program _ TilePolicyExact sched sym stages live)
    as [[[[plan tp] pl] disc]|]; [|discriminate].
  eapply compile_tile_program_to_artifact_exact_no_premises; exact Hc.
Qed.
