(** * Minimal-TCB Atomic NKI Beta 2 AST Printer & Path-Sound Lifecycle Verifier (Layer 2 — Kcert.Emit)

    Single-source-of-truth trusted serializer for AWS Trainium1 ([trn1@v0] / [nc_v2])
    and Trainium2 ([trn2@v0] / [nc_v3]) NKI Beta 2 kernels:
    - Closed typed statement AST ([nki_stmt]) with ZERO raw-string escape
      constructors and ZERO workload-specific identifiers.
    - Every identifier is checked by [nki_valid_identb] (ASCII identifier rules
      AND rejection of all 35 Python 3 keywords via [nki_is_py_keywordb]).
    - Structured path-sound lifecycle checker ([nki_lifecycle_run_stmts] /
      [nki_lifecycle_checkb]) over [NsIfGuard] branch joins and [NsFor]
      iteration-0 / iteration-next invariants (with zero-trip safety), plus
      asymmetric engine-port legality checking ([nki_stmts_ports_legalb])
      directly over the emitted [list nki_stmt].
    - Deterministic JSON manifest ([render_nki_manifest_json], schema
      [kcert.nki-lifecycle-manifest/v1]) for independent Python AST translation
      validation in [runtime/backend/neuron_nki.py].

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith
  Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory Trn2ExtensionsTheory.
From Kcert.Analyses.tile Require Import AtomicTileSemantics TileProgramAlloc.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Closed Typed NKI Beta 2 Primitives & Statement AST *)

Inductive nki_dtype : Type :=
| NkiF32
| NkiBF16
| NkiF8E4M3.

Inductive nki_alu_op : Type :=
| NkiAdd
| NkiSub
| NkiMul
| NkiMax
| NkiMin.

Inductive nki_act_op : Type :=
| NkiActExp
| NkiActTanh
| NkiActSilu
| NkiActRsqrt
| NkiActSqrt
| NkiActSquare
| NkiActReciprocal
| NkiActCopy.

Inductive nki_cmp_op : Type :=
| NcmpLt
| NcmpLe
| NcmpEq
| NcmpNe
| NcmpGt
| NcmpGe.

Inductive nki_index_expr : Type :=
| NixConst (z : Z)
| NixVar (v : string)
| NixAdd (a b : nki_index_expr)
| NixSub (a b : nki_index_expr)
| NixMul (a b : nki_index_expr)
| NixFloorDiv (a b : nki_index_expr)
| NixMin (a b : nki_index_expr)
| NixProgramId (axis : nat).

Inductive nki_dim_slice : Type :=
| NdsIndex (e : nki_index_expr)
| NdsRange (lo hi : nki_index_expr).

Record nki_tensor_ref : Type := mk_nki_tensor_ref {
  ntr_var : string;
  ntr_slices : list nki_dim_slice
}.

Definition nki_var_ref (v : string) : nki_tensor_ref :=
  {| ntr_var := v; ntr_slices := [] |}.

Inductive nki_scalar_val : Type :=
| NsvInt (z : Z)
| NsvSci (mantissa exp10 : Z)
| NsvRatio (num den : Z)
| NsvTensor (ref : nki_tensor_ref).

Inductive nki_cond : Type :=
| NcondCmp (op : nki_cmp_op) (lhs rhs : nki_index_expr)
| NcondAnd (a b : nki_cond)
| NcondOr (a b : nki_cond).

Inductive nki_stmt : Type :=
| NsSbufAlloc (buf_id : nat) (var : string) (rect : trn_sbuf_rect) (dt : nki_dtype) (zeroed : bool)
| NsSbufAllocNd (buf_id : nat) (var : string) (rect : trn_sbuf_rect) (f_dims : list nat) (dt : nki_dtype) (zeroed : bool)
| NsSbufZero (buf_id : nat) (var : string)
| NsMemset (dst : nki_tensor_ref) (val : nki_scalar_val)
| NsSbufFree (buf_id : nat)
| NsPsumAlloc (bank : Z) (var : string) (p_len f_elems : nat)
| NsHbmAlloc (var : string) (shape : list nki_index_expr) (dt : nki_dtype) (shared : bool)
| NsLetIndex (var : string) (expr : nki_index_expr)
| NsDmaLoad (sbuf_dst hbm_src : nki_tensor_ref)
| NsDmaStore (hbm_dst sbuf_src : nki_tensor_ref)
| NsMatmul (bank : Z) (psum_var : string) (stat_ref mov_ref : nki_tensor_ref) (accumulate double_row : bool)
| NsMatmulLoopStep (bank : Z) (ki_var psum_var : string) (stat_ref mov_ref : nki_tensor_ref) (double_row : bool)
| NsTranspose (tmp_bank : Z) (psum_tmp : string) (sbuf_dst sbuf_src : nki_tensor_ref) (use_tensor_engine : bool)
| NsPsumDrain (bank : Z) (sbuf_dst : nki_tensor_ref) (psum_src : string) (use_scalar_engine : bool)
| NsPsumDrainScaled (bank : Z) (sbuf_dst : nki_tensor_ref) (psum_src : string) (scale : nki_scalar_val)
| NsSbufCopy (dst src : nki_tensor_ref)
| NsTensorBinary (dst src1 src2 : nki_tensor_ref) (op : nki_alu_op)
| NsTensorScalar (dst src : nki_tensor_ref) (op0 : nki_alu_op) (c0 : nki_scalar_val)
    (op1_opt : option (nki_alu_op * nki_scalar_val)) (use_scalar_engine : bool)
| NsTensorReduce (dst src : nki_tensor_ref) (op : nki_alu_op)
| NsActivation (dst src : nki_tensor_ref) (op : nki_act_op) (scale_opt : option nki_scalar_val)
| NsActivationReduce (dst src : nki_tensor_ref) (op : nki_act_op)
    (bias_opt : option nki_tensor_ref) (red_op : nki_alu_op) (red_dst : nki_tensor_ref)
| NsReciprocal (dst src : nki_tensor_ref) (use_vector_engine : bool)
| NsStreamShuffleBcastRow (dst_var src_var : string) (f_elems : nat)
| NsTensorScan (dst data0 data1 init : nki_tensor_ref) (op0 op1 : nki_alu_op)
| NsAffineSelectCausal (dst src : nki_tensor_ref) (kv_w : nat)
    (offset_expr : nki_index_expr) (on_false : nki_scalar_val)
| NsCoreBarrier (data_var : option string)
| NsFor (iv : string) (trip_expr : nki_index_expr) (body : list nki_stmt)
| NsIfGuard (cond : nki_cond) (then_b else_b : list nki_stmt).

Record nki_kernel : Type := mk_nki_kernel {
  nk_name : string;
  nk_params : list string;
  nk_return_vars : list string;
  nk_sbuf_ssa_unpin : bool;
  nk_lnc_cores : Z;
  nk_body : list nki_stmt
}.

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

(** ** 2. Strict Identifier (Incl. 35 Python 3 Keywords), Shape, Architecture & Port Validators *)

Definition nki_py_keywords : list string :=
  [ "False"; "None"; "True"; "and"; "as"; "assert"; "async"; "await";
    "break"; "class"; "continue"; "def"; "del"; "elif"; "else"; "except";
    "finally"; "for"; "from"; "global"; "if"; "import"; "in"; "is";
    "lambda"; "nonlocal"; "not"; "or"; "pass"; "raise"; "return"; "try";
    "while"; "with"; "yield" ].

Definition nki_is_py_keywordb (s : string) : bool :=
  existsb (String.eqb s) nki_py_keywords.

Definition nki_ident_startb (c : ascii) : bool :=
  let n := nat_of_ascii c in
  ((65 <=? n) && (n <=? 90))%nat || ((97 <=? n) && (n <=? 122))%nat || (n =? 95)%nat.

Definition nki_ident_contb (c : ascii) : bool :=
  let n := nat_of_ascii c in
  nki_ident_startb c || ((48 <=? n) && (n <=? 57))%nat.

Fixpoint nki_ident_tailb (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => nki_ident_contb c && nki_ident_tailb rest
  end.

Definition nki_valid_identb (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c rest =>
      nki_ident_startb c && nki_ident_tailb rest && negb (nki_is_py_keywordb s)
  end.

Lemma nki_valid_identb_rejects_py_keyword : forall s,
  nki_is_py_keywordb s = true ->
  nki_valid_identb s = false.
Proof.
  intros [|c rest] Hkw; cbn in *; [reflexivity|].
  rewrite Hkw. rewrite Bool.andb_false_r. reflexivity.
Qed.

Definition nki_dtype_bytes (dt : nki_dtype) : Z :=
  match dt with
  | NkiF32 => 4%Z
  | NkiBF16 => 2%Z
  | NkiF8E4M3 => 1%Z
  end.

Definition nki_target_gen (target : baseline_target) : option trn_nc_gen :=
  let arch := selection_architecture (selected_identity target) in
  if String.eqb arch "nc_v2" then Some TrnNCv2
  else if String.eqb arch "nc_v3" then Some TrnNCv3
  else None.

Definition nki_target_sbuf_bytes (gen : trn_nc_gen) : Z :=
  match gen with
  | TrnNCv2 => trn1_sbuf_partition_bytes
  | TrnNCv3 => trn2_sbuf_partition_bytes
  end.

Definition nki_nc_arch_name (gen : trn_nc_gen) : string :=
  match gen with
  | TrnNCv2 => "nc_v2"
  | TrnNCv3 => "nc_v3"
  end.

Fixpoint nki_index_expr_validb (e : nki_index_expr) : bool :=
  match e with
  | NixConst _ => true
  | NixVar v => nki_valid_identb v
  | NixAdd a b | NixSub a b | NixMul a b | NixFloorDiv a b | NixMin a b =>
      nki_index_expr_validb a && nki_index_expr_validb b
  | NixProgramId axis => Nat.eqb axis 0
  end.

Definition nki_dim_slice_validb (s : nki_dim_slice) : bool :=
  match s with
  | NdsIndex e => nki_index_expr_validb e
  | NdsRange lo hi => nki_index_expr_validb lo && nki_index_expr_validb hi
  end.

Definition nki_tensor_ref_validb (r : nki_tensor_ref) : bool :=
  nki_valid_identb (ntr_var r) && forallb nki_dim_slice_validb (ntr_slices r).

Definition nki_scalar_val_validb (sv : nki_scalar_val) : bool :=
  match sv with
  | NsvInt _ | NsvSci _ _ => true
  | NsvRatio _ den => negb (Z.eqb den 0%Z)
  | NsvTensor r => nki_tensor_ref_validb r
  end.

Fixpoint nki_cond_validb (c : nki_cond) : bool :=
  match c with
  | NcondCmp _ l r => nki_index_expr_validb l && nki_index_expr_validb r
  | NcondAnd a b | NcondOr a b => nki_cond_validb a && nki_cond_validb b
  end.

Fixpoint nat_list_prod (ds : list nat) : nat :=
  match ds with
  | [] => 1%nat
  | d :: rest => (d * nat_list_prod rest)%nat
  end.

Definition nki_gen_is_v3b (gen : trn_nc_gen) : bool :=
  match gen with
  | TrnNCv3 => true
  | TrnNCv2 => false
  end.

(** Direct asymmetric engine-port legality & generation-feature gate on [nki_stmt]. *)
Fixpoint nki_stmt_ports_legalb (gen : trn_nc_gen) (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: rest => nki_stmt_ports_legalb gen s && go rest
    end in
  match st with
  | NsSbufAlloc _ _ _ _ false | NsSbufAllocNd _ _ _ _ _ false | NsSbufFree _
  | NsPsumAlloc _ _ _ _ | NsHbmAlloc _ _ _ _ | NsLetIndex _ _ => true
  | NsSbufAlloc _ _ _ _ true | NsSbufAllocNd _ _ _ _ _ true | NsSbufZero _ _ | NsMemset _ _ =>
      trn_port_legalb gen TrnVector TrnOpMemset
  | NsDmaLoad _ _ => trn_port_legalb gen TrnDma TrnOpDmaLoad
  | NsDmaStore _ _ => trn_port_legalb gen TrnDma TrnOpDmaStore
  | NsMatmul _ _ _ _ _ dr | NsMatmulLoopStep _ _ _ _ _ dr =>
      trn_port_legalb gen TrnTensor TrnOpMatmul && (negb dr || nki_gen_is_v3b gen)
  | NsTranspose _ _ _ _ use_te =>
      trn_port_legalb gen (if use_te then TrnTensor else TrnVector)
        (TrnOpTranspose (negb use_te)) &&
      trn_port_legalb gen TrnVector TrnOpTensorCopy
  | NsPsumDrain _ _ _ false => trn_port_legalb gen TrnVector TrnOpTensorCopy
  | NsPsumDrain _ _ _ true => trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf)
  | NsPsumDrainScaled _ _ _ _ => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)
  | NsSbufCopy _ _ => trn_port_legalb gen TrnVector TrnOpTensorCopy
  | NsTensorBinary _ _ _ _ => trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | NsTensorScalar _ _ _ _ _ use_se =>
      trn_port_legalb gen (if use_se then TrnScalar else TrnVector)
        (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | NsTensorReduce _ _ _ => trn_port_legalb gen TrnVector (TrnOpTensorReduce TrnSbuf TrnSbuf)
  | NsActivation _ _ _ _ => trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
  | NsActivationReduce _ _ _ _ _ _ => trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
  | NsReciprocal _ _ true => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | NsReciprocal _ _ false => trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
  | NsStreamShuffleBcastRow _ _ _ => trn_port_legalb gen TrnVector TrnOpTensorCopy
  | NsTensorScan _ _ _ _ _ _ => trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | NsAffineSelectCausal _ _ _ _ _ => trn_port_legalb gen TrnGpSimd (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | NsCoreBarrier _ => nki_gen_is_v3b gen
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb && go eb
  end.

Fixpoint nki_stmts_ports_legalb (gen : trn_nc_gen) (stmts : list nki_stmt) : bool :=
  match stmts with
  | [] => true
  | s :: rest => nki_stmt_ports_legalb gen s && nki_stmts_ports_legalb gen rest
  end.

Fixpoint nki_stmt_syntax_validb (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: rest => nki_stmt_syntax_validb s && go rest
    end in
  match st with
  | NsSbufAlloc _ v r dt _ =>
      nki_valid_identb v &&
      (Z.modulo (sbuf_f_byte_len r) (nki_dtype_bytes dt) =? 0)%Z &&
      (0 <? Z.div (sbuf_f_byte_len r) (nki_dtype_bytes dt))%Z
  | NsSbufAllocNd _ v r fdims dt _ =>
      nki_valid_identb v && negb (Nat.eqb (length fdims) 0) &&
      forallb (Nat.ltb 0) fdims &&
      (Z.of_nat (nat_list_prod fdims) * nki_dtype_bytes dt =? sbuf_f_byte_len r)%Z
  | NsSbufZero _ v => nki_valid_identb v
  | NsMemset dst val =>
      nki_tensor_ref_validb dst &&
      match val with
      | NsvTensor _ => false
      | _ => nki_scalar_val_validb val
      end
  | NsSbufFree _ => true
  | NsPsumAlloc b v p_len f_elems =>
      nki_valid_identb v && trn_psum_bank_validb b &&
      (0 <? Z.of_nat p_len)%Z && (Z.of_nat p_len <=? trn_sbuf_partitions)%Z &&
      (0 <? Z.of_nat f_elems)%Z && (Z.of_nat f_elems <=? trn_psum_bank_fp32_elems)%Z
  | NsHbmAlloc v sh _ _ =>
      nki_valid_identb v && negb (Nat.eqb (length sh) 0) && forallb nki_index_expr_validb sh
  | NsLetIndex v e => nki_valid_identb v && nki_index_expr_validb e
  | NsDmaLoad d s | NsDmaStore d s | NsSbufCopy d s | NsTensorReduce d s _ | NsReciprocal d s _ =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s
  | NsMatmul _ p s m _ _ =>
      nki_valid_identb p && nki_tensor_ref_validb s && nki_tensor_ref_validb m
  | NsMatmulLoopStep _ ki p s m _ =>
      nki_valid_identb ki && nki_valid_identb p && nki_tensor_ref_validb s && nki_tensor_ref_validb m
  | NsTranspose _ pt dst src _ =>
      nki_valid_identb pt && nki_tensor_ref_validb dst && nki_tensor_ref_validb src
  | NsPsumDrain _ dst src _ => nki_tensor_ref_validb dst && nki_valid_identb src
  | NsPsumDrainScaled _ dst src sc =>
      nki_tensor_ref_validb dst && nki_valid_identb src && nki_scalar_val_validb sc
  | NsTensorBinary d s1 s2 _ =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s1 && nki_tensor_ref_validb s2
  | NsTensorScalar d s _ c0 op1 _ =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s && nki_scalar_val_validb c0 &&
      match op1 with Some (_, c1) => nki_scalar_val_validb c1 | None => true end
  | NsActivation d s _ sc =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s &&
      match sc with Some sv => nki_scalar_val_validb sv | None => true end
  | NsActivationReduce d s _ bo _ rd =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s && nki_tensor_ref_validb rd &&
      match bo with Some br => nki_tensor_ref_validb br | None => true end
  | NsStreamShuffleBcastRow d s fe => nki_valid_identb d && nki_valid_identb s && Nat.ltb 0 fe
  | NsTensorScan d d0 d1 init _ _ =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb d0 &&
      nki_tensor_ref_validb d1 && nki_tensor_ref_validb init
  | NsAffineSelectCausal d s kvw off fv =>
      nki_tensor_ref_validb d && nki_tensor_ref_validb s &&
      Nat.ltb 0 kvw && nki_index_expr_validb off && nki_scalar_val_validb fv
  | NsCoreBarrier dv => match dv with Some v => nki_valid_identb v | None => true end
  | NsFor iv trip body =>
      nki_valid_identb iv && nki_index_expr_validb trip && negb (Nat.eqb (length body) 0) && go body
  | NsIfGuard c tb eb =>
      nki_cond_validb c && negb (Nat.eqb (length tb) 0) && go tb && go eb
  end.

(** ** 3. Minimal-TCB Atomic Python NKI Beta 2 Serializer *)

Definition render_nki_dtype (dt : nki_dtype) : string :=
  match dt with NkiF32 => "nl.float32" | NkiBF16 => "nl.bfloat16" | NkiF8E4M3 => "nl.float8_e4m3fn" end.

Definition render_nki_alu (op : nki_alu_op) : string :=
  match op with
  | NkiAdd => "nl.add" | NkiSub => "nl.subtract" | NkiMul => "nl.multiply"
  | NkiMax => "nl.maximum" | NkiMin => "nl.minimum"
  end.

Definition render_nki_act (op : nki_act_op) : string :=
  match op with
  | NkiActExp => "nl.exp" | NkiActTanh => "nl.tanh" | NkiActSilu => "nl.silu"
  | NkiActRsqrt => "nl.rsqrt" | NkiActSqrt => "nl.sqrt" | NkiActSquare => "nl.square"
  | NkiActReciprocal => "nl.reciprocal" | NkiActCopy => "nl.copy"
  end.

Definition render_nki_cmp (op : nki_cmp_op) : string :=
  match op with
  | NcmpLt => " < " | NcmpLe => " <= " | NcmpEq => " == "
  | NcmpNe => " != " | NcmpGt => " > " | NcmpGe => " >= "
  end.

Fixpoint render_nki_index_expr (e : nki_index_expr) : string :=
  match e with
  | NixConst z => normalized_decimal z
  | NixVar v => v
  | NixAdd a b => "(" ++ render_nki_index_expr a ++ " + " ++ render_nki_index_expr b ++ ")"
  | NixSub a b => "(" ++ render_nki_index_expr a ++ " - " ++ render_nki_index_expr b ++ ")"
  | NixMul a b => "(" ++ render_nki_index_expr a ++ " * " ++ render_nki_index_expr b ++ ")"
  | NixFloorDiv a b => "(" ++ render_nki_index_expr a ++ " // " ++ render_nki_index_expr b ++ ")"
  | NixMin a b => "min(" ++ render_nki_index_expr a ++ ", " ++ render_nki_index_expr b ++ ")"
  | NixProgramId axis => "nl.program_id(" ++ normalized_natural axis ++ ")"
  end.

Definition render_nki_dim_slice (s : nki_dim_slice) : string :=
  match s with
  | NdsIndex e => render_nki_index_expr e
  | NdsRange lo hi => render_nki_index_expr lo ++ ":" ++ render_nki_index_expr hi
  end.

Definition render_nki_tensor_ref (r : nki_tensor_ref) : string :=
  match ntr_slices r with
  | [] => ntr_var r
  | sl => ntr_var r ++ "[" ++ normalized_join ", " (map render_nki_dim_slice sl) ++ "]"
  end.

Definition render_nki_scalar_val (sv : nki_scalar_val) : string :=
  match sv with
  | NsvInt z => normalized_decimal z
  | NsvSci m e => normalized_decimal m ++ "e" ++ normalized_decimal e
  | NsvRatio n d => "(" ++ normalized_decimal n ++ " / " ++ normalized_decimal d ++ ")"
  | NsvTensor r => render_nki_tensor_ref r
  end.

Fixpoint render_nki_cond (c : nki_cond) : string :=
  match c with
  | NcondCmp op l r => render_nki_index_expr l ++ render_nki_cmp op ++ render_nki_index_expr r
  | NcondAnd a b => "(" ++ render_nki_cond a ++ " and " ++ render_nki_cond b ++ ")"
  | NcondOr a b => "(" ++ render_nki_cond a ++ " or " ++ render_nki_cond b ++ ")"
  end.

Definition render_nki_tuple (xs : list string) : string :=
  match xs with
  | [x] => "(" ++ x ++ ",)"
  | _ => "(" ++ normalized_join ", " xs ++ ")"
  end.

Definition render_nki_bool (b : bool) : string := if b then "True" else "False".

Definition render_nki_matmul_call (p : string) (s m : nki_tensor_ref) (acc dr : bool) : string :=
  let pm := if dr then ", perf_mode=nisa.matmul_perf_mode.double_row" else "" in
  "nisa.nc_matmul(" ++ p ++ ", " ++ render_nki_tensor_ref s ++ ", " ++ render_nki_tensor_ref m ++
  ", accumulate=" ++ render_nki_bool acc ++ pm ++ ")".

Definition render_nki_sbuf_alloc_line (unpin : bool) (ind var : string)
    (shape_strs : list string) (r : trn_sbuf_rect) (dt : nki_dtype) (zeroed : bool) : string :=
  let addr :=
    if unpin then ""
    else ", address=(" ++ normalized_decimal (sbuf_p_start r) ++ ", " ++
         normalized_decimal (sbuf_f_byte_start r) ++ ")" in
  let alloc_line :=
    ind ++ var ++ " = nl.ndarray(" ++ render_nki_tuple shape_strs ++
    ", dtype=" ++ render_nki_dtype dt ++ ", buffer=nl.sbuf" ++ addr ++ ")" ++ normalized_newline in
  if zeroed then alloc_line ++ ind ++ "nisa.memset(" ++ var ++ ", value=0.0)" ++ normalized_newline
  else alloc_line.

Fixpoint render_nki_stmt_ind (unpin : bool) (ind : string) (st : nki_stmt) {struct st} : string :=
  let fix go (i : string) (xs : list nki_stmt) {struct xs} : string :=
    match xs with [] => "" | s :: rest => render_nki_stmt_ind unpin i s ++ go i rest end in
  let ind2 := ind ++ "    " in
  let nl_s := normalized_newline in
  match st with
  | NsSbufAlloc _ var r dt zeroed =>
      let f_elems := Z.div (sbuf_f_byte_len r) (nki_dtype_bytes dt) in
      render_nki_sbuf_alloc_line unpin ind var
        [normalized_decimal (sbuf_p_len r); normalized_decimal f_elems] r dt zeroed
  | NsSbufAllocNd _ var r fdims dt zeroed =>
      render_nki_sbuf_alloc_line unpin ind var
        (normalized_decimal (sbuf_p_len r) :: map normalized_natural fdims) r dt zeroed
  | NsSbufZero _ var => ind ++ "nisa.memset(" ++ var ++ ", value=0.0)" ++ nl_s
  | NsMemset dst val =>
      ind ++ "nisa.memset(" ++ render_nki_tensor_ref dst ++ ", value=" ++
      render_nki_scalar_val val ++ ")" ++ nl_s
  | NsSbufFree _ => ""
  | NsPsumAlloc b var p_len f_elems =>
      let addr :=
        if unpin then ""
        else ", address=(0, " ++ normalized_decimal (b * trn_psum_bank_bytes)%Z ++ ")" in
      ind ++ var ++ " = nl.ndarray((" ++ normalized_natural p_len ++ ", " ++
      normalized_natural f_elems ++ "), dtype=nl.float32, buffer=nl.psum" ++ addr ++ ")" ++ nl_s
  | NsHbmAlloc var sh dt shared =>
      let buf := if shared then "nl.shared_hbm" else "nl.hbm" in
      ind ++ var ++ " = nl.ndarray(" ++ render_nki_tuple (map render_nki_index_expr sh) ++
      ", dtype=" ++ render_nki_dtype dt ++ ", buffer=" ++ buf ++ ")" ++ nl_s
  | NsLetIndex var e => ind ++ var ++ " = " ++ render_nki_index_expr e ++ nl_s
  | NsDmaLoad dst src =>
      ind ++ "nisa.dma_copy(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref src ++ ")" ++ nl_s
  | NsDmaStore dst src =>
      ind ++ "nisa.dma_copy(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref src ++ ")" ++ nl_s
  | NsMatmul _ p s m acc dr => ind ++ render_nki_matmul_call p s m acc dr ++ nl_s
  | NsMatmulLoopStep _ ki p s m dr =>
      ind ++ "if " ++ ki ++ " == 0:" ++ nl_s ++
      ind2 ++ render_nki_matmul_call p s m false dr ++ nl_s ++
      ind ++ "else:" ++ nl_s ++
      ind2 ++ render_nki_matmul_call p s m true dr ++ nl_s
  | NsTranspose _ pt dst src use_te =>
      let eng := if use_te then "nisa.engine.tensor" else "nisa.engine.vector" in
      let note := if use_te then "  # non-bit-exact" else "" in
      ind ++ "nisa.nc_transpose(dst=" ++ pt ++ ", data=" ++ render_nki_tensor_ref src ++ ", engine=" ++ eng ++ ")" ++ note ++ nl_s ++
      ind ++ "nisa.tensor_copy(dst=" ++ render_nki_tensor_ref dst ++ ", src=" ++ pt ++ ", engine=nisa.engine.vector)" ++ nl_s
  | NsPsumDrain _ dst src false =>
      ind ++ "nisa.tensor_copy(" ++ render_nki_tensor_ref dst ++ ", " ++ src ++ ", engine=nisa.engine.vector)" ++ nl_s
  | NsPsumDrain _ dst src true =>
      ind ++ "nisa.activation(" ++ render_nki_tensor_ref dst ++ ", op=nl.copy, data=" ++ src ++ ", scale=1.0, engine=nisa.engine.scalar)" ++ nl_s
  | NsPsumDrainScaled _ dst src sc =>
      ind ++ "nisa.tensor_scalar(" ++ render_nki_tensor_ref dst ++ ", " ++ src ++
      ", op0=nl.multiply, operand0=" ++ render_nki_scalar_val sc ++
      ", engine=nisa.engine.vector)" ++ nl_s
  | NsSbufCopy dst src =>
      ind ++ "nisa.tensor_copy(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref src ++
      ", engine=nisa.engine.vector)" ++ nl_s
  | NsTensorBinary dst s1 s2 op =>
      ind ++ "nisa.tensor_tensor(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref s1 ++
      ", " ++ render_nki_tensor_ref s2 ++ ", op=" ++ render_nki_alu op ++ ")" ++ nl_s
  | NsTensorScalar dst src op0 c0 op1_opt use_se =>
      let eng := if use_se then "nisa.engine.scalar" else "nisa.engine.vector" in
      let tail1 := match op1_opt with
        | Some (op1, c1) => ", op1=" ++ render_nki_alu op1 ++ ", operand1=" ++ render_nki_scalar_val c1
        | None => "" end in
      ind ++ "nisa.tensor_scalar(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref src ++
      ", op0=" ++ render_nki_alu op0 ++ ", operand0=" ++ render_nki_scalar_val c0 ++
      tail1 ++ ", engine=" ++ eng ++ ")" ++ nl_s
  | NsTensorReduce dst src op =>
      ind ++ "nisa.tensor_reduce(" ++ render_nki_tensor_ref dst ++ ", op=" ++ render_nki_alu op ++
      ", data=" ++ render_nki_tensor_ref src ++ ", axis=1, keepdims=True)" ++ nl_s
  | NsActivation dst src op sc_opt =>
      let sc := match sc_opt with Some sv => ", scale=" ++ render_nki_scalar_val sv | None => "" end in
      ind ++ "nisa.activation(" ++ render_nki_tensor_ref dst ++ ", op=" ++ render_nki_act op ++
      ", data=" ++ render_nki_tensor_ref src ++ sc ++ ", engine=nisa.engine.scalar)" ++ nl_s
  | NsActivationReduce dst src op bo red_op red_dst =>
      let bs := match bo with Some br => ", bias=" ++ render_nki_tensor_ref br | None => "" end in
      ind ++ "nisa.activation_reduce(dst=" ++ render_nki_tensor_ref dst ++
      ", op=" ++ render_nki_act op ++ ", data=" ++ render_nki_tensor_ref src ++ bs ++
      ", reduce_op=" ++ render_nki_alu red_op ++
      ", reduce_res=" ++ render_nki_tensor_ref red_dst ++ ")" ++ nl_s
  | NsReciprocal dst src true =>
      ind ++ "nisa.reciprocal(" ++ render_nki_tensor_ref dst ++ ", " ++ render_nki_tensor_ref src ++ ")" ++ nl_s
  | NsReciprocal dst src false =>
      ind ++ "nisa.activation(" ++ render_nki_tensor_ref dst ++ ", op=nl.reciprocal, data=" ++
      render_nki_tensor_ref src ++ ", engine=nisa.engine.scalar)" ++ nl_s
  | NsStreamShuffleBcastRow dst src fe =>
      let fs := normalized_natural fe in
      let q (lo hi : string) :=
        ind ++ "nisa.nc_stream_shuffle(dst=" ++ dst ++ "[" ++ lo ++ ":" ++ hi ++ ", 0:" ++ fs ++
        "], src=" ++ src ++ ", shuffle_mask=[0] * 32)" ++ nl_s in
      q "0" "32" ++ q "32" "64" ++ q "64" "96" ++ q "96" "128"
  | NsTensorScan dst d0 d1 init op0 op1 =>
      ind ++ "nisa.tensor_tensor_scan(dst=" ++ render_nki_tensor_ref dst ++
      ", data0=" ++ render_nki_tensor_ref d0 ++ ", data1=" ++ render_nki_tensor_ref d1 ++
      ", initial=" ++ render_nki_tensor_ref init ++
      ", op0=" ++ render_nki_alu op0 ++ ", op1=" ++ render_nki_alu op1 ++ ")" ++ nl_s
  | NsAffineSelectCausal dst src kvw off fv =>
      ind ++ "nisa.affine_select(" ++ render_nki_tensor_ref dst ++
      ", pattern=[[-1, " ++ normalized_natural kvw ++ "]], channel_multiplier=1" ++
      ", on_true_tile=" ++ render_nki_tensor_ref src ++
      ", on_false_value=" ++ render_nki_scalar_val fv ++
      ", cmp_op=nl.greater_equal, offset=" ++ render_nki_index_expr off ++ ")" ++ nl_s
  | NsCoreBarrier dv =>
      let darg := match dv with Some v => "data=" ++ v ++ ", " | None => "" end in
      ind ++ "nisa.core_barrier(" ++ darg ++ "cores=(0, 1))" ++ nl_s
  | NsFor iv trip body =>
      ind ++ "for " ++ iv ++ " in nl.affine_range(" ++ render_nki_index_expr trip ++ "):" ++ nl_s ++
      go ind2 body
  | NsIfGuard c tb eb =>
      ind ++ "if " ++ render_nki_cond c ++ ":" ++ nl_s ++ go ind2 tb ++
      match eb with
      | [] => ""
      | _ => ind ++ "else:" ++ nl_s ++ go ind2 eb
      end
  end.

Fixpoint render_nki_stmts (unpin : bool) (ind : string) (stmts : list nki_stmt) : string :=
  match stmts with
  | [] => ""
  | s :: rest => render_nki_stmt_ind unpin ind s ++ render_nki_stmts unpin ind rest
  end.

Definition render_nki_kernel (k : nki_kernel) : string :=
  let nl_s := normalized_newline in
  "import nki" ++ nl_s ++
  "import nki.language as nl" ++ nl_s ++
  "import nki.isa as nisa" ++ nl_s ++ nl_s ++
  "@nki.jit" ++ nl_s ++
  "def " ++ nk_name k ++ "(" ++ normalized_join ", " (nk_params k) ++ "):" ++ nl_s ++
  render_nki_stmts (nk_sbuf_ssa_unpin k) "    " (nk_body k) ++
  "    return " ++ normalized_join ", " (nk_return_vars k) ++ nl_s.

(** ** 4. Structured Path-Sound Lifecycle Checker Over Emitted [list nki_stmt] (Fix H2) *)

Fixpoint nix_eval_const (e : nki_index_expr) : option Z :=
  match e with
  | NixConst z => Some z
  | NixVar _ | NixProgramId _ => None
  | NixAdd a b =>
      match nix_eval_const a, nix_eval_const b with
      | Some x, Some y => Some (x + y)%Z
      | _, _ => None
      end
  | NixSub a b =>
      match nix_eval_const a, nix_eval_const b with
      | Some x, Some y => Some (x - y)%Z
      | _, _ => None
      end
  | NixMul a b =>
      match nix_eval_const a, nix_eval_const b with
      | Some x, Some y => Some (x * y)%Z
      | _, _ => None
      end
  | NixFloorDiv a b =>
      match nix_eval_const a, nix_eval_const b with
      | Some x, Some y => if Z.eqb y 0%Z then None else Some (Z.div x y)
      | _, _ => None
      end
  | NixMin a b =>
      match nix_eval_const a, nix_eval_const b with
      | Some x, Some y => Some (Z.min x y)
      | _, _ => None
      end
  end.

Definition nki_trip_guaranteed_posb (trip : nki_index_expr) : bool :=
  match nix_eval_const trip with
  | Some n => (0 <? n)%Z
  | None => false
  end.

Definition nix_consistent_with (e : nki_index_expr) (v : Z) : Prop :=
  match nix_eval_const e with
  | Some c => v = c
  | None => True
  end.

Definition nki_is_atomic_stmt (st : nki_stmt) : bool :=
  match st with
  | NsFor _ _ _ | NsIfGuard _ _ _ => false
  | _ => true
  end.

Definition nki_atomic_ops_static (modes : list (string * bool)) (st : nki_stmt)
    : option (list trn_lifecycle_op) :=
  match st with
  | NsSbufAlloc bid _ r _ z => Some [OpSbufAlloc bid r z]
  | NsSbufAllocNd bid _ r _ _ z => Some [OpSbufAlloc bid r z]
  | NsSbufZero bid _ => Some [OpSbufZero bid]
  | NsSbufFree bid => Some [OpSbufFree bid]
  | NsLetIndex v _ =>
      match lookup_iv_mode modes v with
      | Some _ => None
      | None => Some []
      end
  | NsMatmul b _ _ _ false _ => Some [OpPsumOverwrite b]
  | NsMatmul b _ _ _ true _ => Some [OpPsumAccum b]
  | NsMatmulLoopStep b ki _ _ _ _ =>
      match lookup_iv_mode modes ki with
      | Some false => Some [OpPsumOverwrite b]
      | Some true => Some [OpPsumAccum b]
      | None => None
      end
  | NsTranspose b _ _ _ _ =>
      Some [OpPsumOverwrite b; OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ false =>
      Some [OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ true =>
      Some [OpPsumDrain b TrnScalar (TrnOpActivation TrnPsum TrnSbuf)]
  | NsPsumDrainScaled b _ _ _ =>
      Some [OpPsumDrain b TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)]
  | NsFor _ _ _ | NsIfGuard _ _ _ => None
  | _ => Some []
  end.

Definition nki_atomic_ops_dynamic (env : string -> option Z) (st : nki_stmt)
    : option (list trn_lifecycle_op) :=
  match st with
  | NsSbufAlloc bid _ r _ z => Some [OpSbufAlloc bid r z]
  | NsSbufAllocNd bid _ r _ _ z => Some [OpSbufAlloc bid r z]
  | NsSbufZero bid _ => Some [OpSbufZero bid]
  | NsSbufFree bid => Some [OpSbufFree bid]
  | NsMatmul b _ _ _ false _ => Some [OpPsumOverwrite b]
  | NsMatmul b _ _ _ true _ => Some [OpPsumAccum b]
  | NsMatmulLoopStep b ki _ _ _ _ =>
      match env ki with
      | Some z => Some [if Z.eqb z 0%Z then OpPsumOverwrite b else OpPsumAccum b]
      | None => None
      end
  | NsTranspose b _ _ _ _ =>
      Some [OpPsumOverwrite b; OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ false =>
      Some [OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ true =>
      Some [OpPsumDrain b TrnScalar (TrnOpActivation TrnPsum TrnSbuf)]
  | NsPsumDrainScaled b _ _ _ =>
      Some [OpPsumDrain b TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)]
  | NsFor _ _ _ | NsIfGuard _ _ _ => None
  | _ => Some []
  end.

(** ** 4b. NKI SBUF Operand Liveness (Use-After-Free / Use-Before-Alloc Guard) *)

Definition nki_scalar_used_sbuf_vars (sc : nki_scalar_val) : list string :=
  match sc with
  | NsvTensor r => [ntr_var r]
  | _ => []
  end.

Definition nki_scalar_opt_used_sbuf_vars (sco : option nki_scalar_val) : list string :=
  match sco with
  | Some sc => nki_scalar_used_sbuf_vars sc
  | None => []
  end.

Definition nki_op1_used_sbuf_vars
    (op1_opt : option (nki_alu_op * nki_scalar_val)) : list string :=
  match op1_opt with
  | Some (_, sc) => nki_scalar_used_sbuf_vars sc
  | None => []
  end.

(** Extract every SBUF tensor variable read or written by atomic NKI statement [st]
    that must already be live before executing [st].
    - [NsSbufAlloc]/[NsSbufAllocNd] allocate the variable (return [[]]).
    - [NsDmaLoad sbuf_dst hbm_src] uses only SBUF [sbuf_dst] ([hbm_src] is HBM).
    - [NsDmaStore hbm_dst sbuf_src] uses only SBUF [sbuf_src] ([hbm_dst] is HBM).
    - [NsPsumAlloc]/[NsHbmAlloc]/[NsCoreBarrier] do not reference SBUF vars.
    - [NsPsumDrain]/[NsPsumDrainScaled] use SBUF [sbuf_dst] (and [scale]). *)
Definition nki_stmt_used_sbuf_vars (st : nki_stmt) : list string :=
  match st with
  | NsSbufAlloc _ _ _ _ _ | NsSbufAllocNd _ _ _ _ _ _ => []
  | NsSbufZero _ var => [var]
  | NsMemset dst val => ntr_var dst :: nki_scalar_used_sbuf_vars val
  | NsSbufFree _ => []
  | NsPsumAlloc _ _ _ _ | NsHbmAlloc _ _ _ _ | NsLetIndex _ _ => []
  | NsDmaLoad sbuf_dst _ => [ntr_var sbuf_dst]
  | NsDmaStore _ sbuf_src => [ntr_var sbuf_src]
  | NsMatmul _ _ stat_ref mov_ref _ _ => [ntr_var stat_ref; ntr_var mov_ref]
  | NsMatmulLoopStep _ _ _ stat_ref mov_ref _ => [ntr_var stat_ref; ntr_var mov_ref]
  | NsTranspose _ _ sbuf_dst sbuf_src _ => [ntr_var sbuf_dst; ntr_var sbuf_src]
  | NsPsumDrain _ sbuf_dst _ _ => [ntr_var sbuf_dst]
  | NsPsumDrainScaled _ sbuf_dst _ sc => ntr_var sbuf_dst :: nki_scalar_used_sbuf_vars sc
  | NsSbufCopy dst src => [ntr_var dst; ntr_var src]
  | NsTensorBinary dst src1 src2 _ => [ntr_var dst; ntr_var src1; ntr_var src2]
  | NsTensorScalar dst src _ c0 op1_opt _ =>
      [ntr_var dst; ntr_var src] ++
      nki_scalar_used_sbuf_vars c0 ++ nki_op1_used_sbuf_vars op1_opt
  | NsTensorReduce dst src _ => [ntr_var dst; ntr_var src]
  | NsActivation dst src _ scale_opt =>
      [ntr_var dst; ntr_var src] ++ nki_scalar_opt_used_sbuf_vars scale_opt
  | NsActivationReduce dst src _ bias_opt _ red_dst =>
      [ntr_var dst; ntr_var src; ntr_var red_dst] ++
      match bias_opt with Some b => [ntr_var b] | None => [] end
  | NsReciprocal dst src _ => [ntr_var dst; ntr_var src]
  | NsStreamShuffleBcastRow dst_var src_var _ => [dst_var; src_var]
  | NsTensorScan dst d0 d1 init _ _ =>
      [ntr_var dst; ntr_var d0; ntr_var d1; ntr_var init]
  | NsAffineSelectCausal dst src _ _ on_false =>
      [ntr_var dst; ntr_var src] ++ nki_scalar_used_sbuf_vars on_false
  | NsCoreBarrier _ | NsFor _ _ _ | NsIfGuard _ _ _ => []
  end.

Definition nki_live_sbuf_vars : Type := list (nat * string).

Definition nki_live_varb (lv : nki_live_sbuf_vars) (v : string) : bool :=
  existsb (fun p => String.eqb (snd p) v) lv.

Definition nki_live_vars_step (st : nki_stmt) (lv : nki_live_sbuf_vars)
    : nki_live_sbuf_vars :=
  match st with
  | NsSbufAlloc bid var _ _ _ | NsSbufAllocNd bid var _ _ _ _ => (bid, var) :: lv
  | NsSbufFree bid => filter (fun p => negb (Nat.eqb (fst p) bid)) lv
  | _ => lv
  end.

Fixpoint nki_live_vars_eqb (l1 l2 : nki_live_sbuf_vars) : bool :=
  match l1, l2 with
  | [], [] => true
  | (id1, v1) :: r1, (id2, v2) :: r2 =>
      Nat.eqb id1 id2 && String.eqb v1 v2 && nki_live_vars_eqb r1 r2
  | _, _ => false
  end.

Lemma nki_live_vars_eqb_eq : forall l1 l2,
  nki_live_vars_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|[i1 v1] r1 IH]; destruct l2 as [|[i2 v2] r2]; cbn;
    split; intro H; try reflexivity; try discriminate.
  - repeat rewrite Bool.andb_true_iff in H.
    destruct H as [[Hi Hv] Hr].
    apply Nat.eqb_eq in Hi. apply String.eqb_eq in Hv. apply IH in Hr.
    congruence.
  - injection H as <- <- <-.
    rewrite Nat.eqb_refl, String.eqb_refl. apply IH. reflexivity.
Qed.

(** Structured, path-sound lifecycle & SBUF-liveness checker over emitted [nki_stmt]s:
    - Tracks both [trn_lifecycle_state] and the live [(buf_id, var)] SBUF bindings.
    - Every atomic statement checks [forallb (nki_live_varb lv0) (nki_stmt_used_sbuf_vars st)]
      BEFORE executing [trn_lifecycle_run], ruling out SBUF use-after-free and
      use-before-alloc on all paths.
    - [NsIfGuard c tb eb]: runs [tb] and [eb] from the SAME entry [(st0, lv0)]
      and requires [trn_life_compatb st_tb st_eb && nki_live_vars_eqb lv_tb lv_eb].
    - [NsFor iv trip body]: runs iteration 0 with [(iv, false)] from [(st0, lv0) -> (st1, lv1)]
      and iteration [>= 1] with [(iv, true)] from [(st1, lv1) -> (st2, lv2)], requiring
      [trn_life_compatb st1 st2 && nki_live_vars_eqb lv1 lv2] and zero-trip safety.
    - [NsMatmulLoopStep b ki ...]: looks up [ki] in [modes] (fails closed if
      unbound). *)
Fixpoint nki_lifecycle_run_stmt_live (gen : trn_nc_gen) (limit : Z)
    (modes : list (string * bool)) (st : nki_stmt)
    (st0 : trn_lifecycle_state) (lv0 : nki_live_sbuf_vars)
    {struct st} : option (trn_lifecycle_state * nki_live_sbuf_vars) :=
  let fix go (m : list (string * bool)) (xs : list nki_stmt)
             (s0 : trn_lifecycle_state) (l0 : nki_live_sbuf_vars) {struct xs}
      : option (trn_lifecycle_state * nki_live_sbuf_vars) :=
    match xs with
    | [] => Some (s0, l0)
    | s :: rest =>
        match nki_lifecycle_run_stmt_live gen limit m s s0 l0 with
        | Some (s1, l1) => go m rest s1 l1
        | None => None
        end
    end in
  match st with
  | NsIfGuard _ tb eb =>
      match go modes tb st0 lv0, go modes eb st0 lv0 with
      | Some (st_tb, lv_tb), Some (st_eb, lv_eb) =>
          if trn_life_compatb st_tb st_eb && nki_live_vars_eqb lv_tb lv_eb then
            Some (st_tb, lv_tb)
          else None
      | _, _ => None
      end
  | NsFor iv trip body =>
      match lookup_iv_mode modes iv with
      | Some _ => None
      | None =>
          let m0 := (iv, false) :: modes in
          let mN := (iv, true) :: modes in
          match go m0 body st0 lv0 with
          | None => None
          | Some (st1, lv1) =>
              match go mN body st1 lv1 with
              | None => None
              | Some (st2, lv2) =>
                  if trn_life_compatb st1 st2 && nki_live_vars_eqb lv1 lv2 &&
                     (nki_trip_guaranteed_posb trip ||
                      (trn_life_compatb st0 st1 && nki_live_vars_eqb lv0 lv1)) then
                    Some (st1, lv1)
                  else None
              end
          end
      end
  | _ =>
      if forallb (nki_live_varb lv0) (nki_stmt_used_sbuf_vars st) then
        match nki_atomic_ops_static modes st with
        | None => None
        | Some ops =>
            match trn_lifecycle_run gen limit st0 ops with
            | None => None
            | Some st1 => Some (st1, nki_live_vars_step st lv0)
            end
        end
      else None
  end.

Fixpoint nki_lifecycle_run_stmts_live (gen : trn_nc_gen) (limit : Z)
    (modes : list (string * bool)) (stmts : list nki_stmt)
    (st0 : trn_lifecycle_state) (lv0 : nki_live_sbuf_vars)
    : option (trn_lifecycle_state * nki_live_sbuf_vars) :=
  match stmts with
  | [] => Some (st0, lv0)
  | s :: rest =>
      match nki_lifecycle_run_stmt_live gen limit modes s st0 lv0 with
      | Some (st1, lv1) => nki_lifecycle_run_stmts_live gen limit modes rest st1 lv1
      | None => None
      end
  end.

Definition nki_lifecycle_run_stmts (gen : trn_nc_gen) (limit : Z)
    (modes : list (string * bool)) (stmts : list nki_stmt)
    (st0 : trn_lifecycle_state) : option trn_lifecycle_state :=
  match nki_lifecycle_run_stmts_live gen limit modes stmts st0 [] with
  | Some (st_end, _) => Some st_end
  | None => None
  end.

Definition nki_lifecycle_checkb (gen : trn_nc_gen) (stmts : list nki_stmt) : bool :=
  match nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] stmts trn_lifecycle_init with
  | Some st_end => trn_psum_all_emptyb (tls_psum_banks st_end)
  | None => false
  end.

Local Lemma nki_lifecycle_go_live_eq : forall gen limit modes stmts st0 lv0,
  (fix go (m : list (string * bool)) (xs : list nki_stmt)
          (s0 : trn_lifecycle_state) (l0 : nki_live_sbuf_vars)
       : option (trn_lifecycle_state * nki_live_sbuf_vars) :=
     match xs with
     | [] => Some (s0, l0)
     | s :: rest =>
         match nki_lifecycle_run_stmt_live gen limit m s s0 l0 with
         | Some (s1, l1) => go m rest s1 l1
         | None => None
         end
     end) modes stmts st0 lv0 =
  nki_lifecycle_run_stmts_live gen limit modes stmts st0 lv0.
Proof.
  intros gen limit modes stmts.
  induction stmts as [|s rest IH]; intros st0 lv0; cbn; [reflexivity|].
  destruct (nki_lifecycle_run_stmt_live gen limit modes s st0 lv0) as [[s1 l1]|];
    [apply IH | reflexivity].
Qed.

(** All-paths concrete lifecycle & SBUF-liveness safety predicate over EVERY
    branch choice and EVERY concrete loop trip count consistent with [trip],
    explicitly verifying [forallb (nki_live_varb lv0) (nki_stmt_used_sbuf_vars st_nki) = true]
    at every atomic step. *)
Inductive nki_all_paths_stmt_live (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> nki_stmt -> trn_lifecycle_state -> nki_live_sbuf_vars ->
      ((string -> option Z) -> trn_lifecycle_state -> nki_live_sbuf_vars -> Prop) -> Prop :=
| NapLiveAtomic : forall env st_nki st0 lv0 ops st1 P,
    nki_is_atomic_stmt st_nki = true ->
    (forall v e, st_nki <> NsLetIndex v e) ->
    forallb (nki_live_varb lv0) (nki_stmt_used_sbuf_vars st_nki) = true ->
    nki_atomic_ops_dynamic env st_nki = Some ops ->
    trn_lifecycle_run gen limit st0 ops = Some st1 ->
    trn_lifecycle_inv limit st1 ->
    P env st1 (nki_live_vars_step st_nki lv0) ->
    nki_all_paths_stmt_live gen limit env st_nki st0 lv0 P
| NapLiveLet : forall env iv expr st0 lv0 P,
    trn_lifecycle_inv limit st0 ->
    (forall z, nix_consistent_with expr z -> P (env_set env iv z) st0 lv0) ->
    nki_all_paths_stmt_live gen limit env (NsLetIndex iv expr) st0 lv0 P
| NapLiveIf : forall env cond tb eb st0 lv0 P,
    nki_all_paths_stmts_live gen limit env tb st0 lv0 P ->
    nki_all_paths_stmts_live gen limit env eb st0 lv0 P ->
    nki_all_paths_stmt_live gen limit env (NsIfGuard cond tb eb) st0 lv0 P
| NapLiveFor : forall env iv trip body st0 lv0 P,
    (forall n,
       nix_consistent_with trip n ->
       nki_all_paths_for_live gen limit env iv 0%nat (Z.to_nat (Z.max 0%Z n)) body st0 lv0 P) ->
    nki_all_paths_stmt_live gen limit env (NsFor iv trip body) st0 lv0 P

with nki_all_paths_stmts_live (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> list nki_stmt -> trn_lifecycle_state -> nki_live_sbuf_vars ->
      ((string -> option Z) -> trn_lifecycle_state -> nki_live_sbuf_vars -> Prop) -> Prop :=
| NapLiveNil : forall env st0 lv0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 lv0 ->
    nki_all_paths_stmts_live gen limit env [] st0 lv0 P
| NapLiveCons : forall env s rest st0 lv0 Q P,
    nki_all_paths_stmt_live gen limit env s st0 lv0 Q ->
    (forall env1 st1 lv1, Q env1 st1 lv1 ->
       nki_all_paths_stmts_live gen limit env1 rest st1 lv1 P) ->
    nki_all_paths_stmts_live gen limit env (s :: rest) st0 lv0 P

with nki_all_paths_for_live (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> string -> nat -> nat -> list nki_stmt ->
      trn_lifecycle_state -> nki_live_sbuf_vars ->
      ((string -> option Z) -> trn_lifecycle_state -> nki_live_sbuf_vars -> Prop) -> Prop :=
| NapLiveForDone : forall env iv k body st0 lv0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 lv0 ->
    nki_all_paths_for_live gen limit env iv k 0%nat body st0 lv0 P
| NapLiveForStep : forall env iv k rem body st0 lv0 Q P,
    nki_all_paths_stmts_live gen limit (env_set env iv (Z.of_nat k)) body st0 lv0 Q ->
    (forall env1 st1 lv1, Q env1 st1 lv1 ->
       nki_all_paths_for_live gen limit env1 iv (S k) rem body st1 lv1 P) ->
    nki_all_paths_for_live gen limit env iv k (S rem) body st0 lv0 P.

Scheme nki_all_paths_stmt_live_ind_mut := Induction for nki_all_paths_stmt_live Sort Prop
  with nki_all_paths_stmts_live_ind_mut := Induction for nki_all_paths_stmts_live Sort Prop
  with nki_all_paths_for_live_ind_mut := Induction for nki_all_paths_for_live Sort Prop.

Combined Scheme nki_all_paths_live_mut_ind from
  nki_all_paths_stmt_live_ind_mut, nki_all_paths_stmts_live_ind_mut, nki_all_paths_for_live_ind_mut.

(** All-paths concrete lifecycle safety predicate over EVERY branch choice and
    EVERY concrete loop trip count consistent with [trip], with faithful
    flat-scope [env] threading (matching [TileProgramAlloc.trn_all_paths_stmt]). *)
Inductive nki_all_paths_stmt (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> nki_stmt -> trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| NapAtomic : forall env st_nki st0 ops st1 P,
    nki_is_atomic_stmt st_nki = true ->
    (forall v e, st_nki <> NsLetIndex v e) ->
    nki_atomic_ops_dynamic env st_nki = Some ops ->
    trn_lifecycle_run gen limit st0 ops = Some st1 ->
    trn_lifecycle_inv limit st1 ->
    P env st1 ->
    nki_all_paths_stmt gen limit env st_nki st0 P
| NapLet : forall env iv expr st0 P,
    trn_lifecycle_inv limit st0 ->
    (forall z, nix_consistent_with expr z -> P (env_set env iv z) st0) ->
    nki_all_paths_stmt gen limit env (NsLetIndex iv expr) st0 P
| NapIf : forall env cond tb eb st0 P,
    nki_all_paths_stmts gen limit env tb st0 P ->
    nki_all_paths_stmts gen limit env eb st0 P ->
    nki_all_paths_stmt gen limit env (NsIfGuard cond tb eb) st0 P
| NapFor : forall env iv trip body st0 P,
    (forall n,
       nix_consistent_with trip n ->
       nki_all_paths_for gen limit env iv 0%nat (Z.to_nat (Z.max 0%Z n)) body st0 P) ->
    nki_all_paths_stmt gen limit env (NsFor iv trip body) st0 P

with nki_all_paths_stmts (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> list nki_stmt -> trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| NapNil : forall env st0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 ->
    nki_all_paths_stmts gen limit env [] st0 P
| NapCons : forall env s rest st0 Q P,
    nki_all_paths_stmt gen limit env s st0 Q ->
    (forall env1 st1, Q env1 st1 -> nki_all_paths_stmts gen limit env1 rest st1 P) ->
    nki_all_paths_stmts gen limit env (s :: rest) st0 P

with nki_all_paths_for (gen : trn_nc_gen) (limit : Z)
    : (string -> option Z) -> string -> nat -> nat -> list nki_stmt ->
      trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| NapForDone : forall env iv k body st0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 ->
    nki_all_paths_for gen limit env iv k 0%nat body st0 P
| NapForStep : forall env iv k rem body st0 Q P,
    nki_all_paths_stmts gen limit (env_set env iv (Z.of_nat k)) body st0 Q ->
    (forall env1 st1, Q env1 st1 ->
       nki_all_paths_for gen limit env1 iv (S k) rem body st1 P) ->
    nki_all_paths_for gen limit env iv k (S rem) body st0 P.

Local Lemma nki_iv_modes_match_env_agree : forall modes env1 env2,
  iv_modes_match_env modes env1 ->
  iv_modes_env_agree modes env2 env1 ->
  iv_modes_match_env modes env2.
Proof.
  intros modes env1 env2 Hmatch Hag v b Hv.
  rewrite Hag; [exact (Hmatch v b Hv) | rewrite Hv; discriminate].
Qed.

Scheme nki_all_paths_stmt_ind_mut := Induction for nki_all_paths_stmt Sort Prop
  with nki_all_paths_stmts_ind_mut := Induction for nki_all_paths_stmts Sort Prop
  with nki_all_paths_for_ind_mut := Induction for nki_all_paths_for Sort Prop.

Combined Scheme nki_all_paths_mut_ind from
  nki_all_paths_stmt_ind_mut, nki_all_paths_stmts_ind_mut, nki_all_paths_for_ind_mut.

Local Lemma nki_all_paths_live_weaken : forall gen limit,
  (forall env st st0 lv0 P,
     nki_all_paths_stmt_live gen limit env st st0 lv0 P ->
     forall P', (forall e s l, P e s l -> P' e s l) ->
     nki_all_paths_stmt_live gen limit env st st0 lv0 P') /\
  (forall env ss st0 lv0 P,
     nki_all_paths_stmts_live gen limit env ss st0 lv0 P ->
     forall P', (forall e s l, P e s l -> P' e s l) ->
     nki_all_paths_stmts_live gen limit env ss st0 lv0 P') /\
  (forall env iv k rem body st0 lv0 P,
     nki_all_paths_for_live gen limit env iv k rem body st0 lv0 P ->
     forall P', (forall e s l, P e s l -> P' e s l) ->
     nki_all_paths_for_live gen limit env iv k rem body st0 lv0 P').
Proof.
  intros gen limit.
  apply (nki_all_paths_live_mut_ind gen limit
    (fun env st st0 lv0 P _ => forall P', (forall e s l, P e s l -> P' e s l) -> nki_all_paths_stmt_live gen limit env st st0 lv0 P')
    (fun env ss st0 lv0 P _ => forall P', (forall e s l, P e s l -> P' e s l) -> nki_all_paths_stmts_live gen limit env ss st0 lv0 P')
    (fun env iv k rem body st0 lv0 P _ => forall P', (forall e s l, P e s l -> P' e s l) -> nki_all_paths_for_live gen limit env iv k rem body st0 lv0 P')).
  - intros env st_n st0 lv0 ops st1 P Ha Hnlet Hlive Hops Hrun Hinv Hp P' Hw.
    eapply NapLiveAtomic; [exact Ha | exact Hnlet | exact Hlive | exact Hops | exact Hrun | exact Hinv | exact (Hw _ _ _ Hp)].
  - intros env iv expr st0 lv0 P Hinv Hp P' Hw.
    apply NapLiveLet; [exact Hinv | intros z Hz; exact (Hw _ _ _ (Hp z Hz))].
  - intros env cond tb eb st0 lv0 P Htb IHtb Heb IHeb P' Hw.
    apply NapLiveIf; [exact (IHtb P' Hw) | exact (IHeb P' Hw)].
  - intros env iv trip body st0 lv0 P Hfor IH P' Hw.
    apply NapLiveFor. intros n Hn. exact (IH n Hn P' Hw).
  - intros env st0 lv0 P Hinv Hp P' Hw. apply NapLiveNil; [exact Hinv | exact (Hw _ _ _ Hp)].
  - intros env s rest st0 lv0 Q P Hs _ Hrest IHr P' Hw.
    eapply NapLiveCons; [exact Hs | intros env1 st1 lv1 Hq; exact (IHr env1 st1 lv1 Hq P' Hw)].
  - intros env iv k body st0 lv0 P Hinv Hp P' Hw.
    apply NapLiveForDone; [exact Hinv | exact (Hw _ _ _ Hp)].
  - intros env iv k rem body st0 lv0 Q P Hb _ Hrest IHr P' Hw.
    eapply NapLiveForStep; [exact Hb | intros env1 st1 lv1 Hq; exact (IHr env1 st1 lv1 Hq P' Hw)].
Qed.

Local Lemma nki_all_paths_live_forget : forall gen limit,
  (forall env st st0 lv0 P,
     nki_all_paths_stmt_live gen limit env st st0 lv0 P ->
     nki_all_paths_stmt gen limit env st st0 (fun e s => exists l, P e s l)) /\
  (forall env ss st0 lv0 P,
     nki_all_paths_stmts_live gen limit env ss st0 lv0 P ->
     nki_all_paths_stmts gen limit env ss st0 (fun e s => exists l, P e s l)) /\
  (forall env iv k rem body st0 lv0 P,
     nki_all_paths_for_live gen limit env iv k rem body st0 lv0 P ->
     nki_all_paths_for gen limit env iv k rem body st0 (fun e s => exists l, P e s l)).
Proof.
  intros gen limit.
  apply (nki_all_paths_live_mut_ind gen limit
    (fun env st st0 lv0 P _ => nki_all_paths_stmt gen limit env st st0 (fun e s => exists l, P e s l))
    (fun env ss st0 lv0 P _ => nki_all_paths_stmts gen limit env ss st0 (fun e s => exists l, P e s l))
    (fun env iv k rem body st0 lv0 P _ => nki_all_paths_for gen limit env iv k rem body st0 (fun e s => exists l, P e s l))).
  - intros env st_n st0 lv0 ops st1 P Ha Hnlet _ Hops Hrun Hinv Hp.
    eapply NapAtomic; [exact Ha | exact Hnlet | exact Hops | exact Hrun | exact Hinv | eexists; exact Hp].
  - intros env iv expr st0 lv0 P Hinv Hp.
    apply NapLet; [exact Hinv | intros z Hz; exists lv0; exact (Hp z Hz)].
  - intros env cond tb eb st0 lv0 P _ IHtb _ IHeb.
    apply NapIf; [exact IHtb | exact IHeb].
  - intros env iv trip body st0 lv0 P _ IH.
    apply NapFor. intros n Hn. exact (IH n Hn).
  - intros env st0 lv0 P Hinv Hp. apply NapNil; [exact Hinv | exists lv0; exact Hp].
  - intros env s rest st0 lv0 Q P _ IHs _ IHr.
    eapply NapCons; [exact IHs | intros env1 st1 [lv1 Hq]; exact (IHr env1 st1 lv1 Hq)].
  - intros env iv k body st0 lv0 P Hinv Hp. apply NapForDone; [exact Hinv | exists lv0; exact Hp].
  - intros env iv k rem body st0 lv0 Q P _ IHb _ IHr.
    eapply NapForStep; [exact IHb | intros env1 st1 [lv1 Hq]; exact (IHr env1 st1 lv1 Hq)].
Qed.

Local Lemma nki_all_paths_weaken : forall gen limit,
  (forall env st st0 P,
     nki_all_paths_stmt gen limit env st st0 P ->
     forall P', (forall e s, P e s -> P' e s) ->
     nki_all_paths_stmt gen limit env st st0 P') /\
  (forall env ss st0 P,
     nki_all_paths_stmts gen limit env ss st0 P ->
     forall P', (forall e s, P e s -> P' e s) ->
     nki_all_paths_stmts gen limit env ss st0 P') /\
  (forall env iv k rem body st0 P,
     nki_all_paths_for gen limit env iv k rem body st0 P ->
     forall P', (forall e s, P e s -> P' e s) ->
     nki_all_paths_for gen limit env iv k rem body st0 P').
Proof.
  intros gen limit.
  apply (nki_all_paths_mut_ind gen limit
    (fun env st st0 P _ => forall P', (forall e s, P e s -> P' e s) -> nki_all_paths_stmt gen limit env st st0 P')
    (fun env ss st0 P _ => forall P', (forall e s, P e s -> P' e s) -> nki_all_paths_stmts gen limit env ss st0 P')
    (fun env iv k rem body st0 P _ => forall P', (forall e s, P e s -> P' e s) -> nki_all_paths_for gen limit env iv k rem body st0 P')).
  - intros env st_n st0 ops st1 P Ha Hnlet Hops Hrun Hinv Hp P' Hw.
    eapply NapAtomic; [exact Ha | exact Hnlet | exact Hops | exact Hrun | exact Hinv | exact (Hw _ _ Hp)].
  - intros env iv expr st0 P Hinv Hp P' Hw.
    apply NapLet; [exact Hinv | intros z Hz; exact (Hw _ _ (Hp z Hz))].
  - intros env cond tb eb st0 P Htb IHtb Heb IHeb P' Hw.
    apply NapIf; [exact (IHtb P' Hw) | exact (IHeb P' Hw)].
  - intros env iv trip body st0 P Hfor IH P' Hw.
    apply NapFor. intros n Hn. exact (IH n Hn P' Hw).
  - intros env st0 P Hinv Hp P' Hw. apply NapNil; [exact Hinv | exact (Hw _ _ Hp)].
  - intros env s rest st0 Q P Hs _ Hrest IHr P' Hw.
    eapply NapCons; [exact Hs | intros env1 st1 Hq; exact (IHr env1 st1 Hq P' Hw)].
  - intros env iv k body st0 P Hinv Hp P' Hw.
    apply NapForDone; [exact Hinv | exact (Hw _ _ Hp)].
  - intros env iv k rem body st0 Q P Hb _ Hrest IHr P' Hw.
    eapply NapForStep; [exact Hb | intros env1 st1 Hq; exact (IHr env1 st1 Hq P' Hw)].
Qed.

Local Fixpoint nki_lifecycle_run_stmt_live_all_paths_safe (gen : trn_nc_gen) (limit : Z)
    (st : nki_stmt) {struct st} :
  forall modes life_s lv_s life_s' lv_s' life_d env,
    nki_lifecycle_run_stmt_live gen limit modes st life_s lv_s = Some (life_s', lv_s') ->
    trn_life_compatb life_s life_d = true ->
    trn_lifecycle_inv limit life_d ->
    iv_modes_match_env modes env ->
    nki_all_paths_stmt_live gen limit env st life_d lv_s
      (fun env_end st_end lv_end =>
         trn_lifecycle_inv limit st_end /\
         trn_life_compatb life_s' st_end = true /\
         lv_end = lv_s' /\
         iv_modes_env_agree modes env_end env).
Proof.
  destruct st; intros modes life_s lv_s life_s' lv_s' life_d env Hchk Hc Hinv Henv;
    cbn [nki_lifecycle_run_stmt_live] in Hchk;
    try match goal with
        | |- nki_all_paths_stmt_live _ _ _ (NsLetIndex _ _) _ _ _ => idtac
        | |- nki_all_paths_stmt_live _ _ _ ?s _ _ _ =>
            destruct (forallb (nki_live_varb lv_s) (nki_stmt_used_sbuf_vars s)) eqn:Hlive; [|discriminate];
            destruct (nki_atomic_ops_static modes s) as [ops|] eqn:Hops; [|discriminate];
            destruct (trn_lifecycle_run gen limit life_s ops) as [ls1|] eqn:Hrun_s; [|discriminate];
            injection Hchk as <- <-;
            destruct (trn_lifecycle_run_compat gen limit ops life_s life_d ls1 Hc Hrun_s)
              as [st_d' [Hrun_d Hc']];
            assert (Hdyn : nki_atomic_ops_dynamic env s = Some ops) by (exact Hops);
            assert (Hinv' : trn_lifecycle_inv limit st_d')
              by (eapply trn_lifecycle_run_preserves_inv; eassumption);
            eapply NapLiveAtomic;
              [reflexivity | intros ? ?; discriminate | exact Hlive | exact Hdyn | exact Hrun_d | exact Hinv'
              | split; [exact Hinv' | split; [exact Hc' | split; [reflexivity | intros ? _; reflexivity]]]]
        end.
  - (* NsLetIndex *)
    cbn [nki_stmt_used_sbuf_vars forallb nki_atomic_ops_static] in Hchk.
    destruct (lookup_iv_mode modes var) eqn:Hlk; [discriminate|].
    cbn [trn_lifecycle_run nki_live_vars_step] in Hchk. injection Hchk as <- <-.
    apply NapLiveLet; [exact Hinv|].
    intros z _. split; [exact Hinv | split; [exact Hc | split; [reflexivity|]]].
    intros v Hv. unfold env_set.
    destruct (String.eqb_spec v var) as [->|Hne]; [congruence | reflexivity].
  - (* NsMatmulLoopStep *)
    destruct (forallb (nki_live_varb lv_s)
                (nki_stmt_used_sbuf_vars
                   (NsMatmulLoopStep bank ki_var psum_var stat_ref mov_ref double_row)))
      eqn:Hlive; [|discriminate].
    destruct (nki_atomic_ops_static modes
                (NsMatmulLoopStep bank ki_var psum_var stat_ref mov_ref double_row))
      as [ops|] eqn:Hops; [|discriminate].
    destruct (trn_lifecycle_run gen limit life_s ops) as [ls1|] eqn:Hrun_s; [|discriminate].
    injection Hchk as <- <-.
    destruct (trn_lifecycle_run_compat gen limit ops life_s life_d ls1 Hc Hrun_s)
      as [st_d' [Hrun_d Hc']].
    assert (Hdyn : nki_atomic_ops_dynamic env
                     (NsMatmulLoopStep bank ki_var psum_var stat_ref mov_ref double_row) = Some ops).
    { cbn in Hops |- *.
      destruct (lookup_iv_mode modes ki_var) as [b|] eqn:Hlk; [|discriminate].
      destruct (Henv ki_var b Hlk) as [z [Hez Hbz]].
      rewrite Hez. destruct b; injection Hops as <-;
        destruct (Z.eqb z 0%Z) eqn:Ez; cbn in Hbz; try discriminate; reflexivity. }
    assert (Hinv' : trn_lifecycle_inv limit st_d')
      by (eapply trn_lifecycle_run_preserves_inv; eassumption).
    eapply NapLiveAtomic;
      [reflexivity | intros ? ?; discriminate | exact Hlive | exact Hdyn | exact Hrun_d | exact Hinv'
      | split; [exact Hinv' | split; [exact Hc' | split; [reflexivity | intros ? _; reflexivity]]]].
  - (* NsFor *)
    destruct (lookup_iv_mode modes iv) eqn:Hiv_fresh; [discriminate|].
    set (m0 := (iv, false) :: modes) in *.
    set (mN := (iv, true) :: modes) in *.
    rewrite nki_lifecycle_go_live_eq in Hchk.
    destruct (nki_lifecycle_run_stmts_live gen limit m0 body life_s lv_s) as [[l1 lv1]|] eqn:H1; [|discriminate].
    rewrite nki_lifecycle_go_live_eq in Hchk.
    destruct (nki_lifecycle_run_stmts_live gen limit mN body l1 lv1) as [[l2 lv2]|] eqn:H2; [|discriminate].
    destruct (trn_life_compatb l1 l2 && nki_live_vars_eqb lv1 lv2 &&
              (nki_trip_guaranteed_posb trip_expr ||
               (trn_life_compatb life_s l1 && nki_live_vars_eqb lv_s lv1))) eqn:Hcond;
      [|discriminate].
    injection Hchk as <- <-.
    repeat rewrite Bool.andb_true_iff in Hcond.
    destruct Hcond as [[Hc12 Hlv12] Hzero].
    apply nki_live_vars_eqb_eq in Hlv12. subst lv2.
    assert (Hbody_safe : forall m ls lvs ls' lvs' ld e,
              nki_lifecycle_run_stmts_live gen limit m body ls lvs = Some (ls', lvs') ->
              trn_life_compatb ls ld = true ->
              trn_lifecycle_inv limit ld ->
              iv_modes_match_env m e ->
              nki_all_paths_stmts_live gen limit e body ld lvs
                (fun e_end st_end lv_end =>
                   trn_lifecycle_inv limit st_end /\
                   trn_life_compatb ls' st_end = true /\
                   lv_end = lvs' /\
                   iv_modes_env_agree m e_end e)).
    { clear Hiv_fresh H1 H2 Hc12 Hzero Hc Hinv Henv life_s lv_s l1 lv1 l2 life_d env m0 mN.
      induction body as [|hd tl IH]; intros m ls lvs ls' lvs' ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <- <-.
        apply NapLiveNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | split; [reflexivity | intros ? _; reflexivity]]]].
      - destruct (nki_lifecycle_run_stmt_live gen limit m hd ls lvs) as [[lm lvm]|] eqn:Hhd; [|discriminate].
        eapply NapLiveCons.
        + exact (nki_lifecycle_run_stmt_live_all_paths_safe gen limit hd m ls lvs lm lvm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 lv_mid [Hinv1 [Hc1 [-> Hag1]]].
          assert (Hme1 : iv_modes_match_env m e1)
            by (eapply nki_iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (nki_all_paths_live_weaken gen limit)));
            [exact (IH m lm lvm ls' lvs' st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end lv_end [Hinve [Hce [Hlve Hage]]].
          split; [exact Hinve | split; [exact Hce | split; [exact Hlve|]]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    assert (Hm0 : forall e_cur, iv_modes_env_agree modes e_cur env ->
                    iv_modes_match_env m0 (env_set e_cur iv (Z.of_nat 0%nat))).
    { intros e_cur Hag v b Hv. subst m0. cbn in Hv. unfold env_set.
      destruct (String.eqb_spec iv v) as [<-|Hne].
      - injection Hv as <-. rewrite String.eqb_refl. exists 0%Z. split; reflexivity.
      - destruct (String.eqb_spec v iv); [congruence|].
        rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate]. }
    assert (HmN : forall k e_cur, (1 <= k)%nat -> iv_modes_env_agree modes e_cur env ->
                    iv_modes_match_env mN (env_set e_cur iv (Z.of_nat k))).
    { intros k e_cur Hk Hag v b Hv. subst mN. cbn in Hv. unfold env_set.
      destruct (String.eqb_spec iv v) as [<-|Hne].
      - injection Hv as <-. rewrite String.eqb_refl. exists (Z.of_nat k).
        split; [reflexivity | destruct (Z.eqb_spec (Z.of_nat k) 0%Z); [lia | reflexivity]].
      - destruct (String.eqb_spec v iv); [congruence|].
        rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate]. }
    assert (Hlift_agree : forall b_iv e_cur e_next z,
      iv_modes_env_agree modes e_cur env ->
      iv_modes_env_agree ((iv, b_iv) :: modes) e_next (env_set e_cur iv z) ->
      iv_modes_env_agree modes e_next env).
    { intros b_iv e_cur e_next z Hag_cur Hag_next v Hv.
      assert (Hne : v <> iv) by (intro Heq; subst v; congruence).
      assert (Hsub : lookup_iv_mode ((iv, b_iv) :: modes) v <> None).
      { cbn. destruct (String.eqb_spec iv v); [congruence | exact Hv]. }
      rewrite (Hag_next v Hsub). unfold env_set.
      destruct (String.eqb_spec v iv); [congruence|].
      exact (Hag_cur v Hv). }
    apply NapLiveFor. intros n Hn.
    destruct (Z.to_nat (Z.max 0%Z n)) as [|rem] eqn:Htrip.
    + apply Bool.orb_true_iff in Hzero as [Hpos | H01].
      * unfold nki_trip_guaranteed_posb in Hpos. unfold nix_consistent_with in Hn.
        destruct (nix_eval_const trip_expr) as [c|]; [|discriminate].
        subst n. apply Z.ltb_lt in Hpos. lia.
      * apply Bool.andb_true_iff in H01 as [Hc01 Hlv01].
        apply nki_live_vars_eqb_eq in Hlv01.
        apply NapLiveForDone; [exact Hinv | split; [exact Hinv | split; [|split; [exact Hlv01 | intros ? _; reflexivity]]]].
        eapply trn_life_compatb_trans; [apply trn_life_compatb_sym; exact Hc01 | exact Hc].
    + eapply NapLiveForStep.
      * exact (Hbody_safe m0 life_s lv_s l1 lv1 life_d _ H1 Hc Hinv (Hm0 env (fun _ _ => eq_refl))).
      * assert (Hrem : forall r k e_cur st_cur,
                  (1 <= k)%nat ->
                  iv_modes_env_agree modes e_cur env ->
                  trn_lifecycle_inv limit st_cur ->
                  trn_life_compatb l1 st_cur = true ->
                  nki_all_paths_for_live gen limit e_cur iv k r body st_cur lv1
                    (fun e_end st_end lv_end =>
                       trn_lifecycle_inv limit st_end /\
                       trn_life_compatb l1 st_end = true /\
                       lv_end = lv1 /\
                       iv_modes_env_agree modes e_end env)).
        { induction r as [|r' IHr]; intros k e_cur st_cur Hk Hag_c Hinv_c Hc_c.
          - apply NapLiveForDone; [exact Hinv_c | split; [exact Hinv_c | split; [exact Hc_c | split; [reflexivity | exact Hag_c]]]].
          - eapply NapLiveForStep.
            + exact (Hbody_safe mN l1 lv1 l2 lv1 st_cur _ H2 Hc_c Hinv_c (HmN k e_cur Hk Hag_c)).
            + intros e_next st_next lv_next [Hinv_n [Hc_n [-> Hag_n]]].
              apply IHr;
                [lia
                | eapply Hlift_agree; [exact Hag_c | exact Hag_n]
                | exact Hinv_n
                | exact (trn_life_compatb_trans _ _ _ Hc12 Hc_n)]. }
        intros e1 st1 lv_mid [Hinv1 [Hc1 [-> Hag1]]].
        apply Hrem;
          [lia
          | eapply Hlift_agree; [intros ? _; reflexivity | exact Hag1]
          | exact Hinv1
          | exact Hc1].
  - (* NsIfGuard *)
    rewrite !nki_lifecycle_go_live_eq in Hchk.
    destruct (nki_lifecycle_run_stmts_live gen limit modes then_b life_s lv_s) as [[ltb lvtb]|] eqn:Htb; [|discriminate].
    destruct (nki_lifecycle_run_stmts_live gen limit modes else_b life_s lv_s) as [[leb lveb]|] eqn:Heb; [|discriminate].
    destruct (trn_life_compatb ltb leb && nki_live_vars_eqb lvtb lveb) eqn:Hjoin; [|discriminate].
    injection Hchk as <- <-.
    apply Bool.andb_true_iff in Hjoin as [Hc_join Hlv_join].
    apply nki_live_vars_eqb_eq in Hlv_join. subst lveb.
    assert (Htb_safe : nki_all_paths_stmts_live gen limit env then_b life_d lv_s
              (fun e_end st_end lv_end =>
                 trn_lifecycle_inv limit st_end /\
                 trn_life_compatb ltb st_end = true /\
                 lv_end = lvtb /\
                 iv_modes_env_agree modes e_end env)).
    { clear Heb Hc_join. revert life_s lv_s ltb lvtb life_d env Htb Hc Hinv Henv.
      induction then_b as [|hd tl IH]; intros ls lvs lt lvt ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <- <-.
        apply NapLiveNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | split; [reflexivity | intros ? _; reflexivity]]]].
      - destruct (nki_lifecycle_run_stmt_live gen limit modes hd ls lvs) as [[lm lvm]|] eqn:Hhd; [|discriminate].
        eapply NapLiveCons.
        + exact (nki_lifecycle_run_stmt_live_all_paths_safe gen limit hd modes ls lvs lm lvm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 lv_mid [Hinv1 [Hc1 [-> Hag1]]].
          assert (Hme1 : iv_modes_match_env modes e1)
            by (eapply nki_iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (nki_all_paths_live_weaken gen limit)));
            [exact (IH lm lvm lt lvt st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end lv_end [Hinve [Hce [Hlve Hage]]].
          split; [exact Hinve | split; [exact Hce | split; [exact Hlve|]]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    assert (Heb_safe : nki_all_paths_stmts_live gen limit env else_b life_d lv_s
              (fun e_end st_end lv_end =>
                 trn_lifecycle_inv limit st_end /\
                 trn_life_compatb leb st_end = true /\
                 lv_end = lvtb /\
                 iv_modes_env_agree modes e_end env)).
    { clear Htb Htb_safe Hc_join. revert life_s lv_s leb lvtb life_d env Heb Hc Hinv Henv.
      induction else_b as [|hd tl IH]; intros ls lvs le lve ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <- <-.
        apply NapLiveNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | split; [reflexivity | intros ? _; reflexivity]]]].
      - destruct (nki_lifecycle_run_stmt_live gen limit modes hd ls lvs) as [[lm lvm]|] eqn:Hhd; [|discriminate].
        eapply NapLiveCons.
        + exact (nki_lifecycle_run_stmt_live_all_paths_safe gen limit hd modes ls lvs lm lvm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 lv_mid [Hinv1 [Hc1 [-> Hag1]]].
          assert (Hme1 : iv_modes_match_env modes e1)
            by (eapply nki_iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (nki_all_paths_live_weaken gen limit)));
            [exact (IH lm lvm le lve st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end lv_end [Hinve [Hce [Hlve Hage]]].
          split; [exact Hinve | split; [exact Hce | split; [exact Hlve|]]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    apply NapLiveIf; [exact Htb_safe|].
    eapply (proj1 (proj2 (nki_all_paths_live_weaken gen limit))); [exact Heb_safe|].
    intros e_end st_end lv_end [Hinv_e [Hc_e [Hlve Hag_e]]].
    split; [exact Hinv_e | split; [|split; [exact Hlve | exact Hag_e]]].
    exact (trn_life_compatb_trans _ _ _ Hc_join Hc_e).
Qed.

Theorem nki_lifecycle_run_stmts_live_all_paths_safe : forall gen limit modes stmts life_s lv_s life_s' lv_s' life_d env,
  nki_lifecycle_run_stmts_live gen limit modes stmts life_s lv_s = Some (life_s', lv_s') ->
  trn_life_compatb life_s life_d = true ->
  trn_lifecycle_inv limit life_d ->
  iv_modes_match_env modes env ->
  nki_all_paths_stmts_live gen limit env stmts life_d lv_s
    (fun env_end st_end lv_end =>
       trn_lifecycle_inv limit st_end /\
       trn_life_compatb life_s' st_end = true /\
       lv_end = lv_s' /\
       iv_modes_env_agree modes env_end env).
Proof.
  intros gen limit modes stmts.
  induction stmts as [|s rest IH]; intros life_s lv_s life_s' lv_s' life_d env Hrun Hc Hinv Henv; cbn in Hrun.
  - injection Hrun as <- <-.
    apply NapLiveNil; [exact Hinv | split; [exact Hinv | split; [exact Hc | split; [reflexivity | intros ? _; reflexivity]]]].
  - destruct (nki_lifecycle_run_stmt_live gen limit modes s life_s lv_s) as [[lm lvm]|] eqn:Hs; [|discriminate].
    eapply NapLiveCons.
    + exact (nki_lifecycle_run_stmt_live_all_paths_safe gen limit s modes life_s lv_s lm lvm life_d env Hs Hc Hinv Henv).
    + intros env1 st1 lv1 [Hinv1 [Hc1 [-> Hag1]]].
      assert (Henv1 : iv_modes_match_env modes env1)
        by (eapply nki_iv_modes_match_env_agree; [exact Henv | exact Hag1]).
      eapply (proj1 (proj2 (nki_all_paths_live_weaken gen limit)));
        [exact (IH lm lvm life_s' lv_s' st1 env1 Hrun Hc1 Hinv1 Henv1)|].
      intros e_end st_end lv_end [Hinve [Hce [Hlve Hage]]].
      split; [exact Hinve | split; [exact Hce | split; [exact Hlve|]]].
      intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity.
Qed.

Theorem nki_lifecycle_run_stmts_all_paths_safe : forall gen limit modes stmts life_s life_s' life_d env,
  nki_lifecycle_run_stmts gen limit modes stmts life_s = Some life_s' ->
  trn_life_compatb life_s life_d = true ->
  trn_lifecycle_inv limit life_d ->
  iv_modes_match_env modes env ->
  nki_all_paths_stmts gen limit env stmts life_d
    (fun env_end st_end =>
       trn_lifecycle_inv limit st_end /\
       trn_life_compatb life_s' st_end = true /\
       iv_modes_env_agree modes env_end env).
Proof.
  intros gen limit modes stmts life_s life_s' life_d env Hrun Hc Hinv Henv.
  unfold nki_lifecycle_run_stmts in Hrun.
  destruct (nki_lifecycle_run_stmts_live gen limit modes stmts life_s []) as [[ls' lv']|] eqn:Hl;
    [|discriminate].
  injection Hrun as <-.
  pose proof (nki_lifecycle_run_stmts_live_all_paths_safe gen limit modes stmts
                life_s [] ls' lv' life_d env Hl Hc Hinv Henv) as Hlive.
  eapply (proj1 (proj2 (nki_all_paths_weaken gen limit)));
    [exact (proj1 (proj2 (nki_all_paths_live_forget gen limit)) _ _ _ _ _ Hlive)|].
  intros e s [l [H1 [H2 [_ H3]]]]. split; [exact H1 | split; [exact H2 | exact H3]].
Qed.

(** ** 5. JSON Lifecycle Manifest Serializer ([kcert.nki-lifecycle-manifest/v1]) *)

Definition nki_qstr (s : string) : string := """" ++ s ++ """".
Definition nki_jbool (b : bool) : string := if b then "true" else "false".
Definition nki_dtype_json (dt : nki_dtype) : string :=
  match dt with NkiF32 => "float32" | NkiBF16 => "bfloat16" | NkiF8E4M3 => "float8_e4m3fn" end.

Definition nki_sbuf_alloc_json (bid : nat) (var : string) (shape_strs : list string)
    (dt : nki_dtype) (r : trn_sbuf_rect) (z : bool) : string :=
  "{" ++
  nki_qstr "buf_id" ++ ":" ++ normalized_natural bid ++ "," ++
  nki_qstr "var" ++ ":" ++ nki_qstr var ++ "," ++
  nki_qstr "shape" ++ ":[" ++ normalized_join "," shape_strs ++ "]," ++
  nki_qstr "dtype" ++ ":" ++ nki_qstr (nki_dtype_json dt) ++ "," ++
  nki_qstr "p_start" ++ ":" ++ normalized_decimal (sbuf_p_start r) ++ "," ++
  nki_qstr "p_len" ++ ":" ++ normalized_decimal (sbuf_p_len r) ++ "," ++
  nki_qstr "f_byte_start" ++ ":" ++ normalized_decimal (sbuf_f_byte_start r) ++ "," ++
  nki_qstr "f_byte_len" ++ ":" ++ normalized_decimal (sbuf_f_byte_len r) ++ "," ++
  nki_qstr "zeroed" ++ ":" ++ nki_jbool z ++ "}".

Fixpoint nki_collect_sbuf_allocs (st : nki_stmt) {struct st} : list string :=
  let fix go (xs : list nki_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (nki_collect_sbuf_allocs s) (go r) end in
  match st with
  | NsSbufAlloc bid var r dt z =>
      let fe := Z.div (sbuf_f_byte_len r) (nki_dtype_bytes dt) in
      [nki_sbuf_alloc_json bid var [normalized_decimal (sbuf_p_len r); normalized_decimal fe] dt r z]
  | NsSbufAllocNd bid var r fdims dt z =>
      [nki_sbuf_alloc_json bid var (normalized_decimal (sbuf_p_len r) :: map normalized_natural fdims) dt r z]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | _ => []
  end.

Fixpoint nki_collect_psum_allocs (st : nki_stmt) {struct st} : list string :=
  let fix go (xs : list nki_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (nki_collect_psum_allocs s) (go r) end in
  match st with
  | NsPsumAlloc b var p_len f_elems =>
      ["{" ++
       nki_qstr "bank" ++ ":" ++ normalized_decimal b ++ "," ++
       nki_qstr "var" ++ ":" ++ nki_qstr var ++ "," ++
       nki_qstr "p_len" ++ ":" ++ normalized_natural p_len ++ "," ++
       nki_qstr "f_elems" ++ ":" ++ normalized_natural f_elems ++ "," ++
       nki_qstr "address" ++ ":[0," ++ normalized_decimal (b * trn_psum_bank_bytes)%Z ++ "]}"]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | _ => []
  end.

Definition nki_psum_matmul_json (b : Z) (p : string) (acc dr : bool) : string :=
  "{" ++ nki_qstr "kind" ++ ":" ++ nki_qstr "matmul" ++ "," ++
  nki_qstr "bank" ++ ":" ++ normalized_decimal b ++ "," ++
  nki_qstr "psum_var" ++ ":" ++ nki_qstr p ++ "," ++
  nki_qstr "accumulate" ++ ":" ++ nki_jbool acc ++ "," ++
  nki_qstr "double_row" ++ ":" ++ nki_jbool dr ++ "}".

Definition nki_psum_drain_json (b : Z) (p dst eng op : string) : string :=
  "{" ++ nki_qstr "kind" ++ ":" ++ nki_qstr "drain" ++ "," ++
  nki_qstr "bank" ++ ":" ++ normalized_decimal b ++ "," ++
  nki_qstr "psum_var" ++ ":" ++ nki_qstr p ++ "," ++
  nki_qstr "dst_var" ++ ":" ++ nki_qstr dst ++ "," ++
  nki_qstr "engine" ++ ":" ++ nki_qstr eng ++ "," ++
  nki_qstr "op" ++ ":" ++ nki_qstr op ++ "}".

Fixpoint nki_collect_psum_ops (st : nki_stmt) {struct st} : list string :=
  let fix go (xs : list nki_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (nki_collect_psum_ops s) (go r) end in
  match st with
  | NsMatmul b p _ _ acc dr => [nki_psum_matmul_json b p acc dr]
  | NsMatmulLoopStep b _ p _ _ dr =>
      [nki_psum_matmul_json b p false dr; nki_psum_matmul_json b p true dr]
  | NsTranspose b pt dst _ use_te =>
      let eng := if use_te then "tensor" else "vector" in
      ["{" ++ nki_qstr "kind" ++ ":" ++ nki_qstr "transpose" ++ "," ++
       nki_qstr "bank" ++ ":" ++ normalized_decimal b ++ "," ++
       nki_qstr "psum_var" ++ ":" ++ nki_qstr pt ++ "," ++
       nki_qstr "engine" ++ ":" ++ nki_qstr eng ++ "}";
       nki_psum_drain_json b pt (ntr_var dst) "vector" "tensor_copy"]
  | NsPsumDrain b dst src false => [nki_psum_drain_json b src (ntr_var dst) "vector" "tensor_copy"]
  | NsPsumDrain b dst src true => [nki_psum_drain_json b src (ntr_var dst) "scalar" "activation_copy"]
  | NsPsumDrainScaled b dst src _ => [nki_psum_drain_json b src (ntr_var dst) "vector" "tensor_scalar"]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | _ => []
  end.

Definition nki_port_json (op eng : string) : string :=
  "{" ++ nki_qstr "op" ++ ":" ++ nki_qstr op ++ "," ++
  nki_qstr "engine" ++ ":" ++ nki_qstr eng ++ "}".

Fixpoint nki_collect_ports (st : nki_stmt) {struct st} : list string :=
  let fix go (xs : list nki_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (nki_collect_ports s) (go r) end in
  match st with
  | NsSbufAlloc _ _ _ _ true | NsSbufAllocNd _ _ _ _ _ true | NsSbufZero _ _ | NsMemset _ _ =>
      [nki_port_json "memset" "vector"]
  | NsDmaLoad _ _ | NsDmaStore _ _ => [nki_port_json "dma_copy" "dma"]
  | NsMatmul _ _ _ _ _ _ => [nki_port_json "nc_matmul" "tensor"]
  | NsMatmulLoopStep _ _ _ _ _ _ =>
      [nki_port_json "nc_matmul" "tensor"; nki_port_json "nc_matmul" "tensor"]
  | NsTranspose _ _ _ _ use_te =>
      [nki_port_json "nc_transpose" (if use_te then "tensor" else "vector");
       nki_port_json "tensor_copy" "vector"]
  | NsPsumDrain _ _ _ false => [nki_port_json "tensor_copy" "vector"]
  | NsPsumDrain _ _ _ true => [nki_port_json "activation" "scalar"]
  | NsPsumDrainScaled _ _ _ _ => [nki_port_json "tensor_scalar" "vector"]
  | NsSbufCopy _ _ => [nki_port_json "tensor_copy" "vector"]
  | NsTensorBinary _ _ _ _ => [nki_port_json "tensor_tensor" "vector"]
  | NsTensorScalar _ _ _ _ _ use_se =>
      [nki_port_json "tensor_scalar" (if use_se then "scalar" else "vector")]
  | NsTensorReduce _ _ _ => [nki_port_json "tensor_reduce" "vector"]
  | NsActivation _ _ _ _ => [nki_port_json "activation" "scalar"]
  | NsActivationReduce _ _ _ _ _ _ => [nki_port_json "activation_reduce" "scalar"]
  | NsReciprocal _ _ true => [nki_port_json "reciprocal" "vector"]
  | NsReciprocal _ _ false => [nki_port_json "activation" "scalar"]
  | NsStreamShuffleBcastRow _ _ _ =>
      let p := nki_port_json "nc_stream_shuffle" "vector" in [p; p; p; p]
  | NsTensorScan _ _ _ _ _ _ => [nki_port_json "tensor_tensor_scan" "vector"]
  | NsAffineSelectCausal _ _ _ _ _ => [nki_port_json "affine_select" "gpsimd"]
  | NsCoreBarrier _ => [nki_port_json "core_barrier" "collective"]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | _ => []
  end.

Definition render_nki_manifest_json (gen : trn_nc_gen) (k : nki_kernel) : string :=
  let sbufs := List.concat (map nki_collect_sbuf_allocs (nk_body k)) in
  let psums := List.concat (map nki_collect_psum_allocs (nk_body k)) in
  let pops  := List.concat (map nki_collect_psum_ops (nk_body k)) in
  let ports := List.concat (map nki_collect_ports (nk_body k)) in
  "{" ++
  nki_qstr "schema" ++ ":" ++ nki_qstr "kcert.nki-lifecycle-manifest/v1" ++ "," ++
  nki_qstr "kernel_name" ++ ":" ++ nki_qstr (nk_name k) ++ "," ++
  nki_qstr "nc_arch" ++ ":" ++ nki_qstr (nki_nc_arch_name gen) ++ "," ++
  nki_qstr "lnc_cores" ++ ":" ++ normalized_decimal (nk_lnc_cores k) ++ "," ++
  nki_qstr "sbuf_ssa_unpin" ++ ":" ++ nki_jbool (nk_sbuf_ssa_unpin k) ++ "," ++
  nki_qstr "sbuf_allocs" ++ ":[" ++ normalized_join "," sbufs ++ "]," ++
  nki_qstr "psum_allocs" ++ ":[" ++ normalized_join "," psums ++ "]," ++
  nki_qstr "psum_ops" ++ ":[" ++ normalized_join "," pops ++ "]," ++
  nki_qstr "engine_ports" ++ ":[" ++ normalized_join "," ports ++ "]}".

(** ** 6. Verified Emitter & Closed Soundness Theorems *)

Definition nki_lnc_okb (gen : trn_nc_gen) (cores : Z) : bool :=
  match gen with
  | TrnNCv2 => Z.eqb cores 1%Z
  | TrnNCv3 => Z.eqb cores 1%Z || Z.eqb cores 2%Z
  end.

(** Fix H-3: unique declared buffer variable names across allocations &
    disjointness from kernel HBM parameters. *)
Fixpoint nki_stmt_alloc_names (st : nki_stmt) {struct st} : list string :=
  let fix go (xs : list nki_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => app (nki_stmt_alloc_names s) (go r) end in
  match st with
  | NsHbmAlloc var _ _ _ => [var]
  | NsSbufAlloc _ var _ _ _ => [var]
  | NsSbufAllocNd _ var _ _ _ _ => [var]
  | NsPsumAlloc _ var _ _ => [var]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | _ => []
  end.

Definition nki_stmts_alloc_names (stmts : list nki_stmt) : list string :=
  flat_map nki_stmt_alloc_names stmts.

Definition nki_alloc_names_unique_okb (k : nki_kernel) : bool :=
  let alloc_nms := nki_stmts_alloc_names (nk_body k) in
  let param_nms := nk_params k in
  string_nodupb param_nms &&
  string_nodupb alloc_nms &&
  forallb (fun nm => negb (string_inb nm param_nms)) alloc_nms.

Definition nki_buffer_names_unique_prop (k : nki_kernel) : Prop :=
  let alloc_nms := nki_stmts_alloc_names (nk_body k) in
  let param_nms := nk_params k in
  NoDup param_nms /\
  NoDup alloc_nms /\
  (forall nm, In nm alloc_nms -> ~ In nm param_nms).

Theorem nki_alloc_names_unique_okb_sound : forall k,
  nki_alloc_names_unique_okb k = true ->
  nki_buffer_names_unique_prop k.
Proof.
  intros k H. unfold nki_alloc_names_unique_okb in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[Hp Ha] Hdisj].
  split; [apply string_nodupb_sound; exact Hp|].
  split; [apply string_nodupb_sound; exact Ha|].
  rewrite forallb_forall in Hdisj.
  intros nm Hin Hc. specialize (Hdisj nm Hin).
  apply string_inb_iff in Hc. rewrite Hc in Hdisj. discriminate.
Qed.

Definition nki_kernel_validb (gen : trn_nc_gen) (k : nki_kernel) : bool :=
  nki_valid_identb (nk_name k) &&
  forallb nki_valid_identb (nk_params k) &&
  negb (Nat.eqb (length (nk_return_vars k)) 0) &&
  forallb nki_valid_identb (nk_return_vars k) &&
  nki_lnc_okb gen (nk_lnc_cores k) &&
  nki_alloc_names_unique_okb k &&
  forallb nki_stmt_syntax_validb (nk_body k) &&
  nki_stmts_ports_legalb gen (nk_body k) &&
  nki_lifecycle_checkb gen (nk_body k).

Definition emit_verified_nki_kernel (target : baseline_target) (k : nki_kernel)
    : option (string * string) :=
  match nki_target_gen target with
  | None => None
  | Some gen =>
      if nki_kernel_validb gen k then
        Some (render_nki_kernel k, render_nki_manifest_json gen k)
      else None
  end.

Theorem emit_verified_nki_rejects_non_trn : forall target k,
  nki_target_gen target = None ->
  emit_verified_nki_kernel target k = None.
Proof.
  intros target k Hnone.
  unfold emit_verified_nki_kernel. rewrite Hnone. reflexivity.
Qed.

Theorem emit_verified_nki_rejects_cuda_and_tpu : forall dev k,
  emit_verified_nki_kernel (a100_default_target dev) k = None /\
  emit_verified_nki_kernel (h100_default_target dev) k = None /\
  emit_verified_nki_kernel (tpu_v5e_default_target dev) k = None /\
  emit_verified_nki_kernel (tpu_v6e_default_target dev) k = None.
Proof.
  intros dev k.
  repeat split; apply emit_verified_nki_rejects_non_trn; reflexivity.
Qed.

Lemma nki_kernel_validb_parts : forall gen k,
  nki_kernel_validb gen k = true ->
  nki_valid_identb (nk_name k) = true /\
  forallb nki_valid_identb (nk_params k) = true /\
  forallb nki_valid_identb (nk_return_vars k) = true /\
  nki_lnc_okb gen (nk_lnc_cores k) = true /\
  nki_alloc_names_unique_okb k = true /\
  forallb nki_stmt_syntax_validb (nk_body k) = true /\
  nki_stmts_ports_legalb gen (nk_body k) = true /\
  nki_lifecycle_checkb gen (nk_body k) = true.
Proof.
  intros gen k Hv.
  unfold nki_kernel_validb in Hv.
  repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[[[[[[[Hn Hp] _] Hr] Hlnc] Huniq] Hsyn] Hports] Hlife].
  repeat split; assumption.
Qed.

Theorem emit_verified_nki_alloc_names_unique : forall target k code manifest,
  emit_verified_nki_kernel target k = Some (code, manifest) ->
  nki_buffer_names_unique_prop k.
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_nki_kernel in Hemit.
  destruct (nki_target_gen target) as [gen|]; [|discriminate].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply nki_kernel_validb_parts in Hv as [_ [_ [_ [_ [Huniq _]]]]].
  exact (nki_alloc_names_unique_okb_sound k Huniq).
Qed.

Theorem emit_verified_nki_rejects_py_keyword : forall target k,
  (nki_is_py_keywordb (nk_name k) = true \/
   Exists (fun p => nki_is_py_keywordb p = true) (nk_params k) \/
   Exists (fun r => nki_is_py_keywordb r = true) (nk_return_vars k)) ->
  emit_verified_nki_kernel target k = None.
Proof.
  intros target k Hkw.
  unfold emit_verified_nki_kernel.
  destruct (nki_target_gen target) as [gen|]; [|reflexivity].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|reflexivity].
  exfalso.
  apply nki_kernel_validb_parts in Hv as [Hn [Hp [Hr _]]].
  destruct Hkw as [H1 | [H2 | H3]].
  - rewrite (nki_valid_identb_rejects_py_keyword _ H1) in Hn. discriminate.
  - apply Exists_exists in H2 as [p [Hin Hpk]].
    rewrite forallb_forall in Hp. specialize (Hp p Hin).
    rewrite (nki_valid_identb_rejects_py_keyword _ Hpk) in Hp. discriminate.
  - apply Exists_exists in H3 as [r [Hin Hrk]].
    rewrite forallb_forall in Hr. specialize (Hr r Hin).
    rewrite (nki_valid_identb_rejects_py_keyword _ Hrk) in Hr. discriminate.
Qed.

Lemma nki_stmts_ports_legalb_forall : forall gen stmts,
  nki_stmts_ports_legalb gen stmts = true ->
  forall st, In st stmts -> nki_stmt_ports_legalb gen st = true.
Proof.
  intros gen stmts.
  induction stmts as [|s rest IH]; intros Hall st Hin; [inversion Hin|].
  cbn [nki_stmts_ports_legalb] in Hall.
  apply Bool.andb_true_iff in Hall as [Hs Hrest].
  destruct Hin as [<- | Hin]; [exact Hs | exact (IH Hrest st Hin)].
Qed.

Fixpoint nki_stmt_uses_trn2_feature (st : nki_stmt) {struct st} : Prop :=
  let fix any (xs : list nki_stmt) {struct xs} : Prop :=
    match xs with [] => False | s :: r => nki_stmt_uses_trn2_feature s \/ any r end in
  match st with
  | NsCoreBarrier _ => True
  | NsMatmul _ _ _ _ _ true => True
  | NsMatmulLoopStep _ _ _ _ _ true => True
  | NsFor _ _ body => any body
  | NsIfGuard _ tb eb => any tb \/ any eb
  | _ => False
  end.

Lemma nki_stmt_ports_legalb_ncv2_no_trn2 : forall st,
  nki_stmt_ports_legalb TrnNCv2 st = true ->
  ~ nki_stmt_uses_trn2_feature st.
Proof.
  fix IH 1.
  intros st Hok Hfeat.
  destruct st; cbn in Hfeat; try exact Hfeat.
  - destruct double_row; [cbn in Hok; discriminate | exact Hfeat].
  - destruct double_row; [cbn in Hok; discriminate | exact Hfeat].
  - cbn in Hok. discriminate.
  - cbn [nki_stmt_ports_legalb] in Hok.
    clear -IH Hok Hfeat.
    induction body as [|b bs IHb]; [exact Hfeat|].
    cbn in Hok. apply Bool.andb_true_iff in Hok as [Hb Hbs].
    destruct Hfeat as [H0 | H0]; [exact (IH b Hb H0) | exact (IHb Hbs H0)].
  - cbn [nki_stmt_ports_legalb] in Hok.
    apply Bool.andb_true_iff in Hok as [Htb Heb].
    destruct Hfeat as [Ht | He].
    + clear -IH Htb Ht.
      induction then_b as [|b bs IHb]; [exact Ht|].
      cbn in Htb. apply Bool.andb_true_iff in Htb as [Hb Hbs].
      destruct Ht as [H0 | H0]; [exact (IH b Hb H0) | exact (IHb Hbs H0)].
    + clear -IH Heb He.
      induction else_b as [|b bs IHb]; [exact He|].
      cbn in Heb. apply Bool.andb_true_iff in Heb as [Hb Hbs].
      destruct He as [H0 | H0]; [exact (IH b Hb H0) | exact (IHb Hbs H0)].
Qed.

Theorem emit_verified_nki_trn2_features_rejected_on_trn1 : forall dev k,
  (nk_lnc_cores k = 2%Z \/ Exists nki_stmt_uses_trn2_feature (nk_body k)) ->
  emit_verified_nki_kernel (trn1_default_target dev) k = None.
Proof.
  intros dev k Hfeat.
  unfold emit_verified_nki_kernel.
  change (nki_target_gen (trn1_default_target dev)) with (Some TrnNCv2).
  cbn iota.
  destruct (nki_kernel_validb TrnNCv2 k) eqn:Hv; [|reflexivity].
  exfalso.
  apply nki_kernel_validb_parts in Hv as [_ [_ [_ [Hlnc [_ [_ [Hports _]]]]]]].
  destruct Hfeat as [Hlnc2 | Hex].
  - rewrite Hlnc2 in Hlnc. discriminate.
  - apply Exists_exists in Hex as [st [Hin Hst]].
    pose proof (nki_stmts_ports_legalb_forall _ _ Hports _ Hin) as Hok.
    exact (nki_stmt_ports_legalb_ncv2_no_trn2 st Hok Hst).
Qed.

Theorem emit_verified_nki_all_paths_live_sound : forall target k code manifest,
  emit_verified_nki_kernel target k = Some (code, manifest) ->
  exists gen st_s lv_s,
    nki_target_gen target = Some gen /\
    nki_lifecycle_run_stmts_live gen (nki_target_sbuf_bytes gen) [] (nk_body k)
      trn_lifecycle_init [] = Some (st_s, lv_s) /\
    trn_psum_all_emptyb (tls_psum_banks st_s) = true /\
    nki_all_paths_stmts_live gen (nki_target_sbuf_bytes gen) (fun _ => None)
      (nk_body k) trn_lifecycle_init []
      (fun _ st_end _ =>
         trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
         forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty).
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_nki_kernel in Hemit.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply nki_kernel_validb_parts in Hv as [_ [_ [_ [_ [_ [_ [_ Hlife]]]]]]].
  unfold nki_lifecycle_checkb, nki_lifecycle_run_stmts in Hlife.
  destruct (nki_lifecycle_run_stmts_live gen (nki_target_sbuf_bytes gen) [] (nk_body k)
              trn_lifecycle_init []) as [[st_s lv_s]|] eqn:Hrun; [|discriminate].
  exists gen, st_s, lv_s.
  split; [reflexivity|].
  split; [exact Hrun|].
  split; [exact Hlife|].
  assert (Hpaths :
    nki_all_paths_stmts_live gen (nki_target_sbuf_bytes gen) (fun _ => None)
      (nk_body k) trn_lifecycle_init []
      (fun e_end st_end lv_end =>
         trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
         trn_life_compatb st_s st_end = true /\
         lv_end = lv_s /\
         iv_modes_env_agree [] e_end (fun _ => None))).
  { eapply nki_lifecycle_run_stmts_live_all_paths_safe;
      [exact Hrun | apply trn_life_compatb_refl | apply trn_lifecycle_init_inv|].
    intros v b Hb. discriminate. }
  eapply (proj1 (proj2 (nki_all_paths_live_weaken _ _))); [exact Hpaths|].
  intros _ st_end _ [Hinv_e [Hc_e _]]. split; [exact Hinv_e|].
  apply trn_psum_all_emptyb_spec.
  rewrite <- (trn_psum_all_emptyb_compat _ _ Hc_e). exact Hlife.
Qed.

Theorem emit_verified_nki_all_paths_sound : forall target k code manifest,
  emit_verified_nki_kernel target k = Some (code, manifest) ->
  exists gen st_s,
    nki_target_gen target = Some gen /\
    nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body k)
      trn_lifecycle_init = Some st_s /\
    trn_psum_all_emptyb (tls_psum_banks st_s) = true /\
    nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
      (nk_body k) trn_lifecycle_init
      (fun _ st_end =>
         trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
         forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty).
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_nki_kernel in Hemit.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply nki_kernel_validb_parts in Hv as [_ [_ [_ [_ [_ [_ [_ Hlife]]]]]]].
  unfold nki_lifecycle_checkb in Hlife.
  destruct (nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body k)
              trn_lifecycle_init) as [st_s|] eqn:Hrun; [|discriminate].
  exists gen, st_s.
  split; [reflexivity|].
  split; [exact Hrun|].
  split; [exact Hlife|].
  assert (Hpaths :
    nki_all_paths_stmts gen (nki_target_sbuf_bytes gen) (fun _ => None)
      (nk_body k) trn_lifecycle_init
      (fun e_end st_end =>
         trn_lifecycle_inv (nki_target_sbuf_bytes gen) st_end /\
         trn_life_compatb st_s st_end = true /\
         iv_modes_env_agree [] e_end (fun _ => None))).
  { eapply nki_lifecycle_run_stmts_all_paths_safe;
      [exact Hrun | apply trn_life_compatb_refl | apply trn_lifecycle_init_inv|].
    intros v b Hb. discriminate. }
  eapply (proj1 (proj2 (nki_all_paths_weaken _ _))); [exact Hpaths|].
  intros _ st_end [Hinv_e [Hc_e _]]. split; [exact Hinv_e|].
  apply trn_psum_all_emptyb_spec.
  rewrite <- (trn_psum_all_emptyb_compat _ _ Hc_e). exact Hlife.
Qed.

Theorem emit_verified_nki_ports_legal : forall target k code manifest,
  emit_verified_nki_kernel target k = Some (code, manifest) ->
  exists gen,
    nki_target_gen target = Some gen /\
    nki_stmts_ports_legalb gen (nk_body k) = true.
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_nki_kernel in Hemit.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply nki_kernel_validb_parts in Hv as [_ [_ [_ [_ [_ [_ [Hports _]]]]]]].
  exists gen. split; [reflexivity | exact Hports].
Qed.

Local Fixpoint nki_stmt_ports_legalb_ncv2_to_ncv3 (st : nki_stmt) {struct st} :
  nki_stmt_ports_legalb TrnNCv2 st = true ->
  nki_stmt_ports_legalb TrnNCv3 st = true.
Proof.
  destruct st; cbn; intro H; try exact H; try reflexivity;
    try (destruct zeroed; reflexivity);
    try (destruct double_row; cbn in *; try discriminate; reflexivity);
    try (destruct use_tensor_engine; cbn in *; try discriminate; reflexivity);
    try (destruct use_scalar_engine; cbn in *; try discriminate; reflexivity);
    try (destruct use_vector_engine; cbn in *; try discriminate; reflexivity).
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply nki_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply nki_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply nki_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
Qed.

Lemma nki_stmts_ports_legalb_ncv2_to_ncv3 : forall stmts,
  nki_stmts_ports_legalb TrnNCv2 stmts = true ->
  nki_stmts_ports_legalb TrnNCv3 stmts = true.
Proof.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply nki_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
Qed.

Local Fixpoint nki_lifecycle_run_stmt_live_ncv2_to_ncv3 (l1 l2 : Z) (st : nki_stmt) {struct st} :
  (l1 <= l2)%Z ->
  forall modes st0 lv0 st1 lv1,
    nki_lifecycle_run_stmt_live TrnNCv2 l1 modes st st0 lv0 = Some (st1, lv1) ->
    nki_lifecycle_run_stmt_live TrnNCv3 l2 modes st st0 lv0 = Some (st1, lv1).
Proof.
  destruct st; intros Hle modes st0 lv0 st1 lv1 H;
    cbn [nki_lifecycle_run_stmt_live] in H |- *;
    try (destruct (forallb (nki_live_varb lv0) (nki_stmt_used_sbuf_vars _)); [|discriminate];
         destruct (nki_atomic_ops_static modes _) as [ops|]; [|discriminate];
         destruct (trn_lifecycle_run TrnNCv2 l1 st0 ops) as [ls1|] eqn:Hrun; [|discriminate];
         rewrite (trn_lifecycle_run_ncv2_to_ncv3 l1 l2 ops st0 ls1 Hle Hrun); exact H).
  - (* NsFor *)
    destruct (lookup_iv_mode modes iv); [discriminate|].
    set (m0 := (iv, false) :: modes) in *.
    set (mN := (iv, true) :: modes) in *.
    assert (Hgo : forall m s0 l0 s1 l1',
              nki_lifecycle_run_stmts_live TrnNCv2 l1 m body s0 l0 = Some (s1, l1') ->
              nki_lifecycle_run_stmts_live TrnNCv3 l2 m body s0 l0 = Some (s1, l1')).
    { clear H st0 lv0 st1 lv1 m0 mN.
      induction body as [|hd tl IH]; intros m s0 l0 s1 l1' Hg; cbn in *; [exact Hg|].
      destruct (nki_lifecycle_run_stmt_live TrnNCv2 l1 m hd s0 l0) as [[sm lvm]|] eqn:Hhd; [|discriminate].
      rewrite (nki_lifecycle_run_stmt_live_ncv2_to_ncv3 l1 l2 hd Hle m s0 l0 sm lvm Hhd).
      exact (IH m sm lvm s1 l1' Hg). }
    rewrite nki_lifecycle_go_live_eq in H |- *.
    destruct (nki_lifecycle_run_stmts_live TrnNCv2 l1 m0 body st0 lv0) as [[lf1 lvf1]|] eqn:H1; [|discriminate].
    rewrite (Hgo m0 st0 lv0 lf1 lvf1 H1).
    rewrite nki_lifecycle_go_live_eq in H |- *.
    destruct (nki_lifecycle_run_stmts_live TrnNCv2 l1 mN body lf1 lvf1) as [[lf2 lvf2]|] eqn:H2; [|discriminate].
    rewrite (Hgo mN lf1 lvf1 lf2 lvf2 H2). exact H.
  - (* NsIfGuard *)
    rewrite !nki_lifecycle_go_live_eq in H |- *.
    assert (Htb : forall m s0 l0 s1 l1',
              nki_lifecycle_run_stmts_live TrnNCv2 l1 m then_b s0 l0 = Some (s1, l1') ->
              nki_lifecycle_run_stmts_live TrnNCv3 l2 m then_b s0 l0 = Some (s1, l1')).
    { clear H st0 lv0 st1 lv1.
      induction then_b as [|hd tl IH]; intros m s0 l0 s1 l1' Hg; cbn in *; [exact Hg|].
      destruct (nki_lifecycle_run_stmt_live TrnNCv2 l1 m hd s0 l0) as [[sm lvm]|] eqn:Hhd; [|discriminate].
      rewrite (nki_lifecycle_run_stmt_live_ncv2_to_ncv3 l1 l2 hd Hle m s0 l0 sm lvm Hhd).
      exact (IH m sm lvm s1 l1' Hg). }
    assert (Heb : forall m s0 l0 s1 l1',
              nki_lifecycle_run_stmts_live TrnNCv2 l1 m else_b s0 l0 = Some (s1, l1') ->
              nki_lifecycle_run_stmts_live TrnNCv3 l2 m else_b s0 l0 = Some (s1, l1')).
    { clear Htb H st0 lv0 st1 lv1.
      induction else_b as [|hd tl IH]; intros m s0 l0 s1 l1' Hg; cbn in *; [exact Hg|].
      destruct (nki_lifecycle_run_stmt_live TrnNCv2 l1 m hd s0 l0) as [[sm lvm]|] eqn:Hhd; [|discriminate].
      rewrite (nki_lifecycle_run_stmt_live_ncv2_to_ncv3 l1 l2 hd Hle m s0 l0 sm lvm Hhd).
      exact (IH m sm lvm s1 l1' Hg). }
    destruct (nki_lifecycle_run_stmts_live TrnNCv2 l1 modes then_b st0 lv0) as [[ltb lvtb]|] eqn:H1; [|discriminate].
    destruct (nki_lifecycle_run_stmts_live TrnNCv2 l1 modes else_b st0 lv0) as [[leb lveb]|] eqn:H2; [|discriminate].
    rewrite (Htb modes st0 lv0 ltb lvtb H1), (Heb modes st0 lv0 leb lveb H2). exact H.
Qed.

Lemma nki_lifecycle_run_stmts_live_ncv2_to_ncv3 : forall l1 l2 modes stmts st0 lv0 st1 lv1,
  (l1 <= l2)%Z ->
  nki_lifecycle_run_stmts_live TrnNCv2 l1 modes stmts st0 lv0 = Some (st1, lv1) ->
  nki_lifecycle_run_stmts_live TrnNCv3 l2 modes stmts st0 lv0 = Some (st1, lv1).
Proof.
  intros l1 l2 modes stmts.
  induction stmts as [|s rest IH]; intros st0 lv0 st1 lv1 Hle H; cbn in *; [exact H|].
  destruct (nki_lifecycle_run_stmt_live TrnNCv2 l1 modes s st0 lv0) as [[sm lvm]|] eqn:Hs; [|discriminate].
  rewrite (nki_lifecycle_run_stmt_live_ncv2_to_ncv3 l1 l2 s Hle modes st0 lv0 sm lvm Hs).
  exact (IH sm lvm st1 lv1 Hle H).
Qed.

Lemma nki_lifecycle_run_stmts_ncv2_to_ncv3 : forall l1 l2 modes stmts st0 st1,
  (l1 <= l2)%Z ->
  nki_lifecycle_run_stmts TrnNCv2 l1 modes stmts st0 = Some st1 ->
  nki_lifecycle_run_stmts TrnNCv3 l2 modes stmts st0 = Some st1.
Proof.
  intros l1 l2 modes stmts st0 st1 Hle H.
  unfold nki_lifecycle_run_stmts in *.
  destruct (nki_lifecycle_run_stmts_live TrnNCv2 l1 modes stmts st0 []) as [[s' l']|] eqn:Hl;
    [|discriminate].
  injection H as <-.
  rewrite (nki_lifecycle_run_stmts_live_ncv2_to_ncv3 l1 l2 modes stmts st0 [] s' l' Hle Hl).
  reflexivity.
Qed.

Theorem emit_verified_nki_ncv2_to_ncv3 : forall dev k code manifest,
  emit_verified_nki_kernel (trn1_default_target dev) k = Some (code, manifest) ->
  exists manifest3,
    emit_verified_nki_kernel (trn2_default_target dev) k = Some (code, manifest3).
Proof.
  intros dev k code manifest Hemit.
  unfold emit_verified_nki_kernel in *.
  change (nki_target_gen (trn1_default_target dev)) with (Some TrnNCv2) in Hemit.
  change (nki_target_gen (trn2_default_target dev)) with (Some TrnNCv3).
  cbn iota in *.
  destruct (nki_kernel_validb TrnNCv2 k) eqn:Hv2; [|discriminate].
  injection Hemit as <- <-.
  assert (Hv3 : nki_kernel_validb TrnNCv3 k = true).
  { unfold nki_kernel_validb in *.
    repeat rewrite Bool.andb_true_iff in Hv2 |- *.
    destruct Hv2 as [[[[[[[[Hn Hp] Hrl] Hr] Hlnc] Huniq] Hsyn] Hports] Hlife].
    repeat split; try assumption.
    - cbn in Hlnc |- *. rewrite Hlnc. reflexivity.
    - apply nki_stmts_ports_legalb_ncv2_to_ncv3. exact Hports.
    - unfold nki_lifecycle_checkb in *.
      destruct (nki_lifecycle_run_stmts TrnNCv2 (nki_target_sbuf_bytes TrnNCv2) []
                  (nk_body k) trn_lifecycle_init) as [st_s|] eqn:Hrun; [|discriminate].
      pose proof (nki_lifecycle_run_stmts_ncv2_to_ncv3
                    (nki_target_sbuf_bytes TrnNCv2) (nki_target_sbuf_bytes TrnNCv3)
                    [] (nk_body k) trn_lifecycle_init st_s
                    ltac:(cbn; unfold trn1_sbuf_partition_bytes, trn2_sbuf_partition_bytes; lia)
                    Hrun) as Hrun3.
      rewrite Hrun3. exact Hlife. }
  rewrite Hv3. eexists. reflexivity.
Qed.
