(** * Minimal-TCB Atomic NKI Beta 2 AST Printer & Lifecycle Manifest (Layer 2 — Kcert.Emit)

    Single-source-of-truth trusted serializer for AWS Trainium1 ([trn1@v0] / [nc_v2])
    and Trainium2 ([trn2@v0] / [nc_v3]) NKI Beta 2 kernels:
    - Closed typed statement AST ([nki_stmt]) with ZERO raw-string escape
      constructors and ZERO workload-specific identifiers.
    - Every identifier is checked by [nki_valid_identb] (ASCII identifier rules).
    - Direct non-tautological lifecycle extraction ([extract_nki_lifecycle])
      and asymmetric engine-port legality checking ([nki_stmts_ports_legalb])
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

(** ** 2. Strict Identifier, Shape, Architecture & Port Validators *)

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
  | String c rest => nki_ident_startb c && nki_ident_tailb rest
  end.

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

(** ** 4. Non-Tautological Lifecycle Extraction Directly Over Emitted [list nki_stmt] *)

Fixpoint extract_nki_lifecycle_stmt (st : nki_stmt) {struct st} : list trn_lifecycle_op :=
  let fix go (xs : list nki_stmt) {struct xs} : list trn_lifecycle_op :=
    match xs with
    | [] => []
    | s :: rest => app (extract_nki_lifecycle_stmt s) (go rest)
    end in
  match st with
  | NsSbufAlloc bid _ r _ z => [OpSbufAlloc bid r z]
  | NsSbufAllocNd bid _ r _ _ z => [OpSbufAlloc bid r z]
  | NsSbufZero bid _ => [OpSbufZero bid]
  | NsSbufFree bid => [OpSbufFree bid]
  | NsMatmul b _ _ _ false _ => [OpPsumOverwrite b]
  | NsMatmul b _ _ _ true _ => [OpPsumAccum b]
  | NsMatmulLoopStep b _ _ _ _ _ => [OpPsumOverwrite b; OpPsumAccum b]
  | NsTranspose b _ _ _ _ => [OpPsumOverwrite b; OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ false => [OpPsumDrain b TrnVector TrnOpTensorCopy]
  | NsPsumDrain b _ _ true => [OpPsumDrain b TrnScalar (TrnOpActivation TrnPsum TrnSbuf)]
  | NsPsumDrainScaled b _ _ _ => [OpPsumDrain b TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => app (go tb) (go eb)
  | NsMemset _ _ | NsPsumAlloc _ _ _ _ | NsHbmAlloc _ _ _ _ | NsLetIndex _ _
  | NsDmaLoad _ _ | NsDmaStore _ _ | NsSbufCopy _ _
  | NsTensorBinary _ _ _ _ | NsTensorScalar _ _ _ _ _ _
  | NsTensorReduce _ _ _ | NsActivation _ _ _ _ | NsActivationReduce _ _ _ _ _ _ | NsReciprocal _ _ _
  | NsStreamShuffleBcastRow _ _ _ | NsTensorScan _ _ _ _ _ _
  | NsAffineSelectCausal _ _ _ _ _ | NsCoreBarrier _ => []
  end.

Fixpoint extract_nki_lifecycle (stmts : list nki_stmt) : list trn_lifecycle_op :=
  match stmts with
  | [] => []
  | s :: rest => app (extract_nki_lifecycle_stmt s) (extract_nki_lifecycle rest)
  end.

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

Definition nki_kernel_validb (gen : trn_nc_gen) (k : nki_kernel) : bool :=
  nki_valid_identb (nk_name k) &&
  forallb nki_valid_identb (nk_params k) &&
  negb (Nat.eqb (length (nk_return_vars k)) 0) &&
  forallb nki_valid_identb (nk_return_vars k) &&
  nki_lnc_okb gen (nk_lnc_cores k) &&
  forallb nki_stmt_syntax_validb (nk_body k) &&
  nki_stmts_ports_legalb gen (nk_body k) &&
  trn_lifecycle_checkb gen (nki_target_sbuf_bytes gen) trn_lifecycle_init
    (extract_nki_lifecycle (nk_body k)).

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
  nki_lnc_okb gen (nk_lnc_cores k) = true /\
  nki_stmts_ports_legalb gen (nk_body k) = true /\
  trn_lifecycle_checkb gen (nki_target_sbuf_bytes gen) trn_lifecycle_init
    (extract_nki_lifecycle (nk_body k)) = true.
Proof.
  intros gen k Hv.
  unfold nki_kernel_validb in Hv.
  repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[[[[[[_ _] _] _] Hlnc] _] Hports] Hlife].
  auto.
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
  apply nki_kernel_validb_parts in Hv as [Hlnc [Hports _]].
  destruct Hfeat as [Hlnc2 | Hex].
  - rewrite Hlnc2 in Hlnc. discriminate.
  - apply Exists_exists in Hex as [st [Hin Hst]].
    pose proof (nki_stmts_ports_legalb_forall _ _ Hports _ Hin) as Hok.
    exact (nki_stmt_ports_legalb_ncv2_no_trn2 st Hok Hst).
Qed.

Theorem emit_verified_nki_lifecycle_sound : forall target k code manifest,
  emit_verified_nki_kernel target k = Some (code, manifest) ->
  exists gen st',
    nki_target_gen target = Some gen /\
    trn_lifecycle_run gen (nki_target_sbuf_bytes gen) trn_lifecycle_init
      (extract_nki_lifecycle (nk_body k)) = Some st' /\
    trn_lifecycle_inv (nki_target_sbuf_bytes gen) st' /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros target k code manifest Hemit.
  unfold emit_verified_nki_kernel in Hemit.
  destruct (nki_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  destruct (nki_kernel_validb gen k) eqn:Hv; [|discriminate].
  apply nki_kernel_validb_parts in Hv as [_ [_ Hlife]].
  destruct (trn_lifecycle_checkb_sound _ _ _ Hlife) as [st' [Hrun [Hinv Hempty]]].
  exists gen, st'. split; [reflexivity | split; [exact Hrun | split; [exact Hinv | exact Hempty]]].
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
  apply nki_kernel_validb_parts in Hv as [_ [Hports _]].
  exists gen. split; [reflexivity | exact Hports].
Qed.
