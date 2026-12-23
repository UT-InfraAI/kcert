(** * Verified Rocq [scf.for] source AST binders for unified Tile compilation.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals].

    Closes the coarse op-presence ([has_op]) soundness hole by extracting
    dimensions, buffer roles, affine indexing, [iter_args] reduction folds,
    and canonical scalar expression DAGs directly from KCert's decoded
    [StructuredIR] and [PipelineProgram]:
    1. [BoundContraction] — 2D/3D/4D GEMM, transposed LHS/RHS, BF16/FP8/F32,
       batched BMM, flattened batched / GQA head-group contractions, optional
       causal/triangular masking, and post-dot scalar epilogue.
    2. [BoundRowReduce] — Row-wise norms (sum-of-squares / mean + inter-loop
       combiner + scaling/weight, optional residual add) and 2-pass Softmax
       (max fold + sum-exp fold + normalization).
    3. [BoundElementwiseDag] — 1D/2D independent elementwise loops with
       arbitrary straight-line [bound_scalar_dag], split-half paired loads &
       stores (RoPE), and 1..K provably pairwise-disjoint output stores
       (SiLU, RoPE, 3-output AdamW, residual add, SwiGLU).
    4. [BoundAffineScan] — Independent outer loops + inner sequential
       [iter_args] affine recurrence [h' = a_t * h + b_t] with carry-free
       [a_t, b_t] (Mamba selective scan, single-state or multi-state).
    5. [bind_scf_pipeline_slice] — Multi-stage [@pipeline] slice binder
       checking [pipeline_program_wfb], buffer extent/element compatibility,
       non-aliasing via [buffers_disjointb], and producer->consumer edges. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  NormalizedStructured NormalizedDeclarations PipelineProgram
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.tile Require Import TileScalarDag.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Helper: extracting buffer reads / conversions *)

Definition unwrap_load_expr (e : bound_scalar_expr)
    : option (nat * floating_format * index_expr) :=
  match e with
  | SELoad buf Binary32 idx => Some (buf, Binary32, idx)
  | SEConvert src Binary32 false (SELoad buf fmt idx) =>
      if floating_format_eqb src fmt then
        match fmt with
        | BFloat16 | Binary16 | Float8E4M3FN | Float8E5M2 => Some (buf, fmt, idx)
        | Binary32 => None
        end
      else None
  | _ => None
  end.

Definition unwrap_store_val (out_fmt : floating_format) (e : bound_scalar_expr)
    : option bound_scalar_expr :=
  match out_fmt with
  | Binary32 => Some e
  | _ =>
      match e with
      | SEConvert Binary32 dst _ inner =>
          if floating_format_eqb dst out_fmt then Some inner else None
      | _ => None
      end
  end.

(** ** 2. Binder 1: [BoundContraction] *)

Inductive contraction_mask_kind :=
  | CMaskNone
  | CMaskCausalLower (fill_bits : Z)
  | CMaskUpper (fill_bits : Z).

Record bound_contraction := {
  bc_batch : Z;
  bc_n_q_heads : Z;
  bc_n_kv_heads : Z;
  bc_group_ratio : Z;
  bc_m : Z;
  bc_n : Z;
  bc_k : Z;
  bc_lhs_buf : nat;
  bc_rhs_buf : nat;
  bc_out_buf : nat;
  bc_lhs_dtype : floating_format;
  bc_rhs_dtype : floating_format;
  bc_out_dtype : floating_format;
  bc_lhs_transposed : bool;
  bc_rhs_transposed : bool;
  bc_uses_fma : bool;
  bc_mask : contraction_mask_kind;
  bc_epilogue : bound_scalar_dag;
  bc_dot_id : nat;
  bc_epilogue_extra_reads : list nat;
}.

(** Match the K-fold update expression: [fma(x, y, acc)] or [acc + x * y]. *)
Definition match_dot_update (acc_id : nat) (e : bound_scalar_expr)
    : option (bool * bound_scalar_expr * bound_scalar_expr) :=
  match e with
  | SEFma x y (SECarry a) =>
      if Nat.eqb a acc_id then Some (true, x, y) else None
  | SEBinary BinAdd (SECarry a) (SEBinary BinMul x y) =>
      if Nat.eqb a acc_id then Some (false, x, y) else None
  | SEBinary BinAdd (SEBinary BinMul x y) (SECarry a) =>
      if Nat.eqb a acc_id then Some (false, x, y) else None
  | _ => None
  end.

(** Detect optional causal/triangular masking on row/col loop variables. *)
Definition idx_is_row_var (row_var : nat) (m_inner_opt : option Z) (e : index_expr) : bool :=
  affine_matches e (0, [(AtomVar row_var, 1)]) ||
  match m_inner_opt with
  | Some mi => affine_matches e (0, [(AtomRem row_var mi, 1)])
  | None => false
  end.

Definition detect_mask_in_expr (row_var col_var : nat) (m_inner_opt : option Z)
    (e : bound_scalar_expr) : contraction_mask_kind :=
  let inner := match e with SEConvert _ _ _ x => x | _ => e end in
  match inner with
  | SESelect (BECmpI pred lhs rhs) yes no =>
      let col_l := affine_matches lhs (0, [(AtomVar col_var, 1)]) in
      let row_r := idx_is_row_var row_var m_inner_opt rhs in
      let row_l := idx_is_row_var row_var m_inner_opt lhs in
      let col_r := affine_matches rhs (0, [(AtomVar col_var, 1)]) in
      match pred, yes, no with
      | ULe, _, SEConstF Binary32 fill =>
          if col_l && row_r then CMaskCausalLower fill
          else if row_l && col_r then CMaskUpper fill
          else CMaskNone
      | UGe, _, SEConstF Binary32 fill =>
          if row_l && col_r then CMaskCausalLower fill
          else if col_l && row_r then CMaskUpper fill
          else CMaskNone
      | UGt, SEConstF Binary32 fill, _ =>
          if col_l && row_r then CMaskCausalLower fill
          else if row_l && col_r then CMaskUpper fill
          else CMaskNone
      | ULt, SEConstF Binary32 fill, _ =>
          if row_l && col_r then CMaskCausalLower fill
          else if col_l && row_r then CMaskUpper fill
          else CMaskNone
      | _, _, _ => CMaskNone
      end
  | _ => CMaskNone
  end.

(** Infer flattened batch or GQA structure from RHS affine index in a 2-loop nest. *)
Inductive flat2d_batch_mode :=
  | Flat2DPlain
  | Flat2DBatched (m_inner : Z) (b_count : Z)
  | Flat2DGqa (m_inner : Z) (group_ratio : Z) (n_q_heads : Z) (n_kv_heads : Z).

Definition infer_flat2d_mode (r_var : nat) (r_bound k_bound n_bound : Z) (b_idx : index_expr)
    : flat2d_batch_mode :=
  match index_expr_to_affine b_idx with
  | None => Flat2DPlain
  | Some (_, terms) =>
      let kn := k_bound * n_bound in
      match find (fun '(at0, coeff) =>
        Z.eqb coeff kn &&
        match at0 with
        | AtomDiv v d => Nat.eqb v r_var && (0 <? d)
        | AtomDivDiv v d1 d2 => Nat.eqb v r_var && (0 <? d1) && (0 <? d2)
        | _ => false
        end) terms with
      | Some (AtomDiv _ mi, _) =>
          if (0 <? mi) && (r_bound mod mi =? 0) && (0 <? r_bound / mi)
          then Flat2DBatched mi (r_bound / mi)
          else Flat2DPlain
      | Some (AtomDivDiv _ mi g, _) =>
          let nqh := r_bound / mi in
          if (0 <? mi) && (0 <? g) && (r_bound mod mi =? 0) &&
             (0 <? nqh) && (nqh mod g =? 0) && (0 <? nqh / g)
          then Flat2DGqa mi g nqh (nqh / g)
          else Flat2DPlain
      | _ => Flat2DPlain
      end
  end.

(** Match LHS/RHS/OUT indices for a 2-loop contraction (plain, flattened batched, or flattened GQA). *)
Definition match_2d_contraction_indices
    (r_var c_var k_var : nat) (r_bound n_bound k_bound : Z)
    (a_idx b_idx c_idx : index_expr)
    : option (Z * Z * Z * Z * Z * bool * bool * option Z) :=
  (* Returns (batch, n_q_heads, n_kv_heads, group_ratio, m_eff, lhs_t, rhs_t, m_inner_opt) *)
  let mode := infer_flat2d_mode r_var r_bound k_bound n_bound b_idx in
  match mode with
  | Flat2DPlain =>
      let c_ok := affine_matches c_idx (0, [(AtomVar r_var, n_bound); (AtomVar c_var, 1)]) in
      let lhs_nt := affine_matches a_idx (0, [(AtomVar r_var, k_bound); (AtomVar k_var, 1)]) in
      let lhs_t := affine_matches a_idx (0, [(AtomVar k_var, r_bound); (AtomVar r_var, 1)]) in
      let rhs_nt := affine_matches b_idx (0, [(AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
      let rhs_t := affine_matches b_idx (0, [(AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
      if c_ok && (lhs_nt || lhs_t) && (rhs_nt || rhs_t) then
        Some (1, 1, 1, 1, r_bound, negb lhs_nt, negb rhs_nt, None)
      else None
  | Flat2DBatched mi bc =>
      let c_ok :=
        affine_matches c_idx (0, [(AtomVar r_var, n_bound); (AtomVar c_var, 1)]) ||
        affine_matches c_idx (0, [(AtomDiv r_var mi, mi * n_bound); (AtomRem r_var mi, n_bound); (AtomVar c_var, 1)]) in
      let lhs_nt :=
        affine_matches a_idx (0, [(AtomVar r_var, k_bound); (AtomVar k_var, 1)]) ||
        affine_matches a_idx (0, [(AtomDiv r_var mi, mi * k_bound); (AtomRem r_var mi, k_bound); (AtomVar k_var, 1)]) in
      let lhs_t :=
        affine_matches a_idx (0, [(AtomDiv r_var mi, mi * k_bound); (AtomVar k_var, mi); (AtomRem r_var mi, 1)]) in
      let rhs_nt :=
        affine_matches b_idx (0, [(AtomDiv r_var mi, k_bound * n_bound); (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
      let rhs_t :=
        affine_matches b_idx (0, [(AtomDiv r_var mi, k_bound * n_bound); (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
      if c_ok && (lhs_nt || lhs_t) && (rhs_nt || rhs_t) then
        Some (bc, 1, 1, 1, mi, negb lhs_nt, negb rhs_nt, Some mi)
      else None
  | Flat2DGqa mi g nqh nkvh =>
      let c_ok :=
        affine_matches c_idx (0, [(AtomVar r_var, n_bound); (AtomVar c_var, 1)]) ||
        affine_matches c_idx (0, [(AtomDiv r_var mi, mi * n_bound); (AtomRem r_var mi, n_bound); (AtomVar c_var, 1)]) in
      let lhs_nt :=
        affine_matches a_idx (0, [(AtomVar r_var, k_bound); (AtomVar k_var, 1)]) ||
        affine_matches a_idx (0, [(AtomDiv r_var mi, mi * k_bound); (AtomRem r_var mi, k_bound); (AtomVar k_var, 1)]) in
      let lhs_t :=
        affine_matches a_idx (0, [(AtomDiv r_var mi, mi * k_bound); (AtomVar k_var, mi); (AtomRem r_var mi, 1)]) in
      let rhs_nt :=
        affine_matches b_idx (0, [(AtomDivDiv r_var mi g, k_bound * n_bound); (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
      let rhs_t :=
        affine_matches b_idx (0, [(AtomDivDiv r_var mi g, k_bound * n_bound); (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
      if c_ok && (lhs_nt || lhs_t) && (rhs_nt || rhs_t) then
        Some (1, nqh, nkvh, g, mi, negb lhs_nt, negb rhs_nt, Some mi)
      else None
  end.

(** Infer GQA group ratio in a 3-loop nest [(b_var, r_var, c_var)]. *)
Definition infer_3d_gqa_ratio (b_var : nat) (b_bound k_bound n_bound : Z) (b_idx : index_expr)
    : option (Z * Z * Z) :=
  (* Returns (n_q_heads, n_kv_heads, group_ratio) if [AtomDiv b_var g] has coeff [k*n]. *)
  match index_expr_to_affine b_idx with
  | None => None
  | Some (_, terms) =>
      let kn := k_bound * n_bound in
      match find (fun '(at0, coeff) =>
        Z.eqb coeff kn &&
        match at0 with
        | AtomDiv v d => Nat.eqb v b_var && (0 <? d)
        | _ => false
        end) terms with
      | Some (AtomDiv _ g, _) =>
          if (0 <? g) && (b_bound mod g =? 0) && (0 <? b_bound / g)
          then Some (b_bound, b_bound / g, g)
          else None
      | _ => None
      end
  end.

Definition match_3d_contraction_indices
    (b_var r_var c_var k_var : nat) (b_bound m_bound n_bound k_bound : Z)
    (a_idx b_idx c_idx : index_expr)
    : option (Z * Z * Z * Z * Z * bool * bool * option Z) :=
  let c_ok := affine_matches c_idx (0, [(AtomVar b_var, m_bound * n_bound); (AtomVar r_var, n_bound); (AtomVar c_var, 1)]) in
  let lhs_nt := affine_matches a_idx (0, [(AtomVar b_var, m_bound * k_bound); (AtomVar r_var, k_bound); (AtomVar k_var, 1)]) in
  let lhs_t := affine_matches a_idx (0, [(AtomVar b_var, m_bound * k_bound); (AtomVar k_var, m_bound); (AtomVar r_var, 1)]) in
  if c_ok && (lhs_nt || lhs_t) then
    match infer_3d_gqa_ratio b_var b_bound k_bound n_bound b_idx with
    | Some (nqh, nkvh, g) =>
        let rhs_nt := affine_matches b_idx (0, [(AtomDiv b_var g, k_bound * n_bound); (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
        let rhs_t := affine_matches b_idx (0, [(AtomDiv b_var g, k_bound * n_bound); (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
        if rhs_nt || rhs_t then Some (1, nqh, nkvh, g, m_bound, negb lhs_nt, negb rhs_nt, None)
        else None
    | None =>
        let rhs_nt := affine_matches b_idx (0, [(AtomVar b_var, k_bound * n_bound); (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
        let rhs_t := affine_matches b_idx (0, [(AtomVar b_var, k_bound * n_bound); (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
        if rhs_nt || rhs_t then Some (b_bound, 1, 1, 1, m_bound, negb lhs_nt, negb rhs_nt, None)
        else None
    end
  else None.

Definition match_4d_gqa_indices
    (b_var qh_var r_var c_var k_var : nat) (b_bound nqh_bound m_bound n_bound k_bound : Z)
    (a_idx b_idx c_idx : index_expr)
    : option (Z * Z * Z * Z * Z * bool * bool * option Z) :=
  let c_ok := affine_matches c_idx
    (0, [(AtomVar b_var, nqh_bound * m_bound * n_bound); (AtomVar qh_var, m_bound * n_bound);
         (AtomVar r_var, n_bound); (AtomVar c_var, 1)]) in
  let lhs_nt := affine_matches a_idx
    (0, [(AtomVar b_var, nqh_bound * m_bound * k_bound); (AtomVar qh_var, m_bound * k_bound);
         (AtomVar r_var, k_bound); (AtomVar k_var, 1)]) in
  let lhs_t := affine_matches a_idx
    (0, [(AtomVar b_var, nqh_bound * m_bound * k_bound); (AtomVar qh_var, m_bound * k_bound);
         (AtomVar k_var, m_bound); (AtomVar r_var, 1)]) in
  if c_ok && (lhs_nt || lhs_t) then
    match infer_3d_gqa_ratio qh_var nqh_bound k_bound n_bound b_idx with
    | Some (nqh, nkvh, g) =>
        let rhs_nt := affine_matches b_idx
          (0, [(AtomVar b_var, nkvh * k_bound * n_bound); (AtomDiv qh_var g, k_bound * n_bound);
               (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
        let rhs_t := affine_matches b_idx
          (0, [(AtomVar b_var, nkvh * k_bound * n_bound); (AtomDiv qh_var g, k_bound * n_bound);
               (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
        if rhs_nt || rhs_t then Some (b_bound, nqh, nkvh, g, m_bound, negb lhs_nt, negb rhs_nt, None)
        else None
    | None =>
        let rhs_nt := affine_matches b_idx
          (0, [(AtomVar b_var, nqh_bound * k_bound * n_bound); (AtomVar qh_var, k_bound * n_bound);
               (AtomVar k_var, n_bound); (AtomVar c_var, 1)]) in
        let rhs_t := affine_matches b_idx
          (0, [(AtomVar b_var, nqh_bound * k_bound * n_bound); (AtomVar qh_var, k_bound * n_bound);
               (AtomVar c_var, k_bound); (AtomVar k_var, 1)]) in
        if rhs_nt || rhs_t then Some (b_bound, nqh_bound, nqh_bound, 1, m_bound, negb lhs_nt, negb rhs_nt, None)
        else None
    end
  else None.

(** Shared inner K-fold + epilogue/store checker given an index-matcher callback. *)
Definition bind_contraction_inner
    (env_col : sym_env) (r_var c_var : nat) (n_bound : Z)
    (col_tail : structured_region)
    (match_indices : nat -> Z -> index_expr -> index_expr -> index_expr ->
                     option (Z * Z * Z * Z * Z * bool * bool * option Z))
    : option bound_contraction :=
  match col_tail with
  | RegionDo (ForInstruction lo_k hi_k st_k k_var [acc_id] [init_id] [dot_id] [FloatingType Binary32] k_body) after_k =>
      match check_unit_for_bounds env_col lo_k hi_k st_k, se_lookup_float env_col init_id with
      | Some k_bound, Some (SEConstF Binary32 init_raw) =>
          if Z.eqb init_raw fp32_pos_zero then
            let '(k_pre, k_end) := split_straight_region k_body in
            match k_end with
            | RegionEnd YieldExit [yield_id] =>
                let env_k0 := se_bind_float (se_bind_idx env_col k_var (IdxVar k_var)) acc_id (SECarry acc_id) in
                match run_straight_instrs false env_k0 k_pre with
                | Some env_k =>
                    match se_lookup_float env_k yield_id with
                    | Some next_e =>
                        match match_dot_update acc_id next_e with
                        | Some (uses_fma, op1, op2) =>
                            match unwrap_load_expr op1, unwrap_load_expr op2 with
                            | Some (b1, f1, i1), Some (b2, f2, i2) =>
                                let '(epi_pre, epi_end) := split_straight_region after_k in
                                match epi_end with
                                | RegionEnd YieldExit [] =>
                                    let env_epi0 := se_clear_stores (se_bind_float env_col dot_id (SECarry dot_id)) in
                                    match run_straight_instrs true env_epi0 epi_pre with
                                    | Some env_epi =>
                                        match se_stores env_epi with
                                        | [st] =>
                                            let out_buf := ss_buf_pos st in
                                            let out_fmt := ss_buf_fmt st in
                                            let c_idx := ss_idx st in
                                            let try_pair lb lf li rb rf ri :=
                                              match match_indices k_var k_bound li ri c_idx with
                                              | Some (batch, nqh, nkvh, gr, m_eff, lhs_t, rhs_t, mi_opt) =>
                                                  let epi_dag := make_scalar_dag (ss_val st) in
                                                  let extra_reads := bsd_reads epi_dag in
                                                  let mask := detect_mask_in_expr r_var c_var mi_opt (bsd_expr epi_dag) in
                                                  match lookup_param_buf_by_pos (se_bufs env_col) lb,
                                                        lookup_param_buf_by_pos (se_bufs env_col) rb,
                                                        lookup_param_buf_by_pos (se_bufs env_col) out_buf,
                                                        unwrap_store_val out_fmt (ss_val st) with
                                                  | Some pl, Some pr, Some po, Some _ =>
                                                      if (0 <? batch) && (0 <? nqh) && (0 <? nkvh) && (0 <? gr) &&
                                                         (nqh =? gr * nkvh) && (0 <? m_eff) && (0 <? n_bound) && (0 <? k_bound) &&
                                                         negb (Nat.eqb out_buf lb) && negb (Nat.eqb out_buf rb) &&
                                                         negb (nat_inb out_buf extra_reads) &&
                                                         (pbi_extent pl =? batch * nqh * m_eff * k_bound) &&
                                                         (pbi_extent pr =? batch * nkvh * k_bound * n_bound) &&
                                                         (pbi_extent po =? batch * nqh * m_eff * n_bound)
                                                      then
                                                        Some {| bc_batch := batch;
                                                                bc_n_q_heads := nqh;
                                                                bc_n_kv_heads := nkvh;
                                                                bc_group_ratio := gr;
                                                                bc_m := m_eff;
                                                                bc_n := n_bound;
                                                                bc_k := k_bound;
                                                                bc_lhs_buf := lb;
                                                                bc_rhs_buf := rb;
                                                                bc_out_buf := out_buf;
                                                                bc_lhs_dtype := lf;
                                                                bc_rhs_dtype := rf;
                                                                bc_out_dtype := out_fmt;
                                                                bc_lhs_transposed := lhs_t;
                                                                bc_rhs_transposed := rhs_t;
                                                                bc_uses_fma := uses_fma;
                                                                bc_mask := mask;
                                                                bc_epilogue := epi_dag;
                                                                bc_dot_id := dot_id;
                                                                bc_epilogue_extra_reads := extra_reads |}
                                                      else None
                                                  | _, _, _, _ => None
                                                  end
                                              | None => None
                                              end in
                                            match try_pair b1 f1 i1 b2 f2 i2 with
                                            | Some res => Some res
                                            | None => try_pair b2 f2 i2 b1 f1 i1
                                            end
                                        | _ => None
                                        end
                                    | None => None
                                    end
                                | _ => None
                                end
                            | _, _ => None
                            end
                        | None => None
                        end
                    | None => None
                    end
                | None => None
                end
            | _ => None
            end
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition bind_contraction (params : list (nat * runtime_type)) (body : structured_region)
    : option bound_contraction :=
  let '(root_pre, root_tail) := split_straight_region body in
  match run_straight_instrs false (empty_sym_env params) root_pre, root_tail with
  | Some env0, RegionDo (ForInstruction lo1 hi1 st1 v1 [] [] [] [] body1) (RegionEnd ReturnExit []) =>
      match check_unit_for_bounds env0 lo1 hi1 st1 with
      | None => None
      | Some b1 =>
          let '(pre1, tail1) := split_straight_region body1 in
          match run_straight_instrs false (se_bind_idx env0 v1 (IdxVar v1)) pre1, tail1 with
          | Some env1, RegionDo (ForInstruction lo2 hi2 st2 v2 [] [] [] [] body2) (RegionEnd YieldExit []) =>
              match check_unit_for_bounds env1 lo2 hi2 st2 with
              | None => None
              | Some b2 =>
                  let '(pre2, tail2) := split_straight_region body2 in
                  match run_straight_instrs false (se_bind_idx env1 v2 (IdxVar v2)) pre2 with
                  | None => None
                  | Some env2 =>
                      (* Try 2-loop (v1=r, v2=c) first *)
                      match bind_contraction_inner env2 v1 v2 b2 tail2
                              (fun kv kb => match_2d_contraction_indices v1 v2 kv b1 b2 kb) with
                      | Some res => Some res
                      | None =>
                          (* Try 3-loop (v1=b, v2=r, v3=c) or 4-loop (v1=b, v2=qh, v3=r, v4=c) *)
                          match tail2 with
                          | RegionDo (ForInstruction lo3 hi3 st3 v3 [] [] [] [] body3) (RegionEnd YieldExit []) =>
                              match check_unit_for_bounds env2 lo3 hi3 st3 with
                              | None => None
                              | Some b3 =>
                                  let '(pre3, tail3) := split_straight_region body3 in
                                  match run_straight_instrs false (se_bind_idx env2 v3 (IdxVar v3)) pre3 with
                                  | None => None
                                  | Some env3 =>
                                      match bind_contraction_inner env3 v2 v3 b3 tail3
                                              (fun kv kb => match_3d_contraction_indices v1 v2 v3 kv b1 b2 b3 kb) with
                                      | Some res => Some res
                                      | None =>
                                          match tail3 with
                                          | RegionDo (ForInstruction lo4 hi4 st4 v4 [] [] [] [] body4) (RegionEnd YieldExit []) =>
                                              match check_unit_for_bounds env3 lo4 hi4 st4 with
                                              | None => None
                                              | Some b4 =>
                                                  let '(pre4, tail4) := split_straight_region body4 in
                                                  match run_straight_instrs false (se_bind_idx env3 v4 (IdxVar v4)) pre4 with
                                                  | Some env4 =>
                                                      bind_contraction_inner env4 v3 v4 b4 tail4
                                                        (fun kv kb => match_4d_gqa_indices v1 v2 v3 v4 kv b1 b2 b3 b4 kb)
                                                  | None => None
                                                  end
                                              end
                                          | _ => None
                                          end
                                      end
                                  end
                              end
                          | _ => None
                          end
                      end
                  end
              end
          | _, _ => None
          end
      end
  | _, _ => None
  end.

(** ** 3. Binder 2: [BoundRowReduce] *)

Inductive row_reduce_kind :=
  | RowNormSumSq
  | RowNormSum
  | RowSoftmax.

Record bound_row_reduce := {
  brr_kind : row_reduce_kind;
  brr_m : Z;
  brr_n : Z;
  brr_input_buf : nat;
  brr_residual_buf : option nat;
  brr_weight_buf : option nat;
  brr_out_buf : nat;
  brr_residual_out_buf : option nat;
  brr_input_dtype : floating_format;
  brr_out_dtype : floating_format;
  brr_scale_bits : option Z;
  brr_eps_bits : option Z;
  brr_combiner : option bound_scalar_dag;
  brr_apply_dag : bound_scalar_dag;
}.

Definition row_col_affine (r_var c_var : nat) (n_bound : Z) : affine_linear :=
  (0, [(AtomVar r_var, n_bound); (AtomVar c_var, 1)]).

Definition extract_row_elem (r_var c_var : nat) (n_bound : Z) (e : bound_scalar_expr)
    : option (nat * floating_format * option nat) :=
  let rc := row_col_affine r_var c_var n_bound in
  match unwrap_load_expr e with
  | Some (b, fmt, idx) =>
      if affine_matches idx rc then Some (b, fmt, None) else None
  | None =>
      match e with
      | SEBinary BinAdd e1 e2 =>
          match unwrap_load_expr e1, unwrap_load_expr e2 with
          | Some (b1, f1, i1), Some (b2, f2, i2) =>
              if affine_matches i1 rc && affine_matches i2 rc &&
                 floating_format_eqb f1 f2 && negb (Nat.eqb b1 b2)
              then Some (b1, f1, Some b2) else None
          | _, _ => None
          end
      | _ => None
      end
  end.

Definition extract_scaled_row_elem (r_var c_var : nat) (n_bound : Z) (e : bound_scalar_expr)
    : option (nat * floating_format * option Z) :=
  let rc := row_col_affine r_var c_var n_bound in
  match unwrap_load_expr e with
  | Some (b, fmt, idx) =>
      if affine_matches idx rc then Some (b, fmt, None) else None
  | None =>
      match e with
      | SEBinary BinMul x (SEConstF Binary32 s)
      | SEBinary BinMul (SEConstF Binary32 s) x =>
          match unwrap_load_expr x with
          | Some (b, fmt, idx) =>
              if affine_matches idx rc then Some (b, fmt, Some s) else None
          | None => None
          end
      | _ => None
      end
  end.

Fixpoint extract_eps_bits (e : bound_scalar_expr) : option Z :=
  match e with
  | SEUnary UnaryRsqrt x | SEUnary UnarySqrt x | SEUnary UnaryRecip x => extract_eps_bits x
  | SEBinary BinAdd _ (SEConstF Binary32 eps) => Some eps
  | SEBinary BinAdd (SEConstF Binary32 eps) _ => Some eps
  | SEBinary _ a b =>
      match extract_eps_bits a with Some eps => Some eps | None => extract_eps_bits b end
  | _ => None
  end.

Fixpoint find_weight_buf_in_expr (c_var : nat) (e : bound_scalar_expr) : option nat :=
  match e with
  | SELoad buf _ idx =>
      if affine_matches idx (0, [(AtomVar c_var, 1)]) then Some buf else None
  | SEConvert _ _ _ x | SEUnary _ x => find_weight_buf_in_expr c_var x
  | SEBinary _ a b =>
      match find_weight_buf_in_expr c_var a with Some w => Some w | None => find_weight_buf_in_expr c_var b end
  | SEFma a b c =>
      match find_weight_buf_in_expr c_var a with
      | Some w => Some w
      | None => match find_weight_buf_in_expr c_var b with Some w => Some w | None => find_weight_buf_in_expr c_var c end
      end
  | SESelect _ y n =>
      match find_weight_buf_in_expr c_var y with Some w => Some w | None => find_weight_buf_in_expr c_var n end
  | _ => None
  end.

Definition last_float_def_id (instrs : list structured_instruction) : option nat :=
  fold_left (fun acc i =>
    match i with
    | FloatingInstruction id _ _ => Some id
    | _ => acc
    end) instrs None.

Definition bind_row_norm
    (env_r : sym_env) (r_var : nat) (m_bound : Z)
    (loop1 : structured_instruction) (after1 : structured_region)
    : option bound_row_reduce :=
  match loop1 with
  | ForInstruction lo1 hi1 st1 c1 [acc1] [init1] [res1] [FloatingType Binary32] body1 =>
      match check_unit_for_bounds env_r lo1 hi1 st1, se_lookup_float env_r init1 with
      | Some n_bound, Some (SEConstF Binary32 init_raw) =>
          if Z.eqb init_raw fp32_pos_zero then
            let '(b1_pre, b1_end) := split_straight_region body1 in
            match b1_end with
            | RegionEnd YieldExit [y1_id] =>
                let env1_0 := se_bind_float (se_bind_idx env_r c1 (IdxVar c1)) acc1 (SECarry acc1) in
                match run_straight_instrs false env1_0 b1_pre with
                | Some env1 =>
                    match se_lookup_float env1 y1_id with
                    | Some y1_e =>
                        let matched_red :=
                          match y1_e with
                          | SEBinary BinAdd (SECarry a) term
                          | SEBinary BinAdd term (SECarry a) =>
                              if Nat.eqb a acc1 then
                                match term with
                                | SEBinary BinMul v1 v2 =>
                                    if bound_scalar_expr_eqb v1 v2 then Some (RowNormSumSq, v1)
                                    else Some (RowNormSum, term)
                                | _ => Some (RowNormSum, term)
                                end
                              else None
                          | SEFma v1 v2 (SECarry a) =>
                              if Nat.eqb a acc1 && bound_scalar_expr_eqb v1 v2
                              then Some (RowNormSumSq, v1) else None
                          | _ => None
                          end in
                        match matched_red with
                        | Some (kind, val_e) =>
                            match extract_row_elem r_var c1 n_bound val_e with
                            | Some (in_buf, in_fmt, res_buf_opt) =>
                                let '(mid_pre, mid_tail) := split_straight_region after1 in
                                let env_mid0 := se_bind_float env_r res1 (SECarry res1) in
                                match run_straight_instrs false env_mid0 mid_pre, mid_tail with
                                | Some env_mid, RegionDo (ForInstruction lo2 hi2 st2 c2 [] [] [] [] body2) (RegionEnd YieldExit []) =>
                                    match check_unit_for_bounds env_mid lo2 hi2 st2 with
                                    | Some n2 =>
                                        if Z.eqb n2 n_bound then
                                          let comb_opt :=
                                            match last_float_def_id mid_pre with
                                            | Some cid =>
                                                match se_lookup_float env_mid cid with
                                                | Some ce => Some (cid, make_scalar_dag ce)
                                                | None => None
                                                end
                                            | None => None
                                            end in
                                          let env2_0 :=
                                            let base := se_clear_stores (se_bind_idx env_mid c2 (IdxVar c2)) in
                                            match comb_opt with
                                            | Some (cid, _) => se_bind_float base cid (SECarry cid)
                                            | None => base
                                            end in
                                          let '(b2_pre, b2_end) := split_straight_region body2 in
                                          match b2_end, run_straight_instrs true env2_0 b2_pre with
                                          | RegionEnd YieldExit [], Some env2 =>
                                              let rc2 := row_col_affine r_var c2 n_bound in
                                              let pick_stores :=
                                                match se_stores env2 with
                                                | [st] =>
                                                    if affine_matches (ss_idx st) rc2
                                                    then Some (st, None) else None
                                                | [st1; st2] =>
                                                    if affine_matches (ss_idx st1) rc2 &&
                                                       affine_matches (ss_idx st2) rc2 &&
                                                       negb (Nat.eqb (ss_buf_pos st1) (ss_buf_pos st2))
                                                    then Some (st2, Some (ss_buf_pos st1)) else None
                                                | _ => None
                                                end in
                                              match pick_stores with
                                              | Some (st_out, res_out_opt) =>
                                                  let out_buf := ss_buf_pos st_out in
                                                  let out_fmt := ss_buf_fmt st_out in
                                                  let apply_dag := make_scalar_dag (ss_val st_out) in
                                                  let w_opt := find_weight_buf_in_expr c2 (bsd_expr apply_dag) in
                                                  let comb_dag_opt := option_map snd comb_opt in
                                                  let eps_opt :=
                                                    match comb_dag_opt with
                                                    | Some cd => extract_eps_bits (bsd_expr cd)
                                                    | None => None
                                                    end in
                                                  let alias_ok :=
                                                    negb (Nat.eqb out_buf in_buf) &&
                                                    (match res_buf_opt with Some rb => negb (Nat.eqb out_buf rb) | None => true end) &&
                                                    (match w_opt with Some wb => negb (Nat.eqb out_buf wb) | None => true end) &&
                                                    (match res_out_opt with
                                                     | Some ro => negb (Nat.eqb ro out_buf) && negb (Nat.eqb ro in_buf) &&
                                                                  (match res_buf_opt with Some rb => negb (Nat.eqb ro rb) | None => true end) &&
                                                                  (match w_opt with Some wb => negb (Nat.eqb ro wb) | None => true end)
                                                     | None => true end) &&
                                                    negb (nat_inb out_buf (bsd_reads apply_dag)) in
                                                  let extents_ok :=
                                                    match lookup_param_buf_by_pos (se_bufs env_r) in_buf,
                                                          lookup_param_buf_by_pos (se_bufs env_r) out_buf,
                                                          unwrap_store_val out_fmt (ss_val st_out) with
                                                    | Some pi, Some po, Some _ =>
                                                        (pbi_extent pi =? m_bound * n_bound) &&
                                                        (pbi_extent po =? m_bound * n_bound) &&
                                                        (match res_buf_opt with
                                                         | Some rb => match lookup_param_buf_by_pos (se_bufs env_r) rb with
                                                                      | Some pr => pbi_extent pr =? m_bound * n_bound
                                                                      | None => false end
                                                         | None => true end) &&
                                                        (match w_opt with
                                                         | Some wb => match lookup_param_buf_by_pos (se_bufs env_r) wb with
                                                                      | Some pw => pbi_extent pw =? n_bound
                                                                      | None => false end
                                                         | None => true end) &&
                                                        (match res_out_opt with
                                                         | Some ro => match lookup_param_buf_by_pos (se_bufs env_r) ro with
                                                                      | Some pro => pbi_extent pro =? m_bound * n_bound
                                                                      | None => false end
                                                         | None => true end)
                                                    | _, _, _ => false
                                                    end in
                                                  if (0 <? m_bound) && (0 <? n_bound) && alias_ok && extents_ok then
                                                    Some {| brr_kind := kind;
                                                            brr_m := m_bound;
                                                            brr_n := n_bound;
                                                            brr_input_buf := in_buf;
                                                            brr_residual_buf := res_buf_opt;
                                                            brr_weight_buf := w_opt;
                                                            brr_out_buf := out_buf;
                                                            brr_residual_out_buf := res_out_opt;
                                                            brr_input_dtype := in_fmt;
                                                            brr_out_dtype := out_fmt;
                                                            brr_scale_bits := None;
                                                            brr_eps_bits := eps_opt;
                                                            brr_combiner := comb_dag_opt;
                                                            brr_apply_dag := apply_dag |}
                                                  else None
                                              | None => None
                                              end
                                          | _, _ => None
                                          end
                                        else None
                                    | None => None
                                    end
                                | _, _ => None
                                end
                            | None => None
                            end
                        | None => None
                        end
                    | None => None
                    end
                | None => None
                end
            | _ => None
            end
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition expr_is_softmax_exp (rmax_id : nat) (in_buf : nat) (r_var c_var : nat) (n_bound : Z)
    (e : bound_scalar_expr) : option (option Z) :=
  let rc := row_col_affine r_var c_var n_bound in
  let check_sub_arg arg :=
    match arg with
    | SEBinary BinSub x (SECarry mid) =>
        if Nat.eqb mid rmax_id then
          match extract_scaled_row_elem r_var c_var n_bound x with
          | Some (b, _, sc) => if Nat.eqb b in_buf then Some sc else None
          | None => None
          end
        else None
    | _ => None
    end in
  match e with
  | SEUnary UnaryExp arg => check_sub_arg arg
  | SEUnary (UnaryExpScaled s) arg =>
      match check_sub_arg arg with
      | Some None => Some (Some s)
      | _ => None
      end
  | _ => None
  end.

Definition bind_row_softmax
    (env_r : sym_env) (r_var : nat) (m_bound : Z)
    (loop1 : structured_instruction) (after1 : structured_region)
    : option bound_row_reduce :=
  match loop1 with
  | ForInstruction lo1 hi1 st1 c1 [acc1] [init1] [rmax_id] [FloatingType Binary32] body1 =>
      match check_unit_for_bounds env_r lo1 hi1 st1, se_lookup_float env_r init1 with
      | Some n_bound, Some init1_e =>
          let '(b1_pre, b1_end) := split_straight_region body1 in
          match b1_end with
          | RegionEnd YieldExit [y1_id] =>
              let env1_0 := se_bind_float (se_bind_idx env_r c1 (IdxVar c1)) acc1 (SECarry acc1) in
              match run_straight_instrs false env1_0 b1_pre with
              | Some env1 =>
                  match se_lookup_float env1 y1_id with
                  | Some y1_raw =>
                      let y1_e := normalize_scalar_expr y1_raw in
                      let max_elem :=
                        match y1_e with
                        | SEBinary BinMax v (SECarry a) | SEBinary BinMax (SECarry a) v =>
                            if Nat.eqb a acc1 then Some v else None
                        | _ => None
                        end in
                      match max_elem with
                      | Some val_e =>
                          match extract_scaled_row_elem r_var c1 n_bound val_e with
                          | Some (in_buf, in_fmt, scale1_opt) =>
                              let seed_ok :=
                                match init1_e with
                                | SEConstF Binary32 raw => Z.eqb raw fp32_neg_inf
                                | _ =>
                                    match unwrap_load_expr init1_e with
                                    | Some (sb, _, sidx) =>
                                        Nat.eqb sb in_buf && affine_matches sidx (0, [(AtomVar r_var, n_bound)])
                                    | None => false
                                    end
                                end in
                              if seed_ok then
                                let '(mid1_pre, mid1_tail) := split_straight_region after1 in
                                let env_m1_0 := se_bind_float env_r rmax_id (SECarry rmax_id) in
                                match run_straight_instrs false env_m1_0 mid1_pre, mid1_tail with
                                | Some env_m1, RegionDo (ForInstruction lo2 hi2 st2 c2 [acc2] [init2] [rsum_id] [FloatingType Binary32] body2) after2 =>
                                    match check_unit_for_bounds env_m1 lo2 hi2 st2, se_lookup_float env_m1 init2 with
                                    | Some n2, Some (SEConstF Binary32 init2_raw) =>
                                        if Z.eqb n2 n_bound && Z.eqb init2_raw fp32_pos_zero then
                                          let '(b2_pre, b2_end) := split_straight_region body2 in
                                          match b2_end with
                                          | RegionEnd YieldExit [y2_id] =>
                                              let env2_0 := se_bind_float (se_bind_idx env_m1 c2 (IdxVar c2)) acc2 (SECarry acc2) in
                                              match run_straight_instrs false env2_0 b2_pre with
                                              | Some env2 =>
                                                  match se_lookup_float env2 y2_id with
                                                  | Some y2_raw =>
                                                      let y2_e := normalize_scalar_expr y2_raw in
                                                      let sum_term :=
                                                        match y2_e with
                                                        | SEBinary BinAdd (SECarry a) t | SEBinary BinAdd t (SECarry a) =>
                                                            if Nat.eqb a acc2 then Some t else None
                                                        | _ => None
                                                        end in
                                                      match sum_term with
                                                      | Some exp_t =>
                                                          match expr_is_softmax_exp rmax_id in_buf r_var c2 n_bound exp_t with
                                                          | Some scale2_opt =>
                                                              let '(mid2_pre, mid2_tail) := split_straight_region after2 in
                                                              let env_m2_0 := se_bind_float env_m1 rsum_id (SECarry rsum_id) in
                                                              match run_straight_instrs false env_m2_0 mid2_pre, mid2_tail with
                                                              | Some env_m2, RegionDo (ForInstruction lo3 hi3 st3 c3 [] [] [] [] body3) (RegionEnd YieldExit []) =>
                                                                  match check_unit_for_bounds env_m2 lo3 hi3 st3 with
                                                                  | Some n3 =>
                                                                      if Z.eqb n3 n_bound then
                                                                        let '(b3_pre, b3_end) := split_straight_region body3 in
                                                                        let env3_0 := se_clear_stores (se_bind_idx env_m2 c3 (IdxVar c3)) in
                                                                        match b3_end, run_straight_instrs true env3_0 b3_pre with
                                                                        | RegionEnd YieldExit [], Some env3 =>
                                                                            match se_stores env3 with
                                                                            | [st_out] =>
                                                                                let out_buf := ss_buf_pos st_out in
                                                                                let out_fmt := ss_buf_fmt st_out in
                                                                                let apply_dag := make_scalar_dag (ss_val st_out) in
                                                                                let rc3 := row_col_affine r_var c3 n_bound in
                                                                                let scale_opt :=
                                                                                  match scale2_opt with Some s => Some s | None => scale1_opt end in
                                                                                match lookup_param_buf_by_pos (se_bufs env_r) in_buf,
                                                                                      lookup_param_buf_by_pos (se_bufs env_r) out_buf,
                                                                                      unwrap_store_val out_fmt (ss_val st_out) with
                                                                                | Some pi, Some po, Some _ =>
                                                                                    if (0 <? m_bound) && (0 <? n_bound) &&
                                                                                       affine_matches (ss_idx st_out) rc3 &&
                                                                                       negb (Nat.eqb out_buf in_buf) &&
                                                                                       negb (nat_inb out_buf (bsd_reads apply_dag)) &&
                                                                                       scalar_expr_uses_carry rmax_id (bsd_expr apply_dag) &&
                                                                                       scalar_expr_uses_carry rsum_id (bsd_expr apply_dag) &&
                                                                                       (pbi_extent pi =? m_bound * n_bound) &&
                                                                                       (pbi_extent po =? m_bound * n_bound)
                                                                                    then
                                                                                      Some {| brr_kind := RowSoftmax;
                                                                                              brr_m := m_bound;
                                                                                              brr_n := n_bound;
                                                                                              brr_input_buf := in_buf;
                                                                                              brr_residual_buf := None;
                                                                                              brr_weight_buf := None;
                                                                                              brr_out_buf := out_buf;
                                                                                              brr_residual_out_buf := None;
                                                                                              brr_input_dtype := in_fmt;
                                                                                              brr_out_dtype := out_fmt;
                                                                                              brr_scale_bits := scale_opt;
                                                                                              brr_eps_bits := None;
                                                                                              brr_combiner := None;
                                                                                              brr_apply_dag := apply_dag |}
                                                                                    else None
                                                                                | _, _, _ => None
                                                                                end
                                                                            | _ => None
                                                                            end
                                                                        | _, _ => None
                                                                        end
                                                                      else None
                                                                  | None => None
                                                                  end
                                                              | _, _ => None
                                                              end
                                                          | None => None
                                                          end
                                                      | None => None
                                                      end
                                                  | None => None
                                                  end
                                              | None => None
                                              end
                                          | _ => None
                                          end
                                        else None
                                    | _, _ => None
                                    end
                                | _, _ => None
                                end
                              else None
                          | None => None
                          end
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Definition bind_row_reduce (params : list (nat * runtime_type)) (body : structured_region)
    : option bound_row_reduce :=
  let '(root_pre, root_tail) := split_straight_region body in
  match run_straight_instrs false (empty_sym_env params) root_pre, root_tail with
  | Some env0, RegionDo (ForInstruction lo_r hi_r st_r r_var [] [] [] [] row_body) (RegionEnd ReturnExit []) =>
      match check_unit_for_bounds env0 lo_r hi_r st_r with
      | None => None
      | Some m_bound =>
          let '(row_pre, row_tail) := split_straight_region row_body in
          match run_straight_instrs false (se_bind_idx env0 r_var (IdxVar r_var)) row_pre, row_tail with
          | Some env_r, RegionDo loop1 after1 =>
              match bind_row_softmax env_r r_var m_bound loop1 after1 with
              | Some sm => Some sm
              | None => bind_row_norm env_r r_var m_bound loop1 after1
              end
          | _, _ => None
          end
      end
  | _, _ => None
  end.

(** ** 4. Binder 3: [BoundElementwiseDag] *)

Inductive ew_store_addr :=
  | EwAddrFlat
  | EwAddr2D (stride : Z)
  | EwAddrSplitLo (half : Z)
  | EwAddrSplitHi (half : Z).

Record bound_ew_store := {
  bes_out_buf : nat;
  bes_out_dtype : floating_format;
  bes_addr : ew_store_addr;
  bes_expr : bound_scalar_dag;
}.

Record bound_elementwise_dag := {
  bed_is_2d : bool;
  bed_split_half : bool;
  bed_m : Z;
  bed_n : Z;
  bed_read_bufs : list nat;
  bed_stores : list bound_ew_store;
}.

Definition ew_addr_disjointb (a1 a2 : ew_store_addr) : bool :=
  match a1, a2 with
  | EwAddrSplitLo h1, EwAddrSplitHi h2 => Z.eqb h1 h2 && (0 <? h1)
  | EwAddrSplitHi h1, EwAddrSplitLo h2 => Z.eqb h1 h2 && (0 <? h1)
  | _, _ => false
  end.

Definition ew_stores_disjointb (s1 s2 : bound_ew_store) : bool :=
  negb (Nat.eqb (bes_out_buf s1) (bes_out_buf s2)) ||
  ew_addr_disjointb (bes_addr s1) (bes_addr s2).

Definition ew_stores_disjoint (s1 s2 : bound_ew_store) : Prop :=
  bes_out_buf s1 <> bes_out_buf s2 \/
  exists h, 0 < h /\
    ((bes_addr s1 = EwAddrSplitLo h /\ bes_addr s2 = EwAddrSplitHi h) \/
     (bes_addr s1 = EwAddrSplitHi h /\ bes_addr s2 = EwAddrSplitLo h)).

Lemma ew_stores_disjointb_sound : forall s1 s2,
  ew_stores_disjointb s1 s2 = true -> ew_stores_disjoint s1 s2.
Proof.
  intros s1 s2 H; unfold ew_stores_disjointb, ew_stores_disjoint in *.
  apply Bool.orb_true_iff in H as [Hbuf|Haddr].
  - left; apply Bool.negb_true_iff, Nat.eqb_neq in Hbuf; exact Hbuf.
  - right; unfold ew_addr_disjointb in Haddr.
    destruct (bes_addr s1) as [|st1|h1|h1] eqn:E1;
      destruct (bes_addr s2) as [|st2|h2|h2] eqn:E2; try discriminate.
    + apply Bool.andb_true_iff in Haddr as [Heq Hpos].
      apply Z.eqb_eq in Heq; apply Z.ltb_lt in Hpos; subst h2.
      exists h1; split; [exact Hpos|left; split; reflexivity].
    + apply Bool.andb_true_iff in Haddr as [Heq Hpos].
      apply Z.eqb_eq in Heq; apply Z.ltb_lt in Hpos; subst h2.
      exists h1; split; [exact Hpos|right; split; reflexivity].
Qed.

Fixpoint ew_stores_pairwise_disjointb (xs : list bound_ew_store) : bool :=
  match xs with
  | [] => true
  | s :: rest => forallb (ew_stores_disjointb s) rest && ew_stores_pairwise_disjointb rest
  end.

Definition ew_stores_pairwise_disjoint (xs : list bound_ew_store) : Prop :=
  forall i j s1 s2,
    (i < j)%nat ->
    nth_error xs i = Some s1 ->
    nth_error xs j = Some s2 ->
    ew_stores_disjoint s1 s2.

Lemma ew_stores_pairwise_disjointb_sound : forall xs,
  ew_stores_pairwise_disjointb xs = true -> ew_stores_pairwise_disjoint xs.
Proof.
  induction xs as [|h t IH]; intros H i j s1 s2 Hlt Hi Hj.
  - destruct i; discriminate.
  - cbn in H; apply Bool.andb_true_iff in H as [Hhead Htail].
    destruct i as [|i'], j as [|j']; try lia; cbn in Hi, Hj.
    + injection Hi as <-.
      apply ew_stores_disjointb_sound.
      rewrite forallb_forall in Hhead; apply Hhead; eapply nth_error_In; exact Hj.
    + eapply (IH Htail i' j'); [lia|exact Hi|exact Hj].
Qed.

Definition classify_1d_store (bufs : list param_buf_info) (i_var : nat) (total : Z) (st : sym_store)
    : option bound_ew_store :=
  match lookup_param_buf_by_pos bufs (ss_buf_pos st), unwrap_store_val (ss_buf_fmt st) (ss_val st) with
  | Some pbi, Some _ =>
      if affine_matches (ss_idx st) (0, [(AtomVar i_var, 1)]) && (pbi_extent pbi =? total) then
        Some {| bes_out_buf := ss_buf_pos st;
                bes_out_dtype := ss_buf_fmt st;
                bes_addr := EwAddrFlat;
                bes_expr := make_scalar_dag (ss_val st) |}
      else None
  | _, _ => None
  end.

Definition classify_2d_store (bufs : list param_buf_info) (r_var c_var : nat) (m_bound n_bound : Z)
    (st : sym_store) : option bound_ew_store :=
  match lookup_param_buf_by_pos bufs (ss_buf_pos st), unwrap_store_val (ss_buf_fmt st) (ss_val st) with
  | Some pbi, Some _ =>
      let addr_opt :=
        if affine_matches (ss_idx st) (0, [(AtomVar r_var, n_bound); (AtomVar c_var, 1)]) &&
           (pbi_extent pbi =? m_bound * n_bound) then Some (EwAddr2D n_bound)
        else if affine_matches (ss_idx st) (0, [(AtomVar r_var, 2 * n_bound); (AtomVar c_var, 1)]) &&
                (pbi_extent pbi =? m_bound * (2 * n_bound)) then Some (EwAddrSplitLo n_bound)
        else if affine_matches (ss_idx st) (n_bound, [(AtomVar r_var, 2 * n_bound); (AtomVar c_var, 1)]) &&
                (pbi_extent pbi =? m_bound * (2 * n_bound)) then Some (EwAddrSplitHi n_bound)
        else None in
      match addr_opt with
      | Some addr =>
          Some {| bes_out_buf := ss_buf_pos st;
                  bes_out_dtype := ss_buf_fmt st;
                  bes_addr := addr;
                  bes_expr := make_scalar_dag (ss_val st) |}
      | None => None
      end
  | _, _ => None
  end.

Fixpoint map_option {A B : Type} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f x, map_option f rest with
      | Some y, Some ys => Some (y :: ys)
      | _, _ => None
      end
  end.

Definition finalize_elementwise (is_2d : bool) (m_bound n_bound : Z)
    (stores : list bound_ew_store) : option bound_elementwise_dag :=
  match stores with
  | [] => None
  | _ :: _ =>
      let read_bufs := nat_dedup (flat_map (fun s => bsd_reads (bes_expr s)) stores) in
      let no_alias := forallb (fun s => negb (nat_inb (bes_out_buf s) read_bufs)) stores in
      let split_half := existsb (fun s =>
        match bes_addr s with EwAddrSplitLo _ | EwAddrSplitHi _ => true | _ => false end) stores in
      if (0 <? m_bound) && (0 <? n_bound) && no_alias && ew_stores_pairwise_disjointb stores then
        Some {| bed_is_2d := is_2d;
                bed_split_half := split_half;
                bed_m := m_bound;
                bed_n := n_bound;
                bed_read_bufs := read_bufs;
                bed_stores := stores |}
      else None
  end.

Definition bind_elementwise_dag (params : list (nat * runtime_type)) (body : structured_region)
    : option bound_elementwise_dag :=
  let '(root_pre, root_tail) := split_straight_region body in
  match run_straight_instrs false (empty_sym_env params) root_pre, root_tail with
  | Some env0, RegionDo (ForInstruction lo1 hi1 st1 v1 [] [] [] [] body1) (RegionEnd ReturnExit []) =>
      match check_unit_for_bounds env0 lo1 hi1 st1 with
      | None => None
      | Some b1 =>
          let '(pre1, tail1) := split_straight_region body1 in
          match tail1 with
          | RegionEnd YieldExit [] =>
              (* 1D elementwise loop *)
              match run_straight_instrs true (se_clear_stores (se_bind_idx env0 v1 (IdxVar v1))) pre1 with
              | Some env1 =>
                  match map_option (classify_1d_store (se_bufs env0) v1 b1) (se_stores env1) with
                  | Some stores => finalize_elementwise false 1 b1 stores
                  | None => None
                  end
              | None => None
              end
          | RegionDo (ForInstruction lo2 hi2 st2 v2 [] [] [] [] body2) (RegionEnd YieldExit []) =>
              (* 2D elementwise loop *)
              match run_straight_instrs false (se_bind_idx env0 v1 (IdxVar v1)) pre1 with
              | None => None
              | Some env1 =>
                  match check_unit_for_bounds env1 lo2 hi2 st2 with
                  | None => None
                  | Some b2 =>
                      let '(pre2, tail2) := split_straight_region body2 in
                      match tail2, run_straight_instrs true (se_clear_stores (se_bind_idx env1 v2 (IdxVar v2))) pre2 with
                      | RegionEnd YieldExit [], Some env2 =>
                          match map_option (classify_2d_store (se_bufs env0) v1 v2 b1 b2) (se_stores env2) with
                          | Some stores => finalize_elementwise true b1 b2 stores
                          | None => None
                          end
                      | _, _ => None
                      end
                  end
              end
          | _ => None
          end
      end
  | _, _ => None
  end.

(** ** 5. Binder 4: [BoundAffineScan] *)

Record bound_affine_scan := {
  bas_batch : Z;
  bas_d : Z;
  bas_seq_len : Z;
  bas_state_dim : Z;
  bas_accumulates_out : bool;
  bas_out_buf : nat;
  bas_out_dtype : floating_format;
  bas_init_const : option Z;
  bas_init_buf : option nat;
  bas_a_expr : bound_scalar_dag;
  bas_b_expr : bound_scalar_dag;
  bas_y_expr : bound_scalar_dag;
  bas_carry_id : nat;
  bas_next_state_id : nat;
  bas_read_bufs : list nat;
}.

Definition extract_mul_by_carry (carry_id : nat) (e : bound_scalar_expr)
    : option bound_scalar_expr :=
  match e with
  | SEBinary BinMul a (SECarry c) => if Nat.eqb c carry_id then Some a else None
  | SEBinary BinMul (SECarry c) a => if Nat.eqb c carry_id then Some a else None
  | _ => None
  end.

Definition extract_affine_raw (carry_id : nat) (e : bound_scalar_expr)
    : option (bound_scalar_expr * bound_scalar_expr) :=
  match e with
  | SEFma a (SECarry c) b => if Nat.eqb c carry_id then Some (a, b) else None
  | SEFma (SECarry c) a b => if Nat.eqb c carry_id then Some (a, b) else None
  | SEBinary BinAdd x y =>
      match extract_mul_by_carry carry_id x with
      | Some a => Some (a, y)
      | None =>
          match extract_mul_by_carry carry_id y with
          | Some a => Some (a, x)
          | None => None
          end
      end
  | _ => None
  end.

Definition extract_affine_recurrence (carry_id : nat) (e : bound_scalar_expr)
    : option (bound_scalar_dag * bound_scalar_dag) :=
  match extract_affine_raw carry_id e with
  | Some (a, b) =>
      let a' := normalize_scalar_expr a in
      let b' := normalize_scalar_expr b in
      if negb (scalar_expr_uses_carry carry_id a') && negb (scalar_expr_uses_carry carry_id b') then
        Some ({| bsd_expr := a'; bsd_reads := scalar_expr_read_bufs a' |},
              {| bsd_expr := b'; bsd_reads := scalar_expr_read_bufs b' |})
      else None
  | None => None
  end.

Lemma extract_affine_recurrence_carry_free : forall cid e a_dag b_dag,
  extract_affine_recurrence cid e = Some (a_dag, b_dag) ->
  expr_carry_free cid (bsd_expr a_dag) /\ expr_carry_free cid (bsd_expr b_dag).
Proof.
  intros cid e a_dag b_dag H; unfold extract_affine_recurrence in H.
  destruct (extract_affine_raw cid e) as [[a b]|]; [|discriminate].
  destruct (negb (scalar_expr_uses_carry cid (normalize_scalar_expr a)) &&
            negb (scalar_expr_uses_carry cid (normalize_scalar_expr b))) eqn:Ef; [|discriminate].
  injection H as <- <-; cbn.
  apply Bool.andb_true_iff in Ef as [Ha Hb]; apply Bool.negb_true_iff in Ha, Hb.
  split; apply scalar_expr_uses_carry_sound; assumption.
Qed.

Definition bind_scan_inner
    (env_outer : sym_env) (outer_tail : structured_region)
    (classify_out : nat -> Z -> sym_store -> option (Z * Z * Z * bool))
    : option bound_affine_scan :=
  (* [classify_out t_var l_bound st] returns [(batch, d, state_dim, allow_accum_out)] *)
  match outer_tail with
  | RegionDo (ForInstruction lo_t hi_t st_t t_var [carry_id] [init_id] [_res_id] [FloatingType Binary32] t_body) after_t =>
      match check_unit_for_bounds env_outer lo_t hi_t st_t, se_lookup_float env_outer init_id with
      | Some l_bound, Some init_e =>
          let '(t_pre, t_end) := split_straight_region t_body in
          let '(after_pre, after_end) := split_straight_region after_t in
          match t_end, after_pre, after_end with
          | RegionEnd YieldExit [yield_id], [], RegionEnd YieldExit [] =>
              let env_t0 := se_clear_stores (se_bind_float (se_bind_idx env_outer t_var (IdxVar t_var)) carry_id (SECarry carry_id)) in
              match run_straight_instrs true env_t0 t_pre with
              | Some env_t =>
                  match se_lookup_float env_t yield_id, se_stores env_t with
                  | Some next_e, [st_out] =>
                      match extract_affine_recurrence carry_id next_e, classify_out t_var l_bound st_out with
                      | Some (a_dag, b_dag), Some (batch, d_dim, s_dim, allow_accum) =>
                          let out_buf := ss_buf_pos st_out in
                          let out_fmt := ss_buf_fmt st_out in
                          let y_dag := make_scalar_dag (ss_val st_out) in
                          let init_info :=
                            match init_e with
                            | SEConstF Binary32 raw => Some (Some raw, None, [])
                            | _ =>
                                match unwrap_load_expr init_e with
                                | Some (ib, _, _) => Some (None, Some ib, [ib])
                                | None => None
                                end
                            end in
                          match init_info, unwrap_store_val out_fmt (ss_val st_out) with
                          | Some (init_c, init_b, init_reads), Some _ =>
                              let accum := allow_accum && nat_inb out_buf (bsd_reads y_dag) in
                              let ab_init_reads := nat_dedup (bsd_reads a_dag ++ bsd_reads b_dag ++ init_reads) in
                              let all_pure_reads :=
                                if accum then
                                  filter (fun x => negb (Nat.eqb x out_buf))
                                         (nat_dedup (ab_init_reads ++ bsd_reads y_dag))
                                else nat_dedup (ab_init_reads ++ bsd_reads y_dag) in
                              let alias_ok :=
                                negb (nat_inb out_buf ab_init_reads) &&
                                (if accum then true else negb (nat_inb out_buf (bsd_reads y_dag))) in
                              if (0 <? batch) && (0 <? d_dim) && (0 <? l_bound) && (0 <? s_dim) && alias_ok then
                                Some {| bas_batch := batch;
                                        bas_d := d_dim;
                                        bas_seq_len := l_bound;
                                        bas_state_dim := s_dim;
                                        bas_accumulates_out := accum;
                                        bas_out_buf := out_buf;
                                        bas_out_dtype := out_fmt;
                                        bas_init_const := init_c;
                                        bas_init_buf := init_b;
                                        bas_a_expr := a_dag;
                                        bas_b_expr := b_dag;
                                        bas_y_expr := y_dag;
                                        bas_carry_id := carry_id;
                                        bas_next_state_id := yield_id;
                                        bas_read_bufs := all_pure_reads |}
                              else None
                          | _, _ => None
                          end
                      | _, _ => None
                      end
                  | _, _ => None
                  end
              | None => None
              end
          | _, _, _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Definition bind_affine_scan (params : list (nat * runtime_type)) (body : structured_region)
    : option bound_affine_scan :=
  let '(root_pre, root_tail) := split_straight_region body in
  match run_straight_instrs false (empty_sym_env params) root_pre, root_tail with
  | Some env0, RegionDo (ForInstruction lo1 hi1 st1 v1 [] [] [] [] body1) (RegionEnd ReturnExit []) =>
      match check_unit_for_bounds env0 lo1 hi1 st1 with
      | None => None
      | Some b1 =>
          let '(pre1, tail1) := split_straight_region body1 in
          match run_straight_instrs false (se_bind_idx env0 v1 (IdxVar v1)) pre1 with
          | None => None
          | Some env1 =>
              (* Try 2-loop (v1=d, inner=t) *)
              match bind_scan_inner env1 tail1 (fun t_var l_bound st =>
                      match lookup_param_buf_by_pos (se_bufs env0) (ss_buf_pos st) with
                      | Some po =>
                          if affine_matches (ss_idx st) (0, [(AtomVar v1, l_bound); (AtomVar t_var, 1)]) &&
                             (pbi_extent po =? b1 * l_bound)
                          then Some (1, b1, 1, false) else None
                      | None => None
                      end) with
              | Some res => Some res
              | None =>
                  (* Try 3-loop: either (v1=batch, v2=d, t) or (v1=d, v2=s, t) *)
                  match tail1 with
                  | RegionDo (ForInstruction lo2 hi2 st2 v2 [] [] [] [] body2) (RegionEnd YieldExit []) =>
                      match check_unit_for_bounds env1 lo2 hi2 st2 with
                      | None => None
                      | Some b2 =>
                          let '(pre2, tail2) := split_straight_region body2 in
                          match run_straight_instrs false (se_bind_idx env1 v2 (IdxVar v2)) pre2 with
                          | None => None
                          | Some env2 =>
                              bind_scan_inner env2 tail2 (fun t_var l_bound st =>
                                match lookup_param_buf_by_pos (se_bufs env0) (ss_buf_pos st) with
                                | Some po =>
                                    if affine_matches (ss_idx st) (0, [(AtomVar v1, b2 * l_bound); (AtomVar v2, l_bound); (AtomVar t_var, 1)]) &&
                                       (pbi_extent po =? b1 * b2 * l_bound)
                                    then Some (b1, b2, 1, false)
                                    else if affine_matches (ss_idx st) (0, [(AtomVar v1, l_bound); (AtomVar t_var, 1)]) &&
                                            (pbi_extent po =? b1 * l_bound)
                                    then Some (1, b1, b2, true)
                                    else None
                                | None => None
                                end)
                          end
                      end
                  | _ => None
                  end
              end
          end
      end
  | _, _ => None
  end.

(** ** 6. Unified Stage Binder ([bind_scf_stage]) *)

Inductive bound_scf_stage :=
  | BoundContraction (c : bound_contraction)
  | BoundRowReduce (r : bound_row_reduce)
  | BoundElementwiseDag (e : bound_elementwise_dag)
  | BoundAffineScan (s : bound_affine_scan).

Definition bind_scf_stage_body (params : list (nat * runtime_type)) (body : structured_region)
    : option bound_scf_stage :=
  match bind_contraction params body with
  | Some c => Some (BoundContraction c)
  | None =>
      match bind_row_reduce params body with
      | Some r => Some (BoundRowReduce r)
      | None =>
          match bind_affine_scan params body with
          | Some s => Some (BoundAffineScan s)
          | None =>
              match bind_elementwise_dag params body with
              | Some e => Some (BoundElementwiseDag e)
              | None => None
              end
          end
      end
  end.

Definition bind_scf_stage (fn : decoded_function) : option bound_scf_stage :=
  bind_scf_stage_body (decoded_function_parameters fn)
    (decoded_body (decoded_function_region fn)).

Definition bind_normalized_scf_stage (iw : index_width) (nf : normalized_function)
    : option bound_scf_stage :=
  match decode_normalized_function iw nf with
  | Some fn => bind_scf_stage fn
  | None => None
  end.

(** Parameter-position read and write buffer sets of a bound stage. *)
Definition stage_read_params (st : bound_scf_stage) : list nat :=
  match st with
  | BoundContraction c =>
      nat_dedup (bc_lhs_buf c :: bc_rhs_buf c :: bc_epilogue_extra_reads c)
  | BoundRowReduce r =>
      nat_dedup (brr_input_buf r ::
        (match brr_residual_buf r with Some b => [b] | None => [] end) ++
        (match brr_weight_buf r with Some w => [w] | None => [] end))
  | BoundElementwiseDag e => bed_read_bufs e
  | BoundAffineScan s => bas_read_bufs s
  end.

Definition stage_write_params (st : bound_scf_stage) : list nat :=
  match st with
  | BoundContraction c => [bc_out_buf c]
  | BoundRowReduce r =>
      brr_out_buf r :: match brr_residual_out_buf r with Some ro => [ro] | None => [] end
  | BoundElementwiseDag e => nat_dedup (map bes_out_buf (bed_stores e))
  | BoundAffineScan s => [bas_out_buf s]
  end.

(** ** 7. Multi-Stage [@pipeline] Slice Binder ([bind_scf_pipeline_slice]) *)

Record pipeline_buffer_edge := {
  pbe_producer_stage : nat;
  pbe_consumer_stage : nat;
  pbe_buffer_id : nat;
  pbe_is_internal : bool;
}.

Record bound_pipeline_stage := {
  bps_stage_index : nat;
  bps_stage_id : string;
  bps_symbol : string;
  bps_bound : bound_scf_stage;
  bps_arg_bufs : list (nat * nat);
  bps_read_bufs : list nat;
  bps_write_bufs : list nat;
  bps_incoming_edges : list pipeline_buffer_edge;
}.

Definition buffer_is_internal_in (prog : pipeline_program) (buf_id : nat) : bool :=
  match resolve_buffer (pp_buffers prog) buf_id with
  | Some rb => rb_is_internal rb
  | None => false
  end.

Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Nat.eqb x y && list_nat_eqb xs ys
  | _, _ => false
  end.

Definition slice_contiguousb (prog : pipeline_program) (slice_ids : list nat) : bool :=
  match slice_ids with
  | [] => false
  | s0 :: _ =>
      list_nat_eqb slice_ids (seq s0 (List.length slice_ids)) &&
      (s0 + List.length slice_ids <=? List.length (pp_stages prog))%nat
  end.

Definition lookup_decoded_func (funcs : list decoded_function) (sym : string)
    : option decoded_function :=
  find (fun f => String.eqb (decoded_function_symbol f) sym) funcs.

Fixpoint check_stage_buf_compat_aux (prog : pipeline_program) (pos : nat)
    (args : list pipeline_stage_arg) (params : list (nat * runtime_type))
    : option (list (nat * nat)) :=
  match args, params with
  | [], [] => Some []
  | StageBufferArg bid :: arest, (_, FloatingMemrefType fmt cs) :: prest =>
      match iteration_view_shape (FloatingMemrefType fmt cs),
            resolve_buffer (pp_buffers prog) bid,
            check_stage_buf_compat_aux prog (S pos) arest prest with
      | Some (w, ext), Some rb, Some tail =>
          if storage_eqb w (floating_format_storage fmt) &&
             storage_eqb (rb_elem rb) (floating_format_storage fmt) &&
             Z.eqb (rb_len rb) ext
          then Some ((pos, bid) :: tail)
          else None
      | _, _, _ => None
      end
  | StageIndexArg _ :: arest, (_, ScalarType Index) :: prest =>
      check_stage_buf_compat_aux prog (S pos) arest prest
  | StageFloatArg _ :: arest, (_, FloatingType _) :: prest =>
      check_stage_buf_compat_aux prog (S pos) arest prest
  | _, _ => None
  end.

Definition lookup_arg_buf (arg_bufs : list (nat * nat)) (pos : nat) : option nat :=
  env_find arg_bufs pos.

Definition map_params_to_bufs (arg_bufs : list (nat * nat)) (ps : list nat) : option (list nat) :=
  option_map nat_dedup (map_option (lookup_arg_buf arg_bufs) ps).

Fixpoint bufs_pairwise_disjointb (prog : pipeline_program) (bs : list nat) : bool :=
  match bs with
  | [] => true
  | b :: rest => forallb (buffers_disjointb prog b) rest && bufs_pairwise_disjointb prog rest
  end.

Definition stage_rw_disjointb (prog : pipeline_program) (wbufs rbufs : list nat) : bool :=
  forallb (fun wb => forallb (fun rb => buffers_disjointb prog wb rb) rbufs) wbufs &&
  bufs_pairwise_disjointb prog wbufs.

Definition edges_from_prev (prog : pipeline_program) (prev_idx curr_idx : nat)
    (prev_writes curr_reads : list nat) : list pipeline_buffer_edge :=
  flat_map (fun rb =>
    if existsb (fun wb => negb (buffers_disjointb prog wb rb)) prev_writes then
      [{| pbe_producer_stage := prev_idx;
          pbe_consumer_stage := curr_idx;
          pbe_buffer_id := rb;
          pbe_is_internal := buffer_is_internal_in prog rb |}]
    else []) curr_reads.

Fixpoint collect_incoming_edges (prog : pipeline_program) (curr_idx : nat) (curr_reads : list nat)
    (prev_idx : nat) (prev_stages : list bound_pipeline_stage) : list pipeline_buffer_edge :=
  match prev_stages with
  | [] => []
  | ps :: rest =>
      edges_from_prev prog prev_idx curr_idx (bps_write_bufs ps) curr_reads ++
      collect_incoming_edges prog curr_idx curr_reads (S prev_idx) rest
  end.

Definition bind_one_pipeline_stage (prog : pipeline_program) (funcs : list decoded_function)
    (prior : list bound_pipeline_stage) (curr_idx : nat) (sid : nat)
    : option bound_pipeline_stage :=
  match nth_error (pp_stages prog) sid with
  | None => None
  | Some call =>
      match lookup_decoded_func funcs (psc_symbol call) with
      | None => None
      | Some fn =>
          match check_stage_buf_compat_aux prog 0%nat (psc_args call) (decoded_function_parameters fn),
                bind_scf_stage fn with
          | Some arg_bufs, Some bound =>
              let r_params := stage_read_params bound in
              let w_params := stage_write_params bound in
              let decl_ok :=
                forallb (fun p => nat_inb p (psc_reads call)) r_params &&
                forallb (fun p => nat_inb p (psc_writes call)) w_params in
              match map_params_to_bufs arg_bufs r_params, map_params_to_bufs arg_bufs w_params with
              | Some rbufs, Some wbufs =>
                  if decl_ok && stage_rw_disjointb prog wbufs rbufs then
                    let edges := collect_incoming_edges prog curr_idx rbufs 0%nat prior in
                    Some {| bps_stage_index := sid;
                            bps_stage_id := psc_id call;
                            bps_symbol := psc_symbol call;
                            bps_bound := bound;
                            bps_arg_bufs := arg_bufs;
                            bps_read_bufs := rbufs;
                            bps_write_bufs := wbufs;
                            bps_incoming_edges := edges |}
                  else None
              | _, _ => None
              end
          | _, _ => None
          end
      end
  end.

Fixpoint bind_slice_stages_aux (prog : pipeline_program) (funcs : list decoded_function)
    (prior : list bound_pipeline_stage) (curr_idx : nat) (sids : list nat)
    : option (list bound_pipeline_stage) :=
  match sids with
  | [] => Some prior
  | sid :: rest =>
      match bind_one_pipeline_stage prog funcs prior curr_idx sid with
      | Some st => bind_slice_stages_aux prog funcs (prior ++ [st]) (S curr_idx) rest
      | None => None
      end
  end.

Definition bind_scf_pipeline_slice (prog : pipeline_program) (funcs : list decoded_function)
    (slice_ids : list nat) : option (list bound_pipeline_stage) :=
  if pipeline_program_wfb prog && slice_contiguousb prog slice_ids then
    bind_slice_stages_aux prog funcs [] 0%nat slice_ids
  else None.

Definition bind_normalized_pipeline_slice (iw : index_width) (prog : pipeline_program)
    (funcs : list normalized_function) (slice_ids : list nat)
    : option (list bound_pipeline_stage) :=
  match map_option (decode_normalized_function iw) funcs with
  | Some decoded => bind_scf_pipeline_slice prog decoded slice_ids
  | None => None
  end.

Definition slice_edges (stages : list bound_pipeline_stage) : list pipeline_buffer_edge :=
  flat_map bps_incoming_edges stages.

(** ** 8. Closed Soundness Theorems (0 [Admitted], 0 axioms) *)

Definition bound_contraction_valid (params : list (nat * runtime_type)) (c : bound_contraction) : Prop :=
  0 < bc_batch c /\ 0 < bc_n_q_heads c /\ 0 < bc_n_kv_heads c /\ 0 < bc_group_ratio c /\
  bc_n_q_heads c = bc_group_ratio c * bc_n_kv_heads c /\
  0 < bc_m c /\ 0 < bc_n c /\ 0 < bc_k c /\
  bc_out_buf c <> bc_lhs_buf c /\ bc_out_buf c <> bc_rhs_buf c /\
  ~ In (bc_out_buf c) (bc_epilogue_extra_reads c) /\
  exists pl pr po,
    lookup_param_buf_by_pos (extract_param_bufs params) (bc_lhs_buf c) = Some pl /\
    lookup_param_buf_by_pos (extract_param_bufs params) (bc_rhs_buf c) = Some pr /\
    lookup_param_buf_by_pos (extract_param_bufs params) (bc_out_buf c) = Some po /\
    pbi_extent pl = bc_batch c * bc_n_q_heads c * bc_m c * bc_k c /\
    pbi_extent pr = bc_batch c * bc_n_kv_heads c * bc_k c * bc_n c /\
    pbi_extent po = bc_batch c * bc_n_q_heads c * bc_m c * bc_n c.

Lemma step_scalar_preserves_bufs : forall env id op ops env',
  step_scalar_instr env id op ops = Some env' -> se_bufs env' = se_bufs env.
Proof.
  intros env id op ops env' H; unfold step_scalar_instr in H.
  destruct (scalar_instruction op); try discriminate;
    destruct (scalar_result op); try discriminate;
    repeat match type of H with
    | match ?x with _ => _ end = Some _ => destruct x; try discriminate
    | (if ?c then _ else _) = Some _ => destruct c; try discriminate
    end;
    try (injection H as <-; reflexivity).
Qed.

Lemma step_float_preserves_bufs : forall env id op ops env',
  step_float_instr env id op ops = Some env' -> se_bufs env' = se_bufs env.
Proof.
  intros env id op ops env' H; unfold step_float_instr in H.
  destruct op; destruct ops as [|a [|b [|c [|]]]]; try discriminate;
    try destruct rounding; try destruct operation; try destruct algorithm;
    try destruct instruction; try destruct to_floating; try destruct format;
    try discriminate;
    repeat match type of H with
    | match ?x with _ => _ end = Some _ => destruct x; try discriminate
    end;
    injection H as <-; reflexivity.
Qed.

Lemma step_straight_preserves_bufs : forall allow env instr env',
  step_straight_instr allow env instr = Some env' -> se_bufs env' = se_bufs env.
Proof.
  intros allow env instr env' H; destruct instr; cbn in H; try discriminate.
  - eapply step_scalar_preserves_bufs; exact H.
  - destruct indices as [|i [|]]; try discriminate.
    destruct (lookup_param_buf_by_ssa _ _); [|discriminate].
    destruct (se_lookup_idx _ _); [|discriminate].
    injection H as <-; reflexivity.
  - destruct indices as [|i [|]]; try discriminate; destruct allow; [|discriminate].
    destruct (lookup_param_buf_by_ssa _ _); [|discriminate].
    destruct (se_lookup_idx _ _); [|discriminate].
    destruct (se_lookup_float _ _); [|discriminate].
    injection H as <-; reflexivity.
  - eapply step_float_preserves_bufs; exact H.
Qed.

Lemma run_straight_preserves_bufs : forall allow instrs env env',
  run_straight_instrs allow env instrs = Some env' -> se_bufs env' = se_bufs env.
Proof.
  intros allow instrs; induction instrs as [|i rest IH]; intros env env' H; cbn in H.
  - injection H as <-; reflexivity.
  - destruct (step_straight_instr allow env i) as [m|] eqn:Es; [|discriminate].
    rewrite (IH m env' H); eapply step_straight_preserves_bufs; exact Es.
Qed.

Lemma bind_contraction_inner_sound : forall params env_col r_var c_var n_bound col_tail mf c,
  se_bufs env_col = extract_param_bufs params ->
  bind_contraction_inner env_col r_var c_var n_bound col_tail mf = Some c ->
  bound_contraction_valid params c.
Proof.
  intros params env_col r_var c_var n_bound col_tail mf c Hbufs H.
  unfold bind_contraction_inner in H.
  destruct col_tail as [|instr after_k]; [discriminate|].
  destruct instr; try discriminate.
  destruct arguments as [|acc_id [|]]; try discriminate.
  destruct initial as [|init_id [|]]; try discriminate.
  destruct results as [|dot_id [|]]; try discriminate.
  destruct types as [|[| |fmt|] [|]]; try discriminate; destruct fmt; try discriminate.
  destruct (check_unit_for_bounds env_col lower upper step) as [k_bound|]; [|discriminate].
  destruct (se_lookup_float env_col init_id) as [[fmt0 init_raw| | | | | | | |]|]; try discriminate.
  destruct fmt0; try discriminate.
  destruct (init_raw =? fp32_pos_zero); [|discriminate].
  destruct (split_straight_region body) as [k_pre k_end].
  destruct k_end as [kind [|yield_id [|]]|]; try discriminate; destruct kind; try discriminate.
  destruct (run_straight_instrs false _ k_pre) as [env_k|]; [|discriminate].
  destruct (se_lookup_float env_k yield_id) as [next_e|]; [|discriminate].
  destruct (match_dot_update acc_id next_e) as [[[uses_fma op1] op2]|]; [|discriminate].
  destruct (unwrap_load_expr op1) as [[[b1 f1] i1]|]; [|discriminate].
  destruct (unwrap_load_expr op2) as [[[b2 f2] i2]|]; [|discriminate].
  destruct (split_straight_region after_k) as [epi_pre epi_end].
  destruct epi_end as [ekind [|]|]; try discriminate; destruct ekind; try discriminate.
  destruct (run_straight_instrs true _ epi_pre) as [env_epi|]; [|discriminate].
  destruct (se_stores env_epi) as [|st [|]]; try discriminate.
  assert (Htry : forall lb lf li rb rf ri,
    match mf induction k_bound li ri (ss_idx st) with
    | Some (batch, nqh, nkvh, gr, m_eff, lhs_t, rhs_t, mi_opt) =>
        let epi_dag := make_scalar_dag (ss_val st) in
        let extra_reads := bsd_reads epi_dag in
        let mask := detect_mask_in_expr r_var c_var mi_opt (bsd_expr epi_dag) in
        match lookup_param_buf_by_pos (se_bufs env_col) lb,
              lookup_param_buf_by_pos (se_bufs env_col) rb,
              lookup_param_buf_by_pos (se_bufs env_col) (ss_buf_pos st),
              unwrap_store_val (ss_buf_fmt st) (ss_val st) with
        | Some pl, Some pr, Some po, Some _ =>
            if (0 <? batch) && (0 <? nqh) && (0 <? nkvh) && (0 <? gr) &&
               (nqh =? gr * nkvh) && (0 <? m_eff) && (0 <? n_bound) && (0 <? k_bound) &&
               negb (Nat.eqb (ss_buf_pos st) lb) && negb (Nat.eqb (ss_buf_pos st) rb) &&
               negb (nat_inb (ss_buf_pos st) extra_reads) &&
               (pbi_extent pl =? batch * nqh * m_eff * k_bound) &&
               (pbi_extent pr =? batch * nkvh * k_bound * n_bound) &&
               (pbi_extent po =? batch * nqh * m_eff * n_bound)
            then
              Some {| bc_batch := batch; bc_n_q_heads := nqh; bc_n_kv_heads := nkvh;
                      bc_group_ratio := gr; bc_m := m_eff; bc_n := n_bound; bc_k := k_bound;
                      bc_lhs_buf := lb; bc_rhs_buf := rb; bc_out_buf := ss_buf_pos st;
                      bc_lhs_dtype := lf; bc_rhs_dtype := rf; bc_out_dtype := ss_buf_fmt st;
                      bc_lhs_transposed := lhs_t; bc_rhs_transposed := rhs_t;
                      bc_uses_fma := uses_fma; bc_mask := mask; bc_epilogue := epi_dag;
                      bc_dot_id := dot_id; bc_epilogue_extra_reads := extra_reads |}
            else None
        | _, _, _, _ => None
        end
    | None => None
    end = Some c -> bound_contraction_valid params c).
  { intros lb lf li rb rf ri Ht.
    destruct (mf induction k_bound li ri (ss_idx st)) as [[[[[[[[batch nqh] nkvh] gr] m_eff] lhs_t] rhs_t] mi_opt]|]; [|discriminate].
    destruct (lookup_param_buf_by_pos (se_bufs env_col) lb) as [pl|] eqn:Epl; [|discriminate].
    destruct (lookup_param_buf_by_pos (se_bufs env_col) rb) as [pr|] eqn:Epr; [|discriminate].
    destruct (lookup_param_buf_by_pos (se_bufs env_col) (ss_buf_pos st)) as [po|] eqn:Epo; [|discriminate].
    destruct (unwrap_store_val (ss_buf_fmt st) (ss_val st)); [|discriminate].
    cbv zeta in Ht.
    match type of Ht with
    | (if ?cond then _ else None) = Some c => destruct cond eqn:Echk; [|discriminate]
    end.
    injection Ht as <-.
    repeat rewrite Bool.andb_true_iff in Echk.
    destruct Echk as [[[[[[[[[[[[[Hb Hnq] Hnkv] Hgr] Hdiv] Hm] Hn] Hk] Hnl] Hnr] Hne] Hel] Her] Heo].
    apply Z.ltb_lt in Hb, Hnq, Hnkv, Hgr, Hm, Hn, Hk.
    apply Z.eqb_eq in Hdiv, Hel, Her, Heo.
    apply Bool.negb_true_iff, Nat.eqb_neq in Hnl, Hnr.
    apply Bool.negb_true_iff in Hne.
    rewrite Hbufs in Epl, Epr, Epo.
    unfold bound_contraction_valid;
      cbn [bc_batch bc_n_q_heads bc_n_kv_heads bc_group_ratio bc_m bc_n bc_k
           bc_lhs_buf bc_rhs_buf bc_out_buf bc_epilogue_extra_reads];
      repeat split; try assumption.
    - intro Hin; apply (proj2 (nat_inb_spec _ _)) in Hin; unfold make_scalar_dag in Hne; cbn [bsd_reads] in Hne; congruence.
    - exists pl, pr, po; repeat split; assumption. }
  match type of H with
  | match ?x with Some _ => _ | None => _ end = Some c =>
      destruct x as [res|] eqn:E1; [injection H as <-; eapply Htry; exact E1 | eapply Htry; exact H]
  end.
Qed.

Theorem bind_contraction_sound : forall params body c,
  bind_contraction params body = Some c -> bound_contraction_valid params c.
Proof.
  intros params body c H; unfold bind_contraction in H.
  destruct (split_straight_region body) as [root_pre root_tail].
  destruct (run_straight_instrs false (empty_sym_env params) root_pre) as [env0|] eqn:E0; [|discriminate].
  pose proof (run_straight_preserves_bufs _ _ _ _ E0) as Hb0; cbn in Hb0.
  destruct root_tail as [|i1 end1]; [discriminate|].
  destruct i1; try discriminate.
  destruct arguments, initial, results, types; try discriminate.
  destruct end1 as [ek1 [|]|]; try discriminate; destruct ek1; try discriminate.
  destruct (check_unit_for_bounds env0 lower upper step) as [b1|]; [|discriminate].
  destruct (split_straight_region body0) as [pre1 tail1].
  destruct (run_straight_instrs false (se_bind_idx env0 induction (IdxVar induction)) pre1) as [env1|] eqn:E1; [|discriminate].
  pose proof (run_straight_preserves_bufs _ _ _ _ E1) as Hb1; cbn in Hb1; rewrite Hb0 in Hb1.
  destruct tail1 as [|i2 end2]; [discriminate|].
  destruct i2; try discriminate.
  destruct arguments, initial, results, types; try discriminate.
  destruct end2 as [ek2 [|]|]; try discriminate; destruct ek2; try discriminate.
  destruct (check_unit_for_bounds env1 lower0 upper0 step0) as [b2|]; [|discriminate].
  destruct (split_straight_region body1) as [pre2 tail2].
  destruct (run_straight_instrs false (se_bind_idx env1 induction0 (IdxVar induction0)) pre2) as [env2|] eqn:E2; [|discriminate].
  pose proof (run_straight_preserves_bufs _ _ _ _ E2) as Hb2; cbn in Hb2; rewrite Hb1 in Hb2.
  destruct (bind_contraction_inner env2 _ _ _ _ _) as [res|] eqn:Eb2.
  - injection H as <-; eapply bind_contraction_inner_sound; eassumption.
  - destruct tail2 as [|i3 end3]; [discriminate|].
    destruct i3; try discriminate.
    destruct arguments, initial, results, types; try discriminate.
    destruct end3 as [ek3 [|]|]; try discriminate; destruct ek3; try discriminate.
    destruct (check_unit_for_bounds env2 lower1 upper1 step1) as [b3|]; [|discriminate].
    destruct (split_straight_region body2) as [pre3 tail3].
    destruct (run_straight_instrs false (se_bind_idx env2 induction1 (IdxVar induction1)) pre3) as [env3|] eqn:E3; [|discriminate].
    pose proof (run_straight_preserves_bufs _ _ _ _ E3) as Hb3; cbn in Hb3; rewrite Hb2 in Hb3.
    destruct (bind_contraction_inner env3 _ _ _ _ _) as [res|] eqn:Eb3.
    + injection H as <-; eapply bind_contraction_inner_sound; eassumption.
    + destruct tail3 as [|i4 end4]; [discriminate|].
      destruct i4; try discriminate.
      destruct arguments, initial, results, types; try discriminate.
      destruct end4 as [ek4 [|]|]; try discriminate; destruct ek4; try discriminate.
      destruct (check_unit_for_bounds env3 lower2 upper2 step2) as [b4|]; [|discriminate].
      destruct (split_straight_region body3) as [pre4 tail4].
      destruct (run_straight_instrs false (se_bind_idx env3 induction2 (IdxVar induction2)) pre4) as [env4|] eqn:E4; [|discriminate].
      pose proof (run_straight_preserves_bufs _ _ _ _ E4) as Hb4; cbn in Hb4; rewrite Hb3 in Hb4.
      eapply bind_contraction_inner_sound; eassumption.
Qed.

Definition bound_row_reduce_valid (r : bound_row_reduce) : Prop :=
  0 < brr_m r /\ 0 < brr_n r /\
  brr_out_buf r <> brr_input_buf r /\
  (forall b, brr_residual_buf r = Some b -> brr_out_buf r <> b) /\
  (forall w, brr_weight_buf r = Some w -> brr_out_buf r <> w) /\
  (forall ro, brr_residual_out_buf r = Some ro -> ro <> brr_out_buf r /\ ro <> brr_input_buf r) /\
  ~ In (brr_out_buf r) (bsd_reads (brr_apply_dag r)).

Lemma bind_row_norm_sound : forall env_r r_var m_bound loop1 after1 r,
  bind_row_norm env_r r_var m_bound loop1 after1 = Some r ->
  bound_row_reduce_valid r.
Proof.
  intros env_r r_var m_bound loop1 after1 r H; unfold bind_row_norm in H.
  destruct loop1; try discriminate.
  destruct arguments as [|acc1 [|]]; try discriminate.
  destruct initial as [|init1 [|]]; try discriminate.
  destruct results as [|res1 [|]]; try discriminate.
  destruct types as [|[| |fmt|] [|]]; try discriminate; destruct fmt; try discriminate.
  destruct (check_unit_for_bounds env_r lower upper step) as [n_bound|]; [|discriminate].
  destruct (se_lookup_float env_r init1) as [[fmt0 init_raw| | | | | | | |]|]; try discriminate.
  destruct fmt0; try discriminate; destruct (init_raw =? fp32_pos_zero); [|discriminate].
  destruct (split_straight_region body) as [b1_pre b1_end].
  destruct b1_end as [ek1 [|y1_id [|]]|]; try discriminate; destruct ek1; try discriminate.
  destruct (run_straight_instrs false _ b1_pre) as [env1|]; [|discriminate].
  destruct (se_lookup_float env1 y1_id) as [y1_e|]; [|discriminate].
  match type of H with
  | match ?mr with Some _ => _ | None => None end = Some r =>
      destruct mr as [[kind val_e]|]; [|discriminate]
  end.
  destruct (extract_row_elem r_var induction n_bound val_e) as [[[in_buf in_fmt] res_buf_opt]|]; [|discriminate].
  destruct (split_straight_region after1) as [mid_pre mid_tail].
  destruct (run_straight_instrs false _ mid_pre) as [env_mid|]; [|discriminate].
  destruct mid_tail as [|i2 end2]; [discriminate|].
  destruct i2; try discriminate; destruct arguments, initial, results, types; try discriminate.
  destruct end2 as [ek2 [|]|]; try discriminate; destruct ek2; try discriminate.
  destruct (check_unit_for_bounds env_mid lower0 upper0 step0) as [n2|]; [|discriminate].
  destruct (n2 =? n_bound); [|discriminate].
  destruct (split_straight_region body0) as [b2_pre b2_end].
  destruct b2_end as [ek3 [|]|]; try discriminate; destruct ek3; try discriminate.
  destruct (run_straight_instrs true _ b2_pre) as [env2|]; [|discriminate].
  match type of H with
  | context [match ?ps with Some _ => _ | None => None end] =>
      destruct ps as [[st_out res_out_opt]|]; [|discriminate]
  end.
  match type of H with
  | (if ?cond then _ else None) = Some r => destruct cond eqn:Echk; [|discriminate]
  end.
  injection H as <-.
  repeat rewrite Bool.andb_true_iff in Echk.
  destruct Echk as [[[Hm Hn] Halias] _].
  repeat rewrite Bool.andb_true_iff in Halias.
  destruct Halias as [[[[Hoi Hres] Hw] Hro] Hnr].
  apply Z.ltb_lt in Hm, Hn.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hoi.
  apply Bool.negb_true_iff in Hnr.
  unfold bound_row_reduce_valid;
    cbn [brr_m brr_n brr_out_buf brr_input_buf brr_residual_buf brr_weight_buf
         brr_residual_out_buf brr_apply_dag].
  split; [exact Hm |].
  split; [exact Hn |].
  split; [exact Hoi |].
  split.
  - intros b Hb; subst res_buf_opt; apply Bool.negb_true_iff, Nat.eqb_neq in Hres; exact Hres.
  - split.
    + intros w Hw'; unfold make_scalar_dag in Hw; cbn [bsd_expr] in Hw; rewrite Hw' in Hw;
        apply Bool.negb_true_iff, Nat.eqb_neq in Hw; exact Hw.
    + split.
      * intros ro0 Hro'; subst res_out_opt.
        repeat rewrite Bool.andb_true_iff in Hro; destruct Hro as [[[Ha Hb] _] _].
        apply Bool.negb_true_iff, Nat.eqb_neq in Ha, Hb; auto.
      * intro Hin; apply (proj2 (nat_inb_spec _ _)) in Hin; unfold make_scalar_dag in Hin, Hnr; cbn [bsd_reads] in Hin, Hnr; congruence.
Qed.

Lemma bind_row_softmax_sound : forall env_r r_var m_bound loop1 after1 r,
  bind_row_softmax env_r r_var m_bound loop1 after1 = Some r ->
  bound_row_reduce_valid r.
Proof.
  intros env_r r_var m_bound loop1 after1 r H; unfold bind_row_softmax in H.
  destruct loop1; try discriminate.
  destruct arguments as [|acc1 [|]]; try discriminate.
  destruct initial as [|init1 [|]]; try discriminate.
  destruct results as [|rmax_id [|]]; try discriminate.
  destruct types as [|[| |fmt|] [|]]; try discriminate; destruct fmt; try discriminate.
  destruct (check_unit_for_bounds env_r lower upper step) as [n_bound|]; [|discriminate].
  destruct (se_lookup_float env_r init1) as [init1_e|]; [|discriminate].
  destruct (split_straight_region body) as [b1_pre b1_end].
  destruct b1_end as [ek1 [|y1_id [|]]|]; try discriminate; destruct ek1; try discriminate.
  destruct (run_straight_instrs false _ b1_pre) as [env1|]; [|discriminate].
  destruct (se_lookup_float env1 y1_id) as [y1_raw|]; [|discriminate].
  match type of H with
  | context [match ?me with Some _ => _ | None => None end] =>
      destruct me as [val_e|]; [|discriminate]
  end.
  destruct (extract_scaled_row_elem r_var induction n_bound val_e) as [[[in_buf in_fmt] scale1_opt]|]; [|discriminate].
  match type of H with
  | (if ?sk then _ else None) = Some r => destruct sk; [|discriminate]
  end.
  destruct (split_straight_region after1) as [mid1_pre mid1_tail].
  destruct (run_straight_instrs false _ mid1_pre) as [env_m1|]; [|discriminate].
  destruct mid1_tail as [|i2 after2]; [discriminate|].
  destruct i2; try discriminate.
  destruct arguments as [|acc2 [|]]; try discriminate.
  destruct initial as [|init2 [|]]; try discriminate.
  destruct results as [|rsum_id [|]]; try discriminate.
  destruct types as [|[| |fmt2|] [|]]; try discriminate; destruct fmt2; try discriminate.
  destruct (check_unit_for_bounds env_m1 lower0 upper0 step0) as [n2|]; [|discriminate].
  destruct (se_lookup_float env_m1 init2) as [[fmt2' init2_raw| | | | | | | |]|]; try discriminate.
  destruct fmt2'; try discriminate.
  destruct ((n2 =? n_bound) && (init2_raw =? fp32_pos_zero)); [|discriminate].
  destruct (split_straight_region body0) as [b2_pre b2_end].
  destruct b2_end as [ek2 [|y2_id [|]]|]; try discriminate; destruct ek2; try discriminate.
  destruct (run_straight_instrs false _ b2_pre) as [env2|]; [|discriminate].
  destruct (se_lookup_float env2 y2_id) as [y2_raw|]; [|discriminate].
  match type of H with
  | context [match ?st with Some _ => _ | None => None end] =>
      destruct st as [exp_t|]; [|discriminate]
  end.
  destruct (expr_is_softmax_exp rmax_id in_buf r_var induction0 n_bound exp_t) as [scale2_opt|]; [|discriminate].
  destruct (split_straight_region after2) as [mid2_pre mid2_tail].
  destruct (run_straight_instrs false _ mid2_pre) as [env_m2|]; [|discriminate].
  destruct mid2_tail as [|i3 end3]; [discriminate|].
  destruct i3; try discriminate; destruct arguments, initial, results, types; try discriminate.
  destruct end3 as [ek3 [|]|]; try discriminate; destruct ek3; try discriminate.
  destruct (check_unit_for_bounds env_m2 lower1 upper1 step1) as [n3|]; [|discriminate].
  destruct (n3 =? n_bound); [|discriminate].
  destruct (split_straight_region body1) as [b3_pre b3_end].
  destruct b3_end as [ek4 [|]|]; try discriminate; destruct ek4; try discriminate.
  destruct (run_straight_instrs true _ b3_pre) as [env3|]; [|discriminate].
  destruct (se_stores env3) as [|st_out [|]]; try discriminate.
  destruct (lookup_param_buf_by_pos (se_bufs env_r) in_buf); [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs env_r) (ss_buf_pos st_out)); [|discriminate].
  destruct (unwrap_store_val (ss_buf_fmt st_out) (ss_val st_out)); [|discriminate].
  match type of H with
  | (if ?cond then _ else None) = Some r => destruct cond eqn:Echk; [|discriminate]
  end.
  injection H as <-.
  repeat rewrite Bool.andb_true_iff in Echk.
  destruct Echk as [[[[[[[[Hm Hn] _] Hoi] Hnr] _] _] _] _].
  apply Z.ltb_lt in Hm, Hn.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hoi.
  apply Bool.negb_true_iff in Hnr.
  unfold bound_row_reduce_valid;
    cbn [brr_m brr_n brr_out_buf brr_input_buf brr_residual_buf brr_weight_buf
         brr_residual_out_buf brr_apply_dag];
    repeat split; try assumption; try discriminate.
  intro Hin; apply (proj2 (nat_inb_spec _ _)) in Hin; unfold make_scalar_dag in Hin, Hnr; cbn [bsd_reads] in Hin, Hnr; congruence.
Qed.

Theorem bind_row_reduce_sound : forall params body r,
  bind_row_reduce params body = Some r -> bound_row_reduce_valid r.
Proof.
  intros params body r H; unfold bind_row_reduce in H.
  destruct (split_straight_region body) as [root_pre root_tail].
  destruct (run_straight_instrs false (empty_sym_env params) root_pre) as [env0|]; [|discriminate].
  destruct root_tail as [|i1 end1]; [discriminate|].
  destruct i1; try discriminate; destruct arguments, initial, results, types; try discriminate.
  destruct end1 as [ek1 [|]|]; try discriminate; destruct ek1; try discriminate.
  destruct (check_unit_for_bounds env0 lower upper step) as [m_bound|]; [|discriminate].
  destruct (split_straight_region body0) as [row_pre row_tail].
  destruct (run_straight_instrs false _ row_pre) as [env_r|]; [|discriminate].
  destruct row_tail as [|loop1 after1]; [discriminate|].
  destruct (bind_row_softmax env_r induction m_bound loop1 after1) as [sm|] eqn:Esm.
  - injection H as <-; eapply bind_row_softmax_sound; exact Esm.
  - eapply bind_row_norm_sound; exact H.
Qed.

Definition bound_elementwise_valid (e : bound_elementwise_dag) : Prop :=
  0 < bed_m e /\ 0 < bed_n e /\
  bed_stores e <> [] /\
  (forall s, In s (bed_stores e) -> ~ In (bes_out_buf s) (bed_read_bufs e)) /\
  ew_stores_pairwise_disjoint (bed_stores e).

Lemma finalize_elementwise_sound : forall is_2d m_bound n_bound stores e,
  finalize_elementwise is_2d m_bound n_bound stores = Some e ->
  bound_elementwise_valid e.
Proof.
  intros is_2d m_bound n_bound stores e H; unfold finalize_elementwise in H.
  destruct stores as [|s0 srest]; [discriminate|].
  cbv zeta in H.
  match type of H with
  | (if ?cond then _ else None) = Some e => destruct cond eqn:Echk; [|discriminate]
  end.
  injection H as <-.
  repeat rewrite Bool.andb_true_iff in Echk.
  destruct Echk as [[[Hm Hn] Hna] Hdisj].
  apply Z.ltb_lt in Hm, Hn.
  unfold bound_elementwise_valid; cbn [bed_m bed_n bed_stores bed_read_bufs]; repeat split; try assumption; try discriminate.
  - intros s Hs Hin.
    rewrite forallb_forall in Hna; specialize (Hna s Hs).
    apply Bool.negb_true_iff in Hna; apply (proj2 (nat_inb_spec _ _)) in Hin;
    exact (Bool.diff_true_false (eq_trans (eq_sym Hin) Hna)).
  - apply ew_stores_pairwise_disjointb_sound; exact Hdisj.
Qed.

Theorem bind_elementwise_dag_sound : forall params body e,
  bind_elementwise_dag params body = Some e -> bound_elementwise_valid e.
Proof.
  intros params body e H; unfold bind_elementwise_dag in H.
  destruct (split_straight_region body) as [root_pre root_tail].
  destruct (run_straight_instrs false (empty_sym_env params) root_pre) as [env0|]; [|discriminate].
  destruct root_tail as [|i1 end1]; [discriminate|].
  destruct i1; try discriminate; destruct arguments, initial, results, types; try discriminate.
  destruct end1 as [ek1 [|]|]; try discriminate; destruct ek1; try discriminate.
  destruct (check_unit_for_bounds env0 lower upper step) as [b1|]; [|discriminate].
  destruct (split_straight_region body0) as [pre1 tail1].
  destruct tail1 as [[|] [|]|i2 end2]; try discriminate.
  - destruct (run_straight_instrs true _ pre1) as [env1|]; [|discriminate].
    destruct (map_option _ (se_stores env1)) as [stores|]; [|discriminate].
    eapply finalize_elementwise_sound; exact H.
  - destruct i2; try discriminate; destruct arguments, initial, results, types; try discriminate.
    destruct end2 as [ek2 [|]|]; try discriminate; destruct ek2; try discriminate.
    destruct (run_straight_instrs false _ pre1) as [env1|]; [|discriminate].
    destruct (check_unit_for_bounds env1 lower0 upper0 step0) as [b2|]; [|discriminate].
    destruct (split_straight_region body1) as [pre2 tail2].
    destruct tail2 as [ek3 [|]|]; try discriminate; destruct ek3; try discriminate.
    destruct (run_straight_instrs true _ pre2) as [env2|]; [|discriminate].
    destruct (map_option _ (se_stores env2)) as [stores|]; [|discriminate].
    eapply finalize_elementwise_sound; exact H.
Qed.

Definition bound_affine_scan_valid (s : bound_affine_scan) : Prop :=
  0 < bas_batch s /\ 0 < bas_d s /\ 0 < bas_seq_len s /\ 0 < bas_state_dim s /\
  ~ In (bas_out_buf s) (bas_read_bufs s) /\
  expr_carry_free (bas_carry_id s) (bsd_expr (bas_a_expr s)) /\
  expr_carry_free (bas_carry_id s) (bsd_expr (bas_b_expr s)).

Lemma bind_scan_inner_sound : forall env_outer outer_tail cf s,
  bind_scan_inner env_outer outer_tail cf = Some s ->
  bound_affine_scan_valid s.
Proof.
  intros env_outer outer_tail cf s H; unfold bind_scan_inner in H.
  destruct outer_tail as [|i1 after_t]; [discriminate|].
  destruct i1; try discriminate.
  destruct arguments as [|carry_id [|]]; try discriminate.
  destruct initial as [|init_id [|]]; try discriminate.
  destruct results as [|res_id [|]]; try discriminate.
  destruct types as [|[| |fmt|] [|]]; try discriminate; destruct fmt; try discriminate.
  destruct (check_unit_for_bounds env_outer lower upper step) as [l_bound|]; [|discriminate].
  destruct (se_lookup_float env_outer init_id) as [init_e|]; [|discriminate].
  destruct (split_straight_region body) as [t_pre t_end].
  destruct (split_straight_region after_t) as [after_pre after_end].
  destruct t_end as [ek1 [|yield_id [|]]|]; try discriminate; destruct ek1; try discriminate.
  destruct after_pre; [|discriminate].
  destruct after_end as [ek2 [|]|]; try discriminate; destruct ek2; try discriminate.
  destruct (run_straight_instrs true _ t_pre) as [env_t|]; [|discriminate].
  destruct (se_lookup_float env_t yield_id) as [next_e|]; [|discriminate].
  destruct (se_stores env_t) as [|st_out [|]]; try discriminate.
  destruct (extract_affine_recurrence carry_id next_e) as [[a_dag b_dag]|] eqn:Erec; [|discriminate].
  destruct (cf induction l_bound st_out) as [[[[batch d_dim] s_dim] allow_accum]|]; [|discriminate].
  cbv zeta in H.
  match type of H with
  | match ?ii with Some _ => _ | None => None end = Some s =>
      destruct ii as [[[init_c init_b] init_reads]|]; [|discriminate]
  end.
  destruct (unwrap_store_val (ss_buf_fmt st_out) (ss_val st_out)); [|discriminate].
  match type of H with
  | (if ?cond then _ else None) = Some s => destruct cond eqn:Echk; [|discriminate]
  end.
  injection H as <-.
  repeat rewrite Bool.andb_true_iff in Echk.
  destruct Echk as [[[[Hb Hd] Hl] Hs] [Hnab Hy]].
  apply Z.ltb_lt in Hb, Hd, Hl, Hs.
  apply Bool.negb_true_iff in Hnab.
  destruct (extract_affine_recurrence_carry_free _ _ _ _ Erec) as [Hcf_a Hcf_b].
  unfold bound_affine_scan_valid;
    cbn [bas_batch bas_d bas_seq_len bas_state_dim bas_out_buf bas_read_bufs bas_carry_id bas_a_expr bas_b_expr];
    repeat split; try assumption.
  intro Hin.
  unfold make_scalar_dag in Hy, Hin; cbn [bsd_reads] in Hy, Hin.
  destruct (allow_accum && nat_inb (ss_buf_pos st_out) (scalar_expr_read_bufs (normalize_scalar_expr (ss_val st_out)))) eqn:Eacc.
  - apply filter_In in Hin as [_ Hneq]; rewrite Nat.eqb_refl in Hneq; discriminate.
  - apply Bool.negb_true_iff in Hy.
    rewrite nat_dedup_in, in_app_iff in Hin.
    destruct Hin as [Hin|Hin]; apply (proj2 (nat_inb_spec _ _)) in Hin;
      [exact (Bool.diff_true_false (eq_trans (eq_sym Hin) Hnab))
      |exact (Bool.diff_true_false (eq_trans (eq_sym Hin) Hy))].
Qed.

Theorem bind_affine_scan_sound : forall params body s,
  bind_affine_scan params body = Some s -> bound_affine_scan_valid s.
Proof.
  intros params body s H; unfold bind_affine_scan in H.
  destruct (split_straight_region body) as [root_pre root_tail].
  destruct (run_straight_instrs false (empty_sym_env params) root_pre) as [env0|]; [|discriminate].
  destruct root_tail as [|i1 end1]; [discriminate|].
  destruct i1; try discriminate; destruct arguments, initial, results, types; try discriminate.
  destruct end1 as [ek1 [|]|]; try discriminate; destruct ek1; try discriminate.
  destruct (check_unit_for_bounds env0 lower upper step) as [b1|]; [|discriminate].
  destruct (split_straight_region body0) as [pre1 tail1].
  destruct (run_straight_instrs false _ pre1) as [env1|]; [|discriminate].
  destruct (bind_scan_inner env1 tail1 _) as [res|] eqn:Es1.
  - injection H as <-; eapply bind_scan_inner_sound; exact Es1.
  - destruct tail1 as [|i2 end2]; [discriminate|].
    destruct i2; try discriminate; destruct arguments, initial, results, types; try discriminate.
    destruct end2 as [ek2 [|]|]; try discriminate; destruct ek2; try discriminate.
    destruct (check_unit_for_bounds env1 lower0 upper0 step0) as [b2|]; [|discriminate].
    destruct (split_straight_region body1) as [pre2 tail2].
    destruct (run_straight_instrs false _ pre2) as [env2|]; [|discriminate].
    eapply bind_scan_inner_sound; exact H.
Qed.

Definition bound_scf_stage_valid (params : list (nat * runtime_type)) (st : bound_scf_stage) : Prop :=
  match st with
  | BoundContraction c => bound_contraction_valid params c
  | BoundRowReduce r => bound_row_reduce_valid r
  | BoundElementwiseDag e => bound_elementwise_valid e
  | BoundAffineScan s => bound_affine_scan_valid s
  end.

Theorem bind_scf_stage_body_sound : forall params body st,
  bind_scf_stage_body params body = Some st ->
  bound_scf_stage_valid params st.
Proof.
  intros params body st H; unfold bind_scf_stage_body in H.
  destruct (bind_contraction params body) as [c|] eqn:Ec.
  - injection H as <-; eapply bind_contraction_sound; exact Ec.
  - destruct (bind_row_reduce params body) as [r|] eqn:Er.
    + injection H as <-; eapply bind_row_reduce_sound; exact Er.
    + destruct (bind_affine_scan params body) as [s|] eqn:Es.
      * injection H as <-; eapply bind_affine_scan_sound; exact Es.
      * destruct (bind_elementwise_dag params body) as [e|] eqn:Ee; [|discriminate].
        injection H as <-; eapply bind_elementwise_dag_sound; exact Ee.
Qed.

Theorem bind_scf_stage_sound : forall fn st,
  bind_scf_stage fn = Some st ->
  bound_scf_stage_valid (decoded_function_parameters fn) st.
Proof.
  intros fn st H; unfold bind_scf_stage in H; eapply bind_scf_stage_body_sound; exact H.
Qed.

Lemma edges_from_prev_ordered : forall prog prev_idx curr_idx pws crs e,
  (prev_idx < curr_idx)%nat ->
  In e (edges_from_prev prog prev_idx curr_idx pws crs) ->
  (pbe_producer_stage e < pbe_consumer_stage e)%nat /\ In (pbe_buffer_id e) crs.
Proof.
  intros prog prev_idx curr_idx pws crs e Hlt Hin.
  unfold edges_from_prev in Hin; apply in_flat_map in Hin as [rb [Hrb Hemit]].
  destruct (existsb _ pws); [|contradiction].
  destruct Hemit as [<-|[]]; cbn; split; assumption.
Qed.

Lemma collect_incoming_edges_ordered : forall prog curr_idx crs priors prev_idx e,
  (prev_idx + List.length priors <= curr_idx)%nat ->
  In e (collect_incoming_edges prog curr_idx crs prev_idx priors) ->
  (pbe_producer_stage e < pbe_consumer_stage e)%nat /\ In (pbe_buffer_id e) crs.
Proof.
  intros prog curr_idx crs priors; induction priors as [|ps rest IH]; intros prev_idx e Hle Hin; cbn in Hin; [contradiction|].
  apply in_app_or in Hin as [Hhere|Hrest].
  - eapply edges_from_prev_ordered; [|exact Hhere]; cbn in Hle; lia.
  - eapply IH; [|exact Hrest]; cbn in Hle; lia.
Qed.

Definition bound_pipeline_stage_valid (prog : pipeline_program) (funcs : list decoded_function)
    (st : bound_pipeline_stage) : Prop :=
  (exists fn, In fn funcs /\ decoded_function_symbol fn = bps_symbol st /\
              bound_scf_stage_valid (decoded_function_parameters fn) (bps_bound st)) /\
  (forall wb rb, In wb (bps_write_bufs st) -> In rb (bps_read_bufs st) ->
     buffers_disjointb prog wb rb = true) /\
  (forall e, In e (bps_incoming_edges st) ->
     (pbe_producer_stage e < pbe_consumer_stage e)%nat /\ In (pbe_buffer_id e) (bps_read_bufs st)).

Lemma bind_one_pipeline_stage_sound : forall prog funcs prior sid st,
  bind_one_pipeline_stage prog funcs prior (List.length prior) sid = Some st ->
  bound_pipeline_stage_valid prog funcs st.
Proof.
  intros prog funcs prior sid st H; unfold bind_one_pipeline_stage in H.
  destruct (nth_error (pp_stages prog) sid) as [call|]; [|discriminate].
  destruct (lookup_decoded_func funcs (psc_symbol call)) as [fn|] eqn:Efn; [|discriminate].
  destruct (check_stage_buf_compat_aux _ _ _ _) as [arg_bufs|]; [|discriminate].
  destruct (bind_scf_stage fn) as [bound|] eqn:Eb; [|discriminate].
  destruct (map_params_to_bufs arg_bufs (stage_read_params bound)) as [rbufs|]; [|discriminate].
  destruct (map_params_to_bufs arg_bufs (stage_write_params bound)) as [wbufs|]; [|discriminate].
  match type of H with
  | (if ?cond then _ else None) = Some st => destruct cond eqn:Echk; [|discriminate]
  end.
  injection H as <-; apply Bool.andb_true_iff in Echk as [_ Hrw].
  unfold stage_rw_disjointb in Hrw; apply Bool.andb_true_iff in Hrw as [Hrw _].
  unfold lookup_decoded_func in Efn; apply find_some in Efn as [Hinfn Hsym]; apply String.eqb_eq in Hsym.
  unfold bound_pipeline_stage_valid; cbn [bps_symbol bps_bound bps_write_bufs bps_read_bufs bps_incoming_edges].
  split.
  - exists fn; repeat split; [exact Hinfn|exact Hsym|apply bind_scf_stage_sound; exact Eb].
  - split.
    + intros wb rb Hwb Hrb.
      rewrite forallb_forall in Hrw; specialize (Hrw wb Hwb).
      rewrite forallb_forall in Hrw; apply Hrw; exact Hrb.
    + intros e He; eapply collect_incoming_edges_ordered; [|exact He]; lia.
Qed.

Lemma bind_slice_stages_aux_sound : forall prog funcs sids prior stages,
  Forall (bound_pipeline_stage_valid prog funcs) prior ->
  bind_slice_stages_aux prog funcs prior (List.length prior) sids = Some stages ->
  List.length stages = (List.length prior + List.length sids)%nat /\
  Forall (bound_pipeline_stage_valid prog funcs) stages.
Proof.
  intros prog funcs sids; induction sids as [|sid rest IH]; intros prior stages Hprior H; cbn in H.
  - injection H as <-; split; [cbn [List.length]; lia|exact Hprior].
  - destruct (bind_one_pipeline_stage prog funcs prior (List.length prior) sid) as [st|] eqn:Eone; [|discriminate].
    pose proof (bind_one_pipeline_stage_sound _ _ _ _ _ Eone) as Hst.
    assert (Hlen : List.length (prior ++ [st])%list = S (List.length prior)) by (rewrite length_app; cbn; lia).
    rewrite <- Hlen in H.
    destruct (IH (prior ++ [st])%list stages) as [Hlens Hall].
    + apply Forall_app; split; [exact Hprior | constructor; [exact Hst | constructor]].
    + exact H.
    + split; [cbn [List.length]; lia|exact Hall].
Qed.

Theorem bind_scf_pipeline_slice_sound : forall prog funcs slice_ids stages,
  bind_scf_pipeline_slice prog funcs slice_ids = Some stages ->
  pipeline_program_wfb prog = true /\
  slice_ids <> [] /\
  List.length stages = List.length slice_ids /\
  Forall (bound_pipeline_stage_valid prog funcs) stages.
Proof.
  intros prog funcs slice_ids stages H; unfold bind_scf_pipeline_slice in H.
  destruct (pipeline_program_wfb prog && slice_contiguousb prog slice_ids) eqn:Echk; [|discriminate].
  apply Bool.andb_true_iff in Echk as [Hwf Hcont].
  assert (Hne : slice_ids <> []) by (destruct slice_ids; [cbn in Hcont; discriminate | discriminate]).
  destruct (bind_slice_stages_aux_sound prog funcs slice_ids [] stages (Forall_nil _) H) as [Hlen Hall].
  cbn in Hlen; repeat split; assumption.
Qed.
