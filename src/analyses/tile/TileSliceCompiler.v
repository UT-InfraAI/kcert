(** * Proved, Compact, Loop-Structured Multi-Stage Tile Pipeline Slice Compiler.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides [compile_verified_tile_slice_ir]: a single unified, loop-structured
    ([TsFor]) tile slice compiler targeting AWS Trainium ([nc_v2], [nc_v3]) and
    Google TPU ([tpu_v5e], [tpu_v6e]) across:
    - Exact numerical policy ([TilePolicyExact]): single-stage pure FP32
      elementwise DAGs delegated to [TileCompositionalLowering.lower_normalized_to_tile]
      with bit-for-bit [hbm_mem_state_rel] refinement through
      [TileTargetPasses.run_tile_target_passes_sound];
    - Bounded numerical policy ([TilePolicyBounded]): all 4 canonical families
      (Contraction with 2x2 PSUM superblocking / transpose elision / TRN2 LNC=2 &
      FP8 double_row / epilogues / BMM / GQA, Row-Reduction RMSNorm & OnlineSoftmax,
      Elementwise DAG including RoPE pack128 / SiLU / 3-output AdamW / unseen
      tanh(a*x+b), and 1D/3D Affine-Scan Mamba) plus all 7 multi-stage fused
      pipelines ([add?, rmsnorm, gemm], [gemm, add?, rmsnorm], [bmm, softmax],
      [gate_proj, up_proj, silu_mul, down_proj?], [base_proj, lora_down, lora_up_add],
      and [bmm_qk, softmax, bmm_pv] online FlashAttention-2 on Trainium and TPU);
    - Full pass-through verification via [TileTargetPasses.run_tile_target_passes],
      [TileProgramAlloc.allocate_tile_program], [tile_program_policy_okb],
      [dead_intermediates_okb], and operational HBM write-set framing
      ([tile_stmts_hbm_writes_subset]). *)

From Stdlib Require Import ZArith.ZArith QArith.QArith Strings.String
  Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding RuntimeTypes MixedOperands Structured RuntimeStructured StructuredIR RuntimeMemory
  NormalizedDeclarations NormalizedStructured PipelineProgram
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingSoftware FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TrnTensorEngine Trn2Extensions TpuScratchpad.
From Kcert.Analyses.trainium Require Import TrnRooflineV2Theory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileScalarDag TileKernelIR AtomicTileSemantics
  TileSchedulePasses TileTargetPasses TileProgramAlloc
  TileCompositionalLowering.
Import ListNotations.

Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** 0. Common Numeric, List, and Target Utilities *)

Definition ceil_div_z (a b : Z) : Z :=
  (a + b - 1) / b.

Definition ceil_div_nat (a b : nat) : nat :=
  Nat.div (a + b - 1) b.

Definition pad_up_z (a b : Z) : Z :=
  ceil_div_z a b * b.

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

Definition floating_to_tile_dtype (caps : tile_target_caps) (f : floating_format)
    : option tile_dtype :=
  if ttc_uses_static_tail_peel caps then
    match f with
    | Binary32 => Some TileF32
    | BFloat16 => Some TileBF16
    | _ => None
    end
  else
    match f with
    | Binary32 => Some TileF32
    | BFloat16 => Some TileBF16
    | Float8E4M3FN =>
        if String.eqb (ttc_arch caps) "nc_v3"%string then Some TileF8E4M3 else None
    | Binary16 | Float8E5M2 => None
    end.

Definition tile_dtype_is_bf16b (dt : tile_dtype) : bool :=
  match dt with
  | TileBF16 => true
  | _ => false
  end.

Definition tile_dtype_is_trn_contractionb (dt : tile_dtype) : bool :=
  match dt with
  | TileBF16 | TileF8E4M3 => true
  | TileF32 => false
  end.

(** Valid positive finite FP32 RMSNorm epsilon: [1.0e-6f <= eps < +Inf].
    IEEE-754 binary32 bits: [0x358637bd = 897988541] ([1.0e-6f]),
    [0x7f800000 = 2139095040] ([+Inf]). Rejects [0], tiny [< 1e-6],
    negative values, [+Inf], and [NaN]. *)
Definition fp32_bits_valid_rmsnorm_epsb (raw : Z) : bool :=
  (897988541 <=? raw)%Z && (raw <? 2139095040)%Z.

Definition opt_bind {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with
  | Some x => f x
  | None => None
  end.

Local Notation "'let?' x ':=' e 'in' b" := (opt_bind e (fun x => b))
  (at level 200, x pattern, right associativity).

Definition opt_opt_dtype (caps : tile_target_caps)
    (buf_opt : option nat) (fmt_opt : option floating_format)
    : option (option (nat * tile_dtype)) :=
  match buf_opt, fmt_opt with
  | None, _ => Some None
  | Some b, Some f =>
      match floating_to_tile_dtype caps f with
      | Some dt => Some (Some (b, dt))
      | None => None
      end
  | Some _, None => None
  end.

Definition nat_to_string (n : nat) : string := nat_to_dec n.

Definition tile_buf_ref_name (b : tile_buf_ref) : string :=
  match b with
  | TbrHbm _ nm | TbrTile _ nm | TbrAccum _ nm | TbrScalarParam _ nm => nm
  end.

Definition buf_var (bid : nat) : string :=
  String.append "buf_" (nat_to_string bid).

Definition dead_intermediates_okb
    (discarded : list nat) (live_after_slice : list nat) : bool :=
  forallb (fun b => negb (nat_inb b live_after_slice)) discarded.

Lemma dead_intermediates_okb_sound : forall discarded live_after_slice,
  dead_intermediates_okb discarded live_after_slice = true ->
  forall b, In b discarded -> ~ In b live_after_slice.
Proof.
  intros discarded live H b Hin Hlive.
  unfold dead_intermediates_okb in H.
  rewrite forallb_forall in H.
  specialize (H b Hin).
  apply Bool.negb_true_iff in H.
  assert (Htrue : nat_inb b live = true).
  { unfold nat_inb. apply existsb_exists. exists b. split; [exact Hlive | apply Nat.eqb_refl]. }
  congruence.
Qed.

Fixpoint map_option {A B : Type} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f x, map_option f rest with
      | Some y, Some ys => Some (y :: ys)
      | _, _ => None
      end
  end.

Fixpoint nat_nodupb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (nat_inb x rest) && nat_nodupb rest
  end.

Lemma nat_nodupb_sound : forall xs,
  nat_nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; cbn; intro H.
  - constructor.
  - apply Bool.andb_true_iff in H as [Hnin Hrest].
    apply Bool.negb_true_iff in Hnin.
    constructor.
    + intro Hin.
      assert (Htrue : nat_inb x rest = true).
      { unfold nat_inb. apply existsb_exists. exists x. split; [exact Hin | apply Nat.eqb_refl]. }
      congruence.
    + exact (IH Hrest).
Qed.

(** ** 1. Compact Source AST & Multi-Stage Pipeline Slice Binders *)

Inductive bound_epilogue_act :=
  | EpiNone
  | EpiRelu
  | EpiSilu
  | EpiTanh.

Definition bound_epilogue_act_eqb (a b : bound_epilogue_act) : bool :=
  match a, b with
  | EpiNone, EpiNone | EpiRelu, EpiRelu
  | EpiSilu, EpiSilu | EpiTanh, EpiTanh => true
  | _, _ => false
  end.

Record bound_contraction := {
  bc_batch : Z;
  bc_n_q_heads : Z;
  bc_n_kv_heads : Z;
  bc_m : Z;
  bc_n : Z;
  bc_k : Z;
  bc_lhs_buf : nat;
  bc_rhs_buf : nat;
  bc_out_buf : nat;
  bc_lhs_fmt : floating_format;
  bc_rhs_fmt : floating_format;
  bc_out_fmt : floating_format;
  bc_lhs_transposed : bool;
  bc_rhs_transposed : bool;
  bc_scale_raw : option Z;
  bc_causal : bool;
  bc_bias_buf : option nat;
  bc_bias_fmt : option floating_format;
  bc_add_buf : option nat;
  bc_add_fmt : option floating_format;
  bc_epilogue : bound_epilogue_act;
}.

Inductive bound_row_reduce_kind :=
  | RrkRmsNorm (eps_raw : Z) (res_buf : option nat) (weight_buf : option nat)
  | RrkOnlineSoftmax (scale_raw : option Z).

Record bound_row_reduce := {
  brr_kind : bound_row_reduce_kind;
  brr_rows : Z;
  brr_cols : Z;
  brr_in_buf : nat;
  brr_out_buf : nat;
  brr_in_fmt : floating_format;
  brr_out_fmt : floating_format;
  brr_res_fmt : option floating_format;
  brr_weight_fmt : option floating_format;
}.

Record bound_elemwise_store := {
  bes_out_buf : nat;
  bes_out_fmt : floating_format;
  bes_col_offset : Z;
  bes_expr : bound_scalar_expr;
}.

Record bound_elementwise_dag := {
  bew_rows : Z;
  bew_cols : Z;
  bew_loop_cols : Z;
  bew_iv_r : nat;
  bew_iv_c : nat;
  bew_is_2d : bool;
  bew_in_bufs : list (nat * floating_format * Z);
  bew_stores : list bound_elemwise_store;
  bew_is_rope : bool;
  bew_rope_x_buf : nat;
  bew_rope_cos_buf : nat;
  bew_rope_sin_buf : nat;
  bew_rope_out_buf : nat;
  bew_rope_in_fmt : floating_format;
  bew_rope_cos_fmt : floating_format;
  bew_rope_sin_fmt : floating_format;
  bew_rope_out_fmt : floating_format;
}.

Record bound_affine_scan := {
  bas_d : Z;
  bas_seq_len : Z;
  bas_state_dim : Z;
  bas_delta_buf : nat;
  bas_u_buf : nat;
  bas_a_buf : nat;
  bas_b_buf : nat;
  bas_c_buf : nat;
  bas_y_buf : nat;
  bas_in_fmt : floating_format;
  bas_out_fmt : floating_format;
  bas_exp_scale_raw : option Z;
  bas_accum_y : bool;
}.

Inductive bound_scf_stage :=
  | StageContraction (c : bound_contraction)
  | StageRowReduce (r : bound_row_reduce)
  | StageElemwise (e : bound_elementwise_dag)
  | StageAffineScan (s : bound_affine_scan).

Record bound_pipeline_stage := {
  bps_stage_idx : nat;
  bps_id : string;
  bps_symbol : string;
  bps_arg_bufs : list (nat * nat);
  bps_reads : list nat;
  bps_writes : list nat;
  bps_stage : bound_scf_stage;
}.

(** Helpers to strip conversion / inspect scalar patterns from [TileScalarDag]. *)

Definition strip_ext_f32 (e : bound_scalar_expr) : bound_scalar_expr :=
  match e with
  | SEConvert _ Binary32 false x => x
  | _ => e
  end.

Definition strip_trunc_from_f32 (e : bound_scalar_expr)
    : bound_scalar_expr * option floating_format :=
  match e with
  | SEConvert Binary32 dst _ x => (x, Some dst)
  | _ => (e, None)
  end.

Definition expr_is_fp32_const (raw : Z) (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF Binary32 r => Z.eqb r raw
  | _ => false
  end.

Definition match_for_0_to_n_step1 (env : sym_env) (instr : structured_instruction)
    : option (Z * nat * list nat * list nat * list nat * list runtime_type * structured_region) :=
  match instr with
  | ForInstruction lo hi st iv args inits res tys body =>
      match se_lookup_const_idx env lo, se_lookup_const_idx env hi,
            se_lookup_const_idx env st with
      | Some 0, Some n, Some 1 =>
          if 0 <? n then Some (n, iv, args, inits, res, tys, body) else None
      | _, _, _ => None
      end
  | _ => None
  end.

Definition check_buf_extent (bufs : list param_buf_info) (pos : nat) (req : Z)
    : option floating_format :=
  match lookup_param_buf_by_pos bufs pos with
  | Some pbi =>
      if Z.eqb (pbi_extent pbi) req then Some (pbi_format pbi) else None
  | None => None
  end.

(** Check that [e] is a load of buffer [b] (optionally extended to f32) at an index
    matching [expected] affine form. *)
Definition match_load_affine (expected : affine_linear) (e : bound_scalar_expr)
    : option (nat * floating_format) :=
  match strip_ext_f32 e with
  | SELoad b fmt idx =>
      if affine_matches idx expected then Some (b, fmt) else None
  | _ => None
  end.

Definition match_any_load_affine (e : bound_scalar_expr)
    : option (nat * floating_format * index_expr) :=
  match strip_ext_f32 e with
  | SELoad b fmt idx => Some (b, fmt, idx)
  | _ => None
  end.

(** Match contraction inner dot step: [acc + a * b], [a * b + acc], or [fma(a, b, acc)]. *)
Definition match_dot_step (acc_id : nat) (e : bound_scalar_expr)
    : option (bound_scalar_expr * bound_scalar_expr) :=
  match e with
  | SEFma a b (SECarry c) => if Nat.eqb c acc_id then Some (a, b) else None
  | SEBinary BinAdd (SECarry c) (SEBinary BinMul a b) =>
      if Nat.eqb c acc_id then Some (a, b) else None
  | SEBinary BinAdd (SEBinary BinMul a b) (SECarry c) =>
      if Nat.eqb c acc_id then Some (a, b) else None
  | _ => None
  end.

(** Recognize optional post-dot epilogue:
    scale, causal mask, bias add, residual add, activation (ReLU / SiLU / Tanh). *)
Definition match_relu_expr (e : bound_scalar_expr) : option bound_scalar_expr :=
  match e with
  | SEBinary BinMax a b =>
      if is_fp32_zero b then Some a
      else if is_fp32_zero a then Some b
      else None
  | SESelect (BECmpF FloatOrderedGreater x c1) x' c2 =>
      if is_fp32_zero c1 && is_fp32_zero c2 && bound_scalar_expr_eqb x x'
      then Some x else None
  | _ => None
  end.

Definition as_f32_const (e : bound_scalar_expr) : option Z :=
  match e with SEConstF Binary32 raw => Some raw | _ => None end.

Definition as_carry (e : bound_scalar_expr) : option nat :=
  match e with SECarry cid => Some cid | _ => None end.

Definition as_exp_arg (e : bound_scalar_expr) : option bound_scalar_expr :=
  match e with
  | SEUnary UnaryExp x => Some x
  | SESoftUnary _ x => Some x
  | _ => None
  end.

Definition match_silu_expr (e : bound_scalar_expr) : option bound_scalar_expr :=
  match e with
  | SEUnary UnarySilu x => Some x
  | SEBinary BinDiv x den =>
      match den with
      | SEBinary BinAdd c1 ex =>
          if expr_is_fp32_const fp32_pos_one c1 then
            match as_exp_arg ex with
            | Some (SEUnary UnaryNeg x') =>
                if bound_scalar_expr_eqb x x' then Some x else None
            | _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

Definition match_tanh_expr (e : bound_scalar_expr) : option bound_scalar_expr :=
  match e with
  | SEUnary UnaryTanh x => Some x
  | SEBinary BinDiv num den =>
      match num, den with
      | SEBinary BinSub ex1 c1a, SEBinary BinAdd ex2 c1b =>
          if expr_is_fp32_const fp32_pos_one c1a && expr_is_fp32_const fp32_pos_one c1b then
            match as_exp_arg ex1, as_exp_arg ex2 with
            | Some (SEBinary BinMul c2 x), Some (SEBinary BinMul c2' x') =>
                if expr_is_fp32_const 1073741824 c2 && expr_is_fp32_const 1073741824 c2' &&
                   bound_scalar_expr_eqb x x'
                then Some x else None
            | _, _ => None
            end
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition strip_epilogue_act (e : bound_scalar_expr)
    : bound_scalar_expr * bound_epilogue_act :=
  match match_relu_expr e with
  | Some x => (x, EpiRelu)
  | None =>
      match match_silu_expr e with
      | Some x => (x, EpiSilu)
      | None =>
          match match_tanh_expr e with
          | Some x => (x, EpiTanh)
          | None => (e, EpiNone)
          end
      end
  end.

Definition strip_causal_mask (iv_r iv_c : nat) (e : bound_scalar_expr)
    : bound_scalar_expr * bool :=
  match e with
  | SESelect (BECmpI ULe (IdxVar c) (IdxVar r)) yes (SEConstF Binary32 raw) =>
      if Nat.eqb c iv_c && Nat.eqb r iv_r && Z.eqb raw fp32_neg_inf then
        (yes, true)
      else (e, false)
  | SESelect (BECmpI SLe (IdxVar c) (IdxVar r)) yes (SEConstF Binary32 raw) =>
      if Nat.eqb c iv_c && Nat.eqb r iv_r && Z.eqb raw fp32_neg_inf then
        (yes, true)
      else (e, false)
  | _ => (e, false)
  end.

Definition strip_const_scale (e : bound_scalar_expr)
    : bound_scalar_expr * option Z :=
  match e with
  | SEBinary BinMul x (SEConstF Binary32 raw) => (x, Some raw)
  | SEBinary BinMul (SEConstF Binary32 raw) x => (x, Some raw)
  | _ => (e, None)
  end.

(** Helper: bind the inner [(r, col, k)] contraction core parameterized by
    batch/head affine prefixes [(a_pref, b_pref, c_pref)]. *)
Definition bind_contraction_core
    (bufs : list param_buf_info)
    (batch nqh nkvh : Z)
    (a_pref b_pref c_pref : list (index_atom * Z))
    (env_r : sym_env) (for_r : structured_instruction)
    : option bound_contraction :=
  match match_for_0_to_n_step1 env_r for_r with
  | Some (m, iv_r, [], [], [], [], body_r) =>
      let '(pre_r, tail_r) := split_straight_region body_r in
      match run_straight_instrs false (se_bind_idx env_r iv_r (IdxVar iv_r)) pre_r with
      | None => None
      | Some env_c0 =>
          match tail_r with
          | RegionDo for_c (RegionEnd YieldExit []) =>
              match match_for_0_to_n_step1 env_c0 for_c with
              | Some (n, iv_c, [], [], [], [], body_c) =>
                  let '(pre_c, tail_c) := split_straight_region body_c in
                  match run_straight_instrs false (se_bind_idx env_c0 iv_c (IdxVar iv_c)) pre_c with
                  | None => None
                  | Some env_k0 =>
                      match tail_c with
                      | RegionDo for_k post_c =>
                          match match_for_0_to_n_step1 env_k0 for_k with
                          | Some (k, iv_k, [acc_id], [init_id], [dot_res], [FloatingType Binary32], body_k) =>
                              match se_lookup_float env_k0 init_id with
                              | Some e_init =>
                                  if negb (is_fp32_zero e_init) then None else
                                  let env_k1 := se_bind_float (se_bind_idx env_k0 iv_k (IdxVar iv_k))
                                                  acc_id (SECarry acc_id) in
                                  let '(k_instrs, k_tail) := split_straight_region body_k in
                                  match k_tail with
                                  | RegionEnd YieldExit [y_id] =>
                                      match run_straight_instrs false env_k1 k_instrs with
                                      | None => None
                                      | Some env_k2 =>
                                          match se_lookup_float env_k2 y_id with
                                          | None => None
                                          | Some y_expr =>
                                              match match_dot_step acc_id y_expr with
                                              | None => None
                                              | Some (e_lhs, e_rhs) =>
                                                  let a_mk := (0, a_pref ++ [(AtomVar iv_r, k); (AtomVar iv_k, 1)]) in
                                                  let a_km := (0, a_pref ++ [(AtomVar iv_k, m); (AtomVar iv_r, 1)]) in
                                                  let b_kn := (0, b_pref ++ [(AtomVar iv_k, n); (AtomVar iv_c, 1)]) in
                                                  let b_nk := (0, b_pref ++ [(AtomVar iv_c, k); (AtomVar iv_k, 1)]) in
                                                  let match_lhs :=
                                                    match match_load_affine a_mk e_lhs with
                                                    | Some (lb, lf) => Some (lb, lf, false)
                                                    | None =>
                                                        match match_load_affine a_km e_lhs with
                                                        | Some (lb, lf) => Some (lb, lf, true)
                                                        | None => None
                                                        end
                                                    end in
                                                  let match_rhs :=
                                                    match match_load_affine b_kn e_rhs with
                                                    | Some (rb, rf) => Some (rb, rf, false)
                                                    | None =>
                                                        match match_load_affine b_nk e_rhs with
                                                        | Some (rb, rf) => Some (rb, rf, true)
                                                        | None => None
                                                        end
                                                    end in
                                                  match match_lhs, match_rhs with
                                                  | Some (lb, lf, lhs_t), Some (rb, rf, rhs_t) =>
                                                      let '(post_instrs, post_tail) := split_straight_region post_c in
                                                      match post_tail with
                                                      | RegionEnd YieldExit [] =>
                                                          let env_p0 := se_bind_float env_k0 dot_res (SECarry dot_res) in
                                                          match run_straight_instrs true env_p0 post_instrs with
                                                          | None => None
                                                          | Some env_p1 =>
                                                              match se_stores env_p1 with
                                                              | [st] =>
                                                                  let c_mn := (0, c_pref ++ [(AtomVar iv_r, n); (AtomVar iv_c, 1)]) in
                                                                  if negb (affine_matches (ss_idx st) c_mn) then None else
                                                                  let ob := ss_buf_pos st in
                                                                  let ofmt := ss_buf_fmt st in
                                                                  let '(val0, _) := strip_trunc_from_f32 (ss_val st) in
                                                                  let val_norm := normalize_scalar_expr val0 in
                                                                  let '(val1, epi_act) := strip_epilogue_act val_norm in
                                                                  let '(val2, is_causal) := strip_causal_mask iv_r iv_c val1 in
                                                                  (* Optional residual add [dot + D[r,c]] *)
                                                                  let '(val3, add_opt) :=
                                                                    match val2 with
                                                                    | SEBinary BinAdd x d =>
                                                                        match match_load_affine c_mn d with
                                                                        | Some (db, df) => (x, Some (db, df))
                                                                        | None =>
                                                                            match match_load_affine c_mn x with
                                                                            | Some (db, df) => (d, Some (db, df))
                                                                            | None => (val2, None)
                                                                            end
                                                                        end
                                                                    | _ => (val2, None)
                                                                    end in
                                                                  (* Optional 1D bias add [dot + bias[c]] *)
                                                                  let bias_aff := (0, [(AtomVar iv_c, 1)]) in
                                                                  let '(val4, bias_opt) :=
                                                                    match val3 with
                                                                    | SEBinary BinAdd x d =>
                                                                        match match_load_affine bias_aff d with
                                                                        | Some (bb, bf) => (x, Some (bb, bf))
                                                                        | None =>
                                                                            match match_load_affine bias_aff x with
                                                                            | Some (bb, bf) => (d, Some (bb, bf))
                                                                            | None => (val3, None)
                                                                            end
                                                                        end
                                                                    | _ => (val3, None)
                                                                    end in
                                                                  (* Optional scalar scale [dot * scale] *)
                                                                  let '(val5, scale_opt) := strip_const_scale val4 in
                                                                  let core_ok :=
                                                                    match val5 with
                                                                    | SECarry cid => Nat.eqb cid dot_res
                                                                    | _ => false
                                                                    end in
                                                                  let ext_ok :=
                                                                    match check_buf_extent bufs lb (batch * nqh * m * k),
                                                                          check_buf_extent bufs rb (batch * nkvh * k * n),
                                                                          check_buf_extent bufs ob (batch * nqh * m * n) with
                                                                    | Some _, Some _, Some _ => true
                                                                    | _, _, _ => false
                                                                    end in
                                                                  let bias_ext_ok :=
                                                                    match bias_opt with
                                                                    | None => true
                                                                    | Some (bb, _) =>
                                                                        match check_buf_extent bufs bb n with
                                                                        | Some _ => true | None => false
                                                                        end
                                                                    end in
                                                                  let add_ext_ok :=
                                                                    match add_opt with
                                                                    | None => true
                                                                    | Some (db, _) =>
                                                                        match check_buf_extent bufs db (batch * nqh * m * n) with
                                                                        | Some _ => true | None => false
                                                                        end
                                                                    end in
                                                                  if core_ok && ext_ok && bias_ext_ok && add_ext_ok &&
                                                                     negb (Nat.eqb lb ob) && negb (Nat.eqb rb ob)
                                                                  then
                                                                    Some {|
                                                                      bc_batch := batch;
                                                                      bc_n_q_heads := nqh;
                                                                      bc_n_kv_heads := nkvh;
                                                                      bc_m := m; bc_n := n; bc_k := k;
                                                                      bc_lhs_buf := lb; bc_rhs_buf := rb; bc_out_buf := ob;
                                                                      bc_lhs_fmt := lf; bc_rhs_fmt := rf; bc_out_fmt := ofmt;
                                                                      bc_lhs_transposed := lhs_t;
                                                                      bc_rhs_transposed := rhs_t;
                                                                      bc_scale_raw := scale_opt;
                                                                      bc_causal := is_causal;
                                                                      bc_bias_buf := option_map fst bias_opt;
                                                                      bc_bias_fmt := option_map snd bias_opt;
                                                                      bc_add_buf := option_map fst add_opt;
                                                                      bc_add_fmt := option_map snd add_opt;
                                                                      bc_epilogue := epi_act;
                                                                    |}
                                                                  else None
                                                              | _ => None
                                                              end
                                                          end
                                                      | _ => None
                                                      end
                                                  | _, _ => None
                                                  end
                                              end
                                          end
                                      end
                                  | _ => None
                                  end
                              | None => None
                              end
                          | _ => None
                          end
                      | _ => None
                      end
                  end
              | _ => None
              end
          | _ => None
          end
      end
  | _ => None
  end.

(** Bind 2D GEMM, 3D BMM, or 4D GQA contraction. *)
Definition bind_contraction_stage (fn : decoded_function) : option bound_contraction :=
  match decoded_function_returns fn with
  | _ :: _ => None
  | [] =>
      let env0 := empty_sym_env (decoded_function_parameters fn) in
      let bufs := se_bufs env0 in
      let '(pre0, tail0) := split_straight_region (decoded_body (decoded_function_region fn)) in
      match run_straight_instrs false env0 pre0 with
      | None => None
      | Some env1 =>
          match tail0 with
          | RegionDo top_for (RegionEnd ReturnExit []) =>
              (* Try 2D GEMM first *)
              match bind_contraction_core bufs 1 1 1 [] [] [] env1 top_for with
              | Some c => Some c
              | None =>
                  (* Try 3D BMM or 4D GQA *)
                  match match_for_0_to_n_step1 env1 top_for with
                  | Some (batch, iv_b, [], [], [], [], body_b) =>
                      let '(pre_b, tail_b) := split_straight_region body_b in
                      match run_straight_instrs false (se_bind_idx env1 iv_b (IdxVar iv_b)) pre_b with
                      | None => None
                      | Some env_b =>
                          match tail_b with
                          | RegionDo for2 (RegionEnd YieldExit []) =>
                              (* Peek inner dimensions for 3D BMM *)
                              match match_for_0_to_n_step1 env_b for2 with
                              | Some (d2, iv_2, [], [], [], [], body_2) =>
                                  let '(pre_2, tail_2) := split_straight_region body_2 in
                                  match run_straight_instrs false (se_bind_idx env_b iv_2 (IdxVar iv_2)) pre_2 with
                                  | None => None
                                  | Some env_2 =>
                                      match tail_2 with
                                      | RegionDo for3 (RegionEnd YieldExit []) =>
                                          (* Check if for3 is the [r] loop of a 4D GQA contraction *)
                                          match match_for_0_to_n_step1 env_2 for3 with
                                          | Some (m4, _, [], [], [], [], body_r4) =>
                                              let '(_, tail_r4) := split_straight_region body_r4 in
                                              match tail_r4 with
                                              | RegionDo for_c4 (RegionEnd YieldExit []) =>
                                                  match match_for_0_to_n_step1 env_2 for_c4 with
                                                  | Some (n4, _, [], [], [], [], body_c4) =>
                                                      let '(_, tail_c4) := split_straight_region body_c4 in
                                                      match tail_c4 with
                                                      | RegionDo for_k4 _ =>
                                                          match match_for_0_to_n_step1 env_2 for_k4 with
                                                          | Some (k4, _, [_], [_], [_], [_], _) =>
                                                              (* 4D GQA: batch=batch, nqh=d2, try nkvh divisors of d2 *)
                                                              let try_gqa (g_ratio : Z) : option bound_contraction :=
                                                                if (0 <? g_ratio) && Z.eqb (Z.modulo d2 g_ratio) 0 then
                                                                  let nkvh := d2 / g_ratio in
                                                                  let kv_atom :=
                                                                    if Z.eqb g_ratio 1 then AtomVar iv_2
                                                                    else AtomDiv iv_2 g_ratio in
                                                                  let ap := [(AtomVar iv_b, d2 * m4 * k4); (AtomVar iv_2, m4 * k4)] in
                                                                  let bp := [(AtomVar iv_b, nkvh * k4 * n4); (kv_atom, k4 * n4)] in
                                                                  let cp := [(AtomVar iv_b, d2 * m4 * n4); (AtomVar iv_2, m4 * n4)] in
                                                                  bind_contraction_core bufs batch d2 nkvh ap bp cp env_2 for3
                                                                else None in
                                                              let fix try_ratios (rs : list Z) : option bound_contraction :=
                                                                match rs with
                                                                | [] => None
                                                                | r :: rest =>
                                                                    match try_gqa r with
                                                                    | Some c => Some c
                                                                    | None => try_ratios rest
                                                                    end
                                                                end in
                                                              try_ratios [1; 2; 4; 8; 16; 32; 64; d2]
                                                          | _ =>
                                                              (* Not 4D GQA: try 3D BMM with m=d2 *)
                                                              match match_for_0_to_n_step1 env_2 for3 with
                                                              | Some (n3, _, [], [], [], [], body_3) =>
                                                                  let '(_, tail_3) := split_straight_region body_3 in
                                                                  match tail_3 with
                                                                  | RegionDo for_k3 _ =>
                                                                      match match_for_0_to_n_step1 env_2 for_k3 with
                                                                      | Some (k3, _, [_], [_], [_], [_], _) =>
                                                                          let ap := [(AtomVar iv_b, d2 * k3)] in
                                                                          let bp := [(AtomVar iv_b, k3 * n3)] in
                                                                          let cp := [(AtomVar iv_b, d2 * n3)] in
                                                                          bind_contraction_core bufs batch 1 1 ap bp cp env_b for2
                                                                      | _ => None
                                                                      end
                                                                  | _ => None
                                                                  end
                                                              | _ => None
                                                              end
                                                          end
                                                      | _ =>
                                                          (* 3D BMM where tail_c4 is NOT a nested for_k4 *)
                                                          None
                                                      end
                                                  | _ => None
                                                  end
                                              | _ =>
                                                  (* 3D BMM: for2 is r (m=d2), for3 is c (n=m4), inside body_r4 is for_k *)
                                                  match tail_r4 with
                                                  | RegionDo for_k3 _ =>
                                                      match match_for_0_to_n_step1 env_2 for_k3 with
                                                      | Some (k3, _, [_], [_], [_], [_], _) =>
                                                          let ap := [(AtomVar iv_b, d2 * k3)] in
                                                          let bp := [(AtomVar iv_b, k3 * m4)] in
                                                          let cp := [(AtomVar iv_b, d2 * m4)] in
                                                          bind_contraction_core bufs batch 1 1 ap bp cp env_b for2
                                                      | _ => None
                                                      end
                                                  | _ => None
                                                  end
                                              end
                                          | _ => None
                                          end
                                      | _ => None
                                      end
                                  end
                              | _ => None
                              end
                          | _ => None
                          end
                      end
                  | _ => None
                  end
              end
          | _ => None
          end
      end
  end.

(** Bind RMSNorm (with optional residual add and optional weight) or OnlineSoftmax
    (with optional scale). *)
Definition match_rms_val (row_aff : affine_linear) (e : bound_scalar_expr)
    : option (nat * floating_format * option (nat * floating_format)) :=
  match match_load_affine row_aff e with
  | Some (xb, xf) => Some (xb, xf, None)
  | None =>
      match e with
      | SEBinary BinAdd a b =>
          match match_load_affine row_aff a, match_load_affine row_aff b with
          | Some (xb, xf), Some (rb, rf) => Some (xb, xf, Some (rb, rf))
          | _, _ => None
          end
      | _ => None
      end
  end.

Definition bind_row_reduce_stage (fn : decoded_function) : option bound_row_reduce :=
  match decoded_function_returns fn with
  | _ :: _ => None
  | [] =>
      let env0 := empty_sym_env (decoded_function_parameters fn) in
      let bufs := se_bufs env0 in
      let '(pre0, tail0) := split_straight_region (decoded_body (decoded_function_region fn)) in
      match run_straight_instrs false env0 pre0 with
      | None => None
      | Some env1 =>
          match tail0 with
          | RegionDo for_r (RegionEnd ReturnExit []) =>
              match match_for_0_to_n_step1 env1 for_r with
              | Some (rows, iv_r, [], [], [], [], body_r) =>
                  let '(pre_r, tail_r) := split_straight_region body_r in
                  match run_straight_instrs false (se_bind_idx env1 iv_r (IdxVar iv_r)) pre_r with
                  | None => None
                  | Some env_r =>
                      match tail_r with
                      | RegionDo for_p1 rest1 =>
                          match match_for_0_to_n_step1 env_r for_p1 with
                          | Some (cols, iv_c1, [acc1], [init1], [res1], [FloatingType Binary32], body1) =>
                              let '(ins1, t1) := split_straight_region body1 in
                              match t1 with
                              | RegionEnd YieldExit [y1] =>
                                  let env1' := se_bind_float (se_bind_idx env_r iv_c1 (IdxVar iv_c1))
                                                 acc1 (SECarry acc1) in
                                  match run_straight_instrs false env1' ins1 with
                                  | None => None
                                  | Some env1_end =>
                                      match se_lookup_float env_r init1, se_lookup_float env1_end y1 with
                                      | Some e_init1, Some e_y1 =>
                                          let row_aff1 := (0, [(AtomVar iv_r, cols); (AtomVar iv_c1, 1)]) in
                                          (* Case A: RMSNorm (init = 0.0, y1 = acc + v*v) *)
                                          if is_fp32_zero e_init1 then
                                            let sq_v :=
                                              match e_y1 with
                                              | SEBinary BinAdd (SECarry c) (SEBinary BinMul v1 v2) =>
                                                  if Nat.eqb c acc1 && bound_scalar_expr_eqb v1 v2
                                                  then Some v1 else None
                                              | SEBinary BinAdd (SEBinary BinMul v1 v2) (SECarry c) =>
                                                  if Nat.eqb c acc1 && bound_scalar_expr_eqb v1 v2
                                                  then Some v1 else None
                                              | SEFma v1 v2 (SECarry c) =>
                                                  if Nat.eqb c acc1 && bound_scalar_expr_eqb v1 v2
                                                  then Some v1 else None
                                              | _ => None
                                              end in
                                            match sq_v with
                                            | None => None
                                            | Some v_expr =>
                                                match match_rms_val row_aff1 v_expr with
                                                | None => None
                                                | Some (xb, xf, res_opt) =>
                                                    let '(mid_ins, mid_tail) := split_straight_region rest1 in
                                                    let env_m0 := se_bind_float env_r res1 (SECarry res1) in
                                                    match run_straight_instrs false env_m0 mid_ins with
                                                    | None => None
                                                    | Some env_m1 =>
                                                        match mid_tail with
                                                        | RegionDo for_p2 (RegionEnd YieldExit []) =>
                                                            match match_for_0_to_n_step1 env_m1 for_p2 with
                                                            | Some (cols2, iv_c2, [], [], [], [], body2) =>
                                                                if negb (Z.eqb cols cols2) then None else
                                                                let '(ins2, t2) := split_straight_region body2 in
                                                                match t2 with
                                                                | RegionEnd YieldExit [] =>
                                                                    match run_straight_instrs true (se_bind_idx env_m1 iv_c2 (IdxVar iv_c2)) ins2 with
                                                                    | None => None
                                                                    | Some env2_end =>
                                                                        match se_stores env2_end with
                                                                        | [st] =>
                                                                            let row_aff2 := (0, [(AtomVar iv_r, cols); (AtomVar iv_c2, 1)]) in
                                                                            let w_aff2 := (0, [(AtomVar iv_c2, 1)]) in
                                                                            if negb (affine_matches (ss_idx st) row_aff2) then None else
                                                                            let ob := ss_buf_pos st in
                                                                            let ofmt := ss_buf_fmt st in
                                                                            let '(v_raw, _) := strip_trunc_from_f32 (ss_val st) in
                                                                            let v_norm := normalize_scalar_expr v_raw in
                                                                            (* Peel optional [* w[j]] *)
                                                                            let '(v_now, w_opt) :=
                                                                              match v_norm with
                                                                              | SEBinary BinMul a b =>
                                                                                  match match_load_affine w_aff2 b with
                                                                                  | Some (wb, wf) => (a, Some (wb, wf))
                                                                                  | None =>
                                                                                      match match_load_affine w_aff2 a with
                                                                                      | Some (wb, wf) => (b, Some (wb, wf))
                                                                                      | None => (v_norm, None)
                                                                                      end
                                                                                  end
                                                                              | _ => (v_norm, None)
                                                                              end in
                                                                            (* Expect [v2 * inv_rms] where [inv_rms = rsqrt(res1 * inv_cols + eps)] *)
                                                                            let is_scaled_res (u : bound_scalar_expr) : bool :=
                                                                              match u with
                                                                              | SEBinary BinMul a b =>
                                                                                  (match as_carry a, as_f32_const b with
                                                                                   | Some cid, Some raw =>
                                                                                       Nat.eqb cid res1 && fp32_is_inv_cols (Z.to_nat cols) raw
                                                                                   | _, _ => false end) ||
                                                                                  (match as_carry b, as_f32_const a with
                                                                                   | Some cid, Some raw =>
                                                                                       Nat.eqb cid res1 && fp32_is_inv_cols (Z.to_nat cols) raw
                                                                                   | _, _ => false end)
                                                                              | SEBinary BinDiv a b =>
                                                                                  match as_carry a, as_f32_const b with
                                                                                  | Some cid, Some raw =>
                                                                                      Nat.eqb cid res1 && fp32_is_cols (Z.to_nat cols) raw
                                                                                  | _, _ => false end
                                                                              | _ => false
                                                                              end in
                                                                            let extract_inv_rms (e : bound_scalar_expr) : option Z :=
                                                                              let inner_opt :=
                                                                                match e with
                                                                                | SEUnary UnaryRsqrt u => Some u
                                                                                | SEBinary BinDiv c1 (SEUnary UnarySqrt u) =>
                                                                                    if expr_is_fp32_const fp32_pos_one c1 then Some u else None
                                                                                | _ => None
                                                                                end in
                                                                              match inner_opt with
                                                                              | Some (SEBinary BinAdd a b) =>
                                                                                  if is_scaled_res a then as_f32_const b
                                                                                  else if is_scaled_res b then as_f32_const a
                                                                                  else None
                                                                              | _ => None
                                                                              end in
                                                                            let check_pair (v2 ir : bound_scalar_expr) : option Z :=
                                                                              match match_rms_val row_aff2 v2, extract_inv_rms ir with
                                                                              | Some (xb2, _, res2_opt), Some eps =>
                                                                                  let res_same :=
                                                                                    match res_opt, res2_opt with
                                                                                    | None, None => true
                                                                                    | Some (r1, _), Some (r2, _) => Nat.eqb r1 r2
                                                                                    | _, _ => false
                                                                                    end in
                                                                                  if Nat.eqb xb xb2 && res_same then Some eps else None
                                                                              | _, _ => None
                                                                              end in
                                                                            let eps_opt :=
                                                                              match v_now with
                                                                              | SEBinary BinMul a b =>
                                                                                  match check_pair a b with
                                                                                  | Some eps => Some eps
                                                                                  | None => check_pair b a
                                                                                  end
                                                                              | _ => None
                                                                              end in
                                                                            match eps_opt with
                                                                            | Some eps_raw =>
                                                                                let ok_ext :=
                                                                                  match check_buf_extent bufs xb (rows * cols),
                                                                                        check_buf_extent bufs ob (rows * cols) with
                                                                                  | Some _, Some _ => true | _, _ => false
                                                                                  end in
                                                                                let ok_w :=
                                                                                  match w_opt with
                                                                                  | None => true
                                                                                  | Some (wb, _) =>
                                                                                      match check_buf_extent bufs wb cols with
                                                                                      | Some _ => true | None => false
                                                                                      end
                                                                                  end in
                                                                                let ok_res :=
                                                                                  match res_opt with
                                                                                  | None => true
                                                                                  | Some (rb, _) =>
                                                                                      match check_buf_extent bufs rb (rows * cols) with
                                                                                      | Some _ => true | None => false
                                                                                      end
                                                                                  end in
                                                                                if fp32_bits_valid_rmsnorm_epsb eps_raw && ok_ext && ok_w && ok_res && negb (Nat.eqb xb ob) then
                                                                                  Some {|
                                                                                    brr_kind := RrkRmsNorm eps_raw
                                                                                                  (option_map fst res_opt)
                                                                                                  (option_map fst w_opt);
                                                                                    brr_rows := rows;
                                                                                    brr_cols := cols;
                                                                                    brr_in_buf := xb;
                                                                                    brr_out_buf := ob;
                                                                                    brr_in_fmt := xf;
                                                                                    brr_out_fmt := ofmt;
                                                                                    brr_res_fmt := option_map snd res_opt;
                                                                                    brr_weight_fmt := option_map snd w_opt;
                                                                                  |}
                                                                                else None
                                                                            | None => None
                                                                            end
                                                                        | _ => None
                                                                        end
                                                                    end
                                                                | _ => None
                                                                end
                                                            | _ => None
                                                            end
                                                        | _ => None
                                                        end
                                                    end
                                                end
                                            end
                                          (* Case B: OnlineSoftmax (init = -inf, pass1 = max, pass2 = sum exp, pass3 = div) *)
                                          else if expr_is_fp32_const fp32_neg_inf e_init1 then
                                            let y1_norm := normalize_scalar_expr e_y1 in
                                            let v1_opt :=
                                              match y1_norm with
                                              | SEBinary BinMax v (SECarry c) => if Nat.eqb c acc1 then Some v else None
                                              | SEBinary BinMax (SECarry c) v => if Nat.eqb c acc1 then Some v else None
                                              | _ => None
                                              end in
                                            match v1_opt with
                                            | None => None
                                            | Some v1_raw =>
                                                let '(v1_unsc, sc1_opt) := strip_const_scale v1_raw in
                                                match match_load_affine row_aff1 v1_unsc with
                                                | None => None
                                                | Some (xb, xf) =>
                                                    let '(mid1_ins, mid1_tail) := split_straight_region rest1 in
                                                    let env_m1 := se_bind_float env_r res1 (SECarry res1) in
                                                    match run_straight_instrs false env_m1 mid1_ins with
                                                    | None => None
                                                    | Some env_m1' =>
                                                        match mid1_tail with
                                                        | RegionDo for_p2 rest2 =>
                                                            match match_for_0_to_n_step1 env_m1' for_p2 with
                                                            | Some (cols2, iv_c2, [acc2], [init2], [res2], [FloatingType Binary32], body2) =>
                                                                if negb (Z.eqb cols cols2) then None else
                                                                let '(ins2, t2) := split_straight_region body2 in
                                                                match t2 with
                                                                | RegionEnd YieldExit [y2] =>
                                                                    let env2' := se_bind_float (se_bind_idx env_m1' iv_c2 (IdxVar iv_c2))
                                                                                   acc2 (SECarry acc2) in
                                                                    match run_straight_instrs false env2' ins2 with
                                                                    | None => None
                                                                    | Some env2_end =>
                                                                        match se_lookup_float env_m1' init2, se_lookup_float env2_end y2 with
                                                                        | Some e_init2, Some e_y2 =>
                                                                            if negb (is_fp32_zero e_init2) then None else
                                                                            let y2_norm := normalize_scalar_expr e_y2 in
                                                                            let row_aff2 := (0, [(AtomVar iv_r, cols); (AtomVar iv_c2, 1)]) in
                                                                            let check_exp_arg (ex : bound_scalar_expr) : bool :=
                                                                              match ex with
                                                                              | SEUnary UnaryExp (SEBinary BinSub v (SECarry cmax)) =>
                                                                                  if negb (Nat.eqb cmax res1) then false else
                                                                                  let '(vu, sco) := strip_const_scale v in
                                                                                  match match_load_affine row_aff2 vu with
                                                                                  | Some (xb2, _) =>
                                                                                      Nat.eqb xb xb2 &&
                                                                                      match sc1_opt, sco with
                                                                                      | None, None => true
                                                                                      | Some s1, Some s2 => Z.eqb s1 s2
                                                                                      | _, _ => false
                                                                                      end
                                                                                  | None => false
                                                                                  end
                                                                              | _ => false
                                                                              end in
                                                                            let p2_ok :=
                                                                              match y2_norm with
                                                                              | SEBinary BinAdd (SECarry c) ex => Nat.eqb c acc2 && check_exp_arg ex
                                                                              | SEBinary BinAdd ex (SECarry c) => Nat.eqb c acc2 && check_exp_arg ex
                                                                              | _ => false
                                                                              end in
                                                                            if negb p2_ok then None else
                                                                            let '(mid2_ins, mid2_tail) := split_straight_region rest2 in
                                                                            let env_m2 := se_bind_float env_m1' res2 (SECarry res2) in
                                                                            match run_straight_instrs false env_m2 mid2_ins with
                                                                            | None => None
                                                                            | Some env_m2' =>
                                                                                match mid2_tail with
                                                                                | RegionDo for_p3 (RegionEnd YieldExit []) =>
                                                                                    match match_for_0_to_n_step1 env_m2' for_p3 with
                                                                                    | Some (cols3, iv_c3, [], [], [], [], body3) =>
                                                                                        if negb (Z.eqb cols cols3) then None else
                                                                                        let '(ins3, t3) := split_straight_region body3 in
                                                                                        match t3 with
                                                                                        | RegionEnd YieldExit [] =>
                                                                                            match run_straight_instrs true (se_bind_idx env_m2' iv_c3 (IdxVar iv_c3)) ins3 with
                                                                                            | None => None
                                                                                            | Some env3_end =>
                                                                                                match se_stores env3_end with
                                                                                                | [st] =>
                                                                                                    let row_aff3 := (0, [(AtomVar iv_r, cols); (AtomVar iv_c3, 1)]) in
                                                                                                    if negb (affine_matches (ss_idx st) row_aff3) then None else
                                                                                                    let ob := ss_buf_pos st in
                                                                                                    let ofmt := ss_buf_fmt st in
                                                                                                    let '(v_raw, _) := strip_trunc_from_f32 (ss_val st) in
                                                                                                    let v_norm := normalize_scalar_expr v_raw in
                                                                                                    let check_exp3 (ex : bound_scalar_expr) : bool :=
                                                                                                      match ex with
                                                                                                      | SEUnary UnaryExp (SEBinary BinSub v (SECarry cmax)) =>
                                                                                                          if negb (Nat.eqb cmax res1) then false else
                                                                                                          let '(vu, sco) := strip_const_scale v in
                                                                                                          match match_load_affine row_aff3 vu with
                                                                                                          | Some (xb3, _) =>
                                                                                                              Nat.eqb xb xb3 &&
                                                                                                              match sc1_opt, sco with
                                                                                                              | None, None => true
                                                                                                              | Some s1, Some s2 => Z.eqb s1 s2
                                                                                                              | _, _ => false
                                                                                                              end
                                                                                                          | None => false
                                                                                                          end
                                                                                                      | _ => false
                                                                                                      end in
                                                                                                    let p3_ok :=
                                                                                                      match v_norm with
                                                                                                      | SEBinary BinDiv ex (SECarry csum) => Nat.eqb csum res2 && check_exp3 ex
                                                                                                      | SEBinary BinMul ex (SEUnary UnaryRecip (SECarry csum)) => Nat.eqb csum res2 && check_exp3 ex
                                                                                                      | _ => false
                                                                                                      end in
                                                                                                    let ext_ok :=
                                                                                                      match check_buf_extent bufs xb (rows * cols),
                                                                                                            check_buf_extent bufs ob (rows * cols) with
                                                                                                      | Some _, Some _ => true | _, _ => false
                                                                                                      end in
                                                                                                    if p3_ok && ext_ok && negb (Nat.eqb xb ob) then
                                                                                                      Some {|
                                                                                                        brr_kind := RrkOnlineSoftmax sc1_opt;
                                                                                                        brr_rows := rows;
                                                                                                        brr_cols := cols;
                                                                                                        brr_in_buf := xb;
                                                                                                        brr_out_buf := ob;
                                                                                                        brr_in_fmt := xf;
                                                                                                        brr_out_fmt := ofmt;
                                                                                                        brr_res_fmt := None;
                                                                                                        brr_weight_fmt := None;
                                                                                                      |}
                                                                                                    else None
                                                                                                | _ => None
                                                                                                end
                                                                                            end
                                                                                        | _ => None
                                                                                        end
                                                                                    | _ => None
                                                                                    end
                                                                                | _ => None
                                                                                end
                                                                            end
                                                                        | _, _ => None
                                                                        end
                                                                    end
                                                                | _ => None
                                                                end
                                                            | _ => None
                                                            end
                                                        | _ => None
                                                        end
                                                    end
                                                end
                                            end
                                          else None
                                      | _, _ => None
                                      end
                                  end
                              | _ => None
                              end
                          | _ => None
                          end
                      | _ => None
                      end
                  end
              | _ => None
              end
          | _ => None
          end
      end
  end.

(** Bind 1D or 2D elementwise DAG (single-store, multi-store like 3-output AdamW,
    and split-half RoPE). *)
Fixpoint collect_ew_loads (e : bound_scalar_expr)
    : list (nat * floating_format * index_expr) :=
  match e with
  | SELoad b fmt idx => [(b, fmt, idx)]
  | SEConvert _ _ _ x | SEUnary _ x | SESoftUnary _ x | SEHwUnary _ x =>
      collect_ew_loads x
  | SEBinary _ a b | SESoftBinary _ a b | SEHwBinary _ a b =>
      collect_ew_loads a ++ collect_ew_loads b
  | SEFma a b c =>
      collect_ew_loads a ++ collect_ew_loads b ++ collect_ew_loads c
  | SESelect k y n =>
      collect_ew_loads_bool k ++ collect_ew_loads y ++ collect_ew_loads n
  | _ => []
  end
with collect_ew_loads_bool (k : bound_bool_expr)
    : list (nat * floating_format * index_expr) :=
  match k with
  | BECmpF _ a b => collect_ew_loads a ++ collect_ew_loads b
  | BEAnd a b | BEOr a b => collect_ew_loads_bool a ++ collect_ew_loads_bool b
  | BENot a => collect_ew_loads_bool a
  | BECmpI _ _ _ => []
  end.

Fixpoint dedup_in_bufs (xs : list (nat * floating_format * Z))
    : list (nat * floating_format * Z) :=
  match xs with
  | [] => []
  | (b, f, stride) :: rest =>
      let r := dedup_in_bufs rest in
      if existsb (fun '(b0, _, _) => Nat.eqb b0 b) r then r
      else (b, f, stride) :: r
  end.

Definition bind_elementwise_stage (fn : decoded_function) : option bound_elementwise_dag :=
  match decoded_function_returns fn with
  | _ :: _ => None
  | [] =>
      let env0 := empty_sym_env (decoded_function_parameters fn) in
      let bufs := se_bufs env0 in
      let '(pre0, tail0) := split_straight_region (decoded_body (decoded_function_region fn)) in
      match run_straight_instrs false env0 pre0 with
      | None => None
      | Some env1 =>
          match tail0 with
          | RegionDo for_r (RegionEnd ReturnExit []) =>
              match match_for_0_to_n_step1 env1 for_r with
              | Some (rows, iv_r, [], [], [], [], body_r) =>
                  let '(pre_r, tail_r) := split_straight_region body_r in
                  match run_straight_instrs false (se_bind_idx env1 iv_r (IdxVar iv_r)) pre_r with
                  | None => None
                  | Some env_r =>
                      match tail_r with
                      | RegionDo for_c (RegionEnd YieldExit []) =>
                          (* 2D Elementwise or Split-Half RoPE *)
                          match match_for_0_to_n_step1 env_r for_c with
                          | Some (loop_cols, iv_c, [], [], [], [], body_c) =>
                              let '(ins_c, t_c) := split_straight_region body_c in
                              match t_c with
                              | RegionEnd YieldExit [] =>
                                  match run_straight_instrs true (se_bind_idx env_r iv_c (IdxVar iv_c)) ins_c with
                                  | None => None
                                  | Some env_c =>
                                      let stores := se_stores env_c in
                                      match stores with
                                      | [] => None
                                      | [st1; st2] =>
                                          (* Check Split-Half RoPE first:
                                             st1 at r*(2*H)+j, st2 at r*(2*H)+j+H *)
                                          let full_cols := 2 * loop_cols in
                                          let aff_lo := (0, [(AtomVar iv_r, full_cols); (AtomVar iv_c, 1)]) in
                                          let aff_hi := (loop_cols, [(AtomVar iv_r, full_cols); (AtomVar iv_c, 1)]) in
                                          let aff_cs := (0, [(AtomVar iv_r, loop_cols); (AtomVar iv_c, 1)]) in
                                          let is_rope_stores :=
                                            Nat.eqb (ss_buf_pos st1) (ss_buf_pos st2) &&
                                            affine_matches (ss_idx st1) aff_lo &&
                                            affine_matches (ss_idx st2) aff_hi in
                                          if is_rope_stores then
                                            let '(v_lo, _) := strip_trunc_from_f32 (ss_val st1) in
                                            let '(v_hi, _) := strip_trunc_from_f32 (ss_val st2) in
                                            let match_mul_pair (e : bound_scalar_expr)
                                                : option ((nat * floating_format) * (nat * floating_format)) :=
                                              match e with
                                              | SEBinary BinMul a b =>
                                                  match match_load_affine aff_lo a, match_load_affine aff_cs b with
                                                  | Some p1, Some p2 => Some (p1, p2)
                                                  | _, _ =>
                                                      match match_load_affine aff_lo b, match_load_affine aff_cs a with
                                                      | Some p1, Some p2 => Some (p1, p2)
                                                      | _, _ => None
                                                      end
                                                  end
                                              | _ => None
                                              end in
                                            let match_mul_hi (e : bound_scalar_expr)
                                                : option ((nat * floating_format) * (nat * floating_format)) :=
                                              match e with
                                              | SEBinary BinMul a b =>
                                                  match match_load_affine aff_hi a, match_load_affine aff_cs b with
                                                  | Some p1, Some p2 => Some (p1, p2)
                                                  | _, _ =>
                                                      match match_load_affine aff_hi b, match_load_affine aff_cs a with
                                                      | Some p1, Some p2 => Some (p1, p2)
                                                      | _, _ => None
                                                      end
                                                  end
                                              | _ => None
                                              end in
                                            match v_lo, v_hi with
                                            | SEBinary BinSub t1 t2, SEBinary BinAdd t3 t4 =>
                                                match match_mul_pair t1, match_mul_hi t2,
                                                      match_mul_pair t3, match_mul_hi t4 with
                                                | Some ((xb, xf), (cb, cf)), Some ((xb2, xf2), (sb, sf)),
                                                  Some ((xb3, xf3), (sb2, sf2)), Some ((xb4, xf4), (cb2, cf2)) =>
                                                    if Nat.eqb xb xb2 && Nat.eqb xb xb3 && Nat.eqb xb xb4 &&
                                                       Nat.eqb cb cb2 && Nat.eqb sb sb2 &&
                                                       floating_format_eqb xf xf2 && floating_format_eqb xf xf3 &&
                                                       floating_format_eqb xf xf4 &&
                                                       floating_format_eqb cf cf2 && floating_format_eqb sf sf2 &&
                                                       floating_format_eqb (ss_buf_fmt st1) (ss_buf_fmt st2) &&
                                                       negb (Nat.eqb xb (ss_buf_pos st1)) then
                                                      match check_buf_extent bufs xb (rows * full_cols),
                                                            check_buf_extent bufs cb (rows * loop_cols),
                                                            check_buf_extent bufs sb (rows * loop_cols),
                                                            check_buf_extent bufs (ss_buf_pos st1) (rows * full_cols) with
                                                      | Some _, Some _, Some _, Some _ =>
                                                          Some {|
                                                            bew_rows := rows;
                                                            bew_cols := full_cols;
                                                            bew_loop_cols := loop_cols;
                                                            bew_iv_r := iv_r; bew_iv_c := iv_c;
                                                            bew_is_2d := true;
                                                            bew_in_bufs := [(xb, xf, full_cols); (cb, cf, loop_cols); (sb, sf, loop_cols)];
                                                            bew_stores :=
                                                              [{| bes_out_buf := ss_buf_pos st1; bes_out_fmt := ss_buf_fmt st1;
                                                                  bes_col_offset := 0; bes_expr := normalize_scalar_expr v_lo |};
                                                               {| bes_out_buf := ss_buf_pos st2; bes_out_fmt := ss_buf_fmt st2;
                                                                  bes_col_offset := loop_cols; bes_expr := normalize_scalar_expr v_hi |}];
                                                            bew_is_rope := true;
                                                            bew_rope_x_buf := xb;
                                                            bew_rope_cos_buf := cb;
                                                            bew_rope_sin_buf := sb;
                                                            bew_rope_out_buf := ss_buf_pos st1;
                                                            bew_rope_in_fmt := xf;
                                                            bew_rope_cos_fmt := cf;
                                                            bew_rope_sin_fmt := sf;
                                                            bew_rope_out_fmt := ss_buf_fmt st1;
                                                          |}
                                                      | _, _, _, _ => None
                                                      end
                                                    else None
                                                | _, _, _, _ => None
                                                end
                                            | _, _ => None
                                            end
                                          else
                                            (* Generic 2-store 2D elementwise DAG *)
                                            let row_aff := (0, [(AtomVar iv_r, loop_cols); (AtomVar iv_c, 1)]) in
                                            let ok_sts :=
                                              forallb (fun st =>
                                                affine_matches (ss_idx st) row_aff &&
                                                match check_buf_extent bufs (ss_buf_pos st) (rows * loop_cols) with
                                                | Some _ => true | None => false
                                                end) stores in
                                            if negb ok_sts then None else
                                            let all_loads := flat_map (fun st => collect_ew_loads (ss_val st)) stores in
                                            let ok_loads :=
                                              forallb (fun '(b, _, idx) =>
                                                affine_matches idx row_aff &&
                                                match check_buf_extent bufs b (rows * loop_cols) with
                                                | Some _ => true | None => false
                                                end) all_loads in
                                            if negb ok_loads then None else
                                            let in_bufs := dedup_in_bufs (map (fun '(b, f, _) => (b, f, loop_cols)) all_loads) in
                                            let bstores := map (fun st =>
                                              let '(v, _) := strip_trunc_from_f32 (ss_val st) in
                                              {| bes_out_buf := ss_buf_pos st; bes_out_fmt := ss_buf_fmt st;
                                                 bes_col_offset := 0; bes_expr := normalize_scalar_expr v |}) stores in
                                            Some {|
                                              bew_rows := rows; bew_cols := loop_cols; bew_loop_cols := loop_cols;
                                              bew_iv_r := iv_r; bew_iv_c := iv_c; bew_is_2d := true;
                                              bew_in_bufs := in_bufs; bew_stores := bstores;
                                              bew_is_rope := false;
                                              bew_rope_x_buf := 0%nat; bew_rope_cos_buf := 0%nat;
                                              bew_rope_sin_buf := 0%nat; bew_rope_out_buf := 0%nat;
                                              bew_rope_in_fmt := Binary32; bew_rope_cos_fmt := Binary32;
                                              bew_rope_sin_fmt := Binary32; bew_rope_out_fmt := Binary32;
                                            |}
                                      | _ =>
                                          (* Generic 1-store or >=3-store 2D elementwise DAG (e.g. AdamW, SiLU, tanh) *)
                                          let row_aff := (0, [(AtomVar iv_r, loop_cols); (AtomVar iv_c, 1)]) in
                                          let ok_sts :=
                                            forallb (fun st =>
                                              affine_matches (ss_idx st) row_aff &&
                                              match check_buf_extent bufs (ss_buf_pos st) (rows * loop_cols) with
                                              | Some _ => true | None => false
                                              end) stores in
                                          if negb ok_sts then None else
                                          let all_loads := flat_map (fun st => collect_ew_loads (ss_val st)) stores in
                                          let ok_loads :=
                                            forallb (fun '(b, _, idx) =>
                                              affine_matches idx row_aff &&
                                              match check_buf_extent bufs b (rows * loop_cols) with
                                              | Some _ => true | None => false
                                              end) all_loads in
                                          if negb ok_loads then None else
                                          let in_bufs := dedup_in_bufs (map (fun '(b, f, _) => (b, f, loop_cols)) all_loads) in
                                          let bstores := map (fun st =>
                                            let '(v, _) := strip_trunc_from_f32 (ss_val st) in
                                            {| bes_out_buf := ss_buf_pos st; bes_out_fmt := ss_buf_fmt st;
                                               bes_col_offset := 0; bes_expr := normalize_scalar_expr v |}) stores in
                                          Some {|
                                            bew_rows := rows; bew_cols := loop_cols; bew_loop_cols := loop_cols;
                                            bew_iv_r := iv_r; bew_iv_c := iv_c; bew_is_2d := true;
                                            bew_in_bufs := in_bufs; bew_stores := bstores;
                                            bew_is_rope := false;
                                            bew_rope_x_buf := 0%nat; bew_rope_cos_buf := 0%nat;
                                            bew_rope_sin_buf := 0%nat; bew_rope_out_buf := 0%nat;
                                            bew_rope_in_fmt := Binary32; bew_rope_cos_fmt := Binary32;
                                            bew_rope_sin_fmt := Binary32; bew_rope_out_fmt := Binary32;
                                          |}
                                      end
                                  end
                              | _ => None
                              end
                          | _ => None
                          end
                      | RegionEnd YieldExit [] =>
                          (* 1D Elementwise DAG *)
                          let '(ins1, _) := split_straight_region body_r in
                          match run_straight_instrs true (se_bind_idx env1 iv_r (IdxVar iv_r)) ins1 with
                          | None => None
                          | Some env_end =>
                              let stores := se_stores env_end in
                              match stores with
                              | [] => None
                              | _ =>
                                  let row_aff := (0, [(AtomVar iv_r, 1)]) in
                                  let ok_sts :=
                                    forallb (fun st =>
                                      affine_matches (ss_idx st) row_aff &&
                                      match check_buf_extent bufs (ss_buf_pos st) rows with
                                      | Some _ => true | None => false
                                      end) stores in
                                  if negb ok_sts then None else
                                  let all_loads := flat_map (fun st => collect_ew_loads (ss_val st)) stores in
                                  let ok_loads :=
                                    forallb (fun '(b, _, idx) =>
                                      affine_matches idx row_aff &&
                                      match check_buf_extent bufs b rows with
                                      | Some _ => true | None => false
                                      end) all_loads in
                                  if negb ok_loads then None else
                                  let in_bufs := dedup_in_bufs (map (fun '(b, f, _) => (b, f, 1)) all_loads) in
                                  let bstores := map (fun st =>
                                    let '(v, _) := strip_trunc_from_f32 (ss_val st) in
                                    {| bes_out_buf := ss_buf_pos st; bes_out_fmt := ss_buf_fmt st;
                                       bes_col_offset := 0; bes_expr := normalize_scalar_expr v |}) stores in
                                  Some {|
                                    bew_rows := rows; bew_cols := 1; bew_loop_cols := 1;
                                    bew_iv_r := iv_r; bew_iv_c := iv_r; bew_is_2d := false;
                                    bew_in_bufs := in_bufs; bew_stores := bstores;
                                    bew_is_rope := false;
                                    bew_rope_x_buf := 0%nat; bew_rope_cos_buf := 0%nat;
                                    bew_rope_sin_buf := 0%nat; bew_rope_out_buf := 0%nat;
                                    bew_rope_in_fmt := Binary32; bew_rope_cos_fmt := Binary32;
                                    bew_rope_sin_fmt := Binary32; bew_rope_out_fmt := Binary32;
                                  |}
                              end
                          end
                      | _ => None
                      end
                  end
              | _ => None
              end
          | _ => None
          end
      end
  end.

(** Bind Mamba Selective Scan (1D [state_dim = 1] and 3D [state_dim > 1]).
    [pre_zeroed_y] records an optional preceding 2D zero-init loop [(yb, d, seq_len)]. *)
Definition bind_mamba_inner_scan
    (bufs : list param_buf_info)
    (d_dim s_dim : Z) (iv_d : nat) (iv_s_opt : option nat)
    (pre_zeroed_y : option (nat * Z * Z))
    (env_in : sym_env) (for_t : structured_instruction)
    : option bound_affine_scan :=
  match match_for_0_to_n_step1 env_in for_t with
  | Some (seq_len, iv_t, [h_id], [init_id], [_], [FloatingType Binary32], body_t) =>
      match se_lookup_float env_in init_id with
      | Some e_init =>
          if negb (is_fp32_zero e_init) then None else
          let '(ins_t, tail_t) := split_straight_region body_t in
          match tail_t with
          | RegionEnd YieldExit [y_h] =>
              let env_t0 := se_bind_float (se_bind_idx env_in iv_t (IdxVar iv_t))
                              h_id (SECarry h_id) in
              match run_straight_instrs true env_t0 ins_t with
              | None => None
              | Some env_t1 =>
                  match se_lookup_float env_t1 y_h, se_stores env_t1 with
                  | Some h_next_raw, [st] =>
                      let aff_dl := (0, [(AtomVar iv_d, seq_len); (AtomVar iv_t, 1)]) in
                      let aff_a :=
                        match iv_s_opt with
                        | None => (0, [(AtomVar iv_d, 1)])
                        | Some iv_s => (0, [(AtomVar iv_d, s_dim); (AtomVar iv_s, 1)])
                        end in
                      let aff_sl :=
                        match iv_s_opt with
                        | None => (0, [(AtomVar iv_t, 1)])
                        | Some iv_s => (0, [(AtomVar iv_s, seq_len); (AtomVar iv_t, 1)])
                        end in
                      if negb (affine_matches (ss_idx st) aff_dl) then None else
                      let yb := ss_buf_pos st in
                      let yfmt := ss_buf_fmt st in
                      let pre_zero_ok :=
                        match pre_zeroed_y with
                        | None => Some false
                        | Some (yb0, d0, l0) =>
                            if Nat.eqb yb yb0 && Z.eqb d_dim d0 && Z.eqb seq_len l0
                            then Some true else None
                        end in
                      match pre_zero_ok with
                      | None => None
                      | Some has_pre_zero =>
                      (* h_next = da * h + dbu *)
                      let h_norm := normalize_scalar_expr h_next_raw in
                      let match_h :=
                        match h_norm with
                        | SEBinary BinAdd (SEBinary BinMul a b) dbu =>
                            match as_carry b with
                            | Some cid => if Nat.eqb cid h_id then Some (a, dbu) else None
                            | None =>
                                match as_carry a with
                                | Some cid => if Nat.eqb cid h_id then Some (b, dbu) else None
                                | None => None
                                end
                            end
                        | _ => None
                        end in
                      match match_h with
                      | None => None
                      | Some (da_expr, dbu_expr) =>
                          (* da = exp(delta * a * exp_scale?) *)
                          let match_da :=
                            match da_expr with
                            | SEUnary (UnaryExpScaled sc) (SEBinary BinMul p1 p2) =>
                                Some (p1, p2, Some sc)
                            | SEUnary UnaryExp arg =>
                                match arg with
                                | SEBinary BinMul u v =>
                                    match u, as_f32_const v with
                                    | SEBinary BinMul p1 p2, Some sc => Some (p1, p2, Some sc)
                                    | _, _ => Some (u, v, None)
                                    end
                                | _ => None
                                end
                            | _ => None
                            end in
                          match match_da with
                          | None => None
                          | Some (p1, p2, esc_opt) =>
                              let da_bufs :=
                                match match_load_affine aff_dl p1, match_load_affine aff_a p2 with
                                | Some (db, df), Some (ab, af) =>
                                    if floating_format_eqb df af then Some (db, df, ab) else None
                                | _, _ =>
                                    match match_load_affine aff_dl p2, match_load_affine aff_a p1 with
                                    | Some (db, df), Some (ab, af) =>
                                        if floating_format_eqb df af then Some (db, df, ab) else None
                                    | _, _ => None
                                    end
                                end in
                              match da_bufs with
                              | None => None
                              | Some (delta_b, in_fmt, a_b) =>
                                  (* dbu = (delta * b) * u; ALL 5 input formats must match [in_fmt] *)
                                  let match_dbu :=
                                    match dbu_expr with
                                    | SEBinary BinMul (SEBinary BinMul x1 x2) x3 =>
                                        match match_load_affine aff_dl x1,
                                              match_load_affine aff_sl x2,
                                              match_load_affine aff_dl x3 with
                                        | Some (db2, df2), Some (bb, bf), Some (ub, uf) =>
                                            if Nat.eqb db2 delta_b &&
                                               floating_format_eqb in_fmt df2 &&
                                               floating_format_eqb in_fmt bf &&
                                               floating_format_eqb in_fmt uf
                                            then Some (bb, ub) else None
                                        | _, _, _ => None
                                        end
                                    | _ => None
                                    end in
                                  match match_dbu with
                                  | None => None
                                  | Some (b_b, u_b) =>
                                      (* store = (y_old / select(si==0, 0, y_old) +)? h_next * c *)
                                      let '(st_v, _) := strip_trunc_from_f32 (ss_val st) in
                                      let st_norm := normalize_scalar_expr st_v in
                                      let is_iv_eq0 (iv_s : nat) (k : bound_bool_expr) : bool :=
                                        match k with
                                        | BECmpI Eq (IdxVar v) (IdxConst 0)
                                        | BECmpI Eq (IdxConst 0) (IdxVar v) => Nat.eqb v iv_s
                                        | _ => false
                                        end in
                                      let is_iv_ne0 (iv_s : nat) (k : bound_bool_expr) : bool :=
                                        match k with
                                        | BECmpI Ne (IdxVar v) (IdxConst 0)
                                        | BECmpI Ne (IdxConst 0) (IdxVar v)
                                        | BECmpI SGt (IdxVar v) (IdxConst 0)
                                        | BECmpI UGt (IdxVar v) (IdxConst 0) => Nat.eqb v iv_s
                                        | _ => false
                                        end in
                                      let is_y_old_load (e : bound_scalar_expr) : bool :=
                                        match match_load_affine aff_dl e with
                                        | Some (yb2, yf2) =>
                                            Nat.eqb yb yb2 && floating_format_eqb yfmt yf2
                                        | None => false
                                        end in
                                      let match_y_base (iv_s : nat) (e : bound_scalar_expr)
                                          : option bool :=
                                        if is_y_old_load e then Some true
                                        else
                                          match e with
                                          | SESelect cond yes no =>
                                              if is_iv_eq0 iv_s cond && is_fp32_zero yes && is_y_old_load no
                                              then Some false
                                              else if is_iv_ne0 iv_s cond && is_y_old_load yes && is_fp32_zero no
                                              then Some false
                                              else None
                                          | _ => None
                                          end in
                                      let hc_opt : option (bound_scalar_expr * bool) :=
                                        match iv_s_opt with
                                        | None => Some (st_norm, false)
                                        | Some iv_s =>
                                            match st_norm with
                                            | SEBinary BinAdd a b =>
                                                match match_y_base iv_s a with
                                                | Some acc => Some (b, acc)
                                                | None =>
                                                    match match_y_base iv_s b with
                                                    | Some acc => Some (a, acc)
                                                    | None => None
                                                    end
                                                end
                                            | SESelect cond yes no =>
                                                if is_iv_eq0 iv_s cond then
                                                  match no with
                                                  | SEBinary BinAdd a b =>
                                                      if is_y_old_load a && bound_scalar_expr_eqb b yes then Some (yes, false)
                                                      else if is_y_old_load b && bound_scalar_expr_eqb a yes then Some (yes, false)
                                                      else None
                                                  | _ => None
                                                  end
                                                else if is_iv_ne0 iv_s cond then
                                                  match yes with
                                                  | SEBinary BinAdd a b =>
                                                      if is_y_old_load a && bound_scalar_expr_eqb b no then Some (no, false)
                                                      else if is_y_old_load b && bound_scalar_expr_eqb a no then Some (no, false)
                                                      else None
                                                  | _ => None
                                                  end
                                                else None
                                            | _ => None
                                            end
                                        end in
                                      let c_opt :=
                                        match hc_opt with
                                        | Some (SEBinary BinMul x y, body_accum_y) =>
                                            let eff_accum_y := body_accum_y && negb has_pre_zero in
                                            if bound_scalar_expr_eqb x h_norm then
                                              match match_load_affine aff_sl y with
                                              | Some (cb, cf) =>
                                                  if floating_format_eqb in_fmt cf then Some (cb, eff_accum_y) else None
                                              | None => None
                                              end
                                            else if bound_scalar_expr_eqb y h_norm then
                                              match match_load_affine aff_sl x with
                                              | Some (cb, cf) =>
                                                  if floating_format_eqb in_fmt cf then Some (cb, eff_accum_y) else None
                                              | None => None
                                              end
                                            else None
                                        | _ => None
                                        end in
                                      match c_opt with
                                      | None => None
                                      | Some (c_b, accum_y) =>
                                          let ok_ext :=
                                            match check_buf_extent bufs delta_b (d_dim * seq_len),
                                                  check_buf_extent bufs u_b (d_dim * seq_len),
                                                  check_buf_extent bufs a_b (d_dim * s_dim),
                                                  check_buf_extent bufs b_b (s_dim * seq_len),
                                                  check_buf_extent bufs c_b (s_dim * seq_len),
                                                  check_buf_extent bufs yb (d_dim * seq_len) with
                                            | Some _, Some _, Some _, Some _, Some _, Some _ => true
                                            | _, _, _, _, _, _ => false
                                            end in
                                          if ok_ext then
                                            Some {|
                                              bas_d := d_dim;
                                              bas_seq_len := seq_len;
                                              bas_state_dim := s_dim;
                                              bas_delta_buf := delta_b;
                                              bas_u_buf := u_b;
                                              bas_a_buf := a_b;
                                              bas_b_buf := b_b;
                                              bas_c_buf := c_b;
                                              bas_y_buf := yb;
                                              bas_in_fmt := in_fmt;
                                              bas_out_fmt := yfmt;
                                              bas_exp_scale_raw := esc_opt;
                                              bas_accum_y := accum_y;
                                            |}
                                          else None
                                      end
                                  end
                              end
                          end
                      end
                      end
                  | _, _ => None
                  end
              end
          | _ => None
          end
      | None => None
      end
  | _ => None
  end.

Definition match_y_zero_init_loop (env1 : sym_env) (for_z : structured_instruction)
    : option (nat * Z * Z) :=
  match match_for_0_to_n_step1 env1 for_z with
  | Some (d0, iv_d, [], [], [], [], body_d) =>
      let '(pre_d, tail_d) := split_straight_region body_d in
      match run_straight_instrs false (se_bind_idx env1 iv_d (IdxVar iv_d)) pre_d with
      | None => None
      | Some env_d =>
          match tail_d with
          | RegionDo for_t (RegionEnd YieldExit []) =>
              match match_for_0_to_n_step1 env_d for_t with
              | Some (l0, iv_t, [], [], [], [], body_t) =>
                  let '(ins_t, tail_t) := split_straight_region body_t in
                  match tail_t with
                  | RegionEnd YieldExit [] =>
                      match run_straight_instrs true (se_bind_idx env_d iv_t (IdxVar iv_t)) ins_t with
                      | Some env_t1 =>
                          match se_stores env_t1 with
                          | [st] =>
                              let aff_dl := (0, [(AtomVar iv_d, l0); (AtomVar iv_t, 1)]) in
                              let '(st_v, _) := strip_trunc_from_f32 (ss_val st) in
                              let st_norm := normalize_scalar_expr st_v in
                              let is_zero_val :=
                                is_fp32_zero st_norm ||
                                match st_norm with
                                | SEConstF fmt raw => floating_format_eqb fmt (ss_buf_fmt st) && Z.eqb raw 0
                                | _ => false
                                end in
                              if affine_matches (ss_idx st) aff_dl && is_zero_val
                              then Some (ss_buf_pos st, d0, l0)
                              else None
                          | _ => None
                          end
                      | None => None
                      end
                  | _ => None
                  end
              | _ => None
              end
          | _ => None
          end
      end
  | _ => None
  end.

Definition bind_mamba_main_loop
    (bufs : list param_buf_info) (pre_zeroed_y : option (nat * Z * Z))
    (env1 : sym_env) (for_d : structured_instruction) : option bound_affine_scan :=
  match match_for_0_to_n_step1 env1 for_d with
  | Some (d_dim, iv_d, [], [], [], [], body_d) =>
      let '(pre_d, tail_d) := split_straight_region body_d in
      match run_straight_instrs false (se_bind_idx env1 iv_d (IdxVar iv_d)) pre_d with
      | None => None
      | Some env_d =>
          match tail_d with
          | RegionDo for_next (RegionEnd YieldExit []) =>
              (* Try 1D [state_dim = 1] first *)
              match bind_mamba_inner_scan bufs d_dim 1 iv_d None pre_zeroed_y env_d for_next with
              | Some sc => Some sc
              | None =>
                  (* Try 3D [state_dim > 1] *)
                  match match_for_0_to_n_step1 env_d for_next with
                  | Some (s_dim, iv_s, [], [], [], [], body_s) =>
                      let '(pre_s, tail_s) := split_straight_region body_s in
                      match run_straight_instrs false (se_bind_idx env_d iv_s (IdxVar iv_s)) pre_s with
                      | None => None
                      | Some env_s =>
                          match tail_s with
                          | RegionDo for_t (RegionEnd YieldExit []) =>
                              bind_mamba_inner_scan bufs d_dim s_dim iv_d (Some iv_s) pre_zeroed_y env_s for_t
                          | _ => None
                          end
                      end
                  | _ => None
                  end
              end
          | _ => None
          end
      end
  | _ => None
  end.

Definition bind_affine_scan_stage (fn : decoded_function) : option bound_affine_scan :=
  match decoded_function_returns fn with
  | _ :: _ => None
  | [] =>
      let env0 := empty_sym_env (decoded_function_parameters fn) in
      let bufs := se_bufs env0 in
      let '(pre0, tail0) := split_straight_region (decoded_body (decoded_function_region fn)) in
      match run_straight_instrs false env0 pre0 with
      | None => None
      | Some env1 =>
          match tail0 with
          | RegionDo for_d (RegionEnd ReturnExit []) =>
              bind_mamba_main_loop bufs None env1 for_d
          | RegionDo for_z rest0 =>
              match match_y_zero_init_loop env1 for_z with
              | None => None
              | Some pz =>
                  let '(pre1, tail1) := split_straight_region rest0 in
                  match run_straight_instrs false env1 pre1 with
                  | None => None
                  | Some env2 =>
                      match tail1 with
                      | RegionDo for_d (RegionEnd ReturnExit []) =>
                          bind_mamba_main_loop bufs (Some pz) env2 for_d
                      | _ => None
                      end
                  end
              end
          | _ => None
          end
      end
  end.

Definition bind_scf_stage_func (fn : decoded_function) : option bound_scf_stage :=
  match bind_contraction_stage fn with
  | Some c => Some (StageContraction c)
  | None =>
      match bind_row_reduce_stage fn with
      | Some r => Some (StageRowReduce r)
      | None =>
          match bind_affine_scan_stage fn with
          | Some s => Some (StageAffineScan s)
          | None =>
              match bind_elementwise_stage fn with
              | Some e => Some (StageElemwise e)
              | None => None
              end
          end
      end
  end.

(** Pipeline stage lookup & buffer-position remapping. *)

Definition find_decoded_function (funcs : list decoded_function) (sym : string)
    : option decoded_function :=
  find (fun f => String.eqb (decoded_function_symbol f) sym) funcs.

Fixpoint stage_buf_arg_map (pos : nat) (args : list pipeline_stage_arg)
    : list (nat * nat) :=
  match args with
  | [] => []
  | StageBufferArg bid :: rest => (pos, bid) :: stage_buf_arg_map (S pos) rest
  | _ :: rest => stage_buf_arg_map (S pos) rest
  end.

Definition map_pos_to_pbuf (m : list (nat * nat)) (pos : nat) : option nat :=
  env_find m pos.

Definition map_pos_opt_to_pbuf (m : list (nat * nat)) (o : option nat)
    : option (option nat) :=
  match o with
  | None => Some None
  | Some pos => option_map Some (map_pos_to_pbuf m pos)
  end.

Fixpoint remap_expr_bufs (m : list (nat * nat)) (e : bound_scalar_expr)
    : option bound_scalar_expr :=
  match e with
  | SEConstF f r => Some (SEConstF f r)
  | SEParamFloat p f => Some (SEParamFloat p f)
  | SECarry c => Some (SECarry c)
  | SELoad pos f idx =>
      match map_pos_to_pbuf m pos with
      | Some bid => Some (SELoad bid f idx)
      | None => None
      end
  | SEConvert s d sat x =>
      option_map (SEConvert s d sat) (remap_expr_bufs m x)
  | SEUnary op x =>
      option_map (SEUnary op) (remap_expr_bufs m x)
  | SEBinary op a b =>
      match remap_expr_bufs m a, remap_expr_bufs m b with
      | Some a', Some b' => Some (SEBinary op a' b')
      | _, _ => None
      end
  | SEFma a b c =>
      match remap_expr_bufs m a, remap_expr_bufs m b, remap_expr_bufs m c with
      | Some a', Some b', Some c' => Some (SEFma a' b' c')
      | _, _, _ => None
      end
  | SESelect k y n =>
      match remap_bool_bufs m k, remap_expr_bufs m y, remap_expr_bufs m n with
      | Some k', Some y', Some n' => Some (SESelect k' y' n')
      | _, _, _ => None
      end
  | SESoftUnary alg x => option_map (SESoftUnary alg) (remap_expr_bufs m x)
  | SEHwUnary alg x => option_map (SEHwUnary alg) (remap_expr_bufs m x)
  | SESoftBinary alg a b =>
      match remap_expr_bufs m a, remap_expr_bufs m b with
      | Some a', Some b' => Some (SESoftBinary alg a' b')
      | _, _ => None
      end
  | SEHwBinary alg a b =>
      match remap_expr_bufs m a, remap_expr_bufs m b with
      | Some a', Some b' => Some (SEHwBinary alg a' b')
      | _, _ => None
      end
  end
with remap_bool_bufs (m : list (nat * nat)) (k : bound_bool_expr)
    : option bound_bool_expr :=
  match k with
  | BECmpF p a b =>
      match remap_expr_bufs m a, remap_expr_bufs m b with
      | Some a', Some b' => Some (BECmpF p a' b')
      | _, _ => None
      end
  | BECmpI p a b => Some (BECmpI p a b)
  | BEAnd a b =>
      match remap_bool_bufs m a, remap_bool_bufs m b with
      | Some a', Some b' => Some (BEAnd a' b')
      | _, _ => None
      end
  | BEOr a b =>
      match remap_bool_bufs m a, remap_bool_bufs m b with
      | Some a', Some b' => Some (BEOr a' b')
      | _, _ => None
      end
  | BENot a => option_map BENot (remap_bool_bufs m a)
  end.

Definition remap_stage_to_pbufs (m : list (nat * nat)) (st : bound_scf_stage)
    : option bound_scf_stage :=
  match st with
  | StageContraction c =>
      match map_pos_to_pbuf m (bc_lhs_buf c),
            map_pos_to_pbuf m (bc_rhs_buf c),
            map_pos_to_pbuf m (bc_out_buf c),
            map_pos_opt_to_pbuf m (bc_bias_buf c),
            map_pos_opt_to_pbuf m (bc_add_buf c) with
      | Some lb, Some rb, Some ob, Some bb, Some ab =>
          let bb_ok := match bb with Some b => negb (Nat.eqb b ob) | None => true end in
          let ab_ok := match ab with Some a => negb (Nat.eqb a ob) | None => true end in
          if negb (negb (Nat.eqb lb ob) && negb (Nat.eqb rb ob) && bb_ok && ab_ok) then None else
          Some (StageContraction {|
            bc_batch := bc_batch c; bc_n_q_heads := bc_n_q_heads c;
            bc_n_kv_heads := bc_n_kv_heads c;
            bc_m := bc_m c; bc_n := bc_n c; bc_k := bc_k c;
            bc_lhs_buf := lb; bc_rhs_buf := rb; bc_out_buf := ob;
            bc_lhs_fmt := bc_lhs_fmt c; bc_rhs_fmt := bc_rhs_fmt c;
            bc_out_fmt := bc_out_fmt c;
            bc_lhs_transposed := bc_lhs_transposed c;
            bc_rhs_transposed := bc_rhs_transposed c;
            bc_scale_raw := bc_scale_raw c; bc_causal := bc_causal c;
            bc_bias_buf := bb; bc_bias_fmt := bc_bias_fmt c; bc_add_buf := ab;
            bc_add_fmt := bc_add_fmt c; bc_epilogue := bc_epilogue c;
          |})
      | _, _, _, _, _ => None
      end
  | StageRowReduce r =>
      match map_pos_to_pbuf m (brr_in_buf r),
            map_pos_to_pbuf m (brr_out_buf r) with
      | Some ib, Some ob =>
          if Nat.eqb ib ob then None else
          match brr_kind r with
          | RrkRmsNorm eps res_o w_o =>
              match map_pos_opt_to_pbuf m res_o, map_pos_opt_to_pbuf m w_o with
              | Some ro', Some wo' =>
                  let ro_ok := match ro' with Some rb => negb (Nat.eqb rb ob) | None => true end in
                  let wo_ok := match wo' with Some wb => negb (Nat.eqb wb ob) | None => true end in
                  if negb (ro_ok && wo_ok) then None else
                  Some (StageRowReduce {|
                    brr_kind := RrkRmsNorm eps ro' wo';
                    brr_rows := brr_rows r; brr_cols := brr_cols r;
                    brr_in_buf := ib; brr_out_buf := ob;
                    brr_in_fmt := brr_in_fmt r; brr_out_fmt := brr_out_fmt r;
                    brr_res_fmt := brr_res_fmt r; brr_weight_fmt := brr_weight_fmt r;
                  |})
              | _, _ => None
              end
          | RrkOnlineSoftmax sc_o =>
              Some (StageRowReduce {|
                brr_kind := RrkOnlineSoftmax sc_o;
                brr_rows := brr_rows r; brr_cols := brr_cols r;
                brr_in_buf := ib; brr_out_buf := ob;
                brr_in_fmt := brr_in_fmt r; brr_out_fmt := brr_out_fmt r;
                brr_res_fmt := None; brr_weight_fmt := None;
              |})
          end
      | _, _ => None
      end
  | StageElemwise e =>
      let fix map_ins (xs : list (nat * floating_format * Z))
          : option (list (nat * floating_format * Z)) :=
        match xs with
        | [] => Some []
        | (pos, f, str) :: rest =>
            match map_pos_to_pbuf m pos, map_ins rest with
            | Some bid, Some r => Some ((bid, f, str) :: r)
            | _, _ => None
            end
        end in
      let fix map_sts (xs : list bound_elemwise_store)
          : option (list bound_elemwise_store) :=
        match xs with
        | [] => Some []
        | s :: rest =>
            match map_pos_to_pbuf m (bes_out_buf s),
                  remap_expr_bufs m (bes_expr s),
                  map_sts rest with
            | Some ob, Some ex', Some r =>
                Some ({| bes_out_buf := ob; bes_out_fmt := bes_out_fmt s;
                         bes_col_offset := bes_col_offset s; bes_expr := ex' |} :: r)
            | _, _, _ => None
            end
        end in
      match map_ins (bew_in_bufs e), map_sts (bew_stores e) with
      | Some ins', Some sts' =>
          if bew_is_rope e then
            match map_pos_to_pbuf m (bew_rope_x_buf e),
                  map_pos_to_pbuf m (bew_rope_cos_buf e),
                  map_pos_to_pbuf m (bew_rope_sin_buf e),
                  map_pos_to_pbuf m (bew_rope_out_buf e) with
            | Some xb, Some cb, Some sb, Some ob =>
                Some (StageElemwise {|
                  bew_rows := bew_rows e; bew_cols := bew_cols e;
                  bew_loop_cols := bew_loop_cols e;
                  bew_iv_r := bew_iv_r e; bew_iv_c := bew_iv_c e;
                  bew_is_2d := bew_is_2d e;
                  bew_in_bufs := ins'; bew_stores := sts';
                  bew_is_rope := true;
                  bew_rope_x_buf := xb; bew_rope_cos_buf := cb;
                  bew_rope_sin_buf := sb; bew_rope_out_buf := ob;
                  bew_rope_in_fmt := bew_rope_in_fmt e;
                  bew_rope_cos_fmt := bew_rope_cos_fmt e;
                  bew_rope_sin_fmt := bew_rope_sin_fmt e;
                  bew_rope_out_fmt := bew_rope_out_fmt e;
                |})
            | _, _, _, _ => None
            end
          else
            Some (StageElemwise {|
              bew_rows := bew_rows e; bew_cols := bew_cols e;
              bew_loop_cols := bew_loop_cols e;
              bew_iv_r := bew_iv_r e; bew_iv_c := bew_iv_c e;
              bew_is_2d := bew_is_2d e;
              bew_in_bufs := ins'; bew_stores := sts';
              bew_is_rope := false;
              bew_rope_x_buf := 0%nat; bew_rope_cos_buf := 0%nat;
              bew_rope_sin_buf := 0%nat; bew_rope_out_buf := 0%nat;
              bew_rope_in_fmt := Binary32; bew_rope_cos_fmt := Binary32;
              bew_rope_sin_fmt := Binary32; bew_rope_out_fmt := Binary32;
            |})
      | _, _ => None
      end
  | StageAffineScan s =>
      match map_pos_to_pbuf m (bas_delta_buf s),
            map_pos_to_pbuf m (bas_u_buf s),
            map_pos_to_pbuf m (bas_a_buf s),
            map_pos_to_pbuf m (bas_b_buf s),
            map_pos_to_pbuf m (bas_c_buf s),
            map_pos_to_pbuf m (bas_y_buf s) with
      | Some db, Some ub, Some ab, Some bb, Some cb, Some yb =>
          Some (StageAffineScan {|
            bas_d := bas_d s; bas_seq_len := bas_seq_len s;
            bas_state_dim := bas_state_dim s;
            bas_delta_buf := db; bas_u_buf := ub; bas_a_buf := ab;
            bas_b_buf := bb; bas_c_buf := cb; bas_y_buf := yb;
            bas_in_fmt := bas_in_fmt s; bas_out_fmt := bas_out_fmt s;
            bas_exp_scale_raw := bas_exp_scale_raw s;
            bas_accum_y := bas_accum_y s;
          |})
      | _, _, _, _, _, _ => None
      end
  end.

Definition opt_nat_to_list (o : option nat) : list nat :=
  match o with
  | Some x => [x]
  | None => []
  end.

Definition bound_stage_read_bufs (st : bound_scf_stage) : list nat :=
  match st with
  | StageContraction c =>
      [bc_lhs_buf c; bc_rhs_buf c] ++
      opt_nat_to_list (bc_bias_buf c) ++
      opt_nat_to_list (bc_add_buf c)
  | StageRowReduce r =>
      [brr_in_buf r] ++
      match brr_kind r with
      | RrkRmsNorm _ res_o w_o => opt_nat_to_list res_o ++ opt_nat_to_list w_o
      | RrkOnlineSoftmax _ => []
      end
  | StageElemwise e =>
      if bew_is_rope e then
        [bew_rope_x_buf e; bew_rope_cos_buf e; bew_rope_sin_buf e]
      else
        map (fun '(b, _, _) => b) (bew_in_bufs e)
  | StageAffineScan s =>
      [bas_delta_buf s; bas_u_buf s; bas_a_buf s; bas_b_buf s; bas_c_buf s] ++
      (if bas_accum_y s then [bas_y_buf s] else [])
  end.

Definition bound_stage_write_bufs (st : bound_scf_stage) : list nat :=
  match st with
  | StageContraction c => [bc_out_buf c]
  | StageRowReduce r => [brr_out_buf r]
  | StageElemwise e =>
      if bew_is_rope e then [bew_rope_out_buf e]
      else nat_dedup (map bes_out_buf (bew_stores e))
  | StageAffineScan s => [bas_y_buf s]
  end.

Definition bind_scf_pipeline_stage
    (prog : pipeline_program) (funcs : list decoded_function) (sid : nat)
    : option bound_pipeline_stage :=
  match nth_error (pp_stages prog) sid with
  | None => None
  | Some call =>
      match find_decoded_function funcs (psc_symbol call) with
      | None => None
      | Some fn =>
          let amap := stage_buf_arg_map 0%nat (psc_args call) in
          let map_positions (ps : list nat) : list nat :=
            flat_map (fun pos =>
              match map_pos_to_pbuf amap pos with
              | Some bid => [bid]
              | None => []
              end) ps in
          let mapped_writes := nat_dedup (map_positions (psc_writes call)) in
          match bind_scf_stage_func fn with
          | None => None
          | Some st =>
              match remap_stage_to_pbufs amap st with
              | None => None
              | Some st' =>
                  let ast_reads := nat_dedup (bound_stage_read_bufs st') in
                  let ast_writes := nat_dedup (bound_stage_write_bufs st') in
                  if negb (forallb (fun b => nat_inb b mapped_writes) ast_writes)
                  then None
                  else
                    Some {|
                      bps_stage_idx := sid;
                      bps_id := psc_id call;
                      bps_symbol := psc_symbol call;
                      bps_arg_bufs := amap;
                      bps_reads := ast_reads;
                      bps_writes := ast_writes;
                      bps_stage := st';
                    |}
              end
          end
      end
  end.

Fixpoint bind_scf_pipeline_slice
    (prog : pipeline_program) (funcs : list decoded_function) (sids : list nat)
    : option (list bound_pipeline_stage) :=
  match sids with
  | [] => Some []
  | sid :: rest =>
      match bind_scf_pipeline_stage prog funcs sid,
            bind_scf_pipeline_slice prog funcs rest with
      | Some st, Some sts => Some (st :: sts)
      | _, _ => None
      end
  end.

(** ** 2. Shared Tile Builder, FP32 Scalar Decode, and [dims_opt]-Exact DAG Compilers *)

Definition fp32_bits_to_trn_scalar (raw : Z) : option tile_scalar :=
  let sign := Z.testbit raw 31 in
  let exp  := Z.land (Z.shiftr raw 23) 255 in
  let frac := Z.land raw 8388607 in
  if (exp =? 0) && (frac =? 0) then Some (TscInt 0)
  else if exp =? 255 then
    if frac =? 0 then Some (TscSci (if sign then -1 else 1) 30)
    else None
  else if exp =? 0 then
    let sfrac := if sign then -frac else frac in
    Some (TscRatio sfrac (Z.shiftl 1 149))
  else
    let sig := Z.shiftl 1 23 + frac in
    let ssig := if sign then -sig else sig in
    if 150 <=? exp then Some (TscInt (Z.shiftl ssig (exp - 150)))
    else Some (TscRatio ssig (Z.shiftl 1 (150 - exp))).

Definition fp32_bits_to_tpu_scalar (raw : Z) : option tile_scalar :=
  if raw =? fp32_pos_zero then Some (TscInt 0)
  else if raw =? fp32_neg_zero then Some (TscInt 0)
  else if raw =? fp32_pos_one then Some (TscInt 1)
  else if raw =? fp32_neg_one then Some (TscInt (-1))
  else
    let sign := Z.testbit raw 31 in
    let exp  := Z.land (Z.shiftr raw 23) 255 in
    let frac := Z.land raw 8388607 in
    if exp =? 255 then
      if frac =? 0 then Some (TscSci (if sign then -1 else 1) 30)
      else None
    else if (exp =? 0) && (frac =? 0) then Some (TscInt 0)
    else
      let e2  := if exp =? 0 then -149 else exp - 150 in
      let sig := if exp =? 0 then frac else Z.shiftl 1 23 + frac in
      if 0 <=? e2 then
        let v := Z.shiftl sig e2 in
        Some (TscInt (if sign then -v else v))
      else
        let e10 := ((e2 + 23) * 30103) / 100000 - 9 in
        let p10 := -e10 in
        let p2  := e2 + p10 in
        let num0 := if 0 <=? p10 then sig * Z.pow 5 p10 else sig in
        let den0 := if 0 <=? p10 then 1 else Z.pow 5 (-p10) in
        let '(num, den) :=
          if 0 <=? p2 then (Z.shiftl num0 p2, den0)
          else (num0, Z.shiftl den0 (-p2)) in
        let mant := (2 * num + den) / (2 * den) in
        let smant := if sign then -mant else mant in
        Some (TscSci smant e10).

(** Lightweight functional statement & tile-ID builder. *)
Record tp_builder := {
  tpb_next_tid : nat;
  tpb_stmts_rev : list tile_stmt;
}.

Definition tpb_empty : tp_builder :=
  {| tpb_next_tid := 0%nat; tpb_stmts_rev := [] |}.

Definition tpb_from (tid : nat) : tp_builder :=
  {| tpb_next_tid := tid; tpb_stmts_rev := [] |}.

Definition tpb_emit (b : tp_builder) (s : tile_stmt) : tp_builder :=
  {| tpb_next_tid := tpb_next_tid b; tpb_stmts_rev := s :: tpb_stmts_rev b |}.

Definition tpb_emits (b : tp_builder) (ss : list tile_stmt) : tp_builder :=
  {| tpb_next_tid := tpb_next_tid b; tpb_stmts_rev := rev ss ++ tpb_stmts_rev b |}.

Definition tpb_finish (b : tp_builder) : list tile_stmt :=
  rev (tpb_stmts_rev b).

Definition tpb_alloc (b : tp_builder) (prefix : string) (p : nat)
    (f_dims : list nat) (dt : tile_dtype) (zeroed : bool)
    : tp_builder * nat * tile_ref :=
  let tid := tpb_next_tid b in
  let nm := String.append prefix (String.append "_" (nat_to_string tid)) in
  let b' := {| tpb_next_tid := S tid;
               tpb_stmts_rev := TsAllocTile tid nm p f_dims dt zeroed :: tpb_stmts_rev b |} in
  (b', tid, tile_var_ref tid nm).

Definition tpb_alloc_named (b : tp_builder) (nm : string) (p : nat)
    (f_dims : list nat) (dt : tile_dtype) (zeroed : bool)
    : tp_builder * nat * tile_ref :=
  let tid := tpb_next_tid b in
  let b' := {| tpb_next_tid := S tid;
               tpb_stmts_rev := TsAllocTile tid nm p f_dims dt zeroed :: tpb_stmts_rev b |} in
  (b', tid, tile_var_ref tid nm).

Definition tpb_alloc_accum (b : tp_builder) (bank : Z) (prefix : string)
    (p f : nat) : tp_builder * tile_ref :=
  let tid := tpb_next_tid b in
  let nm := String.append prefix (String.append "_" (nat_to_string tid)) in
  let b' := {| tpb_next_tid := S tid;
               tpb_stmts_rev := TsAllocAccum bank nm p f :: tpb_stmts_rev b |} in
  (b', accum_var_ref bank nm).

Definition tpb_free (b : tp_builder) (tid : nat) : tp_builder :=
  tpb_emit b (TsFreeTile tid).

Definition tpb_frees (b : tp_builder) (tids : list nat) : tp_builder :=
  fold_left tpb_free tids b.

(** Slice & HBM reference constructors.
    NOTE: EVERY 2D HBM load/store uses [TisRange] so both Trainium NKI and
    hardened TPU Mosaic ([tile_slices_match_dims_mosb]) validate cleanly! *)

Definition hbm_ref2 (bid : nat) (nm : string) (r0 c0 : tix_expr) (p f : nat) : tile_ref :=
  mk_tile_ref (TbrHbm bid nm)
    [TisRange r0 (tix_simplify (TixAdd r0 (TixConst (Z.of_nat p))));
     TisRange c0 (tix_simplify (TixAdd c0 (TixConst (Z.of_nat f))))].

Definition hbm_ref1 (bid : nat) (nm : string) (c0 : tix_expr) (f : nat) : tile_ref :=
  mk_tile_ref (TbrHbm bid nm)
    [TisRange c0 (tix_simplify (TixAdd c0 (TixConst (Z.of_nat f))))].

Definition hbm_ref3 (bid : nat) (nm : string) (b_idx r0 c0 : tix_expr) (p f : nat)
    : tile_ref :=
  mk_tile_ref (TbrHbm bid nm)
    [TisIndex b_idx;
     TisRange r0 (tix_simplify (TixAdd r0 (TixConst (Z.of_nat p))));
     TisRange c0 (tix_simplify (TixAdd c0 (TixConst (Z.of_nat f))))].

Definition hbm_ref4 (bid : nat) (nm : string) (b_idx h_idx r0 c0 : tix_expr)
    (p f : nat) : tile_ref :=
  mk_tile_ref (TbrHbm bid nm)
    [TisIndex b_idx;
     TisIndex h_idx;
     TisRange r0 (tix_simplify (TixAdd r0 (TixConst (Z.of_nat p))));
     TisRange c0 (tix_simplify (TixAdd c0 (TixConst (Z.of_nat f))))].

Definition tile_slice2 (r : tile_ref) (r0 : tix_expr) (p : nat) (c0 : tix_expr) (f : nat)
    : tile_ref :=
  mk_tile_ref (tr_id r)
    [TisRange r0 (tix_simplify (TixAdd r0 (TixConst (Z.of_nat p))));
     TisRange c0 (tix_simplify (TixAdd c0 (TixConst (Z.of_nat f))))].

Definition tile_slice_mid (r : tile_ref) (mid_idx : Z) (p f : nat) : tile_ref :=
  mk_tile_ref (tr_id r)
    [TisRange (TixConst 0) (TixConst (Z.of_nat p));
     TisIndex (TixConst mid_idx);
     TisRange (TixConst 0) (TixConst (Z.of_nat f))].

Definition tile_slice3_mid (r : tile_ref) (p : nat) (mid : tix_expr) (f : nat) : tile_ref :=
  mk_tile_ref (tr_id r)
    [TisRange (TixConst 0) (TixConst (Z.of_nat p));
     TisIndex mid;
     TisRange (TixConst 0) (TixConst (Z.of_nat f))].

Fixpoint insert_in_buf (x : nat * floating_format * Z)
    (xs : list (nat * floating_format * Z)) : list (nat * floating_format * Z) :=
  let '(bx, _, _) := x in
  match xs with
  | [] => [x]
  | ((by_, _, _) as y) :: rest =>
      if Nat.leb bx by_ then x :: xs else y :: insert_in_buf x rest
  end.

Fixpoint sort_in_bufs (xs : list (nat * floating_format * Z))
    : list (nat * floating_format * Z) :=
  match xs with
  | [] => []
  | x :: rest => insert_in_buf x (sort_in_bufs rest)
  end.

(** Helper for building HBM declarations cleanly on Trainium vs TPU. *)
Definition mk_hbm_decl_2d (bid : nat) (nm : string) (r c : Z)
    (dt : tile_dtype) (is_out shared : bool) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst r; TixConst c] [Z.to_nat r; Z.to_nat c] dt is_out shared.

Definition mk_hbm_decl_1d (bid : nat) (nm : string) (n : Z)
    (dt : tile_dtype) (is_out shared : bool) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst n] [Z.to_nat n] dt is_out shared.

Definition mk_hbm_decl_3d (bid : nat) (nm : string) (b r c : Z)
    (dt : tile_dtype) (is_out shared : bool) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst b; TixConst r; TixConst c]
    [Z.to_nat b; Z.to_nat r; Z.to_nat c] dt is_out shared.

Definition mk_hbm_decl_4d (bid : nat) (nm : string) (b h r c : Z)
    (dt : tile_dtype) (is_out shared : bool) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst b; TixConst h; TixConst r; TixConst c]
    [Z.to_nat b; Z.to_nat h; Z.to_nat r; Z.to_nat c] dt is_out shared.

Definition trn_out_name (ob : nat) (multi : bool) : string :=
  if multi then String.append "out_hbm_" (nat_to_string ob) else "out_hbm"%string.

Definition trn_finalize_program (sym arch : string) (sched : tile_schedule_spec)
    (decls : list tile_hbm_decl) (arg_bufs wr_bufs disc_bufs : list nat)
    (lnc_cores : Z) (body : list tile_stmt) : tile_program :=
  let param_names :=
    map thd_name (filter (fun d => negb (thd_is_output d) || negb (thd_shared d)) decls) in
  let ret_names := map thd_name (filter thd_is_output decls) in
  mk_tile_program sym arch decls param_names ret_names
    arg_bufs wr_bufs disc_bufs lnc_cores (tss_sbuf_ssa_unpin sched) body.

Definition tpu_finalize_program (sym arch : string)
    (decls : list tile_hbm_decl) (arg_bufs wr_bufs disc_bufs : list nat)
    (body : list tile_stmt) : tile_program :=
  let param_names := map thd_name decls in
  mk_tile_program sym arch decls param_names []
    arg_bufs wr_bufs disc_bufs 1 false body.

(** ** 2b. [dims_opt]-Exact Scalar DAG Compilers for Trainium & TPU *)

(** Trainium DAG compiler: EVERY [TsElem*] and non-zero [TsFillScalar] passes
    explicit [dims_opt := Some (tile_p, tile_f)], NEVER emits [TileBinDiv]
    (replaces [a / b] with [a * recip(b)]), NEVER emits [TileUnaryAbs] or
    redundant same-dtype [TileUnaryCast], and memoizes repeated subexpressions! *)
Record dag_compile_state := {
  dcs_b : tp_builder;
  dcs_temp_tids : list nat;
  dcs_memo : list (bound_scalar_expr * tile_ref);
}.

Fixpoint lookup_dag_memo (m : list (bound_scalar_expr * tile_ref))
    (e : bound_scalar_expr) : option tile_ref :=
  match m with
  | [] => None
  | (k, r) :: rest =>
      if bound_scalar_expr_eqb k e then Some r else lookup_dag_memo rest e
  end.

Definition dcs_alloc_temp (st : dag_compile_state) (pfx : string)
    (p f : nat) (dt : tile_dtype) (zeroed : bool)
    : dag_compile_state * tile_ref :=
  let '(b1, tid, r) := tpb_alloc (dcs_b st) pfx p [f] dt zeroed in
  ({| dcs_b := b1; dcs_temp_tids := tid :: dcs_temp_tids st; dcs_memo := dcs_memo st |}, r).

Definition dcs_emit (st : dag_compile_state) (s : tile_stmt) : dag_compile_state :=
  {| dcs_b := tpb_emit (dcs_b st) s;
     dcs_temp_tids := dcs_temp_tids st;
     dcs_memo := dcs_memo st |}.

Definition dcs_remember (st : dag_compile_state) (e : bound_scalar_expr) (r : tile_ref)
    : dag_compile_state :=
  {| dcs_b := dcs_b st;
     dcs_temp_tids := dcs_temp_tids st;
     dcs_memo := (e, r) :: dcs_memo st |}.

Fixpoint compile_expr_trn (fuel : nat) (tile_p tile_f : nat)
    (load_map : list (nat * tile_ref))
    (st : dag_compile_state) (e : bound_scalar_expr)
    : option (dag_compile_state * tile_ref) :=
  let dims := Some (tile_p, tile_f) in
  match fuel with
  | O => None
  | S fuel' =>
      match lookup_dag_memo (dcs_memo st) e with
      | Some r => Some (st, r)
      | None =>
          match e with
          | SEConstF Binary32 raw =>
              match fp32_bits_to_trn_scalar raw with
              | None => None
              | Some sc =>
                  let '(st1, r) := dcs_alloc_temp st "c"%string tile_p tile_f TileF32 false in
                  let st2 := dcs_emit st1 (TsFillScalar r sc dims) in
                  Some (dcs_remember st2 e r, r)
              end
          | SELoad bid _ _ =>
              match env_find load_map bid with
              | Some r => Some (st, r)
              | None => None
              end
          | SEConvert _ Binary32 _ x =>
              compile_expr_trn fuel' tile_p tile_f load_map st x
          | SEUnary (UnaryExpScaled sc_raw) x =>
              (* Allocate both [r_sc] and [r] before emitting [TsElemScalar; TsElemLut]
                 so they are immediately adjacent and T5b fuses into
                 [nisa.activation(..., op=nl.exp, scale=...)] iff
                 [tss_fuse_exp_scale sched = true]. *)
              match fp32_bits_to_trn_scalar sc_raw,
                    compile_expr_trn fuel' tile_p tile_f load_map st x with
              | Some sc, Some (st1, rx) =>
                  let '(st2, r_sc) := dcs_alloc_temp st1 "es"%string tile_p tile_f TileF32 false in
                  let '(st3, r) := dcs_alloc_temp st2 "u"%string tile_p tile_f TileF32 false in
                  let st4 := dcs_emit st3 (TsElemScalar r_sc rx TileBinMul sc None false dims) in
                  let st5 := dcs_emit st4 (TsElemLut r r_sc TileLutExp None None false dims) in
                  Some (dcs_remember st5 e r, r)
              | _, _ => None
              end
          | SEUnary op x =>
              match compile_expr_trn fuel' tile_p tile_f load_map st x with
              | None => None
              | Some (st1, rx) =>
                  let '(st2, r) := dcs_alloc_temp st1 "u"%string tile_p tile_f TileF32 false in
                  let stmt_opt :=
                    match op with
                    | UnaryNeg => Some (TsElemUnaryExact r rx TileUnaryNeg false dims)
                    | UnarySqrt => Some (TsElemUnaryExact r rx TileUnarySqrt false dims)
                    | UnaryExp => Some (TsElemLut r rx TileLutExp None None false dims)
                    | UnaryRsqrt => Some (TsElemLut r rx TileLutRsqrt None None false dims)
                    | UnaryRecip => Some (TsElemLut r rx TileLutRecip None None false dims)
                    | UnarySilu => Some (TsElemLut r rx TileLutSilu None None false dims)
                    | UnaryTanh => Some (TsElemLut r rx TileLutTanh None None false dims)
                    | _ => None
                    end in
                  match stmt_opt with
                  | Some s => Some (dcs_remember (dcs_emit st2 s) e r, r)
                  | None => None
                  end
              end
          | SEBinary op a b =>
              (* Fast constant-scalar specializations for VE/SE efficiency *)
              let sc_spec : option (tile_bin_op * Z * bound_scalar_expr) :=
                match op with
                | BinMul =>
                    match as_f32_const a with
                    | Some raw => Some (TileBinMul, raw, b)
                    | None => option_map (fun raw => (TileBinMul, raw, a)) (as_f32_const b)
                    end
                | BinAdd =>
                    match as_f32_const a with
                    | Some raw => Some (TileBinAdd, raw, b)
                    | None => option_map (fun raw => (TileBinAdd, raw, a)) (as_f32_const b)
                    end
                | BinSub =>
                    option_map (fun raw => (TileBinSub, raw, a)) (as_f32_const b)
                | _ => None
                end in
              match sc_spec with
              | Some (sop, raw, x) =>
                  match fp32_bits_to_trn_scalar raw,
                        compile_expr_trn fuel' tile_p tile_f load_map st x with
                  | Some sc, Some (st1, rx) =>
                      let '(st2, r) := dcs_alloc_temp st1 "sc"%string tile_p tile_f TileF32 false in
                      let st3 := dcs_emit st2 (TsElemScalar r rx sop sc None false dims) in
                      Some (dcs_remember st3 e r, r)
                  | _, _ => None
                  end
              | None =>
                  match op with
                  | BinDiv =>
                      (* NKI has no TileBinDiv: compute a * recip(b) *)
                      match compile_expr_trn fuel' tile_p tile_f load_map st a with
                      | None => None
                      | Some (st1, ra) =>
                          match compile_expr_trn fuel' tile_p tile_f load_map st1 b with
                          | None => None
                          | Some (st2, rb) =>
                              let '(st3, r_inv) := dcs_alloc_temp st2 "inv"%string tile_p tile_f TileF32 false in
                              let st4 := dcs_emit st3 (TsElemLut r_inv rb TileLutRecip None None false dims) in
                              let '(st5, r) := dcs_alloc_temp st4 "dv"%string tile_p tile_f TileF32 false in
                              let st6 := dcs_emit st5 (TsElemBinary r ra r_inv TileBinMul dims) in
                              Some (dcs_remember st6 e r, r)
                          end
                      end
                  | _ =>
                      let bop :=
                        match op with
                        | BinAdd => TileBinAdd | BinSub => TileBinSub
                        | BinMul => TileBinMul | BinMax => TileBinMax
                        | BinMin => TileBinMin | BinDiv => TileBinMul
                        end in
                      match compile_expr_trn fuel' tile_p tile_f load_map st a with
                      | None => None
                      | Some (st1, ra) =>
                          match compile_expr_trn fuel' tile_p tile_f load_map st1 b with
                          | Some (st2, rb) =>
                              let '(st3, r) := dcs_alloc_temp st2 "b"%string tile_p tile_f TileF32 false in
                              let st4 := dcs_emit st3 (TsElemBinary r ra rb bop dims) in
                              Some (dcs_remember st4 e r, r)
                          | None => None
                          end
                      end
                  end
              end
          | SEFma a b c =>
              match compile_expr_trn fuel' tile_p tile_f load_map st a with
              | None => None
              | Some (st1, ra) =>
                  match compile_expr_trn fuel' tile_p tile_f load_map st1 b with
                  | None => None
                  | Some (st2, rb) =>
                      match compile_expr_trn fuel' tile_p tile_f load_map st2 c with
                      | None => None
                      | Some (st3, rc) =>
                          let '(st4, rp) := dcs_alloc_temp st3 "fp"%string tile_p tile_f TileF32 false in
                          let st5 := dcs_emit st4 (TsElemBinary rp ra rb TileBinMul dims) in
                          let '(st6, ro) := dcs_alloc_temp st5 "fa"%string tile_p tile_f TileF32 false in
                          let st7 := dcs_emit st6 (TsElemBinary ro rp rc TileBinAdd dims) in
                          Some (dcs_remember st7 e ro, ro)
                      end
                  end
              end
          | _ => None
          end
      end
  end.

(** TPU Mosaic DAG compiler: allocates ALL temporaries at top-level via separate
    allocator list, NEVER emits [TileLutSilu] (decomposes SiLU via [exp]), and
    passes explicit [dims_opt := Some (tm, tn)]. *)
Record tpu_dag_state := {
  tds_next_tid : nat;
  tds_allocs_rev : list tile_stmt;
  tds_tids : list nat;
  tds_body_rev : list tile_stmt;
  tds_memo : list (bound_scalar_expr * tile_ref);
}.

Definition tds_alloc_temp (st : tpu_dag_state) (pfx : string) (tm tn : nat)
    (dt : tile_dtype) : tpu_dag_state * tile_ref :=
  let tid := tds_next_tid st in
  let nm := String.append pfx (String.append "_" (nat_to_string tid)) in
  let r := tile_var_ref tid nm in
  ({| tds_next_tid := S tid;
      tds_allocs_rev := TsAllocTile tid nm tm [tn] dt false :: tds_allocs_rev st;
      tds_tids := tid :: tds_tids st;
      tds_body_rev := tds_body_rev st;
      tds_memo := tds_memo st |}, r).

Definition tds_emit (st : tpu_dag_state) (s : tile_stmt) : tpu_dag_state :=
  {| tds_next_tid := tds_next_tid st;
     tds_allocs_rev := tds_allocs_rev st;
     tds_tids := tds_tids st;
     tds_body_rev := s :: tds_body_rev st;
     tds_memo := tds_memo st |}.

Definition tds_remember (st : tpu_dag_state) (e : bound_scalar_expr) (r : tile_ref)
    : tpu_dag_state :=
  {| tds_next_tid := tds_next_tid st;
     tds_allocs_rev := tds_allocs_rev st;
     tds_tids := tds_tids st;
     tds_body_rev := tds_body_rev st;
     tds_memo := (e, r) :: tds_memo st |}.

Fixpoint compile_expr_tpu (fuel : nat) (tm tn : nat)
    (load_map : list (nat * tile_ref))
    (st : tpu_dag_state) (e : bound_scalar_expr)
    : option (tpu_dag_state * tile_ref) :=
  let dims := Some (tm, tn) in
  match fuel with
  | O => None
  | S fuel' =>
      match lookup_dag_memo (tds_memo st) e with
      | Some r => Some (st, r)
      | None =>
          match e with
          | SEConstF Binary32 raw =>
              match fp32_bits_to_tpu_scalar raw with
              | None => None
              | Some sc =>
                  let '(st1, r) := tds_alloc_temp st "tc"%string tm tn TileF32 in
                  let st2 := tds_emit st1 (TsFillScalar r sc dims) in
                  Some (tds_remember st2 e r, r)
              end
          | SELoad bid _ _ =>
              match env_find load_map bid with
              | Some r => Some (st, r)
              | None => None
              end
          | SEConvert _ Binary32 _ x =>
              compile_expr_tpu fuel' tm tn load_map st x
          | SEUnary op x =>
              match compile_expr_tpu fuel' tm tn load_map st x with
              | None => None
              | Some (st1, rx) =>
                  match op with
                  | UnaryNeg =>
                      let '(st2, r) := tds_alloc_temp st1 "tn"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemUnaryExact r rx TileUnaryNeg false dims)) e r, r)
                  | UnaryAbs =>
                      let '(st2, r) := tds_alloc_temp st1 "tab"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemUnaryExact r rx TileUnaryAbs false dims)) e r, r)
                  | UnarySqrt =>
                      let '(st2, r) := tds_alloc_temp st1 "tsq"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemUnaryExact r rx TileUnarySqrt false dims)) e r, r)
                  | UnaryExp =>
                      let '(st2, r) := tds_alloc_temp st1 "texp"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemLut r rx TileLutExp None None false dims)) e r, r)
                  | UnaryRsqrt =>
                      let '(st2, r) := tds_alloc_temp st1 "trsq"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemLut r rx TileLutRsqrt None None false dims)) e r, r)
                  | UnaryRecip =>
                      let '(st2, r) := tds_alloc_temp st1 "trec"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemLut r rx TileLutRecip None None false dims)) e r, r)
                  | UnaryTanh =>
                      let '(st2, r) := tds_alloc_temp st1 "ttnh"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemLut r rx TileLutTanh None None false dims)) e r, r)
                  | UnarySilu =>
                      (* Mosaic has no TileLutSilu: x / (1 + exp(-x)) *)
                      let '(st2, r_neg) := tds_alloc_temp st1 "sneg"%string tm tn TileF32 in
                      let st3 := tds_emit st2 (TsElemUnaryExact r_neg rx TileUnaryNeg false dims) in
                      let '(st4, r_ex) := tds_alloc_temp st3 "sexp"%string tm tn TileF32 in
                      let st5 := tds_emit st4 (TsElemLut r_ex r_neg TileLutExp None None false dims) in
                      let '(st6, r_den) := tds_alloc_temp st5 "sden"%string tm tn TileF32 in
                      let st7 := tds_emit st6 (TsElemScalar r_den r_ex TileBinAdd (TscInt 1) None false dims) in
                      let '(st8, r) := tds_alloc_temp st7 "ssil"%string tm tn TileF32 in
                      let st9 := tds_emit st8 (TsElemBinary r rx r_den TileBinDiv dims) in
                      Some (tds_remember st9 e r, r)
                  | UnaryExpScaled sc_raw =>
                      match fp32_bits_to_tpu_scalar sc_raw with
                      | Some sc =>
                          let '(st2, r_sc) := tds_alloc_temp st1 "tsc"%string tm tn TileF32 in
                          let st3 := tds_emit st2 (TsElemScalar r_sc rx TileBinMul sc None false dims) in
                          let '(st4, r) := tds_alloc_temp st3 "texp"%string tm tn TileF32 in
                          let st5 := tds_emit st4 (TsElemLut r r_sc TileLutExp None None false dims) in
                          Some (tds_remember st5 e r, r)
                      | None => None
                      end
                  | _ => None
                  end
              end
          | SEBinary op a b =>
              let bop :=
                match op with
                | BinAdd => TileBinAdd | BinSub => TileBinSub
                | BinMul => TileBinMul | BinDiv => TileBinDiv
                | BinMax => TileBinMax | BinMin => TileBinMin
                end in
              let sc_spec : option (tile_bin_op * Z * bound_scalar_expr) :=
                match op with
                | BinMul =>
                    match as_f32_const a with
                    | Some raw => Some (TileBinMul, raw, b)
                    | None => option_map (fun raw => (TileBinMul, raw, a)) (as_f32_const b)
                    end
                | BinAdd =>
                    match as_f32_const a with
                    | Some raw => Some (TileBinAdd, raw, b)
                    | None => option_map (fun raw => (TileBinAdd, raw, a)) (as_f32_const b)
                    end
                | BinSub =>
                    option_map (fun raw => (TileBinSub, raw, a)) (as_f32_const b)
                | BinDiv =>
                    option_map (fun raw => (TileBinDiv, raw, a)) (as_f32_const b)
                | _ => None
                end in
              match sc_spec with
              | Some (sop, raw, x) =>
                  match fp32_bits_to_tpu_scalar raw,
                        compile_expr_tpu fuel' tm tn load_map st x with
                  | Some sc, Some (st1, rx) =>
                      let '(st2, r) := tds_alloc_temp st1 "tsc"%string tm tn TileF32 in
                      Some (tds_remember (tds_emit st2 (TsElemScalar r rx sop sc None false dims)) e r, r)
                  | _, _ => None
                  end
              | None =>
                  match compile_expr_tpu fuel' tm tn load_map st a with
                  | None => None
                  | Some (st1, ra) =>
                      match compile_expr_tpu fuel' tm tn load_map st1 b with
                      | None => None
                      | Some (st2, rb) =>
                          let '(st3, r) := tds_alloc_temp st2 "tb"%string tm tn TileF32 in
                          Some (tds_remember (tds_emit st3 (TsElemBinary r ra rb bop dims)) e r, r)
                      end
                  end
              end
          | SEFma a b c =>
              match compile_expr_tpu fuel' tm tn load_map st a with
              | None => None
              | Some (st1, ra) =>
                  match compile_expr_tpu fuel' tm tn load_map st1 b with
                  | None => None
                  | Some (st2, rb) =>
                      match compile_expr_tpu fuel' tm tn load_map st2 c with
                      | None => None
                      | Some (st3, rc) =>
                          let '(st4, rp) := tds_alloc_temp st3 "tfp"%string tm tn TileF32 in
                          let st5 := tds_emit st4 (TsElemBinary rp ra rb TileBinMul dims) in
                          let '(st6, ro) := tds_alloc_temp st5 "tfa"%string tm tn TileF32 in
                          let st7 := tds_emit st6 (TsElemBinary ro rp rc TileBinAdd dims) in
                          Some (tds_remember st7 e ro, ro)
                      end
                  end
              end
          | _ => None
          end
      end
  end.

(** ** 3. Trainium Single-Stage Lowerers ([nc_v2] / [nc_v3]) *)

(** Helper: emit Trainium optional bias / residual add / activation epilogue on
    an FP32 tile [c_f32] of shape [(p, f)], returning the final [out_dt] tile. *)
Definition emit_trn_epilogue (b : tp_builder) (p f : nat) (r0 c0 : tix_expr)
    (c_f32 : tile_ref) (out_dt : tile_dtype)
    (scale_opt : option Z) (bias_opt : option (nat * tile_dtype))
    (add_opt : option (nat * tile_dtype))
    (epi : bound_epilogue_act) (batch_opt : option (tix_expr * option tix_expr))
    : option (tp_builder * tile_ref * list nat) :=
  let dims := Some (p, f) in
  (* 1. Optional scalar scale *)
  let st1_opt :=
    match scale_opt with
    | None => Some (b, c_f32, [])
    | Some s_raw =>
        match fp32_bits_to_trn_scalar s_raw with
        | None => None
        | Some sc =>
            let '(b1, tid, r_sc) := tpb_alloc b "ep_sc"%string p [f] TileF32 false in
            let b2 := tpb_emit b1 (TsElemScalar r_sc c_f32 TileBinMul sc None false dims) in
            Some (b2, r_sc, [tid])
        end
    end in
  match st1_opt with
  | None => None
  | Some (b1, cur1, tids1) =>
      (* 2. Optional 1D bias [bias[c0..c0+f]] *)
      let '(b2, cur2, tids2) :=
        match bias_opt with
        | None => (b1, cur1, tids1)
        | Some (bb, b_dt) =>
            let '(ba, t_b1, r_b1) := tpb_alloc b1 "ep_b1"%string 1%nat [f] b_dt false in
            let ba1 := tpb_emit ba (TsHbmLoad r_b1 (hbm_ref1 bb (buf_var bb) c0 f) 1%nat f false) in
            let '(ba1f, r_b1f, tids_b1) :=
              if tile_dtype_eqb b_dt TileF32 then (ba1, r_b1, [t_b1])
              else
                let '(bx, tbf, rbf) := tpb_alloc ba1 "ep_b1f"%string 1%nat [f] TileF32 false in
                let bx1 := tpb_emit bx (TsElemUnaryExact rbf r_b1 (TileUnaryCast TileF32) false (Some (1%nat, f))) in
                (bx1, rbf, [tbf; t_b1]) in
            let '(ba2, t_bb, r_bb) := tpb_alloc ba1f "ep_bb"%string 128%nat [f] TileF32 false in
            let ba3 := tpb_emit ba2 (TsBroadcastRow r_bb r_b1f 128%nat f TileF32) in
            let '(ba4, t_o, r_o) := tpb_alloc ba3 "ep_bo"%string p [f] TileF32 false in
            let r_bb_use :=
              if Nat.eqb p 128%nat then r_bb
              else tile_slice2 r_bb (TixConst 0) p (TixConst 0) f in
            let ba5 := tpb_emit ba4 (TsElemBinary r_o cur1 r_bb_use TileBinAdd dims) in
            (ba5, r_o, t_o :: t_bb :: tids_b1 ++ tids1)
        end in
      (* 3. Optional residual add [D[r0..r0+p, c0..c0+f]] *)
      let '(b3, cur3, tids3) :=
        match add_opt with
        | None => (b2, cur2, tids2)
        | Some (db, d_dt) =>
            let h_ref :=
              match batch_opt with
              | None => hbm_ref2 db (buf_var db) r0 c0 p f
              | Some (bi, None) => hbm_ref3 db (buf_var db) bi r0 c0 p f
              | Some (bi, Some hi) => hbm_ref4 db (buf_var db) bi hi r0 c0 p f
              end in
            let '(ba, t_d, r_d) := tpb_alloc b2 "ep_d"%string p [f] d_dt false in
            let ba1 := tpb_emit ba (TsHbmLoad r_d h_ref p f false) in
            let '(ba2, r_df, tids_d) :=
              if tile_dtype_eqb d_dt TileF32 then (ba1, r_d, t_d :: tids2)
              else
                let '(bc, t_df, r_df) := tpb_alloc ba1 "ep_df"%string p [f] TileF32 false in
                let bc1 := tpb_emit bc (TsElemUnaryExact r_df r_d (TileUnaryCast TileF32) false dims) in
                (bc1, r_df, t_df :: t_d :: tids2) in
            let '(ba3, t_o, r_o) := tpb_alloc ba2 "ep_ao"%string p [f] TileF32 false in
            let ba4 := tpb_emit ba3 (TsElemBinary r_o cur2 r_df TileBinAdd dims) in
            (ba4, r_o, t_o :: tids_d)
        end in
      (* 4. Optional activation *)
      let '(b4, cur4, tids4) :=
        match epi with
        | EpiNone => (b3, cur3, tids3)
        | EpiRelu =>
            let '(ba, t_o, r_o) := tpb_alloc b3 "ep_rl"%string p [f] TileF32 false in
            let ba1 := tpb_emit ba (TsElemScalar r_o cur3 TileBinMax (TscInt 0) None false dims) in
            (ba1, r_o, t_o :: tids3)
        | EpiSilu =>
            let '(ba, t_o, r_o) := tpb_alloc b3 "ep_si"%string p [f] TileF32 false in
            let ba1 := tpb_emit ba (TsElemLut r_o cur3 TileLutSilu None None false dims) in
            (ba1, r_o, t_o :: tids3)
        | EpiTanh =>
            let '(ba, t_o, r_o) := tpb_alloc b3 "ep_th"%string p [f] TileF32 false in
            let ba1 := tpb_emit ba (TsElemLut r_o cur3 TileLutTanh None None false dims) in
            (ba1, r_o, t_o :: tids3)
        end in
      (* 5. Optional final cast to out_dt *)
      if tile_dtype_eqb out_dt TileF32 then Some (b4, cur4, tids4)
      else
        let '(b5, t_c, r_c) := tpb_alloc b4 "ep_cast"%string p [f] out_dt false in
        let b6 := tpb_emit b5 (TsElemUnaryExact r_c cur4 (TileUnaryCast out_dt) false dims) in
        Some (b6, r_c, t_c :: tids4)
  end.

(** Helper: emit one Trainium contraction tile block of shape [(tp, tn)] over
    full [K] (handling aligned K loop + optional K tail peel, transpose elision
    when [lhs_t = true], RHS transpose when [rhs_t = true], and full epilogue). *)
Definition emit_trn_contraction_tile_block
    (b0 : tp_builder) (bank : Z) (tp tn : nat) (k_z : Z)
    (r0 c0 : tix_expr)
    (lb rb ob : nat) (out_nm : string)
    (in_dt out_dt : tile_dtype) (lhs_t rhs_t : bool)
    (scale_opt : option Z) (bias_opt : option (nat * tile_dtype))
    (add_opt : option (nat * tile_dtype)) (epi : bound_epilogue_act)
    (batch_opt : option (tix_expr * option tix_expr * option tix_expr))
    : option tp_builder :=
  let tk := Nat.min 128%nat (Z.to_nat k_z) in
  let k_full := (Z.to_nat k_z / tk)%nat in
  let k_rem := Nat.modulo (Z.to_nat k_z) tk in
  let mk_a_ref (k0 : tix_expr) (kl : nat) :=
    let '(r_a, c_a, p_a, f_a) :=
      if lhs_t then (k0, r0, kl, tp) else (r0, k0, tp, kl) in
    match batch_opt with
    | None => hbm_ref2 lb (buf_var lb) r_a c_a p_a f_a
    | Some (bi, None, _) => hbm_ref3 lb (buf_var lb) bi r_a c_a p_a f_a
    | Some (bi, Some qh, _) => hbm_ref4 lb (buf_var lb) bi qh r_a c_a p_a f_a
    end in
  let mk_b_ref (k0 : tix_expr) (kl : nat) :=
    let '(r_b, c_b, p_b, f_b) :=
      if rhs_t then (c0, k0, tn, kl) else (k0, c0, kl, tn) in
    match batch_opt with
    | None => hbm_ref2 rb (buf_var rb) r_b c_b p_b f_b
    | Some (bi, None, _) => hbm_ref3 rb (buf_var rb) bi r_b c_b p_b f_b
    | Some (bi, _, Some kvh) => hbm_ref4 rb (buf_var rb) bi kvh r_b c_b p_b f_b
    | Some (bi, Some qh, None) => hbm_ref4 rb (buf_var rb) bi qh r_b c_b p_b f_b
    end in
  let mk_c_ref :=
    match batch_opt with
    | None => hbm_ref2 ob out_nm r0 c0 tp tn
    | Some (bi, None, _) => hbm_ref3 ob out_nm bi r0 c0 tp tn
    | Some (bi, Some qh, _) => hbm_ref4 ob out_nm bi qh r0 c0 tp tn
    end in
  let '(b1, acc_r) := tpb_alloc_accum b0 bank "acc"%string tp tn in
  let acc_nm := tile_buf_ref_name (tr_id acc_r) in
  (* Main K loop: [0 .. k_full) with chunk size [tk] *)
  let '(b2, tid_at, r_at) := tpb_alloc b1 "a_t"%string tk [tp] in_dt false in
  let '(b3, tid_ar_opt, r_ar_opt) :=
    if lhs_t then (b2, None, None)
    else
      let '(bx, tid_ar, r_ar) := tpb_alloc b2 "a_raw"%string tp [tk] in_dt false in
      (bx, Some tid_ar, Some r_ar) in
  let '(b4, tid_bt, r_bt) := tpb_alloc b3 "b_t"%string tk [tn] in_dt false in
  let '(b5, tid_br_opt, r_br_opt) :=
    if rhs_t then
      let '(bx, tid_br, r_br) := tpb_alloc b4 "b_raw"%string tn [tk] in_dt false in
      (bx, Some tid_br, Some r_br)
    else (b4, None, None) in
  let k0_expr := TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk)) in
  let bk0 := tpb_from (tpb_next_tid b5) in
  let bk1 :=
    match r_ar_opt with
    | None => tpb_emit bk0 (TsHbmLoad r_at (mk_a_ref k0_expr tk) tk tp false)
    | Some r_ar =>
        let bx := tpb_emit bk0 (TsHbmLoad r_ar (mk_a_ref k0_expr tk) tp tk false) in
        tpb_emit bx (TsTranspose 7 "tp_a"%string r_at r_ar tp tk in_dt false)
    end in
  let bk2 :=
    match r_br_opt with
    | None => tpb_emit bk1 (TsHbmLoad r_bt (mk_b_ref k0_expr tk) tk tn false)
    | Some r_br =>
        let bx := tpb_emit bk1 (TsHbmLoad r_br (mk_b_ref k0_expr tk) tn tk false) in
        tpb_emit bx (TsTranspose 6 "tp_b"%string r_bt r_br tn tk in_dt false)
    end in
  let bk3 := tpb_emit bk2 (TsContraction bank acc_r r_at r_bt tp tk tn in_dt (TamOnLoopIv "ki"%string) false) in
  let b6 :=
    if Nat.eqb k_full 1%nat then
      (* Single K-tile: emit directly with TamOverwrite, no loop overhead *)
      let k0_0 := TixConst 0 in
      let bs0 :=
        match r_ar_opt with
        | None => tpb_emit b5 (TsHbmLoad r_at (mk_a_ref k0_0 tk) tk tp false)
        | Some r_ar =>
            let bx := tpb_emit b5 (TsHbmLoad r_ar (mk_a_ref k0_0 tk) tp tk false) in
            tpb_emit bx (TsTranspose 7 "tp_a"%string r_at r_ar tp tk in_dt false)
        end in
      let bs1 :=
        match r_br_opt with
        | None => tpb_emit bs0 (TsHbmLoad r_bt (mk_b_ref k0_0 tk) tk tn false)
        | Some r_br =>
            let bx := tpb_emit bs0 (TsHbmLoad r_br (mk_b_ref k0_0 tk) tn tk false) in
            tpb_emit bx (TsTranspose 6 "tp_b"%string r_bt r_br tn tk in_dt false)
        end in
      tpb_emit bs1 (TsContraction bank acc_r r_at r_bt tp tk tn in_dt TamOverwrite false)
    else
      tpb_emit {| tpb_next_tid := tpb_next_tid bk3; tpb_stmts_rev := tpb_stmts_rev b5 |}
        (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce (tpb_finish bk3)) in
  let frees_k :=
    (match tid_br_opt with Some t => [t] | None => [] end) ++
    [tid_bt] ++
    (match tid_ar_opt with Some t => [t] | None => [] end) ++
    [tid_at] in
  let b7 := tpb_frees b6 frees_k in
  (* Optional K remainder peel [k_rem > 0] *)
  let b8 :=
    if Nat.eqb k_rem 0%nat then b7
    else
      let k_tail0 := TixConst (Z.of_nat (k_full * tk)) in
      let '(bt1, t_at2, r_at2) := tpb_alloc b7 "a_tk"%string k_rem [tp] in_dt false in
      let '(bt2, frees_a2) :=
        if lhs_t then
          (tpb_emit bt1 (TsHbmLoad r_at2 (mk_a_ref k_tail0 k_rem) k_rem tp false), [t_at2])
        else
          let '(bx, t_ar2, r_ar2) := tpb_alloc bt1 "a_rk"%string tp [k_rem] in_dt false in
          let bx1 := tpb_emit bx (TsHbmLoad r_ar2 (mk_a_ref k_tail0 k_rem) tp k_rem false) in
          let bx2 := tpb_emit bx1 (TsTranspose 7 "tp_ak"%string r_at2 r_ar2 tp k_rem in_dt false) in
          (bx2, [t_ar2; t_at2]) in
      let '(bt3, t_bt2, r_bt2) := tpb_alloc bt2 "b_tk"%string k_rem [tn] in_dt false in
      let '(bt4, frees_b2) :=
        if rhs_t then
          let '(bx, t_br2, r_br2) := tpb_alloc bt3 "b_rk"%string tn [k_rem] in_dt false in
          let bx1 := tpb_emit bx (TsHbmLoad r_br2 (mk_b_ref k_tail0 k_rem) tn k_rem false) in
          let bx2 := tpb_emit bx1 (TsTranspose 6 "tp_bk"%string r_bt2 r_br2 tn k_rem in_dt false) in
          (bx2, [t_br2; t_bt2])
        else
          (tpb_emit bt3 (TsHbmLoad r_bt2 (mk_b_ref k_tail0 k_rem) k_rem tn false), [t_bt2]) in
      let bt5 := tpb_emit bt4 (TsContraction bank acc_r r_at2 r_bt2 tp k_rem tn in_dt TamAccum false) in
      tpb_frees bt5 (frees_b2 ++ frees_a2) in
  (* Drain PSUM -> SBUF + optional epilogue + HBM store *)
  let trivial_epi :=
    match scale_opt, bias_opt, add_opt, epi with
    | None, None, None, EpiNone => true
    | _, _, _, _ => false
    end in
  if trivial_epi then
    let '(b9, t_c, r_c) := tpb_alloc b8 "c_out"%string tp [tn] out_dt false in
    let b10 := tpb_emit b9 (TsAccumDrain r_c bank acc_nm tp tn None false) in
    let b11 := tpb_emit b10 (TsHbmStore mk_c_ref r_c tp tn) in
    Some (tpb_free b11 t_c)
  else
    let '(b9, t_cf, r_cf) := tpb_alloc b8 "c_f32"%string tp [tn] TileF32 false in
    let b10 := tpb_emit b9 (TsAccumDrain r_cf bank acc_nm tp tn None false) in
    let b_epi_batch :=
      match batch_opt with
      | None => None
      | Some (bi, qh_o, _) => Some (bi, qh_o)
      end in
    match emit_trn_epilogue b10 tp tn r0 c0 r_cf out_dt scale_opt bias_opt add_opt epi b_epi_batch with
    | None => None
    | Some (b11, r_fin, epi_tids) =>
        let b12 := tpb_emit b11 (TsHbmStore mk_c_ref r_fin tp tn) in
        Some (tpb_frees b12 (epi_tids ++ [t_cf]))
    end.

(** Helper: emit 2D tiled grid of Trainium contraction blocks over [(M, N)] with
    exact static tail peels for any ragged [M] or [N]. *)
Definition emit_trn_contraction_2d_grid
    (b0 : tp_builder) (m_start : tix_expr) (m_len n_len k_z : Z)
    (lb rb ob : nat) (out_nm : string)
    (in_dt out_dt : tile_dtype) (lhs_t rhs_t : bool)
    (scale_opt : option Z) (bias_opt : option (nat * tile_dtype))
    (add_opt : option (nat * tile_dtype)) (epi : bound_epilogue_act)
    (batch_opt : option (tix_expr * option tix_expr * option tix_expr))
    : option tp_builder :=
  let tm := Nat.min 128%nat (Z.to_nat m_len) in
  let tn := Nat.min 512%nat (Z.to_nat n_len) in
  let m_full := (Z.to_nat m_len / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat m_len) tm in
  let n_full := (Z.to_nat n_len / tn)%nat in
  let n_rem := Nat.modulo (Z.to_nat n_len) tn in
  let emit_row_band (b_in : tp_builder) (r0 : tix_expr) (rp : nat) : option tp_builder :=
    (* Main N loop *)
    let bn0 := tpb_from (tpb_next_tid b_in) in
    let c0_loop := TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn)) in
    match emit_trn_contraction_tile_block bn0 0 rp tn k_z r0 c0_loop lb rb ob out_nm
            in_dt out_dt lhs_t rhs_t scale_opt bias_opt add_opt epi batch_opt with
    | None => None
    | Some bn1 =>
        let b_mid :=
          if Nat.eqb n_full 1%nat then
            (* Single N tile: emit directly without ni loop *)
            match emit_trn_contraction_tile_block b_in 0 rp tn k_z r0 (TixConst 0) lb rb ob out_nm
                    in_dt out_dt lhs_t rhs_t scale_opt bias_opt add_opt epi batch_opt with
            | Some bx => Some bx | None => None
            end
          else
            Some (tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
                    (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                       (tpb_finish bn1))) in
        match b_mid with
        | None => None
        | Some b_after_n =>
            if Nat.eqb n_rem 0%nat then Some b_after_n
            else
              emit_trn_contraction_tile_block b_after_n 0 rp n_rem k_z
                r0 (TixConst (Z.of_nat (n_full * tn))) lb rb ob out_nm
                in_dt out_dt lhs_t rhs_t scale_opt bias_opt add_opt epi batch_opt
        end
    end in
  (* Main M loop *)
  let r0_loop := tix_simplify (TixAdd m_start (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm)))) in
  let bm0 := tpb_from (tpb_next_tid b0) in
  match emit_row_band bm0 r0_loop tm with
  | None => None
  | Some bm1 =>
      let b_after_m :=
        if Nat.eqb m_full 1%nat then
          emit_row_band b0 m_start tm
        else
          Some (tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b0 |}
                  (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                     (tpb_finish bm1))) in
      match b_after_m with
      | None => None
      | Some b_m_done =>
          if Nat.eqb m_rem 0%nat then Some b_m_done
          else
            emit_row_band b_m_done (tix_simplify (TixAdd m_start (TixConst (Z.of_nat (m_full * tm))))) m_rem
      end
  end.

(** Trainium Contraction Lowerer:
    - TRN2 FP8 [double_row = true] ([K_p = 256], 3D SBUF [128 x 2 x 128/512]);
    - Roofline 2x2 PSUM Superblock (4 banks [0..3], optional transpose bank [7],
      0 transposes when [lhs_t = true], supports both 2D GEMM and 3D BMM!);
    - TRN2 [LNC=2] M-split via [TixProgramId 0] + [TsCoreBarrier];
    - General 2D/3D/4D GQA contraction with ragged tail peels & epilogues. *)
Definition lower_trn_contraction (arch : string) (caps : tile_target_caps)
    (sched : tile_schedule_spec) (sym : string) (c : bound_contraction)
    : option tile_program :=
  if bc_causal c then None else
  let bsz := bc_batch c in
  let nqh := bc_n_q_heads c in
  let nkvh := bc_n_kv_heads c in
  let m := bc_m c in
  let n := bc_n c in
  let k := bc_k c in
  let lb := bc_lhs_buf c in
  let rb := bc_rhs_buf c in
  let ob := bc_out_buf c in
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt c) in
  let? rhs_dt := floating_to_tile_dtype caps (bc_rhs_fmt c) in
  let? out_dt := floating_to_tile_dtype caps (bc_out_fmt c) in
  if negb (tile_dtype_eqb in_dt rhs_dt && tile_dtype_is_trn_contractionb in_dt) then None else
  let lhs_t := bc_lhs_transposed c in
  let rhs_t := bc_rhs_transposed c in
  let out_nm := trn_out_name ob false in
  let is_fp8 := match in_dt with TileF8E4M3 => true | _ => false end in
  let is_3d := (1 <? bsz) && Z.eqb nqh 1 in
  let is_4d := (1 <? nqh) in
  let bias_dt_chk := opt_opt_dtype caps (bc_bias_buf c) (bc_bias_fmt c) in
  let add_dt_chk := opt_opt_dtype caps (bc_add_buf c) (bc_add_fmt c) in
  match bias_dt_chk, add_dt_chk with
  | None, _ | _, None => None
  | Some bias_dt_opt, Some add_dt_opt =>
  let trivial_epi :=
    match bc_scale_raw c, bias_dt_opt, add_dt_opt, bc_epilogue c with
    | None, None, None, EpiNone => negb (bc_causal c)
    | _, _, _, _ => false
    end in
  (* Build HBM decls matching dimensionality *)
  let a_decl :=
    let '(ar, ac) := if lhs_t then (k, m) else (m, k) in
    if is_4d then mk_hbm_decl_4d lb (buf_var lb) bsz nqh ar ac in_dt false false
    else if is_3d then mk_hbm_decl_3d lb (buf_var lb) bsz ar ac in_dt false false
    else mk_hbm_decl_2d lb (buf_var lb) ar ac in_dt false false in
  let b_decl :=
    let '(br, bc_) := if rhs_t then (n, k) else (k, n) in
    if is_4d then mk_hbm_decl_4d rb (buf_var rb) bsz nkvh br bc_ in_dt false false
    else if is_3d then mk_hbm_decl_3d rb (buf_var rb) bsz br bc_ in_dt false false
    else mk_hbm_decl_2d rb (buf_var rb) br bc_ in_dt false false in
  let bias_decls :=
    match bias_dt_opt with
    | None => []
    | Some (bb, bdt) => [mk_hbm_decl_1d bb (buf_var bb) n bdt false false]
    end in
  let add_decls :=
    match add_dt_opt with
    | None => []
    | Some (db, ddt) =>
        if is_4d then [mk_hbm_decl_4d db (buf_var db) bsz nqh m n ddt false false]
        else if is_3d then [mk_hbm_decl_3d db (buf_var db) bsz m n ddt false false]
        else [mk_hbm_decl_2d db (buf_var db) m n ddt false false]
    end in
  let out_decl :=
    if is_4d then mk_hbm_decl_4d ob out_nm bsz nqh m n out_dt true true
    else if is_3d then mk_hbm_decl_3d ob out_nm bsz m n out_dt true true
    else mk_hbm_decl_2d ob out_nm m n out_dt true true in
  let decls := [a_decl; b_decl] ++ bias_decls ++ add_decls ++ [out_decl] in
  let arg_bufs := map thd_buf_id decls in
  let wr_bufs := [ob] in
  (* Fast path 1: TRN2 FP8 double_row (general m, n, k >= 2, K_p up to 256) *)
  if tss_fp8_double_row sched && is_fp8 && Z.eqb bsz 1 && Z.eqb nqh 1 &&
     negb lhs_t && negb rhs_t && trivial_epi && (2 <=? k)
  then
    let tm := Nat.min 128%nat (Z.to_nat m) in
    let tn := Nat.min 512%nat (Z.to_nat n) in
    let kh := Nat.min 128%nat (Z.to_nat (k / 2)) in
    let tk2 := (2 * kh)%nat in
    let m_full := (Z.to_nat m / tm)%nat in
    let m_rem := Nat.modulo (Z.to_nat m) tm in
    let n_full := (Z.to_nat n / tn)%nat in
    let n_rem := Nat.modulo (Z.to_nat n) tn in
    let k_full := (Z.to_nat k / tk2)%nat in
    let k_rem := Nat.modulo (Z.to_nat k) tk2 in
    let kh_r := (k_rem / 2)%nat in
    let k_odd := Nat.modulo k_rem 2%nat in
    let k_rem_base := (k_full * tk2)%nat in
    let emit_fp8_tile (b_in : tp_builder) (rp cp : nat) (r0 c0 : tix_expr) : tp_builder :=
      let '(b1, acc_r) := tpb_alloc_accum b_in 0 "acc_fp8"%string rp cp in
      let acc_nm := tile_buf_ref_name (tr_id acc_r) in
      let '(b2, t_ar, r_ar) := tpb_alloc b1 "a_raw"%string rp [kh] TileF8E4M3 false in
      let '(b3, t_at, r_at) := tpb_alloc b2 "a_t"%string kh [2%nat; rp] TileF8E4M3 false in
      let '(b4, t_bt, r_bt) := tpb_alloc b3 "b_t"%string kh [2%nat; cp] TileF8E4M3 false in
      let mk_dr_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
        let k1 := tix_simplify (TixAdd k0 (TixConst (Z.of_nat kh))) in
        [ TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0 k0 rp kh) rp kh false;
          TsTranspose 7 "tp_f0"%string (tile_slice_mid r_at 0 kh rp) r_ar rp kh TileF8E4M3 false;
          TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0 k1 rp kh) rp kh false;
          TsTranspose 6 "tp_f1"%string (tile_slice_mid r_at 1 kh rp) r_ar rp kh TileF8E4M3 false;
          TsHbmLoad (tile_slice_mid r_bt 0 kh cp) (hbm_ref2 rb (buf_var rb) k0 c0 kh cp) kh cp false;
          TsHbmLoad (tile_slice_mid r_bt 1 kh cp) (hbm_ref2 rb (buf_var rb) k1 c0 kh cp) kh cp false;
          TsContraction 0 acc_r r_at r_bt rp kh cp TileF8E4M3 am true ] in
      let b5 :=
        if Nat.eqb k_full 1%nat then
          tpb_emits b4 (mk_dr_step (TixConst 0) TamOverwrite)
        else
          tpb_emit b4
            (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
               (mk_dr_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk2))) (TamOnLoopIv "ki"%string))) in
      let b6 := tpb_frees b5 [t_bt; t_at; t_ar] in
      let b7 :=
        if Nat.eqb kh_r 0%nat then b6
        else
          let '(br1, t_ar2, r_ar2) := tpb_alloc b6 "a_raw_r"%string rp [kh_r] TileF8E4M3 false in
          let '(br2, t_at2, r_at2) := tpb_alloc br1 "a_t_r"%string kh_r [2%nat; rp] TileF8E4M3 false in
          let '(br3, t_bt2, r_bt2) := tpb_alloc br2 "b_t_r"%string kh_r [2%nat; cp] TileF8E4M3 false in
          let kr0 := TixConst (Z.of_nat k_rem_base) in
          let kr1 := TixConst (Z.of_nat (k_rem_base + kh_r)) in
          let br4 := tpb_emits br3
            [ TsHbmLoad r_ar2 (hbm_ref2 lb (buf_var lb) r0 kr0 rp kh_r) rp kh_r false;
              TsTranspose 7 "tp_f0r"%string (tile_slice_mid r_at2 0 kh_r rp) r_ar2 rp kh_r TileF8E4M3 false;
              TsHbmLoad r_ar2 (hbm_ref2 lb (buf_var lb) r0 kr1 rp kh_r) rp kh_r false;
              TsTranspose 6 "tp_f1r"%string (tile_slice_mid r_at2 1 kh_r rp) r_ar2 rp kh_r TileF8E4M3 false;
              TsHbmLoad (tile_slice_mid r_bt2 0 kh_r cp) (hbm_ref2 rb (buf_var rb) kr0 c0 kh_r cp) kh_r cp false;
              TsHbmLoad (tile_slice_mid r_bt2 1 kh_r cp) (hbm_ref2 rb (buf_var rb) kr1 c0 kh_r cp) kh_r cp false;
              TsContraction 0 acc_r r_at2 r_bt2 rp kh_r cp TileF8E4M3 TamAccum true ] in
          tpb_frees br4 [t_bt2; t_at2; t_ar2] in
      let b8 :=
        if Nat.eqb k_odd 0%nat then b7
        else
          let kt0 := TixConst (Z.of_nat (k_rem_base + 2 * kh_r)) in
          let '(bo1, t_aro, r_aro) := tpb_alloc b7 "a_raw_o"%string rp [1%nat] TileF8E4M3 false in
          let '(bo2, t_ato, r_ato) := tpb_alloc bo1 "a_t_o"%string 1%nat [rp] TileF8E4M3 false in
          let '(bo3, t_bto, r_bto) := tpb_alloc bo2 "b_t_o"%string 1%nat [cp] TileF8E4M3 false in
          let bo4 := tpb_emits bo3
            [ TsHbmLoad r_aro (hbm_ref2 lb (buf_var lb) r0 kt0 rp 1%nat) rp 1%nat false;
              TsTranspose 7 "tp_fo"%string r_ato r_aro rp 1%nat TileF8E4M3 false;
              TsHbmLoad r_bto (hbm_ref2 rb (buf_var rb) kt0 c0 1%nat cp) 1%nat cp false;
              TsContraction 0 acc_r r_ato r_bto rp 1%nat cp TileF8E4M3 TamAccum false ] in
          tpb_frees bo4 [t_bto; t_ato; t_aro] in
      let '(b9, t_co, r_co) := tpb_alloc b8 "c_out"%string rp [cp] out_dt false in
      let b10 := tpb_emits b9
        [ TsAccumDrain r_co 0 acc_nm rp cp None false;
          TsHbmStore (hbm_ref2 ob out_nm r0 c0 rp cp) r_co rp cp ] in
      tpb_free b10 t_co in
    let emit_row_band (b_in : tp_builder) (r0 : tix_expr) (rp : nat) : tp_builder :=
      let b_after_n :=
        if Nat.eqb n_full 1%nat then
          emit_fp8_tile b_in rp tn r0 (TixConst 0)
        else
          let bn1 := emit_fp8_tile (tpb_from (tpb_next_tid b_in)) rp tn r0
                       (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
            (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
               (tpb_finish bn1)) in
      if Nat.eqb n_rem 0%nat then b_after_n
      else emit_fp8_tile b_after_n rp n_rem r0 (TixConst (Z.of_nat (n_full * tn))) in
    let b_after_m :=
      if Nat.eqb m_full 1%nat then
        emit_row_band tpb_empty (TixConst 0) tm
      else
        let bm1 := emit_row_band (tpb_from (tpb_next_tid tpb_empty))
                     (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) tm in
        tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
          (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
             (tpb_finish bm1)) in
    let b_final :=
      if Nat.eqb m_rem 0%nat then b_after_m
      else emit_row_band b_after_m (TixConst (Z.of_nat (m_full * tm))) m_rem in
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b_final))
  (* Fast path 1b: Roofline 3D BMM (falcon_bmm: K <= 128, B[bi] hoisted in SBUF,
     A[bi, mg] hoisted/transposed before ng, 2x4 8-bank PSUM for N % 2048 == 0!) *)
  else if is_3d && negb is_fp8 && negb rhs_t && trivial_epi &&
          Z.leb k 128 && Z.eqb (Z.modulo m 256) 0 && Z.eqb (Z.modulo n 512) 0 &&
          Z.leb (n * tile_dtype_bytes in_dt) 65536
  then
    let k_n := Z.to_nat k in
    let n_n := Z.to_nat n in
    let nb_cnt :=
      if Nat.leb 8%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 2048) 0 then 4%nat
      else if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 1024) 0 then 2%nat
      else 1%nat in
    let n_w := (nb_cnt * 512)%nat in
    let m_groups := m / 256 in
    let n_groups := n / (Z.of_nat n_w) in
    let b0 := tpb_empty in
    let '(b1, t_ball, r_ball) := tpb_alloc b0 "b_all"%string k_n [n_n] in_dt false in
    let '(b2, t_a0, r_a0) := tpb_alloc b1 "a_t0"%string k_n [128%nat] in_dt false in
    let '(b3, t_a1, r_a1) := tpb_alloc b2 "a_t1"%string k_n [128%nat] in_dt false in
    let '(b4, t_ar_opt, r_ar_opt) :=
      if lhs_t then (b3, None, None)
      else
        let '(bx, tar, rar) := tpb_alloc b3 "a_raw"%string 128%nat [k_n] in_dt false in
        (bx, Some tar, Some rar) in
    let '(b5, t_o0, r_o0) := tpb_alloc b4 "out_r0"%string 128%nat [n_w] out_dt false in
    let '(b6, t_o1, r_o1) := tpb_alloc b5 "out_r1"%string 128%nat [n_w] out_dt false in
    let bi_e := TixVar "bi"%string in
    let r_base :=
      if Z.eqb m_groups 1 then TixConst 0
      else TixMul (TixVar "mg"%string) (TixConst 256) in
    let r0_0 := tix_simplify r_base in
    let r0_1 := tix_simplify (TixAdd r_base (TixConst 128)) in
    let c_base :=
      if Z.eqb n_groups 1 then TixConst 0
      else TixMul (TixVar "ng"%string) (TixConst (Z.of_nat n_w)) in
    let load_a_mg :=
      match r_ar_opt with
      | None =>
          [ TsHbmLoad r_a0 (hbm_ref3 lb (buf_var lb) bi_e (TixConst 0) r0_0 k_n 128%nat) k_n 128%nat false;
            TsHbmLoad r_a1 (hbm_ref3 lb (buf_var lb) bi_e (TixConst 0) r0_1 k_n 128%nat) k_n 128%nat false ]
      | Some r_ar =>
          [ TsHbmLoad r_ar (hbm_ref3 lb (buf_var lb) bi_e r0_0 (TixConst 0) 128%nat k_n) 128%nat k_n false;
            TsTranspose 7 "tp_bmm0"%string r_a0 r_ar 128%nat k_n in_dt false;
            TsHbmLoad r_ar (hbm_ref3 lb (buf_var lb) bi_e r0_1 (TixConst 0) 128%nat k_n) 128%nat k_n false;
            TsTranspose 7 "tp_bmm1"%string r_a1 r_ar 128%nat k_n in_dt false ]
      end in
    let nb_idxs := seq 0%nat nb_cnt in
    let p_ref (bank : nat) :=
      accum_var_ref (Z.of_nat bank) (String.append "psum_" (nat_to_string bank)) in
    let psum_allocs :=
      map (fun bank => TsAllocAccum (Z.of_nat bank) (String.append "psum_" (nat_to_string bank)) 128%nat 512%nat)
        (seq 0%nat (2 * nb_cnt)%nat) in
    let b_sl_at (nb : nat) :=
      if Nat.eqb n_n 512%nat then r_ball
      else tile_slice2 r_ball (TixConst 0) k_n
             (tix_simplify (TixAdd c_base (TixConst (Z.of_nat (nb * 512)%nat)))) 512%nat in
    let o_sl_at (r_o : tile_ref) (nb : nat) :=
      if Nat.eqb nb_cnt 1%nat then r_o
      else tile_slice2 r_o (TixConst 0) 128%nat (TixConst (Z.of_nat (nb * 512)%nat)) 512%nat in
    let mm_stmts :=
      map (fun nb =>
        TsContraction (Z.of_nat nb) (p_ref nb) r_a0 (b_sl_at nb)
          128%nat k_n 512%nat in_dt TamOverwrite false) nb_idxs ++
      map (fun nb =>
        let bk := (nb_cnt + nb)%nat in
        TsContraction (Z.of_nat bk) (p_ref bk) r_a1 (b_sl_at nb)
          128%nat k_n 512%nat in_dt TamOverwrite false) nb_idxs in
    let drain_stmts :=
      map (fun nb =>
        TsAccumDrain (o_sl_at r_o0 nb) (Z.of_nat nb) (String.append "psum_" (nat_to_string nb))
          128%nat 512%nat None false) nb_idxs ++
      [ TsHbmStore (hbm_ref3 ob out_nm bi_e r0_0 c_base 128%nat n_w) r_o0 128%nat n_w ] ++
      map (fun nb =>
        let bk := (nb_cnt + nb)%nat in
        TsAccumDrain (o_sl_at r_o1 nb) (Z.of_nat bk) (String.append "psum_" (nat_to_string bk))
          128%nat 512%nat None false) nb_idxs ++
      [ TsHbmStore (hbm_ref3 ob out_nm bi_e r0_1 c_base 128%nat n_w) r_o1 128%nat n_w ] in
    let ng_body := psum_allocs ++ mm_stmts ++ drain_stmts in
    let ng_wrapped :=
      if Z.eqb n_groups 1 then ng_body
      else [TsFor "ng"%string (TixConst 0) (TixConst n_groups) (TixConst 1) TlkParallel ng_body] in
    let mg_body := load_a_mg ++ ng_wrapped in
    let mg_wrapped :=
      if Z.eqb m_groups 1 then mg_body
      else [TsFor "mg"%string (TixConst 0) (TixConst m_groups) (TixConst 1) TlkParallel mg_body] in
    let bi_body :=
      TsHbmLoad r_ball (hbm_ref3 rb (buf_var rb) bi_e (TixConst 0) (TixConst 0) k_n n_n) k_n n_n false ::
      mg_wrapped in
    let b7 := tpb_emit b6
      (TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel bi_body) in
    let frees :=
      [t_o1; t_o0] ++
      (match t_ar_opt with Some t => [t] | None => [] end) ++
      [t_a1; t_a0; t_ball] in
    let b8 := tpb_frees b7 frees in
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b8))
  (* Shared superblock helpers for 2D GEMM (4x2 8-bank N-outer B-strip, 2x2 4-bank)
     and TRN2 LNC=2 M-split superblocks. *)
  else
  let emit_4x2_n_outer_2d (m_start : tix_expr) (m_len : Z) : list tile_stmt :=
    let m_sb := m_len / 512 in
    let n_sb := n / 1024 in
    let n_rem_z := Z.modulo n 1024 in
    let n_rem := Z.to_nat n_rem_z in
    let k_tiles := k / 128 in
    let k_tiles_n := Z.to_nat k_tiles in
    let b0 := tpb_empty in
    let '(b1, t_bs, r_bs) := tpb_alloc b0 "b_strip"%string 128%nat [(k_tiles_n * 1024)%nat] in_dt false in
    let '(b2, a_alloc_info) :=
      if lhs_t then
        let '(ba, t_ab, r_ab) := tpb_alloc b1 "a_blk"%string 128%nat [512%nat] in_dt false in
        (ba, inl (t_ab, r_ab))
      else
        let '(ba, t_at, r_at) := tpb_alloc b1 "a_t_mg"%string 128%nat [(k_tiles_n * 512)%nat] in_dt false in
        let '(bb, t_ar, r_ar) := tpb_alloc ba "a_raw"%string 128%nat [128%nat] in_dt false in
        (bb, inr (t_at, r_at, t_ar, r_ar)) in
    let '(b3, t_ove, r_ove) := tpb_alloc b2 "out_ve"%string 128%nat [1024%nat] out_dt false in
    let '(b4, t_ose, r_ose) := tpb_alloc b3 "out_se"%string 128%nat [1024%nat] out_dt false in
    let p0 := accum_var_ref 0 "psum_0"%string in
    let p1 := accum_var_ref 1 "psum_1"%string in
    let p2 := accum_var_ref 2 "psum_2"%string in
    let p3 := accum_var_ref 3 "psum_3"%string in
    let p4 := accum_var_ref 4 "psum_4"%string in
    let p5 := accum_var_ref 5 "psum_5"%string in
    let p6 := accum_var_ref 6 "psum_6"%string in
    let p7 := accum_var_ref 7 "psum_7"%string in
    let psum_allocs :=
      [ TsAllocAccum 0 "psum_0"%string 128%nat 512%nat;
        TsAllocAccum 1 "psum_1"%string 128%nat 512%nat;
        TsAllocAccum 2 "psum_2"%string 128%nat 512%nat;
        TsAllocAccum 3 "psum_3"%string 128%nat 512%nat;
        TsAllocAccum 4 "psum_4"%string 128%nat 512%nat;
        TsAllocAccum 5 "psum_5"%string 128%nat 512%nat;
        TsAllocAccum 6 "psum_6"%string 128%nat 512%nat;
        TsAllocAccum 7 "psum_7"%string 128%nat 512%nat ] in
    let c_base :=
      if Z.eqb n_sb 1 then TixConst 0
      else TixMul (TixVar "ng"%string) (TixConst 1024) in
    let r_base :=
      tix_simplify
        (TixAdd m_start
           (if Z.eqb m_sb 1 then TixConst 0
            else TixMul (TixVar "mg"%string) (TixConst 512))) in
    let r0_0 := r_base in
    let r0_1 := tix_simplify (TixAdd r_base (TixConst 128)) in
    let r0_2 := tix_simplify (TixAdd r_base (TixConst 256)) in
    let r0_3 := tix_simplify (TixAdd r_base (TixConst 384)) in
    let load_b_strip :=
      if Z.eqb k_tiles 1 then
        [ TsHbmLoad r_bs (hbm_ref2 rb (buf_var rb) (TixConst 0) c_base 128%nat 1024%nat) 128%nat 1024%nat false ]
      else
        let kb_e := TixVar "kb"%string in
        [ TsFor "kb"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkParallel
            [ TsHbmLoad
                (tile_slice2 r_bs (TixConst 0) 128%nat (TixMul kb_e (TixConst 1024)) 1024%nat)
                (hbm_ref2 rb (buf_var rb) (TixMul kb_e (TixConst 128)) c_base 128%nat 1024%nat)
                128%nat 1024%nat false ] ] in
    let pre_tp_stmts :=
      match a_alloc_info with
      | inl _ => []
      | inr (_, r_at, _, r_ar) =>
          let tp_step (kt_e : tix_expr) : list tile_stmt :=
            let km := tix_simplify (TixMul kt_e (TixConst 128)) in
            let ab := tix_simplify (TixMul kt_e (TixConst 512)) in
            [ TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0_0 km 128%nat 128%nat) 128%nat 128%nat false;
              TsTranspose 7 "tp_0"%string (tile_slice2 r_at (TixConst 0) 128%nat ab 128%nat) r_ar 128%nat 128%nat in_dt false;
              TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0_1 km 128%nat 128%nat) 128%nat 128%nat false;
              TsTranspose 7 "tp_1"%string (tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ab (TixConst 128))) 128%nat) r_ar 128%nat 128%nat in_dt false;
              TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0_2 km 128%nat 128%nat) 128%nat 128%nat false;
              TsTranspose 7 "tp_2"%string (tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ab (TixConst 256))) 128%nat) r_ar 128%nat 128%nat in_dt false;
              TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0_3 km 128%nat 128%nat) 128%nat 128%nat false;
              TsTranspose 7 "tp_3"%string (tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ab (TixConst 384))) 128%nat) r_ar 128%nat 128%nat in_dt false ] in
          if Z.eqb k_tiles 1 then tp_step (TixConst 0)
          else [TsFor "kt"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkParallel (tp_step (TixVar "kt"%string))]
      end in
    let mk_a_k (ki_e : tix_expr) :=
      let km := tix_simplify (TixMul ki_e (TixConst 128)) in
      match a_alloc_info with
      | inl (_, r_ab) =>
          ([ TsHbmLoad r_ab (hbm_ref2 lb (buf_var lb) km r_base 128%nat 512%nat) 128%nat 512%nat false ],
           tile_slice2 r_ab (TixConst 0) 128%nat (TixConst 0) 128%nat,
           tile_slice2 r_ab (TixConst 0) 128%nat (TixConst 128) 128%nat,
           tile_slice2 r_ab (TixConst 0) 128%nat (TixConst 256) 128%nat,
           tile_slice2 r_ab (TixConst 0) 128%nat (TixConst 384) 128%nat)
      | inr (_, r_at, _, _) =>
          let ao := tix_simplify (TixMul ki_e (TixConst 512)) in
          ([],
           tile_slice2 r_at (TixConst 0) 128%nat ao 128%nat,
           tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ao (TixConst 128))) 128%nat,
           tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ao (TixConst 256))) 128%nat,
           tile_slice2 r_at (TixConst 0) 128%nat (tix_simplify (TixAdd ao (TixConst 384))) 128%nat)
      end in
    let emit_k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
      let b_off0 := tix_simplify (TixMul ki_e (TixConst 1024)) in
      let b_off1 := tix_simplify (TixAdd b_off0 (TixConst 512)) in
      let rb0 := tile_slice2 r_bs (TixConst 0) 128%nat b_off0 512%nat in
      let rb1 := tile_slice2 r_bs (TixConst 0) 128%nat b_off1 512%nat in
      let '(load_a, la0, la1, la2, la3) := mk_a_k ki_e in
      load_a ++
      [ TsContraction 0 p0 la0 rb0 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 1 p1 la0 rb1 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 2 p2 la1 rb0 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 3 p3 la1 rb1 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 4 p4 la2 rb0 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 5 p5 la2 rb1 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 6 p6 la3 rb0 128%nat 128%nat 512%nat in_dt am false;
        TsContraction 7 p7 la3 rb1 128%nat 128%nat 512%nat in_dt am false ] in
    let k_stmts :=
      if Z.eqb k_tiles 1 then emit_k_step (TixConst 0) TamOverwrite
      else
        [ TsFor "ki"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkReduce
            (emit_k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string)) ] in
    let drain_stmts :=
      [ TsAccumDrain (tile_slice2 r_ove (TixConst 0) 128%nat (TixConst 0) 512%nat) 0 "psum_0"%string 128%nat 512%nat None false;
        TsAccumDrain (tile_slice2 r_ove (TixConst 0) 128%nat (TixConst 512) 512%nat) 1 "psum_1"%string 128%nat 512%nat None false;
        TsHbmStore (hbm_ref2 ob out_nm r0_0 c_base 128%nat 1024%nat) r_ove 128%nat 1024%nat;
        TsAccumDrain (tile_slice2 r_ove (TixConst 0) 128%nat (TixConst 0) 512%nat) 2 "psum_2"%string 128%nat 512%nat None false;
        TsAccumDrain (tile_slice2 r_ove (TixConst 0) 128%nat (TixConst 512) 512%nat) 3 "psum_3"%string 128%nat 512%nat None false;
        TsHbmStore (hbm_ref2 ob out_nm r0_1 c_base 128%nat 1024%nat) r_ove 128%nat 1024%nat;
        TsAccumDrain (tile_slice2 r_ose (TixConst 0) 128%nat (TixConst 0) 512%nat) 4 "psum_4"%string 128%nat 512%nat None false;
        TsAccumDrain (tile_slice2 r_ose (TixConst 0) 128%nat (TixConst 512) 512%nat) 5 "psum_5"%string 128%nat 512%nat None false;
        TsHbmStore (hbm_ref2 ob out_nm r0_2 c_base 128%nat 1024%nat) r_ose 128%nat 1024%nat;
        TsAccumDrain (tile_slice2 r_ose (TixConst 0) 128%nat (TixConst 0) 512%nat) 6 "psum_6"%string 128%nat 512%nat None false;
        TsAccumDrain (tile_slice2 r_ose (TixConst 0) 128%nat (TixConst 512) 512%nat) 7 "psum_7"%string 128%nat 512%nat None false;
        TsHbmStore (hbm_ref2 ob out_nm r0_3 c_base 128%nat 1024%nat) r_ose 128%nat 1024%nat ] in
    let mg_body := pre_tp_stmts ++ psum_allocs ++ k_stmts ++ drain_stmts in
    let mg_wrapped :=
      if Z.eqb m_sb 1 then mg_body
      else [TsFor "mg"%string (TixConst 0) (TixConst m_sb) (TixConst 1) TlkParallel mg_body] in
    let ng_body := load_b_strip ++ mg_wrapped in
    let ng_wrapped :=
      if Z.eqb n_sb 1 then ng_body
      else [TsFor "ng"%string (TixConst 0) (TixConst n_sb) (TixConst 1) TlkParallel ng_body] in
    let b5 := tpb_emits b4 ng_wrapped in
    let a_frees :=
      match a_alloc_info with
      | inl (t_ab, _) => [t_ab]
      | inr (t_at, _, t_ar, _) => [t_ar; t_at]
      end in
    if Nat.eqb n_rem 0%nat then
      let b6 := tpb_frees b5 ([t_ose; t_ove] ++ a_frees ++ [t_bs]) in
      tpb_finish b6
    else
      (* N-remainder pass (n mod 1024 > 0): hoisted b_strip_rem with 8-bank (c1_w > 0)
         or 4-bank dual-engine (c1_w = 0) PSUM superblock! *)
      let b5_free := tpb_frees b5 [t_ose; t_ove; t_bs] in
      let c0_w := Nat.min 512%nat n_rem in
      let c1_w := (n_rem - c0_w)%nat in
      let c_rem_base := TixConst (n_sb * 1024) in
      let '(b6, t_bs_r, r_bs_r) := tpb_alloc b5_free "b_strip_rem"%string 128%nat [(k_tiles_n * n_rem)%nat] in_dt false in
      let '(b7, t_ove_r, r_ove_r) := tpb_alloc b6 "out_ve_rem"%string 128%nat [n_rem] out_dt false in
      let '(b8, t_ose_r, r_ose_r) := tpb_alloc b7 "out_se_rem"%string 128%nat [n_rem] out_dt false in
      let load_b_strip_rem :=
        if Z.eqb k_tiles 1 then
          [ TsHbmLoad r_bs_r (hbm_ref2 rb (buf_var rb) (TixConst 0) c_rem_base 128%nat n_rem) 128%nat n_rem false ]
        else
          let kb_e := TixVar "kb"%string in
          [ TsFor "kb"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkParallel
              [ TsHbmLoad
                  (tile_slice2 r_bs_r (TixConst 0) 128%nat (TixMul kb_e (TixConst n_rem_z)) n_rem)
                  (hbm_ref2 rb (buf_var rb) (TixMul kb_e (TixConst 128)) c_rem_base 128%nat n_rem)
                  128%nat n_rem false ] ] in
      let pr0 := accum_var_ref 0 "psum_rem_0"%string in
      let pr1 := accum_var_ref 1 "psum_rem_1"%string in
      let pr2 := accum_var_ref 2 "psum_rem_2"%string in
      let pr3 := accum_var_ref 3 "psum_rem_3"%string in
      let pr4 := accum_var_ref 4 "psum_rem_4"%string in
      let pr5 := accum_var_ref 5 "psum_rem_5"%string in
      let pr6 := accum_var_ref 6 "psum_rem_6"%string in
      let pr7 := accum_var_ref 7 "psum_rem_7"%string in
      let '(psum_allocs_rem, emit_k_step_rem, drain_stmts_rem) :=
        if Nat.ltb 0%nat c1_w then
          let allocs :=
            [ TsAllocAccum 0 "psum_rem_0"%string 128%nat c0_w;
              TsAllocAccum 1 "psum_rem_1"%string 128%nat c1_w;
              TsAllocAccum 2 "psum_rem_2"%string 128%nat c0_w;
              TsAllocAccum 3 "psum_rem_3"%string 128%nat c1_w;
              TsAllocAccum 4 "psum_rem_4"%string 128%nat c0_w;
              TsAllocAccum 5 "psum_rem_5"%string 128%nat c1_w;
              TsAllocAccum 6 "psum_rem_6"%string 128%nat c0_w;
              TsAllocAccum 7 "psum_rem_7"%string 128%nat c1_w ] in
          let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
            let b_off0 := tix_simplify (TixMul ki_e (TixConst n_rem_z)) in
            let b_off1 := tix_simplify (TixAdd b_off0 (TixConst (Z.of_nat c0_w))) in
            let rb0 := tile_slice2 r_bs_r (TixConst 0) 128%nat b_off0 c0_w in
            let rb1 := tile_slice2 r_bs_r (TixConst 0) 128%nat b_off1 c1_w in
            let '(load_a, la0, la1, la2, la3) := mk_a_k ki_e in
            load_a ++
            [ TsContraction 0 pr0 la0 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 1 pr1 la0 rb1 128%nat 128%nat c1_w in_dt am false;
              TsContraction 2 pr2 la1 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 3 pr3 la1 rb1 128%nat 128%nat c1_w in_dt am false;
              TsContraction 4 pr4 la2 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 5 pr5 la2 rb1 128%nat 128%nat c1_w in_dt am false;
              TsContraction 6 pr6 la3 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 7 pr7 la3 rb1 128%nat 128%nat c1_w in_dt am false ] in
          let drains :=
            [ TsAccumDrain (tile_slice2 r_ove_r (TixConst 0) 128%nat (TixConst 0) c0_w) 0 "psum_rem_0"%string 128%nat c0_w None false;
              TsAccumDrain (tile_slice2 r_ove_r (TixConst 0) 128%nat (TixConst (Z.of_nat c0_w)) c1_w) 1 "psum_rem_1"%string 128%nat c1_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_0 c_rem_base 128%nat n_rem) r_ove_r 128%nat n_rem;
              TsAccumDrain (tile_slice2 r_ove_r (TixConst 0) 128%nat (TixConst 0) c0_w) 2 "psum_rem_2"%string 128%nat c0_w None false;
              TsAccumDrain (tile_slice2 r_ove_r (TixConst 0) 128%nat (TixConst (Z.of_nat c0_w)) c1_w) 3 "psum_rem_3"%string 128%nat c1_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_1 c_rem_base 128%nat n_rem) r_ove_r 128%nat n_rem;
              TsAccumDrain (tile_slice2 r_ose_r (TixConst 0) 128%nat (TixConst 0) c0_w) 4 "psum_rem_4"%string 128%nat c0_w None false;
              TsAccumDrain (tile_slice2 r_ose_r (TixConst 0) 128%nat (TixConst (Z.of_nat c0_w)) c1_w) 5 "psum_rem_5"%string 128%nat c1_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_2 c_rem_base 128%nat n_rem) r_ose_r 128%nat n_rem;
              TsAccumDrain (tile_slice2 r_ose_r (TixConst 0) 128%nat (TixConst 0) c0_w) 6 "psum_rem_6"%string 128%nat c0_w None false;
              TsAccumDrain (tile_slice2 r_ose_r (TixConst 0) 128%nat (TixConst (Z.of_nat c0_w)) c1_w) 7 "psum_rem_7"%string 128%nat c1_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_3 c_rem_base 128%nat n_rem) r_ose_r 128%nat n_rem ] in
          (allocs, k_step, drains)
        else
          let allocs :=
            [ TsAllocAccum 0 "psum_rem_0"%string 128%nat c0_w;
              TsAllocAccum 1 "psum_rem_1"%string 128%nat c0_w;
              TsAllocAccum 4 "psum_rem_4"%string 128%nat c0_w;
              TsAllocAccum 5 "psum_rem_5"%string 128%nat c0_w ] in
          let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
            let b_off0 := tix_simplify (TixMul ki_e (TixConst n_rem_z)) in
            let rb0 := tile_slice2 r_bs_r (TixConst 0) 128%nat b_off0 c0_w in
            let '(load_a, la0, la1, la2, la3) := mk_a_k ki_e in
            load_a ++
            [ TsContraction 0 pr0 la0 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 1 pr1 la1 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 4 pr4 la2 rb0 128%nat 128%nat c0_w in_dt am false;
              TsContraction 5 pr5 la3 rb0 128%nat 128%nat c0_w in_dt am false ] in
          let drains :=
            [ TsAccumDrain r_ove_r 0 "psum_rem_0"%string 128%nat c0_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_0 c_rem_base 128%nat n_rem) r_ove_r 128%nat n_rem;
              TsAccumDrain r_ove_r 1 "psum_rem_1"%string 128%nat c0_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_1 c_rem_base 128%nat n_rem) r_ove_r 128%nat n_rem;
              TsAccumDrain r_ose_r 4 "psum_rem_4"%string 128%nat c0_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_2 c_rem_base 128%nat n_rem) r_ose_r 128%nat n_rem;
              TsAccumDrain r_ose_r 5 "psum_rem_5"%string 128%nat c0_w None false;
              TsHbmStore (hbm_ref2 ob out_nm r0_3 c_rem_base 128%nat n_rem) r_ose_r 128%nat n_rem ] in
          (allocs, k_step, drains) in
      let k_stmts_rem :=
        if Z.eqb k_tiles 1 then emit_k_step_rem (TixConst 0) TamOverwrite
        else
          [ TsFor "ki"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkReduce
              (emit_k_step_rem (TixVar "ki"%string) (TamOnLoopIv "ki"%string)) ] in
      let mg_body_rem := pre_tp_stmts ++ psum_allocs_rem ++ k_stmts_rem ++ drain_stmts_rem in
      let mg_wrapped_rem :=
        if Z.eqb m_sb 1 then mg_body_rem
        else [TsFor "mg"%string (TixConst 0) (TixConst m_sb) (TixConst 1) TlkParallel mg_body_rem] in
      let b9 := tpb_emits b8 (load_b_strip_rem ++ mg_wrapped_rem) in
      let b10 := tpb_frees b9 ([t_ose_r; t_ove_r; t_bs_r] ++ a_frees) in
      tpb_finish b10 in
  let emit_2x2_sb (m_start : tix_expr) (m_len : Z) : list tile_stmt :=
    let tk_z := Z.min 128 k in
    let tk := Z.to_nat tk_z in
    let m_sb := m_len / 256 in
    let n_sb := n / 1024 in
    let k_tiles := k / tk_z in
    let k_tiles_n := Z.to_nat k_tiles in
    let hoist_b :=
      negb is_3d && Z.eqb (Z.modulo k 128) 0 &&
      Z.leb (k_tiles * 1024 * tile_dtype_bytes in_dt) 96000 in
    let b0 := tpb_empty in
    let '(b1, p00) := tpb_alloc_accum b0 0 "psum_00"%string 128%nat 512%nat in
    let '(b2, p01) := tpb_alloc_accum b1 1 "psum_01"%string 128%nat 512%nat in
    let '(b3, p10) := tpb_alloc_accum b2 2 "psum_10"%string 128%nat 512%nat in
    let '(b4, p11) := tpb_alloc_accum b3 3 "psum_11"%string 128%nat 512%nat in
    let '(b5, t_a0, r_a0) := tpb_alloc b4 "a0_t"%string tk [128%nat] in_dt false in
    let '(b6, t_a1, r_a1) := tpb_alloc b5 "a1_t"%string tk [128%nat] in_dt false in
    let '(b7, t_ar_opt, r_ar_opt) :=
      if lhs_t then (b6, None, None)
      else
        let '(bx, tar, rar) := tpb_alloc b6 "a_raw"%string 128%nat [tk] in_dt false in
        (bx, Some tar, Some rar) in
    let r_base :=
      tix_simplify
        (TixAdd m_start
           (if Z.eqb m_sb 1 then TixConst 0
            else TixMul (TixVar "mi"%string) (TixConst 256))) in
    let r0_0 := r_base in
    let r0_1 := tix_simplify (TixAdd r_base (TixConst 128)) in
    let c_base :=
      if Z.eqb n_sb 1 then TixConst 0
      else TixMul (TixVar "ni"%string) (TixConst 1024) in
    let c0_0 := c_base in
    let c0_1 := tix_simplify (TixAdd c_base (TixConst 512)) in
    let mk_a (rm km : tix_expr) :=
      let '(ra, ca, pa, fa) := if lhs_t then (km, rm, tk, 128%nat) else (rm, km, 128%nat, tk) in
      if is_3d then hbm_ref3 lb (buf_var lb) (TixVar "bi"%string) ra ca pa fa
      else hbm_ref2 lb (buf_var lb) ra ca pa fa in
    let mk_b (km cm : tix_expr) :=
      if is_3d then hbm_ref3 rb (buf_var rb) (TixVar "bi"%string) km cm tk 512%nat
      else hbm_ref2 rb (buf_var rb) km cm tk 512%nat in
    let mk_c (rm cm : tix_expr) :=
      if is_3d then hbm_ref3 ob out_nm (TixVar "bi"%string) rm cm 128%nat 512%nat
      else hbm_ref2 ob out_nm rm cm 128%nat 512%nat in
    if hoist_b then
      let '(b8, t_bs, r_bs) := tpb_alloc b7 "b_strip"%string 128%nat [(k_tiles_n * 1024)%nat] in_dt false in
      let '(b9, t_orow, r_orow) := tpb_alloc b8 "c_row"%string 128%nat [1024%nat] out_dt false in
      let load_b_strip :=
        if Z.eqb k_tiles 1 then
          [ TsHbmLoad r_bs (hbm_ref2 rb (buf_var rb) (TixConst 0) c_base 128%nat 1024%nat) 128%nat 1024%nat false ]
        else
          let kb_e := TixVar "kb"%string in
          [ TsFor "kb"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkParallel
              [ TsHbmLoad
                  (tile_slice2 r_bs (TixConst 0) 128%nat (TixMul kb_e (TixConst 1024)) 1024%nat)
                  (hbm_ref2 rb (buf_var rb) (TixMul kb_e (TixConst 128)) c_base 128%nat 1024%nat)
                  128%nat 1024%nat false ] ] in
      let emit_k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
        let km := tix_simplify (TixMul ki_e (TixConst 128)) in
        let b_off0 := tix_simplify (TixMul ki_e (TixConst 1024)) in
        let b_off1 := tix_simplify (TixAdd b_off0 (TixConst 512)) in
        let rb0 := tile_slice2 r_bs (TixConst 0) 128%nat b_off0 512%nat in
        let rb1 := tile_slice2 r_bs (TixConst 0) 128%nat b_off1 512%nat in
        let load_a :=
          match r_ar_opt with
          | None =>
              [ TsHbmLoad r_a0 (mk_a r0_0 km) 128%nat 128%nat false;
                TsHbmLoad r_a1 (mk_a r0_1 km) 128%nat 128%nat false ]
          | Some r_ar =>
              [ TsHbmLoad r_ar (mk_a r0_0 km) 128%nat 128%nat false;
                TsTranspose 7 "tp_0"%string r_a0 r_ar 128%nat 128%nat in_dt false;
                TsHbmLoad r_ar (mk_a r0_1 km) 128%nat 128%nat false;
                TsTranspose 6 "tp_1"%string r_a1 r_ar 128%nat 128%nat in_dt false ]
          end in
        load_a ++
        [ TsContraction 0 p00 r_a0 rb0 128%nat 128%nat 512%nat in_dt am false;
          TsContraction 1 p01 r_a0 rb1 128%nat 128%nat 512%nat in_dt am false;
          TsContraction 2 p10 r_a1 rb0 128%nat 128%nat 512%nat in_dt am false;
          TsContraction 3 p11 r_a1 rb1 128%nat 128%nat 512%nat in_dt am false ] in
      let k_stmts :=
        if Z.eqb k_tiles 1 then emit_k_step (TixConst 0) TamOverwrite
        else
          [ TsFor "ki"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkReduce
              (emit_k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string)) ] in
      let drain_stmts :=
        [ TsAccumDrain (tile_slice2 r_orow (TixConst 0) 128%nat (TixConst 0) 512%nat) 0 (tile_buf_ref_name (tr_id p00)) 128%nat 512%nat None false;
          TsAccumDrain (tile_slice2 r_orow (TixConst 0) 128%nat (TixConst 512) 512%nat) 1 (tile_buf_ref_name (tr_id p01)) 128%nat 512%nat None false;
          TsHbmStore (hbm_ref2 ob out_nm r0_0 c_base 128%nat 1024%nat) r_orow 128%nat 1024%nat;
          TsAccumDrain (tile_slice2 r_orow (TixConst 0) 128%nat (TixConst 0) 512%nat) 2 (tile_buf_ref_name (tr_id p10)) 128%nat 512%nat None false;
          TsAccumDrain (tile_slice2 r_orow (TixConst 0) 128%nat (TixConst 512) 512%nat) 3 (tile_buf_ref_name (tr_id p11)) 128%nat 512%nat None false;
          TsHbmStore (hbm_ref2 ob out_nm r0_1 c_base 128%nat 1024%nat) r_orow 128%nat 1024%nat ] in
      let m_wrapped :=
        if Z.eqb m_sb 1 then k_stmts ++ drain_stmts
        else [TsFor "mi"%string (TixConst 0) (TixConst m_sb) (TixConst 1) TlkParallel (k_stmts ++ drain_stmts)] in
      let n_wrapped :=
        if Z.eqb n_sb 1 then load_b_strip ++ m_wrapped
        else [TsFor "ni"%string (TixConst 0) (TixConst n_sb) (TixConst 1) TlkParallel (load_b_strip ++ m_wrapped)] in
      let b10 := tpb_emits b9 n_wrapped in
      let frees :=
        [t_orow; t_bs] ++
        (match t_ar_opt with Some t => [t] | None => [] end) ++
        [t_a1; t_a0] in
      tpb_finish (tpb_frees b10 frees)
    else
      let '(b8, t_b0, r_b0) := tpb_alloc b7 "b0_t"%string tk [512%nat] in_dt false in
      let '(b9, t_b1, r_b1) := tpb_alloc b8 "b1_t"%string tk [512%nat] in_dt false in
      let '(b10, t_c0, r_c0) := tpb_alloc b9 "c_sb"%string 128%nat [512%nat] out_dt false in
      let emit_k_step (km : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
        let load_a :=
          match r_ar_opt with
          | None =>
              [ TsHbmLoad r_a0 (mk_a r0_0 km) tk 128%nat false;
                TsHbmLoad r_a1 (mk_a r0_1 km) tk 128%nat false ]
          | Some r_ar =>
              [ TsHbmLoad r_ar (mk_a r0_0 km) 128%nat tk false;
                TsTranspose 7 "tp_0"%string r_a0 r_ar 128%nat tk in_dt false;
                TsHbmLoad r_ar (mk_a r0_1 km) 128%nat tk false;
                TsTranspose 6 "tp_1"%string r_a1 r_ar 128%nat tk in_dt false ]
          end in
        load_a ++
        [ TsHbmLoad r_b0 (mk_b km c0_0) tk 512%nat false;
          TsHbmLoad r_b1 (mk_b km c0_1) tk 512%nat false;
          TsContraction 0 p00 r_a0 r_b0 128%nat tk 512%nat in_dt am false;
          TsContraction 1 p01 r_a0 r_b1 128%nat tk 512%nat in_dt am false;
          TsContraction 2 p10 r_a1 r_b0 128%nat tk 512%nat in_dt am false;
          TsContraction 3 p11 r_a1 r_b1 128%nat tk 512%nat in_dt am false ] in
      let k_stmts :=
        if Z.eqb k_tiles 1 then emit_k_step (TixConst 0) TamOverwrite
        else
          [ TsFor "ki"%string (TixConst 0) (TixConst k_tiles) (TixConst 1) TlkReduce
              (emit_k_step (TixMul (TixVar "ki"%string) (TixConst tk_z)) (TamOnLoopIv "ki"%string)) ] in
      let drain_stmts :=
        [ TsAccumDrain r_c0 0 (tile_buf_ref_name (tr_id p00)) 128%nat 512%nat None false;
          TsHbmStore (mk_c r0_0 c0_0) r_c0 128%nat 512%nat;
          TsAccumDrain r_c0 1 (tile_buf_ref_name (tr_id p01)) 128%nat 512%nat None false;
          TsHbmStore (mk_c r0_0 c0_1) r_c0 128%nat 512%nat;
          TsAccumDrain r_c0 2 (tile_buf_ref_name (tr_id p10)) 128%nat 512%nat None false;
          TsHbmStore (mk_c r0_1 c0_0) r_c0 128%nat 512%nat;
          TsAccumDrain r_c0 3 (tile_buf_ref_name (tr_id p11)) 128%nat 512%nat None false;
          TsHbmStore (mk_c r0_1 c0_1) r_c0 128%nat 512%nat ] in
      let n_wrapped :=
        if Z.eqb n_sb 1 then k_stmts ++ drain_stmts
        else [TsFor "ni"%string (TixConst 0) (TixConst n_sb) (TixConst 1) TlkParallel (k_stmts ++ drain_stmts)] in
      let mn_wrapped :=
        if Z.eqb m_sb 1 then n_wrapped
        else [TsFor "mi"%string (TixConst 0) (TixConst m_sb) (TixConst 1) TlkParallel n_wrapped] in
      let top_stmts :=
        if is_3d then
          [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel mn_wrapped]
        else mn_wrapped in
      let b11 := tpb_emits b10 top_stmts in
      let frees :=
        [t_c0; t_b1; t_b0] ++
        (match t_ar_opt with Some t => [t] | None => [] end) ++
        [t_a1; t_a0] in
      tpb_finish (tpb_frees b11 frees) in
  let elem_b := tile_dtype_bytes in_dt in
  let fits_4x2_sb (m_len : Z) : bool :=
    Nat.leb 8%nat (tss_psum_banks sched) && negb is_fp8 && negb is_4d && negb is_3d &&
    negb rhs_t && trivial_epi &&
    Z.eqb (Z.modulo m_len 512) 0 && Z.leb 1024 n && Z.eqb (Z.modulo k 128) 0 &&
    let kt := k / 128 in
    Z.leb (kt * 1024 * elem_b + (if lhs_t then 0 else kt * 512 * elem_b)) 140000 in
  (* Fast path 2a: 8-Bank 4x2 N-outer B-strip PSUM Superblock (512x1024, both lhs_t=true/false!) *)
  if negb (tss_spmd_lnc2 sched) && fits_4x2_sb m then
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1
            (emit_4x2_n_outer_2d (TixConst 0) m))
  (* Fast path 2: 2x2 4-Bank PSUM Superblock (with N-outer B-strip hoist when aligned!) *)
  else if Nat.leb 5%nat (tss_psum_banks sched) && negb is_fp8 && negb is_4d &&
          negb (tss_spmd_lnc2 sched) && negb rhs_t && trivial_epi &&
          Z.eqb (Z.modulo m 256) 0 && Z.eqb (Z.modulo n 1024) 0 &&
          (let tk := Z.min 128 k in Z.eqb (Z.modulo k tk) 0)
  then
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1
            (emit_2x2_sb (TixConst 0) m))
  (* Fast path 3: TRN2 LNC=2 M-split via TixProgramId 0 + TsCoreBarrier (superblock + fallback!) *)
  else if tss_spmd_lnc2 sched && Z.eqb bsz 1 && Z.eqb nqh 1 &&
          (2 <=? m)
  then
    if Z.eqb (Z.modulo m 2) 0 then
      let half_m := m / 2 in
      let m_start := TixMul (TixProgramId 0%nat) (TixConst half_m) in
      if fits_4x2_sb half_m then
        let body := emit_4x2_n_outer_2d m_start half_m ++ [TsCoreBarrier None] in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 2 body)
      else if Nat.leb 5%nat (tss_psum_banks sched) && negb is_fp8 && negb rhs_t && trivial_epi &&
              Z.eqb (Z.modulo half_m 256) 0 && Z.eqb (Z.modulo n 1024) 0 && Z.eqb (Z.modulo k 128) 0 then
        let body := emit_2x2_sb m_start half_m ++ [TsCoreBarrier None] in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 2 body)
      else
        match emit_trn_contraction_2d_grid tpb_empty m_start half_m n k lb rb ob out_nm
                in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
                (bc_epilogue c) None with
        | None => None
        | Some b1 =>
            let b2 := tpb_emit b1 (TsCoreBarrier None) in
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 2 (tpb_finish b2))
        end
    else
      let m0 := (m + 1) / 2 in
      let m1 := m - m0 in
      match emit_trn_contraction_2d_grid tpb_empty (TixConst 0) m0 n k lb rb ob out_nm
              in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
              (bc_epilogue c) None with
      | None => None
      | Some b_c0 =>
          match emit_trn_contraction_2d_grid (tpb_from (tpb_next_tid b_c0)) (TixConst m0) m1 n k lb rb ob out_nm
                  in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
                  (bc_epilogue c) None with
          | None => None
          | Some b_c1 =>
              let body :=
                [ TsIf (TcondCmp TcmpEq (TixProgramId 0%nat) (TixConst 0))
                    (tpb_finish b_c0) (tpb_finish b_c1);
                  TsCoreBarrier None ] in
              Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 2 body)
          end
      end
  (* General path: 2D / 3D / 4D GQA contraction with static tail peels & epilogues *)
  else
    if is_4d then
      let g_ratio := nqh / nkvh in
      let kvh_expr :=
        if Z.eqb g_ratio 1 then TixVar "qh"%string
        else TixFloorDiv (TixVar "qh"%string) (TixConst g_ratio) in
      match emit_trn_contraction_2d_grid tpb_empty (TixConst 0) m n k lb rb ob out_nm
              in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
              (bc_epilogue c) (Some (TixVar "bi"%string, Some (TixVar "qh"%string), Some kvh_expr)) with
      | None => None
      | Some b_in =>
          let body :=
            [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel
               [TsFor "qh"%string (TixConst 0) (TixConst nqh) (TixConst 1) TlkParallel (tpb_finish b_in)]] in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 body)
      end
    else if is_3d then
      match emit_trn_contraction_2d_grid tpb_empty (TixConst 0) m n k lb rb ob out_nm
              in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
              (bc_epilogue c) (Some (TixVar "bi"%string, None, None)) with
      | None => None
      | Some b_in =>
          let body :=
            [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel (tpb_finish b_in)] in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 body)
      end
    else
      match emit_trn_contraction_2d_grid tpb_empty (TixConst 0) m n k lb rb ob out_nm
              in_dt out_dt lhs_t rhs_t (bc_scale_raw c) bias_dt_opt add_dt_opt
              (bc_epilogue c) None with
      | None => None
      | Some b_in =>
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b_in))
      end
  end.

(** Trainium RMSNorm Lowerer:
    - Single-row-tile fast path (hoists weight [W[N]] before M-loop, uses
      [TsElemUnaryExact TileUnarySquare; TsRowReduce TileRedAdd] so T5c fuses
      into [TsActReduce], and [TsElemScalar TileBinMul (1/N)] so T4 offloads to SE);
    - Exact static tail peel for ragged [rows mod 128 <> 0]. *)
Definition emit_trn_rmsnorm_band (b0 : tp_builder) (rp cols_n : nat)
    (r0 : tix_expr) (xb ob : nat) (out_nm : string)
    (in_dt out_dt : tile_dtype)
    (res_opt : option (nat * tile_dtype))
    (w_ref_opt : option (tile_ref * bool))
    (eps_sc inv_cols_sc : tile_scalar) : tp_builder :=
  let dims := Some (rp, cols_n) in
  let dims1 := Some (rp, 1%nat) in
  let '(b1, t_x, r_x) := tpb_alloc b0 "x_t"%string rp [cols_n] in_dt false in
  let b2 := tpb_emit b1 (TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp cols_n) rp cols_n false) in
  let '(b3, r_xf, t_xf_opt) :=
    if tile_dtype_eqb in_dt TileF32 then (b2, r_x, None)
    else
      let '(bx, txf, rxf) := tpb_alloc b2 "x_f"%string rp [cols_n] TileF32 false in
      let bx1 := tpb_emit bx (TsElemUnaryExact rxf r_x (TileUnaryCast TileF32) false dims) in
      (bx1, rxf, Some txf) in
  (* Optional residual add *)
  let '(b4, r_val, tids_res) :=
    match res_opt with
    | None => (b3, r_xf, [])
    | Some (rb, r_dt) =>
        let '(ba, t_r, r_r) := tpb_alloc b3 "r_t"%string rp [cols_n] r_dt false in
        let ba1 := tpb_emit ba (TsHbmLoad r_r (hbm_ref2 rb (buf_var rb) r0 (TixConst 0) rp cols_n) rp cols_n false) in
        let '(ba2, r_rf, t_rf_l) :=
          if tile_dtype_eqb r_dt TileF32 then (ba1, r_r, [t_r])
          else
            let '(bc, trf, rrf) := tpb_alloc ba1 "r_f"%string rp [cols_n] TileF32 false in
            let bc1 := tpb_emit bc (TsElemUnaryExact rrf r_r (TileUnaryCast TileF32) false dims) in
            (bc1, rrf, [trf; t_r]) in
        let '(ba3, t_sum, r_sum) := tpb_alloc ba2 "xr_s"%string rp [cols_n] TileF32 false in
        let ba4 := tpb_emit ba3 (TsElemBinary r_sum r_xf r_rf TileBinAdd dims) in
        (ba4, r_sum, t_sum :: t_rf_l)
    end in
  (* Square + RowReduce sum -> T5c fuses into TsActReduce *)
  let '(b5, t_sq, r_sq) := tpb_alloc b4 "x_sq"%string rp [cols_n] TileF32 false in
  let '(b6, t_ss, r_ss) := tpb_alloc b5 "x_ss"%string rp [1%nat] TileF32 false in
  let b7 := tpb_emits b6
    [ TsElemUnaryExact r_sq r_val TileUnarySquare false dims;
      TsRowReduce r_ss r_sq TileRedAdd 1%nat rp cols_n;
      TsElemScalar r_ss r_ss TileBinMul inv_cols_sc (Some (TileBinAdd, eps_sc)) false dims1;
      TsElemLut r_ss r_ss TileLutRsqrt None None false dims1 ] in
  (* Scale by inv_rms *)
  let '(b8, t_sc, r_sc) := tpb_alloc b7 "x_sc"%string rp [cols_n] TileF32 false in
  let b9 := tpb_emit b8 (TsElemScalar r_sc r_val TileBinMul (TscRef r_ss) None false dims) in
  (* Optional weight multiply *)
  let '(b10, r_norm, tids_w) :=
    match w_ref_opt with
    | None => (b9, r_sc, [])
    | Some (r_w_128, is_128) =>
        let '(ba, t_no, r_no) := tpb_alloc b9 "x_no"%string rp [cols_n] TileF32 false in
        let r_w_use := if is_128 then r_w_128 else tile_slice2 r_w_128 (TixConst 0) rp (TixConst 0) cols_n in
        let ba1 := tpb_emit ba (TsElemBinary r_no r_sc r_w_use TileBinMul dims) in
        (ba1, r_no, [t_no])
    end in
  (* Optional cast to out_dt + HBM store *)
  let '(b11, r_out, tids_o) :=
    if tile_dtype_eqb out_dt TileF32 then (b10, r_norm, [])
    else
      let '(ba, t_o, r_o) := tpb_alloc b10 "y_o"%string rp [cols_n] out_dt false in
      let ba1 := tpb_emit ba (TsElemUnaryExact r_o r_norm (TileUnaryCast out_dt) false dims) in
      (ba1, r_o, [t_o]) in
  let b12 := tpb_emit b11 (TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp cols_n) r_out rp cols_n) in
  let all_frees :=
    tids_o ++ tids_w ++ [t_sc; t_ss; t_sq] ++ tids_res ++
    (match t_xf_opt with Some t => [t] | None => [] end) ++ [t_x] in
  tpb_frees b12 all_frees.

Definition emit_trn_rmsnorm_bf16_band (b0 : tp_builder) (rp cols_n : nat)
    (r0 : tix_expr) (xb ob : nat) (out_nm : string)
    (res_opt : option nat) (w_ref_opt : option (tile_ref * bool))
    (eps_sc inv_cols_sc : tile_scalar) : tp_builder :=
  let dims := Some (rp, cols_n) in
  let dims1 := Some (rp, 1%nat) in
  let '(b1, t_x, r_x) := tpb_alloc b0 "x_bf"%string rp [cols_n] TileBF16 false in
  let b2 := tpb_emit b1 (TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp cols_n) rp cols_n false) in
  let b3 :=
    match res_opt with
    | None => b2
    | Some rb =>
        let '(ba, t_r, r_r) := tpb_alloc b2 "r_bf"%string rp [cols_n] TileBF16 false in
        let ba1 := tpb_emits ba
          [ TsHbmLoad r_r (hbm_ref2 rb (buf_var rb) r0 (TixConst 0) rp cols_n) rp cols_n false;
            TsElemBinary r_x r_x r_r TileBinAdd dims ] in
        tpb_free ba1 t_r
    end in
  let '(b4, t_sq, r_sq) := tpb_alloc b3 "sq_bf"%string rp [cols_n] TileBF16 false in
  let '(b5, t_ss, r_ss) := tpb_alloc b4 "r_ss"%string rp [1%nat] TileF32 false in
  let '(b6, t_inv, r_inv) := tpb_alloc b5 "r_inv"%string rp [1%nat] TileF32 false in
  let '(b7, t_y, r_y) := tpb_alloc b6 "y_bf"%string rp [cols_n] TileBF16 false in
  let b8 := tpb_emits b7
    [ TsActReduce r_sq r_x TactSquare None TileRedAdd r_ss rp cols_n;
      TsElemScalar r_ss r_ss TileBinMul inv_cols_sc (Some (TileBinAdd, eps_sc)) false dims1;
      TsElemLut r_inv r_ss TileLutRsqrt None None false dims1;
      TsElemScalar r_y r_x TileBinMul (TscRef r_inv) None false dims ] in
  let b9 :=
    match w_ref_opt with
    | None => b8
    | Some (r_w_128, is_128) =>
        let r_w_use := if is_128 then r_w_128 else tile_slice2 r_w_128 (TixConst 0) rp (TixConst 0) cols_n in
        tpb_emit b8 (TsElemBinary r_y r_y r_w_use TileBinMul dims)
    end in
  let b10 := tpb_emit b9 (TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp cols_n) r_y rp cols_n) in
  tpb_frees b10 [t_y; t_inv; t_ss; t_sq; t_x].

Definition lower_trn_row_reduce (arch : string) (caps : tile_target_caps)
    (sched : tile_schedule_spec) (sym : string) (rr : bound_row_reduce)
    : option tile_program :=
  let rows := brr_rows rr in
  let cols := brr_cols rr in
  let cols_n := Z.to_nat cols in
  let xb := brr_in_buf rr in
  let ob := brr_out_buf rr in
  let? in_dt := floating_to_tile_dtype caps (brr_in_fmt rr) in
  let? out_dt := floating_to_tile_dtype caps (brr_out_fmt rr) in
  let out_nm := trn_out_name ob false in
  let tm := Nat.min 128%nat (Z.to_nat rows) in
  let m_full := (Z.to_nat rows / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat rows) tm in
  match brr_kind rr with
  | RrkRmsNorm eps_raw res_opt w_opt =>
      match fp32_bits_to_trn_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_cols_sc := TscRatio 1 cols in
          let? res_dt_opt := opt_opt_dtype caps res_opt (brr_res_fmt rr) in
          let? w_dt_opt := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          let decls :=
            [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false] ++
            (match res_dt_opt with
             | Some (rb, rdt) => [mk_hbm_decl_2d rb (buf_var rb) rows cols rdt false false]
             | None => []
             end) ++
            (match w_dt_opt with
             | Some (wb, wdt) => [mk_hbm_decl_2d wb (buf_var wb) 1 cols wdt false false]
             | None => []
             end) ++
            [mk_hbm_decl_2d ob out_nm rows cols out_dt true true] in
          let arg_bufs := map thd_buf_id decls in
          let wr_bufs := [ob] in
          let pure_bf16 :=
            tile_dtype_eqb in_dt TileBF16 && tile_dtype_eqb out_dt TileBF16 &&
            (match res_dt_opt with None => true | Some (_, rdt) => tile_dtype_eqb rdt TileBF16 end) &&
            (match w_dt_opt with None => true | Some (_, wdt) => tile_dtype_eqb wdt TileBF16 end) in
          if pure_bf16 then
            (* Pure-BF16 roofline fast path: 0 FP32 casts, hoisted BF16 weight, direct TsActReduce! *)
            let res_id_opt := option_map fst res_dt_opt in
            let '(b1, w_bc_opt, w_frees) :=
              match w_dt_opt with
              | None => (tpb_empty, None, [])
              | Some (wb, _) =>
                  let '(ba, t_w1, r_w1) := tpb_alloc tpb_empty "w_1"%string 1%nat [cols_n] TileBF16 false in
                  let '(ba1, t_wb, r_wb) := tpb_alloc ba "w_bc"%string 128%nat [cols_n] TileBF16 false in
                  let ba2 := tpb_emits ba1
                    [ TsHbmLoad r_w1 (hbm_ref1 wb (buf_var wb) (TixConst 0) cols_n) 1%nat cols_n false;
                      TsBroadcastRow r_wb r_w1 128%nat cols_n TileBF16 ] in
                  let ba3 := tpb_free ba2 t_w1 in
                  (ba3, Some r_wb, [t_wb])
              end in
            let w_for_main := option_map (fun r => (r, Nat.eqb tm 128%nat)) w_bc_opt in
            let b2 :=
              if Nat.eqb m_full 1%nat then
                emit_trn_rmsnorm_bf16_band b1 tm cols_n (TixConst 0) xb ob out_nm
                  res_id_opt w_for_main eps_sc inv_cols_sc
              else
                let bm0 := tpb_from (tpb_next_tid b1) in
                let bm1 := emit_trn_rmsnorm_bf16_band bm0 tm cols_n
                             (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm)))
                             xb ob out_nm res_id_opt w_for_main eps_sc inv_cols_sc in
                tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b1 |}
                  (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                     (tpb_finish bm1)) in
            let b3 :=
              if Nat.eqb m_rem 0%nat then b2
              else
                let w_for_rem := option_map (fun r => (r, false)) w_bc_opt in
                emit_trn_rmsnorm_bf16_band b2 m_rem cols_n (TixConst (Z.of_nat (m_full * tm)))
                  xb ob out_nm res_id_opt w_for_rem eps_sc inv_cols_sc in
            let b4 := tpb_frees b3 w_frees in
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b4))
          else
          (* Hoist optional weight [1, cols] -> broadcast [128, cols] before M-loop *)
          let '(b1, w_bc_opt, w_frees) :=
            match w_dt_opt with
            | None => (tpb_empty, None, [])
            | Some (wb, wdt) =>
                let '(ba, t_w1, r_w1) := tpb_alloc tpb_empty "w_1"%string 1%nat [cols_n] wdt false in
                let ba1 := tpb_emit ba (TsHbmLoad r_w1 (hbm_ref1 wb (buf_var wb) (TixConst 0) cols_n) 1%nat cols_n false) in
                let '(ba2, r_w1f, t_wf_l) :=
                  if tile_dtype_eqb wdt TileF32 then (ba1, r_w1, [t_w1])
                  else
                    let '(bc, twf, rwf) := tpb_alloc ba1 "w_1f"%string 1%nat [cols_n] TileF32 false in
                    let bc1 := tpb_emit bc (TsElemUnaryExact rwf r_w1 (TileUnaryCast TileF32) false (Some (1%nat, cols_n))) in
                    (bc1, rwf, [twf; t_w1]) in
                let '(ba3, t_wb, r_wb) := tpb_alloc ba2 "w_bc"%string 128%nat [cols_n] TileF32 false in
                let ba4 := tpb_emit ba3 (TsBroadcastRow r_wb r_w1f 128%nat cols_n TileF32) in
                (ba4, Some r_wb, t_wb :: t_wf_l)
            end in
          let w_for_main := option_map (fun r => (r, Nat.eqb tm 128%nat)) w_bc_opt in
          let b2 :=
            if Nat.eqb m_full 1%nat then
              emit_trn_rmsnorm_band b1 tm cols_n (TixConst 0) xb ob out_nm
                in_dt out_dt res_dt_opt w_for_main eps_sc inv_cols_sc
            else
              let bm0 := tpb_from (tpb_next_tid b1) in
              let bm1 := emit_trn_rmsnorm_band bm0 tm cols_n
                           (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm)))
                           xb ob out_nm in_dt out_dt res_dt_opt w_for_main eps_sc inv_cols_sc in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b1 |}
                (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          let b3 :=
            if Nat.eqb m_rem 0%nat then b2
            else
              let w_for_rem := option_map (fun r => (r, false)) w_bc_opt in
              emit_trn_rmsnorm_band b2 m_rem cols_n (TixConst (Z.of_nat (m_full * tm)))
                xb ob out_nm in_dt out_dt res_dt_opt w_for_rem eps_sc inv_cols_sc in
          let b4 := tpb_frees b3 w_frees in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b4))
      end
  | RrkOnlineSoftmax sc_opt =>
      let sc_trn_opt :=
        match sc_opt with
        | None => Some None
        | Some raw => option_map Some (fp32_bits_to_trn_scalar raw)
        end in
      match sc_trn_opt with
      | None => None
      | Some scale_sc_opt =>
          let decls :=
            [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false;
             mk_hbm_decl_2d ob out_nm rows cols out_dt true true] in
          let arg_bufs := [xb; ob] in
          let wr_bufs := [ob] in
          let emit_sm_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
            let dims := Some (rp, cols_n) in
            let dims1 := Some (rp, 1%nat) in
            let '(ba, t_x, r_x) := tpb_alloc b_in "s_x"%string rp [cols_n] in_dt false in
            let ba1 := tpb_emit ba (TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp cols_n) rp cols_n false) in
            let '(ba2, r_xf, t_xf_l) :=
              if tile_dtype_eqb in_dt TileF32 then (ba1, r_x, [])
              else
                let '(bc, txf, rxf) := tpb_alloc ba1 "s_xf"%string rp [cols_n] TileF32 false in
                let bc1 := tpb_emit bc (TsElemUnaryExact rxf r_x (TileUnaryCast TileF32) false dims) in
                (bc1, rxf, [txf]) in
            let '(ba3, r_s, t_sc_l) :=
              match scale_sc_opt with
              | None => (ba2, r_xf, [])
              | Some sc =>
                  let '(bc, tsc, rsc) := tpb_alloc ba2 "s_sc"%string rp [cols_n] TileF32 false in
                  let bc1 := tpb_emit bc (TsElemScalar rsc r_xf TileBinMul sc None false dims) in
                  (bc1, rsc, [tsc])
              end in
            let '(ba4, t_mx, r_mx) := tpb_alloc ba3 "s_mx"%string rp [1%nat] TileF32 false in
            let '(ba5, t_ex, r_ex) := tpb_alloc ba4 "s_ex"%string rp [cols_n] TileF32 false in
            let '(ba6, t_sm, r_sm) := tpb_alloc ba5 "s_sm"%string rp [1%nat] TileF32 false in
            let '(ba7, t_rc, r_rc) := tpb_alloc ba6 "s_rc"%string rp [1%nat] TileF32 false in
            let '(ba8, t_pr, r_pr) := tpb_alloc ba7 "s_pr"%string rp [cols_n] TileF32 false in
            let ba9 := tpb_emits ba8
              [ TsRowReduce r_mx r_s TileRedMax 1%nat rp cols_n;
                TsElemScalar r_ex r_s TileBinSub (TscRef r_mx) None false dims;
                TsElemLut r_ex r_ex TileLutExp None None false dims;
                TsRowReduce r_sm r_ex TileRedAdd 1%nat rp cols_n;
                TsElemLut r_rc r_sm TileLutRecip None None false dims1;
                TsElemScalar r_pr r_ex TileBinMul (TscRef r_rc) None false dims ] in
            let '(ba10, r_out, t_o_l) :=
              if tile_dtype_eqb out_dt TileF32 then (ba9, r_pr, [])
              else
                let '(bc, to, ro) := tpb_alloc ba9 "s_o"%string rp [cols_n] out_dt false in
                let bc1 := tpb_emit bc (TsElemUnaryExact ro r_pr (TileUnaryCast out_dt) false dims) in
                (bc1, ro, [to]) in
            let ba11 := tpb_emit ba10 (TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp cols_n) r_out rp cols_n) in
            tpb_frees ba11 (t_o_l ++ [t_pr; t_rc; t_sm; t_ex; t_mx] ++ t_sc_l ++ t_xf_l ++ [t_x]) in
          let b1 :=
            if Nat.eqb m_full 1%nat then
              emit_sm_band tpb_empty tm (TixConst 0)
            else
              let bm0 := tpb_empty in
              let bm1 := emit_sm_band bm0 tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
                (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          let b2 :=
            if Nat.eqb m_rem 0%nat then b1
            else emit_sm_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b2))
      end
  end.

(** Trainium Elementwise DAG Lowerer:
    - Split-half RoPE (with [pack_128] 2x64->128 packing when enabled & [rows mod 128 = 0]);
    - Fast pure-BF16 SiLU streaming (0 FP32 cast overhead);
    - Generic 1D/2D single-store & multi-store DAG with CSE memoization
      (covers 3-output AdamW FP32, unseen [tanh(a*x+b)], etc.). *)
Definition lower_trn_elementwise (arch : string) (caps : tile_target_caps)
    (sched : tile_schedule_spec) (sym : string) (ew : bound_elementwise_dag)
    : option tile_program :=
  if bew_is_rope ew then
    let rows := bew_rows ew in
    let cols := bew_cols ew in
    let half := bew_loop_cols ew in
    let half_n := Z.to_nat half in
    let xb := bew_rope_x_buf ew in
    let cb := bew_rope_cos_buf ew in
    let sb := bew_rope_sin_buf ew in
    let ob := bew_rope_out_buf ew in
    let? in_dt := floating_to_tile_dtype caps (bew_rope_in_fmt ew) in
    let? cos_dt := floating_to_tile_dtype caps (bew_rope_cos_fmt ew) in
    let? sin_dt := floating_to_tile_dtype caps (bew_rope_sin_fmt ew) in
    let? out_dt := floating_to_tile_dtype caps (bew_rope_out_fmt ew) in
    let out_nm := trn_out_name ob false in
    let decls :=
      [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false;
       mk_hbm_decl_2d cb (buf_var cb) rows half cos_dt false false;
       mk_hbm_decl_2d sb (buf_var sb) rows half sin_dt false false;
       mk_hbm_decl_2d ob out_nm rows cols out_dt true true] in
    let arg_bufs := [xb; cb; sb; ob] in
    let wr_bufs := [ob] in
    if tss_pack_128 sched && Z.ltb rows 128 && Nat.leb 1%nat (Z.to_nat rows) && Nat.leb 1%nat half_n then
      (* 2x64 -> 128 partition packing for small rows < 128: packs [x_lo; x_hi] across 2*rp <= 128 partitions
         so both [x * cos] and [x * sin] run at full vector width. For rows >= 128, the 128-row direct band
         below already saturates all 128 partitions while cutting cos/sin DMA & loop count in half! *)
      let tp := Nat.min 64%nat (Z.to_nat rows) in
      let m_full := (Z.to_nat rows / tp)%nat in
      let m_rem := Nat.modulo (Z.to_nat rows) tp in
      let emit_rope_pack_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
        let p2 := (2 * rp)%nat in
        let dims2 := Some (p2, half_n) in
        let dims1 := Some (rp, half_n) in
        let '(b1, t_xp, r_xp) := tpb_alloc b_in "x_pack"%string p2 [half_n] in_dt false in
        let '(b2, t_cp, r_cp) := tpb_alloc b1 "c_pack"%string p2 [half_n] cos_dt false in
        let '(b3, t_sp, r_sp) := tpb_alloc b2 "s_pack"%string p2 [half_n] sin_dt false in
        let b4 := tpb_emits b3
          [ TsHbmLoad (tile_slice2 r_xp (TixConst 0) rp (TixConst 0) half_n)
              (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp half_n) rp half_n false;
            TsHbmLoad (tile_slice2 r_xp (TixConst (Z.of_nat rp)) rp (TixConst 0) half_n)
              (hbm_ref2 xb (buf_var xb) r0 (TixConst half) rp half_n) rp half_n false;
            TsHbmLoad (tile_slice2 r_cp (TixConst 0) rp (TixConst 0) half_n)
              (hbm_ref2 cb (buf_var cb) r0 (TixConst 0) rp half_n) rp half_n false;
            TsHbmLoad (tile_slice2 r_cp (TixConst (Z.of_nat rp)) rp (TixConst 0) half_n)
              (hbm_ref2 cb (buf_var cb) r0 (TixConst 0) rp half_n) rp half_n false;
            TsHbmLoad (tile_slice2 r_sp (TixConst 0) rp (TixConst 0) half_n)
              (hbm_ref2 sb (buf_var sb) r0 (TixConst 0) rp half_n) rp half_n false;
            TsHbmLoad (tile_slice2 r_sp (TixConst (Z.of_nat rp)) rp (TixConst 0) half_n)
              (hbm_ref2 sb (buf_var sb) r0 (TixConst 0) rp half_n) rp half_n false ] in
        let '(b5a, r_xfp, f_xfp) :=
          if tile_dtype_eqb in_dt TileF32 then (b4, r_xp, [])
          else
            let '(ba, txf, rxf) := tpb_alloc b4 "xf_pack"%string p2 [half_n] TileF32 false in
            (tpb_emit ba (TsElemUnaryExact rxf r_xp (TileUnaryCast TileF32) false dims2), rxf, [txf]) in
        let '(b5b, r_cfp, f_cfp) :=
          if tile_dtype_eqb cos_dt TileF32 then (b5a, r_cp, [])
          else
            let '(ba, tcf, rcf) := tpb_alloc b5a "cf_pack"%string p2 [half_n] TileF32 false in
            (tpb_emit ba (TsElemUnaryExact rcf r_cp (TileUnaryCast TileF32) false dims2), rcf, [tcf]) in
        let '(b5, r_sfp, f_sfp) :=
          if tile_dtype_eqb sin_dt TileF32 then (b5b, r_sp, [])
          else
            let '(ba, tsf, rsf) := tpb_alloc b5b "sf_pack"%string p2 [half_n] TileF32 false in
            (tpb_emit ba (TsElemUnaryExact rsf r_sp (TileUnaryCast TileF32) false dims2), rsf, [tsf]) in
        let cast_in_frees := f_sfp ++ f_cfp ++ f_xfp in
        let '(b6, t_pxc, r_pxc) := tpb_alloc b5 "p_xc"%string p2 [half_n] TileF32 false in
        let '(b7, t_pxs, r_pxs) := tpb_alloc b6 "p_xs"%string p2 [half_n] TileF32 false in
        let '(b8, t_ylf, r_ylf) := tpb_alloc b7 "y_lo"%string rp [half_n] TileF32 false in
        let '(b9, t_yhf, r_yhf) := tpb_alloc b8 "y_hi"%string rp [half_n] TileF32 false in
        let b10 := tpb_emits b9
          [ TsElemBinary r_pxc r_xfp r_cfp TileBinMul dims2;
            TsElemBinary r_pxs r_xfp r_sfp TileBinMul dims2;
            TsElemBinary r_ylf
              (tile_slice2 r_pxc (TixConst 0) rp (TixConst 0) half_n)
              (tile_slice2 r_pxs (TixConst (Z.of_nat rp)) rp (TixConst 0) half_n)
              TileBinSub dims1;
            TsElemBinary r_yhf
              (tile_slice2 r_pxs (TixConst 0) rp (TixConst 0) half_n)
              (tile_slice2 r_pxc (TixConst (Z.of_nat rp)) rp (TixConst 0) half_n)
              TileBinAdd dims1 ] in
        let '(b11, r_yl, r_yh, cast_out_frees) :=
          if tile_dtype_eqb out_dt TileF32 then (b10, r_ylf, r_yhf, [])
          else
            let '(ba, tylo, rylo) := tpb_alloc b10 "y_lo_o"%string rp [half_n] out_dt false in
            let '(bb, tyho, ryho) := tpb_alloc ba "y_hi_o"%string rp [half_n] out_dt false in
            let bc := tpb_emits bb
              [ TsElemUnaryExact rylo r_ylf (TileUnaryCast out_dt) false dims1;
                TsElemUnaryExact ryho r_yhf (TileUnaryCast out_dt) false dims1 ] in
            (bc, rylo, ryho, [tyho; tylo]) in
        let b12 := tpb_emits b11
          [ TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp half_n) r_yl rp half_n;
            TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst half) rp half_n) r_yh rp half_n ] in
        tpb_frees b12
          (cast_out_frees ++ [t_yhf; t_ylf; t_pxs; t_pxc] ++ cast_in_frees ++ [t_sp; t_cp; t_xp]) in
      let b1 :=
        if Nat.eqb m_full 1%nat then emit_rope_pack_band tpb_empty tp (TixConst 0)
        else
          let bm1 := emit_rope_pack_band tpb_empty tp (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tp))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
            (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
      let b2 :=
        if Nat.eqb m_rem 0%nat then b1
        else emit_rope_pack_band b1 m_rem (TixConst (Z.of_nat (m_full * tp))) in
      Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b2))
    else
    let tm := Nat.min 128%nat (Z.to_nat rows) in
    let m_full := (Z.to_nat rows / tm)%nat in
    let m_rem := Nat.modulo (Z.to_nat rows) tm in
    let emit_rope_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
      let dims := Some (rp, half_n) in
      let '(b1, t_xl, r_xl) := tpb_alloc b_in "x_lo"%string rp [half_n] in_dt false in
      let '(b2, t_xh, r_xh) := tpb_alloc b1 "x_hi"%string rp [half_n] in_dt false in
      let '(b3, t_cs, r_cs) := tpb_alloc b2 "r_cs"%string rp [half_n] cos_dt false in
      let '(b4, t_sn, r_sn) := tpb_alloc b3 "r_sn"%string rp [half_n] sin_dt false in
      let b5 := tpb_emits b4
        [ TsHbmLoad r_xl (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp half_n) rp half_n false;
          TsHbmLoad r_xh (hbm_ref2 xb (buf_var xb) r0 (TixConst half) rp half_n) rp half_n false;
          TsHbmLoad r_cs (hbm_ref2 cb (buf_var cb) r0 (TixConst 0) rp half_n) rp half_n false;
          TsHbmLoad r_sn (hbm_ref2 sb (buf_var sb) r0 (TixConst 0) rp half_n) rp half_n false ] in
      let '(b5a, r_xlf, r_xhf, f_xf) :=
        if tile_dtype_eqb in_dt TileF32 then (b5, r_xl, r_xh, [])
        else
          let '(ba, txlf, rxlf) := tpb_alloc b5 "xl_f"%string rp [half_n] TileF32 false in
          let '(bb, txhf, rxhf) := tpb_alloc ba "xh_f"%string rp [half_n] TileF32 false in
          let bc := tpb_emits bb
            [ TsElemUnaryExact rxlf r_xl (TileUnaryCast TileF32) false dims;
              TsElemUnaryExact rxhf r_xh (TileUnaryCast TileF32) false dims ] in
          (bc, rxlf, rxhf, [txhf; txlf]) in
      let '(b5b, r_csf, f_cf) :=
        if tile_dtype_eqb cos_dt TileF32 then (b5a, r_cs, [])
        else
          let '(ba, tcsf, rcsf) := tpb_alloc b5a "cs_f"%string rp [half_n] TileF32 false in
          (tpb_emit ba (TsElemUnaryExact rcsf r_cs (TileUnaryCast TileF32) false dims), rcsf, [tcsf]) in
      let '(b5c, r_snf, f_sf) :=
        if tile_dtype_eqb sin_dt TileF32 then (b5b, r_sn, [])
        else
          let '(ba, tsnf, rsnf) := tpb_alloc b5b "sn_f"%string rp [half_n] TileF32 false in
          (tpb_emit ba (TsElemUnaryExact rsnf r_sn (TileUnaryCast TileF32) false dims), rsnf, [tsnf]) in
      let cast_in_frees := f_sf ++ f_cf ++ f_xf in
      let '(b6, t1, r1) := tpb_alloc b5c "rp1"%string rp [half_n] TileF32 false in
      let '(b7, t2, r2) := tpb_alloc b6 "rp2"%string rp [half_n] TileF32 false in
      let '(b8, t3, r3) := tpb_alloc b7 "rp3"%string rp [half_n] TileF32 false in
      let '(b9, t4, r4) := tpb_alloc b8 "rp4"%string rp [half_n] TileF32 false in
      let '(b10, tylf, rylf) := tpb_alloc b9 "y_lo"%string rp [half_n] TileF32 false in
      let '(b11, tyhf, ryhf) := tpb_alloc b10 "y_hi"%string rp [half_n] TileF32 false in
      let b12 := tpb_emits b11
        [ TsElemBinary r1 r_xlf r_csf TileBinMul dims;
          TsElemBinary r2 r_xhf r_snf TileBinMul dims;
          TsElemBinary rylf r1 r2 TileBinSub dims;
          TsElemBinary r3 r_xlf r_snf TileBinMul dims;
          TsElemBinary r4 r_xhf r_csf TileBinMul dims;
          TsElemBinary ryhf r3 r4 TileBinAdd dims ] in
      let '(b13, ryl, ryh, cast_out_frees) :=
        if tile_dtype_eqb out_dt TileF32 then (b12, rylf, ryhf, [])
        else
          let '(ba, tylo, rylo) := tpb_alloc b12 "y_lo_o"%string rp [half_n] out_dt false in
          let '(bb, tyho, ryho) := tpb_alloc ba "y_hi_o"%string rp [half_n] out_dt false in
          let bc := tpb_emits bb
            [ TsElemUnaryExact rylo rylf (TileUnaryCast out_dt) false dims;
              TsElemUnaryExact ryho ryhf (TileUnaryCast out_dt) false dims ] in
          (bc, rylo, ryho, [tyho; tylo]) in
      let b14 := tpb_emits b13
        [ TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp half_n) ryl rp half_n;
          TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst half) rp half_n) ryh rp half_n ] in
      tpb_frees b14 (cast_out_frees ++ [tyhf; tylf; t4; t3; t2; t1] ++ cast_in_frees ++ [t_sn; t_cs; t_xh; t_xl]) in
    let b1 :=
      if Nat.eqb m_full 1%nat then emit_rope_band tpb_empty tm (TixConst 0)
      else
        let bm1 := emit_rope_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
        tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
          (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
             (tpb_finish bm1)) in
    let b2 :=
      if Nat.eqb m_rem 0%nat then b1
      else emit_rope_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b2))
  else
    (* General 1D/2D single-store or multi-store elementwise DAG *)
    let rows := bew_rows ew in
    let cols := bew_cols ew in
    let is_2d := bew_is_2d ew in
    let stores := bew_stores ew in
    let sorted_ins := sort_in_bufs (bew_in_bufs ew) in
    let? sorted_ins_dt :=
      map_option (fun '(bid, fmt, off) =>
        let? dt := floating_to_tile_dtype caps fmt in Some (bid, dt, off)) sorted_ins in
    let? stores_dt :=
      map_option (fun st =>
        let? odt := floating_to_tile_dtype caps (bes_out_fmt st) in Some (st, odt)) stores in
    let multi_out := Nat.ltb 1%nat (length stores) in
    let in_decls := map (fun '(bid, dt, _) =>
      if is_2d then mk_hbm_decl_2d bid (buf_var bid) rows cols dt false false
      else mk_hbm_decl_1d bid (buf_var bid) rows dt false false) sorted_ins_dt in
    let out_decls := map (fun '(st, dt) =>
      let ob := bes_out_buf st in
      let onm := trn_out_name ob multi_out in
      if is_2d then mk_hbm_decl_2d ob onm rows cols dt true true
      else mk_hbm_decl_1d ob onm rows dt true true) stores_dt in
    let decls := in_decls ++ out_decls in
    let arg_bufs := map thd_buf_id decls in
    let wr_bufs := map bes_out_buf stores in
    (* Fast pure-BF16 SiLU streaming path (0 FP32 casts, wider F tiles) *)
    let pure_bf16_silu_opt :=
      match stores_dt, sorted_ins_dt with
      | [(st, odt)], [(ib, idt, _)] =>
          if Z.eqb (bes_col_offset st) 0 &&
             tile_dtype_eqb idt TileBF16 &&
             tile_dtype_eqb odt TileBF16 then
            match match_silu_expr (bes_expr st) with
            | Some inner =>
                match strip_ext_f32 inner with
                | SELoad ib' _ _ => if Nat.eqb ib ib' then Some (ib, bes_out_buf st) else None
                | _ => None
                end
            | None => None
            end
          else None
      | _, _ => None
      end in
    match pure_bf16_silu_opt with
    | Some (ib, ob) =>
        let onm := trn_out_name ob false in
        let tm := Nat.min 128%nat (Z.to_nat rows) in
        let tn :=
          if is_2d then
            if Z.leb 2048 cols && Z.eqb (Z.modulo cols 2048) 0 then 2048%nat
            else if Z.leb 1536 cols && Z.eqb (Z.modulo cols 1536) 0 then 1536%nat
            else if Z.leb 1024 cols && Z.eqb (Z.modulo cols 1024) 0 then 1024%nat
            else Nat.min 512%nat (Z.to_nat cols)
          else 1%nat in
        let m_full := (Z.to_nat rows / tm)%nat in
        let m_rem := Nat.modulo (Z.to_nat rows) tm in
        let n_full := if is_2d then (Z.to_nat cols / tn)%nat else 1%nat in
        let n_rem := if is_2d then Nat.modulo (Z.to_nat cols) tn else 0%nat in
        let emit_silu_tile (b_in : tp_builder) (rp cp : nat) (r0 c0 : tix_expr) : tp_builder :=
          let dims := Some (rp, cp) in
          let '(b1, t_x, r_x) := tpb_alloc b_in "x_bf"%string rp [cp] TileBF16 false in
          let '(b2, t_y, r_y) := tpb_alloc b1 "y_bf"%string rp [cp] TileBF16 false in
          let in_href := if is_2d then hbm_ref2 ib (buf_var ib) r0 c0 rp cp else hbm_ref1 ib (buf_var ib) r0 rp in
          let out_href := if is_2d then hbm_ref2 ob onm r0 c0 rp cp else hbm_ref1 ob onm r0 rp in
          let b3 := tpb_emits b2
            [ TsHbmLoad r_x in_href rp (if is_2d then cp else 1%nat) false;
              TsElemLut r_y r_x TileLutSilu None None false dims;
              TsHbmStore out_href r_y rp (if is_2d then cp else 1%nat) ] in
          tpb_frees b3 [t_y; t_x] in
        let emit_silu_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
          if negb is_2d then emit_silu_tile b_in rp 1%nat r0 (TixConst 0)
          else
            let b_mid :=
              if Nat.eqb n_full 1%nat then emit_silu_tile b_in rp tn r0 (TixConst 0)
              else
                let bn1 := emit_silu_tile (tpb_from (tpb_next_tid b_in)) rp tn r0
                             (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
                  (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                     (tpb_finish bn1)) in
            if Nat.eqb n_rem 0%nat then b_mid
            else emit_silu_tile b_mid rp n_rem r0 (TixConst (Z.of_nat (n_full * tn))) in
        let b1 :=
          if Nat.eqb m_full 1%nat then emit_silu_band tpb_empty tm (TixConst 0)
          else
            let bm1 := emit_silu_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
              (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                 (tpb_finish bm1)) in
        let b2 :=
          if Nat.eqb m_rem 0%nat then b1
          else emit_silu_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b2))
    | None =>
    (* Tile size: 128 x 1024 when divisible by 1024 (2x wider tiles for AdamW FP32!),
       else 128 x min(512, cols) (or 128 x 1 for 1D) *)
    let tm := Nat.min 128%nat (Z.to_nat rows) in
    let tn :=
      if is_2d then
        if Z.leb 1024 cols && Z.eqb (Z.modulo cols 1024) 0 then 1024%nat
        else Nat.min 512%nat (Z.to_nat cols)
      else 1%nat in
    let m_full := (Z.to_nat rows / tm)%nat in
    let m_rem := Nat.modulo (Z.to_nat rows) tm in
    let n_full := if is_2d then (Z.to_nat cols / tn)%nat else 1%nat in
    let n_rem := if is_2d then Nat.modulo (Z.to_nat cols) tn else 0%nat in
    let emit_ew_tile (b_in : tp_builder) (rp cp : nat) (r0 c0 : tix_expr)
        : option tp_builder :=
      let dims := Some (rp, cp) in
      (* Load all inputs and cast to FP32 if needed *)
      let fix load_ins (ins : list (nat * tile_dtype * Z)) (b : tp_builder)
          (lmap : list (nat * tile_ref)) (tids : list nat)
          : tp_builder * list (nat * tile_ref) * list nat :=
        match ins with
        | [] => (b, lmap, tids)
        | (bid, dt, _) :: rest =>
            let '(b1, tid, r_raw) := tpb_alloc b "in"%string rp [cp] dt false in
            let href :=
              if is_2d then hbm_ref2 bid (buf_var bid) r0 c0 rp cp
              else hbm_ref1 bid (buf_var bid) r0 rp in
            let b2 := tpb_emit b1 (TsHbmLoad r_raw href rp (if is_2d then cp else 1%nat) false) in
            let '(b3, r_use, tids') :=
              if tile_dtype_eqb dt TileF32 then (b2, r_raw, tid :: tids)
              else
                let '(bx, tf, rf) := tpb_alloc b2 "inf"%string rp [cp] TileF32 false in
                let bx1 := tpb_emit bx (TsElemUnaryExact rf r_raw (TileUnaryCast TileF32) false dims) in
                (bx1, rf, tf :: tid :: tids) in
            load_ins rest b3 ((bid, r_use) :: lmap) tids'
        end in
      let '(b_ld, lmap, in_tids) := load_ins sorted_ins_dt b_in [] [] in
      let dcs0 := {| dcs_b := b_ld; dcs_temp_tids := []; dcs_memo := [] |} in
      let fix emit_stores (sts : list (bound_elemwise_store * tile_dtype)) (dcs : dag_compile_state)
          : option dag_compile_state :=
        match sts with
        | [] => Some dcs
        | (st, odt) :: rest =>
            match compile_expr_trn 64%nat rp cp lmap dcs (bes_expr st) with
            | None => None
            | Some (dcs1, r_val) =>
                let ob := bes_out_buf st in
                let onm := trn_out_name ob multi_out in
                let '(dcs2, r_st) :=
                  if tile_dtype_eqb odt TileF32 then (dcs1, r_val)
                  else
                    let '(dx, rc) := dcs_alloc_temp dcs1 "oc"%string rp cp odt false in
                    (dcs_emit dx (TsElemUnaryExact rc r_val (TileUnaryCast odt) false dims), rc) in
                let href :=
                  if is_2d then hbm_ref2 ob onm r0 c0 rp cp
                  else hbm_ref1 ob onm r0 rp in
                let dcs3 := dcs_emit dcs2 (TsHbmStore href r_st rp (if is_2d then cp else 1%nat)) in
                emit_stores rest dcs3
            end
        end in
      match emit_stores stores_dt dcs0 with
      | None => None
      | Some dcs_end =>
          Some (tpb_frees (dcs_b dcs_end) (dcs_temp_tids dcs_end ++ in_tids))
      end in
    let emit_row_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : option tp_builder :=
      if negb is_2d then emit_ew_tile b_in rp 1%nat r0 (TixConst 0)
      else
        let b_mid :=
          if Nat.eqb n_full 1%nat then emit_ew_tile b_in rp tn r0 (TixConst 0)
          else
            match emit_ew_tile (tpb_from (tpb_next_tid b_in)) rp tn r0
                    (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) with
            | None => None
            | Some bn1 =>
                Some (tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
                        (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                           (tpb_finish bn1)))
            end in
        match b_mid with
        | None => None
        | Some b_after_n =>
            if Nat.eqb n_rem 0%nat then Some b_after_n
            else emit_ew_tile b_after_n rp n_rem r0 (TixConst (Z.of_nat (n_full * tn)))
        end in
    let b_after_m :=
      if Nat.eqb m_full 1%nat then emit_row_band tpb_empty tm (TixConst 0)
      else
        match emit_row_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) with
        | None => None
        | Some bm1 =>
            Some (tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
                    (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                       (tpb_finish bm1)))
        end in
    match b_after_m with
    | None => None
    | Some b_m =>
        let b_fin :=
          if Nat.eqb m_rem 0%nat then Some b_m
          else emit_row_band b_m m_rem (TixConst (Z.of_nat (m_full * tm))) in
        match b_fin with
        | None => None
        | Some bf =>
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish bf))
        end
    end
    end.

(** Trainium Mamba Selective Scan Lowerer ([TsAffineScan], Roofline V2-5:
    [di -> sg (s_blk=16) -> li (tl=512) -> ni_loc] loop order with [carry_all (dp, s_cur)],
    1x [delta]/[u] load per L-tile across all 16 states, 0 HBM RMW for [S <= 16],
    and fused SE [exp(data=delta, scale=a_sbuf)] when [fuse_exp_scale = true]). *)
Definition lower_trn_affine_scan (arch : string) (caps : tile_target_caps)
    (sched : tile_schedule_spec) (sym : string) (sc : bound_affine_scan)
    : option tile_program :=
  let d_dim := bas_d sc in
  let seq_len := bas_seq_len sc in
  let s_dim := bas_state_dim sc in
  let db := bas_delta_buf sc in
  let ub := bas_u_buf sc in
  let ab := bas_a_buf sc in
  let bb := bas_b_buf sc in
  let cb := bas_c_buf sc in
  let yb := bas_y_buf sc in
  let? in_dt := floating_to_tile_dtype caps (bas_in_fmt sc) in
  let? out_dt := floating_to_tile_dtype caps (bas_out_fmt sc) in
  let accum_y := bas_accum_y sc in
  (* Freshly allocated write-only output [NsHbmAlloc] must never be read back via [TsHbmLoad]. *)
  if negb accum_y && Nat.ltb 16%nat (Z.to_nat s_dim) then None else
  let out_nm := trn_out_name yb false in
  let esc_opt :=
    match bas_exp_scale_raw sc with
    | None => Some None
    | Some raw => option_map Some (fp32_bits_to_trn_scalar raw)
    end in
  match esc_opt with
  | None => None
  | Some exp_sc_opt =>
      let multi_s := 1 <? s_dim in
      let decls :=
        [ mk_hbm_decl_2d db (buf_var db) d_dim seq_len in_dt false false;
          mk_hbm_decl_2d ub (buf_var ub) d_dim seq_len in_dt false false;
          (if multi_s then mk_hbm_decl_2d ab (buf_var ab) d_dim s_dim in_dt false false
           else mk_hbm_decl_1d ab (buf_var ab) d_dim in_dt false false);
          (if multi_s then mk_hbm_decl_2d bb (buf_var bb) s_dim seq_len in_dt false false
           else mk_hbm_decl_1d bb (buf_var bb) seq_len in_dt false false);
          (if multi_s then mk_hbm_decl_2d cb (buf_var cb) s_dim seq_len in_dt false false
           else mk_hbm_decl_1d cb (buf_var cb) seq_len in_dt false false);
          mk_hbm_decl_2d yb out_nm d_dim seq_len out_dt true (negb accum_y) ] in
      let arg_bufs := [db; ub; ab; bb; cb; yb] in
      let wr_bufs := [yb] in
      let td := Nat.min 128%nat (Z.to_nat d_dim) in
      let d_full := (Z.to_nat d_dim / td)%nat in
      let d_rem := Nat.modulo (Z.to_nat d_dim) td in
      let s_n := Z.to_nat s_dim in
      let s_blk := Nat.min 16%nat s_n in
      let s_full := (s_n / s_blk)%nat in
      let s_rem := Nat.modulo s_n s_blk in
      let sl_n := Z.to_nat seq_len in
      let tl := Nat.min 512%nat sl_n in
      let l_full := (sl_n / tl)%nat in
      let l_rem := Nat.modulo sl_n tl in
      let emit_scan_band (b_in : tp_builder) (dp : nat) (d0 : tix_expr) : tp_builder :=
        let emit_s_group (bg_in : tp_builder) (s_cur : nat) (s_base : tix_expr) (is_first_sg : bool)
            : tp_builder :=
          let '(bg1, t_call, r_call) := tpb_alloc bg_in "carry_all"%string dp [s_cur] TileF32 true in
          let '(bg2, t_cs, r_cs) := tpb_alloc bg1 "carry_s"%string dp [1%nat] TileF32 false in
          let '(bg3, t_a1, r_a1) := tpb_alloc bg2 "a_s"%string dp [1%nat] in_dt false in
          let '(bg3a, r_a1f, a1_cast_frees) :=
            if tile_dtype_eqb in_dt TileF32 then (bg3, r_a1, [])
            else
              let '(bx, ta1f, ra1f) := tpb_alloc bg3 "a_1f"%string dp [1%nat] TileF32 false in
              (bx, ra1f, [ta1f]) in
          let emit_l_tile (bl_in : tp_builder) (lp : nat) (l0 : tix_expr) (carry_out : bool)
              : tp_builder :=
            let dims := Some (dp, lp) in
            let h_out := hbm_ref2 yb out_nm d0 l0 dp lp in
            let '(bl1, t_dl, r_dl) := tpb_alloc bl_in "dl"%string dp [lp] in_dt false in
            let '(bl2, t_u, r_u) := tpb_alloc bl1 "u_t"%string dp [lp] in_dt false in
            let bl3 := tpb_emits bl2
              [ TsHbmLoad r_dl (hbm_ref2 db (buf_var db) d0 l0 dp lp) dp lp false;
                TsHbmLoad r_u (hbm_ref2 ub (buf_var ub) d0 l0 dp lp) dp lp false ] in
            let zero_init := is_first_sg && negb accum_y in
            let '(bl4, t_acc, r_acc) := tpb_alloc bl3 "acc_y"%string dp [lp] TileF32 zero_init in
            let bl5 :=
              if zero_init then bl4
              else if tile_dtype_eqb out_dt TileF32 then
                tpb_emit bl4 (TsHbmLoad r_acc h_out dp lp false)
              else
                let '(bx, t_yp, r_yp) := tpb_alloc bl4 "yp"%string dp [lp] out_dt false in
                let bx1 := tpb_emits bx
                  [ TsHbmLoad r_yp h_out dp lp false;
                    TsElemUnaryExact r_acc r_yp (TileUnaryCast TileF32) false dims ] in
                tpb_free bx1 t_yp in
            let '(bl6, t_b1, r_b1) := tpb_alloc bl5 "b_1"%string 1%nat [lp] in_dt false in
            let '(bl7, t_c1, r_c1) := tpb_alloc bl6 "c_1"%string 1%nat [lp] in_dt false in
            let '(bl7a, r_b1f, r_c1f, bc_cast_frees) :=
              if tile_dtype_eqb in_dt TileF32 then (bl7, r_b1, r_c1, [])
              else
                let '(bx1, tb1f, rb1f) := tpb_alloc bl7 "b_1f"%string 1%nat [lp] TileF32 false in
                let '(bx2, tc1f, rc1f) := tpb_alloc bx1 "c_1f"%string 1%nat [lp] TileF32 false in
                (bx2, rb1f, rc1f, [tc1f; tb1f]) in
            let '(bl8, t_bb, r_bb) := tpb_alloc bl7a "b_bc"%string 128%nat [lp] TileF32 false in
            let '(bl9, t_cb, r_cb) := tpb_alloc bl8 "c_bc"%string 128%nat [lp] TileF32 false in
            let '(bl10, t_da, r_da) := tpb_alloc bl9 "da"%string dp [lp] TileF32 false in
            let '(bl11, t_dbu, r_dbu) := tpb_alloc bl10 "dbu"%string dp [lp] TileF32 false in
            let '(bl12, t_h, r_h) := tpb_alloc bl11 "h_st"%string dp [lp] TileF32 false in
            let '(bl13, t_hc, r_hc) := tpb_alloc bl12 "hc"%string dp [lp] TileF32 false in
            let '(bl14, dasc_opt) :=
              match exp_sc_opt with
              | None => (bl13, None)
              | Some _ =>
                  let '(bx, tdasc, rdasc) := tpb_alloc bl13 "da_sc"%string dp [lp] TileF32 false in
                  (bx, Some (tdasc, rdasc))
              end in
            let r_bb_use := if Nat.eqb dp 128%nat then r_bb else tile_slice2 r_bb (TixConst 0) dp (TixConst 0) lp in
            let r_cb_use := if Nat.eqb dp 128%nat then r_cb else tile_slice2 r_cb (TixConst 0) dp (TixConst 0) lp in
            let emit_state_stmts (s_expr ni_expr : tix_expr) : list tile_stmt :=
              let a_ref :=
                if multi_s then hbm_ref2 ab (buf_var ab) d0 s_expr dp 1%nat
                else hbm_ref1 ab (buf_var ab) d0 dp in
              let b_ref :=
                if multi_s then hbm_ref2 bb (buf_var bb) s_expr l0 1%nat lp
                else hbm_ref1 bb (buf_var bb) l0 lp in
              let c_ref :=
                if multi_s then hbm_ref2 cb (buf_var cb) s_expr l0 1%nat lp
                else hbm_ref1 cb (buf_var cb) l0 lp in
              let da_stmts :=
                match exp_sc_opt, dasc_opt with
                | None, _ =>
                    (* T5(b) in-place SBUF-scale fusion folds this pair into
                       [TsElemLut r_da r_dl TileLutExp (Some (TscRef r_a1f))] iff
                       [tss_fuse_exp_scale sched = true]; [r_a1f] is always FP32. *)
                    [ TsElemScalar r_da r_dl TileBinMul (TscRef r_a1f) None false dims;
                      TsElemLut r_da r_da TileLutExp None None false dims ]
                | Some sc_v, Some (_, r_dasc) =>
                    (* Emit dead temp [da_sc] so T5b fuses [scale=sc_v] iff [fuse_exp_scale = true]. *)
                    [ TsElemScalar r_da r_dl TileBinMul (TscRef r_a1f) None false dims;
                      TsElemScalar r_dasc r_da TileBinMul sc_v None false dims;
                      TsElemLut r_da r_dasc TileLutExp None None false dims ]
                | Some _, None => []
                end in
              let bc_cast_stmts :=
                if tile_dtype_eqb in_dt TileF32 then []
                else
                  [ TsElemUnaryExact r_a1f r_a1 (TileUnaryCast TileF32) false (Some (dp, 1%nat));
                    TsElemUnaryExact r_b1f r_b1 (TileUnaryCast TileF32) false (Some (1%nat, lp));
                    TsElemUnaryExact r_c1f r_c1 (TileUnaryCast TileF32) false (Some (1%nat, lp)) ] in
              let carry_in_stmts :=
                if Nat.eqb s_cur 1%nat then []
                else
                  [ TsElemUnaryExact r_cs
                      (tile_slice2 r_call (TixConst 0) dp ni_expr 1%nat)
                      TileUnaryCopy false (Some (dp, 1%nat)) ] in
              let r_init_use := if Nat.eqb s_cur 1%nat then r_call else r_cs in
              let carry_out_stmts :=
                if carry_out then
                  let h_last := tile_slice2 r_h (TixConst 0) dp (TixConst (Z.of_nat (lp - 1))) 1%nat in
                  if Nat.eqb s_cur 1%nat then
                    [ TsElemUnaryExact r_call h_last TileUnaryCopy false (Some (dp, 1%nat)) ]
                  else
                    [ TsElemUnaryExact (tile_slice2 r_call (TixConst 0) dp ni_expr 1%nat)
                        h_last TileUnaryCopy false (Some (dp, s_cur)) ]
                else [] in
              [ TsHbmLoad r_a1 a_ref dp 1%nat false;
                TsHbmLoad r_b1 b_ref 1%nat lp false;
                TsHbmLoad r_c1 c_ref 1%nat lp false ] ++
              bc_cast_stmts ++
              [ TsBroadcastRow r_bb r_b1f 128%nat lp TileF32;
                TsBroadcastRow r_cb r_c1f 128%nat lp TileF32 ] ++
              da_stmts ++
              [ TsElemBinary r_dbu r_dl r_bb_use TileBinMul dims;
                TsElemBinary r_dbu r_dbu r_u TileBinMul dims ] ++
              carry_in_stmts ++
              [ TsAffineScan r_h r_da r_dbu r_init_use TileBinMul TileBinAdd dp lp ] ++
              carry_out_stmts ++
              [ TsElemBinary r_hc r_h r_cb_use TileBinMul dims;
                TsElemBinary r_acc r_acc r_hc TileBinAdd dims ] in
            let bl15 :=
              if Nat.eqb s_cur 1%nat then
                tpb_emits bl14 (emit_state_stmts s_base (TixConst 0))
              else
                tpb_emit bl14
                  (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat s_cur)) (TixConst 1) TlkSequential
                     (emit_state_stmts (tix_simplify (TixAdd s_base (TixVar "ni"%string))) (TixVar "ni"%string))) in
            let dasc_frees := match dasc_opt with Some (td, _) => [td] | None => [] end in
            let bl16 := tpb_frees bl15 (dasc_frees ++ [t_hc; t_h; t_dbu; t_da; t_cb; t_bb] ++ bc_cast_frees ++ [t_c1; t_b1]) in
            let '(bl17, r_st, t_yo_l) :=
              if tile_dtype_eqb out_dt TileF32 then (bl16, r_acc, [])
              else
                let '(bx, to, ro) := tpb_alloc bl16 "y_o"%string dp [lp] out_dt false in
                let bx1 := tpb_emit bx (TsElemUnaryExact ro r_acc (TileUnaryCast out_dt) false dims) in
                (bx1, ro, [to]) in
            let bl18 := tpb_emit bl17 (TsHbmStore h_out r_st dp lp) in
            tpb_frees bl18 (t_yo_l ++ [t_acc; t_u; t_dl]) in
          let bg4 :=
            if Nat.eqb l_full 1%nat then
              emit_l_tile bg3a tl (TixConst 0) (negb (Nat.eqb l_rem 0%nat))
            else
              let bl := emit_l_tile (tpb_from (tpb_next_tid bg3a)) tl
                          (TixMul (TixVar "li"%string) (TixConst (Z.of_nat tl))) true in
              tpb_emit {| tpb_next_tid := tpb_next_tid bl; tpb_stmts_rev := tpb_stmts_rev bg3a |}
                (TsFor "li"%string (TixConst 0) (TixConst (Z.of_nat l_full)) (TixConst 1) TlkSequential
                   (tpb_finish bl)) in
          let bg5 :=
            if Nat.eqb l_rem 0%nat then bg4
            else emit_l_tile bg4 l_rem (TixConst (Z.of_nat (l_full * tl))) false in
          tpb_frees bg5 (a1_cast_frees ++ [t_a1; t_cs; t_call]) in
        (* Peel sg=0 with is_first_sg=true (0 HBM read!), then remaining s_groups + s_rem *)
        let b_s0 := emit_s_group b_in s_blk (TixConst 0) true in
        let b_s1 :=
          if Nat.leb s_full 1%nat then b_s0
          else
            let bs := emit_s_group (tpb_from (tpb_next_tid b_s0)) s_blk
                        (TixMul (TixAdd (TixVar "sg"%string) (TixConst 1)) (TixConst (Z.of_nat s_blk))) false in
            tpb_emit {| tpb_next_tid := tpb_next_tid bs; tpb_stmts_rev := tpb_stmts_rev b_s0 |}
              (TsFor "sg"%string (TixConst 0) (TixConst (Z.of_nat (s_full - 1))) (TixConst 1) TlkSequential
                 (tpb_finish bs)) in
        if Nat.eqb s_rem 0%nat then b_s1
        else emit_s_group b_s1 s_rem (TixConst (Z.of_nat (s_full * s_blk))) false in
      let b1 :=
        if Nat.eqb d_full 1%nat then emit_scan_band tpb_empty td (TixConst 0)
        else
          let bm1 := emit_scan_band tpb_empty td (TixMul (TixVar "di"%string) (TixConst (Z.of_nat td))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
            (TsFor "di"%string (TixConst 0) (TixConst (Z.of_nat d_full)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
      let b2 :=
        if Nat.eqb d_rem 0%nat then b1
        else emit_scan_band b1 d_rem (TixConst (Z.of_nat (d_full * td))) in
      Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs [] 1 (tpb_finish b2))
  end.

(** ** 4. Trainium Multi-Stage Fused Pipeline Lowerers (All 7 Families) *)

Definition contraction_is_plain_gemmb (c : bound_contraction) : bool :=
  match bc_scale_raw c, bc_bias_buf c, bc_add_buf c, bc_epilogue c with
  | None, None, None, EpiNone => negb (bc_causal c)
  | _, _, _, _ => false
  end.

(** Helper: recognize a 2-input elementwise addition [out = a + b] stage. *)
Definition match_ew_binary_add_stage (ew : bound_elementwise_dag)
    : option (Z * Z * nat * nat * nat * floating_format * floating_format * floating_format) :=
  if bew_is_rope ew || negb (bew_is_2d ew) then None else
  match bew_stores ew with
  | [st] =>
      if negb (Z.eqb (bes_col_offset st) 0) then None else
      match bes_expr st with
      | SEBinary BinAdd x y =>
          match strip_ext_f32 x, strip_ext_f32 y with
          | SELoad b1 f1 _, SELoad b2 f2 _ =>
              Some (bew_rows ew, bew_cols ew, b1, b2, bes_out_buf st, f1, f2, bes_out_fmt st)
          | _, _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** Helper: recognize a SwiGLU [out = silu(gate) * up] elementwise stage. *)
Definition match_ew_silu_mul_stage (ew : bound_elementwise_dag)
    : option (Z * Z * nat * nat * floating_format * floating_format * nat * floating_format) :=
  if bew_is_rope ew || negb (bew_is_2d ew) then None else
  match bew_stores ew with
  | [st] =>
      if negb (Z.eqb (bes_col_offset st) 0) then None else
      let check_pair (a b : bound_scalar_expr)
          : option (nat * nat * floating_format * floating_format) :=
        match match_silu_expr a, strip_ext_f32 b with
        | Some g, SELoad ub ufmt _ =>
            match strip_ext_f32 g with
            | SELoad gb gfmt _ => Some (gb, ub, gfmt, ufmt)
            | _ => None
            end
        | _, _ => None
        end in
      let pair_opt :=
        match bes_expr st with
        | SEBinary BinMul a b =>
            match check_pair a b with
            | Some p => Some p
            | None => check_pair b a
            end
        | _ => None
        end in
      match pair_opt with
      | Some (gb, ub, gfmt, ufmt) =>
          Some (bew_rows ew, bew_cols ew, gb, ub, gfmt, ufmt, bes_out_buf st, bes_out_fmt st)
      | None => None
      end
  | _ => None
  end.

(** Family 1 & 2: [[rmsnorm, gemm]] and [[add, rmsnorm, gemm]]. *)
Definition lower_trn_fused_rmsnorm_matmul
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (add_opt : option (nat * nat * nat * floating_format * floating_format))
    (rr : bound_row_reduce) (mm : bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm in
  let n := bc_n mm in
  let k := bc_k mm in
  let k_n := Z.to_nat k in
  match brr_kind rr with
  | RrkRmsNorm eps_raw None w_opt =>
      if negb (Z.eqb (brr_rows rr) m && Z.eqb (brr_cols rr) k &&
               Nat.eqb (brr_out_buf rr) (bc_lhs_buf mm) &&
               floating_format_eqb (brr_out_fmt rr) (bc_lhs_fmt mm) &&
               floating_format_eqb (bc_lhs_fmt mm) (bc_rhs_fmt mm) &&
               contraction_is_plain_gemmb mm &&
               Z.eqb (bc_batch mm) 1 && Z.eqb (bc_n_q_heads mm) 1 &&
               Z.eqb (bc_n_kv_heads mm) 1 &&
               negb (bc_lhs_transposed mm) && negb (bc_rhs_transposed mm))
      then None else
      match fp32_bits_to_trn_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_k_sc := TscRatio 1 k in
          let? in_dt := floating_to_tile_dtype caps (bc_rhs_fmt mm) in
          if negb (tile_dtype_is_trn_contractionb in_dt) then None else
          let? out_dt := floating_to_tile_dtype caps (bc_out_fmt mm) in
          let wb_mat := bc_rhs_buf mm in
          let ob := bc_out_buf mm in
          let out_nm := trn_out_name ob false in
          let w_rms_dt_chk := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          match w_rms_dt_chk with
          | None => None
          | Some w_rms_dt_opt =>
          let? in_dts :=
            match add_opt with
            | Some (ab, bb, _, af, bf) =>
                let? _ := floating_to_tile_dtype caps (brr_in_fmt rr) in
                let? adt := floating_to_tile_dtype caps af in
                let? bdt := floating_to_tile_dtype caps bf in
                Some (inl (ab, bb, adt, bdt))
            | None =>
                let? xdt := floating_to_tile_dtype caps (brr_in_fmt rr) in
                Some (inr (brr_in_buf rr, xdt))
            end in
          let in_decls :=
            match in_dts with
            | inl (ab, bb, adt, bdt) =>
                [mk_hbm_decl_2d ab (buf_var ab) m k adt false false;
                 mk_hbm_decl_2d bb (buf_var bb) m k bdt false false]
            | inr (xb, xdt) =>
                [mk_hbm_decl_2d xb (buf_var xb) m k xdt false false]
            end in
          let w_rms_decls :=
            match w_rms_dt_opt with
            | Some (wb, wdt) => [mk_hbm_decl_1d wb (buf_var wb) k wdt false false]
            | None => []
            end in
          let decls :=
            in_decls ++ w_rms_decls ++
            [mk_hbm_decl_2d wb_mat (buf_var wb_mat) k n in_dt false false;
             mk_hbm_decl_2d ob out_nm m n out_dt true true] in
          let arg_bufs := map thd_buf_id decls in
          let wr_bufs := [ob] in
          let k_tiles := (k_n / 128)%nat in
          let in_all_bf16 :=
            match in_dts with
            | inl (_, _, adt, bdt) => tile_dtype_eqb adt TileBF16 && tile_dtype_eqb bdt TileBF16
            | inr (_, xdt) => tile_dtype_eqb xdt TileBF16
            end in
          let w_rms_bf16 :=
            match w_rms_dt_opt with
            | None => true
            | Some (_, wdt) => tile_dtype_eqb wdt TileBF16
            end in
          let fast_mb_cnt :=
            if Nat.leb 8%nat (tss_psum_banks sched) &&
               Z.eqb (Z.modulo m 256) 0 && Z.eqb (Z.modulo n 2048) 0
            then 2%nat else 1%nat in
          let fast_nb_cnt :=
            if Nat.leb 8%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 2048) 0 then 4%nat
            else if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 1024) 0 then 2%nat
            else 1%nat in
          let fast_bf16_rms_mm :=
            tile_dtype_eqb in_dt TileBF16 && tile_dtype_eqb out_dt TileBF16 &&
            in_all_bf16 && w_rms_bf16 &&
            Z.eqb (Z.modulo m 128) 0 && Z.eqb (Z.modulo k 128) 0 && Z.eqb (Z.modulo n 512) 0 &&
            Nat.leb 1%nat k_tiles &&
            Z.leb (Z.of_nat k_tiles * n * 2 + k * 2 + Z.of_nat k_tiles * Z.of_nat fast_mb_cnt * 128 * 2) 131072 in
          if fast_bf16_rms_mm then
            (* Roofline pure-BF16 Add+RMSNorm+Matmul: hoists w_rms_bc (BF16) and w_mat_s (128, k_tiles*N)
               ONCE before M-loop, pre-transposes normalized X into xts (128, k_tiles*mb_cnt*128) before
               PSUM allocation, and runs mb_cnt x nb_cnt (up to 2x4 = 8 banks!) with dual-engine drain! *)
            let n_n := Z.to_nat n in
            let '(bf1, w_rms_bc_opt, w_rms_frees) :=
              match w_rms_dt_opt with
              | None => (tpb_empty, None, [])
              | Some (wb, _) =>
                  let '(ba, t_w1, r_w1) := tpb_alloc tpb_empty "wr1"%string 1%nat [k_n] TileBF16 false in
                  let '(ba1, t_wb, r_wb) := tpb_alloc ba "wrbc"%string 128%nat [k_n] TileBF16 false in
                  let ba2 := tpb_emits ba1
                    [ TsHbmLoad r_w1 (hbm_ref1 wb (buf_var wb) (TixConst 0) k_n) 1%nat k_n false;
                      TsBroadcastRow r_wb r_w1 128%nat k_n TileBF16 ] in
                  let ba3 := tpb_free ba2 t_w1 in
                  (ba3, Some r_wb, [t_wb])
              end in
            let '(bf2, t_wm, r_wm) := tpb_alloc bf1 "w_mat_s"%string 128%nat [(k_tiles * n_n)%nat] TileBF16 false in
            let bf3 :=
              if Nat.eqb k_tiles 1%nat then
                tpb_emit bf2 (TsHbmLoad r_wm (hbm_ref2 wb_mat (buf_var wb_mat) (TixConst 0) (TixConst 0) 128%nat n_n) 128%nat n_n false)
              else
                let kh_k := TixMul (TixVar "kh"%string) (TixConst 128) in
                let kh_c := TixMul (TixVar "kh"%string) (TixConst n) in
                tpb_emit bf2
                  (TsFor "kh"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
                     [ TsHbmLoad (tile_slice2 r_wm (TixConst 0) 128%nat kh_c n_n)
                         (hbm_ref2 wb_mat (buf_var wb_mat) kh_k (TixConst 0) 128%nat n_n) 128%nat n_n false ]) in
            let m_groups := (Z.to_nat m / (fast_mb_cnt * 128))%nat in
            let n_groups := (n_n / (fast_nb_cnt * 512))%nat in
            let xts_stride := (fast_mb_cnt * 128)%nat in
            let emit_fast_mg (bm_in : tp_builder) (m_base : tix_expr) : tp_builder :=
              let dims_k := Some (128%nat, k_n) in
              let dims_1 := Some (128%nat, 1%nat) in
              let '(ba0, t_xts, r_xts) := tpb_alloc bm_in "xts"%string 128%nat [(k_tiles * xts_stride)%nat] TileBF16 false in
              let '(ba1, t_abf, r_abf) := tpb_alloc ba0 "a_bf"%string 128%nat [k_n] TileBF16 false in
              let '(ba2, t_bbf, r_bbf) := tpb_alloc ba1 "b_bf"%string 128%nat [k_n] TileBF16 false in
              let '(ba3, t_sss, r_sss) := tpb_alloc ba2 "s_ss"%string 128%nat [1%nat] TileF32 false in
              let '(ba4, t_sinv, r_sinv) := tpb_alloc ba3 "s_inv"%string 128%nat [1%nat] TileF32 false in
              let emit_norm_tr (b_cur : tp_builder) (mb_idx : nat) : tp_builder :=
                let r0_mb := tix_simplify (TixAdd m_base (TixConst (Z.of_nat (mb_idx * 128)))) in
                let load_stmts :=
                  match add_opt with
                  | Some (ab, bb, _, _, _) =>
                      [ TsHbmLoad r_abf (hbm_ref2 ab (buf_var ab) r0_mb (TixConst 0) 128%nat k_n) 128%nat k_n false;
                        TsHbmLoad r_bbf (hbm_ref2 bb (buf_var bb) r0_mb (TixConst 0) 128%nat k_n) 128%nat k_n false;
                        TsElemBinary r_abf r_abf r_bbf TileBinAdd dims_k ]
                  | None =>
                      let xb := brr_in_buf rr in
                      [ TsHbmLoad r_abf (hbm_ref2 xb (buf_var xb) r0_mb (TixConst 0) 128%nat k_n) 128%nat k_n false ]
                  end in
                let norm_stmts :=
                  [ TsActReduce r_bbf r_abf TactSquare None TileRedAdd r_sss 128%nat k_n;
                    TsElemScalar r_sss r_sss TileBinMul inv_k_sc (Some (TileBinAdd, eps_sc)) false dims_1;
                    TsElemLut r_sinv r_sss TileLutRsqrt None None false dims_1;
                    TsElemScalar r_abf r_abf TileBinMul (TscRef r_sinv) None false dims_k ] ++
                  (match w_rms_bc_opt with
                   | None => []
                   | Some r_wb => [TsElemBinary r_abf r_abf r_wb TileBinMul dims_k]
                   end) in
                let b_n := tpb_emits b_cur (load_stmts ++ norm_stmts) in
                let tr_at (ki_e : tix_expr) : list tile_stmt :=
                  let src_c := tix_simplify (TixMul ki_e (TixConst 128)) in
                  let dst_c := tix_simplify (TixAdd (TixMul ki_e (TixConst (Z.of_nat xts_stride)))
                                                    (TixConst (Z.of_nat (mb_idx * 128)))) in
                  let src_sl :=
                    if Nat.eqb k_tiles 1%nat then r_abf
                    else tile_slice2 r_abf (TixConst 0) 128%nat src_c 128%nat in
                  let dst_sl :=
                    if Nat.eqb (k_tiles * xts_stride) 128%nat then r_xts
                    else tile_slice2 r_xts (TixConst 0) 128%nat dst_c 128%nat in
                  [ TsTranspose 7 "tp_xts"%string dst_sl src_sl 128%nat 128%nat TileBF16 false ] in
                if Nat.eqb k_tiles 1%nat then
                  tpb_emits b_n (tr_at (TixConst 0))
                else
                  tpb_emit b_n
                    (TsFor "kt"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
                       (tr_at (TixVar "kt"%string))) in
              let ba6 := emit_norm_tr ba4 0%nat in
              let ba7 := if Nat.eqb fast_mb_cnt 2%nat then emit_norm_tr ba6 1%nat else ba6 in
              let ba8 := tpb_frees ba7 [t_sinv; t_sss; t_bbf; t_abf] in
              (* Now run mb_cnt x nb_cnt matmul with ZERO transposes inside! *)
              let emit_fast_ng (bn_in : tp_builder) (n_base : tix_expr) : tp_builder :=
                let total_banks := (fast_mb_cnt * fast_nb_cnt)%nat in
                let fix alloc_accs (idx rem : nat) (b : tp_builder)
                    : tp_builder * list (nat * nat * Z * tile_ref) :=
                  match rem with
                  | O => (b, [])
                  | S r' =>
                      let mb_i := (idx / fast_nb_cnt)%nat in
                      let nb_i := Nat.modulo idx fast_nb_cnt in
                      let bk := Z.of_nat idx in
                      let '(b', ar) := tpb_alloc_accum b bk (String.append "psum_" (nat_to_string idx)) 128%nat 512%nat in
                      let '(b_end, rest) := alloc_accs (S idx) r' b' in
                      (b_end, (mb_i, nb_i, bk, ar) :: rest)
                  end in
                let '(bn1, accs) := alloc_accs 0%nat total_banks bn_in in
                let k_mm_stmts (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                  map (fun '(mb_i, nb_i, bk, ar) =>
                    let lhs_c := tix_simplify (TixAdd (TixMul ki_e (TixConst (Z.of_nat xts_stride)))
                                                      (TixConst (Z.of_nat (mb_i * 128)))) in
                    let rhs_c := tix_simplify (TixAdd (TixMul ki_e (TixConst n))
                                                      (TixAdd n_base (TixConst (Z.of_nat (nb_i * 512))))) in
                    let lhs_r :=
                      if Nat.eqb (k_tiles * xts_stride) 128%nat then r_xts
                      else tile_slice2 r_xts (TixConst 0) 128%nat lhs_c 128%nat in
                    let rhs_r :=
                      if Nat.eqb (k_tiles * n_n) 512%nat then r_wm
                      else tile_slice2 r_wm (TixConst 0) 128%nat rhs_c 512%nat in
                    TsContraction bk ar lhs_r rhs_r 128%nat 128%nat 512%nat TileBF16 am false) accs in
                let bn2 :=
                  if Nat.eqb k_tiles 1%nat then tpb_emits bn1 (k_mm_stmts (TixConst 0) TamOverwrite)
                  else
                    tpb_emit bn1
                      (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
                         (k_mm_stmts (TixVar "ki"%string) (TamOnLoopIv "ki"%string))) in
                let row_w := (fast_nb_cnt * 512)%nat in
                let '(bn3, t_o0, r_o0) := tpb_alloc bn2 "o_r0"%string 128%nat [row_w] TileBF16 false in
                let '(bn4, o1_opt) :=
                  if Nat.eqb fast_mb_cnt 2%nat then
                    let '(bx, t1, r1) := tpb_alloc bn3 "o_r1"%string 128%nat [row_w] TileBF16 false in
                    (bx, Some (t1, r1))
                  else (bn3, None) in
                let drain_stmts :=
                  map (fun '(mb_i, nb_i, bk, ar) =>
                    let dst_row :=
                      match mb_i, o1_opt with
                      | S _, Some (_, r1) => r1
                      | _, _ => r_o0
                      end in
                    let dst_sl :=
                      if Nat.eqb fast_nb_cnt 1%nat then dst_row
                      else tile_slice2 dst_row (TixConst 0) 128%nat (TixConst (Z.of_nat (nb_i * 512))) 512%nat in
                    TsAccumDrain dst_sl bk (tile_buf_ref_name (tr_id ar)) 128%nat 512%nat None false) accs in
                let store_stmts :=
                  [ TsHbmStore (hbm_ref2 ob out_nm m_base n_base 128%nat row_w) r_o0 128%nat row_w ] ++
                  (match o1_opt with
                   | Some (_, r1) =>
                       [ TsHbmStore (hbm_ref2 ob out_nm (tix_simplify (TixAdd m_base (TixConst 128)))
                                              n_base 128%nat row_w) r1 128%nat row_w ]
                   | None => []
                   end) in
                let bn5 := tpb_emits bn4 (drain_stmts ++ store_stmts) in
                let o_frees := match o1_opt with Some (t1, _) => [t1; t_o0] | None => [t_o0] end in
                tpb_frees bn5 o_frees in
              let ba9 :=
                if Nat.eqb n_groups 1%nat then emit_fast_ng ba8 (TixConst 0)
                else
                  let bn1 := emit_fast_ng (tpb_from (tpb_next_tid ba8))
                               (TixMul (TixVar "ng"%string) (TixConst (Z.of_nat (fast_nb_cnt * 512)))) in
                  tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba8 |}
                    (TsFor "ng"%string (TixConst 0) (TixConst (Z.of_nat n_groups)) (TixConst 1) TlkParallel
                       (tpb_finish bn1)) in
              tpb_free ba9 t_xts in
            let bf4 :=
              if Nat.eqb m_groups 1%nat then emit_fast_mg bf3 (TixConst 0)
              else
                let bm1 := emit_fast_mg (tpb_from (tpb_next_tid bf3))
                             (TixMul (TixVar "mg"%string) (TixConst (Z.of_nat (fast_mb_cnt * 128)))) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bf3 |}
                  (TsFor "mg"%string (TixConst 0) (TixConst (Z.of_nat m_groups)) (TixConst 1) TlkParallel
                     (tpb_finish bm1)) in
            let bf5 := tpb_frees bf4 (t_wm :: w_rms_frees) in
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish bf5))
          else
          let tm := Nat.min 128%nat (Z.to_nat m) in
          let tn := Nat.min 512%nat (Z.to_nat n) in
          let tk := Nat.min 128%nat k_n in
          let m_full := (Z.to_nat m / tm)%nat in
          let m_rem := Nat.modulo (Z.to_nat m) tm in
          let n_full := (Z.to_nat n / tn)%nat in
          let n_rem := Nat.modulo (Z.to_nat n) tn in
          let k_full := (k_n / tk)%nat in
          let k_rem := Nat.modulo k_n tk in
          (* Hoist w_rms before M-loop *)
          let '(b1, w_bc_opt, w_frees) :=
            match w_rms_dt_opt with
            | None => (tpb_empty, None, [])
            | Some (wb, wdt) =>
                let '(ba, t_w1, r_w1) := tpb_alloc tpb_empty "wr1"%string 1%nat [k_n] wdt false in
                let ba1 := tpb_emit ba (TsHbmLoad r_w1 (hbm_ref1 wb (buf_var wb) (TixConst 0) k_n) 1%nat k_n false) in
                let '(ba2, r_w1f, t_wf_l) :=
                  if tile_dtype_eqb wdt TileF32 then (ba1, r_w1, [t_w1])
                  else
                    let '(bc, twf, rwf) := tpb_alloc ba1 "wr1f"%string 1%nat [k_n] TileF32 false in
                    let bc1 := tpb_emit bc (TsElemUnaryExact rwf r_w1 (TileUnaryCast TileF32) false (Some (1%nat, k_n))) in
                    (bc1, rwf, [twf; t_w1]) in
                let '(ba3, t_wb, r_wb) := tpb_alloc ba2 "wrbc"%string 128%nat [k_n] TileF32 false in
                let ba4 := tpb_emit ba3 (TsBroadcastRow r_wb r_w1f 128%nat k_n TileF32) in
                (ba4, Some r_wb, t_wb :: t_wf_l)
            end in
          let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
            let dims_k := Some (rp, k_n) in
            let dims_1 := Some (rp, 1%nat) in
            (* Step 1: Load X (+ optional B) and compute RMSNorm into r_norm_f (rp x k_n, FP32) *)
            let '(ba, r_val, tids_in) :=
              match in_dts with
              | inl (ab, bb, adt, bdt) =>
                  let '(b_a, ta, ra) := tpb_alloc b_in "xa"%string rp [k_n] adt false in
                  let '(b_b, tb, rb) := tpb_alloc b_a "xb"%string rp [k_n] bdt false in
                  let b_l := tpb_emits b_b
                    [ TsHbmLoad ra (hbm_ref2 ab (buf_var ab) r0 (TixConst 0) rp k_n) rp k_n false;
                      TsHbmLoad rb (hbm_ref2 bb (buf_var bb) r0 (TixConst 0) rp k_n) rp k_n false ] in
                  let '(b_af, raf, taf_l) :=
                    if tile_dtype_eqb adt TileF32 then (b_l, ra, [])
                    else
                      let '(bx, t, r) := tpb_alloc b_l "xaf"%string rp [k_n] TileF32 false in
                      (tpb_emit bx (TsElemUnaryExact r ra (TileUnaryCast TileF32) false dims_k), r, [t]) in
                  let '(b_bf, rbf, tbf_l) :=
                    if tile_dtype_eqb bdt TileF32 then (b_af, rb, [])
                    else
                      let '(bx, t, r) := tpb_alloc b_af "xbf"%string rp [k_n] TileF32 false in
                      (tpb_emit bx (TsElemUnaryExact r rb (TileUnaryCast TileF32) false dims_k), r, [t]) in
                  let '(b_s, ts, rs) := tpb_alloc b_bf "xsum"%string rp [k_n] TileF32 false in
                  let b_s1 := tpb_emit b_s (TsElemBinary rs raf rbf TileBinAdd dims_k) in
                  (b_s1, rs, ts :: tbf_l ++ taf_l ++ [tb; ta])
              | inr (xb, xdt) =>
                  let '(b_x, tx, rx) := tpb_alloc b_in "xx"%string rp [k_n] xdt false in
                  let b_l := tpb_emit b_x (TsHbmLoad rx (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp k_n) rp k_n false) in
                  if tile_dtype_eqb xdt TileF32 then (b_l, rx, [tx])
                  else
                    let '(bx, t, r) := tpb_alloc b_l "xxf"%string rp [k_n] TileF32 false in
                    (tpb_emit bx (TsElemUnaryExact r rx (TileUnaryCast TileF32) false dims_k), r, [t; tx])
              end in
            let '(ba1, t_sq, r_sq) := tpb_alloc ba "rsq"%string rp [k_n] TileF32 false in
            let '(ba2, t_ss, r_ss) := tpb_alloc ba1 "rss"%string rp [1%nat] TileF32 false in
            let '(ba3, t_nr, r_nr) := tpb_alloc ba2 "rnrm"%string rp [k_n] TileF32 false in
            let ba4 := tpb_emits ba3
              [ TsElemUnaryExact r_sq r_val TileUnarySquare false dims_k;
                TsRowReduce r_ss r_sq TileRedAdd 1%nat rp k_n;
                TsElemScalar r_ss r_ss TileBinMul inv_k_sc (Some (TileBinAdd, eps_sc)) false dims_1;
                TsElemLut r_ss r_ss TileLutRsqrt None None false dims_1;
                TsElemScalar r_nr r_val TileBinMul (TscRef r_ss) None false dims_k ] in
            let ba5 :=
              match w_bc_opt with
              | None => ba4
              | Some r_wb =>
                  let r_w_use := if Nat.eqb rp 128%nat then r_wb else tile_slice2 r_wb (TixConst 0) rp (TixConst 0) k_n in
                  tpb_emit ba4 (TsElemBinary r_nr r_nr r_w_use TileBinMul dims_k)
              end in
            (* Free input/rmsnorm scratch right away before Matmul! *)
            let ba6 := tpb_frees ba5 (t_ss :: t_sq :: tids_in) in
            (* Step 2: Matmul r_nr (rp x k_n, FP32) @ W_mat (k_n x n, in_dt) *)
            let emit_n_col (bn_in : tp_builder) (cp : nat) (c0 : tix_expr) : tp_builder :=
              let '(bn1, acc_r) := tpb_alloc_accum bn_in 0 "acc_rm"%string rp cp in
              let acc_nm := tile_buf_ref_name (tr_id acc_r) in
              let '(bn2, t_ac, r_ac) := tpb_alloc bn1 "a_ch"%string rp [tk] in_dt false in
              let '(bn3, t_at, r_at) := tpb_alloc bn2 "a_tr"%string tk [rp] in_dt false in
              let '(bn4, t_bt, r_bt) := tpb_alloc bn3 "b_ch"%string tk [cp] in_dt false in
              let cast_uop := if tile_dtype_eqb in_dt TileF32 then TileUnaryCopy else TileUnaryCast in_dt in
              let k_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                [ TsElemUnaryExact r_ac (tile_slice2 r_nr (TixConst 0) rp k0 tk) cast_uop false (Some (rp, tk));
                  TsTranspose 7 "tp_rm"%string r_at r_ac rp tk in_dt false;
                  TsHbmLoad r_bt (hbm_ref2 wb_mat (buf_var wb_mat) k0 c0 tk cp) tk cp false;
                  TsContraction 0 acc_r r_at r_bt rp tk cp in_dt am false ] in
              let bn5 :=
                if Nat.eqb k_full 1%nat then tpb_emits bn4 (k_step (TixConst 0) TamOverwrite)
                else
                  tpb_emit bn4
                    (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
                       (k_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
              let bn6 := tpb_frees bn5 [t_bt; t_at; t_ac] in
              let bn7 :=
                if Nat.eqb k_rem 0%nat then bn6
                else
                  let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
                  let '(bx1, t1, r1) := tpb_alloc bn6 "a_ck"%string rp [k_rem] in_dt false in
                  let '(bx2, t2, r2) := tpb_alloc bx1 "a_tk"%string k_rem [rp] in_dt false in
                  let '(bx3, t3, r3) := tpb_alloc bx2 "b_ck"%string k_rem [cp] in_dt false in
                  let bx4 := tpb_emits bx3
                    [ TsElemUnaryExact r1 (tile_slice2 r_nr (TixConst 0) rp k_t0 k_rem) cast_uop false (Some (rp, k_rem));
                      TsTranspose 7 "tp_rk"%string r2 r1 rp k_rem in_dt false;
                      TsHbmLoad r3 (hbm_ref2 wb_mat (buf_var wb_mat) k_t0 c0 k_rem cp) k_rem cp false;
                      TsContraction 0 acc_r r2 r3 rp k_rem cp in_dt TamAccum false ] in
                  tpb_frees bx4 [t3; t2; t1] in
              let '(bn8, t_co, r_co) := tpb_alloc bn7 "c_rm"%string rp [cp] out_dt false in
              let bn9 := tpb_emits bn8
                [ TsAccumDrain r_co 0 acc_nm rp cp None false;
                  TsHbmStore (hbm_ref2 ob out_nm r0 c0 rp cp) r_co rp cp ] in
              tpb_free bn9 t_co in
            let ba7 :=
              if Nat.eqb n_full 1%nat then emit_n_col ba6 tn (TixConst 0)
              else
                let bn1 := emit_n_col (tpb_from (tpb_next_tid ba6)) tn
                             (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba6 |}
                  (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                     (tpb_finish bn1)) in
            let ba8 :=
              if Nat.eqb n_rem 0%nat then ba7
              else emit_n_col ba7 n_rem (TixConst (Z.of_nat (n_full * tn))) in
            tpb_free ba8 t_nr in
          let b2 :=
            if Nat.eqb m_full 1%nat then emit_band b1 tm (TixConst 0)
            else
              let bm1 := emit_band (tpb_from (tpb_next_tid b1)) tm
                           (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b1 |}
                (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          let b3 :=
            if Nat.eqb m_rem 0%nat then b2
            else emit_band b2 m_rem (TixConst (Z.of_nat (m_full * tm))) in
          let b4 := tpb_frees b3 w_frees in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b4))
          end
      end
  | _ => None
  end.

(** Family 3: [[gemm, add, rmsnorm]] ([fused_matmul_add_rmsnorm]).
    Drains GEMM PSUM blocks directly into column slices of [row_buf (rp x N)],
    adds [res (rp x N)], and runs full-row RMSNorm in SBUF! *)
Definition lower_trn_fused_matmul_add_rmsnorm
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (mm : bound_contraction) (res_b : nat) (res_fmt : floating_format)
    (rr : bound_row_reduce) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm in
  let n := bc_n mm in
  let k := bc_k mm in
  let n_n := Z.to_nat n in
  match brr_kind rr with
  | RrkRmsNorm eps_raw None w_opt =>
      if negb (Z.eqb (brr_rows rr) m && Z.eqb (brr_cols rr) n &&
               contraction_is_plain_gemmb mm &&
               Z.eqb (bc_batch mm) 1 && Z.eqb (bc_n_q_heads mm) 1 &&
               Z.eqb (bc_n_kv_heads mm) 1 &&
               floating_format_eqb (bc_lhs_fmt mm) (bc_rhs_fmt mm) &&
               negb (bc_lhs_transposed mm) && negb (bc_rhs_transposed mm))
      then None else
      match fp32_bits_to_trn_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_n_sc := TscRatio 1 n in
          let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm) in
          if negb (tile_dtype_is_trn_contractionb in_dt) then None else
          let? _ := floating_to_tile_dtype caps (bc_out_fmt mm) in
          let? _ := floating_to_tile_dtype caps (brr_in_fmt rr) in
          let? res_dt := floating_to_tile_dtype caps res_fmt in
          let? out_dt := floating_to_tile_dtype caps (brr_out_fmt rr) in
          let lb := bc_lhs_buf mm in
          let rb := bc_rhs_buf mm in
          let ob := brr_out_buf rr in
          let out_nm := trn_out_name ob false in
          let w_rms_dt_chk := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          match w_rms_dt_chk with
          | None => None
          | Some w_rms_dt_opt =>
          let decls :=
            [mk_hbm_decl_2d lb (buf_var lb) m k in_dt false false;
             mk_hbm_decl_2d rb (buf_var rb) k n in_dt false false;
             mk_hbm_decl_2d res_b (buf_var res_b) m n res_dt false false] ++
            (match w_rms_dt_opt with
             | Some (wb, wdt) => [mk_hbm_decl_1d wb (buf_var wb) n wdt false false]
             | None => []
             end) ++
            [mk_hbm_decl_2d ob out_nm m n out_dt true true] in
          let arg_bufs := map thd_buf_id decls in
          let wr_bufs := [ob] in
          let tm := Nat.min 128%nat (Z.to_nat m) in
          let tn := Nat.min 512%nat n_n in
          let tk := Nat.min 128%nat (Z.to_nat k) in
          let m_full := (Z.to_nat m / tm)%nat in
          let m_rem := Nat.modulo (Z.to_nat m) tm in
          let n_full := (n_n / tn)%nat in
          let n_rem := Nat.modulo n_n tn in
          let k_full := (Z.to_nat k / tk)%nat in
          let k_rem := Nat.modulo (Z.to_nat k) tk in
          (* Hoist w_rms before M-loop *)
          let b1 :=
            match w_rms_dt_opt with
            | None => (tpb_empty, None, [])
            | Some (wb, wdt) =>
                let '(ba, t_w1, r_w1) := tpb_alloc tpb_empty "wm1"%string 1%nat [n_n] wdt false in
                let ba1 := tpb_emit ba (TsHbmLoad r_w1 (hbm_ref1 wb (buf_var wb) (TixConst 0) n_n) 1%nat n_n false) in
                let '(ba2, r_w1f, t_wf_l) :=
                  if tile_dtype_eqb wdt TileF32 then (ba1, r_w1, [t_w1])
                  else
                    let '(bc, twf, rwf) := tpb_alloc ba1 "wm1f"%string 1%nat [n_n] TileF32 false in
                    let bc1 := tpb_emit bc (TsElemUnaryExact rwf r_w1 (TileUnaryCast TileF32) false (Some (1%nat, n_n))) in
                    (bc1, rwf, [twf; t_w1]) in
                let '(ba3, t_wb, r_wb) := tpb_alloc ba2 "wmbc"%string 128%nat [n_n] TileF32 false in
                let ba4 := tpb_emit ba3 (TsBroadcastRow r_wb r_w1f 128%nat n_n TileF32) in
                (ba4, Some r_wb, t_wb :: t_wf_l)
            end in
          let '(b1_bld, w_bc_opt, w_frees) := b1 in
          let k_n := Z.to_nat k in
          let k_tiles := (k_n / 128)%nat in
          let elem_b := tile_dtype_bytes in_dt in
          let fast_mm_add_rms :=
            Z.eqb (Z.modulo m 128) 0 && Z.eqb (Z.modulo k 128) 0 && Z.eqb (Z.modulo n 512) 0 &&
            Nat.leb 1%nat k_tiles &&
            Z.leb (Z.of_nat k_tiles * 128 * elem_b) 32768 in
          if fast_mm_add_rms then
            (* Roofline fast path: pre-load & pre-transpose A[mi,:] ONCE into a_t_all (128, k_tiles*128),
               group up to 4 N-tiles on PSUM banks 0..3 with single ki loop + dual-engine drain,
               and fuse RMSNorm via direct TsActReduce! *)
            let nb_cnt :=
              if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 2048) 0 then 4%nat
              else if Nat.leb 2%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 1024) 0 then 2%nat
              else 1%nat in
            let n_groups := (n_n / (nb_cnt * 512))%nat in
            let emit_fast_band (b_in : tp_builder) (r0 : tix_expr) : tp_builder :=
              let dims_n := Some (128%nat, n_n) in
              let dims_1 := Some (128%nat, 1%nat) in
              (* Pre-load & transpose A[r0..r0+128, :] ONCE before N-loop *)
              let '(ba0, t_at_all, r_at_all) := tpb_alloc b_in "a_t_all"%string 128%nat [(k_tiles * 128)%nat] in_dt false in
              let '(ba1, t_ar, r_ar) := tpb_alloc ba0 "a_r"%string 128%nat [128%nat] in_dt false in
              let ba2 :=
                if Nat.eqb k_tiles 1%nat then
                  tpb_emits ba1
                    [ TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0 (TixConst 0) 128%nat 128%nat) 128%nat 128%nat false;
                      TsTranspose 7 "tp_ma"%string r_at_all r_ar 128%nat 128%nat in_dt false ]
                else
                  let ka_off := TixMul (TixVar "ka"%string) (TixConst 128) in
                  tpb_emit ba1
                    (TsFor "ka"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
                       [ TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0 ka_off 128%nat 128%nat) 128%nat 128%nat false;
                         TsTranspose 7 "tp_ma"%string (tile_slice2 r_at_all (TixConst 0) 128%nat ka_off 128%nat)
                           r_ar 128%nat 128%nat in_dt false ]) in
              let ba3 := tpb_free ba2 t_ar in
              let '(ba4, t_row, r_row) := tpb_alloc ba3 "mm_row"%string 128%nat [n_n] TileF32 false in
              let emit_ng (bn_in : tp_builder) (n_base : tix_expr) : tp_builder :=
                let fix alloc_n_accs (idx rem : nat) (b : tp_builder)
                    : tp_builder * list (nat * Z * tile_ref) :=
                  match rem with
                  | O => (b, [])
                  | S r' =>
                      let bk := Z.of_nat idx in
                      let '(b', ar) := tpb_alloc_accum b bk (String.append "psum_" (nat_to_string idx)) 128%nat 512%nat in
                      let '(b_end, rest) := alloc_n_accs (S idx) r' b' in
                      (b_end, (idx, bk, ar) :: rest)
                  end in
                let '(bn1, accs) := alloc_n_accs 0%nat nb_cnt bn_in in
                let blk_w := (nb_cnt * 512)%nat in
                let '(bn2, t_bb, r_bb) := tpb_alloc bn1 "b_blk"%string 128%nat [blk_w] in_dt false in
                let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                  let k_off := tix_simplify (TixMul ki_e (TixConst 128)) in
                  let lhs_r :=
                    if Nat.eqb k_tiles 1%nat then r_at_all
                    else tile_slice2 r_at_all (TixConst 0) 128%nat k_off 128%nat in
                  TsHbmLoad r_bb (hbm_ref2 rb (buf_var rb) k_off n_base 128%nat blk_w) 128%nat blk_w false ::
                  map (fun '(nb_i, bk, ar) =>
                    let rhs_r :=
                      if Nat.eqb nb_cnt 1%nat then r_bb
                      else tile_slice2 r_bb (TixConst 0) 128%nat (TixConst (Z.of_nat (nb_i * 512))) 512%nat in
                    TsContraction bk ar lhs_r rhs_r 128%nat 128%nat 512%nat in_dt am false) accs in
                let bn3 :=
                  if Nat.eqb k_tiles 1%nat then tpb_emits bn2 (k_step (TixConst 0) TamOverwrite)
                  else
                    tpb_emit bn2
                      (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
                         (k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string))) in
                let bn4 := tpb_free bn3 t_bb in
                let drain_stmts :=
                  map (fun '(nb_i, bk, ar) =>
                    let dst_sl :=
                      if Nat.eqb n_n 512%nat then r_row
                      else tile_slice2 r_row (TixConst 0) 128%nat
                             (tix_simplify (TixAdd n_base (TixConst (Z.of_nat (nb_i * 512))))) 512%nat in
                    TsAccumDrain dst_sl bk (tile_buf_ref_name (tr_id ar)) 128%nat 512%nat None false) accs in
                tpb_emits bn4 drain_stmts in
              let ba5 :=
                if Nat.eqb n_groups 1%nat then emit_ng ba4 (TixConst 0)
                else
                  let bn1 := emit_ng (tpb_from (tpb_next_tid ba4))
                               (TixMul (TixVar "ng"%string) (TixConst (Z.of_nat (nb_cnt * 512)))) in
                  tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba4 |}
                    (TsFor "ng"%string (TixConst 0) (TixConst (Z.of_nat n_groups)) (TixConst 1) TlkParallel
                       (tpb_finish bn1)) in
              let ba6 := tpb_free ba5 t_at_all in
              (* Residual add + direct TsActReduce RMSNorm *)
              let '(ba7, t_rs, r_rs) := tpb_alloc ba6 "res_t"%string 128%nat [n_n] res_dt false in
              let ba8 := tpb_emit ba7 (TsHbmLoad r_rs (hbm_ref2 res_b (buf_var res_b) r0 (TixConst 0) 128%nat n_n) 128%nat n_n false) in
              let '(ba9, r_rsf, tids_rs) :=
                if tile_dtype_eqb res_dt TileF32 then (ba8, r_rs, [t_rs])
                else
                  let '(bx, trf, rrf) := tpb_alloc ba8 "res_f"%string 128%nat [n_n] TileF32 false in
                  (tpb_emit bx (TsElemUnaryExact rrf r_rs (TileUnaryCast TileF32) false dims_n), rrf, [trf; t_rs]) in
              let ba10 := tpb_emit ba9 (TsElemBinary r_row r_row r_rsf TileBinAdd dims_n) in
              let ba11 := tpb_frees ba10 tids_rs in
              let '(ba12, t_sq, r_sq) := tpb_alloc ba11 "msq"%string 128%nat [n_n] TileF32 false in
              let '(ba13, t_ss, r_ss) := tpb_alloc ba12 "mss"%string 128%nat [1%nat] TileF32 false in
              let ba14 := tpb_emits ba13
                [ TsActReduce r_sq r_row TactSquare None TileRedAdd r_ss 128%nat n_n;
                  TsElemScalar r_ss r_ss TileBinMul inv_n_sc (Some (TileBinAdd, eps_sc)) false dims_1;
                  TsElemLut r_ss r_ss TileLutRsqrt None None false dims_1;
                  TsElemScalar r_row r_row TileBinMul (TscRef r_ss) None false dims_n ] in
              let ba15 :=
                match w_bc_opt with
                | None => ba14
                | Some r_wb => tpb_emit ba14 (TsElemBinary r_row r_row r_wb TileBinMul dims_n)
                end in
              let '(ba16, r_out, t_o_l) :=
                if tile_dtype_eqb out_dt TileF32 then (ba15, r_row, [])
                else
                  let '(bx, to, ro) := tpb_alloc ba15 "mo"%string 128%nat [n_n] out_dt false in
                  (tpb_emit bx (TsElemUnaryExact ro r_row (TileUnaryCast out_dt) false dims_n), ro, [to]) in
              let ba17 := tpb_emit ba16 (TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) 128%nat n_n) r_out 128%nat n_n) in
              tpb_frees ba17 (t_o_l ++ [t_ss; t_sq; t_row]) in
            let bf2 :=
              if Nat.eqb m_full 1%nat then emit_fast_band b1_bld (TixConst 0)
              else
                let bm1 := emit_fast_band (tpb_from (tpb_next_tid b1_bld))
                             (TixMul (TixVar "mi"%string) (TixConst 128)) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b1_bld |}
                  (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                     (tpb_finish bm1)) in
            let bf3 := tpb_frees bf2 w_frees in
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish bf3))
          else
          let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
            let dims_n := Some (rp, n_n) in
            let dims_1 := Some (rp, 1%nat) in
            let '(ba, t_row, r_row) := tpb_alloc b_in "mm_row"%string rp [n_n] TileF32 false in
            (* Step 1: Compute GEMM across N into column slices of r_row *)
            let emit_n_blk (bn_in : tp_builder) (cp : nat) (c0 : tix_expr) : tp_builder :=
              let '(bn1, acc_r) := tpb_alloc_accum bn_in 0 "acc_ma"%string rp cp in
              let acc_nm := tile_buf_ref_name (tr_id acc_r) in
              let '(bn2, t_ar, r_ar) := tpb_alloc bn1 "ar"%string rp [tk] in_dt false in
              let '(bn3, t_at, r_at) := tpb_alloc bn2 "at"%string tk [rp] in_dt false in
              let '(bn4, t_bt, r_bt) := tpb_alloc bn3 "bt"%string tk [cp] in_dt false in
              let k_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                [ TsHbmLoad r_ar (hbm_ref2 lb (buf_var lb) r0 k0 rp tk) rp tk false;
                  TsTranspose 7 "tp_ma"%string r_at r_ar rp tk in_dt false;
                  TsHbmLoad r_bt (hbm_ref2 rb (buf_var rb) k0 c0 tk cp) tk cp false;
                  TsContraction 0 acc_r r_at r_bt rp tk cp in_dt am false ] in
              let bn5 :=
                if Nat.eqb k_full 1%nat then tpb_emits bn4 (k_step (TixConst 0) TamOverwrite)
                else
                  tpb_emit bn4
                    (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
                       (k_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
              let bn6 := tpb_frees bn5 [t_bt; t_at; t_ar] in
              let bn7 :=
                if Nat.eqb k_rem 0%nat then bn6
                else
                  let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
                  let '(bx1, t1, r1) := tpb_alloc bn6 "ark"%string rp [k_rem] in_dt false in
                  let '(bx2, t2, r2) := tpb_alloc bx1 "atk"%string k_rem [rp] in_dt false in
                  let '(bx3, t3, r3) := tpb_alloc bx2 "btk"%string k_rem [cp] in_dt false in
                  let bx4 := tpb_emits bx3
                    [ TsHbmLoad r1 (hbm_ref2 lb (buf_var lb) r0 k_t0 rp k_rem) rp k_rem false;
                      TsTranspose 7 "tp_mak"%string r2 r1 rp k_rem in_dt false;
                      TsHbmLoad r3 (hbm_ref2 rb (buf_var rb) k_t0 c0 k_rem cp) k_rem cp false;
                      TsContraction 0 acc_r r2 r3 rp k_rem cp in_dt TamAccum false ] in
                  tpb_frees bx4 [t3; t2; t1] in
              let dst_sl :=
                if Nat.eqb cp n_n then r_row
                else tile_slice2 r_row (TixConst 0) rp c0 cp in
              tpb_emit bn7 (TsAccumDrain dst_sl 0 acc_nm rp cp None false) in
            let ba1 :=
              if Nat.eqb n_full 1%nat then emit_n_blk ba tn (TixConst 0)
              else
                let bn1 := emit_n_blk (tpb_from (tpb_next_tid ba)) tn
                             (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba |}
                  (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                     (tpb_finish bn1)) in
            let ba2 :=
              if Nat.eqb n_rem 0%nat then ba1
              else emit_n_blk ba1 n_rem (TixConst (Z.of_nat (n_full * tn))) in
            (* Step 2: Load residual + add into r_row + full-row RMSNorm *)
            let '(ba3, t_rs, r_rs) := tpb_alloc ba2 "res_t"%string rp [n_n] res_dt false in
            let ba4 := tpb_emit ba3 (TsHbmLoad r_rs (hbm_ref2 res_b (buf_var res_b) r0 (TixConst 0) rp n_n) rp n_n false) in
            let '(ba5, r_rsf, tids_rs) :=
              if tile_dtype_eqb res_dt TileF32 then (ba4, r_rs, [t_rs])
              else
                let '(bx, trf, rrf) := tpb_alloc ba4 "res_f"%string rp [n_n] TileF32 false in
                (tpb_emit bx (TsElemUnaryExact rrf r_rs (TileUnaryCast TileF32) false dims_n), rrf, [trf; t_rs]) in
            let ba6 := tpb_emit ba5 (TsElemBinary r_row r_row r_rsf TileBinAdd dims_n) in
            let ba7 := tpb_frees ba6 tids_rs in
            let '(ba8, t_sq, r_sq) := tpb_alloc ba7 "msq"%string rp [n_n] TileF32 false in
            let '(ba9, t_ss, r_ss) := tpb_alloc ba8 "mss"%string rp [1%nat] TileF32 false in
            let ba10 := tpb_emits ba9
              [ TsElemUnaryExact r_sq r_row TileUnarySquare false dims_n;
                TsRowReduce r_ss r_sq TileRedAdd 1%nat rp n_n;
                TsElemScalar r_ss r_ss TileBinMul inv_n_sc (Some (TileBinAdd, eps_sc)) false dims_1;
                TsElemLut r_ss r_ss TileLutRsqrt None None false dims_1;
                TsElemScalar r_row r_row TileBinMul (TscRef r_ss) None false dims_n ] in
            let ba11 :=
              match w_bc_opt with
              | None => ba10
              | Some r_wb =>
                  let r_w_use := if Nat.eqb rp 128%nat then r_wb else tile_slice2 r_wb (TixConst 0) rp (TixConst 0) n_n in
                  tpb_emit ba10 (TsElemBinary r_row r_row r_w_use TileBinMul dims_n)
              end in
            let '(ba12, r_out, t_o_l) :=
              if tile_dtype_eqb out_dt TileF32 then (ba11, r_row, [])
              else
                let '(bx, to, ro) := tpb_alloc ba11 "mo"%string rp [n_n] out_dt false in
                (tpb_emit bx (TsElemUnaryExact ro r_row (TileUnaryCast out_dt) false dims_n), ro, [to]) in
            let ba13 := tpb_emit ba12 (TsHbmStore (hbm_ref2 ob out_nm r0 (TixConst 0) rp n_n) r_out rp n_n) in
            tpb_frees ba13 (t_o_l ++ [t_ss; t_sq; t_row]) in
          let b2 :=
            if Nat.eqb m_full 1%nat then emit_band b1_bld tm (TixConst 0)
            else
              let bm1 := emit_band (tpb_from (tpb_next_tid b1_bld)) tm
                           (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b1_bld |}
                (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          let b3 :=
            if Nat.eqb m_rem 0%nat then b2
            else emit_band b2 m_rem (TixConst (Z.of_nat (m_full * tm))) in
          let b4 := tpb_frees b3 w_frees in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b4))
          end
      end
  | _ => None
  end.

(** Family 4: [[bmm, softmax]] ([fused_bmm_softmax]). *)
Definition lower_trn_fused_bmm_softmax
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (bmm : bound_contraction) (sm : bound_row_reduce) (disc : list nat)
    : option tile_program :=
  let bsz := bc_batch bmm in
  let m := bc_m bmm in
  let n := bc_n bmm in
  let k := bc_k bmm in
  let n_n := Z.to_nat n in
  match brr_kind sm with
  | RrkOnlineSoftmax sc_opt =>
      if negb (Z.eqb (bc_n_q_heads bmm) 1 && Z.eqb (bc_n_kv_heads bmm) 1 &&
               Z.eqb (brr_rows sm) (bsz * m) &&
               Z.eqb (brr_cols sm) n && Nat.eqb (bc_out_buf bmm) (brr_in_buf sm) &&
               negb (bc_causal bmm) &&
               (match bc_bias_buf bmm, bc_add_buf bmm with None, None => true | _, _ => false end) &&
               bound_epilogue_act_eqb (bc_epilogue bmm) EpiNone &&
               floating_format_eqb (bc_lhs_fmt bmm) (bc_rhs_fmt bmm) &&
               floating_format_eqb (bc_out_fmt bmm) (brr_in_fmt sm) &&
               negb (bc_lhs_transposed bmm) && negb (bc_rhs_transposed bmm))
      then None else
      let merged_scale_raw :=
        match bc_scale_raw bmm, sc_opt with
        | Some s, None => Some (Some s)
        | None, Some s => Some (Some s)
        | None, None => Some None
        | Some _, Some _ => None
        end in
      match merged_scale_raw with
      | None => None
      | Some eff_scale_raw =>
      let sc_trn_opt :=
        match eff_scale_raw with
        | None => Some None
        | Some raw => option_map Some (fp32_bits_to_trn_scalar raw)
        end in
      match sc_trn_opt with
      | None => None
      | Some scale_sc_opt =>
          let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt bmm) in
          if negb (tile_dtype_is_trn_contractionb in_dt) then None else
          let? _ := floating_to_tile_dtype caps (bc_out_fmt bmm) in
          let? out_dt := floating_to_tile_dtype caps (brr_out_fmt sm) in
          let lb := bc_lhs_buf bmm in
          let rb := bc_rhs_buf bmm in
          let ob := brr_out_buf sm in
          let out_nm := trn_out_name ob false in
          let is_3d := 1 <? bsz in
          let decls :=
            if is_3d then
              [mk_hbm_decl_3d lb (buf_var lb) bsz m k in_dt false false;
               mk_hbm_decl_3d rb (buf_var rb) bsz k n in_dt false false;
               mk_hbm_decl_3d ob out_nm bsz m n out_dt true true]
            else
              [mk_hbm_decl_2d lb (buf_var lb) m k in_dt false false;
               mk_hbm_decl_2d rb (buf_var rb) k n in_dt false false;
               mk_hbm_decl_2d ob out_nm m n out_dt true true] in
          let arg_bufs := [lb; rb; ob] in
          let wr_bufs := [ob] in
          let tm := Nat.min 128%nat (Z.to_nat m) in
          let tn := Nat.min 512%nat n_n in
          let tk := Nat.min 128%nat (Z.to_nat k) in
          let m_full := (Z.to_nat m / tm)%nat in
          let m_rem := Nat.modulo (Z.to_nat m) tm in
          let n_full := (n_n / tn)%nat in
          let n_rem := Nat.modulo n_n tn in
          let k_full := (Z.to_nat k / tk)%nat in
          let k_rem := Nat.modulo (Z.to_nat k) tk in
          let mk_a (r0 k0 : tix_expr) (rp kl : nat) :=
            if is_3d then hbm_ref3 lb (buf_var lb) (TixVar "bi"%string) r0 k0 rp kl
            else hbm_ref2 lb (buf_var lb) r0 k0 rp kl in
          let mk_b (k0 c0 : tix_expr) (kl cp : nat) :=
            if is_3d then hbm_ref3 rb (buf_var rb) (TixVar "bi"%string) k0 c0 kl cp
            else hbm_ref2 rb (buf_var rb) k0 c0 kl cp in
          let mk_o (r0 : tix_expr) (rp : nat) :=
            if is_3d then hbm_ref3 ob out_nm (TixVar "bi"%string) r0 (TixConst 0) rp n_n
            else hbm_ref2 ob out_nm r0 (TixConst 0) rp n_n in
          let k_n := Z.to_nat k in
          let elem_b := tile_dtype_bytes in_dt in
          let fast_bmm_sm :=
            Nat.leb k_n 128%nat && Z.eqb (Z.modulo m 128) 0 && Z.eqb (Z.modulo n 512) 0 &&
            Z.leb (n * elem_b) 32768 in
          if fast_bmm_sm then
            (* Roofline BMM+Softmax: hoists full K (K, N) ONCE per batch, transposes Q ONCE per mi,
               runs multi-bank QK (up to 4 banks), fuses exp+sum via TsActReduce(bias=neg_m),
               VE reciprocal, and direct cast-on-multiply into out_dt! *)
            let nb_cnt :=
              if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 2048) 0 then 4%nat
              else if Nat.leb 2%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 1024) 0 then 2%nat
              else 1%nat in
            let n_groups := (n_n / (nb_cnt * 512))%nat in
            let '(bh0, t_ks, r_ks) := tpb_alloc tpb_empty "k_s"%string k_n [n_n] in_dt false in
            let bh1 := tpb_emit bh0 (TsHbmLoad r_ks (mk_b (TixConst 0) (TixConst 0) k_n n_n) k_n n_n false) in
            let emit_fast_mi (bm_in : tp_builder) (r0 : tix_expr) : tp_builder :=
              let dims_n := Some (128%nat, n_n) in
              let dims_1 := Some (128%nat, 1%nat) in
              let '(ba0, t_qr, r_qr) := tpb_alloc bm_in "q_r"%string 128%nat [k_n] in_dt false in
              let '(ba1, t_qt, r_qt) := tpb_alloc ba0 "q_ts"%string k_n [128%nat] in_dt false in
              let ba2 := tpb_emits ba1
                [ TsHbmLoad r_qr (mk_a r0 (TixConst 0) 128%nat k_n) 128%nat k_n false;
                  TsTranspose 7 "tp_q"%string r_qt r_qr 128%nat k_n in_dt false ] in
              let ba3 := tpb_free ba2 t_qr in
              let '(ba4, t_sa, r_sa) := tpb_alloc ba3 "s_all"%string 128%nat [n_n] TileF32 false in
              let emit_ng (bn_in : tp_builder) (n_base : tix_expr) : tp_builder :=
                let fix alloc_n_accs (idx rem : nat) (b : tp_builder)
                    : tp_builder * list (nat * Z * tile_ref) :=
                  match rem with
                  | O => (b, [])
                  | S r' =>
                      let bk := Z.of_nat idx in
                      let '(b', ar) := tpb_alloc_accum b bk (String.append "psum_" (nat_to_string idx)) 128%nat 512%nat in
                      let '(b_end, rest) := alloc_n_accs (S idx) r' b' in
                      (b_end, (idx, bk, ar) :: rest)
                  end in
                let '(bn1, accs) := alloc_n_accs 0%nat nb_cnt bn_in in
                let mm_stmts :=
                  map (fun '(nb_i, bk, ar) =>
                    let rhs_r :=
                      if Nat.eqb n_n 512%nat then r_ks
                      else tile_slice2 r_ks (TixConst 0) k_n
                             (tix_simplify (TixAdd n_base (TixConst (Z.of_nat (nb_i * 512))))) 512%nat in
                    TsContraction bk ar r_qt rhs_r 128%nat k_n 512%nat in_dt TamOverwrite false) accs in
                let drain_stmts :=
                  map (fun '(nb_i, bk, ar) =>
                    let dst_sl :=
                      if Nat.eqb n_n 512%nat then r_sa
                      else tile_slice2 r_sa (TixConst 0) 128%nat
                             (tix_simplify (TixAdd n_base (TixConst (Z.of_nat (nb_i * 512))))) 512%nat in
                    TsAccumDrain dst_sl bk (tile_buf_ref_name (tr_id ar)) 128%nat 512%nat scale_sc_opt false) accs in
                tpb_emits bn1 (mm_stmts ++ drain_stmts) in
              let ba5 :=
                if Nat.eqb n_groups 1%nat then emit_ng ba4 (TixConst 0)
                else
                  let bn1 := emit_ng (tpb_from (tpb_next_tid ba4))
                               (TixMul (TixVar "ng"%string) (TixConst (Z.of_nat (nb_cnt * 512)))) in
                  tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba4 |}
                    (TsFor "ng"%string (TixConst 0) (TixConst (Z.of_nat n_groups)) (TixConst 1) TlkParallel
                       (tpb_finish bn1)) in
              let ba6 := tpb_free ba5 t_qt in
              let '(ba7, t_ms, r_ms) := tpb_alloc ba6 "m_s"%string 128%nat [1%nat] TileF32 false in
              let '(ba8, t_nm, r_nm) := tpb_alloc ba7 "neg_m"%string 128%nat [1%nat] TileF32 false in
              let '(ba9, t_es, r_es) := tpb_alloc ba8 "e_s"%string 128%nat [n_n] TileF32 false in
              let '(ba10, t_ls, r_ls) := tpb_alloc ba9 "l_s"%string 128%nat [1%nat] TileF32 false in
              let '(ba11, t_inv, r_inv) := tpb_alloc ba10 "inv_l"%string 128%nat [1%nat] TileF32 false in
              let '(ba12, t_yo, r_yo) := tpb_alloc ba11 "y_o"%string 128%nat [n_n] out_dt false in
              let ba13 := tpb_emits ba12
                [ TsRowReduce r_ms r_sa TileRedMax 1%nat 128%nat n_n;
                  TsElemScalar r_nm r_ms TileBinMul (TscInt (-1)) None false dims_1;
                  TsActReduce r_es r_sa TactExp (Some r_nm) TileRedAdd r_ls 128%nat n_n;
                  TsElemLut r_inv r_ls TileLutRecip None None true dims_1;
                  TsElemScalar r_yo r_es TileBinMul (TscRef r_inv) None false dims_n;
                  TsHbmStore (mk_o r0 128%nat) r_yo 128%nat n_n ] in
              tpb_frees ba13 [t_yo; t_inv; t_ls; t_es; t_nm; t_ms; t_sa] in
            let bh2 :=
              if Nat.eqb m_full 1%nat then emit_fast_mi bh1 (TixConst 0)
              else
                let bm1 := emit_fast_mi (tpb_from (tpb_next_tid bh1))
                             (TixMul (TixVar "mi"%string) (TixConst 128)) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bh1 |}
                  (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                     (tpb_finish bm1)) in
            let bh3 := tpb_free bh2 t_ks in
            let body :=
              if is_3d then
                [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel (tpb_finish bh3)]
              else tpb_finish bh3 in
            Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 body)
          else
          let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
            let dims_n := Some (rp, n_n) in
            let dims_1 := Some (rp, 1%nat) in
            let '(ba, t_sc, r_sc) := tpb_alloc b_in "scores"%string rp [n_n] TileF32 false in
            let emit_n_blk (bn_in : tp_builder) (cp : nat) (c0 : tix_expr) : tp_builder :=
              let '(bn1, acc_r) := tpb_alloc_accum bn_in 0 "acc_bs"%string rp cp in
              let acc_nm := tile_buf_ref_name (tr_id acc_r) in
              let '(bn2, t_ar, r_ar) := tpb_alloc bn1 "ar"%string rp [tk] in_dt false in
              let '(bn3, t_at, r_at) := tpb_alloc bn2 "at"%string tk [rp] in_dt false in
              let '(bn4, t_bt, r_bt) := tpb_alloc bn3 "bt"%string tk [cp] in_dt false in
              let k_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                [ TsHbmLoad r_ar (mk_a r0 k0 rp tk) rp tk false;
                  TsTranspose 7 "tp_bs"%string r_at r_ar rp tk in_dt false;
                  TsHbmLoad r_bt (mk_b k0 c0 tk cp) tk cp false;
                  TsContraction 0 acc_r r_at r_bt rp tk cp in_dt am false ] in
              let bn5 :=
                if Nat.eqb k_full 1%nat then tpb_emits bn4 (k_step (TixConst 0) TamOverwrite)
                else
                  tpb_emit bn4
                    (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
                       (k_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
              let bn6 := tpb_frees bn5 [t_bt; t_at; t_ar] in
              let bn7 :=
                if Nat.eqb k_rem 0%nat then bn6
                else
                  let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
                  let '(bx1, t1, r1) := tpb_alloc bn6 "ark"%string rp [k_rem] in_dt false in
                  let '(bx2, t2, r2) := tpb_alloc bx1 "atk"%string k_rem [rp] in_dt false in
                  let '(bx3, t3, r3) := tpb_alloc bx2 "btk"%string k_rem [cp] in_dt false in
                  let bx4 := tpb_emits bx3
                    [ TsHbmLoad r1 (mk_a r0 k_t0 rp k_rem) rp k_rem false;
                      TsTranspose 7 "tp_bsk"%string r2 r1 rp k_rem in_dt false;
                      TsHbmLoad r3 (mk_b k_t0 c0 k_rem cp) k_rem cp false;
                      TsContraction 0 acc_r r2 r3 rp k_rem cp in_dt TamAccum false ] in
                  tpb_frees bx4 [t3; t2; t1] in
              let dst_sl :=
                if Nat.eqb cp n_n then r_sc
                else tile_slice2 r_sc (TixConst 0) rp c0 cp in
              tpb_emit bn7 (TsAccumDrain dst_sl 0 acc_nm rp cp scale_sc_opt false) in
            let ba1 :=
              if Nat.eqb n_full 1%nat then emit_n_blk ba tn (TixConst 0)
              else
                let bn1 := emit_n_blk (tpb_from (tpb_next_tid ba)) tn
                             (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
                tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba |}
                  (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                     (tpb_finish bn1)) in
            let ba2 :=
              if Nat.eqb n_rem 0%nat then ba1
              else emit_n_blk ba1 n_rem (TixConst (Z.of_nat (n_full * tn))) in
            (* Softmax in SBUF on r_sc (rp x n_n) *)
            let '(ba3, t_mx, r_mx) := tpb_alloc ba2 "mx"%string rp [1%nat] TileF32 false in
            let '(ba4, t_sm, r_sm) := tpb_alloc ba3 "sm"%string rp [1%nat] TileF32 false in
            let '(ba5, t_rc, r_rc) := tpb_alloc ba4 "rc"%string rp [1%nat] TileF32 false in
            let ba6 := tpb_emits ba5
              [ TsRowReduce r_mx r_sc TileRedMax 1%nat rp n_n;
                TsElemScalar r_sc r_sc TileBinSub (TscRef r_mx) None false dims_n;
                TsElemLut r_sc r_sc TileLutExp None None false dims_n;
                TsRowReduce r_sm r_sc TileRedAdd 1%nat rp n_n;
                TsElemLut r_rc r_sm TileLutRecip None None false dims_1;
                TsElemScalar r_sc r_sc TileBinMul (TscRef r_rc) None false dims_n ] in
            let '(ba7, r_out, t_o_l) :=
              if tile_dtype_eqb out_dt TileF32 then (ba6, r_sc, [])
              else
                let '(bx, to, ro) := tpb_alloc ba6 "so"%string rp [n_n] out_dt false in
                (tpb_emit bx (TsElemUnaryExact ro r_sc (TileUnaryCast out_dt) false dims_n), ro, [to]) in
            let ba8 := tpb_emit ba7 (TsHbmStore (mk_o r0 rp) r_out rp n_n) in
            tpb_frees ba8 (t_o_l ++ [t_rc; t_sm; t_mx; t_sc]) in
          let b1 :=
            if Nat.eqb m_full 1%nat then emit_band tpb_empty tm (TixConst 0)
            else
              let bm1 := emit_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
                (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          let b2 :=
            if Nat.eqb m_rem 0%nat then b1
            else emit_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
          let body :=
            if is_3d then
              [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel (tpb_finish b2)]
            else tpb_finish b2 in
          Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 body)
      end
      end
  | _ => None
  end.

(** Family 5: [[gemm_gate, gemm_up, silu_mul]] & 4-stage [[..., gemm_down]] ([fused_swiglu]). *)
Definition lower_trn_fused_swiglu
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (mm_g mm_u : bound_contraction) (out_b : nat) (out_fmt : floating_format)
    (mm_d_opt : option bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm_g in
  let k := bc_k mm_g in
  let inter_n := bc_n mm_g in
  let xb := bc_lhs_buf mm_g in
  let wg := bc_rhs_buf mm_g in
  let wu := bc_rhs_buf mm_u in
  if negb (Z.eqb (bc_m mm_u) m && Z.eqb (bc_k mm_u) k && Z.eqb (bc_n mm_u) inter_n &&
           Nat.eqb (bc_lhs_buf mm_u) xb &&
           contraction_is_plain_gemmb mm_g && contraction_is_plain_gemmb mm_u &&
           Z.eqb (bc_batch mm_g) 1 && Z.eqb (bc_batch mm_u) 1 &&
           Z.eqb (bc_n_q_heads mm_g) 1 && Z.eqb (bc_n_kv_heads mm_g) 1 &&
           Z.eqb (bc_n_q_heads mm_u) 1 && Z.eqb (bc_n_kv_heads mm_u) 1 &&
           floating_format_eqb (bc_lhs_fmt mm_g) (bc_rhs_fmt mm_g) &&
           floating_format_eqb (bc_lhs_fmt mm_u) (bc_rhs_fmt mm_u) &&
           floating_format_eqb (bc_lhs_fmt mm_g) (bc_lhs_fmt mm_u) &&
           negb (bc_lhs_transposed mm_g) && negb (bc_rhs_transposed mm_g) &&
           negb (bc_lhs_transposed mm_u) && negb (bc_rhs_transposed mm_u))
  then None else
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm_g) in
  if negb (tile_dtype_is_trn_contractionb in_dt) then None else
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_g) in
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_u) in
  let tm := Nat.min 128%nat (Z.to_nat m) in
  let tk := Nat.min 128%nat (Z.to_nat k) in
  let m_full := (Z.to_nat m / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat m) tm in
  let k_full := (Z.to_nat k / tk)%nat in
  let k_rem := Nat.modulo (Z.to_nat k) tk in
  match mm_d_opt with
  | None =>
      (* 3-stage SwiGLU: shares loaded X strip across W_gate (bank 0) and W_up (bank 1)! *)
      let? out_dt := floating_to_tile_dtype caps out_fmt in
      let out_nm := trn_out_name out_b false in
      let decls :=
        [mk_hbm_decl_2d xb (buf_var xb) m k in_dt false false;
         mk_hbm_decl_2d wg (buf_var wg) k inter_n in_dt false false;
         mk_hbm_decl_2d wu (buf_var wu) k inter_n in_dt false false;
         mk_hbm_decl_2d out_b out_nm m inter_n out_dt true true] in
      let arg_bufs := [xb; wg; wu; out_b] in
      let wr_bufs := [out_b] in
      let k_n := Z.to_nat k in
      let k_tiles := (k_n / 128)%nat in
      let elem_b := tile_dtype_bytes in_dt in
      let fast_swiglu_3 :=
        Z.eqb (Z.modulo m 128) 0 && Z.eqb (Z.modulo inter_n 512) 0 &&
        Z.eqb (Z.modulo k 128) 0 && Nat.leb 1%nat k_tiles &&
        Z.leb (Z.of_nat k_tiles * 512 * elem_b * 2) 96000 in
      if fast_swiglu_3 then
        (* Roofline V2 3-stage SwiGLU: N-outer hoisted w_gate_s & w_up_s (128, k_tiles*512)
           + 2x2 (4-bank: pg0=0, pg1=1, pu0=2, pu1=3) M-inner tiling with dual-engine drain! *)
        let n_tiles := (Z.to_nat inter_n / 512)%nat in
        let mb_cnt :=
          if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo m 256) 0 then 2%nat
          else 1%nat in
        let m_groups := (Z.to_nat m / (mb_cnt * 128))%nat in
        let emit_ni (bn_in : tp_builder) (c0 : tix_expr) : tp_builder :=
          let '(bh1, t_wgs, r_wgs) := tpb_alloc bn_in "w_gate_s"%string 128%nat [(k_tiles * 512)%nat] in_dt false in
          let '(bh2, t_wus, r_wus) := tpb_alloc bh1 "w_up_s"%string 128%nat [(k_tiles * 512)%nat] in_dt false in
          let bh3 :=
            if Nat.eqb k_tiles 1%nat then
              tpb_emits bh2
                [ TsHbmLoad r_wgs (hbm_ref2 wg (buf_var wg) (TixConst 0) c0 128%nat 512%nat) 128%nat 512%nat false;
                  TsHbmLoad r_wus (hbm_ref2 wu (buf_var wu) (TixConst 0) c0 128%nat 512%nat) 128%nat 512%nat false ]
            else
              let kh_k := TixMul (TixVar "kh"%string) (TixConst 128) in
              let kh_c := TixMul (TixVar "kh"%string) (TixConst 512) in
              tpb_emit bh2
                (TsFor "kh"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
                   [ TsHbmLoad (tile_slice2 r_wgs (TixConst 0) 128%nat kh_c 512%nat)
                       (hbm_ref2 wg (buf_var wg) kh_k c0 128%nat 512%nat) 128%nat 512%nat false;
                     TsHbmLoad (tile_slice2 r_wus (TixConst 0) 128%nat kh_c 512%nat)
                       (hbm_ref2 wu (buf_var wu) kh_k c0 128%nat 512%nat) 128%nat 512%nat false ]) in
          let emit_mg (bm_in : tp_builder) (m_base : tix_expr) : tp_builder :=
            let dims := Some (128%nat, 512%nat) in
            if Nat.eqb mb_cnt 2%nat then
              let r0_1 := tix_simplify (TixAdd m_base (TixConst 128)) in
              let '(ba1, pg0) := tpb_alloc_accum bm_in 0 "pg0"%string 128%nat 512%nat in
              let '(ba2, pg1) := tpb_alloc_accum ba1 1 "pg1"%string 128%nat 512%nat in
              let '(ba3, pu0) := tpb_alloc_accum ba2 2 "pu0"%string 128%nat 512%nat in
              let '(ba4, pu1) := tpb_alloc_accum ba3 3 "pu1"%string 128%nat 512%nat in
              let '(ba5, t_xr0, r_xr0) := tpb_alloc ba4 "xr0"%string 128%nat [128%nat] in_dt false in
              let '(ba6, t_xt0, r_xt0) := tpb_alloc ba5 "xt0"%string 128%nat [128%nat] in_dt false in
              let '(ba7, t_xr1, r_xr1) := tpb_alloc ba6 "xr1"%string 128%nat [128%nat] in_dt false in
              let '(ba8, t_xt1, r_xt1) := tpb_alloc ba7 "xt1"%string 128%nat [128%nat] in_dt false in
              let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                let k_off := tix_simplify (TixMul ki_e (TixConst 128)) in
                let w_off := tix_simplify (TixMul ki_e (TixConst 512)) in
                let wg_r :=
                  if Nat.eqb k_tiles 1%nat then r_wgs
                  else tile_slice2 r_wgs (TixConst 0) 128%nat w_off 512%nat in
                let wu_r :=
                  if Nat.eqb k_tiles 1%nat then r_wus
                  else tile_slice2 r_wus (TixConst 0) 128%nat w_off 512%nat in
                [ TsHbmLoad r_xr0 (hbm_ref2 xb (buf_var xb) m_base k_off 128%nat 128%nat) 128%nat 128%nat false;
                  TsHbmLoad r_xr1 (hbm_ref2 xb (buf_var xb) r0_1 k_off 128%nat 128%nat) 128%nat 128%nat false;
                  TsTranspose 7 "tp_sw0"%string r_xt0 r_xr0 128%nat 128%nat in_dt false;
                  TsTranspose 6 "tp_sw1"%string r_xt1 r_xr1 128%nat 128%nat in_dt false;
                  TsContraction 0 pg0 r_xt0 wg_r 128%nat 128%nat 512%nat in_dt am false;
                  TsContraction 2 pu0 r_xt0 wu_r 128%nat 128%nat 512%nat in_dt am false;
                  TsContraction 1 pg1 r_xt1 wg_r 128%nat 128%nat 512%nat in_dt am false;
                  TsContraction 3 pu1 r_xt1 wu_r 128%nat 128%nat 512%nat in_dt am false ] in
              let ba9 :=
                if Nat.eqb k_tiles 1%nat then tpb_emits ba8 (k_step (TixConst 0) TamOverwrite)
                else
                  tpb_emit ba8
                    (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
                       (k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string))) in
              let ba10 := tpb_frees ba9 [t_xt1; t_xr1; t_xt0; t_xr0] in
              let '(ba11, t_gf0, r_gf0) := tpb_alloc ba10 "gf0"%string 128%nat [512%nat] TileF32 false in
              let '(ba12, t_gf1, r_gf1) := tpb_alloc ba11 "gf1"%string 128%nat [512%nat] TileF32 false in
              let '(ba13, t_uf0, r_uf0) := tpb_alloc ba12 "uf0"%string 128%nat [512%nat] TileF32 false in
              let '(ba14, t_uf1, r_uf1) := tpb_alloc ba13 "uf1"%string 128%nat [512%nat] TileF32 false in
              let ba15 := tpb_emits ba14
                [ TsAccumDrain r_gf0 0 (tile_buf_ref_name (tr_id pg0)) 128%nat 512%nat None false;
                  TsAccumDrain r_gf1 1 (tile_buf_ref_name (tr_id pg1)) 128%nat 512%nat None false;
                  TsAccumDrain r_uf0 2 (tile_buf_ref_name (tr_id pu0)) 128%nat 512%nat None false;
                  TsAccumDrain r_uf1 3 (tile_buf_ref_name (tr_id pu1)) 128%nat 512%nat None false;
                  TsElemLut r_gf0 r_gf0 TileLutSilu None None false dims;
                  TsElemLut r_gf1 r_gf1 TileLutSilu None None false dims;
                  TsElemBinary r_gf0 r_gf0 r_uf0 TileBinMul dims;
                  TsElemBinary r_gf1 r_gf1 r_uf1 TileBinMul dims ] in
              let '(ba16, r_st0, r_st1, t_o_l) :=
                if tile_dtype_eqb out_dt TileF32 then (ba15, r_gf0, r_gf1, [])
                else
                  let '(bx0, to0, ro0) := tpb_alloc ba15 "swo0"%string 128%nat [512%nat] out_dt false in
                  let '(bx1, to1, ro1) := tpb_alloc bx0 "swo1"%string 128%nat [512%nat] out_dt false in
                  let bx2 := tpb_emits bx1
                    [ TsElemUnaryExact ro0 r_gf0 (TileUnaryCast out_dt) false dims;
                      TsElemUnaryExact ro1 r_gf1 (TileUnaryCast out_dt) false dims ] in
                  (bx2, ro0, ro1, [to1; to0]) in
              let ba17 := tpb_emits ba16
                [ TsHbmStore (hbm_ref2 out_b out_nm m_base c0 128%nat 512%nat) r_st0 128%nat 512%nat;
                  TsHbmStore (hbm_ref2 out_b out_nm r0_1 c0 128%nat 512%nat) r_st1 128%nat 512%nat ] in
              tpb_frees ba17 (t_o_l ++ [t_uf1; t_uf0; t_gf1; t_gf0])
            else
              let '(ba1, pg0) := tpb_alloc_accum bm_in 0 "pg0"%string 128%nat 512%nat in
              let '(ba2, pu0) := tpb_alloc_accum ba1 1 "pu0"%string 128%nat 512%nat in
              let '(ba3, t_xr0, r_xr0) := tpb_alloc ba2 "xr0"%string 128%nat [128%nat] in_dt false in
              let '(ba4, t_xt0, r_xt0) := tpb_alloc ba3 "xt0"%string 128%nat [128%nat] in_dt false in
              let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
                let k_off := tix_simplify (TixMul ki_e (TixConst 128)) in
                let w_off := tix_simplify (TixMul ki_e (TixConst 512)) in
                let wg_r :=
                  if Nat.eqb k_tiles 1%nat then r_wgs
                  else tile_slice2 r_wgs (TixConst 0) 128%nat w_off 512%nat in
                let wu_r :=
                  if Nat.eqb k_tiles 1%nat then r_wus
                  else tile_slice2 r_wus (TixConst 0) 128%nat w_off 512%nat in
                [ TsHbmLoad r_xr0 (hbm_ref2 xb (buf_var xb) m_base k_off 128%nat 128%nat) 128%nat 128%nat false;
                  TsTranspose 7 "tp_sw0"%string r_xt0 r_xr0 128%nat 128%nat in_dt false;
                  TsContraction 0 pg0 r_xt0 wg_r 128%nat 128%nat 512%nat in_dt am false;
                  TsContraction 1 pu0 r_xt0 wu_r 128%nat 128%nat 512%nat in_dt am false ] in
              let ba5 :=
                if Nat.eqb k_tiles 1%nat then tpb_emits ba4 (k_step (TixConst 0) TamOverwrite)
                else
                  tpb_emit ba4
                    (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
                       (k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string))) in
              let ba6 := tpb_frees ba5 [t_xt0; t_xr0] in
              let '(ba7, t_gf0, r_gf0) := tpb_alloc ba6 "gf0"%string 128%nat [512%nat] TileF32 false in
              let '(ba8, t_uf0, r_uf0) := tpb_alloc ba7 "uf0"%string 128%nat [512%nat] TileF32 false in
              let ba9 := tpb_emits ba8
                [ TsAccumDrain r_gf0 0 (tile_buf_ref_name (tr_id pg0)) 128%nat 512%nat None false;
                  TsAccumDrain r_uf0 1 (tile_buf_ref_name (tr_id pu0)) 128%nat 512%nat None false;
                  TsElemLut r_gf0 r_gf0 TileLutSilu None None false dims;
                  TsElemBinary r_gf0 r_gf0 r_uf0 TileBinMul dims ] in
              let '(ba10, r_st0, t_o_l) :=
                if tile_dtype_eqb out_dt TileF32 then (ba9, r_gf0, [])
                else
                  let '(bx0, to0, ro0) := tpb_alloc ba9 "swo0"%string 128%nat [512%nat] out_dt false in
                  (tpb_emit bx0 (TsElemUnaryExact ro0 r_gf0 (TileUnaryCast out_dt) false dims), ro0, [to0]) in
              let ba11 := tpb_emit ba10 (TsHbmStore (hbm_ref2 out_b out_nm m_base c0 128%nat 512%nat) r_st0 128%nat 512%nat) in
              tpb_frees ba11 (t_o_l ++ [t_uf0; t_gf0]) in
          let bh4 :=
            if Nat.eqb m_groups 1%nat then emit_mg bh3 (TixConst 0)
            else
              let bm1 := emit_mg (tpb_from (tpb_next_tid bh3))
                           (TixMul (TixVar "mg"%string) (TixConst (Z.of_nat (mb_cnt * 128)))) in
              tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bh3 |}
                (TsFor "mg"%string (TixConst 0) (TixConst (Z.of_nat m_groups)) (TixConst 1) TlkParallel
                   (tpb_finish bm1)) in
          tpb_frees bh4 [t_wus; t_wgs] in
        let b_fin :=
          if Nat.eqb n_tiles 1%nat then emit_ni tpb_empty (TixConst 0)
          else
            let bn1 := emit_ni tpb_empty (TixMul (TixVar "ni"%string) (TixConst 512)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := [] |}
              (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_tiles)) (TixConst 1) TlkParallel
                 (tpb_finish bn1)) in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b_fin))
      else
      let tn := Nat.min 512%nat (Z.to_nat inter_n) in
      let n_full := (Z.to_nat inter_n / tn)%nat in
      let n_rem := Nat.modulo (Z.to_nat inter_n) tn in
      let emit_tile (b_in : tp_builder) (rp cp : nat) (r0 c0 : tix_expr) : tp_builder :=
        let dims := Some (rp, cp) in
        let '(b1, pg) := tpb_alloc_accum b_in 0 "pg"%string rp cp in
        let '(b2, pu) := tpb_alloc_accum b1 1 "pu"%string rp cp in
        let '(b3, t_ar, r_ar) := tpb_alloc b2 "xr"%string rp [tk] in_dt false in
        let '(b4, t_at, r_at) := tpb_alloc b3 "xt"%string tk [rp] in_dt false in
        let '(b5, t_bg, r_bg) := tpb_alloc b4 "bg"%string tk [cp] in_dt false in
        let '(b6, t_bu, r_bu) := tpb_alloc b5 "bu"%string tk [cp] in_dt false in
        let k_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
          [ TsHbmLoad r_ar (hbm_ref2 xb (buf_var xb) r0 k0 rp tk) rp tk false;
            TsTranspose 7 "tp_sw"%string r_at r_ar rp tk in_dt false;
            TsHbmLoad r_bg (hbm_ref2 wg (buf_var wg) k0 c0 tk cp) tk cp false;
            TsHbmLoad r_bu (hbm_ref2 wu (buf_var wu) k0 c0 tk cp) tk cp false;
            TsContraction 0 pg r_at r_bg rp tk cp in_dt am false;
            TsContraction 1 pu r_at r_bu rp tk cp in_dt am false ] in
        let b7 :=
          if Nat.eqb k_full 1%nat then tpb_emits b6 (k_step (TixConst 0) TamOverwrite)
          else
            tpb_emit b6
              (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
                 (k_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
        let b8 := tpb_frees b7 [t_bu; t_bg; t_at; t_ar] in
        let b9 :=
          if Nat.eqb k_rem 0%nat then b8
          else
            let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
            let '(bx1, t1, r1) := tpb_alloc b8 "xrk"%string rp [k_rem] in_dt false in
            let '(bx2, t2, r2) := tpb_alloc bx1 "xtk"%string k_rem [rp] in_dt false in
            let '(bx3, t3, r3) := tpb_alloc bx2 "bgk"%string k_rem [cp] in_dt false in
            let '(bx4, t4, r4) := tpb_alloc bx3 "buk"%string k_rem [cp] in_dt false in
            let bx5 := tpb_emits bx4
              [ TsHbmLoad r1 (hbm_ref2 xb (buf_var xb) r0 k_t0 rp k_rem) rp k_rem false;
                TsTranspose 7 "tp_swk"%string r2 r1 rp k_rem in_dt false;
                TsHbmLoad r3 (hbm_ref2 wg (buf_var wg) k_t0 c0 k_rem cp) k_rem cp false;
                TsHbmLoad r4 (hbm_ref2 wu (buf_var wu) k_t0 c0 k_rem cp) k_rem cp false;
                TsContraction 0 pg r2 r3 rp k_rem cp in_dt TamAccum false;
                TsContraction 1 pu r2 r4 rp k_rem cp in_dt TamAccum false ] in
            tpb_frees bx5 [t4; t3; t2; t1] in
        let '(b10, t_gf, r_gf) := tpb_alloc b9 "gf"%string rp [cp] TileF32 false in
        let '(b11, t_uf, r_uf) := tpb_alloc b10 "uf"%string rp [cp] TileF32 false in
        let b12 := tpb_emits b11
          [ TsAccumDrain r_gf 0 (tile_buf_ref_name (tr_id pg)) rp cp None false;
            TsAccumDrain r_uf 1 (tile_buf_ref_name (tr_id pu)) rp cp None false;
            TsElemLut r_gf r_gf TileLutSilu None None false dims;
            TsElemBinary r_gf r_gf r_uf TileBinMul dims ] in
        let '(b13, r_st, t_o_l) :=
          if tile_dtype_eqb out_dt TileF32 then (b12, r_gf, [])
          else
            let '(bx, to, ro) := tpb_alloc b12 "swo"%string rp [cp] out_dt false in
            (tpb_emit bx (TsElemUnaryExact ro r_gf (TileUnaryCast out_dt) false dims), ro, [to]) in
        let b14 := tpb_emit b13 (TsHbmStore (hbm_ref2 out_b out_nm r0 c0 rp cp) r_st rp cp) in
        tpb_frees b14 (t_o_l ++ [t_uf; t_gf]) in
      let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
        let ba :=
          if Nat.eqb n_full 1%nat then emit_tile b_in rp tn r0 (TixConst 0)
          else
            let bn1 := emit_tile (tpb_from (tpb_next_tid b_in)) rp tn r0
                         (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
              (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
                 (tpb_finish bn1)) in
        if Nat.eqb n_rem 0%nat then ba
        else emit_tile ba rp n_rem r0 (TixConst (Z.of_nat (n_full * tn))) in
      let b1 :=
        if Nat.eqb m_full 1%nat then emit_band tpb_empty tm (TixConst 0)
        else
          let bm1 := emit_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
            (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
      let b2 :=
        if Nat.eqb m_rem 0%nat then b1
        else emit_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
      Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b2))
  | Some mm_d =>
      (* 4-stage SwiGLU + DownProj: streams inter_n in chunks of 128 directly into p_down (bank 2)! *)
      if negb (Z.eqb (bc_m mm_d) m && Z.eqb (bc_k mm_d) inter_n &&
               Nat.eqb (bc_lhs_buf mm_d) out_b &&
               contraction_is_plain_gemmb mm_d &&
               Z.eqb (bc_batch mm_d) 1 && Z.eqb (bc_n_q_heads mm_d) 1 &&
               Z.eqb (bc_n_kv_heads mm_d) 1 &&
               floating_format_eqb (bc_rhs_fmt mm_d) (bc_lhs_fmt mm_g) &&
               floating_format_eqb (bc_lhs_fmt mm_d) out_fmt &&
               floating_format_eqb (bc_lhs_fmt mm_d) (bc_rhs_fmt mm_d) &&
               negb (bc_lhs_transposed mm_d) && negb (bc_rhs_transposed mm_d))
      then None else
      let down_n := bc_n mm_d in
      let wd := bc_rhs_buf mm_d in
      let final_ob := bc_out_buf mm_d in
      let? _ := floating_to_tile_dtype caps out_fmt in
      let? final_dt := floating_to_tile_dtype caps (bc_out_fmt mm_d) in
      let out_nm := trn_out_name final_ob false in
      let decls :=
        [mk_hbm_decl_2d xb (buf_var xb) m k in_dt false false;
         mk_hbm_decl_2d wg (buf_var wg) k inter_n in_dt false false;
         mk_hbm_decl_2d wu (buf_var wu) k inter_n in_dt false false;
         mk_hbm_decl_2d wd (buf_var wd) inter_n down_n in_dt false false;
         mk_hbm_decl_2d final_ob out_nm m down_n final_dt true true] in
      let arg_bufs := [xb; wg; wu; wd; final_ob] in
      let wr_bufs := [final_ob] in
      let td_n := Nat.min 512%nat (Z.to_nat down_n) in
      let dn_full := (Z.to_nat down_n / td_n)%nat in
      let dn_rem := Nat.modulo (Z.to_nat down_n) td_n in
      let ti := Nat.min 128%nat (Z.to_nat inter_n) in
      let i_full := (Z.to_nat inter_n / ti)%nat in
      let i_rem := Nat.modulo (Z.to_nat inter_n) ti in
      let elem_b := tile_dtype_bytes in_dt in
      let k_tiles_4 := (Z.to_nat k / 128)%nat in
      let inter_n_nat := Z.to_nat inter_n in
      let inter_chunks := (inter_n_nat / 512)%nat in
      let inter_128 := (inter_n_nat / 128)%nat in
      let down_n_nat := Z.to_nat down_n in
      let n_out_tiles := (down_n_nat / 512)%nat in
      let fast_swiglu_4 :=
        Z.eqb (Z.modulo m 128) 0 &&
        Z.eqb (Z.modulo k 128) 0 && Nat.leb 1%nat k_tiles_4 &&
        Z.eqb (Z.modulo inter_n 512) 0 && Nat.leb 1%nat inter_chunks &&
        Z.eqb (Z.modulo down_n 512) 0 &&
        Nat.leb 1%nat n_out_tiles && Nat.leb n_out_tiles 4%nat &&
        Nat.leb 8%nat (tss_psum_banks sched) &&
        Z.leb (Z.of_nat k_tiles_4 * 128 * elem_b) 32768 in
      let hoist_all_w :=
        tss_hoist_readonly sched &&
        Z.leb (Z.of_nat k_tiles_4 * inter_n * elem_b * 2 +
               Z.of_nat inter_128 * down_n * elem_b) 152000 in
      let hoist_all3 :=
        tss_hoist_readonly sched && Nat.ltb 1%nat m_full &&
        Nat.eqb k_full 1%nat && Nat.eqb k_rem 0%nat &&
        Nat.eqb i_full 1%nat && Nat.eqb i_rem 0%nat &&
        Nat.eqb dn_full 1%nat && Nat.eqb dn_rem 0%nat in
      let hoist_wd_strip :=
        tss_hoist_readonly sched && negb hoist_all3 && Nat.ltb 1%nat m_full &&
        Nat.ltb 1%nat i_full && Nat.eqb i_rem 0%nat && Nat.eqb ti 128%nat &&
        Nat.eqb dn_full 1%nat && Nat.eqb dn_rem 0%nat &&
        Nat.leb td_n 512%nat && Z.leb (Z.of_nat i_full * 512 * 2) 65536 in
      if hoist_all3 then
        (* Hoist all 3 read-only weights (W_gate, W_up, W_down) outside the M-loop! *)
        let '(bh1, t_bg_h, r_bg_h) := tpb_alloc tpb_empty "wg_h"%string tk [ti] in_dt false in
        let '(bh2, t_bu_h, r_bu_h) := tpb_alloc bh1 "wu_h"%string tk [ti] in_dt false in
        let '(bh3, t_wd_h, r_wd_h) := tpb_alloc bh2 "wd_h"%string ti [td_n] in_dt false in
        let bh4 := tpb_emits bh3
          [ TsHbmLoad r_bg_h (hbm_ref2 wg (buf_var wg) (TixConst 0) (TixConst 0) tk ti) tk ti false;
            TsHbmLoad r_bu_h (hbm_ref2 wu (buf_var wu) (TixConst 0) (TixConst 0) tk ti) tk ti false;
            TsHbmLoad r_wd_h (hbm_ref2 wd (buf_var wd) (TixConst 0) (TixConst 0) ti td_n) ti td_n false ] in
        let emit_m_hoisted (bm_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
          let dims_i := Some (rp, ti) in
          let '(ba1, pg) := tpb_alloc_accum bm_in 0 "pg"%string rp ti in
          let '(ba2, pu) := tpb_alloc_accum ba1 1 "pu"%string rp ti in
          let '(ba3, pd) := tpb_alloc_accum ba2 2 "pd"%string rp td_n in
          let '(ba4, t_ar, r_ar) := tpb_alloc ba3 "xr"%string rp [tk] in_dt false in
          let '(ba5, t_at, r_at) := tpb_alloc ba4 "xt"%string tk [rp] in_dt false in
          let '(ba6, t_gf, r_gf) := tpb_alloc ba5 "gf"%string rp [ti] TileF32 false in
          let '(ba7, t_uf, r_uf) := tpb_alloc ba6 "uf"%string rp [ti] TileF32 false in
          let ba8 := tpb_emits ba7
            [ TsHbmLoad r_ar (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp tk) rp tk false;
              TsTranspose 7 "tp_s4"%string r_at r_ar rp tk in_dt false;
              TsContraction 0 pg r_at r_bg_h rp tk ti in_dt TamOverwrite false;
              TsContraction 1 pu r_at r_bu_h rp tk ti in_dt TamOverwrite false;
              TsAccumDrain r_gf 0 (tile_buf_ref_name (tr_id pg)) rp ti None false;
              TsAccumDrain r_uf 1 (tile_buf_ref_name (tr_id pu)) rp ti None false;
              TsElemLut r_gf r_gf TileLutSilu None None false dims_i;
              TsElemBinary r_gf r_gf r_uf TileBinMul dims_i ] in
          let '(ba9, r_act, t_ac_l) :=
            if tile_dtype_eqb in_dt TileF32 then (ba8, r_gf, [])
            else
              let '(bx, ta, ra) := tpb_alloc ba8 "act"%string rp [ti] in_dt false in
              (tpb_emit bx (TsElemUnaryExact ra r_gf (TileUnaryCast in_dt) false dims_i), ra, [ta]) in
          let '(ba10, t_at2, r_at2) := tpb_alloc ba9 "act_t"%string ti [rp] in_dt false in
          let '(ba11, t_co, r_co) := tpb_alloc ba10 "d_o"%string rp [td_n] final_dt false in
          let ba12 := tpb_emits ba11
            [ TsTranspose 6 "tp_act"%string r_at2 r_act rp ti in_dt false;
              TsContraction 2 pd r_at2 r_wd_h rp ti td_n in_dt TamOverwrite false;
              TsAccumDrain r_co 2 (tile_buf_ref_name (tr_id pd)) rp td_n None false;
              TsHbmStore (hbm_ref2 final_ob out_nm r0 (TixConst 0) rp td_n) r_co rp td_n ] in
          tpb_frees ba12 ([t_co; t_at2] ++ t_ac_l ++ [t_uf; t_gf; t_at; t_ar]) in
        let bm1 := emit_m_hoisted (tpb_from (tpb_next_tid bh4)) tm
                     (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
        let bh5 := tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bh4 |}
          (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
             (tpb_finish bm1)) in
        let bh6 :=
          if Nat.eqb m_rem 0%nat then bh5
          else emit_m_hoisted bh5 m_rem (TixConst (Z.of_nat (m_full * tm))) in
        let bh7 := tpb_frees bh6 [t_wd_h; t_bu_h; t_bg_h] in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish bh7))
      else if fast_swiglu_4 then
        (* Roofline 4-stage SwiGLU + DownProj:
           - Single-pass inter_n in 512-wide chunks (computes SiLU(X@W_gate)*(X@W_up) ONCE
             and feeds all n_out_tiles PSUM banks 0..n_out_tiles-1 simultaneously!)
           - Pre-transposes X[mi, :] ONCE per M-tile into x_t_all (128, k_tiles*128)
           - Hoists W_gate, W_up, W_down ONCE across all M-tiles when total <= 152 KB/p!
           - Zero allocs inside ic/ki loops so T1 peels both ki=0 and ic=0! *)
        let '(b_pre_4, w_hoist_opt) :=
          if hoist_all_w then
            let '(bh1, t_wga, r_wga) := tpb_alloc tpb_empty "w_gate_all"%string 128%nat [(k_tiles_4 * inter_n_nat)%nat] in_dt false in
            let '(bh2, t_wua, r_wua) := tpb_alloc bh1 "w_up_all"%string 128%nat [(k_tiles_4 * inter_n_nat)%nat] in_dt false in
            let '(bh3, t_wda, r_wda) := tpb_alloc bh2 "w_down_all"%string 128%nat [(inter_128 * down_n_nat)%nat] in_dt false in
            let bh4 :=
              if Nat.eqb k_tiles_4 1%nat then
                tpb_emits bh3
                  [ TsHbmLoad r_wga (hbm_ref2 wg (buf_var wg) (TixConst 0) (TixConst 0) 128%nat inter_n_nat) 128%nat inter_n_nat false;
                    TsHbmLoad r_wua (hbm_ref2 wu (buf_var wu) (TixConst 0) (TixConst 0) 128%nat inter_n_nat) 128%nat inter_n_nat false ]
              else
                let kh_r := TixMul (TixVar "kh"%string) (TixConst 128) in
                let kh_c := TixMul (TixVar "kh"%string) (TixConst inter_n) in
                tpb_emit bh3
                  (TsFor "kh"%string (TixConst 0) (TixConst (Z.of_nat k_tiles_4)) (TixConst 1) TlkParallel
                     [ TsHbmLoad (tile_slice2 r_wga (TixConst 0) 128%nat kh_c inter_n_nat)
                         (hbm_ref2 wg (buf_var wg) kh_r (TixConst 0) 128%nat inter_n_nat) 128%nat inter_n_nat false;
                       TsHbmLoad (tile_slice2 r_wua (TixConst 0) 128%nat kh_c inter_n_nat)
                         (hbm_ref2 wu (buf_var wu) kh_r (TixConst 0) 128%nat inter_n_nat) 128%nat inter_n_nat false ]) in
            let ih_r := TixMul (TixVar "ih"%string) (TixConst 128) in
            let ih_c := TixMul (TixVar "ih"%string) (TixConst down_n) in
            let bh5 := tpb_emit bh4
              (TsFor "ih"%string (TixConst 0) (TixConst (Z.of_nat inter_128)) (TixConst 1) TlkParallel
                 [ TsHbmLoad (tile_slice2 r_wda (TixConst 0) 128%nat ih_c down_n_nat)
                     (hbm_ref2 wd (buf_var wd) ih_r (TixConst 0) 128%nat down_n_nat) 128%nat down_n_nat false ]) in
            (bh5, Some (t_wga, r_wga, t_wua, r_wua, t_wda, r_wda))
          else (tpb_empty, None) in
        let emit_mi_4 (bm_in : tp_builder) (r0 : tix_expr) : tp_builder :=
          let dims_512 := Some (128%nat, 512%nat) in
          (* Pre-load and pre-transpose X[r0, :] ONCE into x_t_all (128, k_tiles_4 * 128) *)
          let '(ba1, t_xta, r_xta) := tpb_alloc bm_in "x_t_all"%string 128%nat [(k_tiles_4 * 128)%nat] in_dt false in
          let '(ba2, t_xr, r_xr) := tpb_alloc ba1 "x_raw"%string 128%nat [128%nat] in_dt false in
          let ba3 :=
            if Nat.eqb k_tiles_4 1%nat then
              tpb_emits ba2
                [ TsHbmLoad r_xr (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) 128%nat 128%nat) 128%nat 128%nat false;
                  TsTranspose 7 "tp_x4"%string r_xta r_xr 128%nat 128%nat in_dt false ]
            else
              let kx_off := TixMul (TixVar "kx"%string) (TixConst 128) in
              tpb_emit ba2
                (TsFor "kx"%string (TixConst 0) (TixConst (Z.of_nat k_tiles_4)) (TixConst 1) TlkParallel
                   [ TsHbmLoad r_xr (hbm_ref2 xb (buf_var xb) r0 kx_off 128%nat 128%nat) 128%nat 128%nat false;
                     TsTranspose 7 "tp_x4"%string (tile_slice2 r_xta (TixConst 0) 128%nat kx_off 128%nat)
                       r_xr 128%nat 128%nat in_dt false ]) in
          let ba4 := tpb_free ba3 t_xr in
          (* Allocate down accumulators on banks 0..n_out_tiles-1, gate on bank 4, up on bank 5 *)
          let fix alloc_down_accs (idx rem : nat) (b : tp_builder)
              : tp_builder * list (nat * Z * tile_ref) :=
            match rem with
            | O => (b, [])
            | S r' =>
                let bk := Z.of_nat idx in
                let '(b', ar) := tpb_alloc_accum b bk (String.append "p_down_" (nat_to_string idx)) 128%nat 512%nat in
                let '(b_end, rest) := alloc_down_accs (S idx) r' b' in
                (b_end, (idx, bk, ar) :: rest)
            end in
          let '(ba5, down_accs) := alloc_down_accs 0%nat n_out_tiles ba4 in
          let '(ba6, gate_p) := tpb_alloc_accum ba5 4 "p_gate"%string 128%nat 512%nat in
          let '(ba7, up_p) := tpb_alloc_accum ba6 5 "p_up"%string 128%nat 512%nat in
          (* Allocate ic-loop working SBUF tiles outside ic so T1 peels both ki=0 and ic=0 *)
          let '(ba8, t_gf, r_gf) := tpb_alloc ba7 "gate_f"%string 128%nat [512%nat] TileF32 false in
          let '(ba9, t_uf, r_uf) := tpb_alloc ba8 "up_f"%string 128%nat [512%nat] TileF32 false in
          let '(ba10, r_hid, t_hid_l) :=
            if tile_dtype_eqb in_dt TileF32 then (ba9, r_gf, [])
            else
              let '(bx, th, rh) := tpb_alloc ba9 "hid_bf"%string 128%nat [512%nat] in_dt false in
              (bx, rh, [th]) in
          let '(ba12, t_ht, r_ht) := tpb_alloc ba10 "hid_t"%string 128%nat [128%nat] in_dt false in
          let '(ba13, w_tmp_opt) :=
            match w_hoist_opt with
            | Some _ => (ba12, None)
            | None =>
                let '(bw1, t_wgt, r_wgt) := tpb_alloc ba12 "wg_t"%string 128%nat [512%nat] in_dt false in
                let '(bw2, t_wut, r_wut) := tpb_alloc bw1 "wu_t"%string 128%nat [512%nat] in_dt false in
                let '(bw3, t_wdt, r_wdt) := tpb_alloc bw2 "wd_t"%string 128%nat [512%nat] in_dt false in
                (bw3, Some (t_wgt, r_wgt, t_wut, r_wut, t_wdt, r_wdt))
            end in
          let emit_ic_step (ic_e : tix_expr) (dam0 : tile_acc_mode) : list tile_stmt :=
            let ic_512 := tix_simplify (TixMul ic_e (TixConst 512)) in
            let k_step (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
              let x_sl :=
                if Nat.eqb k_tiles_4 1%nat then r_xta
                else tile_slice2 r_xta (TixConst 0) 128%nat (tix_simplify (TixMul ki_e (TixConst 128))) 128%nat in
              match w_hoist_opt, w_tmp_opt with
              | Some (_, r_wga, _, r_wua, _, _), _ =>
                  let w_off := tix_simplify (TixAdd (TixMul ki_e (TixConst inter_n)) ic_512) in
                  let wg_sl := tile_slice2 r_wga (TixConst 0) 128%nat w_off 512%nat in
                  let wu_sl := tile_slice2 r_wua (TixConst 0) 128%nat w_off 512%nat in
                  [ TsContraction 4 gate_p x_sl wg_sl 128%nat 128%nat 512%nat in_dt am false;
                    TsContraction 5 up_p x_sl wu_sl 128%nat 128%nat 512%nat in_dt am false ]
              | None, Some (_, r_wgt, _, r_wut, _, _) =>
                  let k_row := tix_simplify (TixMul ki_e (TixConst 128)) in
                  [ TsHbmLoad r_wgt (hbm_ref2 wg (buf_var wg) k_row ic_512 128%nat 512%nat) 128%nat 512%nat false;
                    TsHbmLoad r_wut (hbm_ref2 wu (buf_var wu) k_row ic_512 128%nat 512%nat) 128%nat 512%nat false;
                    TsContraction 4 gate_p x_sl r_wgt 128%nat 128%nat 512%nat in_dt am false;
                    TsContraction 5 up_p x_sl r_wut 128%nat 128%nat 512%nat in_dt am false ]
              | None, None => []
              end in
            let k_stmts :=
              if Nat.eqb k_tiles_4 1%nat then k_step (TixConst 0) TamOverwrite
              else
                [ TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_tiles_4)) (TixConst 1) TlkReduce
                    (k_step (TixVar "ki"%string) (TamOnLoopIv "ki"%string)) ] in
            let act_stmts :=
              [ TsAccumDrain r_gf 4 (tile_buf_ref_name (tr_id gate_p)) 128%nat 512%nat None false;
                TsAccumDrain r_uf 5 (tile_buf_ref_name (tr_id up_p)) 128%nat 512%nat None true;
                TsElemLut r_gf r_gf TileLutSilu None None false dims_512;
                TsElemBinary r_gf r_gf r_uf TileBinMul dims_512 ] ++
              (if tile_dtype_eqb in_dt TileF32 then []
               else [ TsElemUnaryExact r_hid r_gf (TileUnaryCast in_dt) false dims_512 ]) in
            let emit_sub (s : nat) : list tile_stmt :=
              let s_am := if Nat.eqb s 0%nat then dam0 else TamAccum in
              let s_off := TixConst (Z.of_nat (s * 128)) in
              let prep :=
                [ TsTranspose 7 "tp_hid"%string r_ht
                    (tile_slice2 r_hid (TixConst 0) 128%nat s_off 128%nat)
                    128%nat 128%nat in_dt false ] in
              let down_mms :=
                flat_map (fun '(no, bk, d_acc) =>
                  match w_hoist_opt, w_tmp_opt with
                  | Some (_, _, _, _, _, r_wda), _ =>
                      let wd_off :=
                        tix_simplify
                          (TixAdd (TixMul ic_e (TixConst (4 * down_n)))
                                  (TixConst (Z.of_nat s * down_n + Z.of_nat no * 512))) in
                      let wd_sl := tile_slice2 r_wda (TixConst 0) 128%nat wd_off 512%nat in
                      [ TsContraction bk d_acc r_ht wd_sl 128%nat 128%nat 512%nat in_dt s_am false ]
                  | None, Some (_, _, _, _, _, r_wdt) =>
                      let i_row := tix_simplify (TixAdd ic_512 s_off) in
                      [ TsHbmLoad r_wdt (hbm_ref2 wd (buf_var wd) i_row (TixConst (Z.of_nat (no * 512))) 128%nat 512%nat) 128%nat 512%nat false;
                        TsContraction bk d_acc r_ht r_wdt 128%nat 128%nat 512%nat in_dt s_am false ]
                  | None, None => []
                  end) down_accs in
              prep ++ down_mms in
            k_stmts ++ act_stmts ++ flat_map emit_sub [0%nat; 1%nat; 2%nat; 3%nat] in
          let ba14 :=
            if Nat.eqb inter_chunks 1%nat then
              tpb_emits ba13 (emit_ic_step (TixConst 0) TamOverwrite)
            else
              tpb_emit ba13
                (TsFor "ic"%string (TixConst 0) (TixConst (Z.of_nat inter_chunks)) (TixConst 1) TlkReduce
                   (emit_ic_step (TixVar "ic"%string) (TamOnLoopIv "ic"%string))) in
          let w_tmp_frees :=
            match w_tmp_opt with
            | Some (t_wgt, _, t_wut, _, t_wdt, _) => [t_wdt; t_wut; t_wgt]
            | None => []
            end in
          let ba15 := tpb_frees ba14 (w_tmp_frees ++ [t_ht] ++ t_hid_l ++ [t_uf; t_gf; t_xta]) in
          let '(ba16, t_os, r_os) := tpb_alloc ba15 "out_s"%string 128%nat [down_n_nat] final_dt false in
          let drain_down :=
            map (fun '(no, bk, d_acc) =>
              let dst :=
                if Nat.eqb n_out_tiles 1%nat then r_os
                else tile_slice2 r_os (TixConst 0) 128%nat (TixConst (Z.of_nat (no * 512))) 512%nat in
              let use_se := Nat.ltb 1%nat n_out_tiles && Nat.leb (n_out_tiles / 2)%nat no in
              TsAccumDrain dst bk (tile_buf_ref_name (tr_id d_acc)) 128%nat 512%nat None use_se) down_accs in
          let ba17 := tpb_emits ba16
            (drain_down ++
             [ TsHbmStore (hbm_ref2 final_ob out_nm r0 (TixConst 0) 128%nat down_n_nat) r_os 128%nat down_n_nat ]) in
          tpb_free ba17 t_os in
        let b_m4 :=
          if Nat.eqb m_full 1%nat then emit_mi_4 b_pre_4 (TixConst 0)
          else
            let bm1 := emit_mi_4 (tpb_from (tpb_next_tid b_pre_4))
                         (TixMul (TixVar "mi"%string) (TixConst 128)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b_pre_4 |}
              (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
                 (tpb_finish bm1)) in
        let b_fin4 :=
          match w_hoist_opt with
          | Some (t_wga, _, t_wua, _, t_wda, _) => tpb_frees b_m4 [t_wda; t_wua; t_wga]
          | None => b_m4
          end in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b_fin4))
      else
      let '(b_pre, wd_strip_opt) :=
        if hoist_wd_strip then
          let wd_pad_n := if Nat.ltb 128%nat td_n then 512%nat else td_n in
          let '(bs1, t_wds, r_wds) := tpb_alloc_named tpb_empty "w_down_strip"%string 128%nat [i_full; wd_pad_n] in_dt false in
          let bs2 := tpb_emit bs1
            (TsFor "ii_h"%string (TixConst 0) (TixConst (Z.of_nat i_full)) (TixConst 1) TlkParallel
               [ TsHbmLoad (tile_slice3_mid r_wds 128%nat (TixVar "ii_h"%string) td_n)
                   (hbm_ref2 wd (buf_var wd) (TixMul (TixVar "ii_h"%string) (TixConst 128)) (TixConst 0) 128%nat td_n)
                   128%nat td_n false ]) in
          (bs2, Some (t_wds, r_wds))
        else (tpb_empty, None) in
      let emit_down_tile (b_in : tp_builder) (rp cp : nat) (r0 c0 : tix_expr) : tp_builder :=
        let '(b1, pd) := tpb_alloc_accum b_in 2 "pd"%string rp cp in
        let emit_inter_step (bi_in : tp_builder) (ip : nat) (i0 : tix_expr) (dam : tile_acc_mode) (use_wd_strip : bool) : tp_builder :=
          let dims_i := Some (rp, ip) in
          let '(ba1, pg) := tpb_alloc_accum bi_in 0 "pg"%string rp ip in
          let '(ba2, pu) := tpb_alloc_accum ba1 1 "pu"%string rp ip in
          let '(ba3, t_ar, r_ar) := tpb_alloc ba2 "xr"%string rp [tk] in_dt false in
          let '(ba4, t_at, r_at) := tpb_alloc ba3 "xt"%string tk [rp] in_dt false in
          let '(ba5, t_bg, r_bg) := tpb_alloc ba4 "bg"%string tk [ip] in_dt false in
          let '(ba6, t_bu, r_bu) := tpb_alloc ba5 "bu"%string tk [ip] in_dt false in
          let k_step (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
            [ TsHbmLoad r_ar (hbm_ref2 xb (buf_var xb) r0 k0 rp tk) rp tk false;
              TsTranspose 7 "tp_s4"%string r_at r_ar rp tk in_dt false;
              TsHbmLoad r_bg (hbm_ref2 wg (buf_var wg) k0 i0 tk ip) tk ip false;
              TsHbmLoad r_bu (hbm_ref2 wu (buf_var wu) k0 i0 tk ip) tk ip false;
              TsContraction 0 pg r_at r_bg rp tk ip in_dt am false;
              TsContraction 1 pu r_at r_bu rp tk ip in_dt am false ] in
          let ba7 :=
            if Nat.eqb k_full 1%nat then tpb_emits ba6 (k_step (TixConst 0) TamOverwrite)
            else
              tpb_emit ba6
                (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
                   (k_step (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
          let ba8 := tpb_frees ba7 [t_bu; t_bg; t_at; t_ar] in
          let ba9 :=
            if Nat.eqb k_rem 0%nat then ba8
            else
              let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
              let '(bx1, t1, r1) := tpb_alloc ba8 "xrk"%string rp [k_rem] in_dt false in
              let '(bx2, t2, r2) := tpb_alloc bx1 "xtk"%string k_rem [rp] in_dt false in
              let '(bx3, t3, r3) := tpb_alloc bx2 "bgk"%string k_rem [ip] in_dt false in
              let '(bx4, t4, r4) := tpb_alloc bx3 "buk"%string k_rem [ip] in_dt false in
              let bx5 := tpb_emits bx4
                [ TsHbmLoad r1 (hbm_ref2 xb (buf_var xb) r0 k_t0 rp k_rem) rp k_rem false;
                  TsTranspose 7 "tp_s4k"%string r2 r1 rp k_rem in_dt false;
                  TsHbmLoad r3 (hbm_ref2 wg (buf_var wg) k_t0 i0 k_rem ip) k_rem ip false;
                  TsHbmLoad r4 (hbm_ref2 wu (buf_var wu) k_t0 i0 k_rem ip) k_rem ip false;
                  TsContraction 0 pg r2 r3 rp k_rem ip in_dt TamAccum false;
                  TsContraction 1 pu r2 r4 rp k_rem ip in_dt TamAccum false ] in
              tpb_frees bx5 [t4; t3; t2; t1] in
          let '(ba10, t_gf, r_gf) := tpb_alloc ba9 "gf"%string rp [ip] TileF32 false in
          let '(ba11, t_uf, r_uf) := tpb_alloc ba10 "uf"%string rp [ip] TileF32 false in
          let ba12 := tpb_emits ba11
            [ TsAccumDrain r_gf 0 (tile_buf_ref_name (tr_id pg)) rp ip None false;
              TsAccumDrain r_uf 1 (tile_buf_ref_name (tr_id pu)) rp ip None false;
              TsElemLut r_gf r_gf TileLutSilu None None false dims_i;
              TsElemBinary r_gf r_gf r_uf TileBinMul dims_i ] in
          let '(ba13, r_act, t_ac_l) :=
            if tile_dtype_eqb in_dt TileF32 then (ba12, r_gf, [])
            else
              let '(bx, ta, ra) := tpb_alloc ba12 "act"%string rp [ip] in_dt false in
              (tpb_emit bx (TsElemUnaryExact ra r_gf (TileUnaryCast in_dt) false dims_i), ra, [ta]) in
          let '(ba14, t_at2, r_at2) := tpb_alloc ba13 "act_t"%string ip [rp] in_dt false in
          let '(ba16, wd_frees) :=
            match wd_strip_opt with
            | Some (_, r_wds) =>
                if use_wd_strip then
                  let r_wd_use := tile_slice3_mid r_wds 128%nat (TixVar "ii"%string) cp in
                  let bx := tpb_emits ba14
                    [ TsTranspose 6 "tp_act"%string r_at2 r_act rp ip in_dt false;
                      TsContraction 2 pd r_at2 r_wd_use rp ip cp in_dt dam false ] in
                  (bx, [])
                else
                  let '(ba15, t_bd, r_bd) := tpb_alloc ba14 "wd_t"%string ip [cp] in_dt false in
                  let bx := tpb_emits ba15
                    [ TsTranspose 6 "tp_act"%string r_at2 r_act rp ip in_dt false;
                      TsHbmLoad r_bd (hbm_ref2 wd (buf_var wd) i0 c0 ip cp) ip cp false;
                      TsContraction 2 pd r_at2 r_bd rp ip cp in_dt dam false ] in
                  (bx, [t_bd])
            | None =>
                let '(ba15, t_bd, r_bd) := tpb_alloc ba14 "wd_t"%string ip [cp] in_dt false in
                let bx := tpb_emits ba15
                  [ TsTranspose 6 "tp_act"%string r_at2 r_act rp ip in_dt false;
                    TsHbmLoad r_bd (hbm_ref2 wd (buf_var wd) i0 c0 ip cp) ip cp false;
                    TsContraction 2 pd r_at2 r_bd rp ip cp in_dt dam false ] in
                (bx, [t_bd])
            end in
          tpb_frees ba16 (wd_frees ++ [t_at2] ++ t_ac_l ++ [t_uf; t_gf]) in
        let b2 :=
          if Nat.eqb i_full 1%nat then emit_inter_step b1 ti (TixConst 0) TamOverwrite false
          else
            let bi1 := emit_inter_step (tpb_from (tpb_next_tid b1)) ti
                         (TixMul (TixVar "ii"%string) (TixConst (Z.of_nat ti))) (TamOnLoopIv "ii"%string) true in
            tpb_emit {| tpb_next_tid := tpb_next_tid bi1; tpb_stmts_rev := tpb_stmts_rev b1 |}
              (TsFor "ii"%string (TixConst 0) (TixConst (Z.of_nat i_full)) (TixConst 1) TlkReduce
                 (tpb_finish bi1)) in
        let b3 :=
          if Nat.eqb i_rem 0%nat then b2
          else emit_inter_step b2 i_rem (TixConst (Z.of_nat (i_full * ti))) TamAccum false in
        let '(b4, t_co, r_co) := tpb_alloc b3 "d_o"%string rp [cp] final_dt false in
        let b5 := tpb_emits b4
          [ TsAccumDrain r_co 2 (tile_buf_ref_name (tr_id pd)) rp cp None false;
            TsHbmStore (hbm_ref2 final_ob out_nm r0 c0 rp cp) r_co rp cp ] in
        tpb_free b5 t_co in
      let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
        let ba :=
          if Nat.eqb dn_full 1%nat then emit_down_tile b_in rp td_n r0 (TixConst 0)
          else
            let bn1 := emit_down_tile (tpb_from (tpb_next_tid b_in)) rp td_n r0
                         (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat td_n))) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev b_in |}
              (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat dn_full)) (TixConst 1) TlkParallel
                 (tpb_finish bn1)) in
        if Nat.eqb dn_rem 0%nat then ba
        else emit_down_tile ba rp dn_rem r0 (TixConst (Z.of_nat (dn_full * td_n))) in
      let b1 :=
        if Nat.eqb m_full 1%nat then emit_band b_pre tm (TixConst 0)
        else
          let bm1 := emit_band (tpb_from (tpb_next_tid b_pre)) tm
                       (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b_pre |}
            (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
      let b2 :=
        if Nat.eqb m_rem 0%nat then b1
        else emit_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
      let b3 :=
        match wd_strip_opt with
        | Some (t_wds, _) => tpb_free b2 t_wds
        | None => b2
        end in
      Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b3))
  end.

(** Family 6: [[gemm_w, gemm_a, gemm_b_add]] ([fused_lora]).
    Computes [mid = X @ A] once per M-band, then accumulates [mid @ B] directly
    into the same PSUM bank as [X @ W] — zero HBM traffic for [t_base] or [t_mid]! *)
Definition lower_trn_fused_lora
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (mm_w mm_a mm_b : bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm_w in
  let k := bc_k mm_w in
  let n := bc_n mm_w in
  let rank := bc_n mm_a in
  let rank_n := Z.to_nat rank in
  let xb := bc_lhs_buf mm_w in
  let wb := bc_rhs_buf mm_w in
  let ab := bc_rhs_buf mm_a in
  let bb := bc_rhs_buf mm_b in
  let ob := bc_out_buf mm_b in
  if negb (Z.eqb (bc_m mm_a) m && Z.eqb (bc_k mm_a) k &&
           Z.eqb (bc_m mm_b) m && Z.eqb (bc_n mm_b) n && Z.eqb (bc_k mm_b) rank &&
           Nat.eqb (bc_lhs_buf mm_a) xb && Nat.eqb (bc_lhs_buf mm_b) (bc_out_buf mm_a) &&
           negb (Nat.eqb (bc_out_buf mm_w) (bc_out_buf mm_a)) &&
           (match bc_add_buf mm_b, bc_add_fmt mm_b with
            | Some tb, Some tf => Nat.eqb tb (bc_out_buf mm_w) && floating_format_eqb tf (bc_out_fmt mm_w)
            | _, _ => false
            end) &&
           contraction_is_plain_gemmb mm_w && contraction_is_plain_gemmb mm_a &&
           negb (bc_causal mm_b) &&
           (match bc_scale_raw mm_b, bc_bias_buf mm_b with None, None => true | _, _ => false end) &&
           bound_epilogue_act_eqb (bc_epilogue mm_b) EpiNone &&
           Nat.leb rank_n 128%nat &&
           Z.eqb (bc_batch mm_w) 1 && Z.eqb (bc_n_q_heads mm_w) 1 && Z.eqb (bc_n_kv_heads mm_w) 1 &&
           Z.eqb (bc_batch mm_a) 1 && Z.eqb (bc_n_q_heads mm_a) 1 && Z.eqb (bc_n_kv_heads mm_a) 1 &&
           Z.eqb (bc_batch mm_b) 1 && Z.eqb (bc_n_q_heads mm_b) 1 && Z.eqb (bc_n_kv_heads mm_b) 1 &&
           floating_format_eqb (bc_lhs_fmt mm_w) (bc_rhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_a) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_rhs_fmt mm_a) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_b) (bc_out_fmt mm_a) &&
           floating_format_eqb (bc_rhs_fmt mm_b) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_b) (bc_rhs_fmt mm_b) &&
           negb (bc_lhs_transposed mm_w) && negb (bc_rhs_transposed mm_w) &&
           negb (bc_lhs_transposed mm_a) && negb (bc_rhs_transposed mm_a) &&
           negb (bc_lhs_transposed mm_b) && negb (bc_rhs_transposed mm_b))
  then None else
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm_w) in
  if negb (tile_dtype_is_trn_contractionb in_dt) then None else
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_w) in
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_a) in
  let? out_dt := floating_to_tile_dtype caps (bc_out_fmt mm_b) in
  let out_nm := trn_out_name ob false in
  let decls :=
    [mk_hbm_decl_2d xb (buf_var xb) m k in_dt false false;
     mk_hbm_decl_2d wb (buf_var wb) k n in_dt false false;
     mk_hbm_decl_2d ab (buf_var ab) k rank in_dt false false;
     mk_hbm_decl_2d bb (buf_var bb) rank n in_dt false false;
     mk_hbm_decl_2d ob out_nm m n out_dt true true] in
  let arg_bufs := [xb; wb; ab; bb; ob] in
  let wr_bufs := [ob] in
  let k_n := Z.to_nat k in
  let k_tiles := (k_n / 128)%nat in
  let n_n := Z.to_nat n in
  let elem_b := tile_dtype_bytes in_dt in
  let fast_lora :=
    Z.eqb (Z.modulo m 128) 0 && Z.eqb (Z.modulo n 512) 0 && Z.eqb (Z.modulo k 128) 0 &&
    Nat.leb 1%nat k_tiles && Z.leb (Z.of_nat k_tiles * 128 * elem_b) 32768 in
  if fast_lora then
    (* Roofline fused LoRA: pre-transposes X[mi,:] ONCE into x_t_all (128, k_tiles*128)
       (eliminates 9x X DMA+transpose!), hoists A when small, computes mid_t ONCE,
       and groups up to 4 N-tiles on PSUM banks 0..3 with dual-engine drain! *)
    let m_tiles := (Z.to_nat m / 128)%nat in
    let nb_cnt :=
      if Nat.leb 4%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 2048) 0 then 4%nat
      else if Nat.leb 2%nat (tss_psum_banks sched) && Z.eqb (Z.modulo n 1024) 0 then 2%nat
      else 1%nat in
    let n_groups := (n_n / (nb_cnt * 512))%nat in
    let hoist_a := Z.leb (Z.of_nat k_tiles * rank * elem_b) 16384 in
    let '(b_a0, a_all_opt) :=
      if hoist_a then
        let '(ba1, t_aa, r_aa) := tpb_alloc tpb_empty "a_all"%string 128%nat [(k_tiles * rank_n)%nat] in_dt false in
        let ba2 :=
          if Nat.eqb k_tiles 1%nat then
            tpb_emit ba1 (TsHbmLoad r_aa (hbm_ref2 ab (buf_var ab) (TixConst 0) (TixConst 0) 128%nat rank_n) 128%nat rank_n false)
          else
            let ka_k := TixMul (TixVar "kah"%string) (TixConst 128) in
            let ka_c := TixMul (TixVar "kah"%string) (TixConst rank) in
            tpb_emit ba1
              (TsFor "kah"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
                 [ TsHbmLoad (tile_slice2 r_aa (TixConst 0) 128%nat ka_c rank_n)
                     (hbm_ref2 ab (buf_var ab) ka_k (TixConst 0) 128%nat rank_n) 128%nat rank_n false ]) in
        (ba2, Some (t_aa, r_aa))
      else (tpb_empty, None) in
    let emit_fast_mi (b_in : tp_builder) (r0 : tix_expr) : tp_builder :=
      (* Pre-load & transpose X[r0..r0+128, :] ONCE into x_t_all *)
      let '(ba0, t_xt_all, r_xt_all) := tpb_alloc b_in "x_t_all"%string 128%nat [(k_tiles * 128)%nat] in_dt false in
      let '(ba1, t_xr, r_xr) := tpb_alloc ba0 "x_r"%string 128%nat [128%nat] in_dt false in
      let ba2 :=
        if Nat.eqb k_tiles 1%nat then
          tpb_emits ba1
            [ TsHbmLoad r_xr (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) 128%nat 128%nat) 128%nat 128%nat false;
              TsTranspose 7 "tp_lx"%string r_xt_all r_xr 128%nat 128%nat in_dt false ]
        else
          let kx_off := TixMul (TixVar "kx"%string) (TixConst 128) in
          tpb_emit ba1
            (TsFor "kx"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkParallel
               [ TsHbmLoad r_xr (hbm_ref2 xb (buf_var xb) r0 kx_off 128%nat 128%nat) 128%nat 128%nat false;
                 TsTranspose 7 "tp_lx"%string (tile_slice2 r_xt_all (TixConst 0) 128%nat kx_off 128%nat)
                   r_xr 128%nat 128%nat in_dt false ]) in
      let ba3 := tpb_free ba2 t_xr in
      (* Step 1: mid = X @ A on bank 0 -> mid_t (rank_n, 128) *)
      let '(ba4, pa) := tpb_alloc_accum ba3 0 "pa"%string 128%nat rank_n in
      let '(ba5, a_tmp_opt) :=
        match a_all_opt with
        | Some _ => (ba4, None)
        | None =>
            let '(bx, t_a, r_a) := tpb_alloc ba4 "lr_a"%string 128%nat [rank_n] in_dt false in
            (bx, Some (t_a, r_a))
        end in
      let k_step_a (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
        let k_off := tix_simplify (TixMul ki_e (TixConst 128)) in
        let lhs_r :=
          if Nat.eqb k_tiles 1%nat then r_xt_all
          else tile_slice2 r_xt_all (TixConst 0) 128%nat k_off 128%nat in
        match a_all_opt, a_tmp_opt with
        | Some (_, r_aa), _ =>
            let rhs_r :=
              if Nat.eqb k_tiles 1%nat then r_aa
              else tile_slice2 r_aa (TixConst 0) 128%nat (tix_simplify (TixMul ki_e (TixConst rank))) rank_n in
            [ TsContraction 0 pa lhs_r rhs_r 128%nat 128%nat rank_n in_dt am false ]
        | None, Some (_, r_a) =>
            [ TsHbmLoad r_a (hbm_ref2 ab (buf_var ab) k_off (TixConst 0) 128%nat rank_n) 128%nat rank_n false;
              TsContraction 0 pa lhs_r r_a 128%nat 128%nat rank_n in_dt am false ]
        | None, None => []
        end in
      let ba6 :=
        if Nat.eqb k_tiles 1%nat then tpb_emits ba5 (k_step_a (TixConst 0) TamOverwrite)
        else
          tpb_emit ba5
            (TsFor "ka"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
               (k_step_a (TixVar "ka"%string) (TamOnLoopIv "ka"%string))) in
      let ba7 := match a_tmp_opt with Some (t_a, _) => tpb_free ba6 t_a | None => ba6 end in
      let '(ba8, t_mid, r_mid) := tpb_alloc ba7 "mid"%string 128%nat [rank_n] in_dt false in
      let '(ba9, t_mt, r_mt) := tpb_alloc ba8 "mid_t"%string rank_n [128%nat] in_dt false in
      let ba10 := tpb_emits ba9
        [ TsAccumDrain r_mid 0 (tile_buf_ref_name (tr_id pa)) 128%nat rank_n None false;
          TsTranspose 6 "tp_mid"%string r_mt r_mid 128%nat rank_n in_dt false ] in
      let ba11 := tpb_free ba10 t_mid in
      (* Step 2: 1 x nb_cnt (up to 4 banks!) X @ W + mid_t @ B with dual-engine drain *)
      let emit_ng (bn_in : tp_builder) (n_base : tix_expr) : tp_builder :=
        let fix alloc_n_accs (idx rem : nat) (b : tp_builder)
            : tp_builder * list (nat * Z * tile_ref) :=
          match rem with
          | O => (b, [])
          | S r' =>
              let bk := Z.of_nat idx in
              let '(b', ar) := tpb_alloc_accum b bk (String.append "psum_" (nat_to_string idx)) 128%nat 512%nat in
              let '(b_end, rest) := alloc_n_accs (S idx) r' b' in
              (b_end, (idx, bk, ar) :: rest)
          end in
        let '(bn1, accs) := alloc_n_accs 0%nat nb_cnt bn_in in
        let blk_w := (nb_cnt * 512)%nat in
        let '(bn2, t_wb, r_wb) := tpb_alloc bn1 "w_blk"%string 128%nat [blk_w] in_dt false in
        let k_step_w (ki_e : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
          let k_off := tix_simplify (TixMul ki_e (TixConst 128)) in
          let lhs_r :=
            if Nat.eqb k_tiles 1%nat then r_xt_all
            else tile_slice2 r_xt_all (TixConst 0) 128%nat k_off 128%nat in
          TsHbmLoad r_wb (hbm_ref2 wb (buf_var wb) k_off n_base 128%nat blk_w) 128%nat blk_w false ::
          map (fun '(nb_i, bk, ar) =>
            let rhs_r :=
              if Nat.eqb nb_cnt 1%nat then r_wb
              else tile_slice2 r_wb (TixConst 0) 128%nat (TixConst (Z.of_nat (nb_i * 512))) 512%nat in
            TsContraction bk ar lhs_r rhs_r 128%nat 128%nat 512%nat in_dt am false) accs in
        let bn3 :=
          if Nat.eqb k_tiles 1%nat then tpb_emits bn2 (k_step_w (TixConst 0) TamOverwrite)
          else
            tpb_emit bn2
              (TsFor "kw"%string (TixConst 0) (TixConst (Z.of_nat k_tiles)) (TixConst 1) TlkReduce
                 (k_step_w (TixVar "kw"%string) (TamOnLoopIv "kw"%string))) in
        let bn4 := tpb_free bn3 t_wb in
        let '(bn5, t_bb, r_bb) := tpb_alloc bn4 "b_blk"%string rank_n [blk_w] in_dt false in
        let b_stmts :=
          TsHbmLoad r_bb (hbm_ref2 bb (buf_var bb) (TixConst 0) n_base rank_n blk_w) rank_n blk_w false ::
          map (fun '(nb_i, bk, ar) =>
            let rhs_r :=
              if Nat.eqb nb_cnt 1%nat then r_bb
              else tile_slice2 r_bb (TixConst 0) rank_n (TixConst (Z.of_nat (nb_i * 512))) 512%nat in
            TsContraction bk ar r_mt rhs_r 128%nat rank_n 512%nat in_dt TamAccum false) accs in
        let bn6 := tpb_emits bn5 b_stmts in
        let bn7 := tpb_free bn6 t_bb in
        let '(bn8, t_ob, r_ob) := tpb_alloc bn7 "o_blk"%string 128%nat [blk_w] out_dt false in
        let drain_stmts :=
          map (fun '(nb_i, bk, ar) =>
            let dst_sl :=
              if Nat.eqb nb_cnt 1%nat then r_ob
              else tile_slice2 r_ob (TixConst 0) 128%nat (TixConst (Z.of_nat (nb_i * 512))) 512%nat in
            TsAccumDrain dst_sl bk (tile_buf_ref_name (tr_id ar)) 128%nat 512%nat None false) accs in
        let bn9 := tpb_emits bn8
          (drain_stmts ++ [TsHbmStore (hbm_ref2 ob out_nm r0 n_base 128%nat blk_w) r_ob 128%nat blk_w]) in
        tpb_free bn9 t_ob in
      let ba12 :=
        if Nat.eqb n_groups 1%nat then emit_ng ba11 (TixConst 0)
        else
          let bn1 := emit_ng (tpb_from (tpb_next_tid ba11))
                       (TixMul (TixVar "ng"%string) (TixConst (Z.of_nat (nb_cnt * 512)))) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba11 |}
            (TsFor "ng"%string (TixConst 0) (TixConst (Z.of_nat n_groups)) (TixConst 1) TlkParallel
               (tpb_finish bn1)) in
      tpb_frees ba12 [t_mt; t_xt_all] in
    let b1 :=
      if Nat.eqb m_tiles 1%nat then emit_fast_mi b_a0 (TixConst 0)
      else
        let bm1 := emit_fast_mi (tpb_from (tpb_next_tid b_a0))
                     (TixMul (TixVar "mi"%string) (TixConst 128)) in
        tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b_a0 |}
          (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_tiles)) (TixConst 1) TlkParallel
             (tpb_finish bm1)) in
    let b2 := match a_all_opt with Some (t_aa, _) => tpb_free b1 t_aa | None => b1 end in
    Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b2))
  else
  let tm := Nat.min 128%nat (Z.to_nat m) in
  let tn := Nat.min 512%nat (Z.to_nat n) in
  let tk := Nat.min 128%nat (Z.to_nat k) in
  let m_full := (Z.to_nat m / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat m) tm in
  let n_full := (Z.to_nat n / tn)%nat in
  let n_rem := Nat.modulo (Z.to_nat n) tn in
  let k_full := (Z.to_nat k / tk)%nat in
  let k_rem := Nat.modulo (Z.to_nat k) tk in
  let emit_band (b_in : tp_builder) (rp : nat) (r0 : tix_expr) : tp_builder :=
    (* Step 1: mid = X[r0..r0+rp, :] @ A[:, :] -> mid_t (rank_n x rp, in_dt) *)
    let '(ba1, pa) := tpb_alloc_accum b_in 0 "pa"%string rp rank_n in
    let '(ba2, t_ar, r_ar) := tpb_alloc ba1 "lr_xr"%string rp [tk] in_dt false in
    let '(ba3, t_at, r_at) := tpb_alloc ba2 "lr_xt"%string tk [rp] in_dt false in
    let '(ba4, t_ba, r_ba) := tpb_alloc ba3 "lr_a"%string tk [rank_n] in_dt false in
    let k_step_a (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
      [ TsHbmLoad r_ar (hbm_ref2 xb (buf_var xb) r0 k0 rp tk) rp tk false;
        TsTranspose 7 "tp_la"%string r_at r_ar rp tk in_dt false;
        TsHbmLoad r_ba (hbm_ref2 ab (buf_var ab) k0 (TixConst 0) tk rank_n) tk rank_n false;
        TsContraction 0 pa r_at r_ba rp tk rank_n in_dt am false ] in
    let ba5 :=
      if Nat.eqb k_full 1%nat then tpb_emits ba4 (k_step_a (TixConst 0) TamOverwrite)
      else
        tpb_emit ba4
          (TsFor "ki"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
             (k_step_a (TixMul (TixVar "ki"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "ki"%string))) in
    let ba6 := tpb_frees ba5 [t_ba; t_at; t_ar] in
    let ba7 :=
      if Nat.eqb k_rem 0%nat then ba6
      else
        let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
        let '(bx1, t1, r1) := tpb_alloc ba6 "xrk"%string rp [k_rem] in_dt false in
        let '(bx2, t2, r2) := tpb_alloc bx1 "xtk"%string k_rem [rp] in_dt false in
        let '(bx3, t3, r3) := tpb_alloc bx2 "bak"%string k_rem [rank_n] in_dt false in
        let bx4 := tpb_emits bx3
          [ TsHbmLoad r1 (hbm_ref2 xb (buf_var xb) r0 k_t0 rp k_rem) rp k_rem false;
            TsTranspose 7 "tp_lak"%string r2 r1 rp k_rem in_dt false;
            TsHbmLoad r3 (hbm_ref2 ab (buf_var ab) k_t0 (TixConst 0) k_rem rank_n) k_rem rank_n false;
            TsContraction 0 pa r2 r3 rp k_rem rank_n in_dt TamAccum false ] in
        tpb_frees bx4 [t3; t2; t1] in
    let '(ba8, t_mid, r_mid) := tpb_alloc ba7 "mid"%string rp [rank_n] in_dt false in
    let '(ba9, t_mt, r_mt) := tpb_alloc ba8 "mid_t"%string rank_n [rp] in_dt false in
    let ba10 := tpb_emits ba9
      [ TsAccumDrain r_mid 0 (tile_buf_ref_name (tr_id pa)) rp rank_n None false;
        TsTranspose 6 "tp_mid"%string r_mt r_mid rp rank_n in_dt false ] in
    let ba11 := tpb_free ba10 t_mid in
    (* Step 2: For each N block, accumulate X@W + mid@B into the SAME PSUM bank 0! *)
    let emit_n_col (bn_in : tp_builder) (cp : nat) (c0 : tix_expr) : tp_builder :=
      let '(bn1, pw) := tpb_alloc_accum bn_in 0 "pw"%string rp cp in
      let '(bn2, t_xr, r_xr) := tpb_alloc bn1 "xr2"%string rp [tk] in_dt false in
      let '(bn3, t_xt, r_xt) := tpb_alloc bn2 "xt2"%string tk [rp] in_dt false in
      let '(bn4, t_bw, r_bw) := tpb_alloc bn3 "bw"%string tk [cp] in_dt false in
      let k_step_w (k0 : tix_expr) (am : tile_acc_mode) : list tile_stmt :=
        [ TsHbmLoad r_xr (hbm_ref2 xb (buf_var xb) r0 k0 rp tk) rp tk false;
          TsTranspose 7 "tp_lw"%string r_xt r_xr rp tk in_dt false;
          TsHbmLoad r_bw (hbm_ref2 wb (buf_var wb) k0 c0 tk cp) tk cp false;
          TsContraction 0 pw r_xt r_bw rp tk cp in_dt am false ] in
      let bn5 :=
        if Nat.eqb k_full 1%nat then tpb_emits bn4 (k_step_w (TixConst 0) TamOverwrite)
        else
          tpb_emit bn4
            (TsFor "kw"%string (TixConst 0) (TixConst (Z.of_nat k_full)) (TixConst 1) TlkReduce
               (k_step_w (TixMul (TixVar "kw"%string) (TixConst (Z.of_nat tk))) (TamOnLoopIv "kw"%string))) in
      let bn6 := tpb_frees bn5 [t_bw; t_xt; t_xr] in
      let bn7 :=
        if Nat.eqb k_rem 0%nat then bn6
        else
          let k_t0 := TixConst (Z.of_nat (k_full * tk)) in
          let '(bx1, t1, r1) := tpb_alloc bn6 "xrwk"%string rp [k_rem] in_dt false in
          let '(bx2, t2, r2) := tpb_alloc bx1 "xtwk"%string k_rem [rp] in_dt false in
          let '(bx3, t3, r3) := tpb_alloc bx2 "bwk"%string k_rem [cp] in_dt false in
          let bx4 := tpb_emits bx3
            [ TsHbmLoad r1 (hbm_ref2 xb (buf_var xb) r0 k_t0 rp k_rem) rp k_rem false;
              TsTranspose 7 "tp_lwk"%string r2 r1 rp k_rem in_dt false;
              TsHbmLoad r3 (hbm_ref2 wb (buf_var wb) k_t0 c0 k_rem cp) k_rem cp false;
              TsContraction 0 pw r2 r3 rp k_rem cp in_dt TamAccum false ] in
          tpb_frees bx4 [t3; t2; t1] in
      (* Accumulate mid @ B directly into bank 0 *)
      let '(bn8, t_lb, r_lb) := tpb_alloc bn7 "lora_b"%string rank_n [cp] in_dt false in
      let '(bn9, t_co, r_co) := tpb_alloc bn8 "lora_o"%string rp [cp] out_dt false in
      let bn10 := tpb_emits bn9
        [ TsHbmLoad r_lb (hbm_ref2 bb (buf_var bb) (TixConst 0) c0 rank_n cp) rank_n cp false;
          TsContraction 0 pw r_mt r_lb rp rank_n cp in_dt TamAccum false;
          TsAccumDrain r_co 0 (tile_buf_ref_name (tr_id pw)) rp cp None false;
          TsHbmStore (hbm_ref2 ob out_nm r0 c0 rp cp) r_co rp cp ] in
      tpb_frees bn10 [t_co; t_lb] in
    let ba12 :=
      if Nat.eqb n_full 1%nat then emit_n_col ba11 tn (TixConst 0)
      else
        let bn1 := emit_n_col (tpb_from (tpb_next_tid ba11)) tn
                     (TixMul (TixVar "ni"%string) (TixConst (Z.of_nat tn))) in
        tpb_emit {| tpb_next_tid := tpb_next_tid bn1; tpb_stmts_rev := tpb_stmts_rev ba11 |}
          (TsFor "ni"%string (TixConst 0) (TixConst (Z.of_nat n_full)) (TixConst 1) TlkParallel
             (tpb_finish bn1)) in
    let ba13 :=
      if Nat.eqb n_rem 0%nat then ba12
      else emit_n_col ba12 n_rem (TixConst (Z.of_nat (n_full * tn))) in
    tpb_free ba13 t_mt in
  let b1 :=
    if Nat.eqb m_full 1%nat then emit_band tpb_empty tm (TixConst 0)
    else
      let bm1 := emit_band tpb_empty tm (TixMul (TixVar "mi"%string) (TixConst (Z.of_nat tm))) in
      tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := [] |}
        (TsFor "mi"%string (TixConst 0) (TixConst (Z.of_nat m_full)) (TixConst 1) TlkParallel
           (tpb_finish bm1)) in
  let b2 :=
    if Nat.eqb m_rem 0%nat then b1
    else emit_band b1 m_rem (TixConst (Z.of_nat (m_full * tm))) in
  Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 (tpb_finish b2)).

(** Family 7: [[bmm_qk, softmax, bmm_pv]] ([sdpa_opt], [qwen3_gqa], [gqa_causal_sdpa]).
    Single-pass tiled online FlashAttention-2 keeping [m, l, O] in SBUF,
    eliminating ALL HBM traffic for [t_scores] and [t_probs], with causal masking
    and causal KV loop bound narrowing! *)
Definition lower_trn_fused_sdpa
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (qk : bound_contraction) (sm : bound_row_reduce) (pv : bound_contraction) (disc : list nat)
    : option tile_program :=
  let bsz := bc_batch qk in
  let nqh := bc_n_q_heads qk in
  let nkvh := bc_n_kv_heads qk in
  let sq := bc_m qk in
  let skv := bc_n qk in
  let dh := bc_k qk in
  let dh_n := Z.to_nat dh in
  let is_causal := bc_causal qk in
  match brr_kind sm with
  | RrkRmsNorm _ _ _ => None
  | RrkOnlineSoftmax sm_sc_opt =>
  if negb (bc_rhs_transposed qk && negb (bc_lhs_transposed qk) &&
           negb (bc_lhs_transposed pv) && negb (bc_rhs_transposed pv) &&
           (match bc_bias_buf qk, bc_add_buf qk with None, None => true | _, _ => false end) &&
           bound_epilogue_act_eqb (bc_epilogue qk) EpiNone &&
           contraction_is_plain_gemmb pv &&
           floating_format_eqb (bc_lhs_fmt qk) (bc_rhs_fmt qk) &&
           floating_format_eqb (bc_rhs_fmt pv) (bc_lhs_fmt qk) &&
           floating_format_eqb (bc_out_fmt qk) (brr_in_fmt sm) &&
           floating_format_eqb (brr_out_fmt sm) (bc_lhs_fmt pv) &&
           Z.eqb (bc_batch pv) bsz && Z.eqb (bc_n_q_heads pv) nqh &&
           Z.eqb (bc_n_kv_heads pv) nkvh && Z.eqb (bc_m pv) sq &&
           Z.eqb (bc_k pv) skv && Z.eqb (bc_n pv) dh &&
           Z.eqb (brr_rows sm) (bsz * nqh * sq) && Z.eqb (brr_cols sm) skv &&
           Nat.eqb (bc_out_buf qk) (brr_in_buf sm) &&
           Nat.eqb (brr_out_buf sm) (bc_lhs_buf pv) &&
           Nat.leb dh_n 128%nat)
  then None else
  let merged_scale_raw :=
    match bc_scale_raw qk, sm_sc_opt with
    | Some s, None => Some (Some s)
    | None, Some s => Some (Some s)
    | None, None => Some None
    | Some _, Some _ => None
    end in
  match merged_scale_raw with
  | None => None
  | Some eff_scale_raw =>
  let sc_opt :=
    match eff_scale_raw with
    | None => Some None
    | Some raw => option_map Some (fp32_bits_to_trn_scalar raw)
    end in
  match sc_opt with
  | None => None
  | Some scale_sc_opt =>
      let qb := bc_lhs_buf qk in
      let kb := bc_rhs_buf qk in
      let vb := bc_rhs_buf pv in
      let ob := bc_out_buf pv in
      let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt qk) in
      if negb (tile_dtype_is_trn_contractionb in_dt) then None else
      let? _ := floating_to_tile_dtype caps (bc_out_fmt qk) in
      let? _ := floating_to_tile_dtype caps (brr_out_fmt sm) in
      let? out_dt := floating_to_tile_dtype caps (bc_out_fmt pv) in
      let out_nm := trn_out_name ob false in
      let is_4d := (1 <? bsz) && (1 <? nqh) in
      let is_3d_heads := Z.eqb bsz 1 && (1 <? nqh) in
      let is_3d_batch := (1 <? bsz) && Z.eqb nqh 1 in
      let is_batched := is_4d || is_3d_heads || is_3d_batch in
      let decls :=
        if is_4d then
          [mk_hbm_decl_4d qb (buf_var qb) bsz nqh sq dh in_dt false false;
           mk_hbm_decl_4d kb (buf_var kb) bsz nkvh skv dh in_dt false false;
           mk_hbm_decl_4d vb (buf_var vb) bsz nkvh skv dh in_dt false false;
           mk_hbm_decl_4d ob out_nm bsz nqh sq dh out_dt true true]
        else if is_3d_heads then
          [mk_hbm_decl_3d qb (buf_var qb) nqh sq dh in_dt false false;
           mk_hbm_decl_3d kb (buf_var kb) nkvh skv dh in_dt false false;
           mk_hbm_decl_3d vb (buf_var vb) nkvh skv dh in_dt false false;
           mk_hbm_decl_3d ob out_nm nqh sq dh out_dt true true]
        else if is_3d_batch then
          [mk_hbm_decl_3d qb (buf_var qb) bsz sq dh in_dt false false;
           mk_hbm_decl_3d kb (buf_var kb) bsz skv dh in_dt false false;
           mk_hbm_decl_3d vb (buf_var vb) bsz skv dh in_dt false false;
           mk_hbm_decl_3d ob out_nm bsz sq dh out_dt true true]
        else
          [mk_hbm_decl_2d qb (buf_var qb) sq dh in_dt false false;
           mk_hbm_decl_2d kb (buf_var kb) skv dh in_dt false false;
           mk_hbm_decl_2d vb (buf_var vb) skv dh in_dt false false;
           mk_hbm_decl_2d ob out_nm sq dh out_dt true true] in
      let arg_bufs := [qb; kb; vb; ob] in
      let wr_bufs := [ob] in
      let bq := Nat.min 128%nat (Z.to_nat sq) in
      let bkv_128 := Nat.min 128%nat (Z.to_nat skv) in
      let q_full := (Z.to_nat sq / bq)%nat in
      let q_rem := Nat.modulo (Z.to_nat sq) bq in
      let kv_full_128 := (Z.to_nat skv / bkv_128)%nat in
      let kv_rem_128 := Nat.modulo (Z.to_nat skv) bkv_128 in
      let g_ratio := nqh / nkvh in
      let kvh_expr :=
        if Z.eqb g_ratio 1 then TixVar "qh"%string
        else TixFloorDiv (TixVar "qh"%string) (TixConst g_ratio) in
      let mk_q (q0 : tix_expr) (qp : nat) :=
        if is_4d then hbm_ref4 qb (buf_var qb) (TixVar "bi"%string) (TixVar "qh"%string) q0 (TixConst 0) qp dh_n
        else if is_3d_heads then hbm_ref3 qb (buf_var qb) (TixVar "qh"%string) q0 (TixConst 0) qp dh_n
        else if is_3d_batch then hbm_ref3 qb (buf_var qb) (TixVar "bi"%string) q0 (TixConst 0) qp dh_n
        else hbm_ref2 qb (buf_var qb) q0 (TixConst 0) qp dh_n in
      let mk_k (kv0 : tix_expr) (kvp : nat) :=
        if is_4d then hbm_ref4 kb (buf_var kb) (TixVar "bi"%string) kvh_expr kv0 (TixConst 0) kvp dh_n
        else if is_3d_heads then hbm_ref3 kb (buf_var kb) kvh_expr kv0 (TixConst 0) kvp dh_n
        else if is_3d_batch then hbm_ref3 kb (buf_var kb) (TixVar "bi"%string) kv0 (TixConst 0) kvp dh_n
        else hbm_ref2 kb (buf_var kb) kv0 (TixConst 0) kvp dh_n in
      let mk_v (kv0 : tix_expr) (kvp : nat) :=
        if is_4d then hbm_ref4 vb (buf_var vb) (TixVar "bi"%string) kvh_expr kv0 (TixConst 0) kvp dh_n
        else if is_3d_heads then hbm_ref3 vb (buf_var vb) kvh_expr kv0 (TixConst 0) kvp dh_n
        else if is_3d_batch then hbm_ref3 vb (buf_var vb) (TixVar "bi"%string) kv0 (TixConst 0) kvp dh_n
        else hbm_ref2 vb (buf_var vb) kv0 (TixConst 0) kvp dh_n in
      let mk_o (q0 : tix_expr) (qp : nat) :=
        if is_4d then hbm_ref4 ob out_nm (TixVar "bi"%string) (TixVar "qh"%string) q0 (TixConst 0) qp dh_n
        else if is_3d_heads then hbm_ref3 ob out_nm (TixVar "qh"%string) q0 (TixConst 0) qp dh_n
        else if is_3d_batch then hbm_ref3 ob out_nm (TixVar "bi"%string) q0 (TixConst 0) qp dh_n
        else hbm_ref2 ob out_nm q0 (TixConst 0) qp dh_n in
      (* GQA-friendly head-hoisted indexing (hkv outer, g inner when g_ratio > 1 -> 0 FloorDiv!) *)
      let has_g_loop := (is_4d || is_3d_heads) && (1 <? g_ratio) in
      let qh_gqa :=
        if has_g_loop then
          tix_simplify (TixAdd (TixMul (TixVar "hkv"%string) (TixConst g_ratio)) (TixVar "g"%string))
        else TixVar "hkv"%string in
      let mk_q_gqa (q0 : tix_expr) (qp : nat) :=
        if is_4d then hbm_ref4 qb (buf_var qb) (TixVar "bi"%string) qh_gqa q0 (TixConst 0) qp dh_n
        else if is_3d_heads then hbm_ref3 qb (buf_var qb) qh_gqa q0 (TixConst 0) qp dh_n
        else if is_3d_batch then hbm_ref3 qb (buf_var qb) (TixVar "bi"%string) q0 (TixConst 0) qp dh_n
        else hbm_ref2 qb (buf_var qb) q0 (TixConst 0) qp dh_n in
      let mk_k_gqa (kv0 : tix_expr) (kvp : nat) :=
        if is_4d then hbm_ref4 kb (buf_var kb) (TixVar "bi"%string) (TixVar "hkv"%string) kv0 (TixConst 0) kvp dh_n
        else if is_3d_heads then hbm_ref3 kb (buf_var kb) (TixVar "hkv"%string) kv0 (TixConst 0) kvp dh_n
        else if is_3d_batch then hbm_ref3 kb (buf_var kb) (TixVar "bi"%string) kv0 (TixConst 0) kvp dh_n
        else hbm_ref2 kb (buf_var kb) kv0 (TixConst 0) kvp dh_n in
      let mk_v_gqa (kv0 : tix_expr) (kvp : nat) :=
        if is_4d then hbm_ref4 vb (buf_var vb) (TixVar "bi"%string) (TixVar "hkv"%string) kv0 (TixConst 0) kvp dh_n
        else if is_3d_heads then hbm_ref3 vb (buf_var vb) (TixVar "hkv"%string) kv0 (TixConst 0) kvp dh_n
        else if is_3d_batch then hbm_ref3 vb (buf_var vb) (TixVar "bi"%string) kv0 (TixConst 0) kvp dh_n
        else hbm_ref2 vb (buf_var vb) kv0 (TixConst 0) kvp dh_n in
      let mk_o_gqa (q0 : tix_expr) (qp : nat) :=
        if is_4d then hbm_ref4 ob out_nm (TixVar "bi"%string) qh_gqa q0 (TixConst 0) qp dh_n
        else if is_3d_heads then hbm_ref3 ob out_nm qh_gqa q0 (TixConst 0) qp dh_n
        else if is_3d_batch then hbm_ref3 ob out_nm (TixVar "bi"%string) q0 (TixConst 0) qp dh_n
        else hbm_ref2 ob out_nm q0 (TixConst 0) qp dh_n in
      let wrap_gqa_outer (inner_stmts : list tile_stmt) : list tile_stmt :=
        if is_4d then
          [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel
             [TsFor "hkv"%string (TixConst 0) (TixConst nkvh) (TixConst 1) TlkParallel inner_stmts]]
        else if is_3d_heads then
          [TsFor "hkv"%string (TixConst 0) (TixConst nkvh) (TixConst 1) TlkParallel inner_stmts]
        else if is_3d_batch then
          [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel inner_stmts]
        else inner_stmts in
      let skv_n := Z.to_nat skv in
      let n_128 := (skv_n / 128)%nat in
      let kv_tile_ac := if Z.eqb (Z.modulo skv 512) 0 then 512%nat else 256%nat in
      let n_kvt_a := (skv_n / kv_tile_ac)%nat in
      let fast_sdpa_a :=
        negb is_causal && tile_dtype_eqb in_dt TileBF16 &&
        Z.leb skv 2048 && (Z.eqb (Z.modulo skv 512) 0 || Z.eqb skv 256) &&
        Z.eqb (Z.modulo sq 128) 0 && Z.eqb (Z.modulo nqh nkvh) 0 &&
        Nat.leb 1%nat n_kvt_a && Nat.leb n_kvt_a (tss_psum_banks sched) &&
        Z.leb (skv * 2 + (skv / 128) * dh * 2 + skv * 6) 131072 in
      let fast_sdpa_b :=
        negb is_causal && tile_dtype_eqb in_dt TileBF16 &&
        (2048 <? skv) && Z.eqb (Z.modulo skv 2048) 0 &&
        Z.leb 512 sq && Z.eqb (Z.modulo sq 256) 0 && Z.eqb (Z.modulo nqh nkvh) 0 &&
        Nat.leb 4%nat (tss_psum_banks sched) in
      let fast_sdpa_c :=
        is_causal && tile_dtype_eqb in_dt TileBF16 &&
        Z.eqb sq skv && Z.leb skv 2048 &&
        (Z.eqb (Z.modulo skv 512) 0 || Z.eqb skv 256) &&
        Z.eqb (Z.modulo sq 128) 0 && Z.eqb (Z.modulo nqh nkvh) 0 &&
        Z.leb (skv * 2 + (skv / 128) * dh * 2 + 512 * 6) 131072 in
      if fast_sdpa_a then
        (* Fast Path A: Single-pass hoisted non-causal SDPA & GQA!
           Hoists k_t_all (dh, skv) & v_all (128, (skv/128)*dh) ONCE per hkv,
           runs 1-pass TsActReduce(exp, bias=-m, add) + VE recip + P@V + scaled drain! *)
        let '(bh1, t_kta, r_kta) := tpb_alloc tpb_empty "k_t_all"%string dh_n [skv_n] TileBF16 false in
        let '(bh2, t_va, r_va) := tpb_alloc bh1 "v_all"%string 128%nat [(n_128 * dh_n)%nat] TileBF16 false in
        let '(bh3, t_kr, r_kr) := tpb_alloc bh2 "k_r"%string 128%nat [dh_n] TileBF16 false in
        let jh_k := TixMul (TixVar "jh"%string) (TixConst 128) in
        let jh_v := TixMul (TixVar "jh"%string) (TixConst dh) in
        let bh4 := tpb_emit bh3
          (TsFor "jh"%string (TixConst 0) (TixConst (Z.of_nat n_128)) (TixConst 1) TlkParallel
             [ TsHbmLoad r_kr (mk_k_gqa jh_k 128%nat) 128%nat dh_n false;
               TsTranspose 6 "tp_kh"%string
                 (tile_slice2 r_kta (TixConst 0) dh_n jh_k 128%nat)
                 r_kr 128%nat dh_n TileBF16 false;
               TsHbmLoad (tile_slice2 r_va (TixConst 0) 128%nat jh_v dh_n)
                 (mk_v_gqa jh_k 128%nat) 128%nat dh_n false ]) in
        let bh5 := tpb_free bh4 t_kr in
        let emit_qi_a (bq_in : tp_builder) (q0 : tix_expr) : tp_builder :=
          let dims_1 := Some (128%nat, 1%nat) in
          let '(ba1, t_qr, r_qr) := tpb_alloc bq_in "q_r"%string 128%nat [dh_n] TileBF16 false in
          let '(ba2, t_qt, r_qt) := tpb_alloc ba1 "q_ts"%string dh_n [128%nat] TileBF16 false in
          let ba3 := tpb_emits ba2
            [ TsHbmLoad r_qr (mk_q_gqa q0 128%nat) 128%nat dh_n false;
              TsTranspose 7 "tp_q"%string r_qt r_qr 128%nat dh_n TileBF16 false ] in
          let ba4 := tpb_free ba3 t_qr in
          let '(ba5, t_ss, r_ss) := tpb_alloc ba4 "s_s"%string 128%nat [skv_n] TileF32 false in
          let fix alloc_qk_accs (idx rem : nat) (b : tp_builder)
              : tp_builder * list (nat * Z * tile_ref) :=
            match rem with
            | O => (b, [])
            | S r' =>
                let bk := Z.of_nat idx in
                let '(b', ar) := tpb_alloc_accum b bk (String.append "psum_qk_" (nat_to_string idx)) 128%nat kv_tile_ac in
                let '(b_end, rest) := alloc_qk_accs (S idx) r' b' in
                (b_end, (idx, bk, ar) :: rest)
            end in
          let '(ba6, qk_accs) := alloc_qk_accs 0%nat n_kvt_a ba5 in
          let qk_mm :=
            map (fun '(ki_b, bk, ar) =>
              let k_sl :=
                if Nat.eqb n_kvt_a 1%nat then r_kta
                else tile_slice2 r_kta (TixConst 0) dh_n (TixConst (Z.of_nat (ki_b * kv_tile_ac))) kv_tile_ac in
              TsContraction bk ar r_qt k_sl 128%nat dh_n kv_tile_ac TileBF16 TamOverwrite false) qk_accs in
          let qk_dr :=
            map (fun '(ki_b, bk, ar) =>
              let s_sl :=
                if Nat.eqb n_kvt_a 1%nat then r_ss
                else tile_slice2 r_ss (TixConst 0) 128%nat (TixConst (Z.of_nat (ki_b * kv_tile_ac))) kv_tile_ac in
              TsAccumDrain s_sl bk (tile_buf_ref_name (tr_id ar)) 128%nat kv_tile_ac scale_sc_opt false) qk_accs in
          let ba7 := tpb_emits ba6 (qk_mm ++ qk_dr) in
          let ba8 := tpb_free ba7 t_qt in
          (* 1-pass Softmax: max -> -m -> TsActReduce(exp, bias=-m, add) -> VE recip *)
          let '(ba9, t_ms, r_ms) := tpb_alloc ba8 "m_s"%string 128%nat [1%nat] TileF32 false in
          let '(ba10, t_nm, r_nm) := tpb_alloc ba9 "neg_m"%string 128%nat [1%nat] TileF32 false in
          let '(ba11, t_pbf, r_pbf) := tpb_alloc ba10 "p_bf"%string 128%nat [skv_n] TileBF16 false in
          let '(ba12, t_ls, r_ls) := tpb_alloc ba11 "l_s"%string 128%nat [1%nat] TileF32 false in
          let '(ba13, t_inv, r_inv) := tpb_alloc ba12 "inv_l"%string 128%nat [1%nat] TileF32 false in
          let ba14 := tpb_emits ba13
            [ TsRowReduce r_ms r_ss TileRedMax 1%nat 128%nat skv_n;
              TsElemScalar r_nm r_ms TileBinMul (TscInt (-1)) None false dims_1;
              TsActReduce r_pbf r_ss TactExp (Some r_nm) TileRedAdd r_ls 128%nat skv_n;
              TsElemLut r_inv r_ls TileLutRecip None None true dims_1 ] in
          let ba15 := tpb_frees ba14 [t_ls; t_nm; t_ms; t_ss] in
          (* P @ V on bank 0 with T1-peeled j loop + scaled drain directly into out_dt! *)
          let '(ba16, pv_p) := tpb_alloc_accum ba15 0 "psum_pv"%string 128%nat dh_n in
          let '(ba18, t_pts, r_pts) := tpb_alloc ba16 "p_ts"%string 128%nat [128%nat] TileBF16 false in
          let j_p := TixMul (TixVar "j"%string) (TixConst 128) in
          let j_v := TixMul (TixVar "j"%string) (TixConst dh) in
          let ba19 := tpb_emit ba18
            (TsFor "j"%string (TixConst 0) (TixConst (Z.of_nat n_128)) (TixConst 1) TlkReduce
               [ TsTranspose 7 "tp_p"%string r_pts
                   (tile_slice2 r_pbf (TixConst 0) 128%nat j_p 128%nat)
                   128%nat 128%nat TileBF16 false;
                 TsContraction 0 pv_p r_pts (tile_slice2 r_va (TixConst 0) 128%nat j_v dh_n)
                   128%nat 128%nat dh_n TileBF16 (TamOnLoopIv "j"%string) false ]) in
          let ba20 := tpb_frees ba19 [t_pts; t_pbf] in
          let '(ba21, t_oo, r_oo) := tpb_alloc ba20 "o_out"%string 128%nat [dh_n] out_dt false in
          let ba22 := tpb_emits ba21
            [ TsAccumDrain r_oo 0 (tile_buf_ref_name (tr_id pv_p)) 128%nat dh_n (Some (TscRef r_inv)) false;
              TsHbmStore (mk_o_gqa q0 128%nat) r_oo 128%nat dh_n ] in
          tpb_frees ba22 [t_oo; t_inv] in
        let emit_q_loop_a (bg_in : tp_builder) : tp_builder :=
          if Nat.eqb q_full 1%nat then emit_qi_a bg_in (TixConst 0)
          else
            let bm1 := emit_qi_a (tpb_from (tpb_next_tid bg_in))
                         (TixMul (TixVar "qi"%string) (TixConst 128)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bg_in |}
              (TsFor "qi"%string (TixConst 0) (TixConst (Z.of_nat q_full)) (TixConst 1) TlkParallel
                 (tpb_finish bm1)) in
        let bh6 :=
          if has_g_loop then
            let bg1 := emit_q_loop_a (tpb_from (tpb_next_tid bh5)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bg1; tpb_stmts_rev := tpb_stmts_rev bh5 |}
              (TsFor "g"%string (TixConst 0) (TixConst g_ratio) (TixConst 1) TlkParallel
                 (tpb_finish bg1))
          else emit_q_loop_a bh5 in
        let bh7 := tpb_frees bh6 [t_va; t_kta] in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1
                (wrap_gqa_outer (tpb_finish bh7)))
      else if fast_sdpa_b then
        (* Fast Path B: 2-pass kv_w=2048 + q_unroll=2 non-causal SDPA (covers S=4096!).
           When hoist_kv_b holds (S*2 + (S/128)*D*2 <= 65536), hoists k_t_all & v_all ONCE
           per hkv (eliminating 16x-32x redundant K/V DMA + K transposes across g & qg!). *)
        let q_groups := (Z.to_nat sq / 256)%nat in
        let kv_blocks := (skv_n / 2048)%nat in
        let hoist_kv_b :=
          tss_hoist_readonly sched &&
          Z.leb (skv * 2 + (skv / 128) * dh * 2) 65536 in
        let '(bh_pre, kv_hoist_opt) :=
          if hoist_kv_b then
            let '(bh1, t_kta, r_kta) := tpb_alloc tpb_empty "k_t_all"%string dh_n [skv_n] TileBF16 false in
            let '(bh2, t_va, r_va) := tpb_alloc bh1 "v_all"%string 128%nat [(n_128 * dh_n)%nat] TileBF16 false in
            let '(bh3, t_kr, r_kr) := tpb_alloc bh2 "k_r"%string 128%nat [dh_n] TileBF16 false in
            let jh_k := TixMul (TixVar "jh"%string) (TixConst 128) in
            let jh_v := TixMul (TixVar "jh"%string) (TixConst dh) in
            let bh4 := tpb_emit bh3
              (TsFor "jh"%string (TixConst 0) (TixConst (Z.of_nat n_128)) (TixConst 1) TlkParallel
                 [ TsHbmLoad r_kr (mk_k_gqa jh_k 128%nat) 128%nat dh_n false;
                   TsTranspose 6 "tp_kh"%string
                     (tile_slice2 r_kta (TixConst 0) dh_n jh_k 128%nat)
                     r_kr 128%nat dh_n TileBF16 false;
                   TsHbmLoad (tile_slice2 r_va (TixConst 0) 128%nat jh_v dh_n)
                     (mk_v_gqa jh_k 128%nat) 128%nat dh_n false ]) in
            let bh5 := tpb_free bh4 t_kr in
            (bh5, Some (t_kta, r_kta, t_va, r_va))
          else (tpb_empty, None) in
        let emit_qg_b (bq_in : tp_builder) (q_base : tix_expr) : tp_builder :=
          let dims_1 := Some (128%nat, 1%nat) in
          let dims_d := Some (128%nat, dh_n) in
          let q1_off := tix_simplify (TixAdd q_base (TixConst 128)) in
          let '(ba1, t_qr, r_qr) := tpb_alloc bq_in "q_r"%string 128%nat [dh_n] TileBF16 false in
          let '(ba2, t_qt0, r_qt0) := tpb_alloc ba1 "q_ts0"%string dh_n [128%nat] TileBF16 false in
          let '(ba3, t_qt1, r_qt1) := tpb_alloc ba2 "q_ts1"%string dh_n [128%nat] TileBF16 false in
          let '(ba4, t_m0, r_m0) := tpb_alloc ba3 "m_r0"%string 128%nat [1%nat] TileF32 false in
          let '(ba5, t_m1, r_m1) := tpb_alloc ba4 "m_r1"%string 128%nat [1%nat] TileF32 false in
          let '(ba6, t_l0, r_l0) := tpb_alloc ba5 "l_r0"%string 128%nat [1%nat] TileF32 true in
          let '(ba7, t_l1, r_l1) := tpb_alloc ba6 "l_r1"%string 128%nat [1%nat] TileF32 true in
          let '(ba8, t_o0, r_o0) := tpb_alloc ba7 "o_r0"%string 128%nat [dh_n] TileF32 true in
          let '(ba9, t_o1, r_o1) := tpb_alloc ba8 "o_r1"%string 128%nat [dh_n] TileF32 true in
          let ba10 := tpb_emits ba9
            [ TsHbmLoad r_qr (mk_q_gqa q_base 128%nat) 128%nat dh_n false;
              TsTranspose 7 "tp_q0"%string r_qt0 r_qr 128%nat dh_n TileBF16 false;
              TsHbmLoad r_qr (mk_q_gqa q1_off 128%nat) 128%nat dh_n false;
              TsTranspose 7 "tp_q1"%string r_qt1 r_qr 128%nat dh_n TileBF16 false;
              TsFillScalar r_m0 (TscSci (-1) 30) dims_1;
              TsFillScalar r_m1 (TscSci (-1) 30) dims_1 ] in
          let ba11 := tpb_free ba10 t_qr in
          (* KB loop over 2048-wide KV blocks *)
          let emit_kb (bk_in : tp_builder) (kb_idx : tix_expr) : tp_builder :=
            let kb_off := tix_simplify (TixMul kb_idx (TixConst 2048)) in
            let '(bk5, k_slice_fn, v_slice_fn, kb_frees) :=
              match kv_hoist_opt with
              | Some (_, r_kta, _, r_va) =>
                  let kb_v_off := tix_simplify (TixMul kb_idx (TixConst (16 * dh))) in
                  (bk_in,
                   fun nb_off => tile_slice2 r_kta (TixConst 0) dh_n (tix_simplify (TixAdd kb_off (TixConst nb_off))) 512%nat,
                   fun j_v => tile_slice2 r_va (TixConst 0) 128%nat (tix_simplify (TixAdd kb_v_off j_v)) dh_n,
                   [])
              | None =>
                  let '(bk1, t_kblk, r_kblk) := tpb_alloc bk_in "k_blk"%string dh_n [2048%nat] TileBF16 false in
                  let '(bk2, t_vblk, r_vblk) := tpb_alloc bk1 "v_blk"%string 128%nat [(16 * dh_n)%nat] TileBF16 false in
                  let '(bk3, t_kr, r_kr) := tpb_alloc bk2 "k_r"%string 128%nat [dh_n] TileBF16 false in
                  let jl_k := TixMul (TixVar "jl"%string) (TixConst 128) in
                  let jl_v := TixMul (TixVar "jl"%string) (TixConst dh) in
                  let jl_hbm := tix_simplify (TixAdd kb_off jl_k) in
                  let bk4 := tpb_emit bk3
                    (TsFor "jl"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
                       [ TsHbmLoad r_kr (mk_k_gqa jl_hbm 128%nat) 128%nat dh_n false;
                         TsTranspose 6 "tp_kb"%string (tile_slice2 r_kblk (TixConst 0) dh_n jl_k 128%nat)
                           r_kr 128%nat dh_n TileBF16 false;
                         TsHbmLoad (tile_slice2 r_vblk (TixConst 0) 128%nat jl_v dh_n)
                           (mk_v_gqa jl_hbm 128%nat) 128%nat dh_n false ]) in
                  let bk5' := tpb_free bk4 t_kr in
                  (bk5',
                   fun nb_off => tile_slice2 r_kblk (TixConst 0) dh_n (TixConst nb_off) 512%nat,
                   fun j_v => tile_slice2 r_vblk (TixConst 0) 128%nat j_v dh_n,
                   [t_vblk; t_kblk])
              end in
            let emit_u_step (bu_in : tp_builder) (u_tag : string) (r_qt r_mr r_lr r_or : tile_ref) : tp_builder :=
              let '(bu1, t_ss, r_ss) := tpb_alloc bu_in (String.append "s_" u_tag) 128%nat [2048%nat] TileF32 false in
              let '(bu2, qk0) := tpb_alloc_accum bu1 0 (String.append "qk_" (String.append u_tag "_0")) 128%nat 512%nat in
              let '(bu3, qk1) := tpb_alloc_accum bu2 1 (String.append "qk_" (String.append u_tag "_1")) 128%nat 512%nat in
              let '(bu4, qk2) := tpb_alloc_accum bu3 2 (String.append "qk_" (String.append u_tag "_2")) 128%nat 512%nat in
              let '(bu5, qk3) := tpb_alloc_accum bu4 3 (String.append "qk_" (String.append u_tag "_3")) 128%nat 512%nat in
              let bu6 := tpb_emits bu5
                [ TsContraction 0 qk0 r_qt (k_slice_fn 0) 128%nat dh_n 512%nat TileBF16 TamOverwrite false;
                  TsContraction 1 qk1 r_qt (k_slice_fn 512) 128%nat dh_n 512%nat TileBF16 TamOverwrite false;
                  TsContraction 2 qk2 r_qt (k_slice_fn 1024) 128%nat dh_n 512%nat TileBF16 TamOverwrite false;
                  TsContraction 3 qk3 r_qt (k_slice_fn 1536) 128%nat dh_n 512%nat TileBF16 TamOverwrite false;
                  TsAccumDrain (tile_slice2 r_ss (TixConst 0) 128%nat (TixConst 0) 512%nat) 0 (tile_buf_ref_name (tr_id qk0)) 128%nat 512%nat scale_sc_opt false;
                  TsAccumDrain (tile_slice2 r_ss (TixConst 0) 128%nat (TixConst 512) 512%nat) 1 (tile_buf_ref_name (tr_id qk1)) 128%nat 512%nat scale_sc_opt false;
                  TsAccumDrain (tile_slice2 r_ss (TixConst 0) 128%nat (TixConst 1024) 512%nat) 2 (tile_buf_ref_name (tr_id qk2)) 128%nat 512%nat scale_sc_opt false;
                  TsAccumDrain (tile_slice2 r_ss (TixConst 0) 128%nat (TixConst 1536) 512%nat) 3 (tile_buf_ref_name (tr_id qk3)) 128%nat 512%nat scale_sc_opt false ] in
              let '(bu7, t_mb, r_mb) := tpb_alloc bu6 "m_b"%string 128%nat [1%nat] TileF32 false in
              let '(bu8, t_mn, r_mn) := tpb_alloc bu7 "m_n"%string 128%nat [1%nat] TileF32 false in
              let '(bu9, t_al, r_al) := tpb_alloc bu8 "alp"%string 128%nat [1%nat] TileF32 false in
              let '(bu10, t_nm, r_nm) := tpb_alloc bu9 "neg_m"%string 128%nat [1%nat] TileF32 false in
              let '(bu11, t_lb, r_lb) := tpb_alloc bu10 "l_b"%string 128%nat [1%nat] TileF32 false in
              let '(bu12, t_pbf, r_pbf) := tpb_alloc bu11 "p_bf"%string 128%nat [2048%nat] TileBF16 false in
              let bu13 := tpb_emits bu12
                [ TsRowReduce r_mb r_ss TileRedMax 1%nat 128%nat 2048%nat;
                  TsElemBinary r_mn r_mr r_mb TileBinMax dims_1;
                  TsElemBinary r_al r_mr r_mn TileBinSub dims_1;
                  TsElemLut r_al r_al TileLutExp None None false dims_1;
                  TsElemScalar r_nm r_mn TileBinMul (TscInt (-1)) None false dims_1;
                  TsActReduce r_pbf r_ss TactExp (Some r_nm) TileRedAdd r_lb 128%nat 2048%nat;
                  TsElemBinary r_lr r_lr r_al TileBinMul dims_1;
                  TsElemBinary r_lr r_lr r_lb TileBinAdd dims_1;
                  TsElemScalar r_or r_or TileBinMul (TscRef r_al) None false dims_d;
                  TsElemUnaryExact r_mr r_mn TileUnaryCopy false dims_1 ] in
              let bu14 := tpb_frees bu13 [t_lb; t_nm; t_al; t_mn; t_mb; t_ss] in
              let '(bu15, pv_p) := tpb_alloc_accum bu14 0 (String.append "pv_" u_tag) 128%nat dh_n in
              let '(bu17, t_pts, r_pts) := tpb_alloc bu15 "p_ts"%string 128%nat [128%nat] TileBF16 false in
              let j_p := TixMul (TixVar "j"%string) (TixConst 128) in
              let j_v := TixMul (TixVar "j"%string) (TixConst dh) in
              let bu18 := tpb_emit bu17
                (TsFor "j"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkReduce
                   [ TsTranspose 7 "tp_pb"%string r_pts
                       (tile_slice2 r_pbf (TixConst 0) 128%nat j_p 128%nat)
                       128%nat 128%nat TileBF16 false;
                     TsContraction 0 pv_p r_pts (v_slice_fn j_v)
                       128%nat 128%nat dh_n TileBF16 (TamOnLoopIv "j"%string) false ]) in
              let bu19 := tpb_frees bu18 [t_pts; t_pbf] in
              let '(bu20, t_pvf, r_pvf) := tpb_alloc bu19 "pv_f"%string 128%nat [dh_n] TileF32 false in
              let bu21 := tpb_emits bu20
                [ TsAccumDrain r_pvf 0 (tile_buf_ref_name (tr_id pv_p)) 128%nat dh_n None false;
                  TsElemBinary r_or r_or r_pvf TileBinAdd dims_d ] in
              tpb_free bu21 t_pvf in
            let bk6 := emit_u_step bk5 "u0"%string r_qt0 r_m0 r_l0 r_o0 in
            let bk7 := emit_u_step bk6 "u1"%string r_qt1 r_m1 r_l1 r_o1 in
            tpb_frees bk7 kb_frees in
          let bkb := emit_kb (tpb_from (tpb_next_tid ba11)) (TixVar "kb"%string) in
          let ba12 := tpb_emit {| tpb_next_tid := tpb_next_tid bkb; tpb_stmts_rev := tpb_stmts_rev ba11 |}
            (TsFor "kb"%string (TixConst 0) (TixConst (Z.of_nat kv_blocks)) (TixConst 1) TlkSequential
               (tpb_finish bkb)) in
          let '(ba13, t_il0, r_il0) := tpb_alloc ba12 "il0"%string 128%nat [1%nat] TileF32 false in
          let '(ba14, t_il1, r_il1) := tpb_alloc ba13 "il1"%string 128%nat [1%nat] TileF32 false in
          let '(ba15, t_oo0, r_oo0) := tpb_alloc ba14 "oo0"%string 128%nat [dh_n] out_dt false in
          let '(ba16, t_oo1, r_oo1) := tpb_alloc ba15 "oo1"%string 128%nat [dh_n] out_dt false in
          let ba17 := tpb_emits ba16
            [ TsElemLut r_il0 r_l0 TileLutRecip None None true dims_1;
              TsElemLut r_il1 r_l1 TileLutRecip None None true dims_1;
              TsElemScalar r_oo0 r_o0 TileBinMul (TscRef r_il0) None false dims_d;
              TsElemScalar r_oo1 r_o1 TileBinMul (TscRef r_il1) None false dims_d;
              TsHbmStore (mk_o_gqa q_base 128%nat) r_oo0 128%nat dh_n;
              TsHbmStore (mk_o_gqa q1_off 128%nat) r_oo1 128%nat dh_n ] in
          tpb_frees ba17 [t_oo1; t_oo0; t_il1; t_il0; t_o1; t_o0; t_l1; t_l0; t_m1; t_m0; t_qt1; t_qt0] in
        let emit_qg_loop_b (bg_in : tp_builder) : tp_builder :=
          let bm1 := emit_qg_b (tpb_from (tpb_next_tid bg_in)) (TixMul (TixVar "qg"%string) (TixConst 256)) in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev bg_in |}
            (TsFor "qg"%string (TixConst 0) (TixConst (Z.of_nat q_groups)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
        let bh6 :=
          if has_g_loop then
            let bg1 := emit_qg_loop_b (tpb_from (tpb_next_tid bh_pre)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bg1; tpb_stmts_rev := tpb_stmts_rev bh_pre |}
              (TsFor "g"%string (TixConst 0) (TixConst g_ratio) (TixConst 1) TlkParallel
                 (tpb_finish bg1))
          else emit_qg_loop_b bh_pre in
        let bh7 :=
          match kv_hoist_opt with
          | Some (t_kta, _, t_va, _) => tpb_frees bh6 [t_va; t_kta]
          | None => bh6
          end in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1
                (wrap_gqa_outer (tpb_finish bh7)))
      else if fast_sdpa_c then
        (* Fast Path C: Hoisted bkv=512 (or 256) Causal GQA SDPA!
           Hoists k_t_all & v_all ONCE per hkv (eliminates 32x K/V DMA!),
           iterates q_grp outer & q_sub inner (0 division!), runs below-diagonal blocks
           0..q_grp UNMASKED (0 wasted affine_select + 4x fewer online rescalings!),
           and runs ONLY the diagonal block kvi=q_grp WITH TsCausalMask(offset=q_sub*128)! *)
        let bkv_c := kv_tile_ac in
        let q_per_grp := (bkv_c / 128)%nat in
        let n_qgrps := (Z.to_nat sq / bkv_c)%nat in
        let '(bh1, t_kta, r_kta) := tpb_alloc tpb_empty "k_t_all"%string dh_n [skv_n] TileBF16 false in
        let '(bh2, t_va, r_va) := tpb_alloc bh1 "v_all"%string 128%nat [(n_128 * dh_n)%nat] TileBF16 false in
        let '(bh3, t_kr, r_kr) := tpb_alloc bh2 "k_r"%string 128%nat [dh_n] TileBF16 false in
        let jh_k := TixMul (TixVar "jh"%string) (TixConst 128) in
        let jh_v := TixMul (TixVar "jh"%string) (TixConst dh) in
        let bh4 := tpb_emit bh3
          (TsFor "jh"%string (TixConst 0) (TixConst (Z.of_nat n_128)) (TixConst 1) TlkParallel
             [ TsHbmLoad r_kr (mk_k_gqa jh_k 128%nat) 128%nat dh_n false;
               TsTranspose 6 "tp_kh"%string
                 (tile_slice2 r_kta (TixConst 0) dh_n jh_k 128%nat)
                 r_kr 128%nat dh_n TileBF16 false;
               TsHbmLoad (tile_slice2 r_va (TixConst 0) 128%nat jh_v dh_n)
                 (mk_v_gqa jh_k 128%nat) 128%nat dh_n false ]) in
        let bh5 := tpb_free bh4 t_kr in
        let emit_causal_q (bq_in : tp_builder) : tp_builder :=
          let dims_1 := Some (128%nat, 1%nat) in
          let dims_d := Some (128%nat, dh_n) in
          let q_sub_off := TixMul (TixVar "q_sub"%string) (TixConst 128) in
          if Nat.eqb n_qgrps 1%nat then
            (* Single block (e.g. sim S=256): 1-pass masked diagonal block directly! *)
            let '(ba1, t_qr, r_qr) := tpb_alloc bq_in "q_r"%string 128%nat [dh_n] TileBF16 false in
            let '(ba2, t_qt, r_qt) := tpb_alloc ba1 "q_ts"%string dh_n [128%nat] TileBF16 false in
            let ba3 := tpb_emits ba2
              [ TsHbmLoad r_qr (mk_q_gqa q_sub_off 128%nat) 128%nat dh_n false;
                TsTranspose 7 "tp_q"%string r_qt r_qr 128%nat dh_n TileBF16 false ] in
            let ba4 := tpb_free ba3 t_qr in
            let '(ba5, pqk) := tpb_alloc_accum ba4 0 "psum_qk"%string 128%nat bkv_c in
            let '(ba6, t_ss, r_ss) := tpb_alloc ba5 "s_s"%string 128%nat [bkv_c] TileF32 false in
            let ba7 := tpb_emits ba6
              [ TsContraction 0 pqk r_qt r_kta 128%nat dh_n bkv_c TileBF16 TamOverwrite false;
                TsAccumDrain r_ss 0 (tile_buf_ref_name (tr_id pqk)) 128%nat bkv_c scale_sc_opt false;
                TsCausalMask r_ss r_ss bkv_c q_sub_off (TscSci (-1) 30) ] in
            let ba8 := tpb_free ba7 t_qt in
            let '(ba9, t_ms, r_ms) := tpb_alloc ba8 "m_s"%string 128%nat [1%nat] TileF32 false in
            let '(ba10, t_nm, r_nm) := tpb_alloc ba9 "neg_m"%string 128%nat [1%nat] TileF32 false in
            let '(ba11, t_pbf, r_pbf) := tpb_alloc ba10 "p_bf"%string 128%nat [bkv_c] TileBF16 false in
            let '(ba12, t_ls, r_ls) := tpb_alloc ba11 "l_s"%string 128%nat [1%nat] TileF32 false in
            let '(ba13, t_inv, r_inv) := tpb_alloc ba12 "inv_l"%string 128%nat [1%nat] TileF32 false in
            let ba14 := tpb_emits ba13
              [ TsRowReduce r_ms r_ss TileRedMax 1%nat 128%nat bkv_c;
                TsElemScalar r_nm r_ms TileBinMul (TscInt (-1)) None false dims_1;
                TsActReduce r_pbf r_ss TactExp (Some r_nm) TileRedAdd r_ls 128%nat bkv_c;
                TsElemLut r_inv r_ls TileLutRecip None None true dims_1 ] in
            let ba15 := tpb_frees ba14 [t_ls; t_nm; t_ms; t_ss] in
            let '(ba16, pv_p) := tpb_alloc_accum ba15 0 "psum_pv"%string 128%nat dh_n in
            let '(ba18, t_pts, r_pts) := tpb_alloc ba16 "p_ts"%string 128%nat [128%nat] TileBF16 false in
            let j_p := TixMul (TixVar "j"%string) (TixConst 128) in
            let j_v := TixMul (TixVar "j"%string) (TixConst dh) in
            let ba19 := tpb_emit ba18
              (TsFor "j"%string (TixConst 0) (TixConst (Z.of_nat q_per_grp)) (TixConst 1) TlkReduce
                 [ TsTranspose 7 "tp_p"%string r_pts
                     (tile_slice2 r_pbf (TixConst 0) 128%nat j_p 128%nat)
                     128%nat 128%nat TileBF16 false;
                   TsContraction 0 pv_p r_pts (tile_slice2 r_va (TixConst 0) 128%nat j_v dh_n)
                     128%nat 128%nat dh_n TileBF16 (TamOnLoopIv "j"%string) false ]) in
            let ba20 := tpb_frees ba19 [t_pts; t_pbf] in
            let '(ba21, t_oo, r_oo) := tpb_alloc ba20 "o_out"%string 128%nat [dh_n] out_dt false in
            let ba22 := tpb_emits ba21
              [ TsAccumDrain r_oo 0 (tile_buf_ref_name (tr_id pv_p)) 128%nat dh_n (Some (TscRef r_inv)) false;
                TsHbmStore (mk_o_gqa q_sub_off 128%nat) r_oo 128%nat dh_n ] in
            tpb_frees ba22 [t_oo; t_inv]
          else
            (* Multi-group (e.g. live S=2048): q_grp outer, q_sub inner ->
               unmasked kvi in 0..q_grp + single masked diagonal block at q_grp! *)
            let q0_expr := tix_simplify (TixAdd (TixMul (TixVar "q_grp"%string) (TixConst (Z.of_nat bkv_c))) q_sub_off) in
            let '(ba1, t_qr, r_qr) := tpb_alloc bq_in "q_r"%string 128%nat [dh_n] TileBF16 false in
            let '(ba2, t_qt, r_qt) := tpb_alloc ba1 "q_ts"%string dh_n [128%nat] TileBF16 false in
            let '(ba3, t_mr, r_mr) := tpb_alloc ba2 "m_run"%string 128%nat [1%nat] TileF32 false in
            let '(ba4, t_lr, r_lr) := tpb_alloc ba3 "l_run"%string 128%nat [1%nat] TileF32 true in
            let '(ba5, t_or, r_or) := tpb_alloc ba4 "o_run"%string 128%nat [dh_n] TileF32 true in
            let ba6 := tpb_emits ba5
              [ TsHbmLoad r_qr (mk_q_gqa q0_expr 128%nat) 128%nat dh_n false;
                TsTranspose 7 "tp_q"%string r_qt r_qr 128%nat dh_n TileBF16 false;
                TsFillScalar r_mr (TscSci (-1) 30) dims_1 ] in
            let ba7 := tpb_free ba6 t_qr in
            let emit_c_blk (bk_in : tp_builder) (blk_idx : tix_expr) (apply_mask : bool) (tag : string) : tp_builder :=
              let '(bk1, pqk) := tpb_alloc_accum bk_in 0 (String.append "qk_" tag) 128%nat bkv_c in
              let '(bk2, t_ss, r_ss) := tpb_alloc bk1 (String.append "s_" tag) 128%nat [bkv_c] TileF32 false in
              let k_off := tix_simplify (TixMul blk_idx (TixConst (Z.of_nat bkv_c))) in
              let mask_s :=
                if apply_mask then [TsCausalMask r_ss r_ss bkv_c q_sub_off (TscSci (-1) 30)]
                else [] in
              let bk3 := tpb_emits bk2
                ([ TsContraction 0 pqk r_qt (tile_slice2 r_kta (TixConst 0) dh_n k_off bkv_c)
                     128%nat dh_n bkv_c TileBF16 TamOverwrite false;
                   TsAccumDrain r_ss 0 (tile_buf_ref_name (tr_id pqk)) 128%nat bkv_c scale_sc_opt false ] ++
                 mask_s) in
              let '(bk4, t_mb, r_mb) := tpb_alloc bk3 "m_b"%string 128%nat [1%nat] TileF32 false in
              let '(bk5, t_mn, r_mn) := tpb_alloc bk4 "m_n"%string 128%nat [1%nat] TileF32 false in
              let '(bk6, t_al, r_al) := tpb_alloc bk5 "alp"%string 128%nat [1%nat] TileF32 false in
              let '(bk7, t_nm, r_nm) := tpb_alloc bk6 "neg_m"%string 128%nat [1%nat] TileF32 false in
              let '(bk8, t_lb, r_lb) := tpb_alloc bk7 "l_b"%string 128%nat [1%nat] TileF32 false in
              let '(bk9, t_pbf, r_pbf) := tpb_alloc bk8 "p_bf"%string 128%nat [bkv_c] TileBF16 false in
              let bk10 := tpb_emits bk9
                [ TsRowReduce r_mb r_ss TileRedMax 1%nat 128%nat bkv_c;
                  TsElemBinary r_mn r_mr r_mb TileBinMax dims_1;
                  TsElemBinary r_al r_mr r_mn TileBinSub dims_1;
                  TsElemLut r_al r_al TileLutExp None None false dims_1;
                  TsElemScalar r_nm r_mn TileBinMul (TscInt (-1)) None false dims_1;
                  TsActReduce r_pbf r_ss TactExp (Some r_nm) TileRedAdd r_lb 128%nat bkv_c;
                  TsElemBinary r_lr r_lr r_al TileBinMul dims_1;
                  TsElemBinary r_lr r_lr r_lb TileBinAdd dims_1;
                  TsElemScalar r_or r_or TileBinMul (TscRef r_al) None false dims_d;
                  TsElemUnaryExact r_mr r_mn TileUnaryCopy false dims_1 ] in
              let bk11 := tpb_frees bk10 [t_lb; t_nm; t_al; t_mn; t_mb; t_ss] in
              let '(bk12, pv_p) := tpb_alloc_accum bk11 0 (String.append "pv_" tag) 128%nat dh_n in
              let '(bk14, t_pts, r_pts) := tpb_alloc bk12 "p_ts"%string 128%nat [128%nat] TileBF16 false in
              let j_p := TixMul (TixVar "j"%string) (TixConst 128) in
              let v_off := tix_simplify (TixAdd (TixMul blk_idx (TixConst (Z.of_nat (q_per_grp * dh_n))))
                                                (TixMul (TixVar "j"%string) (TixConst dh))) in
              let bk15 := tpb_emit bk14
                (TsFor "j"%string (TixConst 0) (TixConst (Z.of_nat q_per_grp)) (TixConst 1) TlkReduce
                   [ TsTranspose 7 "tp_pc"%string r_pts
                       (tile_slice2 r_pbf (TixConst 0) 128%nat j_p 128%nat)
                       128%nat 128%nat TileBF16 false;
                     TsContraction 0 pv_p r_pts (tile_slice2 r_va (TixConst 0) 128%nat v_off dh_n)
                       128%nat 128%nat dh_n TileBF16 (TamOnLoopIv "j"%string) false ]) in
              let bk16 := tpb_frees bk15 [t_pts; t_pbf] in
              let '(bk17, t_pvf, r_pvf) := tpb_alloc bk16 "pv_f"%string 128%nat [dh_n] TileF32 false in
              let bk18 := tpb_emits bk17
                [ TsAccumDrain r_pvf 0 (tile_buf_ref_name (tr_id pv_p)) 128%nat dh_n None false;
                  TsElemBinary r_or r_or r_pvf TileBinAdd dims_d ] in
              tpb_free bk18 t_pvf in
            (* Strictly below-diagonal unmasked blocks: kvi in 0 .. q_grp *)
            let b_below := emit_c_blk (tpb_from (tpb_next_tid ba7)) (TixVar "kvi"%string) false "blw"%string in
            let ba8 := tpb_emit {| tpb_next_tid := tpb_next_tid b_below; tpb_stmts_rev := tpb_stmts_rev ba7 |}
              (TsFor "kvi"%string (TixConst 0) (TixVar "q_grp"%string) (TixConst 1) TlkSequential
                 (tpb_finish b_below)) in
            (* Single diagonal masked block at kvi = q_grp *)
            let ba9 := emit_c_blk ba8 (TixVar "q_grp"%string) true "diag"%string in
            let '(ba10, t_inv, r_inv) := tpb_alloc ba9 "inv_l"%string 128%nat [1%nat] TileF32 false in
            let '(ba11, t_oo, r_oo) := tpb_alloc ba10 "o_out"%string 128%nat [dh_n] out_dt false in
            let ba12 := tpb_emits ba11
              [ TsElemLut r_inv r_lr TileLutRecip None None true dims_1;
                TsElemScalar r_oo r_or TileBinMul (TscRef r_inv) None false dims_d;
                TsHbmStore (mk_o_gqa q0_expr 128%nat) r_oo 128%nat dh_n ] in
            tpb_frees ba12 [t_oo; t_inv; t_or; t_lr; t_mr; t_qt] in
        let emit_q_loop_c (bg_in : tp_builder) : tp_builder :=
          let b_sub := emit_causal_q (tpb_from (tpb_next_tid bg_in)) in
          let sub_loop :=
            TsFor "q_sub"%string (TixConst 0) (TixConst (Z.of_nat q_per_grp)) (TixConst 1) TlkParallel
              (tpb_finish b_sub) in
          if Nat.eqb n_qgrps 1%nat then
            tpb_emit {| tpb_next_tid := tpb_next_tid b_sub; tpb_stmts_rev := tpb_stmts_rev bg_in |} sub_loop
          else
            tpb_emit {| tpb_next_tid := tpb_next_tid b_sub; tpb_stmts_rev := tpb_stmts_rev bg_in |}
              (TsFor "q_grp"%string (TixConst 0) (TixConst (Z.of_nat n_qgrps)) (TixConst 1) TlkParallel [sub_loop]) in
        let bh6 :=
          if has_g_loop then
            let bg1 := emit_q_loop_c (tpb_from (tpb_next_tid bh5)) in
            tpb_emit {| tpb_next_tid := tpb_next_tid bg1; tpb_stmts_rev := tpb_stmts_rev bh5 |}
              (TsFor "g"%string (TixConst 0) (TixConst g_ratio) (TixConst 1) TlkParallel
                 (tpb_finish bg1))
          else emit_q_loop_c bh5 in
        let bh7 := tpb_frees bh6 [t_va; t_kta] in
        Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1
                (wrap_gqa_outer (tpb_finish bh7)))
      else
      let hoist_kv :=
        tss_hoist_readonly sched && negb is_batched && Nat.ltb 1%nat q_full &&
        Nat.eqb kv_rem_128 0%nat &&
        Z.leb (Z.of_nat kv_full_128 * Z.of_nat bkv_128 * 2 + Z.of_nat kv_full_128 * Z.of_nat dh_n * 2) 131072 in
      let wide_kv :=
        negb is_causal && negb hoist_kv && Z.leb 512 skv && Z.eqb (Z.modulo skv 512) 0 in
      let bkv := if wide_kv then 512%nat else bkv_128 in
      let kv_full := if wide_kv then (Z.to_nat skv / 512)%nat else kv_full_128 in
      let kv_rem := if wide_kv then 0%nat else kv_rem_128 in
      let '(b_h0, kv_hoist_opt) :=
        if hoist_kv then
          let '(bh1, t_kth, r_kth) := tpb_alloc_named tpb_empty "k_t_hoist"%string dh_n [kv_full; bkv] in_dt false in
          let '(bh2, t_vh, r_vh) := tpb_alloc_named bh1 "v_hoist"%string bkv [kv_full; dh_n] in_dt false in
          let '(bh3, t_krh, r_krh) := tpb_alloc bh2 "k_rh"%string bkv [dh_n] in_dt false in
          let kv0_h := TixMul (TixVar "kvi_h"%string) (TixConst (Z.of_nat bkv)) in
          let bh4 := tpb_emit bh3
            (TsFor "kvi_h"%string (TixConst 0) (TixConst (Z.of_nat kv_full)) (TixConst 1) TlkParallel
               [ TsHbmLoad r_krh (mk_k kv0_h bkv) bkv dh_n false;
                 TsTranspose 6 "tp_k"%string (tile_slice3_mid r_kth dh_n (TixVar "kvi_h"%string) bkv)
                   r_krh bkv dh_n in_dt false;
                 TsHbmLoad (tile_slice3_mid r_vh bkv (TixVar "kvi_h"%string) dh_n)
                   (mk_v kv0_h bkv) bkv dh_n false ]) in
          let bh5 := tpb_free bh4 t_krh in
          (bh5, Some (t_kth, r_kth, t_vh, r_vh))
        else (tpb_empty, None) in
      let emit_q_band (b_in : tp_builder) (qp : nat) (q0 : tix_expr) (use_causal_trip : bool) : tp_builder :=
        let dims_d := Some (qp, dh_n) in
        let dims_1 := Some (qp, 1%nat) in
        let peel_first_kv := negb hoist_kv && negb is_causal && Nat.ltb 1%nat kv_full in
        let '(ba1, t_qr, r_qr) := tpb_alloc b_in "q_r"%string qp [dh_n] in_dt false in
        let '(ba2, t_qt, r_qt) := tpb_alloc ba1 "q_t"%string dh_n [qp] in_dt false in
        let '(ba3, t_m, r_m) := tpb_alloc ba2 "m_run"%string qp [1%nat] TileF32 false in
        let '(ba4, t_l, r_l) := tpb_alloc ba3 "l_run"%string qp [1%nat] TileF32 (negb peel_first_kv) in
        let '(ba5, t_o, r_o) := tpb_alloc ba4 "o_run"%string qp [dh_n] TileF32 (negb peel_first_kv) in
        let init_m_stmts :=
          if peel_first_kv then []
          else [TsFillScalar r_m (TscSci (-1) 30) dims_1] in
        let ba6 := tpb_emits ba5
          ([ TsHbmLoad r_qr (mk_q q0 qp) qp dh_n false;
             TsTranspose 7 "tp_q"%string r_qt r_qr qp dh_n in_dt false ] ++ init_m_stmts) in
        let ba7 := tpb_free ba6 t_qr in
        let emit_kv_step (bk_in : tp_builder) (kvp : nat) (kv0 : tix_expr)
            (hoist_iv_opt : option tix_expr) (is_first : bool) : tp_builder :=
          let dims_kv := Some (qp, kvp) in
          let '(bk_k, r_kt_use, k_frees) :=
            if wide_kv then
              let '(bx1, t_kr, r_kr) := tpb_alloc bk_in "k_r"%string 128%nat [dh_n] in_dt false in
              let '(bx2, t_kt, r_kt) := tpb_alloc bx1 "k_t"%string dh_n [512%nat] in_dt false in
              let kc_off := TixMul (TixVar "kc"%string) (TixConst 128) in
              let bx3 := tpb_emit bx2
                (TsFor "kc"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
                   [ TsHbmLoad r_kr (mk_k (tix_simplify (TixAdd kv0 kc_off)) 128%nat) 128%nat dh_n false;
                     TsTranspose 6 "tp_k"%string
                       (tile_slice2 r_kt (TixConst 0) dh_n kc_off 128%nat)
                       r_kr 128%nat dh_n in_dt false ]) in
              (bx3, r_kt, [t_kt; t_kr])
            else
              match kv_hoist_opt, hoist_iv_opt with
              | Some (_, r_kth, _, _), Some hiv =>
                  (bk_in, tile_slice3_mid r_kth dh_n hiv kvp, [])
              | _, _ =>
                  let '(bx1, t_kr, r_kr) := tpb_alloc bk_in "k_r"%string kvp [dh_n] in_dt false in
                  let '(bx2, t_kt, r_kt) := tpb_alloc bx1 "k_t"%string dh_n [kvp] in_dt false in
                  let bx3 := tpb_emits bx2
                    [ TsHbmLoad r_kr (mk_k kv0 kvp) kvp dh_n false;
                      TsTranspose 6 "tp_k"%string r_kt r_kr kvp dh_n in_dt false ] in
                  (bx3, r_kt, [t_kt; t_kr])
              end in
          let '(bk_p1, pqk) := tpb_alloc_accum bk_k 0 "psum_qk"%string qp kvp in
          let '(bk5, t_s, r_s) := tpb_alloc bk_p1 "s_t"%string qp [kvp] TileF32 false in
          let mask_stmts :=
            if is_causal then
              [TsCausalMask r_s r_s kvp (tix_simplify (TixSub q0 kv0)) (TscSci (-1) 30)]
            else [] in
          let bk_qk := tpb_emits bk5
            ([ TsContraction 0 pqk r_qt r_kt_use qp dh_n kvp in_dt TamOverwrite false;
               TsAccumDrain r_s 0 (tile_buf_ref_name (tr_id pqk)) qp kvp scale_sc_opt false ] ++
             mask_stmts) in
          let '(bk13, sm_frees) :=
            if is_first then
              let bx := tpb_emits bk_qk
                [ TsRowReduce r_m r_s TileRedMax 1%nat qp kvp;
                  TsElemScalar r_s r_s TileBinSub (TscRef r_m) None false dims_kv;
                  TsElemLut r_s r_s TileLutExp None None false dims_kv;
                  TsRowReduce r_l r_s TileRedAdd 1%nat qp kvp ] in
              (bx, [])
            else
              let '(bx6, t_mb, r_mb) := tpb_alloc bk_qk "m_b"%string qp [1%nat] TileF32 false in
              let '(bx7, t_mn, r_mn) := tpb_alloc bx6 "m_n"%string qp [1%nat] TileF32 false in
              let '(bx8, t_al, r_al) := tpb_alloc bx7 "alp"%string qp [1%nat] TileF32 false in
              let '(bx9, t_lb, r_lb) := tpb_alloc bx8 "l_b"%string qp [1%nat] TileF32 false in
              let bx10 := tpb_emits bx9
                [ TsRowReduce r_mb r_s TileRedMax 1%nat qp kvp;
                  TsElemBinary r_mn r_m r_mb TileBinMax dims_1;
                  TsElemBinary r_al r_m r_mn TileBinSub dims_1;
                  TsElemLut r_al r_al TileLutExp None None false dims_1;
                  TsElemScalar r_s r_s TileBinSub (TscRef r_mn) None false dims_kv;
                  TsElemLut r_s r_s TileLutExp None None false dims_kv;
                  TsRowReduce r_lb r_s TileRedAdd 1%nat qp kvp;
                  TsElemBinary r_l r_l r_al TileBinMul dims_1;
                  TsElemBinary r_l r_l r_lb TileBinAdd dims_1;
                  TsElemScalar r_o r_o TileBinMul (TscRef r_al) None false dims_d;
                  TsElemUnaryExact r_m r_mn TileUnaryCopy false dims_1 ] in
              (bx10, [t_lb; t_al; t_mn; t_mb]) in
          let '(bk14, r_p_in, t_pc_l) :=
            if tile_dtype_eqb in_dt TileF32 then (bk13, r_s, [])
            else
              let '(bx, tp, rp_) := tpb_alloc bk13 "p_c"%string qp [kvp] in_dt false in
              (tpb_emit bx (TsElemUnaryExact rp_ r_s (TileUnaryCast in_dt) false dims_kv), rp_, [tp]) in
          let '(bk16, pv_all_frees) :=
            if wide_kv then
              let '(bp0, ppv) := tpb_alloc_accum bk14 1 "psum_pv"%string qp dh_n in
              let '(bp2, t_pt, r_pt) := tpb_alloc bp0 "p_t"%string 128%nat [qp] in_dt false in
              let '(bp3, t_v, r_v) := tpb_alloc bp2 "v_t"%string 128%nat [dh_n] in_dt false in
              let pvc_off := TixMul (TixVar "pvc"%string) (TixConst 128) in
              let bp4 := tpb_emit bp3
                (TsFor "pvc"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                   [ TsTranspose 5 "tp_p"%string r_pt
                       (tile_slice2 r_p_in (TixConst 0) qp pvc_off 128%nat)
                       qp 128%nat in_dt false;
                     TsHbmLoad r_v (mk_v (tix_simplify (TixAdd kv0 pvc_off)) 128%nat) 128%nat dh_n false;
                     TsContraction 1 ppv r_pt r_v qp 128%nat dh_n in_dt (TamOnLoopIv "pvc"%string) false ]) in
              if is_first then
                let bx := tpb_emit bp4 (TsAccumDrain r_o 1 (tile_buf_ref_name (tr_id ppv)) qp dh_n None false) in
                (bx, [t_v; t_pt])
              else
                let '(bx1, t_pv, r_pv) := tpb_alloc bp4 "pv_f"%string qp [dh_n] TileF32 false in
                let bx2 := tpb_emits bx1
                  [ TsAccumDrain r_pv 1 (tile_buf_ref_name (tr_id ppv)) qp dh_n None false;
                    TsElemBinary r_o r_o r_pv TileBinAdd dims_d ] in
                (bx2, [t_pv; t_v; t_pt])
            else
              let '(bk15, t_pt, r_pt) := tpb_alloc bk14 "p_t"%string kvp [qp] in_dt false in
              let '(bk_v, r_v_use, v_frees) :=
                match kv_hoist_opt, hoist_iv_opt with
                | Some (_, _, _, r_vh), Some hiv =>
                    (bk15, tile_slice3_mid r_vh kvp hiv dh_n, [])
                | _, _ =>
                    let '(bx1, t_v, r_v) := tpb_alloc bk15 "v_t"%string kvp [dh_n] in_dt false in
                    let bx2 := tpb_emit bx1 (TsHbmLoad r_v (mk_v kv0 kvp) kvp dh_n false) in
                    (bx2, r_v, [t_v])
                end in
              let '(bk_v2, ppv) := tpb_alloc_accum bk_v 1 "psum_pv"%string qp dh_n in
              if is_first then
                let bx := tpb_emits bk_v2
                  [ TsTranspose 5 "tp_p"%string r_pt r_p_in qp kvp in_dt false;
                    TsContraction 1 ppv r_pt r_v_use qp kvp dh_n in_dt TamOverwrite false;
                    TsAccumDrain r_o 1 (tile_buf_ref_name (tr_id ppv)) qp dh_n None false ] in
                (bx, v_frees ++ [t_pt])
              else
                let '(bx1, t_pv, r_pv) := tpb_alloc bk_v2 "pv_f"%string qp [dh_n] TileF32 false in
                let bx2 := tpb_emits bx1
                  [ TsTranspose 5 "tp_p"%string r_pt r_p_in qp kvp in_dt false;
                    TsContraction 1 ppv r_pt r_v_use qp kvp dh_n in_dt TamOverwrite false;
                    TsAccumDrain r_pv 1 (tile_buf_ref_name (tr_id ppv)) qp dh_n None false;
                    TsElemBinary r_o r_o r_pv TileBinAdd dims_d ] in
                (bx2, t_pv :: v_frees ++ [t_pt]) in
          tpb_frees bk16 (pv_all_frees ++ t_pc_l ++ sm_frees ++ [t_s] ++ k_frees) in
        let kv_hi :=
          if use_causal_trip && is_causal && Z.eqb sq skv && Nat.eqb kv_rem 0%nat && Nat.eqb bq bkv then
            TixAdd (TixVar "qi"%string) (TixConst 1)
          else TixConst (Z.of_nat kv_full) in
        let ba8 :=
          if peel_first_kv then
            let ba_f := emit_kv_step ba7 bkv (TixConst 0) None true in
            let bk1 := emit_kv_step (tpb_from (tpb_next_tid ba_f)) bkv
                         (TixMul (TixAdd (TixVar "kvi"%string) (TixConst 1)) (TixConst (Z.of_nat bkv)))
                         None false in
            tpb_emit {| tpb_next_tid := tpb_next_tid bk1; tpb_stmts_rev := tpb_stmts_rev ba_f |}
              (TsFor "kvi"%string (TixConst 0) (TixConst (Z.of_nat (kv_full - 1))) (TixConst 1)
                 TlkSequential (tpb_finish bk1))
          else if Nat.eqb kv_full 1%nat && negb use_causal_trip then
            emit_kv_step ba7 bkv (TixConst 0) (if hoist_kv then Some (TixConst 0) else None) false
          else
            let hiv_opt := if hoist_kv then Some (TixVar "kvi"%string) else None in
            let bk1 := emit_kv_step (tpb_from (tpb_next_tid ba7)) bkv
                         (TixMul (TixVar "kvi"%string) (TixConst (Z.of_nat bkv))) hiv_opt false in
            tpb_emit {| tpb_next_tid := tpb_next_tid bk1; tpb_stmts_rev := tpb_stmts_rev ba7 |}
              (TsFor "kvi"%string (TixConst 0) kv_hi (TixConst 1) TlkSequential (tpb_finish bk1)) in
        let ba9 :=
          if Nat.eqb kv_rem 0%nat then ba8
          else emit_kv_step ba8 kv_rem (TixConst (Z.of_nat (kv_full * bkv))) None false in
        let '(ba10, t_li, r_li) := tpb_alloc ba9 "l_inv"%string qp [1%nat] TileF32 false in
        let ba11 := tpb_emits ba10
          [ TsElemLut r_li r_l TileLutRecip None None false dims_1;
            TsElemScalar r_o r_o TileBinMul (TscRef r_li) None false dims_d ] in
        let '(ba12, r_out, t_o_l) :=
          if tile_dtype_eqb out_dt TileF32 then (ba11, r_o, [])
          else
            let '(bx, to, ro) := tpb_alloc ba11 "o_c"%string qp [dh_n] out_dt false in
            (tpb_emit bx (TsElemUnaryExact ro r_o (TileUnaryCast out_dt) false dims_d), ro, [to]) in
        let ba13 := tpb_emit ba12 (TsHbmStore (mk_o q0 qp) r_out qp dh_n) in
        tpb_frees ba13 (t_o_l ++ [t_li; t_o; t_l; t_m; t_qt]) in
      let b1 :=
        if Nat.eqb q_full 1%nat then emit_q_band b_h0 bq (TixConst 0) false
        else
          let bm1 := emit_q_band (tpb_from (tpb_next_tid b_h0)) bq
                       (TixMul (TixVar "qi"%string) (TixConst (Z.of_nat bq))) true in
          tpb_emit {| tpb_next_tid := tpb_next_tid bm1; tpb_stmts_rev := tpb_stmts_rev b_h0 |}
            (TsFor "qi"%string (TixConst 0) (TixConst (Z.of_nat q_full)) (TixConst 1) TlkParallel
               (tpb_finish bm1)) in
      let b2 :=
        if Nat.eqb q_rem 0%nat then b1
        else emit_q_band b1 q_rem (TixConst (Z.of_nat (q_full * bq))) false in
      let b3 :=
        match kv_hoist_opt with
        | Some (t_kth, _, t_vh, _) => tpb_frees b2 [t_vh; t_kth]
        | None => b2
        end in
      let body :=
        if is_4d then
          [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel
             [TsFor "qh"%string (TixConst 0) (TixConst nqh) (TixConst 1) TlkParallel (tpb_finish b3)]]
        else if is_3d_heads then
          [TsFor "qh"%string (TixConst 0) (TixConst nqh) (TixConst 1) TlkParallel (tpb_finish b3)]
        else if is_3d_batch then
          [TsFor "bi"%string (TixConst 0) (TixConst bsz) (TixConst 1) TlkParallel (tpb_finish b3)]
        else tpb_finish b3 in
      Some (trn_finalize_program sym arch sched decls arg_bufs wr_bufs disc 1 body)
  end
  end
  end.

(** ** 5. Google TPU Single-Stage & Multi-Stage Lowerers ([tpu_v5e] / [tpu_v6e]) *)

Definition tpu_zero_if (cond : bool) (tid : nat) (r : tile_ref) : list tile_stmt :=
  if cond then [TsZeroTile tid (tile_buf_ref_name (tr_id r))] else [].

(** Helper: emit tiled / 4-semaphore double-buffered ping-pong TPU MXU K-reduction
    loop for [r_c = A[r0, :] @ B[b_row_base + :, c0]] over [(rp, cp)] with exact
    odd-tile and ragged-tail peeling so [last_off + req <= dim_size] holds strictly. *)
Definition emit_tpu_k_loop_pp
    (mxu : nat) (k_z : Z) (lb rb : nat)
    (t_a0 : nat) (r_a0 : tile_ref) (t_b0 : nat) (r_b0 : tile_ref)
    (pp_opt : option (nat * tile_ref * nat * tile_ref))
    (r_c : tile_ref) (r0 c0 : tix_expr) (rp cp : nat) (b_row_base : Z)
    : list tile_stmt :=
  let mxu_z := Z.of_nat mxu in
  let k_n := Z.to_nat k_z in
  let k_full := (k_n / mxu)%nat in
  let k_rem := Nat.modulo k_n mxu in
  let k_main_hi := Z.of_nat (k_full * mxu)%nat in
  let need_za := negb (Nat.eqb rp mxu) in
  let need_zb := negb (Nat.eqb cp mxu) in
  let mk_b_row (k_off : tix_expr) : tix_expr :=
    if Z.eqb b_row_base 0 then k_off
    else tix_simplify (TixAdd (TixConst b_row_base) k_off) in
  let k_main_stmts :=
    if Nat.eqb k_full 0%nat then []
    else if Nat.eqb k_full 1%nat then
      tpu_zero_if need_za t_a0 r_a0 ++ tpu_zero_if need_zb t_b0 r_b0 ++
      [ TsHbmLoad r_a0 (hbm_ref2 lb (buf_var lb) r0 (TixConst 0) rp mxu) rp mxu false;
        TsHbmLoad r_b0 (hbm_ref2 rb (buf_var rb) (mk_b_row (TixConst 0)) c0 mxu cp) mxu cp false;
        TsContraction 0 r_c r_a0 r_b0 mxu mxu mxu TileBF16 TamOverwrite false ]
    else
      match pp_opt with
      | Some (t_a1, r_a1, t_b1, r_b1) =>
          let k_pairs := (k_full / 2)%nat in
          let k_odd := Nat.modulo k_full 2%nat in
          let k_even_hi := Z.of_nat (k_pairs * 2 * mxu)%nat in
          let pair_body (k0_e : tix_expr) (am0 : tile_acc_mode) : list tile_stmt :=
            let k1_e := tix_simplify (TixAdd k0_e (TixConst mxu_z)) in
            tpu_zero_if need_za t_a0 r_a0 ++ tpu_zero_if need_zb t_b0 r_b0 ++
            tpu_zero_if need_za t_a1 r_a1 ++ tpu_zero_if need_zb t_b1 r_b1 ++
            [ TsHbmLoad r_a0 (hbm_ref2 lb (buf_var lb) r0 k0_e rp mxu) rp mxu false;
              TsHbmLoad r_b0 (hbm_ref2 rb (buf_var rb) (mk_b_row k0_e) c0 mxu cp) mxu cp false;
              TsHbmLoad r_a1 (hbm_ref2 lb (buf_var lb) r0 k1_e rp mxu) rp mxu false;
              TsHbmLoad r_b1 (hbm_ref2 rb (buf_var rb) (mk_b_row k1_e) c0 mxu cp) mxu cp false;
              TsContraction 0 r_c r_a0 r_b0 mxu mxu mxu TileBF16 am0 false;
              TsContraction 0 r_c r_a1 r_b1 mxu mxu mxu TileBF16 TamAccum false ] in
          let pairs_s :=
            if Nat.eqb k_pairs 1%nat then pair_body (TixConst 0) TamOverwrite
            else
              [ TsFor "k0"%string (TixConst 0) (TixConst k_even_hi) (TixConst (2 * mxu_z)) TlkReduce
                  (pair_body (TixVar "k0"%string) (TamOnLoopIv "k0"%string)) ] in
          let odd_s :=
            if Nat.eqb k_odd 0%nat then []
            else
              tpu_zero_if need_za t_a0 r_a0 ++ tpu_zero_if need_zb t_b0 r_b0 ++
              [ TsHbmLoad r_a0 (hbm_ref2 lb (buf_var lb) r0 (TixConst k_even_hi) rp mxu) rp mxu false;
                TsHbmLoad r_b0 (hbm_ref2 rb (buf_var rb) (mk_b_row (TixConst k_even_hi)) c0 mxu cp) mxu cp false;
                TsContraction 0 r_c r_a0 r_b0 mxu mxu mxu TileBF16 TamAccum false ] in
          pairs_s ++ odd_s
      | None =>
          [ TsFor "k0"%string (TixConst 0) (TixConst k_main_hi) (TixConst mxu_z) TlkReduce
              (tpu_zero_if need_za t_a0 r_a0 ++ tpu_zero_if need_zb t_b0 r_b0 ++
               [ TsHbmLoad r_a0 (hbm_ref2 lb (buf_var lb) r0 (TixVar "k0"%string) rp mxu) rp mxu false;
                 TsHbmLoad r_b0 (hbm_ref2 rb (buf_var rb) (mk_b_row (TixVar "k0"%string)) c0 mxu cp) mxu cp false;
                 TsContraction 0 r_c r_a0 r_b0 mxu mxu mxu TileBF16 (TamOnLoopIv "k0"%string) false ]) ]
      end in
  let k_rem_stmts :=
    if Nat.eqb k_rem 0%nat then []
    else
      let am := if Nat.eqb k_full 0%nat then TamOverwrite else TamAccum in
      [ TsZeroTile t_a0 (tile_buf_ref_name (tr_id r_a0));
        TsZeroTile t_b0 (tile_buf_ref_name (tr_id r_b0));
        TsHbmLoad r_a0 (hbm_ref2 lb (buf_var lb) r0 (TixConst k_main_hi) rp k_rem) rp k_rem false;
        TsHbmLoad r_b0 (hbm_ref2 rb (buf_var rb) (mk_b_row (TixConst k_main_hi)) c0 k_rem cp) k_rem cp false;
        TsContraction 0 r_c r_a0 r_b0 mxu mxu mxu TileBF16 am false ] in
  k_main_stmts ++ k_rem_stmts.

Fixpoint tpu_alloc_n_tiles_aux (b : tp_builder) (prefix : string)
    (mxu idx rem : nat) (base_col : Z)
    : tp_builder * list (nat * tile_ref * Z * nat) :=
  match rem with
  | O => (b, [])
  | S r' =>
      let '(b1, tid, tr) :=
        tpb_alloc b (String.append prefix (nat_to_string idx)) mxu [mxu] TileF32 true in
      let '(b_end, rest) :=
        tpu_alloc_n_tiles_aux b1 prefix mxu (S idx) r' (base_col + Z.of_nat mxu) in
      (b_end, (tid, tr, base_col, mxu) :: rest)
  end.

Definition tpu_alloc_n_tiles (b : tp_builder) (prefix : string)
    (mxu n_full n_rem : nat)
    : tp_builder * list (nat * tile_ref * Z * nat) :=
  let '(b1, full_ts) := tpu_alloc_n_tiles_aux b prefix mxu 0%nat n_full 0 in
  if Nat.eqb n_rem 0%nat then (b1, full_ts)
  else
    let '(b2, tid, tr) :=
      tpb_alloc b1 (String.append prefix "rem"%string) mxu [mxu] TileF32 true in
    (b2, full_ts ++ [(tid, tr, Z.of_nat (n_full * mxu)%nat, n_rem)]).

Definition emit_tpu_silu_mul (r_gate r_up r_tmp1 r_tmp2 : tile_ref) (mxu : nat)
    : list tile_stmt :=
  let dims := Some (mxu, mxu) in
  [ TsElemUnaryExact r_tmp1 r_gate TileUnaryNeg false dims;
    TsElemLut r_tmp2 r_tmp1 TileLutExp None None false dims;
    TsElemScalar r_tmp2 r_tmp2 TileBinAdd (TscInt 1) None false dims;
    TsElemBinary r_gate r_gate r_tmp2 TileBinDiv dims;
    TsElemBinary r_gate r_gate r_up TileBinMul dims ].

Fixpoint tpu_unroll_batches (cnt bi : nat) (f : nat -> list tile_stmt)
    : list tile_stmt :=
  match cnt with
  | O => []
  | S c' => f bi ++ tpu_unroll_batches c' (S bi) f
  end.

(** Helper: emit TPU optional epilogue (scale, bias, residual add, ReLU/SiLU/Tanh,
    cast) using pre-allocated top-level VMEM tiles [(mxu, mxu)] and 4-semaphore
    double-buffered ping-pong K-loop when [k >= 2 * mxu]. *)
Definition lower_tpu_contraction (arch : string) (caps : tile_target_caps)
    (sym : string) (c : bound_contraction) : option tile_program :=
  let bsz := bc_batch c in
  let nqh := bc_n_q_heads c in
  let m := bc_m c in
  let n := bc_n c in
  let k := bc_k c in
  let lb := bc_lhs_buf c in
  let rb := bc_rhs_buf c in
  let ob := bc_out_buf c in
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt c) in
  let? rhs_dt := floating_to_tile_dtype caps (bc_rhs_fmt c) in
  let? out_dt := floating_to_tile_dtype caps (bc_out_fmt c) in
  if negb (Z.eqb bsz 1 && Z.eqb nqh 1 &&
           tile_dtype_eqb in_dt TileBF16 && tile_dtype_eqb rhs_dt TileBF16 &&
           negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
           negb (bc_causal c))
  then None else
  let scale_opt :=
    match bc_scale_raw c with
    | None => Some None
    | Some raw => option_map Some (fp32_bits_to_tpu_scalar raw)
    end in
  match scale_opt with
  | None => None
  | Some scale_sc_opt =>
      let mxu := ttc_tile_p caps in
      let mxu_z := Z.of_nat mxu in
      let bias_dt_chk := opt_opt_dtype caps (bc_bias_buf c) (bc_bias_fmt c) in
      let add_dt_chk := opt_opt_dtype caps (bc_add_buf c) (bc_add_fmt c) in
      match bias_dt_chk, add_dt_chk with
      | None, _ | _, None => None
      | Some bias_dt_opt, Some add_dt_opt =>
      let decls :=
        [mk_hbm_decl_2d lb (buf_var lb) m k TileBF16 false false;
         mk_hbm_decl_2d rb (buf_var rb) k n TileBF16 false false] ++
        (match bias_dt_opt with
         | Some (bb, bdt) => [mk_hbm_decl_2d bb (buf_var bb) 1 n bdt false false]
         | None => []
         end) ++
        (match add_dt_opt with
         | Some (db, ddt) => [mk_hbm_decl_2d db (buf_var db) m n ddt false false]
         | None => []
         end) ++
        [mk_hbm_decl_2d ob (buf_var ob) m n out_dt true false] in
      let arg_bufs := map thd_buf_id decls in
      let wr_bufs := [ob] in
      let m_full := (Z.to_nat m / mxu)%nat in
      let m_rem := Nat.modulo (Z.to_nat m) mxu in
      let n_full := (Z.to_nat n / mxu)%nat in
      let n_rem := Nat.modulo (Z.to_nat n) mxu in
      let k_full := (Z.to_nat k / mxu)%nat in
      let m_main_hi := Z.of_nat (m_full * mxu)%nat in
      let n_main_hi := Z.of_nat (n_full * mxu)%nat in
      let use_pp := Nat.leb 2%nat k_full in
      (* Top-level VMEM allocations: ALL MXU operand tiles zeroed = true [M-6]! *)
      let b0 := tpb_empty in
      let '(b1, t_a, r_a) := tpb_alloc b0 "a0_vmem"%string mxu [mxu] TileBF16 true in
      let '(b2, t_b, r_b) := tpb_alloc b1 "b0_vmem"%string mxu [mxu] TileBF16 true in
      let '(b2p, pp_opt, pp_frees) :=
        if use_pp then
          let '(bp1, t_a1, r_a1) := tpb_alloc b2 "a1_vmem"%string mxu [mxu] TileBF16 true in
          let '(bp2, t_b1, r_b1) := tpb_alloc bp1 "b1_vmem"%string mxu [mxu] TileBF16 true in
          (bp2, Some (t_a1, r_a1, t_b1, r_b1), [t_b1; t_a1])
        else (b2, None, []) in
      let '(b3, t_c, r_c) := tpb_alloc b2p "c_vmem"%string mxu [mxu] TileF32 true in
      let '(b4, t_co_opt, r_co) :=
        if tile_dtype_eqb out_dt TileF32 then (b3, None, r_c)
        else
          let '(bx, to, ro) := tpb_alloc b3 "co_vmem"%string mxu [mxu] out_dt true in
          (bx, Some to, ro) in
      let '(b5, bias_alloc_opt) :=
        match bias_dt_opt with
        | None => (b4, None)
        | Some (bb, bdt) =>
            let '(ba, t_b1, r_b1) := tpb_alloc b4 "bias1_vmem"%string 1%nat [mxu] bdt true in
            let '(ba0, t_b1f_opt, r_b1f) :=
              if tile_dtype_eqb bdt TileF32 then (ba, None, r_b1)
              else
                let '(bc, tb1f, rb1f) := tpb_alloc ba "b1f_vmem"%string 1%nat [mxu] TileF32 true in
                (bc, Some tb1f, rb1f) in
            let '(ba1, t_bb, r_bb) := tpb_alloc ba0 "bb_vmem"%string mxu [mxu] TileF32 true in
            (ba1, Some (bb, bdt, t_b1, r_b1, t_b1f_opt, r_b1f, t_bb, r_bb))
        end in
      let '(b6, add_alloc_opt) :=
        match add_dt_opt with
        | None => (b5, None)
        | Some (db, ddt) =>
            let '(ba, t_d, r_d) := tpb_alloc b5 "d_vmem"%string mxu [mxu] ddt true in
            let '(ba1, t_df_opt, r_df) :=
              if tile_dtype_eqb ddt TileF32 then (ba, None, r_d)
              else
                let '(bc, tdf, rdf) := tpb_alloc ba "df_vmem"%string mxu [mxu] TileF32 true in
                (bc, Some tdf, rdf) in
            (ba1, Some (db, ddt, t_d, r_d, t_df_opt, r_df))
        end in
      let '(b7, epi_tmp_opt) :=
        match bc_epilogue c with
        | EpiSilu =>
            let '(ba, t1, r1) := tpb_alloc b6 "ep1"%string mxu [mxu] TileF32 false in
            let '(ba1, t2, r2) := tpb_alloc ba "ep2"%string mxu [mxu] TileF32 false in
            (ba1, Some (t1, r1, t2, r2))
        | _ => (b6, None)
        end in
      let dims := Some (mxu, mxu) in
      let emit_tile_block (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
        let k_stmts := emit_tpu_k_loop_pp mxu k lb rb t_a r_a t_b r_b pp_opt r_c r0 c0 rp cp 0 in
        let sc_stmts :=
          match scale_sc_opt with
          | None => []
          | Some sc => [TsElemScalar r_c r_c TileBinMul sc None false dims]
          end in
        let bias_stmts :=
          match bias_alloc_opt with
          | None => []
          | Some (bb, bdt, _, r_b1, _, r_b1f, _, r_bb) =>
              [ TsHbmLoad r_b1 (hbm_ref2 bb (buf_var bb) (TixConst 0) c0 1%nat cp) 1%nat cp true ] ++
              (if tile_dtype_eqb bdt TileF32 then []
               else [TsElemUnaryExact r_b1f r_b1 (TileUnaryCast TileF32) false (Some (1%nat, mxu))]) ++
              [ TsBroadcastRow r_bb r_b1f mxu mxu TileF32;
                TsElemBinary r_c r_c r_bb TileBinAdd dims ]
          end in
        let add_stmts :=
          match add_alloc_opt with
          | None => []
          | Some (db, ddt, _, r_d, _, r_df) =>
              [ TsHbmLoad r_d (hbm_ref2 db (buf_var db) r0 c0 rp cp) rp cp true ] ++
              (if tile_dtype_eqb ddt TileF32 then []
               else [TsElemUnaryExact r_df r_d (TileUnaryCast TileF32) false dims]) ++
              [ TsElemBinary r_c r_c r_df TileBinAdd dims ]
          end in
        let act_stmts :=
          match bc_epilogue c, epi_tmp_opt with
          | EpiNone, _ => []
          | EpiRelu, _ => [TsElemScalar r_c r_c TileBinMax (TscInt 0) None false dims]
          | EpiTanh, _ => [TsElemLut r_c r_c TileLutTanh None None false dims]
          | EpiSilu, Some (_, r1, _, r2) =>
              [ TsElemUnaryExact r1 r_c TileUnaryNeg false dims;
                TsElemLut r2 r1 TileLutExp None None false dims;
                TsElemScalar r2 r2 TileBinAdd (TscInt 1) None false dims;
                TsElemBinary r_c r_c r2 TileBinDiv dims ]
          | EpiSilu, None => []
          end in
        let cast_store :=
          (if tile_dtype_eqb out_dt TileF32 then []
           else [TsElemUnaryExact r_co r_c (TileUnaryCast out_dt) false dims]) ++
          [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_co rp cp ] in
        k_stmts ++ sc_stmts ++ bias_stmts ++ add_stmts ++ act_stmts ++ cast_store in
      let emit_row_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
        (if Nat.eqb n_full 0%nat then []
         else if Nat.eqb n_full 1%nat then emit_tile_block r0 (TixConst 0) rp mxu
         else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_tile_block r0 (TixVar "n0"%string) rp mxu)]) ++
        (if Nat.eqb n_rem 0%nat then []
         else emit_tile_block r0 (TixConst n_main_hi) rp n_rem) in
      let compute_stmts :=
        (if Nat.eqb m_full 0%nat then []
         else if Nat.eqb m_full 1%nat then emit_row_band (TixConst 0) mxu
         else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_row_band (TixVar "m0"%string) mxu)]) ++
        (if Nat.eqb m_rem 0%nat then []
         else emit_row_band (TixConst m_main_hi) m_rem) in
      let b8 := tpb_emits b7 compute_stmts in
      let frees :=
        (match epi_tmp_opt with Some (t1, _, t2, _) => [t2; t1] | None => [] end) ++
        (match add_alloc_opt with
         | Some (_, _, td, _, Some tdf, _) => [tdf; td]
         | Some (_, _, td, _, None, _) => [td]
         | None => []
         end) ++
        (match bias_alloc_opt with
         | Some (_, _, tb1, _, Some tb1f, _, tbb, _) => [tbb; tb1f; tb1]
         | Some (_, _, tb1, _, None, _, tbb, _) => [tbb; tb1]
         | None => []
         end) ++
        (match t_co_opt with Some t => [t] | None => [] end) ++
        [t_c] ++ pp_frees ++ [t_b; t_a] in
      let b9 := tpb_frees b8 frees in
      Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs [] (tpb_finish b9))
      end
  end.

(** TPU Row-Reduction Lowerer (RMSNorm & OnlineSoftmax, aligned + ragged [70x200]). *)
Definition lower_tpu_row_reduce (arch : string) (caps : tile_target_caps)
    (sym : string) (rr : bound_row_reduce) : option tile_program :=
  let rows := brr_rows rr in
  let cols := brr_cols rr in
  let cols_n := Z.to_nat cols in
  let xb := brr_in_buf rr in
  let ob := brr_out_buf rr in
  let? in_dt := floating_to_tile_dtype caps (brr_in_fmt rr) in
  let? out_dt := floating_to_tile_dtype caps (brr_out_fmt rr) in
  let tm := Nat.min (ttc_tile_p caps) (Z.to_nat rows) in
  let tm_z := Z.of_nat tm in
  let m_full := (Z.to_nat rows / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat rows) tm in
  let m_main_hi := Z.of_nat (m_full * tm) in
  match brr_kind rr with
  | RrkRmsNorm eps_raw res_opt w_opt =>
      match fp32_bits_to_tpu_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_cols_sc := TscRatio 1 cols in
          let? res_dt_opt := opt_opt_dtype caps res_opt (brr_res_fmt rr) in
          let? w_dt_opt := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          let decls :=
            [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false] ++
            (match res_dt_opt with
             | Some (rb, rdt) => [mk_hbm_decl_2d rb (buf_var rb) rows cols rdt false false]
             | None => []
             end) ++
            (match w_dt_opt with
             | Some (wb, wdt) => [mk_hbm_decl_2d wb (buf_var wb) 1 cols wdt false false]
             | None => []
             end) ++
            [mk_hbm_decl_2d ob (buf_var ob) rows cols out_dt true false] in
          let arg_bufs := map thd_buf_id decls in
          let wr_bufs := [ob] in
          let b0 := tpb_empty in
          let '(b1, t_x, r_x) := tpb_alloc b0 "x_vm"%string tm [cols_n] in_dt true in
          let '(b2, t_xf_opt, r_xf) :=
            if tile_dtype_eqb in_dt TileF32 then (b1, None, r_x)
            else
              let '(bx, t, r) := tpb_alloc b1 "xf_vm"%string tm [cols_n] TileF32 true in
              (bx, Some t, r) in
          let '(b3, res_alloc_opt) :=
            match res_dt_opt with
            | None => (b2, None)
            | Some (rb, rdt) =>
                let '(ba, tr, rr_) := tpb_alloc b2 "r_vm"%string tm [cols_n] rdt true in
                let '(ba1, trf_opt, rrf) :=
                  if tile_dtype_eqb rdt TileF32 then (ba, None, rr_)
                  else
                    let '(bc, t, r) := tpb_alloc ba "rf_vm"%string tm [cols_n] TileF32 true in
                    (bc, Some t, r) in
                (ba1, Some (rb, rdt, tr, rr_, trf_opt, rrf))
            end in
          let '(b4, w_alloc_opt) :=
            match w_dt_opt with
            | None => (b3, None)
            | Some (wb, wdt) =>
                let '(ba, tw, rw) := tpb_alloc b3 "w_vm"%string 1%nat [cols_n] wdt true in
                let '(ba1, twf_opt, rwf) :=
                  if tile_dtype_eqb wdt TileF32 then (ba, None, rw)
                  else
                    let '(bc, t, r) := tpb_alloc ba "wf_vm"%string 1%nat [cols_n] TileF32 true in
                    (bc, Some t, r) in
                let '(ba2, twb, rwb) := tpb_alloc ba1 "wb_vm"%string tm [cols_n] TileF32 true in
                (ba2, Some (wb, wdt, tw, rw, twf_opt, rwf, twb, rwb))
            end in
          let '(b5, t_sq, r_sq) := tpb_alloc b4 "sq_vm"%string tm [cols_n] TileF32 false in
          let '(b6, t_ss, r_ss) := tpb_alloc b5 "ss_vm"%string tm [1%nat] TileF32 false in
          let '(b7, t_y, r_y) := tpb_alloc b6 "y_vm"%string tm [cols_n] TileF32 false in
          let '(b8, t_yo_opt, r_yo) :=
            if tile_dtype_eqb out_dt TileF32 then (b7, None, r_y)
            else
              let '(bx, t, r) := tpb_alloc b7 "yo_vm"%string tm [cols_n] out_dt false in
              (bx, Some t, r) in
          let dims := Some (tm, cols_n) in
          let dims1 := Some (tm, 1%nat) in
          let w_init :=
            match w_alloc_opt with
            | None => []
            | Some (wb, wdt, _, rw, _, rwf, _, rwb) =>
                [ TsHbmLoad rw (hbm_ref2 wb (buf_var wb) (TixConst 0) (TixConst 0) 1%nat cols_n) 1%nat cols_n false ] ++
                (if tile_dtype_eqb wdt TileF32 then []
                 else [TsElemUnaryExact rwf rw (TileUnaryCast TileF32) false (Some (1%nat, cols_n))]) ++
                [ TsBroadcastRow rwb rwf tm cols_n TileF32 ]
            end in
          let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
            [ TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp cols_n) rp cols_n true ] ++
            (if tile_dtype_eqb in_dt TileF32 then []
             else [TsElemUnaryExact r_xf r_x (TileUnaryCast TileF32) false dims]) ++
            (match res_alloc_opt with
             | None => []
             | Some (rb, rdt, _, rr_, _, rrf) =>
                 [ TsHbmLoad rr_ (hbm_ref2 rb (buf_var rb) r0 (TixConst 0) rp cols_n) rp cols_n true ] ++
                 (if tile_dtype_eqb rdt TileF32 then []
                  else [TsElemUnaryExact rrf rr_ (TileUnaryCast TileF32) false dims]) ++
                 [ TsElemBinary r_xf r_xf rrf TileBinAdd dims ]
             end) ++
            [ TsElemUnaryExact r_sq r_xf TileUnarySquare false dims;
              TsRowReduce r_ss r_sq TileRedAdd 1%nat tm cols_n;
              TsElemScalar r_ss r_ss TileBinMul inv_cols_sc (Some (TileBinAdd, eps_sc)) false dims1;
              TsElemLut r_ss r_ss TileLutRsqrt None None false dims1;
              TsElemScalar r_y r_xf TileBinMul (TscRef r_ss) None false dims ] ++
            (match w_alloc_opt with
             | None => []
             | Some (_, _, _, _, _, _, _, rwb) => [TsElemBinary r_y r_y rwb TileBinMul dims]
             end) ++
            (if tile_dtype_eqb out_dt TileF32 then []
             else [TsElemUnaryExact r_yo r_y (TileUnaryCast out_dt) false dims]) ++
            [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 (TixConst 0) rp cols_n) r_yo rp cols_n ] in
          let compute_stmts :=
            w_init ++
            (if Nat.eqb m_full 0%nat then []
             else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) tm
             else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst tm_z) TlkParallel
                     (emit_band (TixVar "m0"%string) tm)]) ++
            (if Nat.eqb m_rem 0%nat then []
             else emit_band (TixConst m_main_hi) m_rem) in
          let b9 := tpb_emits b8 compute_stmts in
          let frees :=
            (match t_yo_opt with Some t => [t] | None => [] end) ++
            [t_y; t_ss; t_sq] ++
            (match w_alloc_opt with
             | Some (_, _, tw, _, Some twf, _, twb, _) => [twb; twf; tw]
             | Some (_, _, tw, _, None, _, twb, _) => [twb; tw]
             | None => []
             end) ++
            (match res_alloc_opt with
             | Some (_, _, tr, _, Some trf, _) => [trf; tr]
             | Some (_, _, tr, _, None, _) => [tr]
             | None => []
             end) ++
            (match t_xf_opt with Some t => [t] | None => [] end) ++
            [t_x] in
          let b10 := tpb_frees b9 frees in
          Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs [] (tpb_finish b10))
      end
  | RrkOnlineSoftmax sc_opt =>
      let sc_tpu_opt :=
        match sc_opt with
        | None => Some None
        | Some raw => option_map Some (fp32_bits_to_tpu_scalar raw)
        end in
      match sc_tpu_opt with
      | None => None
      | Some scale_sc_opt =>
          let decls :=
            [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false;
             mk_hbm_decl_2d ob (buf_var ob) rows cols out_dt true false] in
          let arg_bufs := [xb; ob] in
          let wr_bufs := [ob] in
          let b0 := tpb_empty in
          let '(b1, t_x, r_x) := tpb_alloc b0 "sx_vm"%string tm [cols_n] in_dt true in
          let '(b2, t_xf_opt, r_xf) :=
            if tile_dtype_eqb in_dt TileF32 then (b1, None, r_x)
            else
              let '(bx, t, r) := tpb_alloc b1 "sxf_vm"%string tm [cols_n] TileF32 true in
              (bx, Some t, r) in
          let '(b3, t_mx, r_mx) := tpb_alloc b2 "smx_vm"%string tm [1%nat] TileF32 false in
          let '(b4, t_ex, r_ex) := tpb_alloc b3 "sex_vm"%string tm [cols_n] TileF32 false in
          let '(b5, t_sm, r_sm) := tpb_alloc b4 "ssm_vm"%string tm [1%nat] TileF32 false in
          let '(b6, t_rc, r_rc) := tpb_alloc b5 "src_vm"%string tm [1%nat] TileF32 false in
          let '(b7, t_pr, r_pr) := tpb_alloc b6 "spr_vm"%string tm [cols_n] TileF32 false in
          let '(b8, t_yo_opt, r_yo) :=
            if tile_dtype_eqb out_dt TileF32 then (b7, None, r_pr)
            else
              let '(bx, t, r) := tpb_alloc b7 "syo_vm"%string tm [cols_n] out_dt false in
              (bx, Some t, r) in
          let dims := Some (tm, cols_n) in
          let dims1 := Some (tm, 1%nat) in
          let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
            [ TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 (TixConst 0) rp cols_n) rp cols_n true ] ++
            (if tile_dtype_eqb in_dt TileF32 then []
             else [TsElemUnaryExact r_xf r_x (TileUnaryCast TileF32) false dims]) ++
            (match scale_sc_opt with
             | None => []
             | Some sc => [TsElemScalar r_xf r_xf TileBinMul sc None false dims]
             end) ++
            [ TsRowReduce r_mx r_xf TileRedMax 1%nat tm cols_n;
              TsElemScalar r_ex r_xf TileBinSub (TscRef r_mx) None false dims;
              TsElemLut r_ex r_ex TileLutExp None None false dims;
              TsRowReduce r_sm r_ex TileRedAdd 1%nat tm cols_n;
              TsElemLut r_rc r_sm TileLutRecip None None false dims1;
              TsElemScalar r_pr r_ex TileBinMul (TscRef r_rc) None false dims ] ++
            (if tile_dtype_eqb out_dt TileF32 then []
             else [TsElemUnaryExact r_yo r_pr (TileUnaryCast out_dt) false dims]) ++
            [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 (TixConst 0) rp cols_n) r_yo rp cols_n ] in
          let compute_stmts :=
            (if Nat.eqb m_full 0%nat then []
             else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) tm
             else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst tm_z) TlkParallel
                     (emit_band (TixVar "m0"%string) tm)]) ++
            (if Nat.eqb m_rem 0%nat then []
             else emit_band (TixConst m_main_hi) m_rem) in
          let b9 := tpb_emits b8 compute_stmts in
          let frees :=
            (match t_yo_opt with Some t => [t] | None => [] end) ++
            [t_pr; t_rc; t_sm; t_ex; t_mx] ++
            (match t_xf_opt with Some t => [t] | None => [] end) ++
            [t_x] in
          let b10 := tpb_frees b9 frees in
          Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs [] (tpb_finish b10))
      end
  end.

(** TPU Generic Elementwise DAG & Split-Half RoPE Lowerer
    (covers Split-Half RoPE with independent H3 cos/sin dtypes, 4-in 3-out AdamW,
    unseen [tanh(a*x+b)], SiLU, etc.). *)
Definition lower_tpu_elementwise (arch : string) (caps : tile_target_caps)
    (sym : string) (ew : bound_elementwise_dag) : option tile_program :=
  if bew_is_rope ew then
    let rows := bew_rows ew in
    let cols := bew_cols ew in
    let half := bew_loop_cols ew in
    let half_n := Z.to_nat half in
    let xb := bew_rope_x_buf ew in
    let cb := bew_rope_cos_buf ew in
    let sb := bew_rope_sin_buf ew in
    let ob := bew_rope_out_buf ew in
    let? in_dt := floating_to_tile_dtype caps (bew_rope_in_fmt ew) in
    let? cos_dt := floating_to_tile_dtype caps (bew_rope_cos_fmt ew) in
    let? sin_dt := floating_to_tile_dtype caps (bew_rope_sin_fmt ew) in
    let? out_dt := floating_to_tile_dtype caps (bew_rope_out_fmt ew) in
    let decls :=
      [mk_hbm_decl_2d xb (buf_var xb) rows cols in_dt false false;
       mk_hbm_decl_2d cb (buf_var cb) rows half cos_dt false false;
       mk_hbm_decl_2d sb (buf_var sb) rows half sin_dt false false;
       mk_hbm_decl_2d ob (buf_var ob) rows cols out_dt true false] in
    let arg_bufs := [xb; cb; sb; ob] in
    let wr_bufs := [ob] in
    let tm := Nat.min (ttc_tile_p caps) (Z.to_nat rows) in
    let th := Nat.min (ttc_tile_f caps) half_n in
    let tm_z := Z.of_nat tm in
    let th_z := Z.of_nat th in
    let m_full := (Z.to_nat rows / tm)%nat in
    let m_rem := Nat.modulo (Z.to_nat rows) tm in
    let h_full := (half_n / th)%nat in
    let h_rem := Nat.modulo half_n th in
    let m_main_hi := Z.of_nat (m_full * tm)%nat in
    let h_main_hi := Z.of_nat (h_full * th)%nat in
    let dims := Some (tm, th) in
    let b0 := tpb_empty in
    let '(b1, t_xl, r_xl) := tpb_alloc b0 "rxl_vm"%string tm [th] in_dt true in
    let '(b2, t_xh, r_xh) := tpb_alloc b1 "rxh_vm"%string tm [th] in_dt true in
    let '(b3, t_cs, r_cs) := tpb_alloc b2 "rcs_vm"%string tm [th] cos_dt true in
    let '(b4, t_sn, r_sn) := tpb_alloc b3 "rsn_vm"%string tm [th] sin_dt true in
    let '(b5, r_xlf, r_xhf, f_xf) :=
      if tile_dtype_eqb in_dt TileF32 then (b4, r_xl, r_xh, [])
      else
        let '(ba, t1, r1) := tpb_alloc b4 "rxlf_vm"%string tm [th] TileF32 true in
        let '(bb, t2, r2) := tpb_alloc ba "rxhf_vm"%string tm [th] TileF32 true in
        (bb, r1, r2, [t2; t1]) in
    let '(b6, r_csf, f_cf) :=
      if tile_dtype_eqb cos_dt TileF32 then (b5, r_cs, [])
      else
        let '(ba, t1, r1) := tpb_alloc b5 "rcsf_vm"%string tm [th] TileF32 true in
        (ba, r1, [t1]) in
    let '(b7, r_snf, f_sf) :=
      if tile_dtype_eqb sin_dt TileF32 then (b6, r_sn, [])
      else
        let '(ba, t1, r1) := tpb_alloc b6 "rsnf_vm"%string tm [th] TileF32 true in
        (ba, r1, [t1]) in
    let '(b8, t_p1, r_p1) := tpb_alloc b7 "rp1_vm"%string tm [th] TileF32 false in
    let '(b9, t_p2, r_p2) := tpb_alloc b8 "rp2_vm"%string tm [th] TileF32 false in
    let '(b10, t_p3, r_p3) := tpb_alloc b9 "rp3_vm"%string tm [th] TileF32 false in
    let '(b11, t_p4, r_p4) := tpb_alloc b10 "rp4_vm"%string tm [th] TileF32 false in
    let '(b12, t_ylf, r_ylf) := tpb_alloc b11 "rylf_vm"%string tm [th] TileF32 false in
    let '(b13, t_yhf, r_yhf) := tpb_alloc b12 "ryhf_vm"%string tm [th] TileF32 false in
    let '(b14, r_ylo, r_yho, f_yo) :=
      if tile_dtype_eqb out_dt TileF32 then (b13, r_ylf, r_yhf, [])
      else
        let '(ba, t1, r1) := tpb_alloc b13 "rylo_vm"%string tm [th] out_dt false in
        let '(bb, t2, r2) := tpb_alloc ba "ryho_vm"%string tm [th] out_dt false in
        (bb, r1, r2, [t2; t1]) in
    let emit_rope_tile (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
      let c_hi := tix_simplify (TixAdd c0 (TixConst half)) in
      [ TsHbmLoad r_xl (hbm_ref2 xb (buf_var xb) r0 c0 rp cp) rp cp true;
        TsHbmLoad r_xh (hbm_ref2 xb (buf_var xb) r0 c_hi rp cp) rp cp true;
        TsHbmLoad r_cs (hbm_ref2 cb (buf_var cb) r0 c0 rp cp) rp cp true;
        TsHbmLoad r_sn (hbm_ref2 sb (buf_var sb) r0 c0 rp cp) rp cp true ] ++
      (if tile_dtype_eqb in_dt TileF32 then []
       else [ TsElemUnaryExact r_xlf r_xl (TileUnaryCast TileF32) false dims;
              TsElemUnaryExact r_xhf r_xh (TileUnaryCast TileF32) false dims ]) ++
      (if tile_dtype_eqb cos_dt TileF32 then []
       else [ TsElemUnaryExact r_csf r_cs (TileUnaryCast TileF32) false dims ]) ++
      (if tile_dtype_eqb sin_dt TileF32 then []
       else [ TsElemUnaryExact r_snf r_sn (TileUnaryCast TileF32) false dims ]) ++
      [ TsElemBinary r_p1 r_xlf r_csf TileBinMul dims;
        TsElemBinary r_p2 r_xhf r_snf TileBinMul dims;
        TsElemBinary r_ylf r_p1 r_p2 TileBinSub dims;
        TsElemBinary r_p3 r_xlf r_snf TileBinMul dims;
        TsElemBinary r_p4 r_xhf r_csf TileBinMul dims;
        TsElemBinary r_yhf r_p3 r_p4 TileBinAdd dims ] ++
      (if tile_dtype_eqb out_dt TileF32 then []
       else [ TsElemUnaryExact r_ylo r_ylf (TileUnaryCast out_dt) false dims;
              TsElemUnaryExact r_yho r_yhf (TileUnaryCast out_dt) false dims ]) ++
      [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_ylo rp cp;
        TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c_hi rp cp) r_yho rp cp ] in
    let emit_rope_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
      (if Nat.eqb h_full 0%nat then []
       else if Nat.eqb h_full 1%nat then emit_rope_tile r0 (TixConst 0) rp th
       else [TsFor "h0"%string (TixConst 0) (TixConst h_main_hi) (TixConst th_z) TlkParallel
               (emit_rope_tile r0 (TixVar "h0"%string) rp th)]) ++
      (if Nat.eqb h_rem 0%nat then []
       else emit_rope_tile r0 (TixConst h_main_hi) rp h_rem) in
    let compute_stmts :=
      (if Nat.eqb m_full 0%nat then []
       else if Nat.eqb m_full 1%nat then emit_rope_band (TixConst 0) tm
       else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst tm_z) TlkParallel
               (emit_rope_band (TixVar "m0"%string) tm)]) ++
      (if Nat.eqb m_rem 0%nat then []
       else emit_rope_band (TixConst m_main_hi) m_rem) in
    let b15 := tpb_emits b14 compute_stmts in
    let frees :=
      f_yo ++ [t_yhf; t_ylf; t_p4; t_p3; t_p2; t_p1] ++
      f_sf ++ f_cf ++ f_xf ++ [t_sn; t_cs; t_xh; t_xl] in
    let b16 := tpb_frees b15 frees in
    Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs [] (tpb_finish b16))
  else
  let rows := bew_rows ew in
  let cols := bew_cols ew in
  let is_2d := bew_is_2d ew in
  let stores := bew_stores ew in
  let sorted_ins := sort_in_bufs (bew_in_bufs ew) in
  let? sorted_ins_dt :=
    map_option (fun '(bid, fmt, off) =>
      let? dt := floating_to_tile_dtype caps fmt in Some (bid, dt, off)) sorted_ins in
  let? stores_dt :=
    map_option (fun st =>
      let? odt := floating_to_tile_dtype caps (bes_out_fmt st) in Some (st, odt)) stores in
  let in_decls := map (fun '(bid, dt, _) =>
    if is_2d then mk_hbm_decl_2d bid (buf_var bid) rows cols dt false false
    else mk_hbm_decl_1d bid (buf_var bid) rows dt false false) sorted_ins_dt in
  let out_decls := map (fun '(st, dt) =>
    let ob := bes_out_buf st in
    if is_2d then mk_hbm_decl_2d ob (buf_var ob) rows cols dt true false
    else mk_hbm_decl_1d ob (buf_var ob) rows dt true false) stores_dt in
  let decls := in_decls ++ out_decls in
  let arg_bufs := map thd_buf_id decls in
  let wr_bufs := map bes_out_buf stores in
  let tm := Nat.min (ttc_tile_p caps) (Z.to_nat rows) in
  let tn := if is_2d then Nat.min (ttc_tile_f caps) (Z.to_nat cols) else 1%nat in
  let tm_z := Z.of_nat tm in
  let tn_z := Z.of_nat tn in
  let m_full := (Z.to_nat rows / tm)%nat in
  let m_rem := Nat.modulo (Z.to_nat rows) tm in
  let n_full := if is_2d then (Z.to_nat cols / tn)%nat else 1%nat in
  let n_rem := if is_2d then Nat.modulo (Z.to_nat cols) tn else 0%nat in
  let m_main_hi := Z.of_nat (m_full * tm) in
  let n_main_hi := Z.of_nat (n_full * tn) in
  let dims := Some (tm, tn) in
  (* Pre-allocate top-level input tiles *)
  let fix alloc_ins (ins : list (nat * tile_dtype * Z)) (tid : nat)
      (allocs_rev : list tile_stmt) (tids : list nat)
      (info : list (nat * tile_dtype * tile_ref * tile_ref))
      : nat * list tile_stmt * list nat * list (nat * tile_dtype * tile_ref * tile_ref) :=
    match ins with
    | [] => (tid, allocs_rev, tids, rev info)
    | (bid, dt, _) :: rest =>
        let nm := String.append "in_" (nat_to_string tid) in
        let r_raw := tile_var_ref tid nm in
        let a1 := TsAllocTile tid nm tm [tn] dt true :: allocs_rev in
        if tile_dtype_eqb dt TileF32 then
          alloc_ins rest (S tid) a1 (tid :: tids) ((bid, dt, r_raw, r_raw) :: info)
        else
          let tid2 := S tid in
          let nm2 := String.append "inf_" (nat_to_string tid2) in
          let r_f := tile_var_ref tid2 nm2 in
          let a2 := TsAllocTile tid2 nm2 tm [tn] TileF32 true :: a1 in
          alloc_ins rest (S tid2) a2 (tid2 :: tid :: tids) ((bid, dt, r_raw, r_f) :: info)
    end in
  let '(tid1, in_allocs_rev, in_tids, in_info) := alloc_ins sorted_ins_dt 0%nat [] [] [] in
  let lmap := map (fun '(bid, _, _, rf) => (bid, rf)) in_info in
  (* Compile DAG expressions once using top-level allocated temporaries *)
  let st0 := {| tds_next_tid := tid1; tds_allocs_rev := in_allocs_rev;
                tds_tids := in_tids; tds_body_rev := []; tds_memo := [] |} in
  let fix compile_stores (sts : list (bound_elemwise_store * tile_dtype)) (st : tpu_dag_state)
      (outs : list (nat * tile_dtype * tile_ref * tile_ref))
      : option (tpu_dag_state * list (nat * tile_dtype * tile_ref * tile_ref)) :=
    match sts with
    | [] => Some (st, rev outs)
    | (s, odt) :: rest =>
        match compile_expr_tpu 64%nat tm tn lmap st (bes_expr s) with
        | None => None
        | Some (st1, r_val) =>
            let ob := bes_out_buf s in
            if tile_dtype_eqb odt TileF32 then
              compile_stores rest st1 ((ob, odt, r_val, r_val) :: outs)
            else
              let '(st2, r_c) := tds_alloc_temp st1 "toc"%string tm tn odt in
              let st3 := tds_emit st2 (TsElemUnaryExact r_c r_val (TileUnaryCast odt) false dims) in
              compile_stores rest st3 ((ob, odt, r_val, r_c) :: outs)
        end
    end in
  match compile_stores stores_dt st0 [] with
  | None => None
  | Some (st_end, out_info) =>
      let dag_body := rev (tds_body_rev st_end) in
      let emit_tile (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
        let loads := flat_map (fun '(bid, dt, r_raw, r_f) =>
          let href := if is_2d then hbm_ref2 bid (buf_var bid) r0 c0 rp cp
                      else hbm_ref1 bid (buf_var bid) r0 rp in
          [ TsHbmLoad r_raw href rp (if is_2d then cp else 0%nat) true ] ++
          (if tile_dtype_eqb dt TileF32 then []
           else [TsElemUnaryExact r_f r_raw (TileUnaryCast TileF32) false dims])) in_info in
        let stores_s := map (fun '(ob, _, _, r_c) =>
          let href := if is_2d then hbm_ref2 ob (buf_var ob) r0 c0 rp cp
                      else hbm_ref1 ob (buf_var ob) r0 rp in
          TsHbmStore href r_c rp (if is_2d then cp else 0%nat)) out_info in
        loads ++ dag_body ++ stores_s in
      let emit_row_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
        if negb is_2d then emit_tile r0 (TixConst 0) rp 1%nat
        else
          (if Nat.eqb n_full 0%nat then []
           else if Nat.eqb n_full 1%nat then emit_tile r0 (TixConst 0) rp tn
           else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst tn_z) TlkParallel
                   (emit_tile r0 (TixVar "n0"%string) rp tn)]) ++
          (if Nat.eqb n_rem 0%nat then []
           else emit_tile r0 (TixConst n_main_hi) rp n_rem) in
      let compute_stmts :=
        (if Nat.eqb m_full 0%nat then []
         else if Nat.eqb m_full 1%nat then emit_row_band (TixConst 0) tm
         else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst tm_z) TlkParallel
                 (emit_row_band (TixVar "m0"%string) tm)]) ++
        (if Nat.eqb m_rem 0%nat then []
         else emit_row_band (TixConst m_main_hi) m_rem) in
      let full_body := rev (tds_allocs_rev st_end) ++ compute_stmts ++ map TsFreeTile (tds_tids st_end) in
      Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs [] full_body)
  end.

(** TPU Fused Online SDPA Lowerer ([[bmm_qk, softmax, bmm_pv]]):
    Enforces [d_head <= ttc_tile_k caps] (so [d_head = 140] succeeds on [tpu_v6e]
    and fails closed on [tpu_v5e], and [d_head = 257] fails closed on [tpu_v6e]!),
    uses [zeroed = true] MXU tiles, top-level VMEM allocs, and strided loops! *)
Definition lower_tpu_fused_sdpa (arch : string) (caps : tile_target_caps)
    (sym : string) (qk : bound_contraction) (sm : bound_row_reduce)
    (pv : bound_contraction) (disc : list nat) : option tile_program :=
  let bsz := bc_batch qk in
  let nqh := bc_n_q_heads qk in
  let nkvh := bc_n_kv_heads qk in
  let sq := bc_m qk in
  let skv := bc_n qk in
  let dh := bc_k qk in
  let dh_n := Z.to_nat dh in
  let mxu := ttc_tile_k caps in
  let mxu_z := Z.of_nat mxu in
  match brr_kind sm with
  | RrkRmsNorm _ _ _ => None
  | RrkOnlineSoftmax sm_sc_opt =>
  if negb (Z.eqb bsz 1 && Z.eqb nqh 1 && Z.eqb nkvh 1 &&
           negb (bc_causal qk) &&
           bc_rhs_transposed qk && negb (bc_lhs_transposed qk) &&
           negb (bc_lhs_transposed pv) && negb (bc_rhs_transposed pv) &&
           (match bc_bias_buf qk, bc_add_buf qk with None, None => true | _, _ => false end) &&
           bound_epilogue_act_eqb (bc_epilogue qk) EpiNone &&
           contraction_is_plain_gemmb pv &&
           Z.eqb (bc_batch pv) 1 && Z.eqb (bc_n_q_heads pv) 1 && Z.eqb (bc_n_kv_heads pv) 1 &&
           floating_format_eqb (bc_lhs_fmt qk) (bc_rhs_fmt qk) &&
           floating_format_eqb (bc_rhs_fmt pv) (bc_lhs_fmt qk) &&
           floating_format_eqb (bc_out_fmt qk) (brr_in_fmt sm) &&
           floating_format_eqb (brr_out_fmt sm) (bc_lhs_fmt pv) &&
           Z.eqb (bc_m pv) sq && Z.eqb (bc_k pv) skv && Z.eqb (bc_n pv) dh &&
           Z.eqb (brr_rows sm) sq && Z.eqb (brr_cols sm) skv &&
           Nat.eqb (bc_out_buf qk) (brr_in_buf sm) &&
           Nat.eqb (brr_out_buf sm) (bc_lhs_buf pv) &&
           Nat.leb dh_n mxu)
  then None else
  let merged_scale_raw :=
    match bc_scale_raw qk, sm_sc_opt with
    | Some s, None => Some (Some s)
    | None, Some s => Some (Some s)
    | None, None => Some None
    | Some _, Some _ => None
    end in
  match merged_scale_raw with
  | None => None
  | Some eff_scale_raw =>
  let sc_opt :=
    match eff_scale_raw with
    | None => Some None
    | Some raw => option_map Some (fp32_bits_to_tpu_scalar raw)
    end in
  match sc_opt with
  | None => None
  | Some scale_sc_opt =>
      let qb := bc_lhs_buf qk in
      let kb := bc_rhs_buf qk in
      let vb := bc_rhs_buf pv in
      let ob := bc_out_buf pv in
      let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt qk) in
      if negb (tile_dtype_eqb in_dt TileBF16) then None else
      let? _ := floating_to_tile_dtype caps (bc_out_fmt qk) in
      let? _ := floating_to_tile_dtype caps (brr_out_fmt sm) in
      let? out_dt := floating_to_tile_dtype caps (bc_out_fmt pv) in
      let decls :=
        [mk_hbm_decl_2d qb (buf_var qb) sq dh TileBF16 false false;
         mk_hbm_decl_2d kb (buf_var kb) skv dh TileBF16 false false;
         mk_hbm_decl_2d vb (buf_var vb) skv dh TileBF16 false false;
         mk_hbm_decl_2d ob (buf_var ob) sq dh out_dt true false] in
      let arg_bufs := [qb; kb; vb; ob] in
      let wr_bufs := [ob] in
      let q_full := (Z.to_nat sq / mxu)%nat in
      let q_rem := Nat.modulo (Z.to_nat sq) mxu in
      let kv_full := (Z.to_nat skv / mxu)%nat in
      let kv_rem := Nat.modulo (Z.to_nat skv) mxu in
      let q_main_hi := Z.of_nat (q_full * mxu) in
      let kv_main_hi := Z.of_nat (kv_full * mxu) in
      let dims := Some (mxu, mxu) in
      let dims1 := Some (mxu, 1%nat) in
      (* Top-level VMEM allocs (ALL MXU tiles zeroed = true [M-6]!) *)
      let b0 := tpb_empty in
      let '(b1, t_q, r_q) := tpb_alloc b0 "q_vm"%string mxu [mxu] TileBF16 true in
      let '(b2, t_k, r_k) := tpb_alloc b1 "k_vm"%string mxu [mxu] TileBF16 true in
      let '(b3, t_kt, r_kt) := tpb_alloc b2 "kt_vm"%string mxu [mxu] TileBF16 true in
      let '(b4, t_v, r_v) := tpb_alloc b3 "v_vm"%string mxu [mxu] TileBF16 true in
      let '(b5, t_s, r_s) := tpb_alloc b4 "s_vm"%string mxu [mxu] TileF32 true in
      let '(b6, t_pb, r_pb) := tpb_alloc b5 "pb_vm"%string mxu [mxu] TileBF16 true in
      let '(b7, t_pv, r_pv) := tpb_alloc b6 "pv_vm"%string mxu [mxu] TileF32 true in
      let '(b8, t_m, r_m) := tpb_alloc b7 "m_vm"%string mxu [1%nat] TileF32 false in
      let '(b9, t_l, r_l) := tpb_alloc b8 "l_vm"%string mxu [1%nat] TileF32 true in
      let '(b10, t_o, r_o) := tpb_alloc b9 "o_vm"%string mxu [mxu] TileF32 true in
      let '(b11, t_mb, r_mb) := tpb_alloc b10 "mb_vm"%string mxu [1%nat] TileF32 false in
      let '(b12, t_mn, r_mn) := tpb_alloc b11 "mn_vm"%string mxu [1%nat] TileF32 false in
      let '(b13, t_al, r_al) := tpb_alloc b12 "al_vm"%string mxu [1%nat] TileF32 false in
      let '(b14, t_lb, r_lb) := tpb_alloc b13 "lb_vm"%string mxu [1%nat] TileF32 false in
      let '(b15, t_li, r_li) := tpb_alloc b14 "li_vm"%string mxu [1%nat] TileF32 false in
      let '(b16, t_oo_opt, r_oo) :=
        if tile_dtype_eqb out_dt TileF32 then (b15, None, r_o)
        else
          let '(bx, t, r) := tpb_alloc b15 "oo_vm"%string mxu [mxu] out_dt false in
          (bx, Some t, r) in
      let need_zkv (kvp : nat) : bool :=
        negb (Nat.eqb kvp mxu && Nat.eqb dh_n mxu) in
      let emit_kv_step (kv0 : tix_expr) (kvp : nat) : list tile_stmt :=
        (* Overlapped K+V async DMA: enqueue V right after K so [mosaic_pipeline_dma_stmts]
           sinks [wait_dma] for V all the way past XLU transpose(K), Q@K^T, Online Softmax,
           and [cast_bf16(P)] right before P@V! *)
        tpu_zero_if (need_zkv kvp) t_k r_k ++
        tpu_zero_if (need_zkv kvp) t_v r_v ++
        [ TsHbmLoad r_k (hbm_ref2 kb (buf_var kb) kv0 (TixConst 0) kvp dh_n) kvp dh_n false;
          TsHbmLoad r_v (hbm_ref2 vb (buf_var vb) kv0 (TixConst 0) kvp dh_n) kvp dh_n false;
          TsTranspose 0 "tpu_tk"%string r_kt r_k mxu mxu TileBF16 false;
          TsContraction 0 r_s r_q r_kt mxu mxu mxu TileBF16 TamOverwrite false ] ++
        (match scale_sc_opt with
         | None => []
         | Some sc => [TsElemScalar r_s r_s TileBinMul sc None false dims]
         end) ++
        [ TsRowReduce r_mb r_s TileRedMax 1%nat mxu kvp;
          TsElemBinary r_mn r_m r_mb TileBinMax dims1;
          TsElemBinary r_al r_m r_mn TileBinSub dims1;
          TsElemLut r_al r_al TileLutExp None None false dims1;
          TsElemScalar r_s r_s TileBinSub (TscRef r_mn) None false (Some (mxu, kvp));
          TsElemLut r_s r_s TileLutExp None None false (Some (mxu, kvp));
          TsRowReduce r_lb r_s TileRedAdd 1%nat mxu kvp;
          TsElemBinary r_l r_l r_al TileBinMul dims1;
          TsElemBinary r_l r_l r_lb TileBinAdd dims1;
          TsElemScalar r_o r_o TileBinMul (TscRef r_al) None false dims;
          TsElemUnaryExact r_m r_mn TileUnaryCopy false dims1;
          TsElemUnaryExact r_pb r_s (TileUnaryCast TileBF16) false dims;
          TsContraction 0 r_pv r_pb r_v mxu mxu mxu TileBF16 TamOverwrite false;
          TsElemBinary r_o r_o r_pv TileBinAdd dims ] in
      let emit_q_band (q0 : tix_expr) (qp : nat) : list tile_stmt :=
        [ TsHbmLoad r_q (hbm_ref2 qb (buf_var qb) q0 (TixConst 0) qp dh_n) qp dh_n true;
          TsFillScalar r_m (TscSci (-1) 30) dims1;
          TsZeroTile t_l (tile_buf_ref_name (tr_id r_l));
          TsZeroTile t_o (tile_buf_ref_name (tr_id r_o)) ] ++
        (if Nat.eqb kv_full 0%nat then []
         else if Nat.eqb kv_full 1%nat then emit_kv_step (TixConst 0) mxu
         else [TsFor "kv0"%string (TixConst 0) (TixConst kv_main_hi) (TixConst mxu_z) TlkSequential
                 (emit_kv_step (TixVar "kv0"%string) mxu)]) ++
        (if Nat.eqb kv_rem 0%nat then []
         else emit_kv_step (TixConst kv_main_hi) kv_rem) ++
        [ TsElemLut r_li r_l TileLutRecip None None false dims1;
          TsElemScalar r_o r_o TileBinMul (TscRef r_li) None false dims ] ++
        (if tile_dtype_eqb out_dt TileF32 then []
         else [TsElemUnaryExact r_oo r_o (TileUnaryCast out_dt) false dims]) ++
        [ TsHbmStore (hbm_ref2 ob (buf_var ob) q0 (TixConst 0) qp dh_n) r_oo qp dh_n ] in
      let compute_stmts :=
        (if Nat.eqb q_full 0%nat then []
         else if Nat.eqb q_full 1%nat then emit_q_band (TixConst 0) mxu
         else [TsFor "q0"%string (TixConst 0) (TixConst q_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_q_band (TixVar "q0"%string) mxu)]) ++
        (if Nat.eqb q_rem 0%nat then []
         else emit_q_band (TixConst q_main_hi) q_rem) in
      let b17 := tpb_emits b16 compute_stmts in
      let frees :=
        (match t_oo_opt with Some t => [t] | None => [] end) ++
        [t_li; t_lb; t_al; t_mn; t_mb; t_o; t_l; t_m; t_pv; t_pb; t_s; t_v; t_kt; t_k; t_q] in
      let b18 := tpb_frees b17 frees in
      Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b18))
  end
  end
  end.

(** TPU Family 1 & 2: [[rmsnorm, gemm]] and [[add, rmsnorm, gemm]].
    Single-K-tile ([k <= mxu]) normalizes once per M-band and reuses across all N-tiles;
    multi-K-tile ([k > mxu]) streams K tiles in O(mxu^2) VMEM with overlapped [W_mat] DMA! *)
Definition lower_tpu_fused_rmsnorm_matmul
    (arch : string) (caps : tile_target_caps) (sym : string)
    (add_opt : option (nat * nat * nat * floating_format * floating_format))
    (rr : bound_row_reduce) (mm : bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm in
  let n := bc_n mm in
  let k := bc_k mm in
  let k_n := Z.to_nat k in
  match brr_kind rr with
  | RrkRmsNorm eps_raw None w_opt =>
      if negb (Z.eqb (brr_rows rr) m && Z.eqb (brr_cols rr) k &&
               Nat.eqb (brr_out_buf rr) (bc_lhs_buf mm) &&
               floating_format_eqb (brr_out_fmt rr) (bc_lhs_fmt mm) &&
               floating_format_eqb (bc_lhs_fmt mm) (bc_rhs_fmt mm) &&
               contraction_is_plain_gemmb mm &&
               Z.eqb (bc_batch mm) 1 && Z.eqb (bc_n_q_heads mm) 1 &&
               Z.eqb (bc_n_kv_heads mm) 1 &&
               negb (bc_lhs_transposed mm) && negb (bc_rhs_transposed mm))
      then None else
      let? rhs_dt := floating_to_tile_dtype caps (bc_rhs_fmt mm) in
      if negb (tile_dtype_eqb rhs_dt TileBF16) then None else
      match fp32_bits_to_tpu_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_k_sc := TscRatio 1 k in
          let? out_dt := floating_to_tile_dtype caps (bc_out_fmt mm) in
          let wb_mat := bc_rhs_buf mm in
          let ob := bc_out_buf mm in
          let w_rms_dt_chk := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          match w_rms_dt_chk with
          | None => None
          | Some w_rms_dt_opt =>
              let? in_dts :=
                match add_opt with
                | Some (ab, bb, _, af, bf) =>
                    let? _ := floating_to_tile_dtype caps (brr_in_fmt rr) in
                    let? adt := floating_to_tile_dtype caps af in
                    let? bdt := floating_to_tile_dtype caps bf in
                    Some (inl (ab, bb, adt, bdt))
                | None =>
                    let? xdt := floating_to_tile_dtype caps (brr_in_fmt rr) in
                    Some (inr (brr_in_buf rr, xdt))
                end in
              let in_decls :=
                match in_dts with
                | inl (ab, bb, adt, bdt) =>
                    [mk_hbm_decl_2d ab (buf_var ab) m k adt false false;
                     mk_hbm_decl_2d bb (buf_var bb) m k bdt false false]
                | inr (xb, xdt) =>
                    [mk_hbm_decl_2d xb (buf_var xb) m k xdt false false]
                end in
              let w_rms_decls :=
                match w_rms_dt_opt with
                | Some (wb, wdt) => [mk_hbm_decl_2d wb (buf_var wb) 1 k wdt false false]
                | None => []
                end in
              let decls :=
                in_decls ++ w_rms_decls ++
                [mk_hbm_decl_2d wb_mat (buf_var wb_mat) k n TileBF16 false false;
                 mk_hbm_decl_2d ob (buf_var ob) m n out_dt true false] in
              let arg_bufs := map thd_buf_id decls in
              let wr_bufs := [ob] in
              let mxu := ttc_tile_p caps in
              let mxu_z := Z.of_nat mxu in
              let m_full := (Z.to_nat m / mxu)%nat in
              let m_rem := Nat.modulo (Z.to_nat m) mxu in
              let n_full := (Z.to_nat n / mxu)%nat in
              let n_rem := Nat.modulo (Z.to_nat n) mxu in
              let k_full := (k_n / mxu)%nat in
              let k_rem := Nat.modulo k_n mxu in
              let m_main_hi := Z.of_nat (m_full * mxu)%nat in
              let n_main_hi := Z.of_nat (n_full * mxu)%nat in
              let k_main_hi := Z.of_nat (k_full * mxu)%nat in
              let single_k := Nat.leb k_n mxu in
              let dims := Some (mxu, mxu) in
              let dims1 := Some (mxu, 1%nat) in
              let b0 := tpb_empty in
              (* Allocate input buffers *)
              let '(b1, r_xf, emit_in_dma, emit_in_f32, in_frees) :=
                match in_dts with
                | inl (ab, bb, adt, bdt) =>
                    let '(ba1, t_a, r_a) := tpb_alloc b0 "rma_vm"%string mxu [mxu] adt true in
                    let '(ba2, r_af, f_af) :=
                      if tile_dtype_eqb adt TileF32 then (ba1, r_a, [])
                      else
                        let '(bx, t, r) := tpb_alloc ba1 "rmaf_vm"%string mxu [mxu] TileF32 true in
                        (bx, r, [t]) in
                    let '(ba3, t_b, r_b) := tpb_alloc ba2 "rmb_vm"%string mxu [mxu] bdt true in
                    let '(ba4, r_bf, f_bf) :=
                      if tile_dtype_eqb bdt TileF32 then (ba3, r_b, [])
                      else
                        let '(bx, t, r) := tpb_alloc ba3 "rmbf_vm"%string mxu [mxu] TileF32 true in
                        (bx, r, [t]) in
                    let '(ba5, t_s, r_s) := tpb_alloc ba4 "rmx_vm"%string mxu [mxu] TileF32 true in
                    let ld (r0 k0 : tix_expr) (rp kp : nat) : list tile_stmt :=
                      [ TsHbmLoad r_a (hbm_ref2 ab (buf_var ab) r0 k0 rp kp) rp kp true;
                        TsHbmLoad r_b (hbm_ref2 bb (buf_var bb) r0 k0 rp kp) rp kp true ] in
                    let prep : list tile_stmt :=
                      (if tile_dtype_eqb adt TileF32 then []
                       else [TsElemUnaryExact r_af r_a (TileUnaryCast TileF32) false dims]) ++
                      (if tile_dtype_eqb bdt TileF32 then []
                       else [TsElemUnaryExact r_bf r_b (TileUnaryCast TileF32) false dims]) ++
                      [ TsElemBinary r_s r_af r_bf TileBinAdd dims ] in
                    (ba5, r_s, ld, prep, t_s :: f_bf ++ [t_b] ++ f_af ++ [t_a])
                | inr (xb, xdt) =>
                    let '(ba1, t_x, r_x) := tpb_alloc b0 "rmx_vm"%string mxu [mxu] xdt true in
                    let '(ba2, r_xf_, f_xf) :=
                      if tile_dtype_eqb xdt TileF32 then (ba1, r_x, [])
                      else
                        let '(bx, t, r) := tpb_alloc ba1 "rmxf_vm"%string mxu [mxu] TileF32 true in
                        (bx, r, [t]) in
                    let ld (r0 k0 : tix_expr) (rp kp : nat) : list tile_stmt :=
                      [ TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 k0 rp kp) rp kp true ] in
                    let prep : list tile_stmt :=
                      if tile_dtype_eqb xdt TileF32 then []
                      else [TsElemUnaryExact r_xf_ r_x (TileUnaryCast TileF32) false dims] in
                    (ba2, r_xf_, ld, prep, f_xf ++ [t_x])
                end in
              (* Optional RMSNorm weight *)
              let '(b2, w_alloc_opt, w_frees) :=
                match w_rms_dt_opt with
                | None => (b1, None, [])
                | Some (wb, wdt) =>
                    let '(bw1, t_w1, r_w1) := tpb_alloc b1 "rmw1_vm"%string 1%nat [mxu] wdt true in
                    let '(bw2, r_w1f, f_w1f) :=
                      if tile_dtype_eqb wdt TileF32 then (bw1, r_w1, [])
                      else
                        let '(bx, t, r) := tpb_alloc bw1 "rmwf_vm"%string 1%nat [mxu] TileF32 true in
                        (bx, r, [t]) in
                    let '(bw3, t_wbc, r_wbc) := tpb_alloc bw2 "rmwb_vm"%string mxu [mxu] TileF32 true in
                    (bw3, Some (wb, wdt, r_w1, r_w1f, r_wbc), t_wbc :: f_w1f ++ [t_w1])
                end in
              let '(b3, t_sq, r_sq) := tpb_alloc b2 "rmsq_vm"%string mxu [mxu] TileF32 false in
              let '(b4, t_ss, r_ss) := tpb_alloc b3 "rmss_vm"%string mxu [1%nat] TileF32 true in
              let '(b5, t_ssb, r_ssb) := tpb_alloc b4 "rmsb_vm"%string mxu [1%nat] TileF32 false in
              let '(b6, t_inv, r_inv) := tpb_alloc b5 "rminv_vm"%string mxu [1%nat] TileF32 false in
              let '(b7, t_nr, r_nr) := tpb_alloc b6 "rmnr_vm"%string mxu [mxu] TileF32 false in
              let '(b8, t_nbf, r_nbf) := tpb_alloc b7 "rmnb_vm"%string mxu [mxu] TileBF16 true in
              let '(b9, t_wm, r_wm) := tpb_alloc b8 "rmwm_vm"%string mxu [mxu] TileBF16 true in
              let '(b10, t_c, r_c) := tpb_alloc b9 "rmc_vm"%string mxu [mxu] TileF32 true in
              let '(b11, r_co, f_co) :=
                if tile_dtype_eqb out_dt TileF32 then (b10, r_c, [])
                else
                  let '(bx, t, r) := tpb_alloc b10 "rmco_vm"%string mxu [mxu] out_dt false in
                  (bx, r, [t]) in
              let emit_w_dma (k0 : tix_expr) (kp : nat) : list tile_stmt :=
                match w_alloc_opt with
                | None => []
                | Some (wb, _, r_w1, _, _) =>
                    [ TsHbmLoad r_w1 (hbm_ref2 wb (buf_var wb) (TixConst 0) k0 1%nat kp) 1%nat kp true ]
                end in
              let emit_w_bcast : list tile_stmt :=
                match w_alloc_opt with
                | None => []
                | Some (_, wdt, r_w1, r_w1f, r_wbc) =>
                    (if tile_dtype_eqb wdt TileF32 then []
                     else [TsElemUnaryExact r_w1f r_w1 (TileUnaryCast TileF32) false (Some (1%nat, mxu))]) ++
                    [ TsBroadcastRow r_wbc r_w1f mxu mxu TileF32 ]
                end in
              let emit_w_mul : list tile_stmt :=
                match w_alloc_opt with
                | None => []
                | Some (_, _, _, _, r_wbc) => [TsElemBinary r_nr r_nr r_wbc TileBinMul dims]
                end in
              let w_init :=
                if single_k then emit_w_dma (TixConst 0) k_n ++ emit_w_bcast else [] in
              let emit_m_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
                if single_k then
                  let norm_stmts :=
                    emit_in_dma r0 (TixConst 0) rp k_n ++
                    emit_in_f32 ++
                    [ TsElemUnaryExact r_sq r_xf TileUnarySquare false dims;
                      TsRowReduce r_ss r_sq TileRedAdd 1%nat mxu k_n;
                      TsElemScalar r_ss r_ss TileBinMul inv_k_sc (Some (TileBinAdd, eps_sc)) false dims1;
                      TsElemLut r_inv r_ss TileLutRsqrt None None false dims1;
                      TsElemScalar r_nr r_xf TileBinMul (TscRef r_inv) None false dims ] ++
                    emit_w_mul ++
                    [ TsElemUnaryExact r_nbf r_nr (TileUnaryCast TileBF16) false dims ] in
                  let emit_n_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                    [ TsHbmLoad r_wm (hbm_ref2 wb_mat (buf_var wb_mat) (TixConst 0) c0 k_n cp) k_n cp true;
                      TsContraction 0 r_c r_nbf r_wm mxu mxu mxu TileBF16 TamOverwrite false ] ++
                    (if tile_dtype_eqb out_dt TileF32 then []
                     else [TsElemUnaryExact r_co r_c (TileUnaryCast out_dt) false dims]) ++
                    [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_co rp cp ] in
                  norm_stmts ++
                  (if Nat.eqb n_full 0%nat then []
                   else if Nat.eqb n_full 1%nat then emit_n_tile (TixConst 0) mxu
                   else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                           (emit_n_tile (TixVar "n0"%string) mxu)]) ++
                  (if Nat.eqb n_rem 0%nat then []
                   else emit_n_tile (TixConst n_main_hi) n_rem)
                else
                  (* Multi-K-tile streaming: Pass 1 accumulates row sum-of-squares -> r_inv;
                     Pass 2 overlaps W_mat DMA with on-the-fly RMSNorm + BF16 cast per K tile! *)
                  let ss_step (k0 : tix_expr) (kp : nat) : list tile_stmt :=
                    emit_in_dma r0 k0 rp kp ++
                    emit_in_f32 ++
                    [ TsElemUnaryExact r_sq r_xf TileUnarySquare false dims;
                      TsRowReduce r_ssb r_sq TileRedAdd 1%nat mxu kp;
                      TsElemBinary r_ss r_ss r_ssb TileBinAdd dims1 ] in
                  let pass1 :=
                    [ TsZeroTile t_ss (tile_buf_ref_name (tr_id r_ss)) ] ++
                    (if Nat.eqb k_full 1%nat then ss_step (TixConst 0) mxu
                     else [TsFor "k0"%string (TixConst 0) (TixConst k_main_hi) (TixConst mxu_z) TlkReduce
                             (ss_step (TixVar "k0"%string) mxu)]) ++
                    (if Nat.eqb k_rem 0%nat then []
                     else ss_step (TixConst k_main_hi) k_rem) ++
                    [ TsElemScalar r_ss r_ss TileBinMul inv_k_sc (Some (TileBinAdd, eps_sc)) false dims1;
                      TsElemLut r_inv r_ss TileLutRsqrt None None false dims1 ] in
                  let emit_n_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                    let mm_step (k0 : tix_expr) (kp : nat) (am : tile_acc_mode) : list tile_stmt :=
                      emit_in_dma r0 k0 rp kp ++
                      emit_w_dma k0 kp ++
                      [ TsHbmLoad r_wm (hbm_ref2 wb_mat (buf_var wb_mat) k0 c0 kp cp) kp cp true ] ++
                      emit_in_f32 ++
                      [ TsElemScalar r_nr r_xf TileBinMul (TscRef r_inv) None false dims ] ++
                      emit_w_bcast ++
                      emit_w_mul ++
                      [ TsElemUnaryExact r_nbf r_nr (TileUnaryCast TileBF16) false dims;
                        TsContraction 0 r_c r_nbf r_wm mxu mxu mxu TileBF16 am false ] in
                    (if Nat.eqb k_full 1%nat then mm_step (TixConst 0) mxu TamOverwrite
                     else [TsFor "k0"%string (TixConst 0) (TixConst k_main_hi) (TixConst mxu_z) TlkReduce
                             (mm_step (TixVar "k0"%string) mxu (TamOnLoopIv "k0"%string))]) ++
                    (if Nat.eqb k_rem 0%nat then []
                     else mm_step (TixConst k_main_hi) k_rem TamAccum) ++
                    (if tile_dtype_eqb out_dt TileF32 then []
                     else [TsElemUnaryExact r_co r_c (TileUnaryCast out_dt) false dims]) ++
                    [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_co rp cp ] in
                  pass1 ++
                  (if Nat.eqb n_full 0%nat then []
                   else if Nat.eqb n_full 1%nat then emit_n_tile (TixConst 0) mxu
                   else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                           (emit_n_tile (TixVar "n0"%string) mxu)]) ++
                  (if Nat.eqb n_rem 0%nat then []
                   else emit_n_tile (TixConst n_main_hi) n_rem) in
              let compute_stmts :=
                w_init ++
                (if Nat.eqb m_full 0%nat then []
                 else if Nat.eqb m_full 1%nat then emit_m_band (TixConst 0) mxu
                 else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                         (emit_m_band (TixVar "m0"%string) mxu)]) ++
                (if Nat.eqb m_rem 0%nat then []
                 else emit_m_band (TixConst m_main_hi) m_rem) in
              let b12 := tpb_emits b11 compute_stmts in
              let frees :=
                f_co ++ [t_c; t_wm; t_nbf; t_nr; t_inv; t_ssb; t_ss; t_sq] ++ w_frees ++ in_frees in
              let b13 := tpb_frees b12 frees in
              Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b13))
          end
      end
  | _ => None
  end.

(** TPU Family 3: [[gemm, add, rmsnorm]].
    Keeps up to 32 full-row [(mxu, mxu)] FP32 VMEM tiles live (zero GEMM recomputation
    and zero intermediate HBM writes!), with an O(1)-VMEM 2-pass fallback for huge N. *)
Definition lower_tpu_fused_matmul_add_rmsnorm
    (arch : string) (caps : tile_target_caps) (sym : string)
    (mm : bound_contraction) (res_b : nat) (res_fmt : floating_format)
    (rr : bound_row_reduce) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm in
  let n := bc_n mm in
  let k := bc_k mm in
  let n_n := Z.to_nat n in
  match brr_kind rr with
  | RrkRmsNorm eps_raw None w_opt =>
      if negb (Z.eqb (brr_rows rr) m && Z.eqb (brr_cols rr) n &&
               contraction_is_plain_gemmb mm &&
               Z.eqb (bc_batch mm) 1 && Z.eqb (bc_n_q_heads mm) 1 &&
               Z.eqb (bc_n_kv_heads mm) 1 &&
               floating_format_eqb (bc_lhs_fmt mm) (bc_rhs_fmt mm) &&
               negb (bc_lhs_transposed mm) && negb (bc_rhs_transposed mm))
      then None else
      let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm) in
      if negb (tile_dtype_eqb in_dt TileBF16) then None else
      let? _ := floating_to_tile_dtype caps (bc_out_fmt mm) in
      let? _ := floating_to_tile_dtype caps (brr_in_fmt rr) in
      match fp32_bits_to_tpu_scalar eps_raw with
      | None => None
      | Some eps_sc =>
          let inv_n_sc := TscRatio 1 n in
          let? res_dt := floating_to_tile_dtype caps res_fmt in
          let? out_dt := floating_to_tile_dtype caps (brr_out_fmt rr) in
          let lb := bc_lhs_buf mm in
          let rb := bc_rhs_buf mm in
          let ob := brr_out_buf rr in
          let w_rms_dt_chk := opt_opt_dtype caps w_opt (brr_weight_fmt rr) in
          match w_rms_dt_chk with
          | None => None
          | Some w_rms_dt_opt =>
              let decls :=
                [mk_hbm_decl_2d lb (buf_var lb) m k TileBF16 false false;
                 mk_hbm_decl_2d rb (buf_var rb) k n TileBF16 false false;
                 mk_hbm_decl_2d res_b (buf_var res_b) m n res_dt false false] ++
                (match w_rms_dt_opt with
                 | Some (wb, wdt) => [mk_hbm_decl_2d wb (buf_var wb) 1 n wdt false false]
                 | None => []
                 end) ++
                [mk_hbm_decl_2d ob (buf_var ob) m n out_dt true false] in
              let arg_bufs := map thd_buf_id decls in
              let wr_bufs := [ob] in
              let mxu := ttc_tile_p caps in
              let mxu_z := Z.of_nat mxu in
              let m_full := (Z.to_nat m / mxu)%nat in
              let m_rem := Nat.modulo (Z.to_nat m) mxu in
              let n_full := (n_n / mxu)%nat in
              let n_rem := Nat.modulo n_n mxu in
              let k_full := (Z.to_nat k / mxu)%nat in
              let m_main_hi := Z.of_nat (m_full * mxu)%nat in
              let n_main_hi := Z.of_nat (n_full * mxu)%nat in
              let n_tiles := (n_full + if Nat.eqb n_rem 0%nat then 0%nat else 1%nat)%nat in
              let use_multi := Nat.leb n_tiles 32%nat in
              let use_pp := Nat.leb 2%nat k_full in
              let dims := Some (mxu, mxu) in
              let dims1 := Some (mxu, 1%nat) in
              let b0 := tpb_empty in
              let '(b1, t_a0, r_a0) := tpb_alloc b0 "ma0_vm"%string mxu [mxu] TileBF16 true in
              let '(b2, t_b0, r_b0) := tpb_alloc b1 "mb0_vm"%string mxu [mxu] TileBF16 true in
              let '(b2p, pp_opt, pp_frees) :=
                if use_pp then
                  let '(bp1, t_a1, r_a1) := tpb_alloc b2 "ma1_vm"%string mxu [mxu] TileBF16 true in
                  let '(bp2, t_b1, r_b1) := tpb_alloc bp1 "mb1_vm"%string mxu [mxu] TileBF16 true in
                  (bp2, Some (t_a1, r_a1, t_b1, r_b1), [t_b1; t_a1])
                else (b2, None, []) in
              let '(b3, t_res, r_res) := tpb_alloc b2p "mres_vm"%string mxu [mxu] res_dt true in
              let '(b4, r_resf, f_resf) :=
                if tile_dtype_eqb res_dt TileF32 then (b3, r_res, [])
                else
                  let '(bx, t, r) := tpb_alloc b3 "mrf_vm"%string mxu [mxu] TileF32 true in
                  (bx, r, [t]) in
              let '(b5, w_alloc_opt, w_frees) :=
                match w_rms_dt_opt with
                | None => (b4, None, [])
                | Some (wb, wdt) =>
                    let '(bw1, t_w1, r_w1) := tpb_alloc b4 "mw1_vm"%string 1%nat [mxu] wdt true in
                    let '(bw2, r_w1f, f_w1f) :=
                      if tile_dtype_eqb wdt TileF32 then (bw1, r_w1, [])
                      else
                        let '(bx, t, r) := tpb_alloc bw1 "mwf_vm"%string 1%nat [mxu] TileF32 true in
                        (bx, r, [t]) in
                    let '(bw3, t_wbc, r_wbc) := tpb_alloc bw2 "mwb_vm"%string mxu [mxu] TileF32 true in
                    (bw3, Some (wb, wdt, r_w1, r_w1f, r_wbc), t_wbc :: f_w1f ++ [t_w1])
                end in
              let '(b6, t_sq, r_sq) := tpb_alloc b5 "msq_vm"%string mxu [mxu] TileF32 false in
              let '(b7, t_ss, r_ss) := tpb_alloc b6 "mss_vm"%string mxu [1%nat] TileF32 true in
              let '(b8, t_ssb, r_ssb) := tpb_alloc b7 "msb_vm"%string mxu [1%nat] TileF32 false in
              let '(b9, r_yo_opt, f_yo) :=
                if tile_dtype_eqb out_dt TileF32 then (b8, None, [])
                else
                  let '(bx, t, r) := tpb_alloc b8 "myo_vm"%string mxu [mxu] out_dt false in
                  (bx, Some r, [t]) in
              let emit_w_apply (r_dst : tile_ref) (c0 : tix_expr) (cp : nat) (hoisted : bool)
                  : list tile_stmt :=
                match w_alloc_opt with
                | None => []
                | Some (wb, wdt, r_w1, r_w1f, r_wbc) =>
                    (if hoisted then []
                     else
                       [ TsHbmLoad r_w1 (hbm_ref2 wb (buf_var wb) (TixConst 0) c0 1%nat cp) 1%nat cp true ] ++
                       (if tile_dtype_eqb wdt TileF32 then []
                        else [TsElemUnaryExact r_w1f r_w1 (TileUnaryCast TileF32) false (Some (1%nat, mxu))]) ++
                       [ TsBroadcastRow r_wbc r_w1f mxu mxu TileF32 ]) ++
                    [ TsElemBinary r_dst r_dst r_wbc TileBinMul dims ]
                end in
              let emit_store_tile (r_src : tile_ref) (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
                match r_yo_opt with
                | None => [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_src rp cp ]
                | Some r_yo =>
                    [ TsElemUnaryExact r_yo r_src (TileUnaryCast out_dt) false dims;
                      TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_yo rp cp ]
                end in
              let hoist_w :=
                match w_alloc_opt with
                | Some _ => Nat.eqb n_tiles 1%nat
                | None => false
                end in
              let w_init :=
                if hoist_w then
                  match w_alloc_opt with
                  | Some (wb, wdt, r_w1, r_w1f, r_wbc) =>
                      [ TsHbmLoad r_w1 (hbm_ref2 wb (buf_var wb) (TixConst 0) (TixConst 0) 1%nat n_n) 1%nat n_n true ] ++
                      (if tile_dtype_eqb wdt TileF32 then []
                       else [TsElemUnaryExact r_w1f r_w1 (TileUnaryCast TileF32) false (Some (1%nat, mxu))]) ++
                      [ TsBroadcastRow r_wbc r_w1f mxu mxu TileF32 ]
                  | None => []
                  end
                else [] in
              if use_multi then
                let '(b10, c_tiles) := tpu_alloc_n_tiles b9 "mc_"%string mxu n_full n_rem in
                let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
                  let p1 :=
                    [ TsZeroTile t_ss (tile_buf_ref_name (tr_id r_ss)) ] ++
                    flat_map (fun '(_, r_cj, c_off_z, cp) =>
                      emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_cj r0 (TixConst c_off_z) rp cp 0 ++
                      [ TsHbmLoad r_res (hbm_ref2 res_b (buf_var res_b) r0 (TixConst c_off_z) rp cp) rp cp true ] ++
                      (if tile_dtype_eqb res_dt TileF32 then []
                       else [TsElemUnaryExact r_resf r_res (TileUnaryCast TileF32) false dims]) ++
                      [ TsElemBinary r_cj r_cj r_resf TileBinAdd dims;
                        TsElemUnaryExact r_sq r_cj TileUnarySquare false dims;
                        TsRowReduce r_ssb r_sq TileRedAdd 1%nat mxu cp;
                        TsElemBinary r_ss r_ss r_ssb TileBinAdd dims1 ]) c_tiles in
                  let inv_s :=
                    [ TsElemScalar r_ss r_ss TileBinMul inv_n_sc (Some (TileBinAdd, eps_sc)) false dims1;
                      TsElemLut r_ss r_ss TileLutRsqrt None None false dims1 ] in
                  let p2 :=
                    flat_map (fun '(_, r_cj, c_off_z, cp) =>
                      [ TsElemScalar r_cj r_cj TileBinMul (TscRef r_ss) None false dims ] ++
                      emit_w_apply r_cj (TixConst c_off_z) cp hoist_w ++
                      emit_store_tile r_cj r0 (TixConst c_off_z) rp cp) c_tiles in
                  p1 ++ inv_s ++ p2 in
                let compute_stmts :=
                  w_init ++
                  (if Nat.eqb m_full 0%nat then []
                   else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
                   else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                           (emit_band (TixVar "m0"%string) mxu)]) ++
                  (if Nat.eqb m_rem 0%nat then []
                   else emit_band (TixConst m_main_hi) m_rem) in
                let b11 := tpb_emits b10 compute_stmts in
                let c_frees := rev (map (fun '(tid, _, _, _) => tid) c_tiles) in
                let frees :=
                  c_frees ++ f_yo ++ [t_ssb; t_ss; t_sq] ++ w_frees ++ f_resf ++ [t_res] ++ pp_frees ++ [t_b0; t_a0] in
                let b12 := tpb_frees b11 frees in
                Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b12))
              else
                let '(b10, t_c, r_c) := tpb_alloc b9 "mc_vm"%string mxu [mxu] TileF32 true in
                let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
                  let p1_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                    emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_c r0 c0 rp cp 0 ++
                    [ TsHbmLoad r_res (hbm_ref2 res_b (buf_var res_b) r0 c0 rp cp) rp cp true ] ++
                    (if tile_dtype_eqb res_dt TileF32 then []
                     else [TsElemUnaryExact r_resf r_res (TileUnaryCast TileF32) false dims]) ++
                    [ TsElemBinary r_c r_c r_resf TileBinAdd dims;
                      TsElemUnaryExact r_sq r_c TileUnarySquare false dims;
                      TsRowReduce r_ssb r_sq TileRedAdd 1%nat mxu cp;
                      TsElemBinary r_ss r_ss r_ssb TileBinAdd dims1 ] in
                  let p2_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                    emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_c r0 c0 rp cp 0 ++
                    [ TsHbmLoad r_res (hbm_ref2 res_b (buf_var res_b) r0 c0 rp cp) rp cp true ] ++
                    (if tile_dtype_eqb res_dt TileF32 then []
                     else [TsElemUnaryExact r_resf r_res (TileUnaryCast TileF32) false dims]) ++
                    [ TsElemBinary r_c r_c r_resf TileBinAdd dims;
                      TsElemScalar r_c r_c TileBinMul (TscRef r_ss) None false dims ] ++
                    emit_w_apply r_c c0 cp false ++
                    emit_store_tile r_c r0 c0 rp cp in
                  [ TsZeroTile t_ss (tile_buf_ref_name (tr_id r_ss)) ] ++
                  [ TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkSequential
                      (p1_tile (TixVar "n0"%string) mxu) ] ++
                  (if Nat.eqb n_rem 0%nat then [] else p1_tile (TixConst n_main_hi) n_rem) ++
                  [ TsElemScalar r_ss r_ss TileBinMul inv_n_sc (Some (TileBinAdd, eps_sc)) false dims1;
                    TsElemLut r_ss r_ss TileLutRsqrt None None false dims1 ] ++
                  [ TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                      (p2_tile (TixVar "n0"%string) mxu) ] ++
                  (if Nat.eqb n_rem 0%nat then [] else p2_tile (TixConst n_main_hi) n_rem) in
                let compute_stmts :=
                  (if Nat.eqb m_full 0%nat then []
                   else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
                   else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                           (emit_band (TixVar "m0"%string) mxu)]) ++
                  (if Nat.eqb m_rem 0%nat then []
                   else emit_band (TixConst m_main_hi) m_rem) in
                let b11 := tpb_emits b10 compute_stmts in
                let frees :=
                  [t_c] ++ f_yo ++ [t_ssb; t_ss; t_sq] ++ w_frees ++ f_resf ++ [t_res] ++ pp_frees ++ [t_b0; t_a0] in
                let b12 := tpb_frees b11 frees in
                Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b12))
          end
      end
  | _ => None
  end.

(** TPU Family 4: [[bmm, softmax]] (supports both 2D [batch=1] and batched 3D [batch<=32]
    encoded cleanly as 2D [(batch*M, K) @ (batch*K, N) -> (batch*M, N)] for Mosaic MLIR!). *)
Definition lower_tpu_fused_bmm_softmax
    (arch : string) (caps : tile_target_caps) (sym : string)
    (bmm : bound_contraction) (sm : bound_row_reduce) (disc : list nat)
    : option tile_program :=
  let bsz := bc_batch bmm in
  let m := bc_m bmm in
  let n := bc_n bmm in
  let k := bc_k bmm in
  let n_n := Z.to_nat n in
  match brr_kind sm with
  | RrkOnlineSoftmax sc_opt =>
      if negb (Z.eqb (bc_n_q_heads bmm) 1 && Z.eqb (bc_n_kv_heads bmm) 1 &&
               Z.leb 1 bsz && Z.leb bsz 32 &&
               Z.eqb (brr_rows sm) (bsz * m) &&
               Z.eqb (brr_cols sm) n && Nat.eqb (bc_out_buf bmm) (brr_in_buf sm) &&
               negb (bc_causal bmm) &&
               (match bc_bias_buf bmm, bc_add_buf bmm with None, None => true | _, _ => false end) &&
               bound_epilogue_act_eqb (bc_epilogue bmm) EpiNone &&
               floating_format_eqb (bc_lhs_fmt bmm) (bc_rhs_fmt bmm) &&
               floating_format_eqb (bc_out_fmt bmm) (brr_in_fmt sm) &&
               negb (bc_lhs_transposed bmm) && negb (bc_rhs_transposed bmm))
      then None else
      let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt bmm) in
      if negb (tile_dtype_eqb in_dt TileBF16) then None else
      let? _ := floating_to_tile_dtype caps (bc_out_fmt bmm) in
      let merged_scale_raw :=
        match bc_scale_raw bmm, sc_opt with
        | Some s, None => Some (Some s)
        | None, Some s => Some (Some s)
        | None, None => Some None
        | Some _, Some _ => None
        end in
      match merged_scale_raw with
      | None => None
      | Some eff_scale_raw =>
      let sc_tpu_opt :=
        match eff_scale_raw with
        | None => Some None
        | Some raw => option_map Some (fp32_bits_to_tpu_scalar raw)
        end in
      match sc_tpu_opt with
      | None => None
      | Some scale_sc_opt =>
          let? out_dt := floating_to_tile_dtype caps (brr_out_fmt sm) in
          let lb := bc_lhs_buf bmm in
          let rb := bc_rhs_buf bmm in
          let ob := brr_out_buf sm in
          let decls :=
            [mk_hbm_decl_2d lb (buf_var lb) (bsz * m) k TileBF16 false false;
             mk_hbm_decl_2d rb (buf_var rb) (bsz * k) n TileBF16 false false;
             mk_hbm_decl_2d ob (buf_var ob) (bsz * m) n out_dt true false] in
          let arg_bufs := [lb; rb; ob] in
          let wr_bufs := [ob] in
          let mxu := ttc_tile_p caps in
          let mxu_z := Z.of_nat mxu in
          let m_full := (Z.to_nat m / mxu)%nat in
          let m_rem := Nat.modulo (Z.to_nat m) mxu in
          let n_full := (n_n / mxu)%nat in
          let n_rem := Nat.modulo n_n mxu in
          let k_full := (Z.to_nat k / mxu)%nat in
          let m_main_hi := Z.of_nat (m_full * mxu)%nat in
          let n_main_hi := Z.of_nat (n_full * mxu)%nat in
          let n_tiles := (n_full + if Nat.eqb n_rem 0%nat then 0%nat else 1%nat)%nat in
          let use_multi := Nat.leb n_tiles 32%nat in
          let use_pp := Nat.leb 2%nat k_full in
          let dims := Some (mxu, mxu) in
          let dims1 := Some (mxu, 1%nat) in
          let b0 := tpb_empty in
          let '(b1, t_a0, r_a0) := tpb_alloc b0 "ba0_vm"%string mxu [mxu] TileBF16 true in
          let '(b2, t_b0, r_b0) := tpb_alloc b1 "bb0_vm"%string mxu [mxu] TileBF16 true in
          let '(b2p, pp_opt, pp_frees) :=
            if use_pp then
              let '(bp1, t_a1, r_a1) := tpb_alloc b2 "ba1_vm"%string mxu [mxu] TileBF16 true in
              let '(bp2, t_b1, r_b1) := tpb_alloc bp1 "bb1_vm"%string mxu [mxu] TileBF16 true in
              (bp2, Some (t_a1, r_a1, t_b1, r_b1), [t_b1; t_a1])
            else (b2, None, []) in
          let '(b3, t_mx, r_mx) := tpb_alloc b2p "bmx_vm"%string mxu [1%nat] TileF32 false in
          let '(b4, t_mb, r_mb) := tpb_alloc b3 "bmb_vm"%string mxu [1%nat] TileF32 false in
          let '(b5, t_sm, r_sm) := tpb_alloc b4 "bsm_vm"%string mxu [1%nat] TileF32 true in
          let '(b6, t_lb, r_lb) := tpb_alloc b5 "blb_vm"%string mxu [1%nat] TileF32 false in
          let '(b7, t_rc, r_rc) := tpb_alloc b6 "brc_vm"%string mxu [1%nat] TileF32 false in
          let '(b8, r_yo_opt, f_yo) :=
            if tile_dtype_eqb out_dt TileF32 then (b7, None, [])
            else
              let '(bx, t, r) := tpb_alloc b7 "byo_vm"%string mxu [mxu] out_dt false in
              (bx, Some r, [t]) in
          let opt_scale (r_s : tile_ref) : list tile_stmt :=
            match scale_sc_opt with
            | None => []
            | Some sc => [TsElemScalar r_s r_s TileBinMul sc None false dims]
            end in
          let emit_store_tile (r_src : tile_ref) (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
            match r_yo_opt with
            | None => [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_src rp cp ]
            | Some r_yo =>
                [ TsElemUnaryExact r_yo r_src (TileUnaryCast out_dt) false dims;
                  TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_yo rp cp ]
            end in
          if use_multi then
            let '(b9, s_tiles) := tpu_alloc_n_tiles b8 "bs_"%string mxu n_full n_rem in
            let emit_batch (bi : nat) : list tile_stmt :=
              let m_base := Z.of_nat bi * m in
              let k_base := Z.of_nat bi * k in
              let mk_r0 (r_loc : tix_expr) : tix_expr :=
                if Z.eqb m_base 0 then r_loc
                else tix_simplify (TixAdd (TixConst m_base) r_loc) in
              let emit_band (r_loc : tix_expr) (rp : nat) : list tile_stmt :=
                let r0 := mk_r0 r_loc in
                let p1 :=
                  [ TsFillScalar r_mx (TscSci (-1) 30) dims1 ] ++
                  flat_map (fun '(_, r_sj, c_off_z, cp) =>
                    emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_sj r0 (TixConst c_off_z) rp cp k_base ++
                    opt_scale r_sj ++
                    [ TsRowReduce r_mb r_sj TileRedMax 1%nat mxu cp;
                      TsElemBinary r_mx r_mx r_mb TileBinMax dims1 ]) s_tiles in
                let p2 :=
                  [ TsZeroTile t_sm (tile_buf_ref_name (tr_id r_sm)) ] ++
                  flat_map (fun '(_, r_sj, _, cp) =>
                    let dims_c := Some (mxu, cp) in
                    [ TsElemScalar r_sj r_sj TileBinSub (TscRef r_mx) None false dims_c;
                      TsElemLut r_sj r_sj TileLutExp None None false dims_c;
                      TsRowReduce r_lb r_sj TileRedAdd 1%nat mxu cp;
                      TsElemBinary r_sm r_sm r_lb TileBinAdd dims1 ]) s_tiles in
                let p3 :=
                  [ TsElemLut r_rc r_sm TileLutRecip None None false dims1 ] ++
                  flat_map (fun '(_, r_sj, c_off_z, cp) =>
                    [ TsElemScalar r_sj r_sj TileBinMul (TscRef r_rc) None false (Some (mxu, cp)) ] ++
                    emit_store_tile r_sj r0 (TixConst c_off_z) rp cp) s_tiles in
                p1 ++ p2 ++ p3 in
              (if Nat.eqb m_full 0%nat then []
               else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
               else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                       (emit_band (TixVar "m0"%string) mxu)]) ++
              (if Nat.eqb m_rem 0%nat then []
               else emit_band (TixConst m_main_hi) m_rem) in
            let compute_stmts := tpu_unroll_batches (Z.to_nat bsz) 0%nat emit_batch in
            let b10 := tpb_emits b9 compute_stmts in
            let s_frees := rev (map (fun '(tid, _, _, _) => tid) s_tiles) in
            let frees := s_frees ++ f_yo ++ [t_rc; t_lb; t_sm; t_mb; t_mx] ++ pp_frees ++ [t_b0; t_a0] in
            let b11 := tpb_frees b10 frees in
            Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b11))
          else
            let '(b9, t_s, r_s) := tpb_alloc b8 "bs_vm"%string mxu [mxu] TileF32 true in
            let '(b10, t_mn, r_mn) := tpb_alloc b9 "bmn_vm"%string mxu [1%nat] TileF32 false in
            let '(b11, t_al, r_al) := tpb_alloc b10 "bal_vm"%string mxu [1%nat] TileF32 false in
            let emit_batch (bi : nat) : list tile_stmt :=
              let m_base := Z.of_nat bi * m in
              let k_base := Z.of_nat bi * k in
              let mk_r0 (r_loc : tix_expr) : tix_expr :=
                if Z.eqb m_base 0 then r_loc
                else tix_simplify (TixAdd (TixConst m_base) r_loc) in
              let emit_band (r_loc : tix_expr) (rp : nat) : list tile_stmt :=
                let r0 := mk_r0 r_loc in
                let p1_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                  let dims_c := Some (mxu, cp) in
                  emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_s r0 c0 rp cp k_base ++
                  opt_scale r_s ++
                  [ TsRowReduce r_mb r_s TileRedMax 1%nat mxu cp;
                    TsElemBinary r_mn r_mx r_mb TileBinMax dims1;
                    TsElemBinary r_al r_mx r_mn TileBinSub dims1;
                    TsElemLut r_al r_al TileLutExp None None false dims1;
                    TsElemScalar r_s r_s TileBinSub (TscRef r_mn) None false dims_c;
                    TsElemLut r_s r_s TileLutExp None None false dims_c;
                    TsRowReduce r_lb r_s TileRedAdd 1%nat mxu cp;
                    TsElemBinary r_sm r_sm r_al TileBinMul dims1;
                    TsElemBinary r_sm r_sm r_lb TileBinAdd dims1;
                    TsElemUnaryExact r_mx r_mn TileUnaryCopy false dims1 ] in
                let p2_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
                  let dims_c := Some (mxu, cp) in
                  emit_tpu_k_loop_pp mxu k lb rb t_a0 r_a0 t_b0 r_b0 pp_opt r_s r0 c0 rp cp k_base ++
                  opt_scale r_s ++
                  [ TsElemScalar r_s r_s TileBinSub (TscRef r_mx) None false dims_c;
                    TsElemLut r_s r_s TileLutExp None None false dims_c;
                    TsElemScalar r_s r_s TileBinMul (TscRef r_rc) None false dims_c ] ++
                  emit_store_tile r_s r0 c0 rp cp in
                [ TsFillScalar r_mx (TscSci (-1) 30) dims1;
                  TsZeroTile t_sm (tile_buf_ref_name (tr_id r_sm));
                  TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkSequential
                    (p1_tile (TixVar "n0"%string) mxu) ] ++
                (if Nat.eqb n_rem 0%nat then [] else p1_tile (TixConst n_main_hi) n_rem) ++
                [ TsElemLut r_rc r_sm TileLutRecip None None false dims1;
                  TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                    (p2_tile (TixVar "n0"%string) mxu) ] ++
                (if Nat.eqb n_rem 0%nat then [] else p2_tile (TixConst n_main_hi) n_rem) in
              (if Nat.eqb m_full 0%nat then []
               else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
               else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                       (emit_band (TixVar "m0"%string) mxu)]) ++
              (if Nat.eqb m_rem 0%nat then []
               else emit_band (TixConst m_main_hi) m_rem) in
            let compute_stmts := tpu_unroll_batches (Z.to_nat bsz) 0%nat emit_batch in
            let b12 := tpb_emits b11 compute_stmts in
            let frees :=
              [t_al; t_mn; t_s] ++ f_yo ++ [t_rc; t_lb; t_sm; t_mb; t_mx] ++ pp_frees ++ [t_b0; t_a0] in
            let b13 := tpb_frees b12 frees in
            Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b13))
      end
      end
  | _ => None
  end.

(** TPU Family 5: 3-stage [[gemm_gate, gemm_up, silu_mul]] & 4-stage [[..., gemm_down]] SwiGLU.
    Shares X DMA across W_gate and W_up (3-semaphore overlap), decomposes SiLU via
    [x / (1 + exp(-x))] on VPU FP32, and in 4-stage overlaps [W_down] DMA with SiLU+cast! *)
Definition lower_tpu_fused_swiglu
    (arch : string) (caps : tile_target_caps) (sym : string)
    (mm_g mm_u : bound_contraction) (out_b : nat) (out_fmt : floating_format)
    (mm_d_opt : option bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm_g in
  let k := bc_k mm_g in
  let inter_n := bc_n mm_g in
  let xb := bc_lhs_buf mm_g in
  let wg := bc_rhs_buf mm_g in
  let wu := bc_rhs_buf mm_u in
  if negb (Z.eqb (bc_m mm_u) m && Z.eqb (bc_k mm_u) k && Z.eqb (bc_n mm_u) inter_n &&
           Nat.eqb (bc_lhs_buf mm_u) xb &&
           contraction_is_plain_gemmb mm_g && contraction_is_plain_gemmb mm_u &&
           Z.eqb (bc_batch mm_g) 1 && Z.eqb (bc_batch mm_u) 1 &&
           Z.eqb (bc_n_q_heads mm_g) 1 && Z.eqb (bc_n_kv_heads mm_g) 1 &&
           Z.eqb (bc_n_q_heads mm_u) 1 && Z.eqb (bc_n_kv_heads mm_u) 1 &&
           floating_format_eqb (bc_lhs_fmt mm_g) (bc_rhs_fmt mm_g) &&
           floating_format_eqb (bc_lhs_fmt mm_u) (bc_rhs_fmt mm_u) &&
           floating_format_eqb (bc_lhs_fmt mm_g) (bc_lhs_fmt mm_u) &&
           negb (bc_lhs_transposed mm_g) && negb (bc_rhs_transposed mm_g) &&
           negb (bc_lhs_transposed mm_u) && negb (bc_rhs_transposed mm_u))
  then None else
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm_g) in
  if negb (tile_dtype_eqb in_dt TileBF16) then None else
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_g) in
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_u) in
  let mxu := ttc_tile_p caps in
  let mxu_z := Z.of_nat mxu in
  let m_full := (Z.to_nat m / mxu)%nat in
  let m_rem := Nat.modulo (Z.to_nat m) mxu in
  let k_full := (Z.to_nat k / mxu)%nat in
  let k_rem := Nat.modulo (Z.to_nat k) mxu in
  let m_main_hi := Z.of_nat (m_full * mxu)%nat in
  let k_main_hi := Z.of_nat (k_full * mxu)%nat in
  let dims := Some (mxu, mxu) in
  match mm_d_opt with
  | None =>
      let? out_dt := floating_to_tile_dtype caps out_fmt in
      let decls :=
        [mk_hbm_decl_2d xb (buf_var xb) m k TileBF16 false false;
         mk_hbm_decl_2d wg (buf_var wg) k inter_n TileBF16 false false;
         mk_hbm_decl_2d wu (buf_var wu) k inter_n TileBF16 false false;
         mk_hbm_decl_2d out_b (buf_var out_b) m inter_n out_dt true false] in
      let arg_bufs := [xb; wg; wu; out_b] in
      let wr_bufs := [out_b] in
      let n_full := (Z.to_nat inter_n / mxu)%nat in
      let n_rem := Nat.modulo (Z.to_nat inter_n) mxu in
      let n_main_hi := Z.of_nat (n_full * mxu)%nat in
      let b0 := tpb_empty in
      let '(b1, t_x, r_x) := tpb_alloc b0 "swx_vm"%string mxu [mxu] TileBF16 true in
      let '(b2, t_wg, r_wg) := tpb_alloc b1 "swwg_vm"%string mxu [mxu] TileBF16 true in
      let '(b3, t_wu, r_wu) := tpb_alloc b2 "swwu_vm"%string mxu [mxu] TileBF16 true in
      let '(b4, t_g, r_g) := tpb_alloc b3 "swg_vm"%string mxu [mxu] TileF32 true in
      let '(b5, t_u, r_u) := tpb_alloc b4 "swu_vm"%string mxu [mxu] TileF32 true in
      let '(b6, t_t1, r_t1) := tpb_alloc b5 "swt1_vm"%string mxu [mxu] TileF32 false in
      let '(b7, t_t2, r_t2) := tpb_alloc b6 "swt2_vm"%string mxu [mxu] TileF32 false in
      let '(b8, r_yo, f_yo) :=
        if tile_dtype_eqb out_dt TileF32 then (b7, r_g, [])
        else
          let '(bx, t, r) := tpb_alloc b7 "swyo_vm"%string mxu [mxu] out_dt false in
          (bx, r, [t]) in
      let emit_tile (r0 c0 : tix_expr) (rp cp : nat) : list tile_stmt :=
        let k_step (k0 : tix_expr) (kp : nat) (am : tile_acc_mode) : list tile_stmt :=
          let need_zk := negb (Nat.eqb kp mxu) in
          tpu_zero_if (need_zk || negb (Nat.eqb rp mxu)) t_x r_x ++
          tpu_zero_if (need_zk || negb (Nat.eqb cp mxu)) t_wg r_wg ++
          tpu_zero_if (need_zk || negb (Nat.eqb cp mxu)) t_wu r_wu ++
          [ TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 k0 rp kp) rp kp false;
            TsHbmLoad r_wg (hbm_ref2 wg (buf_var wg) k0 c0 kp cp) kp cp false;
            TsHbmLoad r_wu (hbm_ref2 wu (buf_var wu) k0 c0 kp cp) kp cp false;
            TsContraction 0 r_g r_x r_wg mxu mxu mxu TileBF16 am false;
            TsContraction 0 r_u r_x r_wu mxu mxu mxu TileBF16 am false ] in
        let k_main :=
          if Nat.eqb k_full 0%nat then []
          else if Nat.eqb k_full 1%nat then k_step (TixConst 0) mxu TamOverwrite
          else [TsFor "k0"%string (TixConst 0) (TixConst k_main_hi) (TixConst mxu_z) TlkReduce
                  (k_step (TixVar "k0"%string) mxu (TamOnLoopIv "k0"%string))] in
        let k_tail :=
          if Nat.eqb k_rem 0%nat then []
          else k_step (TixConst k_main_hi) k_rem (if Nat.eqb k_full 0%nat then TamOverwrite else TamAccum) in
        k_main ++ k_tail ++
        emit_tpu_silu_mul r_g r_u r_t1 r_t2 mxu ++
        (if tile_dtype_eqb out_dt TileF32 then []
         else [TsElemUnaryExact r_yo r_g (TileUnaryCast out_dt) false dims]) ++
        [ TsHbmStore (hbm_ref2 out_b (buf_var out_b) r0 c0 rp cp) r_yo rp cp ] in
      let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
        (if Nat.eqb n_full 0%nat then []
         else if Nat.eqb n_full 1%nat then emit_tile r0 (TixConst 0) rp mxu
         else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_tile r0 (TixVar "n0"%string) rp mxu)]) ++
        (if Nat.eqb n_rem 0%nat then []
         else emit_tile r0 (TixConst n_main_hi) rp n_rem) in
      let compute_stmts :=
        (if Nat.eqb m_full 0%nat then []
         else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
         else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_band (TixVar "m0"%string) mxu)]) ++
        (if Nat.eqb m_rem 0%nat then []
         else emit_band (TixConst m_main_hi) m_rem) in
      let b9 := tpb_emits b8 compute_stmts in
      let b10 := tpb_frees b9 (f_yo ++ [t_t2; t_t1; t_u; t_g; t_wu; t_wg; t_x]) in
      Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b10))
  | Some mm_d =>
      if negb (Z.eqb (bc_m mm_d) m && Z.eqb (bc_k mm_d) inter_n &&
               Nat.eqb (bc_lhs_buf mm_d) out_b &&
               contraction_is_plain_gemmb mm_d &&
               Z.eqb (bc_batch mm_d) 1 && Z.eqb (bc_n_q_heads mm_d) 1 &&
               Z.eqb (bc_n_kv_heads mm_d) 1 &&
               floating_format_eqb (bc_rhs_fmt mm_d) (bc_lhs_fmt mm_g) &&
               floating_format_eqb (bc_lhs_fmt mm_d) out_fmt &&
               floating_format_eqb (bc_lhs_fmt mm_d) (bc_rhs_fmt mm_d) &&
               negb (bc_lhs_transposed mm_d) && negb (bc_rhs_transposed mm_d))
      then None else
      let down_n := bc_n mm_d in
      let wd := bc_rhs_buf mm_d in
      let final_ob := bc_out_buf mm_d in
      let? _ := floating_to_tile_dtype caps out_fmt in
      let? final_dt := floating_to_tile_dtype caps (bc_out_fmt mm_d) in
      let decls :=
        [mk_hbm_decl_2d xb (buf_var xb) m k TileBF16 false false;
         mk_hbm_decl_2d wg (buf_var wg) k inter_n TileBF16 false false;
         mk_hbm_decl_2d wu (buf_var wu) k inter_n TileBF16 false false;
         mk_hbm_decl_2d wd (buf_var wd) inter_n down_n TileBF16 false false;
         mk_hbm_decl_2d final_ob (buf_var final_ob) m down_n final_dt true false] in
      let arg_bufs := [xb; wg; wu; wd; final_ob] in
      let wr_bufs := [final_ob] in
      let i_full := (Z.to_nat inter_n / mxu)%nat in
      let i_rem := Nat.modulo (Z.to_nat inter_n) mxu in
      let dn_full := (Z.to_nat down_n / mxu)%nat in
      let dn_rem := Nat.modulo (Z.to_nat down_n) mxu in
      let i_main_hi := Z.of_nat (i_full * mxu)%nat in
      let dn_main_hi := Z.of_nat (dn_full * mxu)%nat in
      let b0 := tpb_empty in
      let '(b1, t_x, r_x) := tpb_alloc b0 "s4x_vm"%string mxu [mxu] TileBF16 true in
      let '(b2, t_wg, r_wg) := tpb_alloc b1 "s4wg_vm"%string mxu [mxu] TileBF16 true in
      let '(b3, t_wu, r_wu) := tpb_alloc b2 "s4wu_vm"%string mxu [mxu] TileBF16 true in
      let '(b4, t_act, r_act) := tpb_alloc b3 "s4act_vm"%string mxu [mxu] TileBF16 true in
      let '(b5, t_wd, r_wd) := tpb_alloc b4 "s4wd_vm"%string mxu [mxu] TileBF16 true in
      let '(b6, t_g, r_g) := tpb_alloc b5 "s4g_vm"%string mxu [mxu] TileF32 true in
      let '(b7, t_u, r_u) := tpb_alloc b6 "s4u_vm"%string mxu [mxu] TileF32 true in
      let '(b8, t_d, r_d) := tpb_alloc b7 "s4d_vm"%string mxu [mxu] TileF32 true in
      let '(b9, t_t1, r_t1) := tpb_alloc b8 "s4t1_vm"%string mxu [mxu] TileF32 false in
      let '(b10, t_t2, r_t2) := tpb_alloc b9 "s4t2_vm"%string mxu [mxu] TileF32 false in
      let '(b11, r_yo, f_yo) :=
        if tile_dtype_eqb final_dt TileF32 then (b10, r_d, [])
        else
          let '(bx, t, r) := tpb_alloc b10 "s4yo_vm"%string mxu [mxu] final_dt false in
          (bx, r, [t]) in
      let emit_down_tile (r0 d0 : tix_expr) (rp dp : nat) : list tile_stmt :=
        let emit_inter (i0 : tix_expr) (ip : nat) (dam : tile_acc_mode) : list tile_stmt :=
          let k_step (k0 : tix_expr) (kp : nat) (am : tile_acc_mode) : list tile_stmt :=
            let need_zk := negb (Nat.eqb kp mxu) in
            tpu_zero_if (need_zk || negb (Nat.eqb rp mxu)) t_x r_x ++
            tpu_zero_if (need_zk || negb (Nat.eqb ip mxu)) t_wg r_wg ++
            tpu_zero_if (need_zk || negb (Nat.eqb ip mxu)) t_wu r_wu ++
            [ TsHbmLoad r_x (hbm_ref2 xb (buf_var xb) r0 k0 rp kp) rp kp false;
              TsHbmLoad r_wg (hbm_ref2 wg (buf_var wg) k0 i0 kp ip) kp ip false;
              TsHbmLoad r_wu (hbm_ref2 wu (buf_var wu) k0 i0 kp ip) kp ip false;
              TsContraction 0 r_g r_x r_wg mxu mxu mxu TileBF16 am false;
              TsContraction 0 r_u r_x r_wu mxu mxu mxu TileBF16 am false ] in
          let k_main :=
            if Nat.eqb k_full 0%nat then []
            else if Nat.eqb k_full 1%nat then k_step (TixConst 0) mxu TamOverwrite
            else [TsFor "k0"%string (TixConst 0) (TixConst k_main_hi) (TixConst mxu_z) TlkReduce
                    (k_step (TixVar "k0"%string) mxu (TamOnLoopIv "k0"%string))] in
          let k_tail :=
            if Nat.eqb k_rem 0%nat then []
            else k_step (TixConst k_main_hi) k_rem (if Nat.eqb k_full 0%nat then TamOverwrite else TamAccum) in
          (* Hoist W_down DMA before SiLU+cast so wait_dma sinks past all 6 VPU ops! *)
          k_main ++ k_tail ++
          tpu_zero_if (negb (Nat.eqb ip mxu && Nat.eqb dp mxu)) t_wd r_wd ++
          [ TsHbmLoad r_wd (hbm_ref2 wd (buf_var wd) i0 d0 ip dp) ip dp false ] ++
          emit_tpu_silu_mul r_g r_u r_t1 r_t2 mxu ++
          [ TsElemUnaryExact r_act r_g (TileUnaryCast TileBF16) false dims;
            TsContraction 0 r_d r_act r_wd mxu mxu mxu TileBF16 dam false ] in
        let i_main :=
          if Nat.eqb i_full 0%nat then []
          else if Nat.eqb i_full 1%nat then emit_inter (TixConst 0) mxu TamOverwrite
          else [TsFor "i0"%string (TixConst 0) (TixConst i_main_hi) (TixConst mxu_z) TlkReduce
                  (emit_inter (TixVar "i0"%string) mxu (TamOnLoopIv "i0"%string))] in
        let i_tail :=
          if Nat.eqb i_rem 0%nat then []
          else emit_inter (TixConst i_main_hi) i_rem (if Nat.eqb i_full 0%nat then TamOverwrite else TamAccum) in
        i_main ++ i_tail ++
        (if tile_dtype_eqb final_dt TileF32 then []
         else [TsElemUnaryExact r_yo r_d (TileUnaryCast final_dt) false dims]) ++
        [ TsHbmStore (hbm_ref2 final_ob (buf_var final_ob) r0 d0 rp dp) r_yo rp dp ] in
      let emit_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
        (if Nat.eqb dn_full 0%nat then []
         else if Nat.eqb dn_full 1%nat then emit_down_tile r0 (TixConst 0) rp mxu
         else [TsFor "n0"%string (TixConst 0) (TixConst dn_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_down_tile r0 (TixVar "n0"%string) rp mxu)]) ++
        (if Nat.eqb dn_rem 0%nat then []
         else emit_down_tile r0 (TixConst dn_main_hi) rp dn_rem) in
      let compute_stmts :=
        (if Nat.eqb m_full 0%nat then []
         else if Nat.eqb m_full 1%nat then emit_band (TixConst 0) mxu
         else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
                 (emit_band (TixVar "m0"%string) mxu)]) ++
        (if Nat.eqb m_rem 0%nat then []
         else emit_band (TixConst m_main_hi) m_rem) in
      let b12 := tpb_emits b11 compute_stmts in
      let b13 := tpb_frees b12 (f_yo ++ [t_t2; t_t1; t_d; t_u; t_g; t_wd; t_act; t_wu; t_wg; t_x]) in
      Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b13))
  end.

(** TPU Family 6: [[base_gemm, lora_a, lora_b_add]].
    Computes [mid = X @ A] ONCE per M-band, then accumulates [mid @ B] directly onto
    the [X @ W] MXU accumulator — zero HBM traffic for [t_base] or [t_mid]! *)
Definition lower_tpu_fused_lora
    (arch : string) (caps : tile_target_caps) (sym : string)
    (mm_w mm_a mm_b : bound_contraction) (disc : list nat)
    : option tile_program :=
  let m := bc_m mm_w in
  let k := bc_k mm_w in
  let n := bc_n mm_w in
  let rank := bc_n mm_a in
  let rank_n := Z.to_nat rank in
  let mxu := ttc_tile_p caps in
  let mxu_z := Z.of_nat mxu in
  let xb := bc_lhs_buf mm_w in
  let wb := bc_rhs_buf mm_w in
  let ab := bc_rhs_buf mm_a in
  let bb := bc_rhs_buf mm_b in
  let ob := bc_out_buf mm_b in
  if negb (Z.eqb (bc_m mm_a) m && Z.eqb (bc_k mm_a) k &&
           Z.eqb (bc_m mm_b) m && Z.eqb (bc_n mm_b) n && Z.eqb (bc_k mm_b) rank &&
           Nat.eqb (bc_lhs_buf mm_a) xb && Nat.eqb (bc_lhs_buf mm_b) (bc_out_buf mm_a) &&
           negb (Nat.eqb (bc_out_buf mm_w) (bc_out_buf mm_a)) &&
           (match bc_add_buf mm_b, bc_add_fmt mm_b with
            | Some tb, Some tf => Nat.eqb tb (bc_out_buf mm_w) && floating_format_eqb tf (bc_out_fmt mm_w)
            | _, _ => false
            end) &&
           contraction_is_plain_gemmb mm_w && contraction_is_plain_gemmb mm_a &&
           negb (bc_causal mm_b) &&
           (match bc_scale_raw mm_b, bc_bias_buf mm_b with None, None => true | _, _ => false end) &&
           bound_epilogue_act_eqb (bc_epilogue mm_b) EpiNone &&
           Nat.leb rank_n mxu &&
           Z.eqb (bc_batch mm_w) 1 && Z.eqb (bc_n_q_heads mm_w) 1 && Z.eqb (bc_n_kv_heads mm_w) 1 &&
           Z.eqb (bc_batch mm_a) 1 && Z.eqb (bc_n_q_heads mm_a) 1 && Z.eqb (bc_n_kv_heads mm_a) 1 &&
           Z.eqb (bc_batch mm_b) 1 && Z.eqb (bc_n_q_heads mm_b) 1 && Z.eqb (bc_n_kv_heads mm_b) 1 &&
           floating_format_eqb (bc_lhs_fmt mm_w) (bc_rhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_a) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_rhs_fmt mm_a) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_b) (bc_out_fmt mm_a) &&
           floating_format_eqb (bc_rhs_fmt mm_b) (bc_lhs_fmt mm_w) &&
           floating_format_eqb (bc_lhs_fmt mm_b) (bc_rhs_fmt mm_b) &&
           negb (bc_lhs_transposed mm_w) && negb (bc_rhs_transposed mm_w) &&
           negb (bc_lhs_transposed mm_a) && negb (bc_rhs_transposed mm_a) &&
           negb (bc_lhs_transposed mm_b) && negb (bc_rhs_transposed mm_b))
  then None else
  let? in_dt := floating_to_tile_dtype caps (bc_lhs_fmt mm_w) in
  if negb (tile_dtype_eqb in_dt TileBF16) then None else
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_w) in
  let? _ := floating_to_tile_dtype caps (bc_out_fmt mm_a) in
  let? out_dt := floating_to_tile_dtype caps (bc_out_fmt mm_b) in
  let decls :=
    [mk_hbm_decl_2d xb (buf_var xb) m k TileBF16 false false;
     mk_hbm_decl_2d wb (buf_var wb) k n TileBF16 false false;
     mk_hbm_decl_2d ab (buf_var ab) k rank TileBF16 false false;
     mk_hbm_decl_2d bb (buf_var bb) rank n TileBF16 false false;
     mk_hbm_decl_2d ob (buf_var ob) m n out_dt true false] in
  let arg_bufs := [xb; wb; ab; bb; ob] in
  let wr_bufs := [ob] in
  let m_full := (Z.to_nat m / mxu)%nat in
  let m_rem := Nat.modulo (Z.to_nat m) mxu in
  let n_full := (Z.to_nat n / mxu)%nat in
  let n_rem := Nat.modulo (Z.to_nat n) mxu in
  let k_full := (Z.to_nat k / mxu)%nat in
  let m_main_hi := Z.of_nat (m_full * mxu)%nat in
  let n_main_hi := Z.of_nat (n_full * mxu)%nat in
  let use_pp := Nat.leb 2%nat k_full in
  let dims := Some (mxu, mxu) in
  let b0 := tpb_empty in
  let '(b1, t_x0, r_x0) := tpb_alloc b0 "lx0_vm"%string mxu [mxu] TileBF16 true in
  let '(b2, t_w0, r_w0) := tpb_alloc b1 "lw0_vm"%string mxu [mxu] TileBF16 true in
  let '(b2p, pp_opt, pp_frees) :=
    if use_pp then
      let '(bp1, t_x1, r_x1) := tpb_alloc b2 "lx1_vm"%string mxu [mxu] TileBF16 true in
      let '(bp2, t_w1, r_w1) := tpb_alloc bp1 "lw1_vm"%string mxu [mxu] TileBF16 true in
      (bp2, Some (t_x1, r_x1, t_w1, r_w1), [t_w1; t_x1])
    else (b2, None, []) in
  let '(b3, t_mf, r_mf) := tpb_alloc b2p "lmf_vm"%string mxu [mxu] TileF32 true in
  let '(b4, t_mb, r_mb) := tpb_alloc b3 "lmb_vm"%string mxu [mxu] TileBF16 true in
  let '(b5, t_bl, r_bl) := tpb_alloc b4 "lbl_vm"%string mxu [mxu] TileBF16 true in
  let '(b6, t_c, r_c) := tpb_alloc b5 "lc_vm"%string mxu [mxu] TileF32 true in
  let '(b7, r_yo, f_yo) :=
    if tile_dtype_eqb out_dt TileF32 then (b6, r_c, [])
    else
      let '(bx, t, r) := tpb_alloc b6 "lyo_vm"%string mxu [mxu] out_dt false in
      (bx, r, [t]) in
  let emit_m_band (r0 : tix_expr) (rp : nat) : list tile_stmt :=
    let mid_stmts :=
      emit_tpu_k_loop_pp mxu k xb ab t_x0 r_x0 t_w0 r_w0 pp_opt r_mf r0 (TixConst 0) rp rank_n 0 ++
      [ TsElemUnaryExact r_mb r_mf (TileUnaryCast TileBF16) false dims ] in
    let emit_n_tile (c0 : tix_expr) (cp : nat) : list tile_stmt :=
      emit_tpu_k_loop_pp mxu k xb wb t_x0 r_x0 t_w0 r_w0 pp_opt r_c r0 c0 rp cp 0 ++
      tpu_zero_if (negb (Nat.eqb rank_n mxu && Nat.eqb cp mxu)) t_bl r_bl ++
      [ TsHbmLoad r_bl (hbm_ref2 bb (buf_var bb) (TixConst 0) c0 rank_n cp) rank_n cp false;
        TsContraction 0 r_c r_mb r_bl mxu mxu mxu TileBF16 TamAccum false ] ++
      (if tile_dtype_eqb out_dt TileF32 then []
       else [TsElemUnaryExact r_yo r_c (TileUnaryCast out_dt) false dims]) ++
      [ TsHbmStore (hbm_ref2 ob (buf_var ob) r0 c0 rp cp) r_yo rp cp ] in
    mid_stmts ++
    (if Nat.eqb n_full 0%nat then []
     else if Nat.eqb n_full 1%nat then emit_n_tile (TixConst 0) mxu
     else [TsFor "n0"%string (TixConst 0) (TixConst n_main_hi) (TixConst mxu_z) TlkParallel
             (emit_n_tile (TixVar "n0"%string) mxu)]) ++
    (if Nat.eqb n_rem 0%nat then []
     else emit_n_tile (TixConst n_main_hi) n_rem) in
  let compute_stmts :=
    (if Nat.eqb m_full 0%nat then []
     else if Nat.eqb m_full 1%nat then emit_m_band (TixConst 0) mxu
     else [TsFor "m0"%string (TixConst 0) (TixConst m_main_hi) (TixConst mxu_z) TlkParallel
             (emit_m_band (TixVar "m0"%string) mxu)]) ++
    (if Nat.eqb m_rem 0%nat then []
     else emit_m_band (TixConst m_main_hi) m_rem) in
  let b8 := tpb_emits b7 compute_stmts in
  let frees := f_yo ++ [t_c; t_bl; t_mb; t_mf] ++ pp_frees ++ [t_w0; t_x0] in
  let b9 := tpb_frees b8 frees in
  Some (tpu_finalize_program sym arch decls arg_bufs wr_bufs disc (tpb_finish b9)).

(** ** 6. Top-Level Verified Pipeline Slice Compiler *)

(** Compute discarded internal buffers for a multi-stage slice:
    buffers written by an earlier stage in [stages] and read by a later stage
    in [stages], excluding any final output buffer written by the last stage. *)
Definition compute_slice_discarded_bufs (stages : list bound_pipeline_stage)
    : list nat :=
  let fix go (xs : list bound_pipeline_stage) : list nat :=
    match xs with
    | [] | [_] => []
    | st :: rest =>
        let later_reads := flat_map bps_reads rest in
        let later_writes := flat_map bps_writes rest in
        let cand := filter (fun b => nat_inb b later_reads && negb (nat_inb b later_writes))
                      (bps_writes st) in
        cand ++ go rest
    end in
  nat_dedup (go stages).

(** Dispatch bound single-stage or fused multi-stage slice to Trainium or TPU lowerers. *)
Definition lower_bound_slice_to_tile
    (arch : string) (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (disc : list nat)
    : option tile_program :=
  if tile_arch_is_trn arch then
    match stages with
    | [st] =>
        match bps_stage st with
        | StageContraction c => lower_trn_contraction arch caps sched sym c
        | StageRowReduce r => lower_trn_row_reduce arch caps sched sym r
        | StageElemwise e => lower_trn_elementwise arch caps sched sym e
        | StageAffineScan s => lower_trn_affine_scan arch caps sched sym s
        end
    | [st1; st2] =>
        match bps_stage st1, bps_stage st2 with
        | StageRowReduce rr, StageContraction mm =>
            lower_trn_fused_rmsnorm_matmul arch caps sched sym None rr mm disc
        | StageContraction bmm, StageRowReduce sm =>
            lower_trn_fused_bmm_softmax arch caps sched sym bmm sm disc
        | _, _ => None
        end
    | [st1; st2; st3] =>
        match bps_stage st1, bps_stage st2, bps_stage st3 with
        | StageElemwise ew, StageRowReduce rr, StageContraction mm =>
            match match_ew_binary_add_stage ew with
            | Some (r, c, b1, b2, ob, f1, f2, ofmt_ew) =>
                if Z.eqb r (brr_rows rr) && Z.eqb c (brr_cols rr) &&
                   Nat.eqb ob (brr_in_buf rr) &&
                   floating_format_eqb ofmt_ew (brr_in_fmt rr) &&
                   negb (Nat.eqb b1 b2) then
                  lower_trn_fused_rmsnorm_matmul arch caps sched sym (Some (b1, b2, ob, f1, f2)) rr mm disc
                else None
            | None => None
            end
        | StageContraction mm, StageElemwise ew, StageRowReduce rr =>
            match match_ew_binary_add_stage ew with
            | Some (r, c, b1, b2, ob, f1, f2, ofmt_ew) =>
                if negb (Z.eqb r (bc_m mm) && Z.eqb c (bc_n mm) &&
                         Nat.eqb ob (brr_in_buf rr) &&
                         floating_format_eqb ofmt_ew (brr_in_fmt rr) &&
                         negb (Nat.eqb b1 b2)) then None
                else if Nat.eqb b1 (bc_out_buf mm) && floating_format_eqb f1 (bc_out_fmt mm) then
                  lower_trn_fused_matmul_add_rmsnorm arch caps sched sym mm b2 f2 rr disc
                else if Nat.eqb b2 (bc_out_buf mm) && floating_format_eqb f2 (bc_out_fmt mm) then
                  lower_trn_fused_matmul_add_rmsnorm arch caps sched sym mm b1 f1 rr disc
                else None
            | None => None
            end
        | StageContraction mm_g, StageContraction mm_u, StageElemwise ew =>
            match match_ew_silu_mul_stage ew with
            | Some (r, c, gb, ub, gfmt, ufmt, ob, ofmt) =>
                if negb (Z.eqb r (bc_m mm_g) && Z.eqb c (bc_n mm_g) && negb (Nat.eqb gb ub)) then None
                else if Nat.eqb gb (bc_out_buf mm_g) && Nat.eqb ub (bc_out_buf mm_u) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_g) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_u) then
                  lower_trn_fused_swiglu arch caps sched sym mm_g mm_u ob ofmt None disc
                else if Nat.eqb gb (bc_out_buf mm_u) && Nat.eqb ub (bc_out_buf mm_g) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_u) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_g) then
                  lower_trn_fused_swiglu arch caps sched sym mm_u mm_g ob ofmt None disc
                else None
            | None => None
            end
        | StageContraction mm_w, StageContraction mm_a, StageContraction mm_b =>
            lower_trn_fused_lora arch caps sched sym mm_w mm_a mm_b disc
        | StageContraction qk, StageRowReduce sm, StageContraction pv =>
            lower_trn_fused_sdpa arch caps sched sym qk sm pv disc
        | _, _, _ => None
        end
    | [st1; st2; st3; st4] =>
        match bps_stage st1, bps_stage st2, bps_stage st3, bps_stage st4 with
        | StageContraction mm_g, StageContraction mm_u, StageElemwise ew, StageContraction mm_d =>
            match match_ew_silu_mul_stage ew with
            | Some (r, c, gb, ub, gfmt, ufmt, ob, ofmt) =>
                if negb (Z.eqb r (bc_m mm_g) && Z.eqb c (bc_n mm_g) && negb (Nat.eqb gb ub)) then None
                else if Nat.eqb gb (bc_out_buf mm_g) && Nat.eqb ub (bc_out_buf mm_u) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_g) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_u) then
                  lower_trn_fused_swiglu arch caps sched sym mm_g mm_u ob ofmt (Some mm_d) disc
                else if Nat.eqb gb (bc_out_buf mm_u) && Nat.eqb ub (bc_out_buf mm_g) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_u) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_g) then
                  lower_trn_fused_swiglu arch caps sched sym mm_u mm_g ob ofmt (Some mm_d) disc
                else None
            | None => None
            end
        | _, _, _, _ => None
        end
    | _ => None
    end
  else if tile_arch_is_tpu arch then
    match stages with
    | [st] =>
        match bps_stage st with
        | StageContraction c => lower_tpu_contraction arch caps sym c
        | StageRowReduce r => lower_tpu_row_reduce arch caps sym r
        | StageElemwise e => lower_tpu_elementwise arch caps sym e
        | StageAffineScan _ => None
        end
    | [st1; st2] =>
        match bps_stage st1, bps_stage st2 with
        | StageRowReduce rr, StageContraction mm =>
            lower_tpu_fused_rmsnorm_matmul arch caps sym None rr mm disc
        | StageContraction bmm, StageRowReduce sm =>
            lower_tpu_fused_bmm_softmax arch caps sym bmm sm disc
        | _, _ => None
        end
    | [st1; st2; st3] =>
        match bps_stage st1, bps_stage st2, bps_stage st3 with
        | StageElemwise ew, StageRowReduce rr, StageContraction mm =>
            match match_ew_binary_add_stage ew with
            | Some (r, c, b1, b2, ob, f1, f2, ofmt_ew) =>
                if Z.eqb r (brr_rows rr) && Z.eqb c (brr_cols rr) &&
                   Nat.eqb ob (brr_in_buf rr) &&
                   floating_format_eqb ofmt_ew (brr_in_fmt rr) &&
                   negb (Nat.eqb b1 b2) then
                  lower_tpu_fused_rmsnorm_matmul arch caps sym (Some (b1, b2, ob, f1, f2)) rr mm disc
                else None
            | None => None
            end
        | StageContraction mm, StageElemwise ew, StageRowReduce rr =>
            match match_ew_binary_add_stage ew with
            | Some (r, c, b1, b2, ob, f1, f2, ofmt_ew) =>
                if negb (Z.eqb r (bc_m mm) && Z.eqb c (bc_n mm) &&
                         Nat.eqb ob (brr_in_buf rr) &&
                         floating_format_eqb ofmt_ew (brr_in_fmt rr) &&
                         negb (Nat.eqb b1 b2)) then None
                else if Nat.eqb b1 (bc_out_buf mm) && floating_format_eqb f1 (bc_out_fmt mm) then
                  lower_tpu_fused_matmul_add_rmsnorm arch caps sym mm b2 f2 rr disc
                else if Nat.eqb b2 (bc_out_buf mm) && floating_format_eqb f2 (bc_out_fmt mm) then
                  lower_tpu_fused_matmul_add_rmsnorm arch caps sym mm b1 f1 rr disc
                else None
            | None => None
            end
        | StageContraction mm_g, StageContraction mm_u, StageElemwise ew =>
            match match_ew_silu_mul_stage ew with
            | Some (r, c, gb, ub, gfmt, ufmt, ob, ofmt) =>
                if negb (Z.eqb r (bc_m mm_g) && Z.eqb c (bc_n mm_g) && negb (Nat.eqb gb ub)) then None
                else if Nat.eqb gb (bc_out_buf mm_g) && Nat.eqb ub (bc_out_buf mm_u) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_g) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_u) then
                  lower_tpu_fused_swiglu arch caps sym mm_g mm_u ob ofmt None disc
                else if Nat.eqb gb (bc_out_buf mm_u) && Nat.eqb ub (bc_out_buf mm_g) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_u) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_g) then
                  lower_tpu_fused_swiglu arch caps sym mm_u mm_g ob ofmt None disc
                else None
            | None => None
            end
        | StageContraction mm_w, StageContraction mm_a, StageContraction mm_b =>
            lower_tpu_fused_lora arch caps sym mm_w mm_a mm_b disc
        | StageContraction qk, StageRowReduce sm, StageContraction pv =>
            lower_tpu_fused_sdpa arch caps sym qk sm pv disc
        | _, _, _ => None
        end
    | [st1; st2; st3; st4] =>
        match bps_stage st1, bps_stage st2, bps_stage st3, bps_stage st4 with
        | StageContraction mm_g, StageContraction mm_u, StageElemwise ew, StageContraction mm_d =>
            match match_ew_silu_mul_stage ew with
            | Some (r, c, gb, ub, gfmt, ufmt, ob, ofmt) =>
                if negb (Z.eqb r (bc_m mm_g) && Z.eqb c (bc_n mm_g) && negb (Nat.eqb gb ub)) then None
                else if Nat.eqb gb (bc_out_buf mm_g) && Nat.eqb ub (bc_out_buf mm_u) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_g) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_u) then
                  lower_tpu_fused_swiglu arch caps sym mm_g mm_u ob ofmt (Some mm_d) disc
                else if Nat.eqb gb (bc_out_buf mm_u) && Nat.eqb ub (bc_out_buf mm_g) &&
                        floating_format_eqb gfmt (bc_out_fmt mm_u) &&
                        floating_format_eqb ufmt (bc_out_fmt mm_g) then
                  lower_tpu_fused_swiglu arch caps sym mm_u mm_g ob ofmt (Some mm_d) disc
                else None
            | None => None
            end
        | _, _, _, _ => None
        end
    | _ => None
    end
  else None.

(** Decidable HBM write-set containment checker over [TileKernelIR]. *)

Fixpoint string_inb (s : string) (xs : list string) : bool :=
  match xs with
  | [] => false
  | x :: rest => String.eqb s x || string_inb s rest
  end.

Lemma string_inb_false_not_in : forall s xs,
  string_inb s xs = false -> ~ In s xs.
Proof.
  intros s xs; induction xs as [|x r IH]; cbn; [tauto|].
  intro H. apply Bool.orb_false_iff in H as [Hne Hr].
  intros [<- | Hin]; [rewrite String.eqb_refl in Hne; discriminate | exact (IH Hr Hin)].
Qed.

Lemma string_inb_true_in : forall s xs,
  string_inb s xs = true -> In s xs.
Proof.
  intros s xs; induction xs as [|x r IH]; cbn; [discriminate|].
  intro H. apply Bool.orb_true_iff in H as [Heq | Hr].
  - left; symmetry; apply String.eqb_eq; exact Heq.
  - right; exact (IH Hr).
Qed.

Definition ref_hbm_write_inb (allowed : list string) (r : tile_ref) : bool :=
  match tr_id r with
  | TbrHbm _ nm => string_inb nm allowed
  | _ => true
  end.

Fixpoint tile_stmt_hbm_writes_inb (allowed : list string) (st : tile_stmt) {struct st}
    : bool :=
  let fix go (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: r => tile_stmt_hbm_writes_inb allowed s && go r
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => true
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb && go eb
  | TsHbmLoad dst _ _ _ _
  | TsHbmStore dst _ _ _
  | TsContraction _ dst _ _ _ _ _ _ _ _
  | TsAccumDrain dst _ _ _ _ _ _
  | TsTranspose _ _ dst _ _ _ _ _
  | TsRowReduce dst _ _ _ _ _
  | TsBroadcastRow dst _ _ _ _
  | TsElemBinary dst _ _ _ _
  | TsElemScalar dst _ _ _ _ _ _
  | TsFillScalar dst _ _
  | TsElemLut dst _ _ _ _ _ _
  | TsElemUnaryExact dst _ _ _ _
  | TsCausalMask dst _ _ _ _
  | TsAffineScan dst _ _ _ _ _ _ _ => ref_hbm_write_inb allowed dst
  | TsActReduce dst _ _ _ _ rd _ _ =>
      ref_hbm_write_inb allowed dst && ref_hbm_write_inb allowed rd
  end.

Definition tile_stmts_hbm_writes_inb (allowed : list string) (stmts : list tile_stmt)
    : bool :=
  forallb (tile_stmt_hbm_writes_inb allowed) stmts.

Local Lemma tile_stmt_hbm_writes_go_eq : forall allowed xs,
  (fix go (l : list tile_stmt) : bool :=
     match l with
     | [] => true
     | s :: r => tile_stmt_hbm_writes_inb allowed s && go r
     end) xs =
  tile_stmts_hbm_writes_inb allowed xs.
Proof.
  intros allowed xs; induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Definition tp_written_hbm_names (tp : tile_program) : list string :=
  map thd_name (filter thd_is_output (tp_hbm_decls tp)).

(** Adapt outer ABI metadata of [TileCompositionalLowering.lower_normalized_to_tile]
    for exact mode while keeping [tp_body], [tp_arch], and EVERY
    [(thd_buf_id, thd_name, thd_dt, thd_static_shape, thd_is_output)] IDENTICAL!
    In-place read-write buffers ([thd_is_output = true] AND read by [TsHbmLoad])
    remain in [tp_param_names] with [thd_shared = false] so NKI passes them as
    parameters instead of shadowing them with uninitialized [nl.shared_hbm]. *)
Definition adapt_exact_hbm_decl (is_trn : bool) (read_nms : list string)
    (d : tile_hbm_decl) : tile_hbm_decl :=
  mk_tile_hbm_decl (thd_buf_id d) (thd_name d) (thd_shape d) (thd_static_shape d)
    (thd_dt d) (thd_is_output d)
    (is_trn && thd_is_output d && negb (string_inb (thd_name d) read_nms)).

Definition adapt_exact_tile_program (arch : string) (sched : tile_schedule_spec)
    (sym : string) (call : pipeline_stage_call) (tp0 : tile_program)
    : option tile_program :=
  let is_trn := tile_arch_is_trn arch in
  let read_nms := tile_stmts_hbm_read_names (tp_body tp0) in
  let decls' := map (adapt_exact_hbm_decl is_trn read_nms) (tp_hbm_decls tp0) in
  let param_names :=
    if is_trn then
      map thd_name (filter (fun d => negb (thd_is_output d) || string_inb (thd_name d) read_nms) decls')
    else map thd_name decls' in
  let ret_names :=
    if is_trn then map thd_name (filter thd_is_output decls')
    else [] in
  let amap := stage_buf_arg_map 0%nat (psc_args call) in
  match map_option (map_pos_to_pbuf amap) (tp_arg_bufs tp0),
        map_option (map_pos_to_pbuf amap) (tp_written_bufs tp0) with
  | Some arg_bufs', Some wr_bufs' =>
      if nat_nodupb arg_bufs' then
        Some (mk_tile_program sym arch decls' param_names ret_names
                arg_bufs' wr_bufs' [] 1 (tss_sbuf_ssa_unpin sched) (tp_body tp0))
      else None
  | _, _ => None
  end.

Lemma adapt_exact_tile_program_spec :
  forall arch sched sym call tp0 tp_ad,
    adapt_exact_tile_program arch sched sym call tp0 = Some tp_ad ->
    tp_body tp_ad = tp_body tp0 /\
    tp_hbm_decls tp_ad =
      map (adapt_exact_hbm_decl (tile_arch_is_trn arch) (tile_stmts_hbm_read_names (tp_body tp0)))
          (tp_hbm_decls tp0) /\
    tp_discarded_bufs tp_ad = [] /\
    NoDup (tp_arg_bufs tp_ad).
Proof.
  intros arch sched sym call tp0 tp_ad H.
  unfold adapt_exact_tile_program in H.
  destruct (map_option _ (tp_arg_bufs tp0)) as [arg_bufs'|]; [|discriminate].
  destruct (map_option _ (tp_written_bufs tp0)) as [wr_bufs'|]; [|discriminate].
  destruct (nat_nodupb arg_bufs') eqn:Enodup; [|discriminate].
  injection H as <-.
  cbn [tp_body tp_hbm_decls tp_discarded_bufs tp_arg_bufs].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | exact (nat_nodupb_sound _ Enodup)]]].
Qed.

(** Exact bit-preserving 2D scalar-prelude sinking: moves a pure
    [ScalarInstruction id op ops] immediately preceding an inner unit
    [ForInstruction lo hi st iv [] [] [] [] body] inside [body] when
    [id] does not shadow [lo/hi/st/iv] and [iv] is not in [ops].
    This allows [TileCompositionalLowering.lower_normalized_to_tile] to lower
    standard 2D MLIR elementwise loops such as
    [scf.for %i { %row = arith.muli %i, %cn; scf.for %j { ... } }] under
    [TilePolicyExact] with 100% bit-for-bit [StructuredIR] equivalence! *)
Definition sink_single_scalar_into_for (r : structured_region) : structured_region :=
  match r with
  | RegionDo (ScalarInstruction id op ops)
      (RegionDo (ForInstruction lo hi st iv [] [] [] [] body) (RegionEnd YieldExit [])) =>
      if negb (Nat.eqb id lo) && negb (Nat.eqb id hi) &&
         negb (Nat.eqb id st) && negb (Nat.eqb id iv) &&
         negb (nat_inb iv ops) then
        RegionDo (ForInstruction lo hi st iv [] [] [] []
                    (RegionDo (ScalarInstruction id op ops) body))
          (RegionEnd YieldExit [])
      else r
  | _ => r
  end.

Fixpoint sink_2d_scalar_prelude_region (r : structured_region) : structured_region :=
  match r with
  | RegionDo (ForInstruction lo hi st iv [] [] [] [] body) next =>
      RegionDo (ForInstruction lo hi st iv [] [] [] [] (sink_single_scalar_into_for body))
        (sink_2d_scalar_prelude_region next)
  | RegionDo i next => RegionDo i (sink_2d_scalar_prelude_region next)
  | RegionEnd k ids => RegionEnd k ids
  end.

Definition sink_2d_scalar_prelude_fn (fn : decoded_function) : decoded_function :=
  let reg := decoded_function_region fn in
  {| decoded_function_symbol := decoded_function_symbol fn;
     decoded_function_role := decoded_function_role fn;
     decoded_function_parameters := decoded_function_parameters fn;
     decoded_function_returns := decoded_function_returns fn;
     decoded_function_attributions := decoded_function_attributions fn;
     decoded_function_properties := decoded_function_properties fn;
     decoded_function_region :=
       {| decoded_argument_ids := decoded_argument_ids reg;
          decoded_argument_types := decoded_argument_types reg;
          decoded_local_environment := decoded_local_environment reg;
          decoded_body := sink_2d_scalar_prelude_region (decoded_body reg) |} |}.

Definition lower_exact_fn_to_tile (arch : string) (fn : decoded_function)
    : option (tile_program * bool) :=
  match lower_normalized_to_tile arch TilePolicyExact fn with
  | Some tp => Some (tp, false)
  | None =>
      match lower_normalized_to_tile arch TilePolicyExact (sink_2d_scalar_prelude_fn fn) with
      | Some tp => Some (tp, true)
      | None => None
      end
  end.

(** Discarded intermediate buffers must NEVER appear in [tp_arg_bufs] or [tp_hbm_decls].
    Short-circuits to [true] when [disc = []] so [TilePolicyExact] retains definitional
    compatibility with [TileNativeRefinement.v]. *)
Definition discarded_disjoint_from_argsb (tp : tile_program) (disc : list nat) : bool :=
  match disc with
  | [] => true
  | _ :: _ =>
      forallb (fun b => negb (nat_inb b disc)) (tp_arg_bufs tp) &&
      forallb (fun d => negb (nat_inb (thd_buf_id d) disc)) (tp_hbm_decls tp)
  end.

Lemma discarded_disjoint_from_argsb_sound : forall tp disc,
  discarded_disjoint_from_argsb tp disc = true ->
  (forall b, In b (tp_arg_bufs tp) -> ~ In b disc) /\
  (forall d, In d (tp_hbm_decls tp) -> ~ In (thd_buf_id d) disc).
Proof.
  intros tp disc H.
  destruct disc as [|x xs]; [split; intros ? _ Hin; inversion Hin|].
  unfold discarded_disjoint_from_argsb in H.
  apply Bool.andb_true_iff in H as [Hargs Hdecls].
  rewrite forallb_forall in Hargs, Hdecls.
  split.
  - intros b Hb Hin.
    specialize (Hargs b Hb); apply Bool.negb_true_iff in Hargs.
    assert (Ht : nat_inb b (x :: xs) = true)
      by (unfold nat_inb; apply existsb_exists; exists b; split; [exact Hin | apply Nat.eqb_refl]).
    congruence.
  - intros d Hd Hin.
    specialize (Hdecls d Hd); apply Bool.negb_true_iff in Hdecls.
    assert (Ht : nat_inb (thd_buf_id d) (x :: xs) = true)
      by (unfold nat_inb; apply existsb_exists; exists (thd_buf_id d); split; [exact Hin | apply Nat.eqb_refl]).
    congruence.
Qed.

(** Reject [SubviewSlice] buffers: every buffer ID touched by a verified tile
    slice must resolve directly to a [PublicBuffer] or [InternalAlloc] so
    distinct buffer IDs cannot alias an underlying allocation via overlapping
    subviews. *)
Definition buf_is_direct_non_subviewb (prog : pipeline_program) (bid : nat) : bool :=
  match nth_error (pp_buffers prog) bid with
  | Some (PublicBuffer _ _ _) | Some (InternalAlloc _ _ _) => true
  | _ => false
  end.

(** Reject any multi-stage fused candidate whose HBM declarations (input OR
    output) alias any buffer written by a non-final stage. Combined with
    [nat_nodupb (flat_map bps_writes stages)], this closes overwritten
    intermediate aliases and in-place final stage contractions. *)
Definition non_final_writes_disjoint_from_declsb
    (stages : list bound_pipeline_stage) (tp : tile_program) : bool :=
  match stages with
  | [] | [_] => true
  | _ =>
      let non_final_writes := flat_map bps_writes (removelast stages) in
      forallb (fun d => negb (nat_inb (thd_buf_id d) non_final_writes)) (tp_hbm_decls tp)
  end.

(** Finalize a candidate [tile_program]: check policy, HBM write-set containment,
    disjointness of discarded intermediates from arguments/decls, duplicate-free
    buffer IDs across arguments and HBM declarations, and run
    [allocate_tile_program arch]. *)
Definition verify_and_alloc_candidate (arch : string) (pol : tile_numerical_policy)
    (tp : tile_program) (disc : list nat)
    : option (tile_program * tile_program_placement * list nat) :=
  if discarded_disjoint_from_argsb tp disc &&
     (nat_nodupb (tp_arg_bufs tp) &&
      nat_nodupb (map thd_buf_id (tp_hbm_decls tp))) &&
     (tile_program_policy_okb pol tp &&
      tile_stmts_hbm_writes_inb (tp_written_hbm_names tp) (tp_body tp)) then
    match allocate_tile_program arch tp with
    | Some pl => Some (tp, pl, disc)
    | None => None
    end
  else None.

(** Master Top-Level Verified Tile Pipeline Slice Compiler Entrypoint. *)
Definition compile_verified_tile_slice_ir
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (sym : string) (prog : pipeline_program) (funcs : list decoded_function)
    (slice_ids : list nat) (live_after_slice : list nat)
    : option (tile_program * tile_program_placement * list nat) :=
  if negb (tile_schedule_target_legalb arch sched) then None else
  if negb (pipeline_program_wfb prog) then None else
  match tile_target_caps_of_arch arch with
  | None => None
  | Some caps =>
      match slice_ids with
      | [] => None
      | _ =>
          match pol with
          | TilePolicyExact =>
              match slice_ids with
              | [sid] =>
                  match nth_error (pp_stages prog) sid with
                  | None => None
                  | Some call =>
                      match find_decoded_function funcs (psc_symbol call) with
                      | None => None
                      | Some fn =>
                          match lower_exact_fn_to_tile arch fn with
                          | None => None
                          | Some (tp0, _) =>
                              match adapt_exact_tile_program arch sched sym call tp0 with
                              | None => None
                              | Some tp_ad =>
                                  if negb (forallb (buf_is_direct_non_subviewb prog) (tp_arg_bufs tp_ad))
                                  then None else
                                  let tp_opt := run_tile_target_passes sched TilePolicyExact tp_ad in
                                  verify_and_alloc_candidate arch TilePolicyExact tp_opt []
                              end
                          end
                      end
                  end
              | _ => None
              end
          | TilePolicyBounded =>
              match bind_scf_pipeline_slice prog funcs slice_ids with
              | None => None
              | Some stages =>
                  if negb (nat_nodupb (flat_map bps_writes stages)) then None else
                  let disc := compute_slice_discarded_bufs stages in
                  if negb (dead_intermediates_okb disc live_after_slice) then None else
                  match lower_bound_slice_to_tile arch caps sched sym stages disc with
                  | None => None
                  | Some tp0 =>
                      let all_ast_writes := nat_dedup (flat_map bps_writes stages) in
                      let elided_writes :=
                        filter (fun b => negb (nat_inb b (tp_written_bufs tp0))) all_ast_writes in
                      if negb (forallb (fun b => nat_inb b disc) elided_writes) then None else
                      if negb (non_final_writes_disjoint_from_declsb stages tp0) then None else
                      if negb (forallb (buf_is_direct_non_subviewb prog)
                                 (flat_map bps_reads stages ++ flat_map bps_writes stages ++ disc ++
                                  tp_arg_bufs tp0 ++ map thd_buf_id (tp_hbm_decls tp0)))
                      then None else
                      let tp_opt := run_tile_target_passes sched TilePolicyBounded tp0 in
                      match verify_and_alloc_candidate arch TilePolicyBounded tp_opt disc with
                      | Some res => Some res
                      | None => verify_and_alloc_candidate arch TilePolicyBounded tp0 disc
                      end
                  end
              end
          end
      end
  end.

(** ** 7. Proved Soundness & Refinement Theorems (100% Closed Under Global Context) *)

(** *** 7a. Operational HBM Write-Set Framing Theorem over [eval_tile_stmts] *)

Local Lemma eval_ref_write_hbm_frame : forall allowed st dst dims g st' nm,
  ref_hbm_write_inb allowed dst = true ->
  eval_ref_write st dst dims g = Some st' ->
  ~ In nm allowed ->
  tes_hbm st' nm = tes_hbm st nm.
Proof.
  intros allowed st [bid sls] dims g st' nm Hw Hwr Hnin.
  unfold eval_ref_write in Hwr; cbn in Hw, Hwr.
  destruct (eval_slices_all (tes_env st) (tes_pid st) sls) as [axs|]; [|discriminate].
  destruct (slices_2d_window_strided (ref_row_stride st bid) 0%nat axs) as [[[r0 c0] rl] cl].
  destruct bid as [hbid hnm | tid tnm | ab anm | sp snm]; try discriminate.
  - injection Hwr as <-; cbn.
    unfold grid_map_set.
    destruct (String.eqb_spec nm hnm) as [<-|Hne]; [|reflexivity].
    exfalso; apply Hnin; apply string_inb_true_in; exact Hw.
  - injection Hwr as <-; reflexivity.
  - injection Hwr as <-; reflexivity.
Qed.

Local Lemma eval_tile_mut_hbm_writes_subset : forall hw allowed,
  (forall st s st', eval_tile_stmt hw st s st' ->
     tile_stmt_hbm_writes_inb allowed s = true ->
     forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm) /\
  (forall st ss st', eval_tile_stmts hw st ss st' ->
     tile_stmts_hbm_writes_inb allowed ss = true ->
     forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm) /\
  (forall iv l s k rem body st st', eval_tile_for_iter hw iv l s k rem body st st' ->
     tile_stmts_hbm_writes_inb allowed body = true ->
     forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm).
Proof.
  intros hw allowed.
  apply (eval_tile_mut_ind hw
    (fun st s st' _ =>
       tile_stmt_hbm_writes_inb allowed s = true ->
       forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm)
    (fun st ss st' _ =>
       tile_stmts_hbm_writes_inb allowed ss = true ->
       forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm)
    (fun iv l s k rem body st st' _ =>
       tile_stmts_hbm_writes_inb allowed body = true ->
       forall nm, ~ In nm allowed -> tes_hbm st' nm = tes_hbm st nm));
    intros; try reflexivity.
  - (* For *)
    match goal with
    | Hw : tile_stmt_hbm_writes_inb allowed (TsFor _ _ _ _ _ _) = true,
      IH : tile_stmts_hbm_writes_inb allowed _ = true -> _ |- _ =>
        cbn [tile_stmt_hbm_writes_inb] in Hw; rewrite tile_stmt_hbm_writes_go_eq in Hw;
        apply IH; [exact Hw | assumption]
    end.
  - (* IfTrue *)
    match goal with
    | Hw : tile_stmt_hbm_writes_inb allowed (TsIf _ _ _) = true,
      IH : tile_stmts_hbm_writes_inb allowed _ = true -> _ |- _ =>
        cbn [tile_stmt_hbm_writes_inb] in Hw; rewrite !tile_stmt_hbm_writes_go_eq in Hw;
        apply Bool.andb_true_iff in Hw as [Htb _]; apply IH; [exact Htb | assumption]
    end.
  - (* IfFalse *)
    match goal with
    | Hw : tile_stmt_hbm_writes_inb allowed (TsIf _ _ _) = true,
      IH : tile_stmts_hbm_writes_inb allowed _ = true -> _ |- _ =>
        cbn [tile_stmt_hbm_writes_inb] in Hw; rewrite !tile_stmt_hbm_writes_go_eq in Hw;
        apply Bool.andb_true_iff in Hw as [_ Heb]; apply IH; [exact Heb | assumption]
    end.
  - (* HbmLoadNoPad *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* HbmLoadZeroPad *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* HbmStore *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* Contraction *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* AccumDrainNoScale *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* AccumDrainScaled *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* Transpose *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* RowReduceAxis1 *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* RowReduceAxis0 *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* BroadcastRow *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ElemBinary *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ElemScalar1 *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ElemScalar2 *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* FillScalar *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ElemLut *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ElemUnaryExact *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* ActReduce *)
    match goal with
    | Hw : tile_stmt_hbm_writes_inb allowed (TsActReduce _ _ _ _ _ _ _ _) = true,
      Hr1 : eval_ref_write _ _ _ _ = Some ?st1,
      Hr2 : eval_ref_write ?st1 _ _ _ = Some _ |- _ =>
        cbn [tile_stmt_hbm_writes_inb] in Hw;
        apply Bool.andb_true_iff in Hw as [Hw1 Hw2];
        transitivity (tes_hbm st1 nm);
          [eapply eval_ref_write_hbm_frame; [exact Hw2 | exact Hr2 | assumption]
          |eapply eval_ref_write_hbm_frame; [exact Hw1 | exact Hr1 | assumption]]
    end.
  - (* CausalMask *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* AffineScan *) eapply eval_ref_write_hbm_frame; eassumption.
  - (* StmtsCons *)
    match goal with
    | Hw : tile_stmts_hbm_writes_inb allowed (_ :: _) = true,
      IH1 : tile_stmt_hbm_writes_inb allowed _ = true -> forall nm0, ~ In nm0 allowed -> tes_hbm ?st1 nm0 = _,
      IH2 : tile_stmts_hbm_writes_inb allowed _ = true -> forall nm0, ~ In nm0 allowed -> _ = tes_hbm ?st1 nm0 |- _ =>
        cbn [tile_stmts_hbm_writes_inb forallb] in Hw;
        apply Bool.andb_true_iff in Hw as [Hs Hr];
        transitivity (tes_hbm st1 nm);
          [apply IH2; [exact Hr | assumption] | apply IH1; [exact Hs | assumption]]
    end.
  - (* ForStep *)
    match goal with
    | Hw : tile_stmts_hbm_writes_inb allowed _ = true,
      IH1 : tile_stmts_hbm_writes_inb allowed _ = true -> forall nm0, ~ In nm0 allowed -> tes_hbm ?st1 nm0 = _,
      IH2 : tile_stmts_hbm_writes_inb allowed _ = true -> forall nm0, ~ In nm0 allowed -> _ = tes_hbm ?st1 nm0 |- _ =>
        transitivity (tes_hbm st1 nm);
          [apply IH2; [exact Hw | assumption] | apply IH1; [exact Hw | assumption]]
    end.
Qed.

Theorem tile_stmts_hbm_writes_subset :
  forall hw allowed st0 stmts st1,
    tile_stmts_hbm_writes_inb allowed stmts = true ->
    eval_tile_stmts hw st0 stmts st1 ->
    forall nm, ~ In nm allowed -> tes_hbm st1 nm = tes_hbm st0 nm.
Proof.
  intros hw allowed st0 stmts st1 Hin Hev nm Hnin.
  exact (proj1 (proj2 (eval_tile_mut_hbm_writes_subset hw allowed)) st0 stmts st1 Hev Hin nm Hnin).
Qed.

(** *** 7b. Target Gating, Policy, Allocation, and Live-Intermediate Theorems *)

Theorem compile_verified_tile_slice_ir_rejects_cuda :
  forall pol sched sym prog funcs slice_ids live,
    compile_verified_tile_slice_ir "sm_80"%string pol sched sym prog funcs slice_ids live = None /\
    compile_verified_tile_slice_ir "sm_90a"%string pol sched sym prog funcs slice_ids live = None.
Proof.
  intros pol sched sym prog funcs slice_ids live.
  destruct (tile_schedule_target_legalb_rejects_cuda sched) as [H80 H90].
  unfold compile_verified_tile_slice_ir.
  rewrite H80, H90. split; reflexivity.
Qed.

Theorem compile_verified_tile_slice_ir_trn2_flags_rejected_on_trn1 :
  forall pol sched sym prog funcs slice_ids live,
    (tss_spmd_lnc2 sched = true \/ tss_fp8_double_row sched = true) ->
    compile_verified_tile_slice_ir "nc_v2"%string pol sched sym prog funcs slice_ids live = None.
Proof.
  intros pol sched sym prog funcs slice_ids live Hflag.
  unfold compile_verified_tile_slice_ir.
  destruct (tile_schedule_target_legalb "nc_v2"%string sched) eqn:Eleg; [|reflexivity].
  exfalso.
  destruct (tile_schedule_target_legalb_sound "nc_v2"%string sched Eleg) as [_ [Hlnc [Hfp8 _]]].
  destruct Hflag as [H1 | H2]; [specialize (Hlnc H1) | specialize (Hfp8 H2)]; discriminate.
Qed.

Local Lemma verify_and_alloc_candidate_spec :
  forall arch pol tp disc tp' pl disc',
    verify_and_alloc_candidate arch pol tp disc = Some (tp', pl, disc') ->
    tp' = tp /\
    disc' = disc /\
    tile_program_policy_okb pol tp = true /\
    tile_stmts_hbm_writes_inb (tp_written_hbm_names tp) (tp_body tp) = true /\
    discarded_disjoint_from_argsb tp disc = true /\
    allocate_tile_program arch tp = Some pl /\
    nat_nodupb (tp_arg_bufs tp) = true /\
    nat_nodupb (map thd_buf_id (tp_hbm_decls tp)) = true.
Proof.
  intros arch pol tp disc tp' pl disc' H.
  unfold verify_and_alloc_candidate in H.
  destruct (discarded_disjoint_from_argsb tp disc &&
            (nat_nodupb (tp_arg_bufs tp) &&
             nat_nodupb (map thd_buf_id (tp_hbm_decls tp))) &&
            (tile_program_policy_okb pol tp &&
             tile_stmts_hbm_writes_inb (tp_written_hbm_names tp) (tp_body tp))) eqn:Eok;
    [|discriminate].
  apply Bool.andb_true_iff in Eok as [Eleft Eright].
  apply Bool.andb_true_iff in Eleft as [Hdisj Hnd].
  apply Bool.andb_true_iff in Hnd as [Hnd_args Hnd_decls].
  apply Bool.andb_true_iff in Eright as [Hpol Hwr].
  destruct (allocate_tile_program arch tp) as [pl0|] eqn:Eal; [|discriminate].
  injection H as <- <- <-.
  repeat split; assumption.
Qed.

Theorem compile_verified_tile_slice_ir_nodup_bufs :
  forall arch pol sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    NoDup (tp_arg_bufs tp) /\
    NoDup (map thd_buf_id (tp_hbm_decls tp)).
Proof.
  intros arch pol sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct pol.
  - destruct sr; [|discriminate].
    destruct (nth_error (pp_stages prog) s0); [|discriminate].
    destruct (find_decoded_function funcs _); [|discriminate].
    destruct (lower_exact_fn_to_tile arch _) as [[? ?]|]; [|discriminate].
    destruct (adapt_exact_tile_program arch sched sym _ _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    apply verify_and_alloc_candidate_spec in H as [-> [_ [_ [_ [_ [_ [Ha Hd]]]]]]].
    split; apply nat_nodupb_sound; assumption.
  - destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
    destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
    destruct (dead_intermediates_okb _ live); [|discriminate].
    destruct (lower_bound_slice_to_tile arch _ sched sym stages _); [|discriminate].
    destruct (forallb _ _); [|discriminate].
    destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    + injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [-> [_ [_ [_ [_ [_ [Ha Hd]]]]]]].
      split; apply nat_nodupb_sound; assumption.
    + apply verify_and_alloc_candidate_spec in H as [-> [_ [_ [_ [_ [_ [Ha Hd]]]]]]].
      split; apply nat_nodupb_sound; assumption.
Qed.

Theorem compile_verified_tile_slice_ir_rejects_discarded_arg :
  forall arch pol sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    (forall b, In b (tp_arg_bufs tp) -> ~ In b disc) /\
    (forall d, In d (tp_hbm_decls tp) -> ~ In (thd_buf_id d) disc).
Proof.
  intros arch pol sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct pol.
  - destruct sr; [|discriminate].
    destruct (nth_error (pp_stages prog) s0); [|discriminate].
    destruct (find_decoded_function funcs _); [|discriminate].
    destruct (lower_exact_fn_to_tile arch _) as [[? ?]|]; [|discriminate].
    destruct (adapt_exact_tile_program arch sched sym _ _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    apply verify_and_alloc_candidate_spec in H as [-> [-> [_ [_ [Hdisj _]]]]].
    exact (discarded_disjoint_from_argsb_sound _ _ Hdisj).
  - destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
    destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
    destruct (dead_intermediates_okb _ live); [|discriminate].
    destruct (lower_bound_slice_to_tile arch _ sched sym stages _); [|discriminate].
    destruct (forallb _ _); [|discriminate].
    destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    + injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [-> [-> [_ [_ [Hdisj _]]]]].
      exact (discarded_disjoint_from_argsb_sound _ _ Hdisj).
    + apply verify_and_alloc_candidate_spec in H as [-> [-> [_ [_ [Hdisj _]]]]].
      exact (discarded_disjoint_from_argsb_sound _ _ Hdisj).
Qed.

Theorem compile_verified_tile_slice_ir_rejects_live_intermediate :
  forall arch pol sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    forall b, In b disc -> ~ In b live.
Proof.
  intros arch pol sched sym prog funcs slice_ids live tp pl disc H b Hin.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct pol.
  - destruct sr; [|discriminate].
    destruct (nth_error (pp_stages prog) s0); [|discriminate].
    destruct (find_decoded_function funcs _); [|discriminate].
    destruct (lower_exact_fn_to_tile arch _ ) as [[? ?]|]; [|discriminate].
    destruct (adapt_exact_tile_program arch sched sym _ _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    apply verify_and_alloc_candidate_spec in H as [_ [Hdisc _]].
    subst disc; inversion Hin.
  - destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
    destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
    destruct (dead_intermediates_okb (compute_slice_discarded_bufs stages) live) eqn:Edead;
      [|discriminate].
    destruct (lower_bound_slice_to_tile arch _ sched sym stages _); [|discriminate].
    destruct (forallb _ _); [|discriminate].
    destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    + injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [_ [Hdisc _]].
      rewrite Hdisc in Hin. exact (dead_intermediates_okb_sound _ _ Edead b Hin).
    + apply verify_and_alloc_candidate_spec in H as [_ [Hdisc _]].
      rewrite Hdisc in Hin. exact (dead_intermediates_okb_sound _ _ Edead b Hin).
Qed.

Theorem compile_verified_tile_slice_ir_policy_ok :
  forall arch pol sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    tile_program_policy_okb pol tp = true.
Proof.
  intros arch pol sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct pol.
  - destruct sr; [|discriminate].
    destruct (nth_error (pp_stages prog) s0); [|discriminate].
    destruct (find_decoded_function funcs _); [|discriminate].
    destruct (lower_exact_fn_to_tile arch _) as [[? ?]|]; [|discriminate].
    destruct (adapt_exact_tile_program arch sched sym _ _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    apply verify_and_alloc_candidate_spec in H as [-> [_ [Hpol _]]]; exact Hpol.
  - destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
    destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
    destruct (dead_intermediates_okb _ live); [|discriminate].
    destruct (lower_bound_slice_to_tile arch _ sched sym stages _); [|discriminate].
    destruct (forallb _ _); [|discriminate].
    destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    + injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [-> [_ [Hpol _]]]; exact Hpol.
    + apply verify_and_alloc_candidate_spec in H as [-> [_ [Hpol _]]]; exact Hpol.
Qed.

Theorem compile_verified_tile_slice_ir_alloc_sound :
  forall arch pol sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch pol sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    tile_program_alloc_sound_prop arch tp pl.
Proof.
  intros arch pol sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch); [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct pol.
  - destruct sr; [|discriminate].
    destruct (nth_error (pp_stages prog) s0); [|discriminate].
    destruct (find_decoded_function funcs _); [|discriminate].
    destruct (lower_exact_fn_to_tile arch _) as [[? ?]|]; [|discriminate].
    destruct (adapt_exact_tile_program arch sched sym _ _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    apply verify_and_alloc_candidate_spec in H as [-> [_ [_ [_ [_ [Hal _]]]]]].
    exact (allocate_tile_program_sound arch _ pl Hal).
  - destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
    destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
    destruct (dead_intermediates_okb _ live); [|discriminate].
    destruct (lower_bound_slice_to_tile arch _ sched sym stages _); [|discriminate].
    destruct (forallb _ _); [|discriminate].
    destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
    destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
    destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    + injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [-> [_ [_ [_ [_ [Hal _]]]]]].
      exact (allocate_tile_program_sound arch _ pl Hal).
    + apply verify_and_alloc_candidate_spec in H as [-> [_ [_ [_ [_ [Hal _]]]]]].
      exact (allocate_tile_program_sound arch _ pl Hal).
Qed.

(** *** 7c. Exact-Mode Bit-for-Bit Refinement Theorem *)

Local Lemma hbm_mem_state_rel_adapt_exact :
  forall iw cfg ctx renv mem hbm is_trn read_nms decls bufs,
    hbm_mem_state_rel iw cfg ctx renv mem hbm (map (adapt_exact_hbm_decl is_trn read_nms) decls) bufs <->
    hbm_mem_state_rel iw cfg ctx renv mem hbm decls bufs.
Proof.
  intros iw cfg ctx renv mem hbm is_trn read_nms decls bufs.
  assert (Hnames : map thd_name (map (adapt_exact_hbm_decl is_trn read_nms) decls) = map thd_name decls).
  { induction decls as [|d r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. }
  assert (Hcorr_fwd : forall ds bs,
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) (map (adapt_exact_hbm_decl is_trn read_nms) ds) bs ->
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) ds bs).
  { induction ds as [|d r IH]; intros [|b br] H; cbn in H; inversion H as [|? ? ? ? Hhd Htl]; subst.
    - constructor.
    - constructor; [exact Hhd | exact (IH br Htl)]. }
  assert (Hcorr_bwd : forall ds bs,
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) ds bs ->
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) (map (adapt_exact_hbm_decl is_trn read_nms) ds) bs).
  { induction ds as [|d r IH]; intros [|b br] H; inversion H as [|? ? ? ? Hhd Htl]; subst; cbn.
    - constructor.
    - constructor; [exact Hhd | exact (IH br Htl)]. }
  split; intro Hr; constructor;
    try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hr);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hr).
  - exact (Hcorr_fwd decls bufs (hmsr_corresponds _ _ _ _ _ _ _ _ Hr)).
  - rewrite <- Hnames; exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hr).
  - exact (Hcorr_bwd decls bufs (hmsr_corresponds _ _ _ _ _ _ _ _ Hr)).
  - rewrite Hnames; exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hr).
Qed.

Local Lemma lookup_scalars_ext : forall env1 env2 ops,
  (forall x, In x ops -> env1 x = env2 x) ->
  lookup_scalars env1 ops = lookup_scalars env2 ops.
Proof.
  intros env1 env2 ops; induction ops as [|o r IH]; intro H; cbn; [reflexivity|].
  unfold lookup_scalar, lookup_binding. rewrite (H o (or_introl eq_refl)).
  destruct (env2 o) as [[| | |]|]; try reflexivity.
  rewrite (IH (fun x Hx => H x (or_intror Hx))). reflexivity.
Qed.

Local Lemma lookup_bindings_ext : forall env1 env2 ops,
  (forall x, env1 x = env2 x) ->
  lookup_bindings env1 ops = lookup_bindings env2 ops.
Proof.
  intros env1 env2 ops H; induction ops as [|o r IH]; cbn; [reflexivity|].
  unfold lookup_binding; rewrite H; destruct (env2 o); [rewrite IH |]; reflexivity.
Qed.

Local Lemma bind_fresh_ext : forall env1 env2 id v,
  (forall x, env1 x = env2 x) ->
  match bind_fresh env1 id v, bind_fresh env2 id v with
  | Returned e1, Returned e2 => forall x, e1 x = e2 x
  | o1, o2 => o1 = o2
  end.
Proof.
  intros env1 env2 id v H; unfold bind_fresh; rewrite H; destruct (env2 id); [reflexivity|].
  intro x; cbn; destruct (Nat.eqb x id); [reflexivity | exact (H x)].
Qed.

Local Lemma bind_runtime_values_ext : forall ids vals env1 env2,
  (forall x, env1 x = env2 x) ->
  match bind_runtime_values env1 ids vals, bind_runtime_values env2 ids vals with
  | Returned e1, Returned e2 => forall x, e1 x = e2 x
  | o1, o2 => o1 = o2
  end.
Proof.
  induction ids as [|id r IH]; intros [|v vr] env1 env2 H; cbn; try reflexivity; [exact H|].
  pose proof (bind_fresh_ext env1 env2 id v H) as H1.
  destruct (bind_fresh env1 id v) as [e1| | | |], (bind_fresh env2 id v) as [e2| | | |];
    cbn; try congruence; [exact (IH vr e1 e2 H1)].
Qed.

Local Lemma run_typed_for_ext_ret : forall {A : Type} (check : list A -> bool) fuel iw b1 b2 iv hi st vals mem r,
  run_typed_for fuel iw check b1 iv hi st vals mem = Returned r ->
  (forall i vs m o, b1 i vs m = Returned o -> b2 i vs m = Returned o) ->
  run_typed_for fuel iw check b2 iv hi st vals mem = Returned r.
Proof.
  intros A check fuel iw b1 b2; induction fuel as [|f IH]; intros iv hi st vals mem r H Himp;
    cbn [run_typed_for] in H |- *; destruct (iv <? hi); [discriminate | exact H | | exact H].
  destruct (signed_index_rangeb iw (iv + st)); [|discriminate].
  destruct (b1 iv vals mem) as [o1| | | |] eqn:Eb1; cbn in H; try discriminate.
  rewrite (Himp _ _ _ _ Eb1). cbn.
  destruct o1 as [nv nm]; destruct (check nv); cbn in H |- *; [|discriminate].
  exact (IH _ _ _ _ _ _ H Himp).
Qed.

Local Lemma run_typed_for_step_mono : forall {A : Type} (check : list A -> bool) fuel iw b1 b2 iv hi st vals mem r,
  run_typed_for fuel iw check b1 iv hi st vals mem = Returned r ->
  (forall i vs m o, b1 i vs m = Returned o -> b2 i vs m = Returned o) ->
  run_typed_for (S fuel) iw check b2 iv hi st vals mem = Returned r.
Proof.
  intros A check fuel iw b1 b2; induction fuel as [|f IH]; intros iv hi st vals mem r H Himp;
    cbn [run_typed_for] in H |- *; destruct (iv <? hi); [discriminate | exact H | | exact H].
  destruct (signed_index_rangeb iw (iv + st)); [|discriminate].
  destruct (b1 iv vals mem) as [o1| | | |] eqn:Eb1; cbn in H; try discriminate.
  rewrite (Himp _ _ _ _ Eb1). cbn.
  destruct o1 as [nv nm]; destruct (check nv); cbn in H |- *; [|discriminate].
  exact (IH _ _ _ _ _ _ H Himp).
Qed.

Local Lemma eval_region_in_context_env_ext : forall fuel iw cfg ctx exp tys r env1 env2 mem o,
  (forall x, env1 x = env2 x) ->
  eval_region_in_context fuel iw cfg ctx exp tys r env1 mem = Returned o ->
  eval_region_in_context fuel iw cfg ctx exp tys r env2 mem = Returned o.
Proof.
  induction fuel as [|f IH]; intros iw cfg ctx exp tys r env1 env2 mem o Hext H;
    cbn [eval_region_in_context] in H |- *;
    destruct (check_execution_context iw ctx) as [[]| | | |] eqn:Ec; cbn in H |- *; try discriminate.
  destruct r as [k ids | instr next].
  - destruct (exit_eqb k exp); [|discriminate].
    rewrite <- (lookup_bindings_ext env1 env2 ids Hext). exact H.
  - assert (Hinst : match eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) instr env1 mem with
                    | Returned (l1, m1) =>
                        exists l2, eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) instr env2 mem = Returned (l2, m1) /\
                        forall x, l1 x = l2 x
                    | _ => True
                    end).
    { unfold eval_instruction_in_context; rewrite Ec; cbn [bind_execution].
      destruct instr; try exact I.
      - (* ScalarInstruction *)
        rewrite (lookup_scalars_ext env1 env2 operands (fun x _ => Hext x)).
        destruct (lookup_scalars env2 operands) as [args| | | |]; cbn; try exact I.
        destruct (eval_scalar iw operation args) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result (ScalarBinding v) Hext) as Hb.
        destruct (bind_fresh env1 result (ScalarBinding v)) as [l1| | | |],
                 (bind_fresh env2 result (ScalarBinding v)) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* LoadInstruction *)
        assert (Hrv : lookup_runtime_view env1 view = lookup_runtime_view env2 view)
          by (unfold lookup_runtime_view; rewrite Hext; reflexivity).
        rewrite Hrv, (lookup_scalars_ext env1 env2 indices (fun x _ => Hext x)).
        destruct (lookup_runtime_view env2 view) as [d| | | |]; cbn; try exact I.
        destruct (lookup_scalars env2 indices) as [args| | | |]; cbn; try exact I.
        destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem d args) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result v Hext) as Hb.
        destruct (bind_fresh env1 result v) as [l1| | | |],
                 (bind_fresh env2 result v) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* StoreInstruction *)
        assert (Hrv : lookup_runtime_view env1 view = lookup_runtime_view env2 view)
          by (unfold lookup_runtime_view; rewrite Hext; reflexivity).
        assert (Hlb : lookup_binding env1 value = lookup_binding env2 value)
          by (unfold lookup_binding; rewrite Hext; reflexivity).
        rewrite Hrv, Hlb, (lookup_scalars_ext env1 env2 indices (fun x _ => Hext x)).
        destruct (lookup_runtime_view env2 view) as [d| | | |]; cbn; try exact I.
        destruct (lookup_binding env2 value) as [v| | | |]; cbn; try exact I.
        destruct (lookup_scalars env2 indices) as [args| | | |]; cbn; try exact I.
        destruct (eval_runtime_memref_store iw cfg (execution_access_context ctx) mem d args v) as [m1| | | |]; cbn; try exact I.
        exists env2; split; [reflexivity | exact Hext].
      - (* DimInstruction *)
        assert (Hrv : lookup_runtime_view env1 view = lookup_runtime_view env2 view)
          by (unfold lookup_runtime_view; rewrite Hext; reflexivity).
        assert (Hls : lookup_scalar env1 dimension = lookup_scalar env2 dimension)
          by (unfold lookup_scalar, lookup_binding; rewrite Hext; reflexivity).
        rewrite Hrv, Hls.
        destruct (lookup_runtime_view env2 view) as [d| | | |]; cbn; try exact I.
        destruct (lookup_scalar env2 dimension) as [dim| | | |]; cbn; try exact I.
        destruct (eval_runtime_memref_dim iw d dim) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result (ScalarBinding v) Hext) as Hb.
        destruct (bind_fresh env1 result (ScalarBinding v)) as [l1| | | |],
                 (bind_fresh env2 result (ScalarBinding v)) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* CastInstruction *)
        assert (Hc : eval_runtime_view_cast iw env1 source ty = eval_runtime_view_cast iw env2 source ty)
          by (unfold eval_runtime_view_cast, lookup_runtime_view, lookup_binding; rewrite Hext; reflexivity).
        unfold bind_binding_result; rewrite Hc.
        destruct (eval_runtime_view_cast iw env2 source ty) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result v Hext) as Hb.
        destruct (bind_fresh env1 result v) as [l1| | | |],
                 (bind_fresh env2 result v) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* SubViewInstruction *)
        assert (Hres : forall xs, resolve_index_operands iw env1 xs = resolve_index_operands iw env2 xs).
        { induction xs as [|[|k] r IHr]; cbn; [reflexivity | rewrite IHr; reflexivity|].
          unfold lookup_scalar, lookup_binding; rewrite Hext; destruct (env2 k); [|reflexivity].
          destruct r0; [rewrite IHr | | |]; reflexivity. }
        assert (Hsv : eval_runtime_view_subview iw env1 source offsets sizes steps ty =
                      eval_runtime_view_subview iw env2 source offsets sizes steps ty)
          by (unfold eval_runtime_view_subview, lookup_runtime_view, lookup_binding;
              rewrite Hext, !Hres; reflexivity).
        unfold bind_binding_result; rewrite Hsv.
        destruct (eval_runtime_view_subview iw env2 source offsets sizes steps ty) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result v Hext) as Hb.
        destruct (bind_fresh env1 result v) as [l1| | | |],
                 (bind_fresh env2 result v) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* GpuIdentityInstruction *)
        destruct ctx as [ac | l c]; [exact I|].
        rewrite (lookup_scalars_ext env1 env2 operands (fun x _ => Hext x)).
        destruct (lookup_scalars env2 operands) as [args| | | |]; cbn; try exact I.
        destruct (eval_gpu_identity iw l c operation args) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result (ScalarBinding v) Hext) as Hb.
        destruct (bind_fresh env1 result (ScalarBinding v)) as [l1| | | |],
                 (bind_fresh env2 result (ScalarBinding v)) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* IfInstruction *)
        unfold lookup_scalar, lookup_binding; rewrite Hext.
        destruct (env2 condition) as [c0|]; cbn; try exact I; destruct c0 as [s| | |]; cbn; try exact I.
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if.
        destruct (scalar_arguments_check iw [Integer W1] [s]); cbn; try exact I.
        destruct s; cbn; try exact I.
        destruct (Z.eqb bits 0).
        + destruct (eval_region_in_context f iw cfg ctx YieldExit types no env1 mem) as [o1| | | |] eqn:En; cbn; try exact I.
          rewrite (IH _ _ _ _ _ _ _ _ _ _ Hext En); cbn.
          destruct o1 as [vs1 m1]; destruct (runtime_arguments_check iw types vs1); cbn; try exact I.
          pose proof (bind_runtime_values_ext results vs1 env1 env2 Hext) as Hb.
          destruct (bind_runtime_values env1 results vs1) as [l1| | | |],
                   (bind_runtime_values env2 results vs1) as [l2| | | |]; cbn; try exact I; try discriminate.
          exists l2; split; [reflexivity | exact Hb].
        + destruct (eval_region_in_context f iw cfg ctx YieldExit types yes env1 mem) as [o1| | | |] eqn:Ey; cbn; try exact I.
          rewrite (IH _ _ _ _ _ _ _ _ _ _ Hext Ey); cbn.
          destruct o1 as [vs1 m1]; destruct (runtime_arguments_check iw types vs1); cbn; try exact I.
          pose proof (bind_runtime_values_ext results vs1 env1 env2 Hext) as Hb.
          destruct (bind_runtime_values env1 results vs1) as [l1| | | |],
                   (bind_runtime_values env2 results vs1) as [l2| | | |]; cbn; try exact I; try discriminate.
          exists l2; split; [reflexivity | exact Hb].
      - (* ForInstruction *)
        unfold lookup_scalar, lookup_binding; rewrite !Hext, (lookup_bindings_ext env1 env2 initial Hext).
        destruct (env2 lower) as [lo0|]; cbn; try exact I; destruct lo0 as [s| | |]; cbn; try exact I.
        destruct (env2 upper) as [hi0|]; cbn; try exact I; destruct hi0 as [s0| | |]; cbn; try exact I.
        destruct (env2 step) as [st0|]; cbn; try exact I; destruct st0 as [s1| | |]; cbn; try exact I.
        destruct (lookup_bindings env2 initial) as [vals| | | |]; cbn; try exact I.
        destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|exact I].
        unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
        destruct (scalar_arguments_check iw [Index; Index; Index] [s; s0; s1] && runtime_arguments_check iw types vals); [|exact I].
        destruct s, s0, s1; try exact I.
        destruct (0 <? signed_bits iw Index bits1); [|exact I].
        destruct (run_typed_for f iw (runtime_arguments_check iw types) _ _ _ _ vals mem) as [[vs1 m1]| | | |] eqn:Efor; cbn; try exact I.
        assert (Hfor2 : run_typed_for f iw (runtime_arguments_check iw types)
                          (fun iv carried m =>
                             bind_execution (bind_runtime_values env2 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
                               (fun local => eval_region_in_context f iw cfg ctx YieldExit types body local m))
                          (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals mem =
                        Returned (vs1, m1)).
        { eapply run_typed_for_ext_ret; [exact Efor|].
          intros iv carried m ob Hb1. cbn beta in Hb1.
          pose proof (bind_fresh_ext env1 env2 induction (ScalarBinding (make_bits iw Index iv)) Hext) as Hbf.
          cbn [bind_runtime_values].
          destruct (bind_fresh env1 induction (ScalarBinding (make_bits iw Index iv))) as [m1'| | | |],
                   (bind_fresh env2 induction (ScalarBinding (make_bits iw Index iv))) as [m2'| | | |];
            cbn in Hbf, Hb1 |- *; try discriminate.
          pose proof (bind_runtime_values_ext arguments carried m1' m2' Hbf) as Hbr.
          destruct (bind_runtime_values m1' arguments carried) as [l1| | | |],
                   (bind_runtime_values m2' arguments carried) as [l2| | | |];
            cbn in Hbr, Hb1 |- *; try discriminate.
          exact (IH _ _ _ _ _ _ _ _ _ _ Hbr Hb1). }
        cbn [bind_runtime_values] in Hfor2; rewrite Hfor2; cbn.
        pose proof (bind_runtime_values_ext results vs1 env1 env2 Hext) as Hb.
        destruct (bind_runtime_values env1 results vs1) as [l1| | | |],
                 (bind_runtime_values env2 results vs1) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb].
      - (* FloatingInstruction *)
        rewrite (lookup_bindings_ext env1 env2 operands Hext).
        destruct (lookup_bindings env2 operands) as [args| | | |]; cbn; try exact I.
        destruct (eval_floating_in _ _ _ args) as [v| | | |]; cbn; try exact I.
        pose proof (bind_fresh_ext env1 env2 result v Hext) as Hb.
        destruct (bind_fresh env1 result v) as [l1| | | |],
                 (bind_fresh env2 result v) as [l2| | | |]; cbn; try exact I; try discriminate.
        exists l2; split; [reflexivity | exact Hb]. }
    destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) instr env1 mem)
      as [[l1 m1]| | | |]; cbn in H; try discriminate.
    destruct Hinst as [l2 [Hi2 Hext2]]. rewrite Hi2; cbn.
    exact (IH _ _ _ _ _ _ _ _ _ _ Hext2 H).
Qed.

Local Lemma sink_single_scalar_into_for_sound :
  forall fuel iw cfg ctx body env mem mem1,
    eval_region_in_context fuel iw cfg ctx YieldExit [] body env mem = Returned ([], mem1) ->
    eval_region_in_context fuel iw cfg ctx YieldExit [] (sink_single_scalar_into_for body) env mem = Returned ([], mem1).
Proof.
  intros fuel iw cfg ctx body env mem mem1 H.
  destruct body as [|i1 r1]; [exact H|].
  destruct i1; try exact H.
  destruct r1 as [|i2 r2]; try exact H.
  destruct i2; try exact H.
  destruct arguments, initial, results, types; try exact H.
  destruct r2 as [k2 ids2|]; try exact H.
  destruct k2, ids2; try exact H.
  cbn [sink_single_scalar_into_for].
  destruct (negb (Nat.eqb result lower) && negb (Nat.eqb result upper) &&
            negb (Nat.eqb result step) && negb (Nat.eqb result induction) &&
            negb (nat_inb induction operands)) eqn:Hok; [|exact H].
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[[Hlo Hhi] Hst] Hiv] Hnin].
  apply Bool.negb_true_iff in Hlo, Hhi, Hst, Hiv, Hnin.
  apply Nat.eqb_neq in Hlo, Hhi, Hst, Hiv.
  destruct fuel as [|[|f]]; cbn [eval_region_in_context] in H |- *;
    destruct (check_execution_context iw ctx) as [[]| | | |] eqn:Ec; cbn [bind_execution] in H |- *; try discriminate.
  - unfold eval_instruction_in_context in H; rewrite Ec in H; cbn [bind_execution] in H.
    destruct (lookup_scalars env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
  - unfold eval_instruction_in_context in H; rewrite Ec in H; cbn [bind_execution] in H.
    destruct (lookup_scalars env operands) as [args| | | |] eqn:Eargs; cbn [bind_execution] in H; try discriminate.
    destruct (eval_scalar iw operation args) as [v| | | |] eqn:Ev; cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [env1| | | |] eqn:Eb1; cbn [bind_execution] in H; try discriminate.
    cbn [eval_region_in_context] in H; try rewrite Ec in H; cbn [bind_execution] in H; try discriminate.
    unfold eval_instruction_in_context in H |- *; try rewrite Ec in H; try rewrite Ec; cbn [bind_execution] in H |- *.
  assert (Hlu : forall x, x <> result -> env1 x = env x)
    by (intros x Hx; eapply bind_fresh_frame; [exact Eb1 | exact Hx]).
  unfold lookup_scalar, lookup_binding in H |- *.
  rewrite (Hlu lower ltac:(congruence)), (Hlu upper ltac:(congruence)), (Hlu step ltac:(congruence)) in H.
  destruct (env lower) as [lo0|]; cbn [bind_execution] in H |- *; try discriminate; destruct lo0 as [s| | |]; cbn [bind_execution] in H |- *; try discriminate.
  destruct (env upper) as [hi0|]; cbn [bind_execution] in H |- *; try discriminate; destruct hi0 as [s0| | |]; cbn [bind_execution] in H |- *; try discriminate.
  destruct (env step) as [st0|]; cbn [bind_execution] in H |- *; try discriminate; destruct st0 as [s1| | |]; cbn [bind_execution] in H |- *; try discriminate.
  cbn [lookup_bindings bind_execution bind_runtime_values runtime_arguments_check length Nat.eqb andb] in H |- *.
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in H |- *.
  destruct (scalar_arguments_check iw [Index; Index; Index] [s; s0; s1] && runtime_arguments_check iw [] []);
    cbn [bind_execution bind_runtime_values runtime_arguments_check] in H |- *; try discriminate.
  destruct s, s0, s1; try discriminate.
  destruct (0 <? signed_bits iw Index bits1); [|discriminate].
  match type of H with
  | bind_execution (bind_execution ?e _) _ = _ =>
      destruct e as [[vs1 m1]| | | |] eqn:Efor; cbn [bind_execution] in H; try discriminate
  end.
  destruct vs1; cbn [bind_execution] in H; [|discriminate].
  destruct f as [|f']; cbn [eval_region_in_context] in H; try rewrite Ec in H;
    cbn [bind_execution exit_eqb lookup_bindings] in H; [discriminate|].
  cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check] in H.
  injection H as ->.
  match goal with
  | |- bind_execution (bind_execution ?e _) _ = _ =>
      assert (Hfor2 : e = Returned ([], mem1))
  end.
  { eapply run_typed_for_step_mono; [exact Efor|].
    intros iv carried m ob Hb1. cbn beta in Hb1.
    destruct carried; [|destruct (bind_fresh env1 induction (ScalarBinding (make_bits iw Index iv))); cbn in Hb1; discriminate].
    destruct (bind_fresh env1 induction (ScalarBinding (make_bits iw Index iv))) as [l1| | | |] eqn:El1;
      cbn [bind_execution] in Hb1; try discriminate.
    unfold bind_fresh in Eb1, El1.
    destruct (env result) eqn:Eres; [discriminate|].
    injection Eb1 as <-.
    cbn in El1; rewrite (proj2 (Nat.eqb_neq induction result) (Nat.neq_sym _ _ Hiv)) in El1.
    destruct (env induction) eqn:Eind; [discriminate|].
    injection El1 as <-.
    unfold bind_fresh; rewrite Eind; cbn [bind_execution].
    assert (Hargs2 : lookup_scalars (fun k => if Nat.eqb k induction then Some (ScalarBinding (make_bits iw Index iv)) else env k) operands = Returned args).
    { rewrite <- Eargs; apply lookup_scalars_ext; intros x Hx.
      destruct (Nat.eqb_spec x induction) as [<-|Hne]; [|reflexivity].
      exfalso; assert (Ht : nat_inb x operands = true)
        by (unfold nat_inb; apply existsb_exists; exists x; split; [exact Hx | apply Nat.eqb_refl]);
      congruence. }
    rewrite Hargs2; cbn [bind_execution]; rewrite Ev; cbn [bind_execution].
    unfold bind_fresh; rewrite (proj2 (Nat.eqb_neq _ _) Hiv), Eres; cbn [bind_execution].
    eapply eval_region_in_context_env_ext; [|exact Hb1].
    intro k; destruct (Nat.eqb k result) eqn:E1, (Nat.eqb k induction) eqn:E2;
      cbn; rewrite ?E1, ?E2; try reflexivity; apply Nat.eqb_eq in E1, E2; congruence. }
  rewrite Hfor2.
  cbn [bind_execution eval_region_in_context exit_eqb lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check].
  try rewrite Ec; cbn; reflexivity.
Qed.

Local Lemma sink_2d_scalar_prelude_region_sound :
  forall fuel iw cfg ctx exp tys r env mem o,
    eval_region_in_context fuel iw cfg ctx exp tys r env mem = Returned o ->
    eval_region_in_context fuel iw cfg ctx exp tys (sink_2d_scalar_prelude_region r) env mem = Returned o.
Proof.
  induction fuel as [|f IH]; intros iw cfg ctx exp tys r env mem o H;
    cbn [eval_region_in_context] in H |- *;
    destruct (check_execution_context iw ctx) as [[]| | | |] eqn:Ec; cbn [bind_execution] in H |- *; try discriminate.
  destruct r as [k ids | instr next]; [exact H|].
  cbn [sink_2d_scalar_prelude_region].
  destruct instr; try (
    destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) _ env mem)
      as [[l1 m1]| | | |] eqn:Ei; cbn in H |- *; try discriminate;
    exact (IH _ _ _ _ _ _ _ _ _ H)).
  (* ForInstruction *)
  destruct arguments, initial, results, types;
    try (destruct (eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) _ env mem)
           as [[l1 m1]| | | |] eqn:Ei; cbn in H |- *; try discriminate;
         exact (IH _ _ _ _ _ _ _ _ _ H)).
  unfold eval_instruction_in_context in H |- *; try rewrite Ec in H; try rewrite Ec; cbn [bind_execution] in H |- *.
  destruct (lookup_scalar env lower) as [lo| | | |]; cbn [bind_execution] in H |- *; try discriminate.
  destruct (lookup_scalar env upper) as [hi| | | |]; cbn [bind_execution] in H |- *; try discriminate.
  destruct (lookup_scalar env step) as [st| | | |]; cbn [bind_execution] in H |- *; try discriminate.
  cbn [lookup_bindings bind_execution bind_runtime_values runtime_arguments_check length Nat.eqb andb] in H |- *.
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in H |- *.
  destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; st] && runtime_arguments_check iw [] []);
    cbn [bind_execution bind_runtime_values runtime_arguments_check] in H |- *; try discriminate.
  destruct lo, hi, st; try discriminate.
  destruct (0 <? signed_bits iw Index bits1); [|discriminate].
  match type of H with
  | bind_execution (bind_execution ?e _) _ = _ =>
      destruct e as [[vs1 m1]| | | |] eqn:Efor; cbn [bind_execution] in H; try discriminate
  end.
  match goal with
  | |- bind_execution (bind_execution ?e _) _ = _ =>
      assert (Hfor2 : e = Returned (vs1, m1))
  end.
  { eapply run_typed_for_ext_ret; [exact Efor|].
    intros iv carried m ob Hb1. cbn beta in Hb1.
    destruct (bind_fresh env induction (ScalarBinding (make_bits iw Index iv))) as [local| | | |];
      cbn [bind_execution] in Hb1 |- *; try discriminate.
    destruct carried; cbn [bind_execution] in Hb1 |- *; [|discriminate].
    destruct ob as [[|? ?] m2].
    - exact (sink_single_scalar_into_for_sound f iw cfg ctx body local m m2 Hb1).
    - exfalso.
      clear -Hb1.
      assert (Hnil : forall f0 r0 e0 m0 vs0 m1,
        eval_region_in_context f0 iw cfg ctx YieldExit [] r0 e0 m0 = Returned (vs0, m1) -> vs0 = []).
      { induction f0 as [|f1 IH1]; intros r0 e0 m0 vs0 m1 H0;
          cbn [eval_region_in_context] in H0; destruct (check_execution_context iw ctx) as [[]| | | |];
          cbn in H0; try discriminate.
        destruct r0 as [k ids | ir nr].
        - destruct (exit_eqb k YieldExit); [|discriminate].
          destruct (lookup_bindings e0 ids) as [vs| | | |]; cbn in H0; try discriminate.
          destruct vs; cbn in H0; [injection H0 as <- _; reflexivity | discriminate].
        - destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[l1 m2']| | | |]; cbn in H0; try discriminate.
          exact (IH1 _ _ _ _ _ H0). }
      specialize (Hnil _ _ _ _ _ _ Hb1); discriminate. }
  rewrite Hfor2; cbn [bind_execution].
  destruct vs1; cbn [bind_execution] in H |- *; [|discriminate].
  exact (IH _ _ _ _ _ _ _ _ _ H).
Qed.

Theorem compile_verified_tile_slice_ir_exact_refines :
  forall arch sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch TilePolicyExact sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    disc = [] /\
    tile_program_policy_okb TilePolicyExact tp = true /\
    tile_program_alloc_sound_prop arch tp pl /\
    exists sid call fn,
      slice_ids = [sid] /\
      nth_error (pp_stages prog) sid = Some call /\
      find_decoded_function funcs (psc_symbol call) = Some fn /\
      forall iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1,
        params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
        eval_region_in_context fuel iw cfg ctx ReturnExit []
          (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], mem1) ->
        eval_tile_stmts tile_hw_exact_ieee tst0 (tp_body tp) tst1 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)).
Proof.
  intros arch sched sym prog funcs slice_ids live tp pl disc H.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  destruct (pipeline_program_wfb prog); [|discriminate].
  destruct (tile_target_caps_of_arch arch) as [caps|]; [|discriminate].
  destruct slice_ids as [|sid sr]; [discriminate|].
  destruct sr; [|discriminate].
  destruct (nth_error (pp_stages prog) sid) as [call|] eqn:Ecall; [|discriminate].
  destruct (find_decoded_function funcs (psc_symbol call)) as [fn|] eqn:Efn; [|discriminate].
  destruct (lower_exact_fn_to_tile arch fn) as [[tp0 sinked]|] eqn:Elow; [|discriminate].
  destruct (adapt_exact_tile_program arch sched sym call tp0) as [tp_ad|] eqn:Ead; [|discriminate].
  destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
  apply verify_and_alloc_candidate_spec in H as [Htp [Hdisc [Hpol [_ [_ [Hal _]]]]]].
  subst tp disc.
  split; [reflexivity|].
  split; [exact Hpol|].
  split; [exact (allocate_tile_program_sound arch _ pl Hal)|].
  exists sid, call, fn.
  split; [reflexivity | split; [exact Ecall | split; [exact Efn |]]].
  intros iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hpwt Hrel0 Hsrc Hev.
  destruct (adapt_exact_tile_program_spec arch sched sym call tp0 tp_ad Ead)
    as [Hbody_ad [Hdecls_ad _]].
  destruct (run_tile_target_passes_sound sched TilePolicyExact tp_ad
              tile_hw_exact_ieee tst0 tst1
              tile_target_pass_hw_laws_exact_ieee Hev)
    as [tst_orig [Hev_orig Hhbm_eq]].
  rewrite Hbody_ad in Hev_orig.
  destruct (run_tile_target_passes_metadata sched TilePolicyExact tp_ad) as [_ [_ [Hdecls _]]].
  rewrite Hdecls, Hdecls_ad in Hrel0 |- *.
  apply (proj1 (hbm_mem_state_rel_adapt_exact _ _ _ _ _ _ _ _ _ _)) in Hrel0.
  unfold lower_exact_fn_to_tile in Elow.
  destruct (lower_normalized_to_tile arch TilePolicyExact fn) as [tp_d|] eqn:Ed.
  - injection Elow as <- _.
    pose proof (lower_normalized_to_tile_exact_refines arch fn tp_d iw cfg ctx fuel
                  renv0 mem0 mem1 tst0 tst_orig Ed Hpwt Hrel0 Hsrc Hev_orig) as Hrel1.
    apply (proj2 (hbm_mem_state_rel_adapt_exact _ _ _ _ _ _ _ _ _ _)).
    eapply hbm_mem_state_rel_tile_frame; [|exact Hrel1].
    intros nm r c; symmetry; exact (Hhbm_eq nm r c).
  - destruct (lower_normalized_to_tile arch TilePolicyExact (sink_2d_scalar_prelude_fn fn)) as [tp_s|] eqn:Es;
      [|discriminate].
    injection Elow as <- _.
    pose proof (sink_2d_scalar_prelude_region_sound fuel iw cfg ctx ReturnExit []
                  (decoded_body (decoded_function_region fn)) renv0 mem0 ([], mem1) Hsrc) as Hsrc_s.
    pose proof (lower_normalized_to_tile_exact_refines arch (sink_2d_scalar_prelude_fn fn) tp_s
                  iw cfg ctx fuel renv0 mem0 mem1 tst0 tst_orig Es Hpwt Hrel0 Hsrc_s Hev_orig) as Hrel1.
    apply (proj2 (hbm_mem_state_rel_adapt_exact _ _ _ _ _ _ _ _ _ _)).
    eapply hbm_mem_state_rel_tile_frame; [|exact Hrel1].
    intros nm r c; symmetry; exact (Hhbm_eq nm r c).
Qed.

(** *** 7d. Bounded-Mode Operational HBM Framing & Structural/Schedule Soundness Theorem *)

Theorem compile_verified_tile_slice_ir_bounded_hbm_sound :
  forall arch sched sym prog funcs slice_ids live tp pl disc,
    compile_verified_tile_slice_ir arch TilePolicyBounded sched sym prog funcs slice_ids live =
      Some (tp, pl, disc) ->
    pipeline_program_wfb prog = true /\
    slice_ids <> [] /\
    tile_schedule_target_legalb arch sched = true /\
    (exists caps, tile_target_caps_of_arch arch = Some caps) /\
    (forall b, In b disc -> ~ In b live) /\
    tile_program_alloc_sound_prop arch tp pl /\
    (forall hw tst0 tst1,
       eval_tile_stmts hw tst0 (tp_body tp) tst1 ->
       forall nm, ~ In nm (tp_written_hbm_names tp) ->
         tes_hbm tst1 nm = tes_hbm tst0 nm) /\
    (tss_spmd_lnc2 sched = true ->
       arch = "nc_v3"%string /\
       forall m : Z, 0 <= m ->
         let '(s0, l0) := tile_trn2_lnc2_slice 0 m in
         let '(s1, l1) := tile_trn2_lnc2_slice 1 m in
         s0 = 0 /\ s1 = s0 + l0 /\ s1 + l1 = m /\
         forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)) /\
    (tss_fp8_double_row sched = true ->
       arch = "nc_v3"%string /\
       forall kp a_stat b_mov m n,
         (kp <= 256)%nat ->
         (trn2_double_row_lo_kp kp <= 128)%nat /\
         (trn2_double_row_hi_kp kp <= 128)%nat /\
         trn2_double_row_split_dot kp a_stat b_mov m n =
           trn_systolic_dot kp a_stat b_mov m n) /\
    (tss_pack_128 sched = true ->
       forall tile_f chunk p f,
         (p < 64)%nat -> (f < tile_f)%nat ->
         let '(P, f') := tile_pack_128_fwd chunk p f in
         (P < 128)%nat /\ (f' < tile_f)%nat /\
         tile_pack_128_inv P f' = (chunk, p, f)).
Proof.
  intros arch sched sym prog funcs slice_ids live tp pl disc H.
  pose proof (compile_verified_tile_slice_ir_rejects_live_intermediate
                arch TilePolicyBounded sched sym prog funcs slice_ids live tp pl disc H) as Hlive.
  pose proof (compile_verified_tile_slice_ir_alloc_sound
                arch TilePolicyBounded sched sym prog funcs slice_ids live tp pl disc H) as Hal.
  unfold compile_verified_tile_slice_ir in H.
  destruct (tile_schedule_target_legalb arch sched) eqn:Eleg; [|discriminate].
  destruct (pipeline_program_wfb prog) eqn:Ewf; [|discriminate].
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct slice_ids as [|s0 sr]; [discriminate|].
  destruct (bind_scf_pipeline_slice prog funcs (s0 :: sr)) as [stages|]; [|discriminate].
  destruct (nat_nodupb (flat_map bps_writes stages)); [|discriminate].
  destruct (dead_intermediates_okb _ live); [|discriminate].
  destruct (lower_bound_slice_to_tile arch caps sched sym stages _); [|discriminate].
  destruct (forallb _ _); [|discriminate].
  destruct (non_final_writes_disjoint_from_declsb stages _); [|discriminate].
  destruct (forallb (buf_is_direct_non_subviewb prog) _); [|discriminate].
  assert (Hwr : tile_stmts_hbm_writes_inb (tp_written_hbm_names tp) (tp_body tp) = true).
  { destruct (verify_and_alloc_candidate arch TilePolicyBounded _ _) as [[[tp1 pl1] d1]|] eqn:E1.
    - injection H as -> -> ->.
      apply verify_and_alloc_candidate_spec in E1 as [-> [_ [_ [Hw [_ _]]]]]; exact Hw.
    - apply verify_and_alloc_candidate_spec in H as [-> [_ [_ [Hw [_ _]]]]]; exact Hw. }
  destruct (tile_schedule_target_legalb_sound arch sched Eleg) as [_ [Hlnc [Hfp8 _]]].
  split; [reflexivity|].
  split; [discriminate|].
  split; [reflexivity|].
  split; [exists caps; reflexivity|].
  split; [exact Hlive|].
  split; [exact Hal|].
  split.
  - intros hw tst0 tst1 Hev nm Hnin.
    exact (tile_stmts_hbm_writes_subset hw (tp_written_hbm_names tp) tst0 (tp_body tp) tst1 Hwr Hev nm Hnin).
  - split.
    + intro H1; split; [exact (Hlnc H1)|].
      intros m Hm.
      pose proof (tile_trn2_lnc2_partition_sound m Hm) as Hpart.
      destruct (tile_trn2_lnc2_slice 0 m) as [sl0 ll0].
      destruct (tile_trn2_lnc2_slice 1 m) as [sl1 ll1].
      destruct Hpart as [_ [Hs0 [_ [Hs1 [_ [Hsum [Hdisj _]]]]]]].
      repeat split; assumption.
    + split.
      * intro H1; split; [exact (Hfp8 H1)|].
        intros kp a_stat b_mov m n Hkp.
        destruct (tile_fp8_double_row_split_sound kp a_stat b_mov m n Hkp) as [Hlo [Hhi [_ Hdot]]].
        repeat split; assumption.
      * intros _ tile_f chunk p f Hp Hf.
        exact (proj1 (pass_pack_partitions_128_bijection tile_f) chunk p f Hp Hf).
Qed.
