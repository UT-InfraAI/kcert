(** * The configuration of the [Tf32MmaGemm] composite and its layout parameters (KCert #1697)

    The record [tcc] the printer (emit/Tf32MmaCompositePrinter.v) fills from a covered plan, and the legacy kernel's
    derived tile parameters (emit/Tf32MmaGemmPrinter.v: [KSN], [CPR], [RSTEP], [BQ], [BKR], [BNP], the stage sizes)
    as functions of it. Definitions only. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat.
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedTypes FloatingConversions.
Local Open Scope nat_scope.

(** ** A scalar epilogue ([contraction.tf32_mma_gemm_epilogue], emit/Tf32MmaGemmEpiloguePrinter.v)
    The source's epilogue instructions, by the source's value numbers: strict Binary32 [addf], [subf], [mulf],
    [divf] ([TeBin], by its op name), [math.fma], [cmpf], [select], and loads of FP32 caller views. *)
Inductive te_op : Type :=
  | TeBin (dst : nat) (name : string) (a b : nat)
  | TeFma (dst a b c : nat)
  | TeCmp (dst : nat) (p : floating_predicate) (a b : nat)
  | TeSel (dst k a b : nat)
  | TeLoad (dst view pos : nat).
Record tc_epilogue : Type := mk_tc_epilogue {
  te_ops : list te_op;
  te_lits : list (nat * Z);                (* the root literals the epilogue reads: value number and Binary32 word *)
  te_dot : nat; te_row : nat; te_col : nat; (* the source's accumulator, row and column values *)
  te_outs : list nat;                      (* the source's output index values *)
  te_views : list (nat * (normalized_type * string)); (* the loaded views, their header types and type texts *)
  te_stored : nat }.                       (* the stored value *)

(** ** Optional GroupNorm moment partials epilogue ([contraction.tf32_mma_gemm_epilogue [grid, W]], #1343, #1701) *)
Record tc_partials : Type := mk_tc_partials {
  tp_width : nat;           (* group width W in {16, 32, 64} *)
  tp_p : nat;               (* partials memref SSA id *)
  tp_pty : normalized_type; (* memref<P x f32> *)
  tp_ptext : string }.      (* printed type text *)

(** ** The configuration *)
Record tcc : Type := mk_tcc {
  tc_a : nat; tc_b : nat; tc_c : nat; tc_rows : nat; tc_count : nat;
  tc_aty : normalized_type; tc_bty : normalized_type; tc_cty : normalized_type;
  tc_atext : string; tc_btext : string; tc_ctext : string;
  tc_n : nat; tc_p : nat; tc_cap : nat; tc_grid : nat; tc_group : nat;
  tc_rb : nat; tc_sbb : nat;               (* batch rows and B slice words; [tc_rb = 0]: unbatched *)
  tc_mask : nat;                           (* 0: none, 1: upper (keep [c >= r]), 2: lower (keep [c <= r]) *)
  tc_astatic : bool; tc_bstatic : bool; tc_cstatic : bool;
  tc_pa : nat; tc_pb : nat; tc_pc : nat;   (* the aligned base addresses of A, B, C (index), from the prelude *)
  tc_first : nat;                          (* the first fresh value number *)
  tc_bk : nat;                             (* K window: 16 or 32 positions *)
  tc_wn : nat;                             (* warp columns: 64 (128 x 128 tile) or 32 (128 x 64 tile) *)
  tc_bt : bool; tc_q : nat;                (* a transposed B ([n][k] rows of [tc_q] words) *)
  tc_ab : bool; tc_sab : nat;              (* batched A rows: batch [b]'s rows start [b * tc_sab] words on *)
  tc_shift : bool;                         (* batches tiled batch by batch ([gt_batch_shift]) *)
  tc_bm : nat; tc_nt : nat;                (* tile rows and threads: 128 and 128, or 64 and 64 (small-64x64w2) *)
  tc_local : bool;                         (* per-tile thread identities and roles (tile-setup, [tm_tile_local]) *)
  tc_wq : nat;                             (* warp columns of the tile: 2, or 4 (wide-128x256) *)
  tc_at : bool;                            (* a transposed A ([k][m], rows of [tc_p] words), staged [k][m] *)
  tc_bgroup : nat;                         (* batches per B slice: batch [b]'s B slice is slice [b / tc_bgroup] (1: GEMM) *)
  tc_cgap : nat;                           (* C words between batches beyond [tc_rb * tc_n] (0: GEMM) *)
  tc_epi : option tc_epilogue;             (* the scalar epilogue at the stores, if any *)
  tc_guard : bool;                         (* the guarded kernel (#1706 Wave 1): the machine guard folded over the
                                              staged words, the block vote, the stores or the exact fallback *)
  tc_part : option tc_partials;            (* optional GroupNorm moment partials after the epilogue stores *)
  tc_pred : bool }.                        (* predicated M/N tile (no backward shift; OOB loads zero-filled, OOB stores masked) *)

(** [c] with the scalar epilogue [e]. *)
Definition tc_set_epi (c : tcc) (e : tc_epilogue) : tcc :=
  mk_tcc (tc_a c) (tc_b c) (tc_c c) (tc_rows c) (tc_count c) (tc_aty c) (tc_bty c) (tc_cty c) (tc_atext c) (tc_btext c)
    (tc_ctext c) (tc_n c) (tc_p c) (tc_cap c) (tc_grid c) (tc_group c) (tc_rb c) (tc_sbb c) (tc_mask c) (tc_astatic c)
    (tc_bstatic c) (tc_cstatic c) (tc_pa c) (tc_pb c) (tc_pc c) (tc_first c) (tc_bk c) (tc_wn c) (tc_bt c) (tc_q c)
    (tc_ab c) (tc_sab c) (tc_shift c) (tc_bm c) (tc_nt c) (tc_local c) (tc_wq c) (tc_at c) (tc_bgroup c) (tc_cgap c) (Some e)
    (tc_guard c) (tc_part c) (tc_pred c).

(** [c] guarded (or not). *)
Definition tc_set_guard (c : tcc) (g : bool) : tcc :=
  mk_tcc (tc_a c) (tc_b c) (tc_c c) (tc_rows c) (tc_count c) (tc_aty c) (tc_bty c) (tc_cty c) (tc_atext c) (tc_btext c)
    (tc_ctext c) (tc_n c) (tc_p c) (tc_cap c) (tc_grid c) (tc_group c) (tc_rb c) (tc_sbb c) (tc_mask c) (tc_astatic c)
    (tc_bstatic c) (tc_cstatic c) (tc_pa c) (tc_pb c) (tc_pc c) (tc_first c) (tc_bk c) (tc_wn c) (tc_bt c) (tc_q c)
    (tc_ab c) (tc_sab c) (tc_shift c) (tc_bm c) (tc_nt c) (tc_local c) (tc_wq c) (tc_at c) (tc_bgroup c) (tc_cgap c) (tc_epi c) g (tc_part c) (tc_pred c).

(** [c] with the GroupNorm moment partials [p]. *)
Definition tc_set_part (c : tcc) (p : tc_partials) : tcc :=
  mk_tcc (tc_a c) (tc_b c) (tc_c c) (tc_rows c) (tc_count c) (tc_aty c) (tc_bty c) (tc_cty c) (tc_atext c) (tc_btext c)
    (tc_ctext c) (tc_n c) (tc_p c) (tc_cap c) (tc_grid c) (tc_group c) (tc_rb c) (tc_sbb c) (tc_mask c) (tc_astatic c)
    (tc_bstatic c) (tc_cstatic c) (tc_pa c) (tc_pb c) (tc_pc c) (tc_first c) (tc_bk c) (tc_wn c) (tc_bt c) (tc_q c)
    (tc_ab c) (tc_sab c) (tc_shift c) (tc_bm c) (tc_nt c) (tc_local c) (tc_wq c) (tc_at c) (tc_bgroup c) (tc_cgap c) (tc_epi c)
    (tc_guard c) (Some p) (tc_pred c).

(** The tile: [BN = WQ WN] columns of [WQ] warp columns, [NTL = WN / 8] n8 tiles per warp. *)
Definition tc_bn (c : tcc) : nat := tc_wq c * tc_wn c.
Definition tc_ntl (c : tcc) : nat := tc_wn c / 8.
Definition tc_nacc (c : tcc) : nat := 16 * tc_ntl c.        (* accumulators per thread *)
Definition tc_nfrag (c : tcc) : nat := 16 + 2 * tc_ntl c.   (* fragment words per K step *)
(** The window: [KSN = BK / 8] K steps, [CPR = BK / 4] 16-byte chunks per stage row; a thread's copies of a
    [row][k] stage are [RSTEP = NT / CPR] rows apart ([RSTEP * BK = 4 NT] words); a [k][n] B stage has
    [BQ = BN / 4] chunks per K row, and a thread's copies are [BKR = NT / BQ] K rows apart ([NT] threads). *)
Definition tc_ksn (c : tcc) : nat := tc_bk c / 8.
Definition tc_cpr (c : tcc) : nat := tc_bk c / 4.
Definition tc_rstep (c : tcc) : nat := tc_nt c / tc_cpr c.
Definition tc_acp (c : tcc) : nat := tc_cpr c * tc_bm c / tc_nt c.
Definition tc_bcp (c : tcc) : nat := tc_cpr c * tc_bn c / tc_nt c.
Definition tc_bq (c : tcc) : nat := tc_bn c / 4.
Definition tc_bkr (c : tcc) : nat := tc_nt c / tc_bq c.
(** The bytes between a thread's copies of a [row][k] stage: [RSTEP] rows of [BK] words. *)
Definition tc_rbytes (c : tcc) : nat := 4 * tc_rstep c * tc_bk c.
Definition tc_bnp (c : tcc) : nat := tc_bn c + 8.
(** The slots (bytes): an A slot of [BM] rows of [BK] words; a B slot of [BN] rows of [BK] words (transposed) or
    [BK] K rows of [BN + 8] words. *)
(** A transposed A is staged [k][m] in [BK] K rows of [AMP = BM + 8] words; a thread's copies are [AKR = NT / (BM / 4)]
    K rows apart. *)
Definition tc_amp (c : tcc) : nat := tc_bm c + 8.
Definition tc_akr (c : tcc) : nat := tc_nt c / (tc_bm c / 4).
Definition tc_sa_bytes (c : tcc) : nat := 4 * (if tc_at c then tc_bk c * tc_amp c else tc_bm c * tc_bk c).
Definition tc_sb_bytes (c : tcc) : nat := 4 * (if tc_bt c then tc_bn c * tc_bk c else tc_bk c * tc_bnp c).
Definition tc_tn (c : tcc) : nat := (tc_n c + tc_bn c - 1) / tc_bn c.
Definition tc_tpb (c : tcc) : nat := (tc_rb c + tc_bm c - 1) / tc_bm c.   (* tile rows of one batch ([tc_shift]) *)
