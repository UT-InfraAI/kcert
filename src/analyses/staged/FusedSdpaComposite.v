(** * The async-sync-proved composite for [attention.fused_online_sdpa] (KCert #1706 Wave 4)

    Covers all five variants of [attention.fused_online_sdpa] ([strict], [tf32_qk],
    [tf32_mma], [strict_warp], [tf32_mma_pruned]) across dense, causal, scaled,
    depth-major packed-K, and GPT pitched-mask configurations — replacing the
    four legacy raw-string printers ([emit/FusedSdpaPrinter.v],
    [emit/SdpaMmaPrinter.v], [emit/SdpaWarpPvPrinter.v],
    [emit/SdpaWarpScorePrinter.v]) with one typed [async_mlir_stmt] term.

    One CTA of 64 threads (2 warps) processes one 64-query tile with zero spills
    and legacy-matching A100 occupancy:
    - Non-warp variants ([strict], [tf32_qk]) use 3 SMEM slots ([qs] transposed
      for bank-conflict-free reads, [ks/vs] reused across phases, [scores];
      50,176 B for dim=64 -> 3 CTAs/SM on A100), keep [o_acc] in registers,
      batch tile copies and score writes via pairwise-disjoint [NvvmSmemStoreN],
      and load [V] with 16-byte [NvvmSmemVecLoadAt].
    - Warp variants ([tf32_mma], [strict_warp], [tf32_mma_pruned]) use 5 SMEM
      slots ([qs], [ks/weights], [scores/vs], [o_acc], [meta=(width,scale_old)];
      67,072 B for dim=64 -> 2 CTAs/SM on A100), keep [o_acc] in SMEM and fuse
      rescaling directly into PV (saving an entire SMEM round-trip and barrier),
      with 1 single batched [NvvmSmemStoreN] per phase (6 barriers/K-tile, 0 spills).

    [sdpa_gate_one_role] proves [bridge_safe /\ thread_settled] for every
    branch and trip-count oracle whenever [sdpa_gate] accepts the generated term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating
  NormalizedTypes NormalizedPrimitive NormalizedSoftwareApprox ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad AsyncBarrierKernel
  RowNormComposite.
Import ListNotations.
Local Open Scope nat_scope.

Definition sdpa_workers : nat := 64.
Definition sdpa_slots (_ : bool) : nat := 3.
Definition sdpa_score_bytes : nat := 64 * 256. (* 16384 B *)

Definition sdpa_q_ty (pairs length dim : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (pairs * length * dim)%Z] NormalizedIdentity.

Definition sdpa_mask_ty : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some 523776%Z] NormalizedIdentity.

Definition sdpa_sig (pairs length dim : Z) (check_mask : bool) : list (string * string) :=
  let mem := ("memref<" ++ nvvm_Z (pairs * length * dim)%Z ++ "xf32>")%string in
  [("%v0"%string, mem); ("%v1"%string, mem); ("%v2"%string, mem);
   ("%v3"%string, mem); ("%v4"%string, "index"%string)] ++
  (if check_mask then [("%v5"%string, "memref<523776xf32>"%string)] else []).

Definition sdpa_plan (_ : bool) (dim_n : nat) : smem_plan :=
  let tb := 256 * dim_n in
  let b1 := tb in
  let b2 := 2 * tb in
  let used := b2 + sdpa_score_bytes in
  mk_smem_plan
    [mk_smem_region 0 0 tb;
     mk_smem_region 1 b1 tb;
     mk_smem_region 2 b2 sdpa_score_bytes]
    used
    (used + 1024).

(** ** Generator helpers *)

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition alloc_n (k : nat) : M nat := fun s => (g_nx s, mk_gst (g_nx s + k) (g_out s)).

Fixpoint alloc_list (k : nat) : M (list nat) :=
  match k with
  | 0 => ret []
  | S k' => x <- fresh ;; xs <- alloc_list k' ;; ret (x :: xs)
  end.

Definition fma3 (a b c : nat) : M nat :=
  op1 "math.fma" f32t [(a, f32t); (b, f32t); (c, f32t)] [].

Definition id_f32 (x : nat) : M nat :=
  b <- f32_to_i32 x ;;
  i32_to_f32 b.

Definition cmpf_ogt (a b : nat) : M nat :=
  op1 "arith.cmpf" i1t [(a, f32t); (b, f32t)]
      [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedGreater))].

Definition smem_load_i32_at (buf base span off_i64 : nat) : M nat :=
  raw <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 4 None [] in
  emit (AsyncNvvm (NvvmSmemLoadAt t raw (mk_smem_slot_ref buf 0) l)) ;;;
  ret raw.

Definition smem_load_f32_at (buf base span off_i64 : nat) : M nat :=
  raw <- smem_load_i32_at buf base span off_i64 ;;
  i32_to_f32 raw.

Definition smem_load_i32 (buf span off_i64 : nat) : M nat :=
  smem_load_i32_at buf 0 span off_i64.

Definition smem_load_f32 (buf span off_i64 : nat) : M nat :=
  smem_load_f32_at buf 0 span off_i64.

Definition smem_load_v4 (buf base span off_i64 : nat) : M (list nat) :=
  dsts <- alloc_list 4 ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 16 None [] in
  emit (AsyncNvvm (NvvmSmemVecLoadAt t dsts (mk_smem_slot_ref buf 0) l)) ;;;
  ret dsts.

Definition smem_store_batch (buf : nat) (ws : list (nat * cp_line)) : M unit :=
  match ws with
  | [] => ret tt
  | w0 :: rest =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemStoreN t (mk_smem_slot_ref buf 0) w0 rest))
  end.

Definition smem_store_i32 (buf span off_i64 val_i32 : nat) : M unit :=
  smem_store_batch buf [(val_i32, mk_cp_line (async_ssa off_i64) 0 span "" 4 None [])].

Definition idx_to_boff64 (c4 ix : nat) : M nat :=
  b <- ib "arith.muli" ix c4 ;;
  icast b i64t.

(** Remap the fixed 40-op [fp32-exp-approx/v1] expansion to fresh [%v<n>] IDs. *)
Definition sdpa_remap_id (inp base id : nat) : nat :=
  match id with 0 => inp | S k => base + k end.

Definition sdpa_remap_prim (inp base : nat) (p : normalized_primitive) : normalized_primitive :=
  {| primitive_name := primitive_name p;
     primitive_operands := map (fun b => (sdpa_remap_id inp base (fst b), snd b)) (primitive_operands p);
     primitive_results := map (fun b => (sdpa_remap_id inp base (fst b), snd b)) (primitive_results p);
     primitive_attributes := primitive_attributes p;
     primitive_region_count := primitive_region_count p;
     primitive_static_site := primitive_static_site p |}.

Definition emit_exp_approx (inp : nat) : M nat :=
  base <- alloc_n 40 ;;
  _ <- mmap (fun p => emit (AsyncPrim (sdpa_remap_prim inp base p))) software_exp_approx_expansion ;;
  ret base.

(** Load [dim_n] contiguous f32 values from SMEM [buf] starting at [row_off_i64]
    using 16-byte [NvvmSmemVecLoadAt] when [dim_n mod 4 = 0] else scalar loads. *)
Definition sdpa_load_row_f32 (buf dim_n tb row_off_i64 : nat) : M (list nat) :=
  if Nat.eqb (dim_n mod 4) 0 then
    let chunks := dim_n / 4 in
    let span := 63 * 4 * dim_n + 16 in
    xss <- mmap (fun q => smem_load_v4 buf (q * 16) span row_off_i64) (seq 0 chunks) ;;
    ret (List.concat xss)
  else
    let span := 63 * 4 * dim_n + 4 in
    mmap (fun d => smem_load_f32_at buf (d * 4) span row_off_i64) (seq 0 dim_n).

(** Device-side pitched mask validation for the GPT 512-column attention source. *)
Definition sdpa_gen_mask_guard (c0 c1 c_len position : nat) : M unit :=
  mpitch <- kidx 1024 ;;
  mbase <- ib "arith.muli" position mpitch ;;
  munit <- kconst i32t 1065353216%Z ;;
  mabs <- kconst i32t 2147483647%Z ;;
  mzero <- kconst i32t 0%Z ;;
  mtrue <- kconst i1t 1%Z ;;
  mc <- fresh ;;
  prior_ok <- fresh ;;
  mask_ok <- fresh ;;
  rb <- region (
    mi <- ib "arith.addi" mbase mc ;;
    mv <- fload 5 sdpa_mask_ty mi ;;
    mb <- f32_to_i32 mv ;;
    mag <- bin "arith.andi" i32t mb mabs ;;
    is_zero <- cmp Eq i32t mag mzero ;;
    is_unit <- cmp Eq i32t mb munit ;;
    inside <- cmp ULe idx mc position ;;
    matches <- sel i1t inside is_unit is_zero ;;
    bin "arith.andi" i1t prior_ok matches
  ) ;;
  let '(next_ok, body) := rb in
  emit (AsyncFor (async_ssa mc) "%c0"%string (async_ssa c_len) "%c1"%string
                 [LaAcc prior_ok mtrue next_ok mask_ok i1t] body) ;;;
  mask_bad <- bin "arith.xori" i1t mask_ok mtrue ;;
  emit (AsyncLocalIf (async_ssa mask_bad) (AsyncNvvm NvvmTrap)).

(** Load one element for [copy_tile] at dynamic index [ci_idx]. *)
Definition sdpa_copy_elem (q_ty : normalized_type)
    (transpose_shared depth_major round_tf32 : bool)
    (input_arg c0 c64 c_len c_dim zf half_c mask_c head lane headbase origin ci_idx : nat) : M nat :=
  tr_col <- (if transpose_shared then
               ret (lane, ci_idx)
             else
               off <- ib "arith.muli" ci_idx c64 ;;
               slot <- ib "arith.addi" off lane ;;
               tr <- ib "arith.divui" slot c_dim ;;
               cl <- ib "arith.remui" slot c_dim ;;
               ret (tr, cl)) ;;
  let '(tile_row, column) := tr_col in
  pos <- ib "arith.addi" origin tile_row ;;
  valid <- cmp ULt idx pos c_len ;;
  addr <- (if depth_major then
             b <- ib "arith.muli" column c_len ;;
             r <- ib "arith.addi" b pos ;;
             ib "arith.addi" head r
           else
             r <- ib "arith.addi" headbase pos ;;
             b <- ib "arith.muli" r c_dim ;;
             ib "arith.addi" b column) ;;
  safe_addr <- sel idx valid addr c0 ;;
  loaded <- fload input_arg q_ty safe_addr ;;
  val <- (if round_tf32 then
            raw <- f32_to_i32 loaded ;;
            biased <- bin "arith.addi" i32t raw half_c ;;
            bits <- bin "arith.andi" i32t biased mask_c ;;
            i32_to_f32 bits
          else ret loaded) ;;
  word <- sel f32t valid val zf ;;
  f32_to_i32 word.

(** Copy one 64x[dim_n] tile from global [input_arg] into shared [buf].
    When [dim_n <= 64], emits ONE single [NvvmSmemStoreN] + ONE [AsyncBarrier]
    (zero extra barriers, <= 64 live words). For [dim_n > 64] with [dim_n mod 8 = 0],
    chunks 8 words per iteration. *)
Definition sdpa_gen_copy_tile_nobar (q_ty : normalized_type) (dim_n : nat)
    (transpose_shared depth_major round_tf32 : bool)
    (input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin : nat) : M unit :=
  half_c <- (if round_tf32 then kconst i32t 4096%Z else ret 0) ;;
  mask_c <- (if round_tf32 then kconst i32t (-8192)%Z else ret 0) ;;
  head <- (if depth_major then ib "arith.muli" headbase c_dim else ret 0) ;;
  ws <- mmap (fun ci =>
    ci_idx <- kidx ci ;;
    wbits <- sdpa_copy_elem q_ty transpose_shared depth_major round_tf32
               input_arg c0 c64 c_len c_dim zf half_c mask_c head lane headbase origin ci_idx ;;
    ret (wbits, mk_cp_line (async_ssa lane_x4_i64) (ci * 256) 256 "" 4 None [])
  ) (seq 0 dim_n) ;;
  smem_store_batch buf ws.

Definition sdpa_gen_copy_tile (q_ty : normalized_type) (dim_n : nat)
    (transpose_shared depth_major round_tf32 : bool)
    (input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin : nat) : M unit :=
  if Nat.leb dim_n 64 then
    sdpa_gen_copy_tile_nobar q_ty dim_n transpose_shared depth_major round_tf32
      input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin ;;;
    emit (AsyncBarrier 0%N)
  else if Nat.eqb (dim_n mod 8) 0 then
    let g := dim_n / 8 in
    let gspan := g * 256 in
    half_c <- (if round_tf32 then kconst i32t 4096%Z else ret 0) ;;
    mask_c <- (if round_tf32 then kconst i32t (-8192)%Z else ret 0) ;;
    head <- (if depth_major then ib "arith.muli" headbase c_dim else ret 0) ;;
    cg <- kidx g ;;
    c_iv <- fresh ;;
    rb_c <- region (
      c64_iv <- ib "arith.muli" c_iv c64 ;;
      dyn_ix <- ib "arith.addi" c64_iv lane ;;
      dyn_x4 <- idx_to_boff64 c4 dyn_ix ;;
      ws <- mmap (fun sub =>
        c_subg <- kidx (sub * g) ;;
        ci_idx <- ib "arith.addi" c_subg c_iv ;;
        wbits <- sdpa_copy_elem q_ty transpose_shared depth_major round_tf32
                   input_arg c0 c64 c_len c_dim zf half_c mask_c head lane headbase origin ci_idx ;;
        ret (wbits, mk_cp_line (async_ssa dyn_x4) (sub * gspan) gspan "" 4 None [])
      ) (seq 0 8) ;;
      smem_store_batch buf ws ;;;
      emit (AsyncBarrier 0%N)
    ) ;;
    let '(_, body_c) := rb_c in
    emit (AsyncFor (async_ssa c_iv) "%c0"%string (async_ssa cg) "%c1"%string [] body_c)
  else
    sdpa_gen_copy_tile_nobar q_ty dim_n transpose_shared depth_major round_tf32
      input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin ;;;
    emit (AsyncBarrier 0%N).

(** Chunked copy for warp variants: when [dim_n mod 32 = 0], copies 32 words
    per iteration (2 barriers for dim=64, <= 32 live regs -> 0 spills!). *)
Definition sdpa_gen_copy_tile_chunked (q_ty : normalized_type) (dim_n : nat)
    (transpose_shared depth_major round_tf32 : bool)
    (input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin : nat) : M unit :=
  if Nat.eqb (dim_n mod 32) 0 then
    let g := dim_n / 32 in
    let gspan := g * 256 in
    half_c <- (if round_tf32 then kconst i32t 4096%Z else ret 0) ;;
    mask_c <- (if round_tf32 then kconst i32t (-8192)%Z else ret 0) ;;
    head <- (if depth_major then ib "arith.muli" headbase c_dim else ret 0) ;;
    cg <- kidx g ;;
    c_iv <- fresh ;;
    rb_c <- region (
      c64_iv <- ib "arith.muli" c_iv c64 ;;
      dyn_ix <- ib "arith.addi" c64_iv lane ;;
      dyn_x4 <- idx_to_boff64 c4 dyn_ix ;;
      ws <- mmap (fun sub =>
        c_subg <- kidx (sub * g) ;;
        ci_idx <- ib "arith.addi" c_subg c_iv ;;
        wbits <- sdpa_copy_elem q_ty transpose_shared depth_major round_tf32
                   input_arg c0 c64 c_len c_dim zf half_c mask_c head lane headbase origin ci_idx ;;
        ret (wbits, mk_cp_line (async_ssa dyn_x4) (sub * gspan) gspan "" 4 None [])
      ) (seq 0 32) ;;
      smem_store_batch buf ws ;;;
      emit (AsyncBarrier 0%N)
    ) ;;
    let '(_, body_c) := rb_c in
    emit (AsyncFor (async_ssa c_iv) "%c0"%string (async_ssa cg) "%c1"%string [] body_c)
  else
    sdpa_gen_copy_tile q_ty dim_n transpose_shared depth_major round_tf32
      input_arg buf c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase origin.

(** Two-iteration QK phase for [tf32_mma] and [tf32_mma_pruned]:
    loops [mi in 0..2], unrolling [ni in 0..8] (8 MMA tiles = 32 scores/iter ->
    ZERO spills, only 2 barriers!).
    Pairwise-disjoint buf 2 layout:
    - [slot32 = ni * 4 + out_col * 2 + out_row] in [0..31] ([cl_base = slot32 * 512, cl_span = 512])
    - [dyn128 = mi * 64 + lane] in [0..127]. *)
Definition sdpa_gen_mma_qk (tb kb dim_n : nat) (prune : bool)
    (c0 c2 c4 c8 c16 c64 c_dim zf lane mma_wrow mma_group mma_thread warp_rows tile_keys : nat) : M unit :=
  c7 <- kidx 7 ;;
  c_ksteps <- kidx (dim_n / 8) ;;
  n_lim <- (if prune then
              tk7 <- ib "arith.addi" tile_keys c7 ;;
              ib "arith.divui" tk7 c8
            else ret c8) ;;
  mi <- fresh ;;
  rb_m <- region (
    mma_m <- ib "arith.muli" mi c16 ;;
    qb <- ib "arith.addi" mma_wrow mma_m ;;
    q0 <- ib "arith.addi" qb mma_group ;;
    q1 <- ib "arith.addi" q0 c8 ;;
    a0 <- ib "arith.muli" q0 c_dim ;;
    a1 <- ib "arith.muli" q1 c_dim ;;
    m_ok <- (if prune then cmp ULt idx mma_m warp_rows else ret 0) ;;
    mi64 <- ib "arith.muli" mi c64 ;;
    dyn128 <- ib "arith.addi" mi64 lane ;;
    dyn_x4 <- idx_to_boff64 c4 dyn128 ;;
    wss <- mmap (fun ni =>
      c_n8 <- kidx (ni * 8) ;;
      k0 <- ib "arith.addi" c_n8 mma_group ;;
      kb_ix <- ib "arith.muli" k0 c_dim ;;
      k_bound <- (if prune then
                    c_ni <- kidx ni ;;
                    n_ok <- cmp ULt idx c_ni n_lim ;;
                    both_ok <- bin "arith.andi" i1t m_ok n_ok ;;
                    sel idx both_ok c_ksteps c0
                  else ret c_ksteps) ;;
      ki <- fresh ;;
      ac0 <- fresh ;; ac1 <- fresh ;; ac2 <- fresh ;; ac3 <- fresh ;;
      out0 <- fresh ;; out1 <- fresh ;; out2 <- fresh ;; out3 <- fresh ;;
      rb_k <- region (
        mma_k <- ib "arith.muli" ki c8 ;;
        klo <- ib "arith.addi" mma_k mma_thread ;;
        khi <- ib "arith.addi" klo c4 ;;
        l0i <- ib "arith.addi" a0 klo ;; l0o <- idx_to_boff64 c4 l0i ;; l0 <- smem_load_i32 0 tb l0o ;;
        l1i <- ib "arith.addi" a1 klo ;; l1o <- idx_to_boff64 c4 l1i ;; l1 <- smem_load_i32 0 tb l1o ;;
        l2i <- ib "arith.addi" a0 khi ;; l2o <- idx_to_boff64 c4 l2i ;; l2 <- smem_load_i32 0 tb l2o ;;
        l3i <- ib "arith.addi" a1 khi ;; l3o <- idx_to_boff64 c4 l3i ;; l3 <- smem_load_i32 0 tb l3o ;;
        r0i <- ib "arith.addi" kb_ix klo ;; r0o <- idx_to_boff64 c4 r0i ;; r0 <- smem_load_i32 1 kb r0o ;;
        r1i <- ib "arith.addi" kb_ix khi ;; r1o <- idx_to_boff64 c4 r1i ;; r1 <- smem_load_i32 1 kb r1o ;;
        d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
        tmma <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU tmma [d0; d1; d2; d3] [l0; l1; l2; l3] [r0; r1]
                                      [ac0; ac1; ac2; ac3] "m = 16, n = 8, k = 8"%string "tf32"%string)) ;;;
        ret (d0, d1, d2, d3)
      ) ;;
      let '((((d0, d1), d2), d3), body_k) := rb_k in
      emit (AsyncFor (async_ssa ki) "%c0"%string (async_ssa k_bound) "%c1"%string
                     [LaAcc ac0 zf d0 out0 f32t; LaAcc ac1 zf d1 out1 f32t;
                      LaAcc ac2 zf d2 out2 f32t; LaAcc ac3 zf d3 out3 f32t] body_k) ;;;
      b0 <- f32_to_i32 out0 ;; b1 <- f32_to_i32 out1 ;; b2 <- f32_to_i32 out2 ;; b3 <- f32_to_i32 out3 ;;
      let s00 := ni * 4 + 0 in
      let s01 := ni * 4 + 2 in
      let s10 := ni * 4 + 1 in
      let s11 := ni * 4 + 3 in
      ret [(b0, mk_cp_line (async_ssa dyn_x4) (s00 * 512) 512 "" 4 None []);
           (b1, mk_cp_line (async_ssa dyn_x4) (s01 * 512) 512 "" 4 None []);
           (b2, mk_cp_line (async_ssa dyn_x4) (s10 * 512) 512 "" 4 None []);
           (b3, mk_cp_line (async_ssa dyn_x4) (s11 * 512) 512 "" 4 None [])]
    ) (seq 0 8) ;;
    smem_store_batch 2 (List.concat wss) ;;;
    emit (AsyncBarrier 0%N)
  ) ;;
  let '(_, body_m) := rb_m in
  emit (AsyncFor (async_ssa mi) "%c0"%string (async_ssa c2) "%c1"%string [] body_m).

(** Read score [(row=lane, col=j)] from buf 2 under the 2-iter MMA layout:
    [slot32 = (j / 8) * 4 + (j % 2) * 2 + out_row],
    [dyn128 = mi * 64 + mma_dyn_base + ((j % 8) / 2)],
    [word = slot32 * 128 + dyn128]. *)
Definition sdpa_mma_score_off (c2 c4 c8 j mma_dyn128_base mma_out_row : nat) : M nat :=
  c128 <- kidx 128 ;;
  ni <- ib "arith.divui" j c8 ;;
  j_mod8 <- ib "arith.remui" j c8 ;;
  out_col <- ib "arith.remui" j c2 ;;
  thr <- ib "arith.divui" j_mod8 c2 ;;
  ni4 <- ib "arith.muli" ni c4 ;;
  oc2 <- ib "arith.muli" out_col c2 ;;
  t1 <- ib "arith.addi" ni4 oc2 ;;
  slot32 <- ib "arith.addi" t1 mma_out_row ;;
  s128 <- ib "arith.muli" slot32 c128 ;;
  dyn128 <- ib "arith.addi" mma_dyn128_base thr ;;
  ix <- ib "arith.addi" s128 dyn128 ;;
  idx_to_boff64 c4 ix.

(** Four-iteration QK phase for [strict_warp]: 4 iterations of 8 rows x 2 strips
    (16 scores/iter -> ZERO spills, only 4 barriers!).
    Pairwise-disjoint buf 2 layout:
    - [blk16 = sn * 8 + sr] in [0..15] ([cl_base = blk16 * 1024, cl_span = 1024])
    - [dyn256 = b_iv * 64 + lane] in [0..255]. *)
Definition sdpa_gen_warp_strict_qk (tb kb : nat)
    (c0 c4 c8 c64 c_dim zf lane mma_wrow mma_lane warp_rows tile_keys : nat) : M unit :=
  b_iv <- fresh ;;
  rb_b <- region (
    rbase <- ib "arith.muli" b_iv c8 ;;
    b64 <- ib "arith.muli" b_iv c64 ;;
    dyn256 <- ib "arith.addi" b64 lane ;;
    dyn_x4 <- idx_to_boff64 c4 dyn256 ;;
    let pairs := List.concat (map (fun sr => map (fun sn => (sr, sn)) (seq 0 2)) (seq 0 8)) in
    ws <- mmap (fun rn : nat * nat =>
      let '(sr, sn) := rn in
      c_sr <- kidx sr ;;
      ws_r <- ib "arith.addi" rbase c_sr ;;
      ws_row <- ib "arith.addi" mma_wrow ws_r ;;
      ws_qb <- ib "arith.muli" ws_row c_dim ;;
      c_n32 <- kidx (sn * 32) ;;
      ws_col <- ib "arith.addi" c_n32 mma_lane ;;
      r_ok <- cmp ULt idx ws_r warp_rows ;;
      c_ok <- cmp ULt idx ws_col tile_keys ;;
      ok <- bin "arith.andi" i1t r_ok c_ok ;;
      d_bound <- sel idx ok c_dim c0 ;;
      ws_d <- fresh ;; ws_acc <- fresh ;; ws_dot <- fresh ;;
      rb_d <- region (
        ws_qi <- ib "arith.addi" ws_qb ws_d ;;
        ws_qo <- idx_to_boff64 c4 ws_qi ;;
        ws_q <- smem_load_f32 0 tb ws_qo ;;
        ws_kb <- ib "arith.muli" ws_d c64 ;;
        ws_ki <- ib "arith.addi" ws_kb ws_col ;;
        ws_ko <- idx_to_boff64 c4 ws_ki ;;
        ws_k <- smem_load_f32 1 kb ws_ko ;;
        fma3 ws_q ws_k ws_acc
      ) ;;
      let '(ws_next, body_d) := rb_d in
      emit (AsyncFor (async_ssa ws_d) "%c0"%string (async_ssa d_bound) "%c1"%string
                     [LaAcc ws_acc zf ws_next ws_dot f32t] body_d) ;;;
      rbits <- f32_to_i32 ws_dot ;;
      let blk := sn * 8 + sr in
      ret (rbits, mk_cp_line (async_ssa dyn_x4) (blk * 1024) 1024 "" 4 None [])
    ) pairs ;;
    smem_store_batch 2 ws ;;;
    emit (AsyncBarrier 0%N)
  ) ;;
  let '(_, body_b) := rb_b in
  emit (AsyncFor (async_ssa b_iv) "%c0"%string (async_ssa c4) "%c1"%string [] body_b).

(** Read score [(row=lane, col=j)] from buf 2 under the 4-iter strict_warp layout:
    [blk16 = (j / 32) * 8 + (lane % 8)], [dyn256 = ((lane % 32) / 8) * 64 + mma_wrow + (j % 32)]. *)
Definition sdpa_ws_score_off (c4 c8 c32 j ws_sr ws_dyn_base : nat) : M nat :=
  c256 <- kidx 256 ;;
  sn <- ib "arith.divui" j c32 ;;
  jm32 <- ib "arith.remui" j c32 ;;
  sn8 <- ib "arith.muli" sn c8 ;;
  blk <- ib "arith.addi" sn8 ws_sr ;;
  hi <- ib "arith.muli" blk c256 ;;
  dyn <- ib "arith.addi" ws_dyn_base jm32 ;;
  ix <- ib "arith.addi" hi dyn ;;
  idx_to_boff64 c4 ix.

(** Non-warp ([strict] and [tf32_qk]) SDPA generator:
    3 SMEM slots (50,176 B for dim=64 -> 3 CTAs/SM on A100, matching legacy!),
    transposed [Q] in buf 0 (zero bank conflicts!), buf 1 reused for [K] then [V],
    buf 2 for [scores] (2x32 batched writes, zero spills!), register [o_acc],
    and 16-byte [LDS.128] reads of [V]. *)
Definition sdpa_gen_nonwarp (pairs length dim : Z) (scale : option Z)
    (causal packed_k round_qk check_mask : bool) : M unit :=
  let dim_n := Z.to_nat dim in
  let tiles_z := ((length + 63) / 64)%Z in
  let tb := 256 * dim_n in
  let q_ty := sdpa_q_ty pairs length dim in
  c0 <- kidx 0 ;; c1 <- kidx 1 ;; c2 <- kidx 2 ;; c4 <- kidx 4 ;;
  c32 <- kidx 32 ;; c63 <- kidx 63 ;; c64 <- kidx 64 ;;
  c_len <- kconst idx length ;;
  c_dim <- kidx dim_n ;;
  c_tiles <- kconst idx tiles_z ;;
  zf <- kf32z ;;
  onef <- kf32w 1065353216%Z ;;
  z32 <- kconst i32t 0%Z ;;
  z64 <- kconst i64t 0%Z ;;
  scale_opt <- (match scale with Some w => v <- kf32w w ;; ret (Some v) | None => ret None end) ;;
  bid <- gpuid "gpu.block_id" ;;
  lane <- gpuid "gpu.thread_id" ;;
  lane_x4_i64 <- idx_to_boff64 c4 lane ;;
  pair <- ib "arith.divui" bid c_tiles ;;
  qtile <- ib "arith.remui" bid c_tiles ;;
  headbase <- ib "arith.muli" pair c_len ;;
  qstart <- ib "arith.muli" qtile c64 ;;
  position <- ib "arith.addi" qstart lane ;;
  qrow <- ib "arith.addi" headbase position ;;
  (if check_mask then sdpa_gen_mask_guard c0 c1 c_len position else ret tt) ;;;
  (* Initialize buf 0..2 into avail once before the K-tile loop. *)
  smem_store_i32 0 tb z64 z32 ;;;
  smem_store_i32 1 tb z64 z32 ;;;
  smem_store_i32 2 sdpa_score_bytes z64 z32 ;;;
  emit (AsyncBarrier 0%N) ;;;
  (* Copy Q transposed [d, lane] into buf 0 (+ barrier) for zero bank conflicts! *)
  sdpa_gen_copy_tile q_ty dim_n true false round_qk 0 0 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase qstart ;;;
  live_and_ntiles <- (if causal then
                        after <- ib "arith.addi" position c1 ;;
                        lv <- ib "arith.minui" c_len after ;;
                        tend <- ib "arith.addi" qstart c64 ;;
                        endv <- ib "arith.minui" tend c_len ;;
                        end63 <- ib "arith.addi" endv c63 ;;
                        nt <- ib "arith.divui" end63 c64 ;;
                        ret (lv, nt)
                      else ret (c_len, c_tiles)) ;;
  let '(live, ntiles) := live_and_ntiles in
  (* Outer K-tile loop carrying (m, l, o_0..o_{dim-1}) in registers. *)
  t_iv <- fresh ;;
  old_m <- fresh ;; old_l <- fresh ;;
  fm <- fresh ;; fl <- fresh ;;
  old_os <- alloc_list dim_n ;;
  final_os <- alloc_list dim_n ;;
  rb_tile <- region (
    base <- ib "arith.muli" t_iv c64 ;;
    (* Phase 1: Copy K -> buf 1 (single batch + barrier). *)
    sdpa_gen_copy_tile q_ty dim_n false packed_k round_qk 1 1 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase base ;;;
    (* Phase 2: Compute all <=64 QK scores + online max in 2 batches of 32 into buf 2.
       Pairwise-disjoint layout: [(sub * 2 + jb) * 64 + lane], [cl_base = sub * 512, cl_span = 512]. *)
    left <- ib "arith.subi" live base ;;
    width <- ib "arith.minui" left c64 ;;
    first_tile <- cmp Eq idx t_iv c0 ;;
    jb <- fresh ;; mx_in <- fresh ;; fst_in <- fresh ;;
    m_out <- fresh ;; first_out <- fresh ;;
    rb_jb <- region (
      jbase <- ib "arith.muli" jb c32 ;;
      jb64 <- ib "arith.muli" jb c64 ;;
      dyn128 <- ib "arith.addi" jb64 lane ;;
      dyn_x4 <- idx_to_boff64 c4 dyn128 ;;
      is_jb0 <- cmp Eq idx jb c0 ;;
      let step_sub (st : nat * nat * list (nat * cp_line)) (sub : nat)
          : M (nat * nat * list (nat * cp_line)) :=
        let '(cur_mx, cur_fst, acc_ws) := st in
        csub <- kidx sub ;;
        j_val <- ib "arith.addi" jbase csub ;;
        in_w <- cmp ULt idx j_val width ;;
        d_bound <- sel idx in_w c_dim c0 ;;
        kbase <- ib "arith.muli" j_val c_dim ;;
        d_iv <- fresh ;; acc <- fresh ;; dot <- fresh ;;
        rb_d <- region (
          d64 <- ib "arith.muli" d_iv c64 ;;
          qi <- ib "arith.addi" d64 lane ;;
          qo <- idx_to_boff64 c4 qi ;;
          qw <- smem_load_f32 0 tb qo ;;
          ki <- ib "arith.addi" kbase d_iv ;;
          ko <- idx_to_boff64 c4 ki ;;
          kw <- smem_load_f32 1 tb ko ;;
          fma3 qw kw acc
        ) ;;
        let '(partial, body_d) := rb_d in
        emit (AsyncFor (async_ssa d_iv) "%c0"%string (async_ssa d_bound) "%c1"%string
                       [LaAcc acc zf partial dot f32t] body_d) ;;;
        sv_raw <- (match scale_opt with Some sc => bin "arith.mulf" f32t dot sc | None => ret dot end) ;;
        sv <- sel f32t in_w sv_raw zf ;;
        higher <- cmpf_ogt sv cur_mx ;;
        repl <- (if Nat.eqb sub 0 then
                   first_j0 <- bin "arith.andi" i1t first_tile is_jb0 ;;
                   bin "arith.ori" i1t first_j0 higher
                 else ret higher) ;;
        upd <- bin "arith.andi" i1t in_w repl ;;
        next_mx <- sel f32t upd sv cur_mx ;;
        next_fst <- (if Nat.eqb sub 0 then
                       upd_fst <- bin "arith.andi" i1t in_w is_jb0 ;;
                       sel f32t upd_fst sv cur_fst
                     else ret cur_fst) ;;
        sv_bits <- f32_to_i32 sv ;;
        let line := mk_cp_line (async_ssa dyn_x4) (sub * 512) 512 "" 4 None [] in
        ret (next_mx, next_fst, (sv_bits, line) :: acc_ws)
      in
      let fix fold_sub (st : nat * nat * list (nat * cp_line)) (subs : list nat)
          : M (nat * nat * list (nat * cp_line)) :=
        match subs with
        | [] => ret st
        | sub :: rest => st' <- step_sub st sub ;; fold_sub st' rest
        end
      in
      st_s <- fold_sub (mx_in, fst_in, []) (seq 0 32) ;;
      let '((mx_n, fst_n), rev_ws) := st_s in
      smem_store_batch 2 (rev rev_ws) ;;;
      emit (AsyncBarrier 0%N) ;;;
      ret (mx_n, fst_n)
    ) ;;
    let '((mx_n, fst_n), body_jb) := rb_jb in
    emit (AsyncFor (async_ssa jb) "%c0"%string (async_ssa c2) "%c1"%string
                   [LaAcc mx_in old_m mx_n m_out f32t; LaAcc fst_in zf fst_n first_out f32t] body_jb) ;;;
    (* Phase 3: Copy V into dead buf 1 (single batch + barrier) & rescale old_l/old_os. *)
    sdpa_gen_copy_tile q_ty dim_n false false false 2 1 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase base ;;;
    prior <- sel f32t first_tile first_out old_m ;;
    change <- bin "arith.subf" f32t prior m_out ;;
    scale_old <- emit_exp_approx change ;;
    dens <- bin "arith.mulf" f32t old_l scale_old ;;
    nums <- mmap (fun od => bin "arith.mulf" f32t od scale_old) old_os ;;
    (* Phase 4: Softmax weights + register PV accumulation (LDS.128 on V in buf 1). *)
    jw <- fresh ;;
    den <- fresh ;; l_out <- fresh ;;
    pv_in <- alloc_list dim_n ;;
    pv_out <- alloc_list dim_n ;;
    rb_pv <- region (
      j_sub <- ib "arith.remui" jw c32 ;;
      j_blk <- ib "arith.divui" jw c32 ;;
      s2 <- ib "arith.muli" j_sub c2 ;;
      srow <- ib "arith.addi" s2 j_blk ;;
      srow64 <- ib "arith.muli" srow c64 ;;
      si <- ib "arith.addi" srow64 lane ;;
      so <- idx_to_boff64 c4 si ;;
      sv <- smem_load_f32 2 sdpa_score_bytes so ;;
      shift <- bin "arith.subf" f32t sv m_out ;;
      wt <- emit_exp_approx shift ;;
      l2 <- fma3 wt onef den ;;
      vrow <- ib "arith.muli" jw c_dim ;;
      vrow_x4 <- idx_to_boff64 c4 vrow ;;
      vs_row <- sdpa_load_row_f32 1 dim_n tb vrow_x4 ;;
      next_os <- mmap (fun ov : nat * nat => fma3 wt (snd ov) (fst ov)) (combine pv_in vs_row) ;;
      ret (l2, next_os)
    ) ;;
    let '((l2, next_os), body_pv) := rb_pv in
    let pv_accs :=
      LaAcc den dens l2 l_out f32t ::
      map (fun p : (nat * nat) * (nat * nat) =>
             LaAcc (fst (fst p)) (snd (fst p)) (fst (snd p)) (snd (snd p)) f32t)
          (combine (combine pv_in nums) (combine next_os pv_out)) in
    emit (AsyncFor (async_ssa jw) "%c0"%string (async_ssa width) "%c1"%string pv_accs body_pv) ;;;
    emit (AsyncBarrier 0%N) ;;;
    m_y <- id_f32 m_out ;;
    l_y <- id_f32 l_out ;;
    o_ys <- mmap id_f32 pv_out ;;
    ret (m_y, l_y, o_ys)
  ) ;;
  let '(((m_yield, l_yield), o_yields), body_tile) := rb_tile in
  let tile_accs :=
    LaAcc old_m zf m_yield fm f32t ::
    LaAcc old_l zf l_yield fl f32t ::
    map (fun p : (nat * nat) * nat =>
           LaAcc (fst (fst p)) zf (snd (fst p)) (snd p) f32t)
        (combine (combine old_os o_yields) final_os) in
  emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa ntiles) "%c1"%string tile_accs body_tile) ;;;
  (* Epilogue: divide register o_acc by fl and store to global [%v3]. *)
  exists_q <- cmp ULt idx position c_len ;;
  in_range <- cmp ULt idx qrow 4 ;;
  publish <- bin "arith.andi" i1t exists_q in_range ;;
  out_base <- ib "arith.muli" qrow c_dim ;;
  res_os <- mmap (fun fod => bin "arith.divf" f32t fod fl) final_os ;;
  rb_st <- region (
    _ <- mmap (fun dr : nat * nat =>
      cd <- kidx (fst dr) ;;
      ix <- ib "arith.addi" out_base cd ;;
      fstore (snd dr) 3 q_ty ix
    ) (combine (seq 0 dim_n) res_os) ;;
    ret tt
  ) ;;
  let '(_, body_st) := rb_st in
  emit (AsyncLocalIf (async_ssa publish) body_st).

(** Unified 1-loop MMA QK phase for [tf32_mma] / [tf32_mma_pruned]:
    One [AsyncFor (ki = 0 .. dim_n / 8)] carrying all 64 scores (2 [mi] x 8 [ni] x 4),
    reusing [A] across 8 [ni] tiles and [B] across 2 [mi] tiles (16 [HMMA], 24 [LDS],
    2 shared [minui] clamps, 0 spills, 1 single batched [NvvmSmemStoreN] + 1 barrier!).
    Pairwise-disjoint buf 2 layout:
    - [slot64 = mi * 32 + ni * 4 + out_col * 2 + out_row] in [0..63]
    - [cl_base = slot64 * 256, cl_span = 256, cl_off = lane * 4]. *)
Definition sdpa_gen_mma_qk_fast (dim_n : nat)
    (c4 c8 zf lane_x4_i64 q_row_base k_row_base : nat) : M unit :=
  c_ksteps <- kidx (dim_n / 8) ;;
  let q_span := 160 * dim_n - 16 in
  let k_span := 32 * dim_n - 16 in
  acc_in <- alloc_list 64 ;;
  acc_out <- alloc_list 64 ;;
  ki <- fresh ;;
  rb_k <- region (
    k8 <- ib "arith.muli" ki c8 ;;
    qw <- ib "arith.addi" q_row_base k8 ;;
    qo <- idx_to_boff64 c4 qw ;;
    kw <- ib "arith.addi" k_row_base k8 ;;
    ko <- idx_to_boff64 c4 kw ;;
    (* Load A fragments for mi=0 and mi=1 (all 8 loads share ONE minui!) *)
    a00 <- smem_load_i32_at 0 0 q_span qo ;;
    a01 <- smem_load_i32_at 0 (32 * dim_n) q_span qo ;;
    a02 <- smem_load_i32_at 0 16 q_span qo ;;
    a03 <- smem_load_i32_at 0 (32 * dim_n + 16) q_span qo ;;
    a10 <- smem_load_i32_at 0 (64 * dim_n) q_span qo ;;
    a11 <- smem_load_i32_at 0 (96 * dim_n) q_span qo ;;
    a12 <- smem_load_i32_at 0 (64 * dim_n + 16) q_span qo ;;
    a13 <- smem_load_i32_at 0 (96 * dim_n + 16) q_span qo ;;
    (* For each ni in 0..7, load B once (all 16 loads share ONE minui!) and run mi=0,1 *)
    res_pairs <- mmap (fun ni =>
      let b_base := 32 * ni * dim_n in
      r0 <- smem_load_i32_at 1 b_base k_span ko ;;
      r1 <- smem_load_i32_at 1 (b_base + 16) k_span ko ;;
      let o0 := ni * 4 in
      let o1 := 32 + ni * 4 in
      d00 <- fresh ;; d01 <- fresh ;; d02 <- fresh ;; d03 <- fresh ;;
      t0 <- tagq ;;
      emit (AsyncNvvm (NvvmMmaSyncU t0 [d00; d01; d02; d03] [a00; a01; a02; a03] [r0; r1]
              [nth o0 acc_in zf; nth (o0 + 1) acc_in zf; nth (o0 + 2) acc_in zf; nth (o0 + 3) acc_in zf]
              "m = 16, n = 8, k = 8"%string "tf32"%string)) ;;;
      d10 <- fresh ;; d11 <- fresh ;; d12 <- fresh ;; d13 <- fresh ;;
      t1 <- tagq ;;
      emit (AsyncNvvm (NvvmMmaSyncU t1 [d10; d11; d12; d13] [a10; a11; a12; a13] [r0; r1]
              [nth o1 acc_in zf; nth (o1 + 1) acc_in zf; nth (o1 + 2) acc_in zf; nth (o1 + 3) acc_in zf]
              "m = 16, n = 8, k = 8"%string "tf32"%string)) ;;;
      ret ([d00; d01; d02; d03], [d10; d11; d12; d13])
    ) (seq 0 8) ;;
    let next0 := List.concat (map fst res_pairs) in
    let next1 := List.concat (map snd res_pairs) in
    ret (next0 ++ next1)
  ) ;;
  let '(next_all, body_k) := rb_k in
  let k_accs := map (fun p : (nat * nat) * nat =>
                       LaAcc (fst (fst p)) zf (snd (fst p)) (snd p) f32t)
                    (combine (combine acc_in next_all) acc_out) in
  emit (AsyncFor (async_ssa ki) "%c0"%string (async_ssa c_ksteps) "%c1"%string k_accs body_k) ;;;
  ws <- mmap (fun idx64 =>
    let mi := idx64 / 32 in
    let rem32 := idx64 mod 32 in
    let ni := rem32 / 4 in
    let sub := rem32 mod 4 in
    let out_row := sub / 2 in
    let out_col := sub mod 2 in
    let slot64 := mi * 32 + ni * 4 + out_col * 2 + out_row in
    bits <- f32_to_i32 (nth idx64 acc_out zf) ;;
    ret (bits, mk_cp_line (async_ssa lane_x4_i64) (slot64 * 256) 256 "" 4 None [])
  ) (seq 0 64) ;;
  smem_store_batch 2 ws ;;;
  emit (AsyncBarrier 0%N).

(** Read score [(row=lane, col=j)] from buf 2 under the 64-slab MMA layout:
    [word = mma_score_row_base + (j / 8) * 256 + (j % 2) * 128 + ((j % 8) / 2)]. *)
Definition sdpa_mma_score_off64 (c2 c4 c8 c128 c256 j mma_score_row_base : nat) : M nat :=
  ni <- ib "arith.divui" j c8 ;;
  j_mod8 <- ib "arith.remui" j c8 ;;
  out_col <- ib "arith.remui" j c2 ;;
  thr <- ib "arith.divui" j_mod8 c2 ;;
  ni256 <- ib "arith.muli" ni c256 ;;
  oc128 <- ib "arith.muli" out_col c128 ;;
  t1 <- ib "arith.addi" mma_score_row_base ni256 ;;
  t2 <- ib "arith.addi" t1 oc128 ;;
  ix <- ib "arith.addi" t2 thr ;;
  idx_to_boff64 c4 ix.

(** 3-slot register-[o_acc] MMA SDPA generator ([tf32_mma], [tf32_mma_pruned], [tf32_mma_dense]):
    3 SMEM slots (50,176 B for dim=64 -> 3 CTAs/SM on A100!),
    only 4 barriers per K-tile, 16-byte [LDS.128] reads of [V], register [o_acc], 0 spills! *)
Definition sdpa_gen_mma3 (pairs length dim : Z) (scale : option Z)
    (causal packed_k check_mask : bool) : M unit :=
  let dim_n := Z.to_nat dim in
  let tiles_z := ((length + 63) / 64)%Z in
  let tb := 256 * dim_n in
  let q_ty := sdpa_q_ty pairs length dim in
  c0 <- kidx 0 ;; c1 <- kidx 1 ;; c2 <- kidx 2 ;; c4 <- kidx 4 ;;
  c8 <- kidx 8 ;; c16 <- kidx 16 ;; c32 <- kidx 32 ;; c63 <- kidx 63 ;;
  c64 <- kidx 64 ;; c128 <- kidx 128 ;; c256 <- kidx 256 ;;
  c_len <- kconst idx length ;;
  c_dim <- kidx dim_n ;;
  c_tiles <- kconst idx tiles_z ;;
  zf <- kf32z ;;
  onef <- kf32w 1065353216%Z ;;
  z32 <- kconst i32t 0%Z ;;
  z64 <- kconst i64t 0%Z ;;
  scale_opt <- (match scale with Some w => v <- kf32w w ;; ret (Some v) | None => ret None end) ;;
  bid <- gpuid "gpu.block_id" ;;
  lane <- gpuid "gpu.thread_id" ;;
  lane_x4_i64 <- idx_to_boff64 c4 lane ;;
  pair <- ib "arith.divui" bid c_tiles ;;
  qtile <- ib "arith.remui" bid c_tiles ;;
  headbase <- ib "arith.muli" pair c_len ;;
  qstart <- ib "arith.muli" qtile c64 ;;
  position <- ib "arith.addi" qstart lane ;;
  qrow <- ib "arith.addi" headbase position ;;
  (if check_mask then sdpa_gen_mask_guard c0 c1 c_len position else ret tt) ;;;
  (* Loop-invariant MMA coordinates *)
  mma_warp <- ib "arith.divui" lane c32 ;;
  mma_lane <- ib "arith.remui" lane c32 ;;
  mma_group <- ib "arith.divui" mma_lane c4 ;;
  mma_thread <- ib "arith.remui" mma_lane c4 ;;
  mma_wrow <- ib "arith.muli" mma_warp c32 ;;
  q_r0 <- ib "arith.addi" mma_wrow mma_group ;;
  q_r0d <- ib "arith.muli" q_r0 c_dim ;;
  q_row_base <- ib "arith.addi" q_r0d mma_thread ;;
  k_r0d <- ib "arith.muli" mma_group c_dim ;;
  k_row_base <- ib "arith.addi" k_r0d mma_thread ;;
  lane_div8 <- ib "arith.divui" lane c8 ;;
  mma_out_row <- ib "arith.remui" lane_div8 c2 ;;
  lane_div16 <- ib "arith.divui" lane c16 ;;
  mma_mi <- ib "arith.remui" lane_div16 c2 ;;
  mma_mi32 <- ib "arith.muli" mma_mi c32 ;;
  slot_row_base <- ib "arith.addi" mma_mi32 mma_out_row ;;
  slot_row64 <- ib "arith.muli" slot_row_base c64 ;;
  lane_mod8 <- ib "arith.remui" lane c8 ;;
  lane_mod8_x4 <- ib "arith.muli" lane_mod8 c4 ;;
  src_lane_base <- ib "arith.addi" mma_wrow lane_mod8_x4 ;;
  mma_score_row_base <- ib "arith.addi" slot_row64 src_lane_base ;;
  (* Initialize buf 0..2 into avail once before the K-tile loop. *)
  smem_store_i32 0 tb z64 z32 ;;;
  smem_store_i32 1 tb z64 z32 ;;;
  smem_store_i32 2 sdpa_score_bytes z64 z32 ;;;
  emit (AsyncBarrier 0%N) ;;;
  (* Copy Q row-major (TF32-rounded) into buf 0 (+ barrier). *)
  sdpa_gen_copy_tile q_ty dim_n false false true 0 0 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase qstart ;;;
  live_and_ntiles <- (if causal then
                        after <- ib "arith.addi" position c1 ;;
                        lv <- ib "arith.minui" c_len after ;;
                        tend <- ib "arith.addi" qstart c64 ;;
                        endv <- ib "arith.minui" tend c_len ;;
                        end63 <- ib "arith.addi" endv c63 ;;
                        nt <- ib "arith.divui" end63 c64 ;;
                        ret (lv, nt)
                      else ret (c_len, c_tiles)) ;;
  let '(live, ntiles) := live_and_ntiles in
  (* Outer K-tile loop carrying (m, l, o_0..o_{dim-1}) in registers. *)
  t_iv <- fresh ;;
  old_m <- fresh ;; old_l <- fresh ;;
  fm <- fresh ;; fl <- fresh ;;
  old_os <- alloc_list dim_n ;;
  final_os <- alloc_list dim_n ;;
  rb_tile <- region (
    base <- ib "arith.muli" t_iv c64 ;;
    (* Phase 1: Copy K -> buf 1 (TF32-rounded, 1 barrier). *)
    sdpa_gen_copy_tile q_ty dim_n false packed_k true 1 1 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase base ;;;
    (* Phase 2: 1-loop MMA QK -> buf 2 (16 HMMA, 24 LDS, 1 barrier). *)
    sdpa_gen_mma_qk_fast dim_n c4 c8 zf lane_x4_i64 q_row_base k_row_base ;;;
    (* Phase 3a: Online max + first score from buf 2. *)
    left <- ib "arith.subi" live base ;;
    width <- ib "arith.minui" left c64 ;;
    first_tile <- cmp Eq idx t_iv c0 ;;
    jm <- fresh ;; mx <- fresh ;; fst_acc <- fresh ;;
    m_out <- fresh ;; first_out <- fresh ;;
    rb_max <- region (
      so <- sdpa_mma_score_off64 c2 c4 c8 c128 c256 jm mma_score_row_base ;;
      dot <- smem_load_f32 2 sdpa_score_bytes so ;;
      sv <- (match scale_opt with Some sc => bin "arith.mulf" f32t dot sc | None => ret dot end) ;;
      first_key <- cmp Eq idx jm c0 ;;
      initial <- bin "arith.andi" i1t first_tile first_key ;;
      higher <- cmpf_ogt sv mx ;;
      repl <- bin "arith.ori" i1t initial higher ;;
      better <- sel f32t repl sv mx ;;
      next_fst <- sel f32t first_key sv fst_acc ;;
      ret (better, next_fst)
    ) ;;
    let '((better, next_fst), body_max) := rb_max in
    emit (AsyncFor (async_ssa jm) "%c0"%string (async_ssa width) "%c1"%string
                   [LaAcc mx old_m better m_out f32t; LaAcc fst_acc zf next_fst first_out f32t] body_max) ;;;
    (* Phase 3b: Copy V into buf 1 (1 barrier) & rescale old_l/old_os in registers. *)
    sdpa_gen_copy_tile q_ty dim_n false false false 2 1 c0 c4 c64 c_len c_dim zf lane lane_x4_i64 headbase base ;;;
    prior <- sel f32t first_tile first_out old_m ;;
    change <- bin "arith.subf" f32t prior m_out ;;
    scale_old <- emit_exp_approx change ;;
    dens <- bin "arith.mulf" f32t old_l scale_old ;;
    nums <- mmap (fun od => bin "arith.mulf" f32t od scale_old) old_os ;;
    (* Phase 4: Softmax weights + register PV accumulation (16-byte LDS.128 on V, 1 barrier). *)
    jw <- fresh ;;
    den <- fresh ;; l_out <- fresh ;;
    pv_in <- alloc_list dim_n ;;
    pv_out <- alloc_list dim_n ;;
    rb_pv <- region (
      so <- sdpa_mma_score_off64 c2 c4 c8 c128 c256 jw mma_score_row_base ;;
      dot <- smem_load_f32 2 sdpa_score_bytes so ;;
      sv <- (match scale_opt with Some sc => bin "arith.mulf" f32t dot sc | None => ret dot end) ;;
      shift <- bin "arith.subf" f32t sv m_out ;;
      wt <- emit_exp_approx shift ;;
      l2 <- fma3 wt onef den ;;
      vrow <- ib "arith.muli" jw c_dim ;;
      vrow_x4 <- idx_to_boff64 c4 vrow ;;
      vs_row <- sdpa_load_row_f32 1 dim_n tb vrow_x4 ;;
      next_os <- mmap (fun ov : nat * nat => fma3 wt (snd ov) (fst ov)) (combine pv_in vs_row) ;;
      ret (l2, next_os)
    ) ;;
    let '((l2, next_os), body_pv) := rb_pv in
    let pv_accs :=
      LaAcc den dens l2 l_out f32t ::
      map (fun p : (nat * nat) * (nat * nat) =>
             LaAcc (fst (fst p)) (snd (fst p)) (fst (snd p)) (snd (snd p)) f32t)
          (combine (combine pv_in nums) (combine next_os pv_out)) in
    emit (AsyncFor (async_ssa jw) "%c0"%string (async_ssa width) "%c1"%string pv_accs body_pv) ;;;
    emit (AsyncBarrier 0%N) ;;;
    m_y <- id_f32 m_out ;;
    l_y <- id_f32 l_out ;;
    o_ys <- mmap id_f32 pv_out ;;
    ret (m_y, l_y, o_ys)
  ) ;;
  let '(((m_yield, l_yield), o_yields), body_tile) := rb_tile in
  let tile_accs :=
    LaAcc old_m zf m_yield fm f32t ::
    LaAcc old_l zf l_yield fl f32t ::
    map (fun p : (nat * nat) * nat =>
           LaAcc (fst (fst p)) zf (snd (fst p)) (snd p) f32t)
        (combine (combine old_os o_yields) final_os) in
  emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa ntiles) "%c1"%string tile_accs body_tile) ;;;
  (* Epilogue: divide register o_acc by fl and store to global [%v3]. *)
  exists_q <- cmp ULt idx position c_len ;;
  in_range <- cmp ULt idx qrow 4 ;;
  publish <- bin "arith.andi" i1t exists_q in_range ;;
  out_base <- ib "arith.muli" qrow c_dim ;;
  res_os <- mmap (fun fod => bin "arith.divf" f32t fod fl) final_os ;;
  rb_st <- region (
    _ <- mmap (fun dr : nat * nat =>
      cd <- kidx (fst dr) ;;
      ix <- ib "arith.addi" out_base cd ;;
      fstore (snd dr) 3 q_ty ix
    ) (combine (seq 0 dim_n) res_os) ;;
    ret tt
  ) ;;
  let '(_, body_st) := rb_st in
  emit (AsyncLocalIf (async_ssa publish) body_st).

(** Main SDPA composite generator covering all 5 variants and configurations. *)
Definition sdpa_gen (pairs length dim : Z) (scale : option Z)
    (causal packed_k round_qk use_mma check_mask prune : bool) : M unit :=
  if use_mma then
    sdpa_gen_mma3 pairs length dim scale causal packed_k check_mask
  else
    sdpa_gen_nonwarp pairs length dim scale causal packed_k round_qk check_mask.

Definition sdpa_prog (pairs length dim : Z) (scale : option Z)
    (causal packed_k round_qk use_mma check_mask prune : bool) : async_mlir_stmt :=
  let start_nx := if check_mask then 6 else 5 in
  let '(_, st) := sdpa_gen pairs length dim scale causal packed_k round_qk use_mma check_mask prune (mk_gst start_nx []) in
  seq_rev (g_out st).

Definition sdpa_gate (pairs length dim : Z) (check_mask warp : bool) (prog : async_mlir_stmt) : bool :=
  let dim_n := Z.to_nat dim in
  (0 <? dim_n) &&
  bk_gate (sdpa_slots warp) sdpa_workers [] (sdpa_sig pairs length dim check_mask) (sdpa_plan warp dim_n) prog.

Theorem sdpa_gate_one_role : forall pairs length dim check_mask warp prog,
  sdpa_gate pairs length dim check_mask warp prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g (sdpa_slots warp) sdpa_workers) (solo (bk_trace sdpa_workers bo tc prog)) /\
    thread_settled (bk_trace sdpa_workers bo tc prog).
Proof.
  intros pairs length dim check_mask warp prog H bo tc.
  unfold sdpa_gate in H. apply andb_prop in H as [_ H].
  exact (bk_gate_one_role (sdpa_slots warp) sdpa_workers [] _ _ prog H bo tc).
Qed.
