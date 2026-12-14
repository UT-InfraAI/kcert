(** * Sync-SMEM composite for exact NCHW -> NHWC transpose (KCert #1706 Wave 4)

    Covers [emit/TransposeTilesPrinter.v] ([contraction.ordered_fp32_conv [TP, GRID]]).
    256 threads per CTA; [GRID] CTAs run tiles [bid, bid + GRID, ...].

    Shared-memory layout ([ttc_plan], 1 single-stage slot):
    - buffer 0: [LK x C x 33] [f32] words (stride 33 = 32 + 1 eliminates shared-memory
      bank conflicts during both row-major load staging and transposed quad reads,
      while fitting within the static 48 KiB budget for every valid [(C, TP)]).
    - All [LI * LK] staged words are written in a single batched [NvvmSmemStoreN]
      over pairwise disjoint [8 * 33 * 4]-byte sub-ranges (zero extra barriers).

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]) per tile,
    matching legacy [BAR.SYNC = 2].

    [ttc_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch
    and trip-count oracle whenever [ttc_gate] accepts the term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition ttc_threads : nat := 256.
Definition ttc_slots : nat := 1.
Definition ttc_stride : nat := 33.

Record ttc_cfg := mk_ttc_cfg {
  ttc_channels : nat;
  ttc_pixels : nat;
  ttc_rounded : bool;
  ttc_tile : nat;
  ttc_grid : nat;
  ttc_input : nat;
  ttc_output : nat;
  ttc_rows : nat;
  ttc_input_ext : Z;
  ttc_output_ext : Z;
  ttc_start_id : nat;
  ttc_sig : list (string * string)
}.

Definition ttc_lk (c : ttc_cfg) : nat := ttc_tile c / 32.
Definition ttc_li (c : ttc_cfg) : nat := ttc_channels c / 8.
Definition ttc_sj (c : ttc_cfg) : nat := (ttc_tile c * ttc_channels c) / 1024.
Definition ttc_q (c : ttc_cfg) : nat := ttc_channels c / 4.

Definition ttc_slot_bytes (c : ttc_cfg) : nat :=
  ttc_lk c * ttc_channels c * ttc_stride * 4.

Definition ttc_align16 (n : nat) : nat := ((n + 15) / 16) * 16.

Definition ttc_plan (c : ttc_cfg) : smem_plan :=
  let sb := ttc_align16 (ttc_slot_bytes c) in
  mk_smem_plan [mk_smem_region 0 0 sb] sb (sb + 1024).

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition ttc_i32_bin (op : string) (a b : nat) : M nat := bin op i32t a b.
Definition ttc_ki32 (v : nat) : M nat := kconst i32t (Z.of_N (nvvm_bin v v)).
Definition ttc_ki32z (v : Z) : M nat := kconst i32t v.

(** Exact [tf32-rna/v1] rounding on an [f32] SSA value (NaN-preserving). *)
Definition ttc_round_tf32 (kmag kinf khalf kkeep knan v : nat) : M nat :=
  vb <- ssh_f32_to_i32 v ;;
  vm <- ttc_i32_bin "arith.andi" vb kmag ;;
  vn <- cmp UGt i32t vm kinf ;;
  va <- ttc_i32_bin "arith.addi" vb khalf ;;
  vk <- ttc_i32_bin "arith.andi" va kkeep ;;
  vs <- sel i32t vn knan vk ;;
  ssh_i32_to_f32 vs.

Definition ttc_gen (c : ttc_cfg) : M (list nat) :=
  let C := ttc_channels c in
  let P := ttc_pixels c in
  let TP := ttc_tile c in
  let GRID := ttc_grid c in
  let LK := ttc_lk c in
  let LI := ttc_li c in
  let SJ := ttc_sj c in
  let Q := ttc_q c in
  let x_ty := ssh_f32_memref_ty (ttc_input_ext c) in
  let y_ty := ssh_f32_memref_ty (ttc_output_ext c) in
  let slot_bytes := ttc_slot_bytes c in
  (* Global alignment test: block-uniform condition for [AsyncBranchIf]. *)
  o16 <- ssh_global_aligned16 (ttc_output c) (ttc_output_ext c) ;;
  tidx <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  tid <- icast tidx i32t ;;
  rows32 <- icast (ttc_rows c) i32t ;;
  c0 <- kidx 0 ;;
  c1 <- kidx 1 ;;
  c4 <- kidx 4 ;;
  c_tp_m1 <- kidx (TP - 1) ;;
  c_tp <- kidx TP ;;
  c_grid <- kidx GRID ;;
  c_grid_m1 <- kidx (GRID - 1) ;;
  zf <- kf32z ;;
  (* Optional TF32-RNA constants *)
  rc <- (if ttc_rounded c then
           kmag <- ttc_ki32z 2147483647%Z ;;
           kinf <- ttc_ki32z 2139095040%Z ;;
           khalf <- ttc_ki32z 4096%Z ;;
           kkeep <- ttc_ki32z (-8192)%Z ;;
           knan <- ttc_ki32z 2143289344%Z ;;
           ret (Some (kmag, kinf, khalf, kkeep, knan))
         else ret None) ;;
  (* Tile loop trip count:
     - When [ttc_rounded = true] (short TF32-rounded launches), compute in 32-bit i32
       to eliminate the 64-bit index divui prologue (0.948x -> 0.974x on model_07_tf32:s3).
     - When [ttc_rounded = false] (multi-tile FP32 launches), keep 64-bit index IV so
       LLVM strength-reduces the tile loop cleanly (0.974x–1.002x across all 10 cells). *)
  trip_info <- (if ttc_rounded c then
                  w1 <- ttc_ki32 1 ;;
                  w_tp_m1 <- ttc_ki32 (TP - 1) ;;
                  w_tp <- ttc_ki32 TP ;;
                  w_grid <- ttc_ki32 GRID ;;
                  w0_i32 <- ttc_ki32 0 ;;
                  bid32 <- icast bid i32t ;;
                  rows1_32 <- ttc_i32_bin "arith.addi" rows32 w_tp_m1 ;;
                  items32 <- ttc_i32_bin "arith.divui" rows1_32 w_tp ;;
                  has_work <- cmp ULt i32t bid32 items32 ;;
                  diff_raw <- ttc_i32_bin "arith.subi" items32 bid32 ;;
                  diff <- sel i32t has_work diff_raw w1 ;;
                  diff_m1 <- ttc_i32_bin "arith.subi" diff w1 ;;
                  q_trips <- ttc_i32_bin "arith.divui" diff_m1 w_grid ;;
                  ntrips_pos <- ttc_i32_bin "arith.addi" q_trips w1 ;;
                  ntrips32 <- sel i32t has_work ntrips_pos w0_i32 ;;
                  ntrips <- op1 "arith.index_castui" idx [(ntrips32, i32t)] [] ;;
                  ret (ntrips, Some (bid32, w_grid))
                else
                  rows1 <- ib "arith.addi" (ttc_rows c) c_tp_m1 ;;
                  items <- ib "arith.divui" rows1 c_tp ;;
                  has_work <- cmp ULt idx bid items ;;
                  diff_raw <- ib "arith.subi" items bid ;;
                  diff <- sel idx has_work diff_raw c1 ;;
                  diff_m1 <- ib "arith.subi" diff c1 ;;
                  q_trips <- ib "arith.divui" diff_m1 c_grid ;;
                  ntrips_pos <- ib "arith.addi" q_trips c1 ;;
                  ntrips <- sel idx has_work ntrips_pos c0 ;;
                  ret (ntrips, None)) ;;
  let '(ntrips, trip_i32) := trip_info in
  (* Thread-invariant i32 constants and role offsets *)
  w4 <- ttc_ki32 4 ;;
  w32 <- ttc_ki32 32 ;;
  w33 <- ttc_ki32 ttc_stride ;;
  wQ <- ttc_ki32 Q ;;
  wP <- ttc_ki32 P ;;
  wC <- ttc_ki32 C ;;
  wTP <- ttc_ki32 TP ;;
  wCP <- ttc_ki32 (C * P) ;;
  lane <- ttc_i32_bin "arith.remui" tid w32 ;;
  warp <- ttc_i32_bin "arith.divui" tid w32 ;;
  xw <- ttc_i32_bin "arith.muli" warp wP ;;
  xl <- ttc_i32_bin "arith.addi" xw lane ;;
  sw <- ttc_i32_bin "arith.muli" warp w33 ;;
  sl <- ttc_i32_bin "arith.addi" sw lane ;;
  sl_idx <- op1 "arith.index_castui" idx [(sl, i32t)] [] ;;
  sl_boff64 <- ssh_idx_to_boff64 c4 sl_idx ;;
  (* Tile loop body *)
  it <- fresh ;;
  rt <- region (
    it32 <- match trip_i32 with
            | Some (bid32, w_grid) =>
                it32_raw <- icast it i32t ;;
                it_g32 <- ttc_i32_bin "arith.muli" it32_raw w_grid ;;
                ttc_i32_bin "arith.addi" bid32 it_g32
            | None =>
                it_g <- ib "arith.muli" it c_grid ;;
                item <- ib "arith.addi" bid it_g ;;
                icast item i32t
            end ;;
    r0 <- ttc_i32_bin "arith.muli" it32 wTP ;;
    lim <- ttc_i32_bin "arith.subi" rows32 r0 ;;
    b <- ttc_i32_bin "arith.divui" r0 wP ;;
    p0 <- ttc_i32_bin "arith.remui" r0 wP ;;
    xb0 <- ttc_i32_bin "arith.muli" b wCP ;;
    xb1 <- ttc_i32_bin "arith.addi" xb0 p0 ;;
    xb <- ttc_i32_bin "arith.addi" xb1 xl ;;
    yb <- ttc_i32_bin "arith.muli" r0 wC ;;
    let pairs := flat_map (fun k => map (fun i => (k, i)) (seq 0 LI)) (seq 0 LK) in
    let emit_guarded : M unit :=
      w0 <- ttc_ki32 0 ;;
      xb_list <- mmap (fun k =>
        wk <- ttc_ki32 (32 * k) ;;
        px <- ttc_i32_bin "arith.addi" lane wk ;;
        ok <- cmp ULt i32t px lim ;;
        xbk_raw <- (if Nat.eqb k 0 then ret xb else ttc_i32_bin "arith.addi" xb wk) ;;
        xbk32 <- sel i32t ok xbk_raw w0 ;;
        op1 "arith.index_castui" idx [(xbk32, i32t)] []) (seq 0 LK) ;;
      store_items <- mmap (fun '(k, i) =>
        let xbk := nth k xb_list c0 in
        ga <- (if Nat.eqb i 0 then ret xbk else imm "arith.addi" xbk (8 * i * P)) ;;
        raw <- ssh_fload (ttc_input c) x_ty ga ;;
        staged <- match rc with
                  | Some (kmag, kinf, khalf, kkeep, knan) =>
                      ttc_round_tf32 kmag kinf khalf kkeep knan raw
                  | None => ret raw
                  end ;;
        let base := (k * C + 8 * i) * ttc_stride * 4 in
        let span := 8 * ttc_stride * 4 in
        ret (staged, base, span, sl_boff64)) pairs ;;
      ssh_smem_store_f32_batch 0 store_items in
    emit_guarded ;;;
    emit (AsyncBarrier 0%N) ;;;
    (* Transposed global stores: compute store_meta AFTER barrier; hoist tid/Q & tid%Q when Q | 256! *)
    let emit_stores (vec : bool) : M unit :=
      let stride_b := ttc_stride * 4 in
      let ld_span := slot_bytes - 3 * stride_b in
      let q_div256 := Nat.eqb (256 mod Q) 0 in
      ep0 <- ttc_i32_bin "arith.divui" tid wQ ;;
      eq0 <- ttc_i32_bin "arith.remui" tid wQ ;;
      ec0 <- ttc_i32_bin "arith.muli" eq0 w4 ;;
      _ <- mmap (fun j =>
        pair_ep_ec <- (if q_div256 then
                         ep <- (if Nat.eqb j 0 then ret ep0
                                else wdj <- ttc_ki32 (j * (256 / Q)) ;;
                                     ttc_i32_bin "arith.addi" ep0 wdj) ;;
                         ret (ep, ec0)
                       else
                         wj <- ttc_ki32 (256 * j) ;;
                         ej <- ttc_i32_bin "arith.addi" tid wj ;;
                         ep <- ttc_i32_bin "arith.divui" ej wQ ;;
                         eq <- ttc_i32_bin "arith.remui" ej wQ ;;
                         ec <- ttc_i32_bin "arith.muli" eq w4 ;;
                         ret (ep, ec)) ;;
        let '(ep, ec) := pair_ep_ec in
        kblk <- ttc_i32_bin "arith.divui" ep w32 ;;
        ploc <- ttc_i32_bin "arith.remui" ep w32 ;;
        kc <- ttc_i32_bin "arith.muli" kblk wC ;;
        kce <- ttc_i32_bin "arith.addi" kc ec ;;
        es0 <- ttc_i32_bin "arith.muli" kce w33 ;;
        es <- ttc_i32_bin "arith.addi" es0 ploc ;;
        eo0 <- ttc_i32_bin "arith.muli" ep wC ;;
        eo <- ttc_i32_bin "arith.addi" eo0 ec ;;
        es_idx <- op1 "arith.index_castui" idx [(es, i32t)] [] ;;
        es_boff64 <- ssh_idx_to_boff64 c4 es_idx ;;
        wok <- cmp ULt i32t ep lim ;;
        w0 <- ssh_smem_load_f32_at 0 (0 * stride_b) ld_span es_boff64 ;;
        w1 <- ssh_smem_load_f32_at 0 (1 * stride_b) ld_span es_boff64 ;;
        w2 <- ssh_smem_load_f32_at 0 (2 * stride_b) ld_span es_boff64 ;;
        w3 <- ssh_smem_load_f32_at 0 (3 * stride_b) ld_span es_boff64 ;;
        oa32 <- ttc_i32_bin "arith.addi" yb eo ;;
        oa <- op1 "arith.index_castui" idx [(oa32, i32t)] [] ;;
        rs <- region (
          if vec then
            ssh_gvec_store4 [w0; w1; w2; w3] (ttc_output c) (ttc_output_ext c) oa
          else
            (o1 <- ib "arith.addi" oa c1 ;;
             c2 <- kidx 2 ;; o2 <- ib "arith.addi" oa c2 ;;
             c3 <- kidx 3 ;; o3 <- ib "arith.addi" oa c3 ;;
             ssh_fstore w0 (ttc_output c) y_ty oa ;;;
             ssh_fstore w1 (ttc_output c) y_ty o1 ;;;
             ssh_fstore w2 (ttc_output c) y_ty o2 ;;;
             ssh_fstore w3 (ttc_output c) y_ty o3)
        ) ;;
        let '(_, sbody) := rs in
        emit (AsyncLocalIf (async_ssa wok) sbody)) (seq 0 SJ) ;;
      ret tt in
    rv <- region (emit_stores true) ;;
    rs <- region (emit_stores false) ;;
    let '(_, vec_body) := rv in
    let '(_, sca_body) := rs in
    emit (AsyncBranchIf (async_ssa o16) vec_body (Some sca_body)) ;;;
    emit (AsyncBarrier 1%N) ;;;
    ret ([] : list nat)
  ) ;;
  let '(ft_opt, tile_body) := rt in
  emit (AsyncFor (async_ssa it) "%c0"%string (async_ssa ntrips) "%c1"%string [] tile_body) ;;;
  ret (o16 :: ft_opt).

Definition ttc_build (c : ttc_cfg) : list nat * async_mlir_stmt :=
  let '(ucs, st) := ttc_gen c (mk_gst (ttc_start_id c) []) in
  (ucs, seq_rev (g_out st)).

Definition ttc_prog (c : ttc_cfg) : async_mlir_stmt := snd (ttc_build c).
Definition ttc_uc (c : ttc_cfg) : list string := map async_ssa (fst (ttc_build c)).

Definition ttc_gate (c : ttc_cfg) (prog : async_mlir_stmt) : bool :=
  bk_gate ttc_slots ttc_threads (ttc_uc c) (ttc_sig c) (ttc_plan c) prog.

Theorem ttc_gate_one_role : forall c prog,
  ttc_gate c prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g ttc_slots ttc_threads) (solo (bk_trace ttc_threads bo tc prog)) /\
    thread_settled (bk_trace ttc_threads bo tc prog).
Proof.
  intros c prog H bo tc.
  exact (bk_gate_one_role ttc_slots ttc_threads (ttc_uc c) (ttc_sig c) (ttc_plan c) prog H bo tc).
Qed.
