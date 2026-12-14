(** * The Split-TF32 [wgmma] GEMM composite term (KCert #1706 Wave 3)

    [wspc_kernel cfg] builds the Split-TF32 [wgmma] GEMM kernel of emit/WgmmaTf32GemmPrinter.v
    ([wgs_native_body]) as a [wspkernel] (AsyncWgmmaSplitKernel.v):
    - 4 operand rings of depth 2 (4096 B each, SW32): buffers [0 = A_hi, 1 = A_lo, 2 = B_hi, 3 = B_lo]
      and vote bank [4] (reusing [wc_rs], [wc_ob], [wc_vb], [wc_plan], [wc_desc_okb], [wc_desc_lines]);
    - Each window is 8 K positions; each window issues 3 chained [wgmma] instructions:
      [A_lo * B_hi], [A_hi * B_lo], [A_hi * B_hi];
    - Every 8 chunks (16 windows) and at the end of K, [wgmma.wait_group 0] drains the group and
      promotes the 64 [f32] registers into the persistent [main_0..63] accumulator via
      [math.fma 1.0, d_i, main_i];
    - Both row-major (NN, [wc_bt = false]) and transposed (TN, [wc_bt = true]) B are covered;
    - A tile failing the vote recomputes every output via the exact 3-FMA split fallback chain. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import EpochState EpochStep Tf32MmaContraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncWgmmaOneRole AsyncWgmmaKernel
  AsyncWgmmaSplitKernel AsyncGenMonad WgmmaTf32Composite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Per-CTA values *)
Record wspinit : Type := mk_wspinit {
  wsi_base : winit;
  wsi_fone : nat;
  wsi_nwins : nat;
  wsi_ngrp : nat }.

Definition kf32_one : M nat :=
  op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral 1065353216%Z f32t))].

Definition gen_wspinit (c : wcc) : M wspinit :=
  iv <- gen_init c ;;
  fone <- kf32_one ;;
  (* nwin = wi_m iv + 1 = 2 * nck; nwins = 4 * nck (8-K windows); ngrp = (2 * nck + 7) / 8 *)
  nch <- imm "arith.addi" (wi_m iv) 1 ;;
  nwins <- imm "arith.muli" nch 2 ;;
  nch7 <- imm "arith.addi" nch 7 ;;
  ngrp <- imm "arith.divui" nch7 8 ;;
  ret (mk_wspinit iv fone nwins ngrp).

(** ** Split-TF32 rounding and guard folding *)
Definition gen_round_guard (iv : winit) (x gin : nat) : M (nat * nat) :=
  mg <- bin "arith.andi" i32t x (wi_wmag iv) ;; n <- cmp UGt i32t mg (wi_winf iv) ;;
  a <- bin "arith.addi" i32t x (wi_whalf iv) ;; k <- bin "arith.andi" i32t a (wi_wkeep iv) ;;
  r <- sel i32t n (wi_wnan iv) k ;;
  sm <- cmp ULt i32t mg (wi_wlim iv) ;; rm <- bin "arith.andi" i32t r (wi_wmag iv) ;;
  nz <- cmp Ne i32t rm (wi_wzero iv) ;; lo <- cmp ULt i32t rm (wi_wnorm iv) ;;
  sb <- bin "arith.andi" i1t nz lo ;; ns <- bin "arith.xori" i1t sb (wi_true iv) ;;
  ok <- bin "arith.andi" i1t sm ns ;; gg <- bin "arith.andi" i1t gin ok ;;
  ret (r, gg).

Definition gen_split_word (iv : winit) (view : nat) (vty : normalized_type) (inside src gin : nat) : M (nat * nat * nat) :=
  sx <- sel idx inside src (wi_c0 iv) ;;
  f <- op1 "memref.load" f32t [(view, vty); (sx, idx)] [] ;;
  x0 <- op1 "arith.bitcast" i32t [(f, f32t)] [] ;;
  x <- sel i32t inside x0 (wi_wzero iv) ;;
  hi <- gen_round_guard iv x gin ;;
  wf <- op1 "arith.bitcast" f32t [(x, i32t)] [] ;;
  hf <- op1 "arith.bitcast" f32t [(fst hi, i32t)] [] ;;
  df <- bin "arith.subf" f32t wf hf ;;
  db <- op1 "arith.bitcast" i32t [(df, f32t)] [] ;;
  lo <- gen_round_guard iv db (snd hi) ;;
  ret (fst hi, fst lo, snd lo).

Fixpoint mfold2 {A B : Type} (f : A -> B -> M (nat * nat * B)) (l : list A) (b : B) : M (list nat * list nat * B) :=
  match l with
  | [] => ret ([], [], b)
  | x :: r =>
      p <- f x b ;;
      q <- mfold2 f r (snd p) ;;
      ret (fst (fst p) :: fst (fst q), snd (fst p) :: snd (fst q), snd q)
  end.

Definition gen_split_a (c : wcc) (iv : winit) (tt : wtile_v) (kb gin : nat) : M (list nat * list nat * nat) :=
  ka <- ib "arith.addi" kb (wi_l8 iv) ;;
  ap <- cmp UGe idx ka (wi_pad iv) ;; ar <- ib "arith.subi" ka (wi_pad iv) ;;
  mfold2 (fun q g1 =>
    ins <- bin "arith.andi" i1t (nth q (wt_ain tt) 0) ap ;;
    src <- ib "arith.addi" (nth q (wt_arb tt) 0) ar ;;
    gen_split_word iv (wc_a c) (wc_aty c) ins src g1) (seq 0 4) gin.

Definition gen_split_b (c : wcc) (iv : winit) (tt : wtile_v) (kb gin : nat) : M (list nat * list nat * nat) :=
  if wc_bt c then
    ka <- ib "arith.addi" kb (wi_l8 iv) ;;
    bp <- cmp UGe idx ka (wi_pad iv) ;; br <- ib "arith.subi" ka (wi_pad iv) ;;
    mfold2 (fun q g1 =>
      ins <- bin "arith.andi" i1t (nth q (wt_bin tt) 0) bp ;;
      src <- ib "arith.addi" (nth q (wt_bcol tt) 0) br ;;
      gen_split_word iv (wc_b c) (wc_bty c) ins src g1) (seq 0 8) gin
  else
    kk <- ib "arith.addi" kb (wi_bk iv) ;;
    bp <- cmp UGe idx kk (wi_pad iv) ;; bj <- ib "arith.subi" kk (wi_pad iv) ;;
    bjn <- imm "arith.muli" bj (wc_n c) ;;
    mfold2 (fun q g1 =>
      ins <- bin "arith.andi" i1t (nth q (wt_bin tt) 0) bp ;;
      src <- ib "arith.addi" bjn (nth q (wt_bcol tt) 0) ;;
      gen_split_word iv (wc_b c) (wc_bty c) ins src g1) (seq 0 8) gin.

(** One 8-K window: returns [[A_hi; A_lo; B_hi; B_lo]] and the folded guard. *)
Definition gen_split_window (c : wcc) (iv : winit) (tt : wtile_v) (w gin : nat) : M (list (list nat) * nat) :=
  kb <- imm "arith.muli" w 8 ;;
  a <- gen_split_a c iv tt kb gin ;;
  b <- gen_split_b c iv tt kb (snd a) ;;
  ret ([fst (fst a); snd (fst a); fst (fst b); snd (fst b)], snd b).

(** ** Three chained [wgmma] instructions per 8-K window:
       [A_lo * B_hi] (1,2), [A_hi * B_lo] (0,3), [A_hi * B_hi] (0,2). *)
Definition split_wmma (c : wcc) (ba bb dst acc : nat) : async_mlir_stmt :=
  AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref_raw (vreg dst) (vreg acc) (wc_group c))
               (mk_wgmma_desc_ref ba 0) (mk_wgmma_desc_ref bb 0) 64 128 8 1%Z 1%Z 1%Z).

Definition gen_split_issue (c : wcc) (acc dst : nat) : M async_mlir_stmt :=
  w0 <- fresh ;; w1 <- fresh ;;
  ret (AsyncSeq (split_wmma c 1 2 w0 acc)
         (AsyncSeq (split_wmma c 0 3 w1 w0)
                   (split_wmma c 0 2 dst w1))).

(** ** Epilogue stores of [main_out_0..63] and exact 3-FMA split fallback *)
Definition gen_split_stores_out (c : wcc) (tt : wtile_v) (vs : list nat) : M unit :=
  mfor 64 (fun i =>
    r <- imm "arith.addi" (wt_row0w tt) (8 * ((i / 2) mod 2)) ;;
    cl <- imm "arith.addi" (wt_col0q tt) (epi_col i) ;;
    rk <- cmp ULt idx r (wc_rows c) ;; ck <- cmpimm ULt cl (wc_n c) ;; ok <- bin "arith.andi" i1t rk ck ;;
    o <- imm "arith.muli" r (wc_n c) ;; ix <- ib "arith.addi" o cl ;;
    emit (AsyncLocalIf (vreg ok) (gstore c (nth i vs 0) ix))).

Definition gen_split_fallback (c : wcc) (iv : winit) (tt : wtile_v) : M unit :=
  j <- fresh ;;
  bd <- region (
    frow <- ib "arith.addi" (wt_row0 tt) j ;; fcol <- ib "arith.addi" (wt_col0 tt) (wi_tid iv) ;;
    fr1 <- cmp ULt idx frow (wc_rows c) ;; fc1 <- cmpimm ULt fcol (wc_n c) ;; fok <- bin "arith.andi" i1t fr1 fc1 ;;
    frs <- sel idx fok frow (wi_c0 iv) ;; fcs <- sel idx fok fcol (wi_c0 iv) ;;
    fab <- imm "arith.muli" frs (wc_p c) ;;
    fbb <- (if wc_bt c then imm "arith.muli" fcs (wc_q c) else ret fcs) ;;
    fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
    inner <- region (
      fai <- ib "arith.addi" fab fk ;;
      fbi <- (if wc_bt c then ib "arith.addi" fbb fk
              else fbk <- imm "arith.muli" fk (wc_n c) ;; ib "arith.addi" fbk fcs) ;;
      fav <- op1 "memref.load" f32t [(wc_a c, wc_aty c); (fai, idx)] [] ;;
      fbv <- op1 "memref.load" f32t [(wc_b c, wc_bty c); (fbi, idx)] [] ;;
      faw <- op1 "arith.bitcast" i32t [(fav, f32t)] [] ;; fbw <- op1 "arith.bitcast" i32t [(fbv, f32t)] [] ;;
      fah <- gen_rna iv faw ;; fbh <- gen_rna iv fbw ;;
      fad <- bin "arith.subf" f32t fav fah ;; fbd <- bin "arith.subf" f32t fbv fbh ;;
      fadw <- op1 "arith.bitcast" i32t [(fad, f32t)] [] ;; fbdw <- op1 "arith.bitcast" i32t [(fbd, f32t)] [] ;;
      fal <- gen_rna iv fadw ;; fbl <- gen_rna iv fbdw ;;
      ft1 <- op1 "math.fma" f32t [(fal, f32t); (fbh, f32t); (facc, f32t)] [] ;;
      ft2 <- op1 "math.fma" f32t [(fah, f32t); (fbl, f32t); (ft1, f32t)] [] ;;
      op1 "math.fma" f32t [(fah, f32t); (fbh, f32t); (ft2, f32t)] []) ;;
    emit (AsyncFor (vreg fk) "%c0"%string (vreg (wc_count c)) "%c1"%string
            [LaAcc facc (wi_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
    fgo <- imm "arith.muli" frow (wc_n c) ;; fgi <- ib "arith.addi" fgo fcol ;;
    emit (AsyncLocalIf (vreg fok) (gstore c fsum fgi))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg (wi_c64 iv)) "%c1"%string [] (snd bd)).

(** ** Tile and kernel *)
Definition gen_wsptile (c : wcc) (siv : wspinit) (tile : nat) : M wsptile :=
  let iv := wsi_base siv in
  pre <- region (gen_tile_origin c iv tile) ;;
  let tt := fst pre in
  (* Promotion group loop: grp in 0 .. ngrp, carrying main_0..63 (f32) and g_grp (i1) *)
  grp <- fresh ;;
  main_args <- mmap (fun _ => fresh) (seq 0 64) ;;
  main_outs <- mmap (fun _ => fresh) (seq 0 64) ;;
  g_arg <- fresh ;; g_out <- fresh ;;
  gpre <- region (
    w0 <- imm "arith.muli" grp 16 ;;
    wlim <- imm "arith.addi" w0 16 ;;
    wend <- ib "arith.minui" wlim (wsi_nwins siv) ;;
    cnt <- ib "arith.subi" wend w0 ;;
    mgrp <- imm "arith.subi" cnt 1 ;;
    a0 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg a0) 128 (wc_group c))) ;;;
    r0 <- gen_split_window c iv tt w0 g_arg ;;
    ret (w0, mgrp, a0, r0)) ;;
  let w0 := fst (fst (fst (fst gpre))) in
  let mgrp := snd (fst (fst (fst gpre))) in
  let acc0 := snd (fst (fst gpre)) in
  let ws0 := snd (fst gpre) in
  gr0 <- gen_stores c iv 0 (fst ws0) ;;
  (* Inner window loop: w in 0 .. mgrp *)
  w <- fresh ;; acca <- fresh ;; accn <- fresh ;; acco <- fresh ;; ga <- fresh ;; go <- fresh ;;
  iss <- gen_split_issue c acca accn ;;
  mid <- region (
    w_plus <- ib "arith.addi" w0 w ;;
    w_next <- imm "arith.addi" w_plus 1 ;;
    gen_split_window c iv tt w_next ga) ;;
  let ws1 := fst (fst mid) in let gn := snd (fst mid) in
  rf <- gen_stores c iv 1 ws1 ;;
  let wargs := [LaWgAcc (vreg acca) (vreg acc0) (vreg accn) (vreg acco) 128 (wc_group c);
                LaAcc ga (snd ws0) gn go i1t] in
  l1 <- fresh ;; gliss <- gen_split_issue c acco l1 ;;
  (* Promotion: read l1 -> d0..63, fma(1.0, d_i, main_arg_i) -> main_nx_i, andi go true -> g_nx *)
  prom <- region (
    ds <- mmap (fun _ => fresh) (seq 0 64) ;;
    (match ds with
     | [] => ret Datatypes.tt
     | d0 :: dr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg l1) 128 (wc_group c) d0 dr))
     end) ;;;
    mns <- mmap (fun dm =>
      op1 "math.fma" f32t [(wsi_fone siv, f32t); (fst dm, f32t); (snd dm, f32t)] []) (combine ds main_args) ;;
    gnx <- bin "arith.andi" i1t go (wi_true iv) ;;
    ret (mns, gnx)) ;;
  let main_nxs := fst (fst prom) in let g_nx := snd (fst prom) in
  let gargs :=
    map (fun t => LaAcc (fst (fst t)) (wi_fz iv) (snd (fst t)) (snd t) f32t)
        (combine (combine main_args main_nxs) main_outs) ++
    [LaAcc g_arg (wi_true iv) g_nx g_out i1t] in
  vn <- tagq ;; vr <- tagq ;;
  ep <- region (
    th <- region (gen_split_stores_out c tt main_outs) ;;
    el <- region (gen_split_fallback c iv tt) ;;
    emit (AsyncBranchIf vr (snd th) (Some (snd el)))) ;;
  ret (mk_wsptile (snd pre) (vreg grp) (vreg (wsi_ngrp siv)) gargs
         (snd gpre) gr0 (mk_wseg (vreg w) (vreg mgrp) wargs iss (snd mid) rf)
         gliss AsyncSkip (snd prom) vn (vreg g_out) vr (snd ep)).

Definition gen_wspkernel (c : wcc) : M wspkernel :=
  ini <- region (gen_wspinit c) ;;
  let siv := fst ini in let iv := wsi_base siv in
  tile <- fresh ;;
  t <- gen_wsptile c siv tile ;;
  ret (mk_wspkernel (snd ini) (vreg tile) (vreg (wi_bid iv)) (vreg (wi_tiles iv)) (vreg (wi_grid iv)) t).

Definition wspc_kernel (c : wcc) : wspkernel := fst (gen_wspkernel c (mk_gst (S (wc_first c)) [])).

(** ** Gate and one-role soundness *)
Definition wspc_uc (k : wspkernel) : list string :=
  stmt_branch_conds (wsp_prog_stmt wc_vb k).

Definition wspc_gate (c : wcc) (k : wspkernel) : bool :=
  wc_desc_okb wc_plan &&
  wsp_gate wc_rs wc_ob wc_vb [wc_group c] wc_threads (wspc_uc k) (wc_sig c) wc_plan k.

Theorem wspc_gate_one_role : forall c k, wspc_gate c k = true ->
  forall bo tc,
    bridge_safe (wst0 (wn wc_rs wc_ob wc_vb)) (solo (wsp_trace wc_rs wc_vb bo tc k)) /\
    thread_settled (wsp_trace wc_rs wc_vb bo tc k).
Proof.
  intros c k H. apply andb_prop in H as [_ H].
  exact (wsp_gate_one_role wc_rs wc_ob wc_vb [wc_group c] wc_threads (wspc_uc k) (wc_sig c) wc_plan k H).
Qed.

(** ** Printed body *)
Definition wspc_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : wspkernel) : string :=
  ext_preamble wc_rs wc_threads wc_plan ind (ext_validator_prog (wsp_prog_stmt wc_vb k)) (wsp_init k) ++
  wc_desc_lines ind ++
  print_wspk (ext_kernel_hook rp rt wc_rs) wc_vb ind k.
