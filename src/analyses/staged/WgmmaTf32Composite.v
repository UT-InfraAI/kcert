(** * The [WgmmaTf32Gemm] composite term (KCert #1697, review 038 S1, review 040 (A), review 041)

    [wc_kernel cfg] builds the plain-load TF32 [wgmma] GEMM kernel of emit/WgmmaTf32GemmPrinter.v
    ([wg_native_body]) as a [wkernel] (AsyncWgmmaKernel.v) for the configuration the composite covers: a row-major A,
    a row-major (NN) B, no batch and no mask; one warpgroup (128 threads) per [64 x 128] output tile, persistent over
    tiles; K padded in front to [D = 32 max(1, ceil(kact/32))] positions.

    The term is the legacy kernel with these differences:
    - the operand buffer is four rings of depth 2 (review 040 (A)): slot [(b, h)] holds slice [b mod 2] of operand A
      ([b < 2]) or B of window (half stage) [h], a K-major SW32 tile (rows of 8 words; the 16-byte chunk index xor
      bit 2 of the row), so each [wgmma] reads one whole slot from its start (P3b);
    - a window is a half stage of 16 K positions: the window loop issues window [w] and stages window [w + 1]; the
      last window is peeled (the legacy chunk loop's two halves, unrolled into windows);
    - the staging map: A word [(s, q)] of a window is row [tid / 8 + 16 q], K position [8 s + tid mod 8]; B word
      [(s, q)] is column [tid mod 16 + 16 q], K position [8 s + tid / 16]; each thread's words of one slot are one
      [NvvmSmemStoreN] whose lines ([q]) are the constant 512-byte row groups [512 q] (the CpAsyncN guardrails);
    - a load selects its index (0 outside) and its value (+0 outside) instead of branching;
    - the accumulator is an [LaWgAcc] carry, zeroed by [NvvmWgmmaAccZero] and read by [NvvmWgmmaAccRead] after
      [wgmma.wait_group 0] (review 041 D1); the guard is an [i1] [LaAcc] carry;
    - the vote is the flag-bank vote ([NvvmVoteStore] / [NvvmVoteRead]) on a bank of depth 1;
    - the fallback recomputes output [(row0 + j, col0 + tid)] for [j < 64] with in-range operand indices (row and
      column 0 outside), storing only in-range outputs.

    Everything here is the term; its checks are [wc_gate] ([wk_gate]) and the one-role theorem is
    [wc_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import EpochState EpochStep Tf32MmaContraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncWgmmaOneRole AsyncWgmmaKernel AsyncGenMonad.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** The configuration *)
Record wcc : Type := mk_wcc {
  wc_a : nat; wc_b : nat; wc_c : nat; wc_rows : nat; wc_count : nat;
  wc_aty : normalized_type; wc_bty : normalized_type; wc_cty : normalized_type;
  wc_atext : string; wc_btext : string; wc_ctext : string;
  wc_n : nat; wc_p : nat; wc_q : nat; wc_bt : bool; wc_grid : nat;
  wc_first : nat }.     (* the accumulator's register group; fresh value numbers start after it *)

Definition wc_group (c : wcc) : nat := wc_first c.
Definition wc_tn (c : wcc) : nat := (wc_n c + 127) / 128.
Definition wc_slot_bytes : nat := 4096.

(** ** The values computed once per CTA *)
Record winit : Type := mk_winit {
  wi_c0 : nat; wi_tid : nat; wi_bid : nat; wi_true : nat; wi_fz : nat;
  wi_wmag : nat; wi_winf : nat; wi_whalf : nat; wi_wkeep : nat; wi_wnan : nat; wi_wlim : nat; wi_wnorm : nat;
  wi_wzero : nat;
  wi_t8 : nat; wi_l8 : nat; wi_aoff : nat;          (* A: row group, K position, store offset (bytes, i64) *)
  wi_bk : nat; wi_bn : nat; wi_boff : nat;          (* B: K position, column, store offset (bytes, i64) *)
  wi_pad : nat; wi_m : nat; wi_tiles : nat; wi_grid : nat; wi_c64 : nat;
  wi_w16g : nat; wi_q2 : nat }.

Definition gen_init (c : wcc) : M winit :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  tru <- cmp Eq idx c0 c0 ;; fz <- kf32z ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; whalf <- kconst i32t 4096 ;;
  wkeep <- kconst i32t (-8192) ;; wnan <- kconst i32t 2143289344 ;; wlim <- kconst i32t tc_limit ;;
  wnorm <- kconst i32t 8388608 ;; wzero <- kconst i32t 0 ;;
  (* A: byte [4 (8 (tid / 8) + 4 ((tid mod 8) / 4 xor (tid / 32) mod 2) + tid mod 4)] of row group [q] *)
  t8 <- imm "arith.divui" tid 8 ;; l8 <- imm "arith.remui" tid 8 ;; l4 <- imm "arith.remui" tid 4 ;;
  k4 <- imm "arith.divui" l8 4 ;; t8b <- imm "arith.divui" t8 4 ;; t8s <- imm "arith.remui" t8b 2 ;;
  ach <- ib "arith.xori" k4 t8s ;; acw <- imm "arith.muli" ach 4 ;; ar8 <- imm "arith.muli" t8 8 ;;
  aw0 <- ib "arith.addi" ar8 acw ;; aw <- ib "arith.addi" aw0 l4 ;; awb <- imm "arith.muli" aw 4 ;;
  aoff <- icast awb i64t ;;
  (* B: byte [32 (tid mod 16) + 16 ((tid / 16) / 4 xor (tid mod 16) / 4 mod 2) + 4 ((tid / 16) mod 4)] *)
  bk <- imm "arith.divui" tid 16 ;; bn <- imm "arith.remui" tid 16 ;;
  bq <- imm "arith.divui" bn 4 ;; bs <- imm "arith.remui" bq 2 ;; bc <- imm "arith.divui" bk 4 ;;
  bch <- ib "arith.xori" bc bs ;; bcw <- imm "arith.muli" bch 16 ;; bnr <- imm "arith.muli" bn 32 ;;
  bo0 <- ib "arith.addi" bnr bcw ;; bk4 <- imm "arith.remui" bk 4 ;; bkw <- imm "arith.muli" bk4 4 ;;
  bo <- ib "arith.addi" bo0 bkw ;; boff <- icast bo i64t ;;
  (* the K geometry and the tile count *)
  kp <- imm "arith.addi" (wc_count c) 31 ;; nck0 <- imm "arith.divui" kp 32 ;; nck <- imm "arith.maxui" nck0 1 ;;
  depth <- imm "arith.muli" nck 32 ;; pad <- ib "arith.subi" depth (wc_count c) ;;
  nwin <- imm "arith.muli" nck 2 ;; m <- imm "arith.subi" nwin 1 ;;
  rows1 <- imm "arith.addi" (wc_rows c) 63 ;; trows <- imm "arith.divui" rows1 64 ;;
  tiles <- imm "arith.muli" trows (wc_tn c) ;; cgrid <- kidx (wc_grid c) ;; c64 <- kidx 64 ;;
  (* the epilogue: register [i] of the thread is row [16 warp + lane / 4 + 8 ((i / 2) mod 2)] *)
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; q <- imm "arith.remui" lane 4 ;;
  w16 <- imm "arith.muli" warp 16 ;; w16g <- ib "arith.addi" w16 g ;; q2 <- imm "arith.muli" q 2 ;;
  ret (mk_winit c0 tid bid tru fz wmag winf whalf wkeep wnan wlim wnorm wzero t8 l8 aoff bk bn boff
         pad m tiles cgrid c64 w16g q2).

(** ** The values of one tile *)
Record wtile_v : Type := mk_wtile_v {
  wt_row0 : nat; wt_col0 : nat; wt_ain : list nat; wt_arb : list nat; wt_bin : list nat; wt_bcol : list nat;
  wt_row0w : nat; wt_col0q : nat }.

Definition gen_tile_origin (c : wcc) (iv : winit) (tile : nat) : M wtile_v :=
  tr <- imm "arith.divui" tile (wc_tn c) ;; tcn <- imm "arith.remui" tile (wc_tn c) ;;
  row0 <- imm "arith.muli" tr 64 ;; col0 <- imm "arith.muli" tcn 128 ;;
  rt8 <- ib "arith.addi" row0 (wi_t8 iv) ;;
  ar <- mmap (fun q =>
    arow <- imm "arith.addi" rt8 (16 * q) ;; ain <- cmp ULt idx arow (wc_rows c) ;;
    arb <- imm "arith.muli" arow (wc_p c) ;; ret (ain, arb)) (seq 0 4) ;;
  br <- (if wc_bt c then
    ct8 <- ib "arith.addi" col0 (wi_t8 iv) ;;
    mmap (fun q =>
      bcol <- imm "arith.addi" ct8 (16 * q) ;; bin <- cmpimm ULt bcol (wc_n c) ;;
      bcb <- imm "arith.muli" bcol (wc_q c) ;; ret (bin, bcb)) (seq 0 8)
  else
    cbn0 <- ib "arith.addi" col0 (wi_bn iv) ;;
    mmap (fun q =>
      bcol <- imm "arith.addi" cbn0 (16 * q) ;; bin <- cmpimm ULt bcol (wc_n c) ;; ret (bin, bcol)) (seq 0 8)) ;;
  row0w <- ib "arith.addi" row0 (wi_w16g iv) ;; col0q <- ib "arith.addi" col0 (wi_q2 iv) ;;
  ret (mk_wtile_v row0 col0 (map fst ar) (map snd ar) (map fst br) (map snd br) row0w col0q).

(** ** One staged word: the selected load, the [tf32-rna/v1] rounding and the machine guard folded from [gin] *)
Definition gen_word (c : wcc) (iv : winit) (view : nat) (vty : normalized_type) (inside src gin : nat) : M (nat * nat) :=
  tb <- region (
    f <- op1 "memref.load" f32t [(view, vty); (src, idx)] [] ;;
    op1 "arith.bitcast" i32t [(f, f32t)] []) ;;
  x <- fresh ;;
  emit (AsyncBranchIfV (vreg inside) [mk_br_res (fst tb) (wi_wzero iv) x i32t] (snd tb) AsyncSkip) ;;;
  mg <- bin "arith.andi" i32t x (wi_wmag iv) ;; n <- cmp UGt i32t mg (wi_winf iv) ;;
  a <- bin "arith.addi" i32t x (wi_whalf iv) ;; k <- bin "arith.andi" i32t a (wi_wkeep iv) ;;
  r <- sel i32t n (wi_wnan iv) k ;;
  sm <- cmp ULt i32t mg (wi_wlim iv) ;; rm <- bin "arith.andi" i32t r (wi_wmag iv) ;;
  nz <- cmp Ne i32t rm (wi_wzero iv) ;; lo <- cmp ULt i32t rm (wi_wnorm iv) ;;
  sb <- bin "arith.andi" i1t nz lo ;; ns <- bin "arith.xori" i1t sb (wi_true iv) ;;
  ok <- bin "arith.andi" i1t sm ns ;; gg <- bin "arith.andi" i1t gin ok ;;
  ret (r, gg).

Fixpoint mfold {A B : Type} (f : A -> B -> M (nat * B)) (l : list A) (b : B) : M (list nat * B) :=
  match l with
  | [] => ret ([], b)
  | x :: r => p <- f x b ;; q <- mfold f r (snd p) ;; ret (fst p :: fst q, snd q)
  end.

(** The words of one slot of window [kb / 16] ([kb] its first K position): A slice [s] (rows [tid / 8 + 16 q],
    K position [kb + 8 s + tid mod 8]) or B slice [s] (columns [tid mod 16 + 16 q], K position
    [kb + 8 s + tid / 16]); the guard from [g]. *)
Definition gen_slice_a (c : wcc) (iv : winit) (tt : wtile_v) (kb s g : nat) : M (list nat * nat) :=
  ks <- imm "arith.addi" kb (8 * s) ;; ka <- ib "arith.addi" ks (wi_l8 iv) ;;
  ap <- cmp UGe idx ka (wi_pad iv) ;; ar <- ib "arith.subi" ka (wi_pad iv) ;;
  mfold (fun q g1 =>
    ins <- bin "arith.andi" i1t (nth q (wt_ain tt) 0) ap ;; src <- ib "arith.addi" (nth q (wt_arb tt) 0) ar ;;
    gen_word c iv (wc_a c) (wc_aty c) ins src g1) (seq 0 4) g.

Definition gen_slice_b (c : wcc) (iv : winit) (tt : wtile_v) (kb s g : nat) : M (list nat * nat) :=
  if wc_bt c then
    ks <- imm "arith.addi" kb (8 * s) ;; ka <- ib "arith.addi" ks (wi_l8 iv) ;;
    bp <- cmp UGe idx ka (wi_pad iv) ;; br <- ib "arith.subi" ka (wi_pad iv) ;;
    mfold (fun q g1 =>
      ins <- bin "arith.andi" i1t (nth q (wt_bin tt) 0) bp ;; src <- ib "arith.addi" (nth q (wt_bcol tt) 0) br ;;
      gen_word c iv (wc_b c) (wc_bty c) ins src g1) (seq 0 8) g
  else
    ks <- imm "arith.addi" kb (8 * s) ;; kk <- ib "arith.addi" ks (wi_bk iv) ;;
    bp <- cmp UGe idx kk (wi_pad iv) ;; bj <- ib "arith.subi" kk (wi_pad iv) ;; bjn <- imm "arith.muli" bj (wc_n c) ;;
    mfold (fun q g1 =>
      ins <- bin "arith.andi" i1t (nth q (wt_bin tt) 0) bp ;; src <- ib "arith.addi" bjn (nth q (wt_bcol tt) 0) ;;
      gen_word c iv (wc_b c) (wc_bty c) ins src g1) (seq 0 8) g.

(** The words of window [w], per slot ([A0; A1; B0; B1]), and the guard from [gin]. *)
Definition gen_window (c : wcc) (iv : winit) (tt : wtile_v) (w gin : nat) : M (list (list nat) * nat) :=
  kb <- imm "arith.muli" w 16 ;;
  a0 <- gen_slice_a c iv tt kb 0 gin ;; a1 <- gen_slice_a c iv tt kb 1 (snd a0) ;;
  b0 <- gen_slice_b c iv tt kb 0 (snd a1) ;; b1 <- gen_slice_b c iv tt kb 1 (snd b0) ;;
  ret ([fst a0; fst a1; fst b0; fst b1], snd b1).

(** ** Stores and instructions *)
(** The store of slot buffer [b] at stage [d]: word [q] at row group [q] (bytes [512 q, 512 q + 512)) at the
    thread's offset. *)
Definition sline (off q : nat) : cp_line := mk_cp_line (vreg off) (512 * q) 512 ""%string 4 None [].

Definition gen_store (c : wcc) (iv : winit) (b d : nat) (ws : list nat) : M async_mlir_stmt :=
  tg <- tagq ;;
  let off := if Nat.ltb b 2 || wc_bt c then wi_aoff iv else wi_boff iv in
  let lines := map (fun qv => (snd qv, sline off (fst qv))) (combine (seq 0 (List.length ws)) ws) in
  ret (match lines with
       | [] => AsyncSkip
       | l0 :: ls => AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref b d) l0 ls)
       end).

Definition gen_stores (c : wcc) (iv : winit) (d : nat) (wss : list (list nat)) : M async_mlir_stmt :=
  sts <- mmap (fun bw => gen_store c iv (fst bw) d (snd bw)) (combine (seq 0 4) wss) ;;
  ret (async_seq sts).

(** The two instructions of a window at stage 0 from the accumulator [acc]: slice 0 then slice 1, into [dst]. *)
Definition wmma (c : wcc) (s : nat) (dst acc : nat) : async_mlir_stmt :=
  AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref_raw (vreg dst) (vreg acc) (wc_group c))
               (mk_wgmma_desc_ref s 0) (mk_wgmma_desc_ref (2 + s) 0) 64 128 8 1%Z 1%Z 1%Z).
Definition gen_issue (c : wcc) (acc dst : nat) : M async_mlir_stmt :=
  w0 <- fresh ;; ret (AsyncSeq (wmma c 0 w0 acc) (wmma c 1 dst w0)).

(** ** The epilogue *)
Definition epi_col (i : nat) : nat := 8 * (i / 4) + i mod 2.

Definition gstore (c : wcc) (v ix : nat) : async_mlir_stmt :=
  AsyncPrim (mkp "memref.store" [(v, f32t); (wc_c c, wc_cty c); (ix, idx)] [] []).

(** Register [i] of the accumulator [acc] is output [(row0w + 8 ((i / 2) mod 2), col0q + epi_col i)]. *)
Definition gen_stores_out (c : wcc) (iv : winit) (tt : wtile_v) (acc : nat) : M unit :=
  vs <- mmap (fun _ => fresh) (seq 0 64) ;;
  (match vs with
   | [] => ret Datatypes.tt
   | v0 :: vr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc) 128 (wc_group c) v0 vr))
   end) ;;;
  mfor 64 (fun i =>
    r <- imm "arith.addi" (wt_row0w tt) (8 * ((i / 2) mod 2)) ;; cl <- imm "arith.addi" (wt_col0q tt) (epi_col i) ;;
    rk <- cmp ULt idx r (wc_rows c) ;; ck <- cmpimm ULt cl (wc_n c) ;; ok <- bin "arith.andi" i1t rk ck ;;
    o <- imm "arith.muli" r (wc_n c) ;; ix <- ib "arith.addi" o cl ;;
    emit (AsyncLocalIf (vreg ok) (gstore c (nth i vs 0) ix))).

(** The [tf32-rna/v1] graph of a raw word, as an [f32]. *)
Definition gen_rna (iv : winit) (w : nat) : M nat :=
  mg <- bin "arith.andi" i32t w (wi_wmag iv) ;; n <- cmp UGt i32t mg (wi_winf iv) ;;
  a <- bin "arith.addi" i32t w (wi_whalf iv) ;; k <- bin "arith.andi" i32t a (wi_wkeep iv) ;;
  s <- sel i32t n (wi_wnan iv) k ;; op1 "arith.bitcast" f32t [(s, i32t)] [].

(** The exact fallback: output [(row0 + j, col0 + tid)] for [j < 64], one FMA per K position from [+0]. *)
Definition gen_fallback (c : wcc) (iv : winit) (tt : wtile_v) : M unit :=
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
      far <- gen_rna iv faw ;; fbr <- gen_rna iv fbw ;;
      op1 "math.fma" f32t [(far, f32t); (fbr, f32t); (facc, f32t)] []) ;;
    emit (AsyncFor (vreg fk) "%c0"%string (vreg (wc_count c)) "%c1"%string
            [LaAcc facc (wi_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
    fgo <- imm "arith.muli" frow (wc_n c) ;; fgi <- ib "arith.addi" fgo fcol ;;
    emit (AsyncLocalIf (vreg fok) (gstore c fsum fgi))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg (wi_c64 iv)) "%c1"%string [] (snd bd)).

(** ** The tile *)
Definition gen_tile (c : wcc) (iv : winit) (tile : nat) : M wktile :=
  pre <- region (
    tv <- gen_tile_origin c iv tile ;;
    a0 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg a0) 128 (wc_group c))) ;;;
    r <- gen_window c iv tv (wi_c0 iv) (wi_true iv) ;;
    ret (tv, a0, r)) ;;
  let tt := fst (fst (fst pre)) in let acc0 := snd (fst (fst pre)) in let ws0 := snd (fst pre) in
  r0 <- gen_stores c iv 0 (fst ws0) ;;
  (* the window loop: issue window [w], stage window [w + 1] *)
  w <- fresh ;; acca <- fresh ;; accn <- fresh ;; acco <- fresh ;; ga <- fresh ;; go <- fresh ;;
  iss <- gen_issue c acca accn ;;
  mid <- region (w1 <- imm "arith.addi" w 1 ;; gen_window c iv tt w1 ga) ;;
  let ws1 := fst (fst mid) in let gn := snd (fst mid) in
  rf <- gen_stores c iv 1 ws1 ;;
  let args := [LaWgAcc (vreg acca) (vreg acc0) (vreg accn) (vreg acco) 128 (wc_group c); LaAcc ga (snd ws0) gn go i1t] in
  (* the last window *)
  l1 <- fresh ;; liss <- gen_issue c acco l1 ;;
  vn <- tagq ;; vr <- tagq ;;
  ep <- region (
    th <- region (gen_stores_out c iv tt l1) ;;
    el <- region (gen_fallback c iv tt) ;;
    emit (AsyncBranchIf vr (snd th) (Some (snd el)))) ;;
  ret (mk_wktile (snd pre) r0 (mk_wseg (vreg w) (vreg (wi_m iv)) args iss (snd mid) rf)
         liss AsyncSkip vn (vreg go) vr (snd ep)).

Definition gen_kernel (c : wcc) : M wkernel :=
  ini <- region (gen_init c) ;;
  let iv := fst ini in
  tile <- fresh ;;
  t <- gen_tile c iv tile ;;
  ret (mk_wkernel (snd ini) (vreg tile) (vreg (wi_bid iv)) (vreg (wi_tiles iv)) (vreg (wi_grid iv)) t).

Definition wc_kernel (c : wcc) : wkernel := fst (gen_kernel c (mk_gst (S (wc_first c)) [])).

(** ** The checks *)
Definition wc_ob : list nat := [0; 1; 2; 3].
Definition wc_vb : nat := 4.
Definition wc_rs : ring_spec :=
  mk_ring_spec [0] 2 (fun b => if Nat.ltb b 4 then 2 else 1) (fun b => 2 * b) 1 false (fun _ => false) (fun _ => 1).
Definition wc_threads : role_id -> nat := fun _ => 128.
Definition wc_plan : smem_plan :=
  mk_smem_plan (map (fun b => mk_smem_region b (2 * b * wc_slot_bytes) wc_slot_bytes) wc_ob ++
                [mk_smem_region wc_vb (8 * wc_slot_bytes) wc_slot_bytes])
    (9 * wc_slot_bytes) (9 * wc_slot_bytes + 1056).

Definition wc_sig (c : wcc) : list (string * string) :=
  [(vreg (wc_a c), wc_atext c); (vreg (wc_b c), wc_btext c); (vreg (wc_c c), wc_ctext c);
   (vreg (wc_rows c), "index"); (vreg (wc_count c), "index")]%string.

(** Every branch the term prints is on a block-uniform value: the vote's decision (the declared uniform conditions
    of the extension, docs/TRUST_BOUNDARY.md). *)
Definition wc_uc (k : wkernel) : list string := stmt_branch_conds (wk_prog wc_vb k).

(** Review 041 D2: the printed descriptor fields.  [%kc_desc_base] is the SW32 descriptor of the aligned base
    ([wc_desc_hi]: layout 3 in bits 62-63, stride byte offset 256 (16 in bits 32-45), leading byte offset 1 in bits
    16-29) with start address [(addr & 0x3FFFF) >> 4]; [%kc_desc_stride] is the slot size over 16. *)
Definition wc_desc_hi : Z := (3 * 2 ^ 62 + 16 * 2 ^ 32 + 2 ^ 16)%Z.
Definition wc_desc_stride : nat := wc_slot_bytes / 16.
Definition wc_desc_okb (plan : smem_plan) : bool :=
  Nat.eqb (ext_uniform_sb plan) wc_slot_bytes && Nat.eqb wc_desc_stride 256 && Nat.ltb (sp_smem_bytes plan) 262144 &&
  Z.eqb (Z.shiftr wc_desc_hi 62) 3 && Z.eqb (Z.land (Z.shiftr wc_desc_hi 32) 16383) 16 &&
  Z.eqb (Z.land (Z.shiftr wc_desc_hi 16) 16383) 1 && Z.eqb (Z.land wc_desc_hi 16383) 0.

Definition wc_gate (c : wcc) (k : wkernel) : bool :=
  wc_desc_okb wc_plan && wk_gate wc_rs wc_threads (wc_uc k) (wc_sig c) wc_plan wc_ob wc_vb [wc_group c] k.

Theorem wc_gate_one_role : forall c k, wc_gate c k = true ->
  forall bo tc, bridge_safe (wst0 (wn wc_rs wc_ob wc_vb)) (solo (wk_trace wc_rs wc_vb bo tc k)) /\
                thread_settled (wk_trace wc_rs wc_vb bo tc k).
Proof.
  intros c k H. apply andb_prop in H as [_ H].
  exact (wk_gate_one_role wc_rs wc_threads (wc_uc k) (wc_sig c) wc_plan wc_ob wc_vb [wc_group c] k H).
Qed.

(** ** The printed kernel

    [print_wk] prints the initialisation outside every loop context, then the tile loop
    [scf.for tiv = tlo to tup step tst]: the tile's schedule block from window position [%c0] ([print_sb]) and its end
    ([wt_fin]: [wait_group 0], the vote, the epilogue) at position [%c0] (the vote bank has depth 1). *)
Section WkPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.
Variable vb : nat.

Definition print_wk (ind : string) (k : wkernel) : string :=
  print_async_mlir_stmt_with h None ind (wk_init k) ++
  ind ++ "scf.for " ++ wk_tiv k ++ " = " ++ wk_tlo k ++ " to " ++ wk_tup k ++ " step " ++ wk_tst k ++ " {" ++ nvvm_newline ++
  fst (print_sb h (ind ++ "  ") "%c0" (wt_sblock (wk_tile k))) ++
  print_at h (ind ++ "  ") "%c0" (wt_fin vb (wk_tile k)) ++
  ind ++ "}" ++ nvvm_newline.
End WkPrint.

(** Review 041 D2: the prelude lines that define the descriptor fields from the aligned base [%kc_dsm_al]
    (docs/TRUST_BOUNDARY.md, the async-composite section). [wc_desc_hi_i64] is [wc_desc_hi] as a signed [i64]. *)
Definition wc_desc_hi_i64 : Z := (wc_desc_hi - 2 ^ 64)%Z.
Definition wc_desc_lines (ind : string) : string :=
  (ind ++ "%kc_desc_mask = arith.constant 262143 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_lo = arith.andi %kc_dsm_al, %kc_desc_mask : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_c4 = arith.constant 4 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_addr = arith.shrui %kc_desc_lo, %kc_desc_c4 : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_hi = arith.constant " ++ nvvm_Z wc_desc_hi_i64 ++ " : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_base = arith.ori %kc_desc_hi, %kc_desc_addr : i64" ++ nvvm_newline ++
   ind ++ "%kc_desc_stride = arith.constant " ++ nvvm_nat wc_desc_stride ++ " : i64" ++ nvvm_newline)%string.

Lemma wc_desc_hi_i64_wraps : (wc_desc_hi_i64 mod 2 ^ 64 = wc_desc_hi /\ - 2 ^ 63 <= wc_desc_hi_i64 < 0)%Z.
Proof. split; [vm_compute; reflexivity|split; [vm_compute; discriminate|vm_compute; reflexivity]]. Qed.

(** The body: the extension preamble of the validator view, the descriptor lines and the kernel. *)
Definition wc_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : wkernel) : string :=
  ext_preamble wc_rs wc_threads wc_plan ind (ext_validator_prog (wk_prog wc_vb k)) (wk_init k) ++
  wc_desc_lines ind ++
  print_wk (ext_kernel_hook rp rt wc_rs) wc_vb ind k.
