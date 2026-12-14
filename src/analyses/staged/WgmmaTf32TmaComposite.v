(** * The TMA-staged TF32 [wgmma] GEMM composite term (KCert #1706 Wave 3, Review 046 Option S)

    [wtc_kernel cfg] builds the TMA-staged TF32 [wgmma] GEMM kernel of emit/WgmmaTf32GemmPrinter.v
    ([wg_tma_native_body]) as a [wtmkernel] (AsyncWgmmaTmaKernel.v) under the Review 046 Option S
    one-role schedule:
    - 8 operand buffers of depth 1 (4096 B each, SW32): [ob0 = [0;1;2;3]] for half 0 and
      [ob1 = [4;5;6;7]] for half 1, so each [wgmma] reads a whole 4096 B slot from its start;
    - 2 TMA staging buffers of depth 1: [sa = 8] (5120 B, 64 x 20 FP32 words) and
      [sb = 9] (8192 B NN: 16 x 128 FP32 words, or 10240 B TN: 128 x 20 FP32 words);
    - 1 vote bank of depth 1: [vb = 10] (128 B) and 1 mbarrier ([mbar 0], parity alternates
      false/true per half-stage, even count [2 * nck] per tile);
    - Both row-major (NN, [wtc_bt = false]) and transposed (TN, [wtc_bt = true]) B are covered;
    - Option S issues the next half's TMA copy strictly after the barrier following the previous
      half's staging reads, so [wtm_gate_one_role] establishes [bridge_safe /\ thread_settled]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import EpochState EpochStep Tf32MmaContraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncWgmmaOneRole AsyncWgmmaKernel
  AsyncWgmmaTmaOneRole AsyncWgmmaTmaKernel AsyncGenMonad WgmmaTf32Composite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Configuration *)
Record wtcc : Type := mk_wtcc {
  wtc_a : nat; wtc_b : nat; wtc_c : nat; wtc_rows : nat; wtc_count : nat;
  wtc_tma : nat; wtc_tmb : nat;
  wtc_aty : normalized_type; wtc_bty : normalized_type; wtc_cty : normalized_type;
  wtc_atext : string; wtc_btext : string; wtc_ctext : string;
  wtc_n : nat; wtc_p : nat; wtc_q : nat; wtc_bt : bool; wtc_grid : nat;
  wtc_first : nat }.

Definition wtc_group (c : wtcc) : nat := wtc_first c.
Definition wtc_tn (c : wtcc) : nat := (wtc_n c + 127) / 128.
Definition wtc_box_a : nat := 5120.
Definition wtc_box_b (bt : bool) : nat := if bt then 10240 else 8192.
Definition wtc_tx_bytes (bt : bool) : nat := wtc_box_a + wtc_box_b bt.

(** ** Buffers, ring spec and shared-memory plan *)
Definition wtc_ob0 : list nat := [0; 1; 2; 3].
Definition wtc_ob1 : list nat := [4; 5; 6; 7].
Definition wtc_sa : nat := 8.
Definition wtc_sb : nat := 9.
Definition wtc_vb : nat := 10.

Definition wtc_rs : ring_spec :=
  mk_ring_spec [0] 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 2).

Definition wtc_plan (bt : bool) : smem_plan :=
  let sb_bytes := wtc_box_b bt in
  let vb_off := 37888 + sb_bytes in
  let mbar_off := vb_off + 128 in
  mk_smem_plan
    (map (fun b => mk_smem_region b (b * wc_slot_bytes) wc_slot_bytes) (wtc_ob0 ++ wtc_ob1) ++
     [mk_smem_region wtc_sa 32768 wtc_box_a;
      mk_smem_region wtc_sb 37888 sb_bytes;
      mk_smem_region wtc_vb vb_off 128])
    mbar_off (mbar_off + 1032).

(** ** Per-CTA values *)
Record wtinit : Type := mk_wtinit {
  wti_c0 : nat; wti_tid : nat; wti_bid : nat; wti_true : nat; wti_fz : nat;
  wti_wmag : nat; wti_winf : nat; wti_whalf : nat; wti_wkeep : nat; wti_wnan : nat; wti_wlim : nat; wti_wnorm : nat;
  wti_wzero : nat;
  wti_tmap : nat; wti_tmbp : nat; wti_mticks : nat;
  wti_aoff : nat; wti_boff : nat;
  wti_ra0 : nat; wti_ra1 : nat; wti_rb : nat;
  wti_pad : nat; wti_sh : nat; wti_nck_m1 : nat; wti_tiles : nat; wti_grid : nat; wti_c64 : nat;
  wti_w16g : nat; wti_q2 : nat;
  wti_txi0 : nat; wti_tai0 : nat; wti_txi1 : nat; wti_tai1 : nat }.

Definition gen_tma_kcoords (pad sh k0 : nat) : M (nat * nat) :=
  tx <- ib "arith.subi" k0 pad ;;
  ta <- ib "arith.subi" tx sh ;;
  txi <- icast tx i32t ;;
  tai <- icast ta i32t ;;
  ret (txi, tai).

Definition gen_wtinit (c : wtcc) : M wtinit :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  tru <- cmp Eq idx c0 c0 ;; fz <- kf32z ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; whalf <- kconst i32t 4096 ;;
  wkeep <- kconst i32t (-8192) ;; wnan <- kconst i32t 2143289344 ;; wlim <- kconst i32t tc_limit ;;
  wnorm <- kconst i32t 8388608 ;; wzero <- kconst i32t 0 ;;
  mticks <- kconst i32t 10000000 ;;
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wtc_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wtc_tmb c))) ;;;
  (* SW32 store offsets (identical to WgmmaTf32Composite) *)
  t8 <- imm "arith.divui" tid 8 ;; l8 <- imm "arith.remui" tid 8 ;; l4 <- imm "arith.remui" tid 4 ;;
  k4 <- imm "arith.divui" l8 4 ;; t8b <- imm "arith.divui" t8 4 ;; t8s <- imm "arith.remui" t8b 2 ;;
  ach <- ib "arith.xori" k4 t8s ;; acw <- imm "arith.muli" ach 4 ;; ar8 <- imm "arith.muli" t8 8 ;;
  aw0 <- ib "arith.addi" ar8 acw ;; aw <- ib "arith.addi" aw0 l4 ;; awb <- imm "arith.muli" aw 4 ;;
  aoff <- icast awb i64t ;;
  bk <- imm "arith.divui" tid 16 ;; bn <- imm "arith.remui" tid 16 ;;
  bq <- imm "arith.divui" bn 4 ;; bs <- imm "arith.remui" bq 2 ;; bc <- imm "arith.divui" bk 4 ;;
  bch <- ib "arith.xori" bc bs ;; bcw <- imm "arith.muli" bch 16 ;; bnr <- imm "arith.muli" bn 32 ;;
  bo0 <- ib "arith.addi" bnr bcw ;; bk4 <- imm "arith.remui" bk 4 ;; bkw <- imm "arith.muli" bk4 4 ;;
  bo <- ib "arith.addi" bo0 bkw ;; boff <- icast bo i64t ;;
  (* K geometry, front padding and box shift sh = (4 - pad mod 4) mod 4 *)
  kp <- imm "arith.addi" (wtc_count c) 31 ;; nck0 <- imm "arith.divui" kp 32 ;; nck <- imm "arith.maxui" nck0 1 ;;
  depth <- imm "arith.muli" nck 32 ;; pad <- ib "arith.subi" depth (wtc_count c) ;;
  nck_m1 <- imm "arith.subi" nck 1 ;;
  pm4 <- imm "arith.remui" pad 4 ;; c4 <- kidx 4 ;; pm4n <- ib "arith.subi" c4 pm4 ;;
  sh <- imm "arith.remui" pm4n 4 ;;
  (* TMA staging read byte offsets *)
  r20 <- imm "arith.muli" t8 20 ;; r20l <- ib "arith.addi" r20 l8 ;; r20s <- ib "arith.addi" r20l sh ;;
  ra0b <- imm "arith.muli" r20s 4 ;; ra0 <- icast ra0b i64t ;;
  r20s1 <- imm "arith.addi" r20s 8 ;; ra1b <- imm "arith.muli" r20s1 4 ;; ra1 <- icast ra1b i64t ;;
  rbk <- imm "arith.muli" bk 512 ;; rbn <- imm "arith.muli" bn 4 ;; rbb <- ib "arith.addi" rbk rbn ;;
  rb <- icast rbb i64t ;;
  (* Precomputed K coordinates for k0 = 0 and k0 = 16 *)
  c16 <- kidx 16 ;;
  kc0 <- gen_tma_kcoords pad sh c0 ;;
  kc1 <- gen_tma_kcoords pad sh c16 ;;
  (* Tile count and epilogue thread mapping *)
  rows1 <- imm "arith.addi" (wtc_rows c) 63 ;; trows <- imm "arith.divui" rows1 64 ;;
  tiles <- imm "arith.muli" trows (wtc_tn c) ;; cgrid <- kidx (wtc_grid c) ;; c64 <- kidx 64 ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; q <- imm "arith.remui" lane 4 ;;
  w16 <- imm "arith.muli" warp 16 ;; w16g <- ib "arith.addi" w16 g ;; q2 <- imm "arith.muli" q 2 ;;
  ret (mk_wtinit c0 tid bid tru fz wmag winf whalf wkeep wnan wlim wnorm wzero
         tmap tmbp mticks aoff boff ra0 ra1 rb pad sh nck_m1 tiles cgrid c64 w16g q2
         (fst kc0) (snd kc0) (fst kc1) (snd kc1)).

(** ** Per-tile values *)
Record wttile_v : Type := mk_wttile_v {
  wttv_row0 : nat; wttv_col0 : nat; wttv_row0i : nat; wttv_col0i : nat;
  wttv_row0w : nat; wttv_col0q : nat }.

Definition gen_wttile_origin (c : wtcc) (iv : wtinit) (tile : nat) : M wttile_v :=
  tr <- imm "arith.divui" tile (wtc_tn c) ;; tcn <- imm "arith.remui" tile (wtc_tn c) ;;
  row0 <- imm "arith.muli" tr 64 ;; col0 <- imm "arith.muli" tcn 128 ;;
  row0i <- icast row0 i32t ;; col0i <- icast col0 i32t ;;
  row0w <- ib "arith.addi" row0 (wti_w16g iv) ;; col0q <- ib "arith.addi" col0 (wti_q2 iv) ;;
  ret (mk_wttile_v row0 col0 row0i col0i row0w col0q).

(** ** Rounding a staged [i32] word from shared memory *)
Definition gen_tma_round (iv : wtinit) (x gin : nat) : M (nat * nat) :=
  mg <- bin "arith.andi" i32t x (wti_wmag iv) ;; n <- cmp UGt i32t mg (wti_winf iv) ;;
  a <- bin "arith.addi" i32t x (wti_whalf iv) ;; k <- bin "arith.andi" i32t a (wti_wkeep iv) ;;
  r <- sel i32t n (wti_wnan iv) k ;;
  sm <- cmp ULt i32t mg (wti_wlim iv) ;; rm <- bin "arith.andi" i32t r (wti_wmag iv) ;;
  nz <- cmp Ne i32t rm (wti_wzero iv) ;; lo <- cmp ULt i32t rm (wti_wnorm iv) ;;
  sb <- bin "arith.andi" i1t nz lo ;; ns <- bin "arith.xori" i1t sb (wti_true iv) ;;
  ok <- bin "arith.andi" i1t sm ns ;; gg <- bin "arith.andi" i1t gin ok ;;
  ret (r, gg).

Definition gen_tma_load_word (iv : wtinit) (buf : nat) (line : cp_line) (gin : nat) : M (nat * nat) :=
  tg <- tagq ;;
  x <- fresh ;;
  emit (AsyncNvvm (NvvmSmemLoadAt tg x (mk_smem_slot_ref buf 0) line)) ;;;
  gen_tma_round iv x gin.

Definition tma_line_a (off q : nat) : cp_line :=
  mk_cp_line (vreg off) (1280 * q) 1280 ""%string 4 None [].

Definition tma_line_b_nn (off s q : nat) : cp_line :=
  mk_cp_line (vreg off) (4096 * s + 64 * q) (4096 - 64 * q) ""%string 4 None [].

Definition gen_tma_read_slice_a (iv : wtinit) (s gin : nat) : M (list nat * nat) :=
  let off := if Nat.eqb s 0 then wti_ra0 iv else wti_ra1 iv in
  mfold (fun q g1 => gen_tma_load_word iv wtc_sa (tma_line_a off q) g1) (seq 0 4) gin.

Definition gen_tma_read_slice_b (c : wtcc) (iv : wtinit) (s gin : nat) : M (list nat * nat) :=
  if wtc_bt c then
    let off := if Nat.eqb s 0 then wti_ra0 iv else wti_ra1 iv in
    mfold (fun q g1 => gen_tma_load_word iv wtc_sb (tma_line_a off q) g1) (seq 0 8) gin
  else
    mfold (fun q g1 => gen_tma_load_word iv wtc_sb (tma_line_b_nn (wti_rb iv) s q) g1) (seq 0 8) gin.

Definition gen_tma_read_half (c : wtcc) (iv : wtinit) (gin : nat) : M (list (list nat) * nat) :=
  a0 <- gen_tma_read_slice_a iv 0 gin ;;
  a1 <- gen_tma_read_slice_a iv 1 (snd a0) ;;
  b0 <- gen_tma_read_slice_b c iv 0 (snd a1) ;;
  b1 <- gen_tma_read_slice_b c iv 1 (snd b0) ;;
  ret ([fst a0; fst a1; fst b0; fst b1], snd b1).

(** ** Stores into [ob0] ([base = 0]) or [ob1] ([base = 4]) *)
Definition gen_tma_store (c : wtcc) (iv : wtinit) (base idx_in_half : nat) (ws : list nat) : M async_mlir_stmt :=
  tg <- tagq ;;
  let off := if Nat.ltb idx_in_half 2 || wtc_bt c then wti_aoff iv else wti_boff iv in
  let lines := map (fun qv => (snd qv, sline off (fst qv))) (combine (seq 0 (List.length ws)) ws) in
  ret (match lines with
       | [] => AsyncSkip
       | l0 :: ls => AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref (base + idx_in_half) 0) l0 ls)
       end).

Definition gen_tma_stores (c : wtcc) (iv : wtinit) (base : nat) (wss : list (list nat)) : M async_mlir_stmt :=
  sts <- mmap (fun bw => gen_tma_store c iv base (fst bw) (snd bw)) (combine (seq 0 4) wss) ;;
  ret (async_seq sts).

(** ** [wgmma] issues from [ob0] ([base = 0]) or [ob1] ([base = 4]) *)
Definition tma_wmma (c : wtcc) (base s dst acc : nat) : async_mlir_stmt :=
  AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref_raw (vreg dst) (vreg acc) (wtc_group c))
               (mk_wgmma_desc_ref (base + s) 0) (mk_wgmma_desc_ref (base + 2 + s) 0) 64 128 8 1%Z 1%Z 1%Z).

Definition gen_tma_issue_wg (c : wtcc) (base acc dst : nat) : M async_mlir_stmt :=
  w0 <- fresh ;; ret (AsyncSeq (tma_wmma c base 0 w0 acc) (tma_wmma c base 1 dst w0)).

(** ** Epilogue and exact fallback *)
Definition tma_gstore (c : wtcc) (v ix : nat) : async_mlir_stmt :=
  AsyncPrim (mkp "memref.store" [(v, f32t); (wtc_c c, wtc_cty c); (ix, idx)] [] []).

Definition gen_tma_stores_out (c : wtcc) (tt : wttile_v) (acc : nat) : M unit :=
  vs <- mmap (fun _ => fresh) (seq 0 64) ;;
  (match vs with
   | [] => ret Datatypes.tt
   | v0 :: vr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc) 128 (wtc_group c) v0 vr))
   end) ;;;
  mfor 64 (fun i =>
    r <- imm "arith.addi" (wttv_row0w tt) (8 * ((i / 2) mod 2)) ;;
    cl <- imm "arith.addi" (wttv_col0q tt) (epi_col i) ;;
    rk <- cmp ULt idx r (wtc_rows c) ;; ck <- cmpimm ULt cl (wtc_n c) ;; ok <- bin "arith.andi" i1t rk ck ;;
    o <- imm "arith.muli" r (wtc_n c) ;; ix <- ib "arith.addi" o cl ;;
    emit (AsyncLocalIf (vreg ok) (tma_gstore c (nth i vs 0) ix))).

Definition gen_tma_rna (iv : wtinit) (w : nat) : M nat :=
  mg <- bin "arith.andi" i32t w (wti_wmag iv) ;; n <- cmp UGt i32t mg (wti_winf iv) ;;
  a <- bin "arith.addi" i32t w (wti_whalf iv) ;; k <- bin "arith.andi" i32t a (wti_wkeep iv) ;;
  s <- sel i32t n (wti_wnan iv) k ;; op1 "arith.bitcast" f32t [(s, i32t)] [].

Definition gen_tma_fallback (c : wtcc) (iv : wtinit) (tt : wttile_v) : M unit :=
  j <- fresh ;;
  bd <- region (
    frow <- ib "arith.addi" (wttv_row0 tt) j ;; fcol <- ib "arith.addi" (wttv_col0 tt) (wti_tid iv) ;;
    fr1 <- cmp ULt idx frow (wtc_rows c) ;; fc1 <- cmpimm ULt fcol (wtc_n c) ;; fok <- bin "arith.andi" i1t fr1 fc1 ;;
    frs <- sel idx fok frow (wti_c0 iv) ;; fcs <- sel idx fok fcol (wti_c0 iv) ;;
    fab <- imm "arith.muli" frs (wtc_p c) ;;
    fbb <- (if wtc_bt c then imm "arith.muli" fcs (wtc_q c) else ret fcs) ;;
    fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
    inner <- region (
      fai <- ib "arith.addi" fab fk ;;
      fbi <- (if wtc_bt c then ib "arith.addi" fbb fk
              else fbk <- imm "arith.muli" fk (wtc_n c) ;; ib "arith.addi" fbk fcs) ;;
      fav <- op1 "memref.load" f32t [(wtc_a c, wtc_aty c); (fai, idx)] [] ;;
      fbv <- op1 "memref.load" f32t [(wtc_b c, wtc_bty c); (fbi, idx)] [] ;;
      faw <- op1 "arith.bitcast" i32t [(fav, f32t)] [] ;; fbw <- op1 "arith.bitcast" i32t [(fbv, f32t)] [] ;;
      far <- gen_tma_rna iv faw ;; fbr <- gen_tma_rna iv fbw ;;
      op1 "math.fma" f32t [(far, f32t); (fbr, f32t); (facc, f32t)] []) ;;
    emit (AsyncFor (vreg fk) "%c0"%string (vreg (wtc_count c)) "%c1"%string
            [LaAcc facc (wti_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
    fgo <- imm "arith.muli" frow (wtc_n c) ;; fgi <- ib "arith.addi" fgo fcol ;;
    emit (AsyncLocalIf (vreg fok) (tma_gstore c fsum fgi))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg (wti_c64 iv)) "%c1"%string [] (snd bd)).

(** ** Tile and kernel *)
Definition tma_ca (tai row0i : nat) : list string := [vreg tai; vreg row0i].
Definition tma_cb (bt : bool) (txi tai col0i : nat) : list string :=
  if bt then [vreg tai; vreg col0i] else [vreg col0i; vreg txi].

Definition gen_wtmtile (c : wtcc) (iv : wtinit) (tile : nat) : M wtmtile :=
  pre <- region (
    tv <- gen_wttile_origin c iv tile ;;
    a0 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg a0) 128 (wtc_group c))) ;;;
    ret (tv, a0)) ;;
  let tt := fst (fst pre) in let acc0 := snd (fst pre) in
  rd0 <- region (gen_tma_read_half c iv (wti_true iv)) ;;
  let ws0 := fst (fst rd0) in let g0 := snd (fst rd0) in
  st0 <- gen_tma_stores c iv 0 ws0 ;;
  (* Chunk loop: ch in 0 .. nck - 1 *)
  ch <- fresh ;; acca <- fresh ;; acc1 <- fresh ;; accn <- fresh ;; acco <- fresh ;; ga <- fresh ;; go <- fresh ;;
  h0_iss <- gen_tma_issue_wg c 0 acca acc1 ;;
  h0_rd <- region (gen_tma_read_half c iv ga) ;;
  let ws1 := fst (fst h0_rd) in let g1 := snd (fst h0_rd) in
  h0_tpre <- region (
    kb <- imm "arith.muli" ch 32 ;;
    k2 <- imm "arith.addi" kb 32 ;;
    kc2 <- gen_tma_kcoords (wti_pad iv) (wti_sh iv) k2 ;;
    ret (kb, kc2)) ;;
  let kb := fst (fst h0_tpre) in let kc2 := snd (fst h0_tpre) in
  h0_st <- gen_tma_stores c iv 4 ws1 ;;
  h1_iss <- gen_tma_issue_wg c 4 acc1 accn ;;
  h1_rd <- region (gen_tma_read_half c iv g1) ;;
  let ws2 := fst (fst h1_rd) in let gn := snd (fst h1_rd) in
  h1_tpre <- region (
    k3 <- imm "arith.addi" kb 48 ;;
    gen_tma_kcoords (wti_pad iv) (wti_sh iv) k3) ;;
  let kc3 := fst h1_tpre in
  h1_st <- gen_tma_stores c iv 0 ws2 ;;
  let cargs := [LaWgAcc (vreg acca) (vreg acc0) (vreg accn) (vreg acco) 128 (wtc_group c);
                LaAcc ga g0 gn go i1t] in
  (* Peeled last chunk *)
  l1 <- fresh ;; l2 <- fresh ;;
  lh0_iss <- gen_tma_issue_wg c 0 acco l1 ;;
  lh0_rd <- region (gen_tma_read_half c iv go) ;;
  let wsl := fst (fst lh0_rd) in let glast := snd (fst lh0_rd) in
  lh0_st <- gen_tma_stores c iv 4 wsl ;;
  lh1_iss <- gen_tma_issue_wg c 4 l1 l2 ;;
  vn <- tagq ;; vr <- tagq ;;
  ep <- region (
    th <- region (gen_tma_stores_out c tt l2) ;;
    el <- region (gen_tma_fallback c iv tt) ;;
    emit (AsyncBranchIf vr (snd th) (Some (snd el)))) ;;
  ret (mk_wtmtile
         "%tma_lead"%string "%tma_tx"%string (wtc_tx_bytes (wtc_bt c))
         (vreg (wti_tmap iv)) (vreg (wti_tmbp iv)) wtc_box_a (wtc_box_b (wtc_bt c))
         "%tma_ph0"%string "%tma_ph1"%string (vreg (wti_mticks iv))
         (snd pre)
         (tma_ca (wti_tai0 iv) (wttv_row0i tt)) (tma_cb (wtc_bt c) (wti_txi0 iv) (wti_tai0 iv) (wttv_col0i tt))
         (snd rd0)
         AsyncSkip
         (tma_ca (wti_tai1 iv) (wttv_row0i tt)) (tma_cb (wtc_bt c) (wti_txi1 iv) (wti_tai1 iv) (wttv_col0i tt))
         st0
         (vreg ch) (vreg (wti_nck_m1 iv)) cargs
         h0_iss (snd h0_rd) (snd h0_tpre)
         (tma_ca (snd kc2) (wttv_row0i tt)) (tma_cb (wtc_bt c) (fst kc2) (snd kc2) (wttv_col0i tt))
         h0_st
         h1_iss (snd h1_rd) (snd h1_tpre)
         (tma_ca (snd kc3) (wttv_row0i tt)) (tma_cb (wtc_bt c) (fst kc3) (snd kc3) (wttv_col0i tt))
         h1_st
         lh0_iss (snd lh0_rd) lh0_st lh1_iss
         vn (vreg glast) vr (snd ep)).

Definition gen_wtmkernel (c : wtcc) : M wtmkernel :=
  ini <- region (gen_wtinit c) ;;
  let iv := fst ini in
  tile <- fresh ;;
  t <- gen_wtmtile c iv tile ;;
  ret (mk_wtmkernel (snd ini) "%tma_one"%string (vreg tile) (vreg (wti_bid iv)) (vreg (wti_tiles iv)) (vreg (wti_grid iv)) t).

Definition wtc_kernel (c : wtcc) : wtmkernel := fst (gen_wtmkernel c (mk_gst (S (wtc_first c)) [])).

(** ** Gate and one-role soundness *)
Definition wtc_sig (c : wtcc) : list (string * string) :=
  [(vreg (wtc_a c), wtc_atext c); (vreg (wtc_b c), wtc_btext c); (vreg (wtc_c c), wtc_ctext c);
   (vreg (wtc_rows c), "index"); (vreg (wtc_count c), "index");
   (vreg (wtc_tma c), "memref<32xi32>"); (vreg (wtc_tmb c), "memref<32xi32>")]%string.

Definition wtc_uc (k : wtmkernel) : list string :=
  stmt_branch_conds (wtm_prog wtc_sa wtc_sb wtc_vb k).

Definition wtc_desc_okb (bt : bool) (k : wtmkernel) : bool :=
  let plan := wtc_plan bt in
  let vp := ext_validator_prog (wtm_prog wtc_sa wtc_sb wtc_vb k) in
  ext_desc_uniform_okb wtc_rs plan vp && Nat.eqb wc_desc_stride 256 && Nat.ltb (sp_smem_bytes plan) 262144 &&
  Z.eqb (Z.shiftr wc_desc_hi 62) 3 && Z.eqb (Z.land (Z.shiftr wc_desc_hi 32) 16383) 16 &&
  Z.eqb (Z.land (Z.shiftr wc_desc_hi 16) 16383) 1 && Z.eqb (Z.land wc_desc_hi 16383) 0.

Definition wtc_gate (c : wtcc) (k : wtmkernel) : bool :=
  wtc_desc_okb (wtc_bt c) k &&
  wtm_gate wtc_rs wtc_ob0 wtc_ob1 wtc_sa wtc_sb wtc_vb [wtc_group c]
    wc_threads (wtc_uc k) (wtc_sig c) (wtc_plan (wtc_bt c)) k.

Theorem wtc_gate_one_role : forall c k, wtc_gate c k = true ->
  forall bo tc,
    bridge_safe (wst0 (wtm_n wtc_rs wtc_ob0 wtc_ob1 wtc_sa wtc_sb wtc_vb))
      (solo (wtm_trace wtc_rs wtc_sa wtc_sb wtc_vb bo tc k)) /\
    thread_settled (wtm_trace wtc_rs wtc_sa wtc_sb wtc_vb bo tc k).
Proof.
  intros c k H. apply andb_prop in H as [_ H].
  exact (wtm_gate_one_role wtc_rs wtc_ob0 wtc_ob1 wtc_sa wtc_sb wtc_vb [wtc_group c]
           wc_threads (wtc_uc k) (wtc_sig c) (wtc_plan (wtc_bt c)) k H).
Qed.

(** ** Printed body *)
Definition wtc_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (bt : bool) (ind : string) (k : wtmkernel) : string :=
  let prog := wtm_print_prog wtc_sa wtc_sb wtc_vb k in
  ext_preamble wtc_rs wc_threads (wtc_plan bt) ind (ext_validator_prog (wtm_prog wtc_sa wtc_sb wtc_vb k)) prog ++
  wc_desc_lines ind ++
  print_async_mlir_stmt_with (ext_kernel_hook rp rt wtc_rs) None ind prog.
