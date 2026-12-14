(** * Hopper S3 pre-split TF32 [wgmma] GEMM composites (KCert #1706 Wave 3 Slice 3b)

    Unified producer/consumer [pckx_kernel] generators (analyses/staged/AsyncWgmmaPhasedExt.v)
    covering all pre-split TF32 [wgmma] GEMM routes on [h100@v0]:
    - Part 1 ([wpc_kernel]): plain pre-split ([WgmmaPresplitGemmPrinter.wp_native_body]) and
      fused scalar epilogue ([WgmmaPresplitEpiloguePrinter.wpe_print_function]), unbatched and
      batched, 4B scalar and 8B paired epilogue stores, 3-stage ring, 4-chunk promotion groups,
      consumer-private 4-warp vote banks, and off-fast-path fallback;
    - Part 2 ([wpic_kernel]): in-kernel pre-split ([WgmmaPresplitGemmPrinter.wpi_native_body]),
      1-converter (384 threads, 40/232 regs) and 2-converter (512 threads, 32/224 regs, including
      [2c-r0]), K-major and transposed A, TN and NN B, unbatched, batched, split-K A, and
      slice-batched TN B, 4B scalar and 8B paired epilogue stores, in-SMEM transpose + staggered
      TF32 split converter ([conv_mode = true]), and off-fast-path fallback.

    Gate theorems [wpc_gate_sound] and [wpic_gate_sound] prove [bridge_safe /\ thread_phased]
    for every branch oracle, every tile count [T], and every positive chunk count [C >= 1] via
    [AsyncWgmmaPhasedExt.pckx_gate_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  FloatingHardware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncGenMonad PhasedRingDef AsyncWgmmaPhasedKernel AsyncWgmmaPhasedExt
  WgmmaRnaDirectComposite WgmmaConvComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Shared constants and building blocks *)

Definition wpc_bn : nat := 160.
Definition wpc_ch : nat := 32.
Definition wpc_R : nat := 3.
Definition wpc_n_cons : nat := 2.
Definition wpc_d_regs : nat := 80.
Definition wpc_col_offset (i : nat) : nat := 8 * (i / 4) + i mod 2.
Definition wpc_tnc (n : nat) : nat := (n + 159) / 160.

Record wp_rna_consts : Type := mk_wp_rna_consts {
  wrc_wmag : nat;
  wrc_winf : nat;
  wrc_whalf : nat;
  wrc_wkeep : nat;
  wrc_wnan : nat
}.

Definition gen_wp_rna_consts : M wp_rna_consts :=
  wmag <- kconst i32t 2147483647%Z ;;
  winf <- kconst i32t 2139095040%Z ;;
  whalf <- kconst i32t 4096%Z ;;
  wkeep <- kconst i32t (-8192)%Z ;;
  wnan <- kconst i32t 2143289344%Z ;;
  ret (mk_wp_rna_consts wmag winf whalf wkeep wnan).

Definition gen_wp_rna_i32 (rc : wp_rna_consts) (w : nat) : M nat :=
  m <- bin "arith.andi" i32t w (wrc_wmag rc) ;;
  is_nan <- cmp UGt i32t m (wrc_winf rc) ;;
  a <- bin "arith.addi" i32t w (wrc_whalf rc) ;;
  k <- bin "arith.andi" i32t a (wrc_wkeep rc) ;;
  sel i32t is_nan (wrc_wnan rc) k.

Definition gen_wp_rna_f32 (rc : wp_rna_consts) (w : nat) : M nat :=
  r <- gen_wp_rna_i32 rc w ;;
  op1 "arith.bitcast" f32t [(r, i32t)] [].

Record wp_guard_consts : Type := mk_wp_guard_consts {
  wgc_wmag : nat;
  wgc_wone : nat;
  wgc_wlow : nat;
  wgc_wlim : nat;
  wgc_wsub : nat;
  wgc_wzero : nat;
  wgc_wm1 : nat
}.

Definition gen_wp_guard_consts : M wp_guard_consts :=
  wmag <- kconst i32t 2147483647%Z ;;
  wone <- kconst i32t 1%Z ;;
  wlow <- kconst i32t 8191%Z ;;
  wlim <- kconst i32t tc_limit ;;
  wsub <- kconst i32t 8388607%Z ;;
  wzero <- kconst i32t 0%Z ;;
  wm1 <- kconst i32t (-1)%Z ;;
  ret (mk_wp_guard_consts wmag wone wlow wlim wsub wzero wm1).

Definition gen_wp_fold_word (gc : wp_guard_consts) (st : nat * nat * nat) (w : nat) : M (nat * nat * nat) :=
  let '(ao, ax, an) := st in
  ao' <- bin "arith.ori" i32t ao w ;;
  m <- bin "arith.andi" i32t w (wgc_wmag gc) ;;
  ax' <- bin "arith.maxui" i32t ax m ;;
  d <- bin "arith.subi" i32t m (wgc_wone gc) ;;
  an' <- bin "arith.minui" i32t an d ;;
  ret (ao', ax', an').

Definition gen_wp_check_vec4 (gc : wp_guard_consts) (slot : smem_slot_ref) (slot_bytes : nat)
    (base_b : nat) (off_bytes : nat) (st : nat * nat * nat) : M (nat * nat * nat) :=
  co <- kconst i64t (Z.of_nat off_bytes) ;;
  addr <- bin "arith.addi" i64t base_b co ;;
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  tg <- epb_tag ;;
  emit (AsyncNvvm (NvvmSmemLoadVec4At tg d0 d1 d2 d3 slot (mk_cp_line (vreg addr) 0 slot_bytes ""%string 16 None []))) ;;;
  s1 <- gen_wp_fold_word gc st d0 ;;
  s2 <- gen_wp_fold_word gc s1 d1 ;;
  s3 <- gen_wp_fold_word gc s2 d2 ;;
  gen_wp_fold_word gc s3 d3.

Fixpoint gen_wp_check_series (gc : wp_guard_consts) (slot : smem_slot_ref) (slot_bytes : nat)
    (base_b : nat) (offs : list nat) (st : nat * nat * nat) : M (nat * nat * nat) :=
  match offs with
  | [] => ret st
  | o :: rest =>
      st' <- gen_wp_check_vec4 gc slot slot_bytes base_b o st ;;
      gen_wp_check_series gc slot slot_bytes base_b rest st'
  end.

Definition gen_wp_finish_guard (gc : wp_guard_consts) (st : nat * nat * nat) (prev_flag : nat) : M nat :=
  let '(ao, ax, an) := st in
  low <- bin "arith.andi" i32t ao (wgc_wlow gc) ;;
  ok_l <- cmp Eq i32t low (wgc_wzero gc) ;;
  ok_x <- cmp ULt i32t ax (wgc_wlim gc) ;;
  ok_n <- cmp UGe i32t an (wgc_wsub gc) ;;
  ok_lx <- bin "arith.andi" i1t ok_l ok_x ;;
  ok_ch <- bin "arith.andi" i1t ok_lx ok_n ;;
  bin "arith.andi" i1t prev_flag ok_ch.

(** Issue the 12 [m64n160k8] [wgmma] instructions of one chunk: 4 K-slices x 3 parts
    (part 0: A_lo * B_hi, part 1: A_hi * B_lo, part 2: A_hi * B_hi). *)
Definition gen_wp_iss (buf_ah buf_al buf_bh buf_bl grp : nat)
    (off_ah off_al off_bh off_bl acc_in : nat) : M nat :=
  let sah := mk_smem_slot_ref buf_ah 0 in
  let sal := mk_smem_slot_ref buf_al 0 in
  let sbh := mk_smem_slot_ref buf_bh 0 in
  let sbl := mk_smem_slot_ref buf_bl 0 in
  let step (cur : nat) (q : nat) : M nat :=
    let sc := wcc_slice_const q in
    dah <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 dah sah off_ah sc)) ;;;
    dal <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 dal sal off_al sc)) ;;;
    dbh <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 dbh sbh off_bh sc)) ;;;
    dbl <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 dbl sbl off_bl sc)) ;;;
    u0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg u0) (vreg cur) grp)
                       dal dbh sal sbh 64 wpc_bn 8 1%Z 1%Z 1%Z)) ;;;
    u1 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg u1) (vreg u0) grp)
                       dah dbl sah sbl 64 wpc_bn 8 1%Z 1%Z 1%Z)) ;;;
    u2 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg u2) (vreg u1) grp)
                       dah dbh sah sbh 64 wpc_bn 8 1%Z 1%Z 1%Z)) ;;;
    ret u2 in
  p1 <- step acc_in 0 ;;
  p2 <- step p1 1 ;;
  p3 <- step p2 2 ;;
  step p3 3.

(** Shared epilogue store (scalar 4B or paired 8B, optional fused [wcc_epilogue]). *)
Definition gen_wp_epilogue (c_arg : nat) (c_ty : normalized_type) (c_text : string)
    (rows_arg n_cols : nat) (pairs : bool) (epi : option wcc_epilogue) (lits : list (nat * nat))
    (c0 row0 col0 w16g q2 : nat) (main_outs : list nat) : M unit :=
  row0w <- ib "arith.addi" row0 w16g ;;
  col0q <- ib "arith.addi" col0 q2 ;;
  if pairs then
    mfor (wpc_d_regs / 2) (fun p =>
      let i := 2 * p in
      r <- imm "arith.addi" row0w (8 * (p mod 2)) ;;
      c <- imm "arith.addi" col0q (wpc_col_offset i) ;;
      c1 <- imm "arith.addi" c 1 ;;
      rk <- cmp ULt idx r rows_arg ;;
      ck <- cmpimm ULt c1 n_cols ;;
      ok <- bin "arith.andi" i1t rk ck ;;
      let va := nth i main_outs 0 in
      let vb := nth (S i) main_outs 0 in
      match epi with
      | None =>
          bd <- region (
            ro <- imm "arith.muli" r n_cols ;;
            gi <- ib "arith.addi" ro c ;;
            tg <- epb_tag ;;
            emit (AsyncNvvm (NvvmGlobalVecStore tg [va; vb] c_arg c_ty c_text gi 8))) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | Some e =>
          ro <- imm "arith.muli" r n_cols ;;
          gi <- ib "arith.addi" ro c ;;
          gi1 <- imm "arith.addi" gi 1 ;;
          wa <- wcc_epi_eval e lits c0 ok va r c c gi ;;
          wb <- wcc_epi_eval e lits c0 ok vb r c1 c1 gi1 ;;
          bd <- region (
            tg <- epb_tag ;;
            emit (AsyncNvvm (NvvmGlobalVecStore tg [wa; wb] c_arg c_ty c_text gi 8))) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      end)
  else
    mfor wpc_d_regs (fun i =>
      r <- imm "arith.addi" row0w (8 * ((i / 2) mod 2)) ;;
      c <- imm "arith.addi" col0q (wpc_col_offset i) ;;
      rk <- cmp ULt idx r rows_arg ;;
      ck <- cmpimm ULt c n_cols ;;
      ok <- bin "arith.andi" i1t rk ck ;;
      let v := nth i main_outs 0 in
      match epi with
      | None =>
          bd <- region (
            ro <- imm "arith.muli" r n_cols ;;
            gi <- ib "arith.addi" ro c ;;
            emit (AsyncPrim (mkp "memref.store" [(v, f32t); (c_arg, c_ty); (gi, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | Some e =>
          ro <- imm "arith.muli" r n_cols ;;
          gi <- ib "arith.addi" ro c ;;
          w <- wcc_epi_eval e lits c0 ok v r c c gi ;;
          bd <- region (
            emit (AsyncPrim (mkp "memref.store" [(w, f32t); (c_arg, c_ty); (gi, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      end).

(** ** Part 1: Pre-split TF32 [wgmma] GEMM ([wp] + [wpe]) *)

Record wpc_cfg : Type := mk_wpc_cfg {
  wpc_n : nat;
  wpc_kp : nat;
  wpc_loa : nat;
  wpc_lob : nat;
  wpc_rb : nat;
  wpc_sb : nat;
  wpc_grid : nat;
  wpc_pairs : bool;
  wpc_a : nat;
  wpc_b : nat;
  wpc_c : nat;
  wpc_rows : nat;
  wpc_kact : nat;
  wpc_tma : nat;
  wpc_tmb : nat;
  wpc_grp : nat;
  wpc_aty : normalized_type;
  wpc_bty : normalized_type;
  wpc_cty : normalized_type;
  wpc_ctext : string;
  wpc_sig_args : list (string * string);
  wpc_epi : option wcc_epilogue
}.

Definition wpc_prod_threads : nat := 128.
Definition wpc_ob : list nat := [0; 1].
Definition wpc_raw_ob : list nat := [].
Definition wpc_vote_bufs : list (role_id * nat) := [(0, 2); (1, 3)].
Definition wpc_bulk_bufs : list (role_id * nat) := [].
Definition wpc_a_bytes : nat := 32768.
Definition wpc_b_bytes : nat := 40960.
Definition wpc_tx_bytes : nat := wpc_a_bytes + wpc_b_bytes.
Definition wpc_vote_bytes : nat := 16.

Definition wpc_rs : ring_spec :=
  mk_ring_spec
    [0; 1; 2]
    wpc_R
    (fun b => if b <? 2 then wpc_R else 1)
    (fun b => match b with 0 => 0 | 1 => wpc_R | 2 => 2 * wpc_R | _ => 2 * wpc_R + 1 end)
    wpc_R
    true
    (fun m => Nat.leb wpc_R m)
    (fun _ => 2).

Definition wpc_plan : smem_plan :=
  let a_tot := wpc_R * wpc_a_bytes in
  let b_tot := wpc_R * wpc_b_bytes in
  let v0_off := a_tot + b_tot in
  let v1_off := v0_off + wpc_vote_bytes in
  let mbar_off := v1_off + wpc_vote_bytes in
  mk_smem_plan
    [mk_smem_region 0 0 wpc_a_bytes;
     mk_smem_region 1 a_tot wpc_b_bytes;
     mk_smem_region 2 v0_off wpc_vote_bytes;
     mk_smem_region 3 v1_off wpc_vote_bytes]
    mbar_off
    (mbar_off + 1120).

Record wpc_init_v : Type := mk_wpc_init_v {
  wpi_c0 : nat; wpi_c1 : nat;
  wpi_tid : nat; wpi_bid : nat;
  wpi_zero32 : nat; wpi_ticks : nat; wpi_zero64 : nat;
  wpi_fz : nat; wpi_fone : nat; wpi_true : nat;
  wpi_nch : nat; wpi_ngr : nat; wpi_pad : nat;
  wpi_fast : nat; wpi_btiles : nat; wpi_tup : nat; wpi_grid : nat;
  wpi_is_cons : nat
}.

Definition gen_wpc_init (c : wpc_cfg) : M wpc_init_v :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0%Z ;; ticks <- kconst i32t 10000000%Z ;; zero64 <- kconst i64t 0%Z ;;
  fz <- op1 "arith.bitcast" f32t [(zero32, i32t)] [] ;;
  one_bits <- kconst i32t 1065353216%Z ;;
  fone <- op1 "arith.bitcast" f32t [(one_bits, i32t)] [] ;;
  btrue <- kconst i1t 1%Z ;;
  kp <- imm "arith.addi" (wpc_kact c) 31 ;;
  nck0 <- imm "arith.divui" kp 32 ;;
  nch <- bin "arith.maxui" idx nck0 c1 ;;
  ngr0 <- imm "arith.addi" nch 3 ;;
  ngr <- imm "arith.divui" ngr0 4 ;;
  depth <- imm "arith.muli" nch 32 ;;
  pad <- ib "arith.subi" depth (wpc_kact c) ;;
  km4 <- imm "arith.remui" (wpc_kact c) 4 ;;
  fast <- cmp Eq idx km4 c0 ;;
  rows1 <- imm "arith.addi" (wpc_rows c) 127 ;;
  pairs <- imm "arith.divui" rows1 128 ;;
  btiles <- imm "arith.muli" pairs (wpc_tnc (wpc_n c)) ;;
  tup <- sel idx fast btiles c0 ;;
  cgrid <- kidx (wpc_grid c) ;;
  is_cons <- cmpimm ULt tid 256 ;;
  ret (mk_wpc_init_v c0 c1 tid bid zero32 ticks zero64 fz fone btrue nch ngr pad fast btiles tup cgrid is_cons).

Definition gen_wpc_fallback (c : wpc_cfg) (iv : wpc_init_v) (rc : wp_rna_consts)
    (lits : list (nat * nat)) (lt row0 col0 : nat) : M unit :=
  let batched := negb (Nat.eqb (wpc_rb c) 0) in
  c_fe_cnt <- kidx ((64 * wpc_bn) / 128) ;;
  fi_iv <- fresh ;;
  bd <- region (
    fi128 <- imm "arith.muli" fi_iv 128 ;;
    fe <- ib "arith.addi" lt fi128 ;;
    frr <- imm "arith.divui" fe wpc_bn ;;
    fcc <- imm "arith.remui" fe wpc_bn ;;
    frow <- ib "arith.addi" row0 frr ;;
    fcol <- ib "arith.addi" col0 fcc ;;
    fr1 <- cmp ULt idx frow (wpc_rows c) ;;
    fc1 <- cmpimm ULt fcol (wpc_n c) ;;
    fok <- bin "arith.andi" i1t fr1 fc1 ;;
    inner_if <- region (
      fab <- imm "arith.muli" frow (wpc_kp c) ;;
      fbb <- (if batched then
                fbc <- imm "arith.muli" fcol (wpc_kp c) ;;
                fbq <- imm "arith.divui" frow (wpc_rb c) ;;
                fbo <- imm "arith.muli" fbq (wpc_sb c) ;;
                ib "arith.addi" fbo fbc
              else imm "arith.muli" fcol (wpc_kp c)) ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      kloop <- region (
        fai <- ib "arith.addi" fab fk ;;
        fali <- imm "arith.addi" fai (wpc_loa c) ;;
        fbi <- ib "arith.addi" fbb fk ;;
        fbli <- imm "arith.addi" fbi (wpc_lob c) ;;
        favh <- op1 "memref.load" f32t [(wpc_a c, wpc_aty c); (fai, idx)] [] ;;
        fawh <- op1 "arith.bitcast" i32t [(favh, f32t)] [] ;;
        fah <- gen_wp_rna_f32 rc fawh ;;
        favl <- op1 "memref.load" f32t [(wpc_a c, wpc_aty c); (fali, idx)] [] ;;
        fawl <- op1 "arith.bitcast" i32t [(favl, f32t)] [] ;;
        fal <- gen_wp_rna_f32 rc fawl ;;
        fbvh <- op1 "memref.load" f32t [(wpc_b c, wpc_bty c); (fbi, idx)] [] ;;
        fbwh <- op1 "arith.bitcast" i32t [(fbvh, f32t)] [] ;;
        fbh <- gen_wp_rna_f32 rc fbwh ;;
        fbvl <- op1 "memref.load" f32t [(wpc_b c, wpc_bty c); (fbli, idx)] [] ;;
        fbwl <- op1 "arith.bitcast" i32t [(fbvl, f32t)] [] ;;
        fbl <- gen_wp_rna_f32 rc fbwl ;;
        ft1 <- op1 "math.fma" f32t [(fal, f32t); (fbh, f32t); (facc, f32t)] [] ;;
        ft2 <- op1 "math.fma" f32t [(fah, f32t); (fbl, f32t); (ft1, f32t)] [] ;;
        op1 "math.fma" f32t [(fah, f32t); (fbh, f32t); (ft2, f32t)] []) ;;
      emit (AsyncFor (vreg fk) "%c0"%string (vreg (wpc_kact c)) "%c1"%string
              [LaAcc facc (wpi_fz iv) (fst kloop) fsum f32t] (snd kloop)) ;;;
      fgo <- imm "arith.muli" frow (wpc_n c) ;;
      fgi <- ib "arith.addi" fgo fcol ;;
      outv <- (match wpc_epi c with
               | None => ret fsum
               | Some e => wcc_epi_eval e lits (wpi_c0 iv) fok fsum frow fcol fcol fgi
               end) ;;
      emit (AsyncPrim (mkp "memref.store" [(outv, f32t); (wpc_c c, wpc_cty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd inner_if))) ;;
  emit (AsyncFor (vreg fi_iv) "%c0"%string (vreg c_fe_cnt) "%c1"%string [] (snd bd)).

Definition gen_wpc_kernel (c : wpc_cfg) : M pckx_kernel :=
  let batched := negb (Nat.eqb (wpc_rb c) 0) in
  let tnc := wpc_tnc (wpc_n c) in
  ini <- region (gen_wpc_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (
    tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wpc_tma c))) ;;;
    tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wpc_tmb c))) ;;;
    padi <- icast (wpi_pad iv) i32t ;;
    ret (tmap, tmbp, padi)) ;;
  let '(tmap, tmbp, padi) := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (
    prp <- imm "arith.divui" ptiv tnc ;;
    pct <- imm "arith.remui" ptiv tnc ;;
    prow <- imm "arith.muli" prp 128 ;;
    pcol <- imm "arith.muli" pct wpc_bn ;;
    prowi <- icast prow i32t ;;
    pcoli <- icast pcol i32t ;;
    pbati <- (if batched then pbat <- imm "arith.divui" prow (wpc_rb c) ;; icast pbat i32t
              else ret (wpi_zero32 iv)) ;;
    ret (prowi, pcoli, pbati)) ;;
  let '(prowi, pcoli, pbati) := fst ptile in
  pk <- fresh ;;
  pmid <- region (
    pk32 <- imm "arith.muli" pk wpc_ch ;;
    pki <- icast pk32 i32t ;;
    bin "arith.subi" i32t pki padi) ;;
  let pkx := fst pmid in
  let tmas :=
    [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg tmap) (mk_mbar_ref 0)
       [vreg pkx; vreg prowi; vreg (wpi_zero32 iv)] None wpc_a_bytes;
     NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg tmbp) (mk_mbar_ref 0)
       ([vreg pkx; vreg pcoli] ++ (if batched then [vreg pbati] else []) ++ [vreg (wpi_zero32 iv)])
       None wpc_b_bytes] in
  (* Consumer *)
  cpre <- region (
    j <- imm "arith.divui" (wpi_tid iv) 128 ;;
    lt <- imm "arith.remui" (wpi_tid iv) 128 ;;
    lane <- imm "arith.remui" lt 32 ;;
    warp <- imm "arith.divui" lt 32 ;;
    g4 <- imm "arith.divui" lane 4 ;;
    q <- imm "arith.remui" lane 4 ;;
    w16 <- imm "arith.muli" warp 16 ;;
    w16g <- ib "arith.addi" w16 g4 ;;
    q2 <- imm "arith.muli" q 2 ;;
    j64 <- imm "arith.muli" j 64 ;;
    j8192 <- imm "arith.muli" j 8192 ;;
    off_ah <- icast j8192 i64t ;;
    c16384 <- kconst i64t 16384%Z ;;
    off_al <- bin "arith.addi" i64t off_ah c16384 ;;
    off_bl <- kconst i64t 20480%Z ;;
    lt16 <- imm "arith.muli" lt 16 ;;
    lt16_64 <- icast lt16 i64t ;;
    ah_rd_base <- bin "arith.addi" i64t off_ah lt16_64 ;;
    gc <- gen_wp_guard_consts ;;
    rc <- gen_wp_rna_consts ;;
    lits <- (match wpc_epi c with Some e => wcc_epi_lits e | None => ret [] end) ;;
    (* Off-fast-path fallback inside consumer (240 regs, runs when !fast; tup=0 skips tile loop) *)
    nfast <- bin "arith.xori" i1t (wpi_fast iv) (wpi_true iv) ;;
    fb_all <- region (
      fhas <- cmp ULt idx (wpi_bid iv) (wpi_btiles iv) ;;
      frem0 <- ib "arith.subi" (wpi_btiles iv) (wpi_bid iv) ;;
      frem1 <- imm "arith.addi" frem0 (wpc_grid c - 1) ;;
      fmt0 <- imm "arith.divui" frem1 (wpc_grid c) ;;
      fmt <- sel idx fhas fmt0 (wpi_c0 iv) ;;
      ftt <- fresh ;;
      fbt_bd <- region (
        fttg <- imm "arith.muli" ftt (wpc_grid c) ;;
        fbt <- ib "arith.addi" (wpi_bid iv) fttg ;;
        frp <- imm "arith.divui" fbt tnc ;;
        fctl <- imm "arith.remui" fbt tnc ;;
        frp128 <- imm "arith.muli" frp 128 ;;
        frow0 <- ib "arith.addi" frp128 j64 ;;
        fcol0 <- imm "arith.muli" fctl wpc_bn ;;
        gen_wpc_fallback c iv rc lits lt frow0 fcol0) ;;
      emit (AsyncFor (vreg ftt) "%c0"%string (vreg fmt) "%c1"%string [] (snd fbt_bd))) ;;
    emit (AsyncLocalIf (vreg nfast) (snd fb_all)) ;;;
    ret (lt, w16g, q2, j64, off_ah, off_al, off_bl, ah_rd_base, lt16_64, gc, rc, lits)) ;;
  let '(lt, w16g, q2, j64, off_ah, off_al, off_bl, ah_rd_base, lt16_64, gc, rc, lits) := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (
    rp <- imm "arith.divui" ctiv tnc ;;
    ctl <- imm "arith.remui" ctiv tnc ;;
    rp128 <- imm "arith.muli" rp 128 ;;
    row0 <- ib "arith.addi" rp128 j64 ;;
    col0 <- imm "arith.muli" ctl wpc_bn ;;
    ret (row0, col0)) ;;
  let '(row0, col0) := fst ctile in
  (* Promotion group loop *)
  gi <- fresh ;;
  main_args <- mmap (fun _ => fresh) (seq 0 wpc_d_regs) ;;
  main_outs <- mmap (fun _ => fresh) (seq 0 wpc_d_regs) ;;
  gflag_arg <- fresh ;; gflag_out <- fresh ;; gflag_in_out <- fresh ;;
  gpre <- region (
    gc0 <- imm "arith.muli" gi 4 ;;
    grem <- ib "arith.subi" (wpi_nch iv) gc0 ;;
    c4 <- kidx 4 ;;
    gcnt <- bin "arith.minui" idx grem c4 ;;
    gcnt_m1 <- ib "arith.subi" gcnt (wpi_c1 iv) ;;
    acc_init <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc_init) wpc_bn (wpc_grp c))) ;;;
    ret (gcnt, gcnt_m1, acc_init)) ;;
  let '(gcnt, gcnt_m1, acc_init) := fst gpre in
  (* Inner chunk loop *)
  ck <- fresh ;;
  acc_arg <- fresh ;; acc_out <- fresh ;;
  hflag_arg <- fresh ;;
  crd_inner <- region (
    let a_offs := map (fun i => 2048 * i) (seq 0 4) ++ map (fun i => 16384 + 2048 * i) (seq 0 4) in
    let b_offs := map (fun i => 2048 * i) (seq 0 10) ++ map (fun i => 20480 + 2048 * i) (seq 0 10) in
    st1 <- gen_wp_check_series gc (mk_smem_slot_ref 0 0) wpc_a_bytes ah_rd_base a_offs
             (wgc_wzero gc, wgc_wzero gc, wgc_wm1 gc) ;;
    st2 <- gen_wp_check_series gc (mk_smem_slot_ref 1 0) wpc_b_bytes lt16_64 b_offs st1 ;;
    gen_wp_finish_guard gc st2 hflag_arg) ;;
  hflag_next <- fresh ;;
  let crd_stmt := AsyncBranchIfV (vreg hflag_arg) [mk_br_res (fst crd_inner) hflag_arg hflag_next i1t] (snd crd_inner) AsyncSkip in
  ciss <- region (gen_wp_iss 0 0 1 1 (wpc_grp c) off_ah off_al (wpi_zero64 iv) off_bl acc_arg) ;;
  let acc_next := fst ciss in
  cmid <- region (
    pend <- cmp Ne idx ck (wpi_c0 iv) ;;
    last <- cmp Eq idx ck gcnt_m1 ;;
    ret (pend, last)) ;;
  let '(pend, last) := fst cmid in
  gpost <- region (
    d0 <- fresh ;; ds <- mmap (fun _ => fresh) (seq 0 (wpc_d_regs - 1)) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) wpc_bn (wpc_grp c) d0 ds)) ;;;
    mns <- mmap (fun p => op1 "math.fma" f32t [(wpi_fone iv, f32t); (fst p, f32t); (snd p, f32t)] [])
             (combine (d0 :: ds) main_args) ;;
    gf_nx <- bin "arith.andi" i1t gflag_in_out (wpi_true iv) ;;
    ret (mns, gf_nx)) ;;
  let '(main_nexts, gflag_next) := fst gpost in
  (* Tile epilogue: private 4-warp vote per consumer role, then epilogue or fallback *)
  let mk_vote_arm (role_idx : nat) : M async_mlir_stmt :=
    let vb := mk_smem_slot_ref (2 + role_idx) 0 in
    let bid_ssa := ("%pc_bar_id" ++ nvvm_nat role_idx)%string in
    let th_ssa := "%pc_bar_th128"%string in
    let vs_tag := ("%pc_vs" ++ nvvm_nat role_idx)%string in
    let vr_ssa := ("%pc_vall" ++ nvvm_nat role_idx)%string in
    let vote_blk :=
      AsyncSeq (AsyncNvvm (NvvmVoteStore vs_tag vb 4 (vreg gflag_out)))
        (AsyncSeq (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))
          (AsyncSeq (AsyncNvvm (NvvmVoteRead vr_ssa [(vb, 4)]))
            (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128)))) in
    epi_b <- region (gen_wp_epilogue (wpc_c c) (wpc_cty c) (wpc_ctext c) (wpc_rows c) (wpc_n c)
                       (wpc_pairs c) (wpc_epi c) lits (wpi_c0 iv) row0 col0 w16g q2 main_outs) ;;
    fb_b <- region (gen_wpc_fallback c iv rc lits lt row0 col0) ;;
    ret (AsyncSeq vote_blk (AsyncBranchIf vr_ssa (snd epi_b) (Some (snd fb_b)))) in
  arm0 <- mk_vote_arm 0 ;;
  arm1 <- mk_vote_arm 1 ;;
  let epi_stmt := AsyncRoleIf "%pc_is_c0"%string [0] false arm0 (Some arm1) in
  let group_accs :=
    map (fun '((a, nx), out) => LaAcc a (wpi_fz iv) nx out f32t) (combine (combine main_args main_nexts) main_outs) ++
    [LaAcc gflag_arg (wpi_true iv) gflag_next gflag_out i1t] in
  let cons_accs :=
    [LaWgAcc (vreg acc_arg) (vreg acc_init) (vreg acc_next) (vreg acc_out) wpc_bn (wpc_grp c);
     LaAcc hflag_arg gflag_arg hflag_next gflag_in_out i1t] in
  ret (mk_pckx_kernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string "%pc_init_prod"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         40 232
         (vreg ctiv) (vreg ptiv)
         (vreg (wpi_bid iv)) (vreg (wpi_tup iv)) (vreg (wpi_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wpi_nch iv)) (vreg (wpi_ticks iv))
         "%pc_prod_par"%string "%pc_raw_par"%string "%pc_cons_par"%string
         "%pc_pft"%string "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string wpc_tx_bytes
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip AsyncSkip
         (snd cpre) (snd ctile)
         (vreg gi) (vreg (wpi_ngr iv)) "%pc_gg"%string group_accs (snd gpre) (vreg gcnt) (snd gpost)
         cons_accs
         AsyncSkip crd_stmt (snd ciss) (snd cmid)
         (vreg pend) (vreg last) epi_stmt AsyncSkip AsyncSkip).

Definition wpc_kernel (c : wpc_cfg) : pckx_kernel :=
  fst (gen_wpc_kernel c (mk_gst (S (wpc_grp c)) [])).

Definition wpc_prog (k : pckx_kernel) : async_mlir_stmt :=
  pckx_prog wpc_n_cons wpc_prod_threads wpc_R true true false true k.

Definition wpc_uc (k : pckx_kernel) : list string :=
  stmt_branch_conds (wpc_prog k).

Definition wpc_gate (c : wpc_cfg) (k : pckx_kernel) : bool :=
  pckx_gate wpc_rs wpc_n_cons wpc_prod_threads wpc_R true true false true
    wpc_ob wpc_raw_ob wpc_vote_bufs wpc_bulk_bufs [wpc_grp c]
    (wpc_uc k) (wpc_sig_args c) wpc_plan k.

Definition wpc_rp (c : wpc_cfg) : pc_ring_params :=
  pckx_rp wpc_rs wpc_n_cons wpc_prod_threads wpc_R true true false
    wpc_ob wpc_raw_ob wpc_vote_bufs wpc_bulk_bufs [wpc_grp c].

Definition wpc_trace (c : wpc_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckx_kernel)
    : role_progs :=
  pckx_trace wpc_rs wpc_n_cons wpc_prod_threads wpc_R true true false true
    wpc_ob wpc_raw_ob wpc_vote_bufs wpc_bulk_bufs [wpc_grp c] bo tc T C k.

Theorem wpc_gate_sound : forall c k,
  wpc_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wpc_rp c)) (wpc_trace c bo tc T C k).
Proof.
  intros c k H.
  exact (pckx_gate_sound wpc_rs wpc_n_cons wpc_prod_threads wpc_R true true false true
           wpc_ob wpc_raw_ob wpc_vote_bufs wpc_bulk_bufs [wpc_grp c]
           (wpc_uc k) (wpc_sig_args c) wpc_plan k H).
Qed.

Definition wpc_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : pckx_kernel) : string :=
  pckx_print_body wpc_rs wpc_n_cons wpc_prod_threads wpc_R true true false true rp rt wpc_plan ind k.

(** ** Part 2: In-kernel pre-split TF32 [wgmma] GEMM ([wpi] 1c / 2c / 2c-r0) *)

Record wpic_cfg : Type := mk_wpic_cfg {
  wpic_n : nat;
  wpic_p : nat;
  wpic_bq : nat;
  wpic_rb : nat;
  wpic_sb : nat;
  wpic_sa : nat;
  wpic_rowcap : nat;
  wpic_grid : nat;
  wpic_at : bool;
  wpic_ab : bool;
  wpic_bt : bool;
  wpic_bs : bool;
  wpic_c2 : bool;
  wpic_pairs : bool;
  wpic_a : nat;
  wpic_b : nat;
  wpic_c : nat;
  wpic_rows : nat;
  wpic_kact : nat;
  wpic_tma : nat;
  wpic_tmb : nat;
  wpic_grp : nat;
  wpic_aty : normalized_type;
  wpic_bty : normalized_type;
  wpic_cty : normalized_type;
  wpic_ctext : string;
  wpic_sig_args : list (string * string)
}.

Definition wpic_prod_threads (c : wpic_cfg) : nat := if wpic_c2 c then 256 else 128.
Definition wpic_ob : list nat := [0; 1; 2; 3].
Definition wpic_raw_ob (c : wpic_cfg) : list nat :=
  [if wpic_at c then 1 else 0; if wpic_bt c then 2 else 3].
Definition wpic_vote_bufs : list (role_id * nat) := [(0, 4); (1, 5)].
Definition wpic_bulk_bufs : list (role_id * nat) := [].
Definition wpic_a_bytes : nat := 16384.
Definition wpic_b_bytes : nat := 20480.
Definition wpic_tx_bytes : nat := wpic_a_bytes + wpic_b_bytes.

Definition wpic_rs : ring_spec :=
  mk_ring_spec
    [0; 1; 2]
    wpc_R
    (fun b => if b <? 4 then wpc_R else 1)
    (fun b => match b with
              | 0 => 0
              | 1 => wpc_R
              | 2 => 2 * wpc_R
              | 3 => 3 * wpc_R
              | 4 => 4 * wpc_R
              | _ => 4 * wpc_R + 1
              end)
    wpc_R
    true
    (fun m => Nat.leb wpc_R m && Nat.ltb m (2 * wpc_R))
    (fun _ => 2).

Definition wpic_plan : smem_plan :=
  let ah_off := 0 in
  let al_off := wpc_R * wpic_a_bytes in
  let bh_off := al_off + wpc_R * wpic_a_bytes in
  let bl_off := bh_off + wpc_R * wpic_b_bytes in
  let v0_off := bl_off + wpc_R * wpic_b_bytes in
  let v1_off := v0_off + wpc_vote_bytes in
  let mbar_off := v1_off + wpc_vote_bytes in
  mk_smem_plan
    [mk_smem_region 0 ah_off wpic_a_bytes;
     mk_smem_region 1 al_off wpic_a_bytes;
     mk_smem_region 2 bh_off wpic_b_bytes;
     mk_smem_region 3 bl_off wpic_b_bytes;
     mk_smem_region 4 v0_off wpc_vote_bytes;
     mk_smem_region 5 v1_off wpc_vote_bytes]
    mbar_off
    (mbar_off + 1120).

Definition gen_wpic_init (c : wpic_cfg) : M wpc_init_v :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0%Z ;; ticks <- kconst i32t 10000000%Z ;; zero64 <- kconst i64t 0%Z ;;
  fz <- op1 "arith.bitcast" f32t [(zero32, i32t)] [] ;;
  one_bits <- kconst i32t 1065353216%Z ;;
  fone <- op1 "arith.bitcast" f32t [(one_bits, i32t)] [] ;;
  btrue <- kconst i1t 1%Z ;;
  kp <- imm "arith.addi" (wpic_kact c) 31 ;;
  nck0 <- imm "arith.divui" kp 32 ;;
  nch <- bin "arith.maxui" idx nck0 c1 ;;
  ngr0 <- imm "arith.addi" nch 3 ;;
  ngr <- imm "arith.divui" ngr0 4 ;;
  depth <- imm "arith.muli" nch 32 ;;
  pad <- ib "arith.subi" depth (wpic_kact c) ;;
  fast <- (if wpic_ab c then
             km32 <- imm "arith.remui" (wpic_kact c) 32 ;;
             f32_ok <- cmp Eq idx km32 c0 ;;
             fall <- cmpimm Eq (wpic_rows c) (wpic_rowcap c) ;;
             bin "arith.andi" i1t f32_ok fall
           else
             km4 <- imm "arith.remui" (wpic_kact c) 4 ;;
             cmp Eq idx km4 c0) ;;
  rows1 <- imm "arith.addi" (wpic_rows c) 127 ;;
  pairs <- imm "arith.divui" rows1 128 ;;
  btiles <- imm "arith.muli" pairs (wpc_tnc (wpic_n c)) ;;
  tup <- sel idx fast btiles c0 ;;
  cgrid <- kidx (wpic_grid c) ;;
  is_cons <- cmpimm ULt tid 256 ;;
  ret (mk_wpc_init_v c0 c1 tid bid zero32 ticks zero64 fz fone btrue nch ngr pad fast btiles tup cgrid is_cons).

(** Phase 1 copy offsets for converter thread [ct in 0..127] (byte offsets in [i64]). *)
Record wpic_copy_offs : Type := mk_wpic_copy_offs {
  wco_srcs : list nat; (* 8 byte offsets in i64 *)
  wco_dst0 : nat;      (* byte offset in i64 *)
  wco_dst1 : nat       (* byte offset in i64 *)
}.

Definition gen_wpic_copy_offs (ct : nat) : M wpic_copy_offs :=
  tn <- imm "arith.remui" ct 32 ;;
  tkg <- imm "arith.divui" ct 32 ;;
  tni <- icast tn i32t ;;
  tkgi <- icast tkg i32t ;;
  c4 <- kconst i32t 4%Z ;; c8 <- kconst i32t 8%Z ;; c32 <- kconst i32t 32%Z ;; c2 <- kconst i32t 2%Z ;;
  tn4 <- bin "arith.divui" i32t tni c4 ;;
  tnm4 <- bin "arith.remui" i32t tni c4 ;;
  tnm8 <- bin "arith.remui" i32t tni c8 ;;
  tkg8 <- bin "arith.muli" i32t tkgi c8 ;;
  tk256 <- bin "arith.muli" i32t tkg8 c32 ;;
  srcs <- mmap (fun t =>
    tc <- kconst i32t (Z.of_nat t) ;;
    tx <- bin "arith.xori" i32t tn4 tc ;;
    tx4 <- bin "arith.muli" i32t tx c4 ;;
    ty <- bin "arith.addi" i32t tx4 tnm4 ;;
    tz <- bin "arith.addi" i32t ty tk256 ;;
    tr <- kconst i32t (Z.of_nat (32 * t)) ;;
    sw <- bin "arith.addi" i32t tz tr ;;
    sb <- bin "arith.muli" i32t sw c4 ;;
    op1 "arith.extui" i64t [(sb, i32t)] []) (seq 0 8) ;;
  tn32 <- bin "arith.muli" i32t tni c32 ;;
  tkg2 <- bin "arith.muli" i32t tkgi c2 ;;
  let mk_dst (h : nat) : M nat :=
    th <- kconst i32t (Z.of_nat h) ;;
    tq <- bin "arith.addi" i32t tkg2 th ;;
    tw <- bin "arith.xori" i32t tq tnm8 ;;
    tw4 <- bin "arith.muli" i32t tw c4 ;;
    dw <- bin "arith.addi" i32t tn32 tw4 ;;
    db <- bin "arith.muli" i32t dw c4 ;;
    op1 "arith.extui" i64t [(db, i32t)] [] in
  dst0 <- mk_dst 0 ;;
  dst1 <- mk_dst 1 ;;
  ret (mk_wpic_copy_offs srcs dst0 dst1).

Definition gen_wpic_copy_blocks (src_buf dst_buf slot_bytes : nat) (offs : wpic_copy_offs)
    (blk_offs : list nat) : M unit :=
  let s_ref := mk_smem_slot_ref src_buf 0 in
  let d_ref := mk_smem_slot_ref dst_buf 0 in
  stores <- mmap (fun b_off =>
    xs <- mmap (fun s_off =>
            addr <- bin "arith.addi" i64t b_off s_off ;;
            d <- fresh ;;
            tg <- epb_tag ;;
            emit (AsyncNvvm (NvvmSmemLoadAt tg d s_ref (mk_cp_line (vreg addr) 0 slot_bytes ""%string 4 None []))) ;;;
            ret d) (wco_srcs offs) ;;
    d0 <- bin "arith.addi" i64t b_off (wco_dst0 offs) ;;
    d1 <- bin "arith.addi" i64t b_off (wco_dst1 offs) ;;
    ret [((nth 0 xs 0, nth 1 xs 0, nth 2 xs 0, nth 3 xs 0), mk_cp_line (vreg d0) 0 slot_bytes ""%string 16 None []);
         ((nth 4 xs 0, nth 5 xs 0, nth 6 xs 0, nth 7 xs 0), mk_cp_line (vreg d1) 0 slot_bytes ""%string 16 None [])]) blk_offs ;;
  match List.concat stores with
  | w0 :: ws =>
      tg <- epb_tag ;;
      emit (AsyncNvvm (NvvmSmemStoreVec4N tg d_ref w0 ws))
  | [] => ret tt
  end.

(** Copy the 5th B block (block 4, byte offset 16384) split across 2 converters (branch-free):
    cidx = 0 handles terms 0..3 -> dst0; cidx = 1 handles terms 4..7 -> dst1. *)
Definition gen_wpic_copy_b4_2c (offs : wpic_copy_offs) (cidx_is1 : nat) : M unit :=
  let s_ref := mk_smem_slot_ref 3 0 in
  let d_ref := mk_smem_slot_ref 2 0 in
  b4 <- kconst i64t 16384%Z ;;
  xs <- mmap (fun t =>
    s_off <- sel i64t cidx_is1 (nth (4 + t) (wco_srcs offs) 0) (nth t (wco_srcs offs) 0) ;;
    addr <- bin "arith.addi" i64t b4 s_off ;;
    d <- fresh ;;
    tg <- epb_tag ;;
    emit (AsyncNvvm (NvvmSmemLoadAt tg d s_ref (mk_cp_line (vreg addr) 0 wpic_b_bytes ""%string 4 None []))) ;;;
    ret d) (seq 0 4) ;;
  d_off <- sel i64t cidx_is1 (wco_dst1 offs) (wco_dst0 offs) ;;
  d_addr <- bin "arith.addi" i64t b4 d_off ;;
  tg <- epb_tag ;;
  emit (AsyncNvvm (NvvmSmemStoreVec4N tg d_ref
                     ((nth 0 xs 0, nth 1 xs 0, nth 2 xs 0, nth 3 xs 0),
                      mk_cp_line (vreg d_addr) 0 wpic_b_bytes ""%string 16 None []) [])).

(** Phase 2: split a batch of 16B vectors at byte offsets [cv_b + step*i] from [hi_buf] into
    [(hi_buf, lo_buf)]: reads [hi_buf], writes [lo_buf] immediately, returns [(hi_words, addr)] list
    to be written to [hi_buf] after the converter barrier. *)
Definition gen_wpic_split_read_lo (rc : wp_rna_consts) (hi_buf lo_buf slot_bytes : nat)
    (cv_b : nat) (step_bytes : nat) (idxs : list nat)
    : M (list ((nat * nat * nat * nat) * cp_line)) :=
  let hi_ref := mk_smem_slot_ref hi_buf 0 in
  let lo_ref := mk_smem_slot_ref lo_buf 0 in
  let split_word (x : nat) : M (nat * nat) :=
    h <- gen_wp_rna_i32 rc x ;;
    xf <- op1 "arith.bitcast" f32t [(x, i32t)] [] ;;
    hf <- op1 "arith.bitcast" f32t [(h, i32t)] [] ;;
    df <- bin "arith.subf" f32t xf hf ;;
    d <- op1 "arith.bitcast" i32t [(df, f32t)] [] ;;
    l <- gen_wp_rna_i32 rc d ;;
    ret (h, l) in
  pairs_hl <- mmap (fun i =>
    co <- kconst i64t (Z.of_nat (step_bytes * i)) ;;
    addr <- bin "arith.addi" i64t cv_b co ;;
    x0 <- fresh ;; x1 <- fresh ;; x2 <- fresh ;; x3 <- fresh ;;
    tg <- epb_tag ;;
    emit (AsyncNvvm (NvvmSmemLoadVec4At tg x0 x1 x2 x3 hi_ref (mk_cp_line (vreg addr) 0 slot_bytes ""%string 16 None []))) ;;;
    p0 <- split_word x0 ;; let '(h0, l0) := p0 in
    p1 <- split_word x1 ;; let '(h1, l1) := p1 in
    p2 <- split_word x2 ;; let '(h2, l2) := p2 in
    p3 <- split_word x3 ;; let '(h3, l3) := p3 in
    let ln := mk_cp_line (vreg addr) 0 slot_bytes ""%string 16 None [] in
    ret (((h0, h1, h2, h3), ln), ((l0, l1, l2, l3), ln))) idxs ;;
  let los := map snd pairs_hl in
  let his := map fst pairs_hl in
  (match los with
   | w0 :: ws =>
       tg <- epb_tag ;;
       emit (AsyncNvvm (NvvmSmemStoreVec4N tg lo_ref w0 ws))
   | [] => ret tt
   end) ;;;
  ret his.

Definition gen_wpic_store_his (hi_buf : nat) (his : list ((nat * nat * nat * nat) * cp_line)) : M unit :=
  match his with
  | w0 :: ws =>
      tg <- epb_tag ;;
      emit (AsyncNvvm (NvvmSmemStoreVec4N tg (mk_smem_slot_ref hi_buf 0) w0 ws))
  | [] => ret tt
  end.

Definition wpic_conv_bar (c : wpic_cfg) : M unit :=
  let th := wpic_prod_threads c in
  let th_ssa := ("%pc_bar_th" ++ nvvm_nat th)%string in
  emit (AsyncNvvm (NvvmNamedBarrier "%pc_conv_bar_id"%string th_ssa 4 th)).

Definition gen_wpic_conv (c : wpic_cfg) (rc : wp_rna_consts) (ct cidx_is1 cv_b : nat)
    (offs_opt : option wpic_copy_offs) : M unit :=
  (* Phase 1: transpose N-major raw operands from lo_buf -> hi_buf *)
  (if wpic_at c || negb (wpic_bt c) then
     offs <- (match offs_opt with Some o => ret o | None => gen_wpic_copy_offs ct end) ;;
     if wpic_c2 c then
       (* 2 converters: round 0 copies blk (0+cidx), round 1 copies blk (2+cidx), round 2 copies B blk 4 *)
       c0_64 <- kconst i64t 0%Z ;; c4096 <- kconst i64t 4096%Z ;;
       c8192 <- kconst i64t 8192%Z ;; c12288 <- kconst i64t 12288%Z ;;
       b0 <- sel i64t cidx_is1 c4096 c0_64 ;;
       b1 <- sel i64t cidx_is1 c12288 c8192 ;;
       (if wpic_at c then gen_wpic_copy_blocks 1 0 wpic_a_bytes offs [b0] else ret tt) ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_blocks 3 2 wpic_b_bytes offs [b0] else ret tt) ;;;
       wpic_conv_bar c ;;;
       (if wpic_at c then gen_wpic_copy_blocks 1 0 wpic_a_bytes offs [b1] else ret tt) ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_blocks 3 2 wpic_b_bytes offs [b1] else ret tt) ;;;
       wpic_conv_bar c ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_b4_2c offs cidx_is1 ;;; wpic_conv_bar c else ret tt)
     else
       (* 1 converter: rounds of 2 blocks at a time (16 regs max) *)
       c0_64 <- kconst i64t 0%Z ;; c4096 <- kconst i64t 4096%Z ;;
       c8192 <- kconst i64t 8192%Z ;; c12288 <- kconst i64t 12288%Z ;; c16384 <- kconst i64t 16384%Z ;;
       (if wpic_at c then gen_wpic_copy_blocks 1 0 wpic_a_bytes offs [c0_64; c4096] else ret tt) ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_blocks 3 2 wpic_b_bytes offs [c0_64; c4096] else ret tt) ;;;
       wpic_conv_bar c ;;;
       (if wpic_at c then gen_wpic_copy_blocks 1 0 wpic_a_bytes offs [c8192; c12288] else ret tt) ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_blocks 3 2 wpic_b_bytes offs [c8192; c12288] else ret tt) ;;;
       wpic_conv_bar c ;;;
       (if negb (wpic_bt c) then gen_wpic_copy_blocks 3 2 wpic_b_bytes offs [c16384] ;;; wpic_conv_bar c else ret tt)
   else ret tt) ;;;
  (* Phase 2: staggered TF32 split of buf 0 -> (buf 0, buf 1) and buf 2 -> (buf 2, buf 3) *)
  let step_b := if wpic_c2 c then 4096 else 2048 in
  let rounds :=
    if wpic_c2 c then
      [([0; 1], [0; 1]); ([2; 3], [2; 3; 4])]
    else
      [([0; 1], [0; 1]); ([2; 3], [2; 3; 4]); ([4; 5], [5; 6]); ([6; 7], [7; 8; 9])] in
  let fix go (rs : list (list nat * list nat)) : M unit :=
    match rs with
    | [] => ret tt
    | (ai, bi) :: rest =>
        his_a <- gen_wpic_split_read_lo rc 0 1 wpic_a_bytes cv_b step_b ai ;;
        wpic_conv_bar c ;;;
        gen_wpic_store_his 0 his_a ;;;
        his_b <- gen_wpic_split_read_lo rc 2 3 wpic_b_bytes cv_b step_b bi ;;
        wpic_conv_bar c ;;;
        gen_wpic_store_his 2 his_b ;;;
        go rest
    end in
  go rounds.

Definition gen_wpic_fallback (c : wpic_cfg) (iv : wpc_init_v) (rc : wp_rna_consts)
    (lt row0 col0 : nat) : M unit :=
  let batched := negb (Nat.eqb (wpic_rb c) 0) in
  c_fe_cnt <- kidx ((64 * wpc_bn) / 128) ;;
  fi_iv <- fresh ;;
  bd <- region (
    fi128 <- imm "arith.muli" fi_iv 128 ;;
    fe <- ib "arith.addi" lt fi128 ;;
    frr <- imm "arith.divui" fe wpc_bn ;;
    fcc <- imm "arith.remui" fe wpc_bn ;;
    frow <- ib "arith.addi" row0 frr ;;
    fcol <- ib "arith.addi" col0 fcc ;;
    fr1 <- cmp ULt idx frow (wpic_rows c) ;;
    fc1 <- cmpimm ULt fcol (wpic_n c) ;;
    fok <- bin "arith.andi" i1t fr1 fc1 ;;
    inner_if <- region (
      fab <- (if wpic_at c then ret frow
              else if wpic_ab c then
                faq <- imm "arith.divui" frow (wpic_rb c) ;;
                far <- imm "arith.remui" frow (wpic_rb c) ;;
                fas <- imm "arith.muli" faq (wpic_sa c) ;;
                fap <- imm "arith.muli" far (wpic_p c) ;;
                ib "arith.addi" fas fap
              else imm "arith.muli" frow (wpic_p c)) ;;
      fbo <- (if batched then
                fbq <- imm "arith.divui" frow (wpic_rb c) ;;
                imm "arith.muli" fbq (wpic_sb c)
              else ret (wpi_c0 iv)) ;;
      fbc <- (if wpic_bt c then imm "arith.muli" fcol (wpic_bq c) else ret fcol) ;;
      fbb <- ib "arith.addi" fbo fbc ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      kloop <- region (
        fak <- (if wpic_at c then imm "arith.muli" fk (wpic_p c) else ret fk) ;;
        fai <- ib "arith.addi" fab fak ;;
        fbk <- (if wpic_bt c then ret fk else imm "arith.muli" fk (wpic_n c)) ;;
        fbi <- ib "arith.addi" fbb fbk ;;
        fav <- op1 "memref.load" f32t [(wpic_a c, wpic_aty c); (fai, idx)] [] ;;
        faw <- op1 "arith.bitcast" i32t [(fav, f32t)] [] ;;
        fah <- gen_wp_rna_f32 rc faw ;;
        fad <- bin "arith.subf" f32t fav fah ;;
        fadw <- op1 "arith.bitcast" i32t [(fad, f32t)] [] ;;
        fal <- gen_wp_rna_f32 rc fadw ;;
        fbv <- op1 "memref.load" f32t [(wpic_b c, wpic_bty c); (fbi, idx)] [] ;;
        fbw <- op1 "arith.bitcast" i32t [(fbv, f32t)] [] ;;
        fbh <- gen_wp_rna_f32 rc fbw ;;
        fbd <- bin "arith.subf" f32t fbv fbh ;;
        fbdw <- op1 "arith.bitcast" i32t [(fbd, f32t)] [] ;;
        fbl <- gen_wp_rna_f32 rc fbdw ;;
        ft1 <- op1 "math.fma" f32t [(fal, f32t); (fbh, f32t); (facc, f32t)] [] ;;
        ft2 <- op1 "math.fma" f32t [(fah, f32t); (fbl, f32t); (ft1, f32t)] [] ;;
        op1 "math.fma" f32t [(fah, f32t); (fbh, f32t); (ft2, f32t)] []) ;;
      emit (AsyncFor (vreg fk) "%c0"%string (vreg (wpic_kact c)) "%c1"%string
              [LaAcc facc (wpi_fz iv) (fst kloop) fsum f32t] (snd kloop)) ;;;
      fgo <- imm "arith.muli" frow (wpic_n c) ;;
      fgi <- ib "arith.addi" fgo fcol ;;
      emit (AsyncPrim (mkp "memref.store" [(fsum, f32t); (wpic_c c, wpic_cty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd inner_if))) ;;
  emit (AsyncFor (vreg fi_iv) "%c0"%string (vreg c_fe_cnt) "%c1"%string [] (snd bd)).

Definition gen_wpic_kernel (c : wpic_cfg) : M pckx_kernel :=
  let batched := negb (Nat.eqb (wpic_rb c) 0) in
  let tnc := wpc_tnc (wpic_n c) in
  let m_raw := mk_mbar_ref (2 * wpc_R) in
  ini <- region (gen_wpic_init c) ;;
  let iv := fst ini in
  (* Producer / converter *)
  ppre <- region (
    tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wpic_tma c))) ;;;
    tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wpic_tmb c))) ;;;
    pt <- imm "arith.subi" (wpi_tid iv) 256 ;;
    ct <- imm "arith.remui" pt 128 ;;
    cidx <- imm "arith.divui" pt 128 ;;
    cidx_is1 <- cmp Eq idx cidx (wpi_c1 iv) ;;
    ct16 <- imm "arith.muli" ct 16 ;;
    cv_idx <- (if wpic_c2 c then
                 cidx2048 <- imm "arith.muli" cidx 2048 ;;
                 ib "arith.addi" ct16 cidx2048
               else ret ct16) ;;
    cv_b <- icast cv_idx i64t ;;
    rc_p <- gen_wp_rna_consts ;;
    (* For 1c (40 regs), hoist Phase 1 copy offsets; for 2c (32 regs), recompute per chunk to avoid spills *)
    offs_opt <- (if negb (wpic_c2 c) && (wpic_at c || negb (wpic_bt c)) then
                   o <- gen_wpic_copy_offs ct ;; ret (Some o)
                 else ret None) ;;
    ret (tmap, tmbp, ct, cidx_is1, cv_b, rc_p, offs_opt)) ;;
  let '(tmap, tmbp, ct, cidx_is1, cv_b, rc_p, offs_opt) := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (
    prp <- imm "arith.divui" ptiv tnc ;;
    pct <- imm "arith.remui" ptiv tnc ;;
    prow <- imm "arith.muli" prp 128 ;;
    pcol <- imm "arith.muli" pct wpc_bn ;;
    pcoli <- icast pcol i32t ;;
    bat_info <- (if batched then
                   pbat <- imm "arith.divui" prow (wpic_rb c) ;;
                   prin <- imm "arith.remui" prow (wpic_rb c) ;;
                   pbati <- icast pbat i32t ;;
                   ret (pbat, prin, pbati)
                 else ret (wpi_c0 iv, prow, wpi_zero32 iv)) ;;
    let '(pbat, prin, pbati) := bat_info in
    arowi <- (if wpic_ab c then icast prin i32t else icast prow i32t) ;;
    qa <- (if wpic_ab c then imm "arith.muli" pbat (wpic_sa c) else ret (wpi_c0 iv)) ;;
    qb <- (if wpic_bs c then imm "arith.muli" pbat (wpic_sb c) else ret (wpi_c0 iv)) ;;
    ret (arowi, pcoli, pbati, qa, qb)) ;;
  let '(arowi, pcoli, pbati, qa, qb) := fst ptile in
  pk <- fresh ;;
  pmid <- region (
    pk32 <- imm "arith.muli" pk wpc_ch ;;
    kx <- ib "arith.subi" pk32 (wpi_pad iv) ;;
    kxi <- icast kx i32t ;;
    akxi <- (if wpic_ab c then akx <- ib "arith.addi" qa kx ;; icast akx i32t else ret kxi) ;;
    bkxi <- (if wpic_bs c then bkx <- ib "arith.addi" qb kx ;; icast bkx i32t else ret kxi) ;;
    arows <- (if wpic_at c then
                mmap (fun j => if Nat.eqb j 0 then ret arowi
                               else cj <- kconst i32t (Z.of_nat (32 * j)) ;; bin "arith.addi" i32t arowi cj) (seq 0 4)
              else ret []) ;;
    bcols <- (if negb (wpic_bt c) then
                mmap (fun j => if Nat.eqb j 0 then ret pcoli
                               else cj <- kconst i32t (Z.of_nat (32 * j)) ;; bin "arith.addi" i32t pcoli cj) (seq 0 5)
              else ret []) ;;
    ret (kxi, akxi, bkxi, arows, bcols)) ;;
  let '(kxi, akxi, bkxi, arows, bcols) := fst pmid in
  let bat_coords := if batched then [vreg pbati] else [] in
  let a_tma :=
    if wpic_at c then
      NvvmCpAsyncBulkTensorLoadN "%tma_a"%string (mk_smem_slot_ref 1 0) (vreg tmap) m_raw
        (0, [vreg (nth 0 arows 0); vreg kxi], 4096)
        [(4096, [vreg (nth 1 arows 0); vreg kxi], 4096);
         (8192, [vreg (nth 2 arows 0); vreg kxi], 4096);
         (12288, [vreg (nth 3 arows 0); vreg kxi], 4096)]
    else
      NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg tmap) m_raw
        [vreg akxi; vreg arowi] None wpic_a_bytes in
  let b_tma :=
    if wpic_bt c then
      if wpic_bs c then
        NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 2 0) (vreg tmbp) m_raw
          [vreg bkxi; vreg pcoli] None wpic_b_bytes
      else
        NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 2 0) (vreg tmbp) m_raw
          ([vreg kxi; vreg pcoli] ++ bat_coords) None wpic_b_bytes
    else
      NvvmCpAsyncBulkTensorLoadN "%tma_b"%string (mk_smem_slot_ref 3 0) (vreg tmbp) m_raw
        (0, [vreg (nth 0 bcols 0); vreg kxi] ++ bat_coords, 4096)
        [(4096, [vreg (nth 1 bcols 0); vreg kxi] ++ bat_coords, 4096);
         (8192, [vreg (nth 2 bcols 0); vreg kxi] ++ bat_coords, 4096);
         (12288, [vreg (nth 3 bcols 0); vreg kxi] ++ bat_coords, 4096);
         (16384, [vreg (nth 4 bcols 0); vreg kxi] ++ bat_coords, 4096)] in
  pconv <- region (gen_wpic_conv c rc_p ct cidx_is1 cv_b offs_opt) ;;
  (* Consumer *)
  cpre <- region (
    j <- imm "arith.divui" (wpi_tid iv) 128 ;;
    lt <- imm "arith.remui" (wpi_tid iv) 128 ;;
    lane <- imm "arith.remui" lt 32 ;;
    warp <- imm "arith.divui" lt 32 ;;
    g4 <- imm "arith.divui" lane 4 ;;
    q <- imm "arith.remui" lane 4 ;;
    w16 <- imm "arith.muli" warp 16 ;;
    w16g <- ib "arith.addi" w16 g4 ;;
    q2 <- imm "arith.muli" q 2 ;;
    j64 <- imm "arith.muli" j 64 ;;
    j8192 <- imm "arith.muli" j 8192 ;;
    off_a <- icast j8192 i64t ;;
    lt16 <- imm "arith.muli" lt 16 ;;
    lt16_64 <- icast lt16 i64t ;;
    a_rd_base <- bin "arith.addi" i64t off_a lt16_64 ;;
    gc <- gen_wp_guard_consts ;;
    rc <- gen_wp_rna_consts ;;
    (* Off-fast-path fallback inside consumer (224/232 regs, runs when !fast; tup=0 skips tile loop) *)
    nfast <- bin "arith.xori" i1t (wpi_fast iv) (wpi_true iv) ;;
    fb_all <- region (
      fhas <- cmp ULt idx (wpi_bid iv) (wpi_btiles iv) ;;
      frem0 <- ib "arith.subi" (wpi_btiles iv) (wpi_bid iv) ;;
      frem1 <- imm "arith.addi" frem0 (wpic_grid c - 1) ;;
      fmt0 <- imm "arith.divui" frem1 (wpic_grid c) ;;
      fmt <- sel idx fhas fmt0 (wpi_c0 iv) ;;
      ftt <- fresh ;;
      fbt_bd <- region (
        fttg <- imm "arith.muli" ftt (wpic_grid c) ;;
        fbt <- ib "arith.addi" (wpi_bid iv) fttg ;;
        frp <- imm "arith.divui" fbt tnc ;;
        fctl <- imm "arith.remui" fbt tnc ;;
        frp128 <- imm "arith.muli" frp 128 ;;
        frow0 <- ib "arith.addi" frp128 j64 ;;
        fcol0 <- imm "arith.muli" fctl wpc_bn ;;
        gen_wpic_fallback c iv rc lt frow0 fcol0) ;;
      emit (AsyncFor (vreg ftt) "%c0"%string (vreg fmt) "%c1"%string [] (snd fbt_bd))) ;;
    emit (AsyncLocalIf (vreg nfast) (snd fb_all)) ;;;
    ret (lt, w16g, q2, j64, off_a, a_rd_base, lt16_64, gc, rc)) ;;
  let '(lt, w16g, q2, j64, off_a, a_rd_base, lt16_64, gc, rc) := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (
    rp <- imm "arith.divui" ctiv tnc ;;
    ctl <- imm "arith.remui" ctiv tnc ;;
    rp128 <- imm "arith.muli" rp 128 ;;
    row0 <- ib "arith.addi" rp128 j64 ;;
    col0 <- imm "arith.muli" ctl wpc_bn ;;
    ret (row0, col0)) ;;
  let '(row0, col0) := fst ctile in
  (* Promotion group loop *)
  gi <- fresh ;;
  main_args <- mmap (fun _ => fresh) (seq 0 wpc_d_regs) ;;
  main_outs <- mmap (fun _ => fresh) (seq 0 wpc_d_regs) ;;
  gflag_arg <- fresh ;; gflag_out <- fresh ;; gflag_in_out <- fresh ;;
  gpre <- region (
    gc0 <- imm "arith.muli" gi 4 ;;
    grem <- ib "arith.subi" (wpi_nch iv) gc0 ;;
    c4 <- kidx 4 ;;
    gcnt <- bin "arith.minui" idx grem c4 ;;
    gcnt_m1 <- ib "arith.subi" gcnt (wpi_c1 iv) ;;
    acc_init <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc_init) wpc_bn (wpic_grp c))) ;;;
    ret (gcnt, gcnt_m1, acc_init)) ;;
  let '(gcnt, gcnt_m1, acc_init) := fst gpre in
  (* Inner chunk loop *)
  ck <- fresh ;;
  acc_arg <- fresh ;; acc_out <- fresh ;;
  hflag_arg <- fresh ;;
  crd_inner <- region (
    let a_offs := map (fun i => 2048 * i) (seq 0 4) in
    let b_offs := map (fun i => 2048 * i) (seq 0 10) in
    st1 <- gen_wp_check_series gc (mk_smem_slot_ref 0 0) wpic_a_bytes a_rd_base a_offs
             (wgc_wzero gc, wgc_wzero gc, wgc_wm1 gc) ;;
    st2 <- gen_wp_check_series gc (mk_smem_slot_ref 1 0) wpic_a_bytes a_rd_base a_offs st1 ;;
    st3 <- gen_wp_check_series gc (mk_smem_slot_ref 2 0) wpic_b_bytes lt16_64 b_offs st2 ;;
    st4 <- gen_wp_check_series gc (mk_smem_slot_ref 3 0) wpic_b_bytes lt16_64 b_offs st3 ;;
    gen_wp_finish_guard gc st4 hflag_arg) ;;
  hflag_next <- fresh ;;
  let crd_stmt := AsyncBranchIfV (vreg hflag_arg) [mk_br_res (fst crd_inner) hflag_arg hflag_next i1t] (snd crd_inner) AsyncSkip in
  ciss <- region (gen_wp_iss 0 1 2 3 (wpic_grp c) off_a off_a (wpi_zero64 iv) (wpi_zero64 iv) acc_arg) ;;
  let acc_next := fst ciss in
  cmid <- region (
    pend <- cmp Ne idx ck (wpi_c0 iv) ;;
    last <- cmp Eq idx ck gcnt_m1 ;;
    ret (pend, last)) ;;
  let '(pend, last) := fst cmid in
  gpost <- region (
    d0 <- fresh ;; ds <- mmap (fun _ => fresh) (seq 0 (wpc_d_regs - 1)) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) wpc_bn (wpic_grp c) d0 ds)) ;;;
    mns <- mmap (fun p => op1 "math.fma" f32t [(wpi_fone iv, f32t); (fst p, f32t); (snd p, f32t)] [])
             (combine (d0 :: ds) main_args) ;;
    gf_nx <- bin "arith.andi" i1t gflag_in_out (wpi_true iv) ;;
    ret (mns, gf_nx)) ;;
  let '(main_nexts, gflag_next) := fst gpost in
  (* Tile epilogue: private 4-warp vote per consumer role, then epilogue or fallback *)
  let mk_vote_arm (role_idx : nat) : M async_mlir_stmt :=
    let vb := mk_smem_slot_ref (4 + role_idx) 0 in
    let bid_ssa := ("%pc_bar_id" ++ nvvm_nat role_idx)%string in
    let th_ssa := "%pc_bar_th128"%string in
    let vs_tag := ("%pc_vs" ++ nvvm_nat role_idx)%string in
    let vr_ssa := ("%pc_vall" ++ nvvm_nat role_idx)%string in
    let vote_blk :=
      AsyncSeq (AsyncNvvm (NvvmVoteStore vs_tag vb 4 (vreg gflag_out)))
        (AsyncSeq (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))
          (AsyncSeq (AsyncNvvm (NvvmVoteRead vr_ssa [(vb, 4)]))
            (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128)))) in
    epi_b <- region (gen_wp_epilogue (wpic_c c) (wpic_cty c) (wpic_ctext c) (wpic_rows c) (wpic_n c)
                       (wpic_pairs c) None [] (wpi_c0 iv) row0 col0 w16g q2 main_outs) ;;
    fb_b <- region (gen_wpic_fallback c iv rc lt row0 col0) ;;
    ret (AsyncSeq vote_blk (AsyncBranchIf vr_ssa (snd epi_b) (Some (snd fb_b)))) in
  arm0 <- mk_vote_arm 0 ;;
  arm1 <- mk_vote_arm 1 ;;
  let epi_stmt := AsyncRoleIf "%pc_is_c0"%string [0] false arm0 (Some arm1) in
  let group_accs :=
    map (fun '((a, nx), out) => LaAcc a (wpi_fz iv) nx out f32t) (combine (combine main_args main_nexts) main_outs) ++
    [LaAcc gflag_arg (wpi_true iv) gflag_next gflag_out i1t] in
  let cons_accs :=
    [LaWgAcc (vreg acc_arg) (vreg acc_init) (vreg acc_next) (vreg acc_out) wpc_bn (wpic_grp c);
     LaAcc hflag_arg gflag_arg hflag_next gflag_in_out i1t] in
  ret (mk_pckx_kernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string "%pc_init_prod"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         (if wpic_c2 c then 32 else 40) (if wpic_c2 c then 224 else 232)
         (vreg ctiv) (vreg ptiv)
         (vreg (wpi_bid iv)) (vreg (wpi_tup iv)) (vreg (wpi_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wpi_nch iv)) (vreg (wpi_ticks iv))
         "%pc_prod_par"%string "%pc_raw_par"%string "%pc_cons_par"%string
         "%pc_pft"%string "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string wpic_tx_bytes
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) [a_tma; b_tma] (snd pconv) AsyncSkip
         (snd cpre) (snd ctile)
         (vreg gi) (vreg (wpi_ngr iv)) "%pc_gg"%string group_accs (snd gpre) (vreg gcnt) (snd gpost)
         cons_accs
         AsyncSkip crd_stmt (snd ciss) (snd cmid)
         (vreg pend) (vreg last) epi_stmt AsyncSkip AsyncSkip).

Definition wpic_kernel (c : wpic_cfg) : pckx_kernel :=
  fst (gen_wpic_kernel c (mk_gst (S (wpic_grp c)) [])).

Definition wpic_prog (c : wpic_cfg) (k : pckx_kernel) : async_mlir_stmt :=
  pckx_prog wpc_n_cons (wpic_prod_threads c) wpc_R true true true true k.

Definition wpic_uc (c : wpic_cfg) (k : pckx_kernel) : list string :=
  stmt_branch_conds (wpic_prog c k).

Definition wpic_gate (c : wpic_cfg) (k : pckx_kernel) : bool :=
  pckx_gate wpic_rs wpc_n_cons (wpic_prod_threads c) wpc_R true true true true
    wpic_ob (wpic_raw_ob c) wpic_vote_bufs wpic_bulk_bufs [wpic_grp c]
    (wpic_uc c k) (wpic_sig_args c) wpic_plan k.

Definition wpic_rp (c : wpic_cfg) : pc_ring_params :=
  pckx_rp wpic_rs wpc_n_cons (wpic_prod_threads c) wpc_R true true true
    wpic_ob (wpic_raw_ob c) wpic_vote_bufs wpic_bulk_bufs [wpic_grp c].

Definition wpic_trace (c : wpic_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckx_kernel)
    : role_progs :=
  pckx_trace wpic_rs wpc_n_cons (wpic_prod_threads c) wpc_R true true true true
    wpic_ob (wpic_raw_ob c) wpic_vote_bufs wpic_bulk_bufs [wpic_grp c] bo tc T C k.

Theorem wpic_gate_sound : forall c k,
  wpic_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wpic_rp c)) (wpic_trace c bo tc T C k).
Proof.
  intros c k H.
  exact (pckx_gate_sound wpic_rs wpc_n_cons (wpic_prod_threads c) wpc_R true true true true
           wpic_ob (wpic_raw_ob c) wpic_vote_bufs wpic_bulk_bufs [wpic_grp c]
           (wpic_uc c k) (wpic_sig_args c) wpic_plan k H).
Qed.

Definition wpic_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wpic_cfg) (ind : string) (k : pckx_kernel) : string :=
  pckx_print_body wpic_rs wpc_n_cons (wpic_prod_threads c) wpc_R true true true true
    rp rt wpic_plan ind k.
