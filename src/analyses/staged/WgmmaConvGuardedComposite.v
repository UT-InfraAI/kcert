(** * Hopper S3 Guarded 288-Thread [WgmmaConv] and Folded TMA Store [WgmmaFoldedTma] Composites
    (KCert #1706 Wave 3 Slice 3)

    Two unified [pckx_kernel] generators (analyses/staged/AsyncWgmmaPhasedExt.v), both proved
    [bridge_safe /\ thread_phased] via [AsyncWgmmaPhasedExt.pckx_gate_sound] and [PhasedKnow.pc_program_sound]:
    1. [wcg_kernel] — Guarded 288-thread [WgmmaConv] ([conv_63], [l2_25_87], and general
       non-im2col 2D convolution with [CH in {16, 32}], [OC in {32, 64, 128, 256}], both
       pixel-aligned and rectangular [RECT = true], optional general scalar epilogue, private
       consumer 4-warp vote banks, and exact [tg_source_chain] scalar fallback).
    2. [wcf_kernel] — Folded TMA bulk-store epilogue [WgmmaFoldedTma] (guard-free im2col
       [wgmma] with [wcf_coordinates], consumer-private 8 KB staging buffers, 8 [EpiBulk]
       folded TMA stores via [NvvmSmemStoreVec2N] + [fence.proxy] + [nvvm.barrier] + elected
       [cp.async.bulk.tensor.global.shared.cta] + [bulk.commit/wait_group 0], and partial-batch
       scalar fallback). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  FloatingHardware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep
  Tf32MmaContraction WgmmaTf32Contraction.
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

(** ** Shared helpers *)

Definition gstore (o : nat) (oty : normalized_type) (val ix : nat) : M unit :=
  emit (AsyncPrim (mkp "memref.store" [(val, f32t); (o, oty); (ix, idx)] [] [])).

Definition gen_tf32_rna (wmag winf whalf wkeep wnan word_i32 : nat) : M nat :=
  m <- bin "arith.andi" i32t word_i32 wmag ;;
  n <- cmp UGt i32t m winf ;;
  a <- bin "arith.addi" i32t word_i32 whalf ;;
  k <- bin "arith.andi" i32t a wkeep ;;
  s <- sel i32t n wnan k ;;
  op1 "arith.bitcast" f32t [(s, i32t)] [].

Definition gen_fword_rna (wmag winf whalf wkeep wnan view_id : nat) (view_ty : normalized_type) (ix : nat) : M nat :=
  v <- op1 "memref.load" f32t [(view_id, view_ty); (ix, idx)] [] ;;
  w <- op1 "arith.bitcast" i32t [(v, f32t)] [] ;;
  gen_tf32_rna wmag winf whalf wkeep wnan w.

(** ** Part 1: Guarded 288-thread [WgmmaConv] composite *)

Record wcg_cfg : Type := mk_wcg_cfg {
  wcg_ch : nat;
  wcg_oc : nat;
  wcg_grid : nat;
  wcg_rect : bool;
  wcg_ic : nat;
  wcg_h : nat;
  wcg_wf : nat;
  wcg_oh : nat;
  wcg_ow : nat;
  wcg_op : nat;
  wcg_th : nat;
  wcg_tw : nat;
  wcg_ct : nat;
  wcg_tpb : nat;
  wcg_kh : nat;
  wcg_kw : nat;
  wcg_kwf : nat;
  wcg_dh : nat;
  wcg_sh : nat;
  wcg_ph : nat;
  wcg_pw : nat;
  wcg_pwf : nat;
  wcg_k : nat;
  wcg_cpt : nat;
  wcg_rowch : nat;
  wcg_nch : nat;
  wcg_box_shift : nat;
  wcg_box_left : nat;
  wcg_x : nat;
  wcg_w : nat;
  wcg_o : nat;
  wcg_rows : nat;
  wcg_tma : nat;
  wcg_tmb : nat;
  wcg_grp0 : nat;
  wcg_xty : normalized_type;
  wcg_wty : normalized_type;
  wcg_oty : normalized_type;
  wcg_otext : string;
  wcg_sig_args : list (string * string);
  wcg_epi : option wcc_epilogue
}.

Definition wcg_n_cons : nat := 2.
Definition wcg_prod_threads : nat := 32.
Definition wcg_R : nat := 4.
Definition wcg_ob : list nat := [0; 1].
Definition wcg_raw_ob : list nat := [].
Definition wcg_vote_bufs : list (role_id * nat) := [(0, 2); (1, 3)].
Definition wcg_bulk_bufs : list (role_id * nat) := [].

Definition wcg_a_bytes (c : wcg_cfg) : nat := 512 * wcg_ch c.
Definition wcg_b_bytes (c : wcg_cfg) : nat := 4 * wcg_oc c * wcg_ch c.
Definition wcg_tx_bytes (c : wcg_cfg) : nat := wcg_a_bytes c + wcg_b_bytes c.

Definition wcg_rs : ring_spec :=
  mk_ring_spec
    [0; 1; 2]
    wcg_R
    (fun b => if b <? 2 then wcg_R else 1)
    (fun b => match b with 0 => 0 | 1 => wcg_R | 2 => 2 * wcg_R | _ => 2 * wcg_R + 1 end)
    wcg_R
    true
    (fun m => Nat.leb wcg_R m)
    (fun _ => 2).

Definition wcg_plan (c : wcg_cfg) : smem_plan :=
  let ab := wcg_a_bytes c in
  let bb := wcg_b_bytes c in
  let a_tot := wcg_R * ab in
  let b_tot := wcg_R * bb in
  let v0_off := a_tot + b_tot in
  let v1_off := v0_off + 16 in
  let mbar_off := v1_off + 16 in
  mk_smem_plan
    [mk_smem_region 0 0 ab;
     mk_smem_region 1 a_tot bb;
     mk_smem_region 2 v0_off 16;
     mk_smem_region 3 v1_off 16]
    mbar_off
    (mbar_off + 1120).

Definition wcg_slice_const (ch q : nat) : Z :=
  wg_descriptor_encode
    {| wg_start := Z.of_nat (2 * q);
       wg_leading := 1%Z;
       wg_stride := Z.of_nat (2 * ch);
       wg_base_offset := 0%Z;
       wg_swizzle_mode := if Nat.eqb ch 16 then WgSwizzle64 else WgSwizzle128 |}.

Record wcg_init_v : Type := mk_wcg_init_v {
  wgi_c0 : nat; wgi_c1 : nat;
  wgi_tid : nat; wgi_bid : nat;
  wgi_zero32 : nat; wgi_ticks : nat; wgi_zero64 : nat;
  wgi_btiles : nat; wgi_grid : nat;
  wgi_chunks : nat; wgi_chunks_m1 : nat
}.

Definition gen_wcg_init (c : wcg_cfg) : M wcg_init_v :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0 ;; ticks <- kconst i32t 10000000 ;; zero64 <- kconst i64t 0 ;;
  let oc := wcg_oc c in
  r1 <- imm "arith.addi" (wcg_rows c) (oc - 1) ;;
  nbat <- imm "arith.divui" r1 oc ;;
  btiles <- imm "arith.muli" nbat (wcg_tpb c) ;;
  cgrid <- kidx (wcg_grid c) ;;
  chunks <- kidx (wcg_nch c) ;;
  chunks_m1 <- kidx (wcg_nch c - 1) ;;
  ret (mk_wcg_init_v c0 c1 tid bid zero32 ticks zero64 btiles cgrid chunks chunks_m1).

Record wcg_prod_v : Type := mk_wcg_prod_v {
  wgpv_tmap : nat; wgpv_tmbp : nat;
  wgpv_pw : nat; wgpv_ph : nat
}.

Definition gen_wcg_prod_pre (c : wcg_cfg) : M wcg_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wcg_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wcg_tmb c))) ;;;
  pw <- kconst i32t (Z.of_nat (if wcg_rect c then wcg_box_left c else wcg_pw c)) ;;
  ph <- kconst i32t (Z.of_nat (wcg_ph c)) ;;
  ret (mk_wcg_prod_v tmap tmbp pw ph).

Record wcg_ptile_v : Type := mk_wcg_ptile_v {
  wgpt_pbi : nat; wgpt_poh0 : nat; wgpt_pow0 : nat
}.

Definition gen_wcg_prod_tile (c : wcg_cfg) (ptiv : nat) : M wcg_ptile_v :=
  pb <- imm "arith.divui" ptiv (wcg_tpb c) ;;
  pt <- imm "arith.remui" ptiv (wcg_tpb c) ;;
  prt <- imm "arith.divui" pt (wcg_ct c) ;;
  pct <- imm "arith.remui" pt (wcg_ct c) ;;
  poh0 <- imm "arith.muli" prt (wcg_th c) ;;
  pow0 <- imm "arith.muli" pct (wcg_tw c) ;;
  pbi <- icast pb i32t ;;
  ret (mk_wcg_ptile_v pbi poh0 pow0).

Record wcg_pchunk_v : Type := mk_wcg_pchunk_v {
  wgpc_chi : nat; wgpc_bchi : nat; wgpc_tapi : nat;
  wgpc_cw : nat; wgpc_cy : nat
}.

Definition gen_wcg_prod_chunk (c : wcg_cfg) (pv : wcg_prod_v) (tv : wcg_ptile_v) (pc : nat) : M wcg_pchunk_v :=
  coords <- (
    if wcg_rect c then
      pkh <- imm "arith.divui" pc (wcg_rowch c) ;;
      pjc <- imm "arith.remui" pc (wcg_rowch c) ;;
      pjj <- imm "arith.muli" pjc (wcg_ch c) ;;
      pz <- imm "arith.addi" pjj (wcg_box_shift c) ;;
      pkw <- imm "arith.divui" pz (wcg_ic c) ;;
      pch <- imm "arith.remui" pz (wcg_ic c) ;;
      ret (pkh, pkw, pch, pjj, pkh)
    else
      ptap <- imm "arith.divui" pc (wcg_cpt c) ;;
      pcc <- imm "arith.remui" pc (wcg_cpt c) ;;
      pkh <- imm "arith.divui" ptap (wcg_kw c) ;;
      pkw <- imm "arith.remui" ptap (wcg_kw c) ;;
      pch <- imm "arith.muli" pcc (wcg_ch c) ;;
      ret (pkh, pkw, pch, pch, ptap)) ;;
  let '(pkh, pkw, pch, pbch, ptap_id) := coords in
  pkhd <- imm "arith.muli" pkh (wcg_dh c) ;;
  pchi <- icast pch i32t ;;
  pbchi <- icast pbch i32t ;;
  ptapi <- icast ptap_id i32t ;;
  pxw <- ib "arith.addi" (wgpt_pow0 tv) pkw ;;
  pxh <- (if Nat.ltb 1 (wcg_sh c) then
            ohb <- imm "arith.muli" (wgpt_poh0 tv) (wcg_sh c) ;;
            ib "arith.addi" ohb pkhd
          else ib "arith.addi" (wgpt_poh0 tv) pkhd) ;;
  pxwi <- icast pxw i32t ;;
  pxhi <- icast pxh i32t ;;
  pcw <- bin "arith.subi" i32t pxwi (wgpv_pw pv) ;;
  pcy <- bin "arith.subi" i32t pxhi (wgpv_ph pv) ;;
  ret (mk_wcg_pchunk_v pchi pbchi ptapi pcw pcy).

Definition wcg_prod_tmas (c : wcg_cfg) (iv : wcg_init_v) (pv : wcg_prod_v) (tv : wcg_ptile_v) (cv : wcg_pchunk_v)
    : list nvvm_op :=
  [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg (wgpv_tmap pv)) (mk_mbar_ref 0)
     [vreg (wgpc_chi cv); vreg (wgpc_cw cv); vreg (wgpc_cy cv); vreg (wgpt_pbi tv)] None (wcg_a_bytes c);
   NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wgpv_tmbp pv)) (mk_mbar_ref 0)
     [vreg (wgpc_bchi cv); vreg (wgpc_tapi cv); vreg (wgi_zero32 iv)] None (wcg_b_bytes c)].

Record wcg_cons_v : Type := mk_wcg_cons_v {
  wgcv_j : nat; wgcv_lt : nat; wgcv_wr16g : nat; wgcv_q2 : nat; wgcv_j64 : nat;
  wgcv_ja_off : nat; wgcv_a_off0 : nat; wgcv_b_off0 : nat;
  wgcv_true : nat;
  wgcv_wmag : nat; wgcv_wone : nat; wgcv_wlow : nat; wgcv_wsub : nat;
  wgcv_wlim : nat; wgcv_wzero : nat;
  wgcv_winf : nat; wgcv_whalf : nat; wgcv_wkeep : nat; wgcv_wnan : nat;
  wgcv_fz : nat
}.

Definition gen_wcg_cons_pre (c : wcg_cfg) (iv : wcg_init_v) : M wcg_cons_v :=
  j <- imm "arith.divui" (wgi_tid iv) 128 ;;
  lt <- imm "arith.remui" (wgi_tid iv) 128 ;;
  warp <- imm "arith.divui" lt 32 ;;
  lane <- imm "arith.remui" lt 32 ;;
  g4 <- imm "arith.divui" lane 4 ;;
  q <- imm "arith.remui" lane 4 ;;
  wr16 <- imm "arith.muli" warp 16 ;;
  wr16g <- ib "arith.addi" wr16 g4 ;;
  q2 <- imm "arith.muli" q 2 ;;
  j64 <- imm "arith.muli" j 64 ;;
  ja_idx <- imm "arith.muli" j (256 * wcg_ch c) ;;
  ja_off <- icast ja_idx i64t ;;
  lt16_idx <- imm "arith.muli" lt 16 ;;
  lt16 <- icast lt16_idx i64t ;;
  a_off0 <- bin "arith.addi" i64t ja_off lt16 ;;
  true_r <- kconst i1t 1 ;;
  wmag <- kconst i32t 2147483647%Z ;;
  wone <- kconst i32t 1%Z ;;
  wlow <- kconst i32t 8191%Z ;;
  wsub <- kconst i32t 8388607%Z ;;
  wlim <- kconst i32t tc_limit ;;
  wzero <- kconst i32t 0%Z ;;
  winf <- kconst i32t 2139095040%Z ;;
  whalf <- kconst i32t 4096%Z ;;
  wkeep <- kconst i32t (-8192)%Z ;;
  wnan <- kconst i32t 2143289344%Z ;;
  fz <- kf32z ;;
  ret (mk_wcg_cons_v j lt wr16g q2 j64 ja_off a_off0 lt16 true_r
         wmag wone wlow wsub wlim wzero winf whalf wkeep wnan fz).

Record wcg_ctile_v : Type := mk_wcg_ctile_v {
  wgct_xb : nat; wgct_xoh0 : nat; wgct_xow0 : nat; wgct_tbo : nat;
  wgct_acc_init : nat
}.

Definition gen_wcg_cons_tile (c : wcg_cfg) (ctiv : nat) : M wcg_ctile_v :=
  xb <- imm "arith.divui" ctiv (wcg_tpb c) ;;
  xt <- imm "arith.remui" ctiv (wcg_tpb c) ;;
  xrt <- imm "arith.divui" xt (wcg_ct c) ;;
  xct <- imm "arith.remui" xt (wcg_ct c) ;;
  xoh0 <- imm "arith.muli" xrt (wcg_th c) ;;
  xow0 <- imm "arith.muli" xct (wcg_tw c) ;;
  tbo <- imm "arith.muli" xb (wcg_oc c) ;;
  acc_init <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc_init) (wcg_oc c) (wcg_grp0 c))) ;;;
  ret (mk_wcg_ctile_v xb xoh0 xow0 tbo acc_init).

(** Fold a single loaded [i32] word into running [(ord, maxm, minm)] guard accumulators. *)
Definition gen_guard_word (cv : wcg_cons_v) (w : nat) (acc : option (nat * nat * nat)) : M (option (nat * nat * nat)) :=
  mag <- bin "arith.andi" i32t w (wgcv_wmag cv) ;;
  dm <- bin "arith.subi" i32t mag (wgcv_wone cv) ;;
  match acc with
  | None => ret (Some (w, mag, dm))
  | Some (o0, x0, n0) =>
      o1 <- bin "arith.ori" i32t o0 w ;;
      x1 <- bin "arith.maxui" i32t x0 mag ;;
      n1 <- bin "arith.minui" i32t n0 dm ;;
      ret (Some (o1, x1, n1))
  end.

Fixpoint gen_guard_words (cv : wcg_cons_v) (ws : list nat) (acc : option (nat * nat * nat)) : M (option (nat * nat * nat)) :=
  match ws with
  | [] => ret acc
  | w :: r => acc' <- gen_guard_word cv w acc ;; gen_guard_words cv r acc'
  end.

Definition gen_wcg_load_vecs (tag : string) (buf span base_off : nat) (nvecs : nat) : M (list nat) :=
  ws_l <- mmap (fun i =>
    off <- (if Nat.eqb i 0 then ret base_off
            else step <- kconst i64t (Z.of_nat (2048 * i)) ;;
                 bin "arith.addi" i64t base_off step) ;;
    d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
    emit (AsyncNvvm (NvvmSmemLoadVec4At (tag ++ nvvm_nat i) d0 d1 d2 d3
                       (mk_smem_slot_ref buf 0) (mk_cp_line (vreg off) 0 span ""%string 16 None []))) ;;;
    ret [d0; d1; d2; d3]) (seq 0 nvecs) ;;
  ret (List.concat ws_l).

Definition gen_wcg_cons_rd (c : wcg_cfg) (cv : wcg_cons_v) (h_arg : nat) : M nat :=
  let a_vecs := (wcg_ch c / 8)%nat in
  let b_vecs := ((wcg_oc c * wcg_ch c) / 512)%nat in
  wa <- gen_wcg_load_vecs "%ga" 0 (wcg_a_bytes c) (wgcv_a_off0 cv) a_vecs ;;
  wb <- gen_wcg_load_vecs "%gb" 1 (wcg_b_bytes c) (wgcv_b_off0 cv) b_vecs ;;
  folded <- gen_guard_words cv (wa ++ wb) None ;;
  match folded with
  | None => ret h_arg
  | Some (ord, maxm, minm) =>
      lo <- bin "arith.andi" i32t ord (wgcv_wlow cv) ;;
      ok1 <- cmp Eq i32t lo (wgcv_wzero cv) ;;
      ok2 <- cmp ULt i32t maxm (wgcv_wlim cv) ;;
      ok3 <- cmp UGe i32t minm (wgcv_wsub cv) ;;
      ok12 <- bin "arith.andi" i1t ok1 ok2 ;;
      ok <- bin "arith.andi" i1t ok12 ok3 ;;
      bin "arith.andi" i1t h_arg ok
  end.

Definition gen_wcg_cons_iss (c : wcg_cfg) (iv : wcg_init_v) (cv : wcg_cons_v) (acc_in : nat) : M nat :=
  let steps := (wcg_ch c / 8)%nat in
  let fix go (q cur : nat) : M nat :=
    match q with
    | O => ret cur
    | S q' =>
        let idx_q := steps - S q' in
        let sc := wcg_slice_const (wcg_ch c) idx_q in
        da <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da (mk_smem_slot_ref 0 0) (wgcv_ja_off cv) sc)) ;;;
        db <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wgi_zero64 iv) sc)) ;;;
        nxt <- fresh ;;
        emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg nxt) (vreg cur) (wcg_grp0 c)) da db
                           (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 (wcg_oc c) 8 1%Z 1%Z 1%Z)) ;;;
        go q' nxt
    end in
  go steps acc_in.

(** Guarded fast epilogue stores (registers [0 .. oc/2 - 1]). *)
Definition gen_wcg_fast_epi (c : wcg_cfg) (iv : wcg_init_v) (cv : wcg_cons_v) (tv : wcg_ctile_v)
    (lits : list (nat * nat)) (row0w : nat) (ds : list nat) : M unit :=
  let nreg := (wcg_oc c / 2)%nat in
  coh <- kidx (wcg_oh c) ;; cow <- kidx (wcg_ow c) ;;
  mfor nreg (fun i =>
    let dv := nth i ds 0 in
    sp <- imm "arith.addi" row0w (8 * ((i / 2) mod 2)) ;;
    th <- imm "arith.divui" sp (wcg_tw c) ;;
    tw <- imm "arith.remui" sp (wcg_tw c) ;;
    oh <- ib "arith.addi" (wgct_xoh0 tv) th ;;
    ow <- ib "arith.addi" (wgct_xow0 tv) tw ;;
    hk <- cmp ULt idx oh coh ;;
    wk <- cmp ULt idx ow cow ;;
    sk <- bin "arith.andi" i1t hk wk ;;
    po <- imm "arith.muli" oh (wcg_ow c) ;;
    pp <- ib "arith.addi" po ow ;;
    col <- imm "arith.addi" (wgcv_q2 cv) (8 * (i / 4) + i mod 2) ;;
    row <- ib "arith.addi" (wgct_tbo tv) col ;;
    rk <- cmp ULt idx row (wcg_rows c) ;;
    ok <- bin "arith.andi" i1t sk rk ;;
    ro <- imm "arith.muli" row (wcg_op c) ;;
    gi <- ib "arith.addi" ro pp ;;
    val <- (match wcg_epi c with
            | None => ret dv
            | Some e => wcc_epi_eval e lits (wgi_c0 iv) ok dv row pp col gi
            end) ;;
    br <- region (gstore (wcg_o c) (wcg_oty c) val gi) ;;
    emit (AsyncLocalIf (vreg ok) (snd br))).

(** Exact [tg_source_chain] scalar fallback for one consumer's [64 * oc] outputs. *)
Definition gen_wcg_fallback (c : wcg_cfg) (iv : wcg_init_v) (cv : wcg_cons_v) (tv : wcg_ctile_v)
    (lits : list (nat * nat)) : M unit :=
  fi_loop <- fresh ;;
  c_niter <- kidx (wcg_oc c / 2) ;;
  coh <- kidx (wcg_oh c) ;; cow <- kidx (wcg_ow c) ;;
  ck <- kidx (wcg_k c) ;;
  cph <- kidx (wcg_ph c) ;; cph_h <- kidx (wcg_ph c + wcg_h c) ;;
  cpwf <- kidx (wcg_pwf c) ;; cpwf_wf <- kidx (wcg_pwf c + wcg_wf c) ;;
  body_fe <- region (
    fi128 <- imm "arith.muli" fi_loop 128 ;;
    fe <- ib "arith.addi" fi128 (wgcv_lt cv) ;;
    fm <- imm "arith.remui" fe 64 ;;
    foc <- imm "arith.divui" fe 64 ;;
    fn <- ib "arith.addi" (wgcv_j64 cv) fm ;;
    fth <- imm "arith.divui" fn (wcg_tw c) ;;
    ftw <- imm "arith.remui" fn (wcg_tw c) ;;
    foh <- ib "arith.addi" (wgct_xoh0 tv) fth ;;
    fow <- ib "arith.addi" (wgct_xow0 tv) ftw ;;
    fhk <- cmp ULt idx foh coh ;;
    fwk <- cmp ULt idx fow cow ;;
    fsk <- bin "arith.andi" i1t fhk fwk ;;
    fpo <- imm "arith.muli" foh (wcg_ow c) ;;
    fpp <- ib "arith.addi" fpo fow ;;
    fr <- ib "arith.addi" (wgct_tbo tv) foc ;;
    frk <- cmp ULt idx fr (wcg_rows c) ;;
    fok <- bin "arith.andi" i1t fsk frk ;;
    fro <- imm "arith.muli" fr (wcg_op c) ;;
    fi <- ib "arith.addi" fro fpp ;;
    inner <- region (
      fwb <- imm "arith.muli" foc (wcg_k c) ;;
      fxb <- imm "arith.muli" (wgct_xb tv) (wcg_h c * wcg_wf c) ;;
      fowi <- imm "arith.muli" fow (wcg_ic c) ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      body_fk <- region (
        fkh <- imm "arith.divui" fk (wcg_kwf c) ;;
        fjj <- imm "arith.remui" fk (wcg_kwf c) ;;
        fkhd <- imm "arith.muli" fkh (wcg_dh c) ;;
        fvh <- (if Nat.ltb 1 (wcg_sh c) then
                  ohb <- imm "arith.muli" foh (wcg_sh c) ;;
                  ib "arith.addi" ohb fkhd
                else ib "arith.addi" foh fkhd) ;;
        fvw <- ib "arith.addi" fowi fjj ;;
        fh0 <- cmp UGe idx fvh cph ;;
        fh1 <- cmp ULt idx fvh cph_h ;;
        fw0 <- cmp UGe idx fvw cpwf ;;
        fw1 <- cmp ULt idx fvw cpwf_wf ;;
        fha <- bin "arith.andi" i1t fh0 fh1 ;;
        fwa <- bin "arith.andi" i1t fw0 fw1 ;;
        fin <- bin "arith.andi" i1t fha fwa ;;
        fih0 <- ib "arith.subi" fvh cph ;;
        fiw0 <- ib "arith.subi" fvw cpwf ;;
        fihw <- imm "arith.muli" fih0 (wcg_wf c) ;;
        fxo <- ib "arith.addi" fihw fiw0 ;;
        fxi0 <- ib "arith.addi" fxb fxo ;;
        fxi <- sel idx fin fxi0 (wgi_c0 iv) ;;
        fwi <- ib "arith.addi" fwb fk ;;
        fwr <- gen_fword_rna (wgcv_wmag cv) (wgcv_winf cv) (wgcv_whalf cv) (wgcv_wkeep cv) (wgcv_wnan cv)
                 (wcg_w c) (wcg_wty c) fwi ;;
        fxr <- gen_fword_rna (wgcv_wmag cv) (wgcv_winf cv) (wgcv_whalf cv) (wgcv_wkeep cv) (wgcv_wnan cv)
                 (wcg_x c) (wcg_xty c) fxi ;;
        fma <- op1 "math.fma" f32t [(fwr, f32t); (fxr, f32t); (facc, f32t)] [] ;;
        sel f32t fin fma facc) ;;
      let '(fnx, bfk) := body_fk in
      emit (AsyncFor (vreg fk) "%c0"%string (vreg ck) "%c1"%string
              [LaAcc facc (wgcv_fz cv) fnx fsum f32t] bfk) ;;;
      val <- (match wcg_epi c with
              | None => ret fsum
              | Some e => wcc_epi_eval e lits (wgi_c0 iv) fok fsum fr fpp foc fi
              end) ;;
      gstore (wcg_o c) (wcg_oty c) val fi) ;;
    emit (AsyncLocalIf (vreg fok) (snd inner))) ;;
  emit (AsyncFor (vreg fi_loop) "%c0"%string (vreg c_niter) "%c1"%string [] (snd body_fe)).

Definition gen_wcg_vote_arm (c : wcg_cfg) (iv : wcg_init_v) (cv : wcg_cons_v) (tv : wcg_ctile_v)
    (lits : list (nat * nat)) (row0w h_out : nat) (ds : list nat) (role_idx : nat) : M async_mlir_stmt :=
  vall <- fresh ;;
  let vb := mk_smem_slot_ref (2 + role_idx) 0 in
  let bid_ssa := ("%pc_bar_id" ++ nvvm_nat role_idx)%string in
  let th_ssa := "%pc_bar_th128"%string in
  let vote_blk :=
    AsyncSeq (AsyncNvvm (NvvmVoteStore ("%vs" ++ nvvm_nat role_idx) vb 4 (vreg h_out)))
      (AsyncSeq (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))
        (AsyncSeq (AsyncNvvm (NvvmVoteRead (vreg vall) [(vb, 4)]))
          (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128)))) in
  fast_b <- region (gen_wcg_fast_epi c iv cv tv lits row0w ds) ;;
  fall_b <- region (gen_wcg_fallback c iv cv tv lits) ;;
  ret (AsyncSeq vote_blk (AsyncBranchIf (vreg vall) (snd fast_b) (Some (snd fall_b)))).

Definition gen_wcg_tile_epi (c : wcg_cfg) (iv : wcg_init_v) (cv : wcg_cons_v) (tv : wcg_ctile_v)
    (acc_out h_out : nat) : M async_mlir_stmt :=
  setup <- region (
    let nreg := (wcg_oc c / 2)%nat in
    d0 <- fresh ;; ds <- mmap (fun _ => fresh) (seq 0 (nreg - 1)) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) (wcg_oc c) (wcg_grp0 c) d0 ds)) ;;;
    row0w <- ib "arith.addi" (wgcv_j64 cv) (wgcv_wr16g cv) ;;
    lits <- (match wcg_epi c with Some e => wcc_epi_lits e | None => ret [] end) ;;
    ret (row0w, lits, d0 :: ds)) ;;
  let '((row0w, lits, all_ds), setup_stmt) := setup in
  arm0 <- gen_wcg_vote_arm c iv cv tv lits row0w h_out all_ds 0 ;;
  arm1 <- gen_wcg_vote_arm c iv cv tv lits row0w h_out all_ds 1 ;;
  ret (AsyncSeq setup_stmt (AsyncRoleIf "%pc_is_c0"%string [0] false arm0 (Some arm1))).

Definition gen_wcg_kernel (c : wcg_cfg) : M pckx_kernel :=
  ini <- region (gen_wcg_init c) ;;
  let iv := fst ini in
  ppre <- region (gen_wcg_prod_pre c) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wcg_prod_tile c ptiv) ;;
  let ptv := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wcg_prod_chunk c pv ptv pk) ;;
  let pcv := fst pmid in
  let tmas := wcg_prod_tmas c iv pv ptv pcv in
  cpre <- region (gen_wcg_cons_pre c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (gen_wcg_cons_tile c ctiv) ;;
  let ctv := fst ctile in
  ck <- fresh ;;
  acc_arg <- fresh ;; acc_out <- fresh ;;
  h_arg <- fresh ;; h_out <- fresh ;;
  crd <- region (gen_wcg_cons_rd c cv h_arg) ;;
  let h_next := fst crd in
  ciss <- region (gen_wcg_cons_iss c iv cv acc_arg) ;;
  let acc_next := fst ciss in
  cmid <- region (
    pend <- cmp Ne idx ck (wgi_c0 iv) ;;
    last <- cmp Eq idx ck (wgi_chunks_m1 iv) ;;
    ret (pend, last)) ;;
  let '(pend, last) := fst cmid in
  epi_stmt <- gen_wcg_tile_epi c iv cv ctv acc_out h_out ;;
  ret (mk_pckx_kernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string "%pc_init_prod"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         0 0
         (vreg ctiv) (vreg ptiv)
         (vreg (wgi_bid iv)) (vreg (wgi_btiles iv)) (vreg (wgi_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wgi_chunks iv)) (vreg (wgi_ticks iv))
         "%pc_prod_par"%string "%pc_raw_par"%string "%pc_cons_par"%string
         "%pc_pft"%string "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string (wcg_tx_bytes c)
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip AsyncSkip
         (snd cpre) (snd ctile)
         "%pc_gi"%string "%pc_ngr"%string "%pc_gg"%string [] AsyncSkip "%pc_gcnt"%string AsyncSkip
         [LaWgAcc (vreg acc_arg) (vreg (wgct_acc_init ctv)) (vreg acc_next) (vreg acc_out) (wcg_oc c) (wcg_grp0 c);
          LaAcc h_arg (wgcv_true cv) h_next h_out i1t]
         AsyncSkip (snd crd) (snd ciss) (snd cmid)
         (vreg pend) (vreg last) epi_stmt AsyncSkip AsyncSkip).

Definition wcg_kernel (c : wcg_cfg) : pckx_kernel :=
  fst (gen_wcg_kernel c (mk_gst (S (wcg_grp0 c)) [])).

Definition wcg_prog (k : pckx_kernel) : async_mlir_stmt :=
  pckx_prog wcg_n_cons wcg_prod_threads wcg_R true true false false k.

Definition wcg_uc (k : pckx_kernel) : list string :=
  stmt_branch_conds (wcg_prog k).

Definition wcg_gate (c : wcg_cfg) (k : pckx_kernel) : bool :=
  pckx_gate wcg_rs wcg_n_cons wcg_prod_threads wcg_R true true false false
    wcg_ob wcg_raw_ob wcg_vote_bufs wcg_bulk_bufs [wcg_grp0 c]
    (wcg_uc k) (wcg_sig_args c) (wcg_plan c) k.

Definition wcg_rp (c : wcg_cfg) : pc_ring_params :=
  pckx_rp wcg_rs wcg_n_cons wcg_prod_threads wcg_R true true false
    wcg_ob wcg_raw_ob wcg_vote_bufs wcg_bulk_bufs [wcg_grp0 c].

Definition wcg_trace (c : wcg_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckx_kernel)
    : role_progs :=
  pckx_trace wcg_rs wcg_n_cons wcg_prod_threads wcg_R true true false false
    wcg_ob wcg_raw_ob wcg_vote_bufs wcg_bulk_bufs [wcg_grp0 c] bo tc T C k.

Theorem wcg_gate_sound : forall c k,
  wcg_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcg_rp c)) (wcg_trace c bo tc T C k).
Proof.
  intros c k H.
  exact (pckx_gate_sound wcg_rs wcg_n_cons wcg_prod_threads wcg_R true true false false
           wcg_ob wcg_raw_ob wcg_vote_bufs wcg_bulk_bufs [wcg_grp0 c]
           (wcg_uc k) (wcg_sig_args c) (wcg_plan c) k H).
Qed.

Definition wcg_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wcg_cfg) (ind : string) (k : pckx_kernel) : string :=
  pckx_print_body wcg_rs wcg_n_cons wcg_prod_threads wcg_R true true false false rp rt (wcg_plan c) ind k.

(** ** Part 2: Folded TMA bulk-store epilogue ([WgmmaFoldedTma]) composite *)

Record wcf_cfg : Type := mk_wcf_cfg {
  wcf_phase : nat;
  wcf_nch : nat;
  wcf_op_source : nat;
  wcf_grid : nat;
  wcf_x : nat;
  wcf_w : nat;
  wcf_o : nat;
  wcf_rows : nat;
  wcf_tma : nat;
  wcf_tmb : nat;
  wcf_tmo : nat;
  wcf_grp0 : nat;
  wcf_grp1 : nat;
  wcf_oty : normalized_type;
  wcf_otext : string;
  wcf_sig_args : list (string * string);
  wcf_epi : option wcc_epilogue
}.

Definition wcf_n_cons : nat := 2.
Definition wcf_prod_threads : nat := 64.
Definition wcf_R : nat := 4.
Definition wcf_ob : list nat := [0; 1].
Definition wcf_raw_ob : list nat := [].
Definition wcf_vote_bufs : list (role_id * nat) := [].
Definition wcf_bulk_bufs : list (role_id * nat) := [(0, 2); (1, 3)].

Definition wcf_a_bytes : nat := 32768.
Definition wcf_b_bytes : nat := 16384.
Definition wcf_tx_bytes : nat := wcf_a_bytes + wcf_b_bytes.
Definition wcf_buf_bytes : nat := 8192.

Definition wcf_rs : ring_spec :=
  mk_ring_spec
    [0; 1; 2]
    wcf_R
    (fun b => if b <? 2 then wcf_R else 1)
    (fun b => match b with 0 => 0 | 1 => wcf_R | 2 => 2 * wcf_R | _ => 2 * wcf_R + 1 end)
    wcf_R
    true
    (fun m => Nat.leb wcf_R m)
    (fun _ => 2).

Definition wcf_plan : smem_plan :=
  let a_tot := wcf_R * wcf_a_bytes in
  let b_tot := wcf_R * wcf_b_bytes in
  let fb0_off := a_tot + b_tot in
  let fb1_off := fb0_off + wcf_buf_bytes in
  let mbar_off := fb1_off + wcf_buf_bytes in
  mk_smem_plan
    [mk_smem_region 0 0 wcf_a_bytes;
     mk_smem_region 1 a_tot wcf_b_bytes;
     mk_smem_region 2 fb0_off wcf_buf_bytes;
     mk_smem_region 3 fb1_off wcf_buf_bytes]
    mbar_off
    (mbar_off + 1120).

Record wcf_init_v : Type := mk_wcf_init_v {
  wfi_c0 : nat; wfi_c1 : nat;
  wfi_tid : nat; wfi_bid : nat;
  wfi_zero32 : nat; wfi_ticks : nat; wfi_zero64 : nat;
  wfi_stiles : nat; wfi_grid : nat;
  wfi_chunks : nat; wfi_chunks_m1 : nat
}.

Definition gen_wcf_init (c : wcf_cfg) : M wcf_init_v :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0 ;; ticks <- kconst i32t 10000000 ;; zero64 <- kconst i64t 0 ;;
  r1 <- imm "arith.addi" (wcf_rows c) 127 ;;
  nbat <- imm "arith.divui" r1 128 ;;
  npix <- imm "arith.muli" nbat 16384 ;;
  npix1 <- imm "arith.addi" npix 127 ;;
  btiles <- imm "arith.divui" npix1 128 ;;
  bt1 <- imm "arith.addi" btiles 1 ;;
  stiles <- imm "arith.divui" bt1 2 ;;
  cgrid <- kidx (wcf_grid c) ;;
  chunks <- kidx (wcf_nch c) ;;
  chunks_m1 <- kidx (wcf_nch c - 1) ;;
  ret (mk_wcf_init_v c0 c1 tid bid zero32 ticks zero64 stiles cgrid chunks chunks_m1).

Record wcf_prod_v : Type := mk_wcf_prod_v {
  wfpv_tmap : nat; wfpv_tmbp : nat
}.

Definition gen_wcf_prod_pre (c : wcf_cfg) : M wcf_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wcf_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wcf_tmb c))) ;;;
  ret (mk_wcf_prod_v tmap tmbp).

Record wcf_ptile_v : Type := mk_wcf_ptile_v {
  wfpt_pbi : nat; wfpt_pcy : nat
}.

Definition gen_wcf_prod_tile (ptiv : nat) : M wcf_ptile_v :=
  pp0 <- imm "arith.muli" ptiv 256 ;;
  pb <- imm "arith.divui" pp0 16384 ;;
  pq <- imm "arith.remui" pp0 16384 ;;
  fpy <- imm "arith.divui" pq 128 ;;
  pbi <- icast pb i32t ;;
  pcy <- icast fpy i32t ;;
  ret (mk_wcf_ptile_v pbi pcy).

Record wcf_pchunk_v : Type := mk_wcf_pchunk_v {
  wfpc_chi : nat; wfpc_tapi : nat; wfpc_kw16 : nat; wfpc_kh16 : nat
}.

Definition gen_wcf_prod_chunk (pc : nat) : M wcf_pchunk_v :=
  fptap <- imm "arith.divui" pc 2 ;;
  fpch <- imm "arith.remui" pc 2 ;;
  fpch32 <- imm "arith.muli" fpch 32 ;;
  fpkh <- imm "arith.divui" fptap 2 ;;
  fpkw <- imm "arith.remui" fptap 2 ;;
  pchi <- icast fpch32 i32t ;;
  ptapi <- icast fptap i32t ;;
  pkw16 <- icast fpkw i16t ;;
  pkh16 <- icast fpkh i16t ;;
  ret (mk_wcf_pchunk_v pchi ptapi pkw16 pkh16).

Definition wcf_prod_tmas (iv : wcf_init_v) (pv : wcf_prod_v) (tv : wcf_ptile_v) (cv : wcf_pchunk_v)
    : list nvvm_op :=
  [NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) (vreg (wfpv_tmap pv)) (mk_mbar_ref 0)
     [vreg (wfpc_chi cv); vreg (wfi_zero32 iv); vreg (wfpt_pcy tv); vreg (wfpt_pbi tv)]
     [vreg (wfpc_kw16 cv); vreg (wfpc_kh16 cv)] 256;
   NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wfpv_tmbp pv)) (mk_mbar_ref 0)
     [vreg (wfpc_chi cv); vreg (wfpc_tapi cv); vreg (wfi_zero32 iv)] None wcf_b_bytes].

Record wcf_cons_v : Type := mk_wcf_cons_v {
  wfcv_j : nat; wfcv_lt : nat; wfcv_wr16g : nat; wfcv_q : nat;
  wfcv_a_off0 : nat; wfcv_a_off1 : nat;
  wfcv_tmop : nat
}.

Definition gen_wcf_cons_pre (c : wcf_cfg) (iv : wcf_init_v) : M wcf_cons_v :=
  j <- imm "arith.divui" (wfi_tid iv) 128 ;;
  lt <- imm "arith.remui" (wfi_tid iv) 128 ;;
  warp <- imm "arith.divui" lt 32 ;;
  lane <- imm "arith.remui" lt 32 ;;
  g4 <- imm "arith.divui" lane 4 ;;
  q <- imm "arith.remui" lane 4 ;;
  wr16 <- imm "arith.muli" warp 16 ;;
  wr16g <- ib "arith.addi" wr16 g4 ;;
  ja_idx <- imm "arith.muli" j 16384 ;;
  a_off0 <- icast ja_idx i64t ;;
  c8192 <- kconst i64t 8192%Z ;;
  a_off1 <- bin "arith.addi" i64t a_off0 c8192 ;;
  tmop <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmop (wcf_tmo c))) ;;;
  ret (mk_wcf_cons_v j lt wr16g q a_off0 a_off1 tmop).

Record wcf_ctile_v : Type := mk_wcf_ctile_v {
  wfct_i2t : nat; wfct_acc0 : nat; wfct_acc1 : nat
}.

Definition gen_wcf_cons_tile (c : wcf_cfg) (cv : wcf_cons_v) (ctiv : nat) : M wcf_ctile_v :=
  st2 <- imm "arith.muli" ctiv 2 ;;
  i2t <- ib "arith.addi" st2 (wfcv_j cv) ;;
  acc0 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) 128 (wcf_grp0 c))) ;;;
  acc1 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc1) 128 (wcf_grp1 c))) ;;;
  ret (mk_wcf_ctile_v i2t acc0 acc1).

Definition gen_wcf_cons_iss (c : wcf_cfg) (iv : wcf_init_v) (cv : wcf_cons_v) (a0 a1 : nat) : M (nat * nat) :=
  let fix go (q cur0 cur1 : nat) : M (nat * nat) :=
    match q with
    | O => ret (cur0, cur1)
    | S q' =>
        let idx_q := 4 - S q' in
        let sc := wcc_slice_const idx_q in
        da0 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da0 (mk_smem_slot_ref 0 0) (wfcv_a_off0 cv) sc)) ;;;
        da1 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da1 (mk_smem_slot_ref 0 0) (wfcv_a_off1 cv) sc)) ;;;
        db <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wfi_zero64 iv) sc)) ;;;
        n0 <- fresh ;;
        emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg n0) (vreg cur0) (wcf_grp0 c)) da0 db
                           (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 128 8 1%Z 1%Z 1%Z)) ;;;
        n1 <- fresh ;;
        emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg n1) (vreg cur1) (wcf_grp1 c)) da1 db
                           (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 128 8 1%Z 1%Z 1%Z)) ;;;
        go q' n0 n1
    end in
  go 4 a0 a1.

Definition gen_wcf_tiled_pair (c : wcf_cfg) (iv : wcf_init_v) (cv : wcf_cons_v)
    (lits : list (nat * nat)) (frowb fprow true_r : nat) (ds0 ds1 : list nat)
    (g_pair half pair : nat) : M (nat * nat * cp_line) :=
  let reg := (g_pair * 4 + pair * 2)%nat in
  let ds := if Nat.eqb half 0 then ds0 else ds1 in
  let v0 := nth reg ds 0 in
  let v1 := nth (S reg) ds 0 in
  let offset := (half * 64 + pair * 8)%nat in
  ch <- imm "arith.addi" (wfcv_q cv) (4 * g_pair) ;;
  c2 <- imm "arith.muli" ch 2 ;;
  ma <- ib "arith.addi" frowb c2 ;;
  mb <- imm "arith.addi" ma 1 ;;
  x <- imm "arith.addi" (wfcv_wr16g cv) offset ;;
  px <- imm "arith.addi" x 1 ;;
  pos <- ib "arith.addi" fprow px ;;
  x2 <- imm "arith.muli" x 2 ;;
  c8 <- imm "arith.remui" ch 8 ;;
  crow <- imm "arith.muli" c8 256 ;;
  dest <- ib "arith.addi" crow x2 ;;
  dest_b <- imm "arith.muli" dest 4 ;;
  dest_b64 <- icast dest_b i64t ;;
  w0 <- (match wcf_epi c with
         | None => ret v0
         | Some e =>
             arp <- imm "arith.muli" ma (wcf_op_source c) ;;
             agi <- ib "arith.addi" arp pos ;;
             wcc_epi_eval e lits (wfi_c0 iv) true_r v0 ma pos c2 agi
         end) ;;
  w1 <- (match wcf_epi c with
         | None => ret v1
         | Some e =>
             brp <- imm "arith.muli" mb (wcf_op_source c) ;;
             bgi <- ib "arith.addi" brp pos ;;
             c21 <- imm "arith.addi" c2 1 ;;
             wcc_epi_eval e lits (wfi_c0 iv) true_r v1 mb pos c21 bgi
         end) ;;
  ret (w0, w1, mk_cp_line (vreg dest_b64) 0 wcf_buf_bytes ""%string 8 None []).

Definition gen_wcf_bulk_group (c : wcf_cfg) (iv : wcf_init_v) (cv : wcf_cons_v)
    (lits : list (nat * nat)) (frowb fprow fouti fbatchi true_r : nat) (ds0 ds1 : list nat)
    (role_idx group : nat) : M async_mlir_stmt :=
  pre_b <- region (
    gc <- kconst i32t (Z.of_nat (8 * group)) ;;
    ps <- mmap (fun '(ng, half, pr) =>
            gen_wcf_tiled_pair c iv cv lits frowb fprow true_r ds0 ds1 (group * 2 + ng) half pr)
            [(0, 0, 0); (0, 0, 1); (0, 1, 0); (0, 1, 1);
             (1, 0, 0); (1, 0, 1); (1, 1, 0); (1, 1, 1)] ;;
    ret (gc, ps)) ;;
  let '((gc, ps), pre_stmt) := pre_b in
  let fb := mk_smem_slot_ref (2 + role_idx) 0 in
  let bid_ssa := ("%pc_bar_id" ++ nvvm_nat role_idx)%string in
  let th_ssa := "%pc_bar_th128"%string in
  let lead_ssa := ("%pc_flead" ++ nvvm_nat role_idx)%string in
  let tag := ("%fb" ++ nvvm_nat role_idx ++ "_" ++ nvvm_nat group)%string in
  match ps with
  | p0 :: prest =>
      ret (AsyncSeq pre_stmt
             (AsyncSeq (AsyncNvvm (NvvmSmemStoreVec2N tag fb p0 prest))
               (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync "cta"%string))
                 (AsyncSeq (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))
                   (AsyncSeq (AsyncRoleIf lead_ssa [role_idx] true
                                (AsyncSeq (AsyncNvvm (NvvmCpAsyncBulkTensorStore (vreg (wfcv_tmop cv)) fb
                                                        [vreg fouti; vreg gc; vreg fbatchi]))
                                  (AsyncSeq (AsyncNvvm NvvmCpAsyncBulkCommitGroup)
                                    (AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 false))))
                                None)
                     (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128)))))))
  | [] => ret AsyncSkip
  end.

Definition gen_wcf_partial_pair (c : wcf_cfg) (iv : wcf_init_v) (cv : wcf_cons_v)
    (lits : list (nat * nat)) (fbatch frowb fprow foutrow : nat) (ds0 ds1 : list nat)
    (g_pair half pair : nat) : M unit :=
  let reg := (g_pair * 4 + pair * 2)%nat in
  let ds := if Nat.eqb half 0 then ds0 else ds1 in
  let v0 := nth reg ds 0 in
  let v1 := nth (S reg) ds 0 in
  let offset := (half * 64 + pair * 8)%nat in
  ch <- imm "arith.addi" (wfcv_q cv) (4 * g_pair) ;;
  c2 <- imm "arith.muli" ch 2 ;;
  ma <- ib "arith.addi" frowb c2 ;;
  mb <- imm "arith.addi" ma 1 ;;
  x <- imm "arith.addi" (wfcv_wr16g cv) offset ;;
  px <- imm "arith.addi" x 1 ;;
  pos <- ib "arith.addi" fprow px ;;
  x2 <- imm "arith.muli" x 2 ;;
  fb64 <- imm "arith.muli" fbatch 64 ;;
  fbc <- ib "arith.addi" fb64 ch ;;
  fbcop <- imm "arith.muli" fbc 65536 ;;
  db <- ib "arith.addi" fbcop foutrow ;;
  d0 <- ib "arith.addi" db x2 ;;
  d1 <- imm "arith.addi" d0 1 ;;
  aok <- cmp ULt idx ma (wcf_rows c) ;;
  ba <- region (
    w0 <- (match wcf_epi c with
           | None => ret v0
           | Some e =>
               arp <- imm "arith.muli" ma (wcf_op_source c) ;;
               agi <- ib "arith.addi" arp pos ;;
               wcc_epi_eval e lits (wfi_c0 iv) aok v0 ma pos c2 agi
           end) ;;
    gstore (wcf_o c) (wcf_oty c) w0 d0) ;;
  emit (AsyncLocalIf (vreg aok) (snd ba)) ;;;
  bok <- cmp ULt idx mb (wcf_rows c) ;;
  bb <- region (
    w1 <- (match wcf_epi c with
           | None => ret v1
           | Some e =>
               brp <- imm "arith.muli" mb (wcf_op_source c) ;;
               bgi <- ib "arith.addi" brp pos ;;
               c21 <- imm "arith.addi" c2 1 ;;
               wcc_epi_eval e lits (wfi_c0 iv) bok v1 mb pos c21 bgi
           end) ;;
    gstore (wcf_o c) (wcf_oty c) w1 d1) ;;
  emit (AsyncLocalIf (vreg bok) (snd bb)).

Definition gen_wcf_tile_epi (c : wcf_cfg) (iv : wcf_init_v) (cv : wcf_cons_v) (tv : wcf_ctile_v)
    (out0 out1 : nat) : M async_mlir_stmt :=
  setup <- region (
    d0a <- fresh ;; dsa <- mmap (fun _ => fresh) (seq 0 63) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg out0) 128 (wcf_grp0 c) d0a dsa)) ;;;
    d0b <- fresh ;; dsb <- mmap (fun _ => fresh) (seq 0 63) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg out1) 128 (wcf_grp1 c) d0b dsb)) ;;;
    lits <- (match wcf_epi c with Some e => wcc_epi_lits e | None => ret [] end) ;;
    true_r <- kconst i1t 1 ;;
    fbatch <- imm "arith.divui" (wfct_i2t tv) 128 ;;
    fy <- imm "arith.remui" (wfct_i2t tv) 128 ;;
    frowb <- imm "arith.muli" fbatch 128 ;;
    frowend <- imm "arith.addi" frowb 128 ;;
    fqy <- imm "arith.addi" fy (wcf_phase c) ;;
    fprow <- imm "arith.muli" fqy 129 ;;
    fouty2 <- imm "arith.muli" fy 2 ;;
    fouty <- imm "arith.addi" fouty2 (wcf_phase c) ;;
    foutrow <- imm "arith.muli" fouty 256 ;;
    fouti <- icast foutrow i32t ;;
    fbatchi <- icast fbatch i32t ;;
    fwhole <- cmp ULe idx frowend (wcf_rows c) ;;
    ret (lits, true_r, fbatch, frowb, fprow, foutrow, fouti, fbatchi, fwhole, d0a :: dsa, d0b :: dsb)) ;;
  let '((lits, true_r, fbatch, frowb, fprow, foutrow, fouti, fbatchi, fwhole, ds0, ds1), setup_stmt) := setup in
  gs0 <- mmap (gen_wcf_bulk_group c iv cv lits frowb fprow fouti fbatchi true_r ds0 ds1 0) (seq 0 8) ;;
  gs1 <- mmap (gen_wcf_bulk_group c iv cv lits frowb fprow fouti fbatchi true_r ds0 ds1 1) (seq 0 8) ;;
  part_b <- region (
    mfor 16 (fun g =>
      mfor 2 (fun h =>
        mfor 2 (fun t =>
          gen_wcf_partial_pair c iv cv lits fbatch frowb fprow foutrow ds0 ds1 g h t)))) ;;
  let tiled_arm := AsyncRoleIf "%pc_is_c0"%string [0] false (async_seq gs0) (Some (async_seq gs1)) in
  ret (AsyncSeq setup_stmt (AsyncBranchIf (vreg fwhole) tiled_arm (Some (snd part_b)))).

Definition gen_wcf_kernel (c : wcf_cfg) : M pckx_kernel :=
  ini <- region (gen_wcf_init c) ;;
  let iv := fst ini in
  ppre <- region (gen_wcf_prod_pre c) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wcf_prod_tile ptiv) ;;
  let ptv := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wcf_prod_chunk pk) ;;
  let pcv := fst pmid in
  let tmas := wcf_prod_tmas iv pv ptv pcv in
  cpre <- region (gen_wcf_cons_pre c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (gen_wcf_cons_tile c cv ctiv) ;;
  let ctv := fst ctile in
  ck <- fresh ;;
  acc0_arg <- fresh ;; acc0_out <- fresh ;;
  acc1_arg <- fresh ;; acc1_out <- fresh ;;
  ciss <- region (gen_wcf_cons_iss c iv cv acc0_arg acc1_arg) ;;
  let '(acc0_nx, acc1_nx) := fst ciss in
  cmid <- region (
    pend <- cmp Ne idx ck (wfi_c0 iv) ;;
    last <- cmp Eq idx ck (wfi_chunks_m1 iv) ;;
    ret (pend, last)) ;;
  let '(pend, last) := fst cmid in
  epi_stmt <- gen_wcf_tile_epi c iv cv ctv acc0_out acc1_out ;;
  ret (mk_pckx_kernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string "%pc_init_prod"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         0 0
         (vreg ctiv) (vreg ptiv)
         (vreg (wfi_bid iv)) (vreg (wfi_stiles iv)) (vreg (wfi_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wfi_chunks iv)) (vreg (wfi_ticks iv))
         "%pc_prod_par"%string "%pc_raw_par"%string "%pc_cons_par"%string
         "%pc_pft"%string "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string wcf_tx_bytes
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip AsyncSkip
         (snd cpre) (snd ctile)
         "%pc_gi"%string "%pc_ngr"%string "%pc_gg"%string [] AsyncSkip "%pc_gcnt"%string AsyncSkip
         [LaWgAcc (vreg acc0_arg) (vreg (wfct_acc0 ctv)) (vreg acc0_nx) (vreg acc0_out) 128 (wcf_grp0 c);
          LaWgAcc (vreg acc1_arg) (vreg (wfct_acc1 ctv)) (vreg acc1_nx) (vreg acc1_out) 128 (wcf_grp1 c)]
         AsyncSkip AsyncSkip (snd ciss) (snd cmid)
         (vreg pend) (vreg last) epi_stmt AsyncSkip AsyncSkip).

Definition wcf_kernel (c : wcf_cfg) : pckx_kernel :=
  fst (gen_wcf_kernel c (mk_gst (S (wcf_grp1 c)) [])).

Definition wcf_prog (k : pckx_kernel) : async_mlir_stmt :=
  pckx_prog wcf_n_cons wcf_prod_threads wcf_R false false false false k.

Definition wcf_uc (k : pckx_kernel) : list string :=
  stmt_branch_conds (wcf_prog k).

Definition wcf_gate (c : wcf_cfg) (k : pckx_kernel) : bool :=
  pckx_gate wcf_rs wcf_n_cons wcf_prod_threads wcf_R false false false false
    wcf_ob wcf_raw_ob wcf_vote_bufs wcf_bulk_bufs [wcf_grp0 c; wcf_grp1 c]
    (wcf_uc k) (wcf_sig_args c) wcf_plan k.

Definition wcf_rp (c : wcf_cfg) : pc_ring_params :=
  pckx_rp wcf_rs wcf_n_cons wcf_prod_threads wcf_R false false false
    wcf_ob wcf_raw_ob wcf_vote_bufs wcf_bulk_bufs [wcf_grp0 c; wcf_grp1 c].

Definition wcf_trace (c : wcf_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckx_kernel)
    : role_progs :=
  pckx_trace wcf_rs wcf_n_cons wcf_prod_threads wcf_R false false false false
    wcf_ob wcf_raw_ob wcf_vote_bufs wcf_bulk_bufs [wcf_grp0 c; wcf_grp1 c] bo tc T C k.

Theorem wcf_gate_sound : forall c k,
  wcf_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C k).
Proof.
  intros c k H.
  exact (pckx_gate_sound wcf_rs wcf_n_cons wcf_prod_threads wcf_R false false false false
           wcf_ob wcf_raw_ob wcf_vote_bufs wcf_bulk_bufs [wcf_grp0 c; wcf_grp1 c]
           (wcf_uc k) (wcf_sig_args c) wcf_plan k H).
Qed.

Definition wcf_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : pckx_kernel) : string :=
  let la (iv : string) : string :=
    if String.eqb iv (pckx_ck k) || String.eqb iv (pckx_pk k) then
      " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
    else ""%string in
  pckx_print_body_la wcf_rs wcf_n_cons wcf_prod_threads wcf_R false false false false la rp rt wcf_plan ind k.

(** ** Part 3: Im2col [wgmma] conv with half-tile fragment moments ([WgmmaConvMomentsPrinter]) *)

Record wcm_cfg : Type := mk_wcm_cfg {
  wcm_conv : wcc_cfg;
  wcm_anchor : nat;
  wcm_anchor_ty : normalized_type;
  wcm_slots : nat;
  wcm_ybase : Z;
  wcm_pingpong : bool
}.

Definition wcm_n_cons : nat := 2.
Definition wcm_prod_threads : nat := 64.
Definition wcm_ob : list nat := [0; 1].
Definition wcm_raw_ob : list nat := [].
Definition wcm_vote_bufs : list (role_id * nat) := [].
Definition wcm_bulk_bufs : list (role_id * nat) := [(0, 2); (1, 3)].
Definition wcm_buf_bytes : nat := 8256.

Definition wcm_rs (c : wcm_cfg) : ring_spec :=
  let r := wcc_ns (wcm_conv c) in
  mk_ring_spec
    [0; 1; 2]
    r
    (fun b => if b <? 2 then r else 1)
    (fun b => match b with 0 => 0 | 1 => r | 2 => 2 * r | _ => 2 * r + 1 end)
    r
    true
    (fun m => Nat.leb r m)
    (fun _ => 2).

Definition wcm_plan (c : wcm_cfg) : smem_plan :=
  let r := wcc_ns (wcm_conv c) in
  let a_tot := r * wcc_a_slot_bytes in
  let b_tot := r * wcc_b_slot_bytes (wcm_conv c) in
  let sb0_off := a_tot + b_tot in
  let sb1_off := sb0_off + wcm_buf_bytes in
  let mbar_off := sb1_off + wcm_buf_bytes in
  mk_smem_plan
    [mk_smem_region 0 0 wcc_a_slot_bytes;
     mk_smem_region 1 a_tot (wcc_b_slot_bytes (wcm_conv c));
     mk_smem_region 2 sb0_off wcm_buf_bytes;
     mk_smem_region 3 sb1_off wcm_buf_bytes]
    mbar_off
    (mbar_off + 1120).

Record wcm_cons_v : Type := mk_wcm_cons_v {
  wcmv_cv : wcc_cons_v;
  wcmv_lt : nat;
  wcmv_warp : nat;
  wcmv_mfw0_b64 : nat;
  wcmv_mfw1_b64 : nat;
  wcmv_mfrd_b : nat;
  wcmv_fz : nat;
  wcmv_c4 : nat;
  wcmv_c16 : nat;
  wcmv_ybase : nat;
  wcmv_true : nat
}.

Definition gen_wcm_cons_pre (c : wcm_cfg) (iv : wcc_init) : M wcm_cons_v :=
  cv <- gen_wcc_cons_pre (wcm_conv c) iv ;;
  lt <- imm "arith.remui" (wci_tid iv) 128 ;;
  warp <- imm "arith.divui" lt 32 ;;
  lane <- imm "arith.remui" lt 32 ;;
  g4 <- imm "arith.divui" lane 4 ;;
  mfrl <- imm "arith.muli" g4 129 ;;
  mfw0 <- ib "arith.addi" mfrl (wccv_q2 cv) ;;
  mfw1 <- imm "arith.addi" mfw0 1032 ;;
  mfw0_b <- imm "arith.muli" mfw0 4 ;;
  mfw0_b64 <- icast mfw0_b i64t ;;
  mfw1_b <- imm "arith.muli" mfw1 4 ;;
  mfw1_b64 <- icast mfw1_b i64t ;;
  mfrd_b <- imm "arith.muli" lt 4 ;;
  fz <- op1 "arith.bitcast" f32t [(wci_zero32 iv, i32t)] [] ;;
  c4 <- kidx 4 ;;
  c16 <- kidx 16 ;;
  ybase <- kconst idx (wcm_ybase c) ;;
  btrue <- kconst i1t 1%Z ;;
  ret (mk_wcm_cons_v cv lt warp mfw0_b64 mfw1_b64 mfrd_b fz c4 c16 ybase btrue).

Definition gen_wcm_moments_store (c : wcm_cfg) (mv : wcm_cons_v) (cond pair_a pair_b row slot : nat) : M unit :=
  bd <- region (
    rs <- imm "arith.muli" row (wcm_slots c) ;;
    ix <- ib "arith.addi" rs slot ;;
    i2 <- imm "arith.muli" ix 2 ;;
    w1 <- ib "arith.addi" (wcmv_ybase mv) i2 ;;
    w2 <- imm "arith.addi" w1 1 ;;
    wcc_gstore (wcm_conv c) pair_a w1 ;;;
    wcc_gstore (wcm_conv c) pair_b w2) ;;
  emit (AsyncLocalIf (vreg cond) (snd bd)).

Definition gen_wcm_half_work (c : wcm_cfg) (iv : wcc_init) (mv : wcm_cons_v)
    (h role_idx i2pb b0 r0 r1 ok0 okb a0 a1 sa sb : nat) (ds_i32 : list nat) : M async_mlir_stmt :=
  let op := wcc_op (wcm_conv c) in
  let sb_ref := mk_smem_slot_ref (2 + role_idx) 0 in
  let bid_ssa := ("%pc_bar_id" ++ nvvm_nat role_idx)%string in
  let th_ssa := "%pc_bar_th128"%string in
  w_iv <- fresh ;;
  x1A <- fresh ;; x2A <- fresh ;; x1B <- fresh ;; x2B <- fresh ;;
  p1A <- fresh ;; p2A <- fresh ;; p1B <- fresh ;; p2B <- fresh ;;
  rr_iv <- fresh ;;
  y1A <- fresh ;; y2A <- fresh ;; y1B <- fresh ;; y2B <- fresh ;;
  r1A <- fresh ;; r2A <- fresh ;; r1B <- fresh ;; r2B <- fresh ;;
  pre_b <- region (
    pw <- cmp Eq idx (wcmv_warp mv) w_iv ;;
    ws <- mmap (fun i =>
            let base_b := if Nat.eqb ((i / 2) mod 2) 0 then wcmv_mfw0_b64 mv else wcmv_mfw1_b64 mv in
            co <- kconst i64t (Z.of_nat (4 * wcc_col_offset i)) ;;
            ob <- bin "arith.addi" i64t base_b co ;;
            ret (nth i ds_i32 0, mk_cp_line (vreg ob) 0 wcm_buf_bytes ""%string 4 None []))
          (seq 0 64) ;;
    ret (pw, ws)) ;;
  let '((pw, ws), pre_stmt) := pre_b in
  rd_pre_b <- region (
    w16 <- imm "arith.muli" w_iv 16 ;;
    pw0 <- ib "arith.addi" i2pb w16 ;;
    ret pw0) ;;
  let '(pw0, rd_pre_stmt) := rd_pre_b in
  rd_sc1_b <- region (
    ro <- imm "arith.muli" rr_iv 516 ;;
    ob <- ib "arith.addi" (wcmv_mfrd_b mv) ro ;;
    ob64 <- icast ob i64t ;;
    ret ob64) ;;
  let '(ob64, rd_sc1_stmt) := rd_sc1_b in
  v_i32 <- fresh ;;
  rd_sc2_b <- region (
    v <- op1 "arith.bitcast" f32t [(v_i32, i32t)] [] ;;
    px <- ib "arith.addi" pw0 rr_iv ;;
    b <- imm "arith.divui" px op ;;
    ea <- cmp Eq idx b b0 ;;
    a <- sel f32t ea a0 a1 ;;
    d <- op1 "arith.subf" f32t [(v, f32t); (a, f32t)] [] ;;
    sq <- op1 "arith.mulf" f32t [(d, f32t); (d, f32t)] [] ;;
    p1 <- sel f32t ea y1A y1B ;;
    p2 <- sel f32t ea y2A y2B ;;
    n1 <- op1 "arith.addf" f32t [(p1, f32t); (d, f32t)] [] ;;
    n2 <- op1 "arith.addf" f32t [(p2, f32t); (sq, f32t)] [] ;;
    z1A <- sel f32t ea n1 y1A ;;
    z2A <- sel f32t ea n2 y2A ;;
    z1B <- sel f32t ea y1B n1 ;;
    z2B <- sel f32t ea y2B n2 ;;
    ret (z1A, z2A, z1B, z2B)) ;;
  let '((z1A, z2A, z1B, z2B), rd_sc2_stmt) := rd_sc2_b in
  let rr_tag := ("%mf" ++ nvvm_nat h ++ "_" ++ nvvm_nat role_idx ++ "_ld")%string in
  let st_tag := ("%mf" ++ nvvm_nat h ++ "_" ++ nvvm_nat role_idx ++ "_st")%string in
  let rr_body :=
    AsyncSeq rd_sc1_stmt
      (AsyncSeq (AsyncNvvm (NvvmSmemLoadAt rr_tag v_i32 sb_ref (mk_cp_line (vreg ob64) 0 wcm_buf_bytes ""%string 4 None [])))
                rd_sc2_stmt) in
  let rr_loop :=
    AsyncFor (vreg rr_iv) "%pc_epi_lo0"%string (vreg (wcmv_c16 mv)) "%pc_epi_st1"%string
      [LaAcc y1A x1A z1A r1A f32t;
       LaAcc y2A x2A z2A r2A f32t;
       LaAcc y1B x1B z1B r1B f32t;
       LaAcc y2B x2B z2B r2B f32t]
      rr_body in
  post_copy_b <- region (
    s1A <- sel f32t (wcmv_true mv) r1A r1A ;;
    s2A <- sel f32t (wcmv_true mv) r2A r2A ;;
    s1B <- sel f32t (wcmv_true mv) r1B r1B ;;
    s2B <- sel f32t (wcmv_true mv) r2B r2B ;;
    ret (s1A, s2A, s1B, s2B)) ;;
  let '((s1A, s2A, s1B, s2B), post_copy_stmt) := post_copy_b in
  let w_body :=
    match ws with
    | w0 :: wrest =>
        AsyncSeq
          (AsyncSeq pre_stmt
            (AsyncSeq (AsyncNvvm (NvvmSmemStoreCondN st_tag pw sb_ref w0 wrest))
              (AsyncSeq (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))
                (AsyncSeq rd_pre_stmt
                  (AsyncSeq rr_loop
                    (AsyncSeq (AsyncNvvm (NvvmFenceProxyAsync "cta"%string))
                      (AsyncNvvm (NvvmNamedBarrier bid_ssa th_ssa (2 + role_idx) 128))))))))
          post_copy_stmt
    | [] => post_copy_stmt
    end in
  let w_loop :=
    AsyncFor (vreg w_iv) "%pc_epi_lo0"%string (vreg (wcmv_c4 mv)) "%pc_epi_st1"%string
      [LaAcc x1A (wcmv_fz mv) s1A p1A f32t;
       LaAcc x2A (wcmv_fz mv) s2A p2A f32t;
       LaAcc x1B (wcmv_fz mv) s1B p1B f32t;
       LaAcc x2B (wcmv_fz mv) s2B p2B f32t]
      w_body in
  st_b <- region (
    gen_wcm_moments_store c mv ok0 p1A p2A r0 sa ;;;
    gen_wcm_moments_store c mv okb p1B p2B r1 sb) ;;
  ret (AsyncSeq w_loop (snd st_b)).

Definition gen_wcm_moments_half (c : wcm_cfg) (iv : wcc_init) (mv : wcm_cons_v)
    (h i2t i2pb : nat) (ds : list nat) : M async_mlir_stmt :=
  let op := wcc_op (wcm_conv c) in
  setup <- region (
    b0 <- imm "arith.divui" i2pb op ;;
    bo <- imm "arith.muli" b0 128 ;;
    r0 <- ib "arith.addi" bo (wcmv_lt mv) ;;
    r1 <- imm "arith.addi" r0 128 ;;
    ok0 <- cmp ULt idx r0 (wci_conv_rows iv) ;;
    ok1 <- cmp ULt idx r1 (wci_conv_rows iv) ;;
    ra0 <- sel idx ok0 r0 (wci_c0 iv) ;;
    ra1 <- sel idx ok1 r1 (wci_c0 iv) ;;
    a0 <- op1 "memref.load" f32t [(wcm_anchor c, wcm_anchor_ty c); (ra0, idx)] [] ;;
    a1 <- op1 "memref.load" f32t [(wcm_anchor c, wcm_anchor_ty c); (ra1, idx)] [] ;;
    h2 <- imm "arith.muli" i2t 2 ;;
    hh <- imm "arith.addi" h2 h ;;
    im0 <- imm "arith.muli" b0 op ;;
    f0 <- imm "arith.divui" im0 64 ;;
    sa <- ib "arith.subi" hh f0 ;;
    im1 <- imm "arith.addi" im0 op ;;
    f1 <- imm "arith.divui" im1 64 ;;
    sb <- ib "arith.subi" hh f1 ;;
    pl <- imm "arith.addi" i2pb 63 ;;
    bl <- imm "arith.divui" pl op ;;
    hb <- cmp Ne idx bl b0 ;;
    okb <- bin "arith.andi" i1t ok1 hb ;;
    ds_i32 <- mmap (fun v => op1 "arith.bitcast" i32t [(v, f32t)] []) ds ;;
    ret (b0, r0, r1, ok0, okb, a0, a1, sa, sb, ds_i32)) ;;
  let '((b0, r0, r1, ok0, okb, a0, a1, sa, sb, ds_i32), setup_stmt) := setup in
  arm0 <- gen_wcm_half_work c iv mv h 0 i2pb b0 r0 r1 ok0 okb a0 a1 sa sb ds_i32 ;;
  arm1 <- gen_wcm_half_work c iv mv h 1 i2pb b0 r0 r1 ok0 okb a0 a1 sa sb ds_i32 ;;
  ret (AsyncSeq setup_stmt (AsyncRoleIf "%pc_is_c0"%string [0] false arm0 (Some arm1))).

Definition gen_wcm_tile_epi (c : wcm_cfg) (iv : wcc_init) (mv : wcm_cons_v)
    (i2t i2tvalid i2pb0 i2pb1 out0 out1 : nat) : M async_mlir_stmt :=
  let conv := wcm_conv c in
  let cv := wcmv_cv mv in
  h0_pre <- region (
    d0a <- fresh ;; dsa <- mmap (fun _ => fresh) (seq 0 63) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg out0) 128 (wcc_grp0 conv) d0a dsa)) ;;;
    gen_wcc_half_stores conv iv cv i2pb0 (d0a :: dsa) ;;;
    ret (d0a :: dsa)) ;;
  h0_mom <- gen_wcm_moments_half c iv mv 0 i2t i2pb0 (fst h0_pre) ;;
  h1_pre <- region (
    d0b <- fresh ;; dsb <- mmap (fun _ => fresh) (seq 0 63) ;;
    emit (AsyncNvvm (NvvmWgmmaAccRead (vreg out1) 128 (wcc_grp1 conv) d0b dsb)) ;;;
    gen_wcc_half_stores conv iv cv i2pb1 (d0b :: dsb) ;;;
    ret (d0b :: dsb)) ;;
  h1_mom <- gen_wcm_moments_half c iv mv 1 i2t i2pb1 (fst h1_pre) ;;
  ret (AsyncBranchIf (vreg i2tvalid)
         (AsyncSeq (AsyncSeq (snd h0_pre) h0_mom) (AsyncSeq (snd h1_pre) h1_mom))
         None).

Definition gen_wcm_kernel (c : wcm_cfg) : M pckx_kernel :=
  let conv := wcm_conv c in
  ini <- region (gen_wcc_init conv) ;;
  let iv := fst ini in
  ppre <- region (gen_wcc_prod_pre conv) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wcc_prod_tile conv iv pv ptiv) ;;
  let ptv := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wcc_prod_chunk conv iv pk) ;;
  let pcv := fst pmid in
  let tmas := wcc_prod_tma_ops conv iv pv ptv pcv in
  cpre <- region (gen_wcm_cons_pre c iv) ;;
  let mv := fst cpre in
  let cv := wcmv_cv mv in
  ctiv <- fresh ;;
  ctile <- region (
    i2t2 <- imm "arith.muli" ctiv 2 ;;
    i2t <- ib "arith.addi" i2t2 (wccv_j cv) ;;
    i2tvalid <- cmp ULt idx i2t (wci_btiles iv) ;;
    i2pb0 <- imm "arith.muli" i2t 128 ;;
    i2pb1 <- imm "arith.addi" i2pb0 64 ;;
    acc0 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) 128 (wcc_grp0 conv))) ;;;
    acc1 <- fresh ;; emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc1) 128 (wcc_grp1 conv))) ;;;
    ret (i2t, i2tvalid, i2pb0, i2pb1, acc0, acc1)) ;;
  let '(i2t, i2tvalid, i2pb0, i2pb1, acc0, acc1) := fst ctile in
  ck <- fresh ;;
  acc0_arg <- fresh ;; acc0_out <- fresh ;;
  acc1_arg <- fresh ;; acc1_out <- fresh ;;
  ciss <- region (gen_wcc_iss conv iv cv acc0_arg acc1_arg) ;;
  let '(acc0_nx, acc1_nx) := fst ciss in
  cmid <- region (
    pend <- cmp Ne idx ck (wci_c0 iv) ;;
    last <- cmp Eq idx ck (wci_chunks_m1 iv) ;;
    ret (pend, last)) ;;
  let '(pend, last) := fst cmid in
  epi_stmt <- gen_wcm_tile_epi c iv mv i2t i2tvalid i2pb0 i2pb1 acc0_out acc1_out ;;
  ret (mk_pckx_kernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string "%pc_init_prod"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         0 0
         (vreg ctiv) (vreg ptiv)
         (vreg (wci_bid iv)) (vreg (wci_stiles iv)) (vreg (wci_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wci_chunks iv)) (vreg (wci_ticks iv))
         "%pc_prod_par"%string "%pc_raw_par"%string "%pc_cons_par"%string
         "%pc_pft"%string "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string (wcc_tx_bytes conv)
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip AsyncSkip
         (snd cpre) (snd ctile)
         "%pc_gi"%string "%pc_ngr"%string "%pc_gg"%string [] AsyncSkip "%pc_gcnt"%string AsyncSkip
         [LaWgAcc (vreg acc0_arg) (vreg acc0) (vreg acc0_nx) (vreg acc0_out) 128 (wcc_grp0 conv);
          LaWgAcc (vreg acc1_arg) (vreg acc1) (vreg acc1_nx) (vreg acc1_out) 128 (wcc_grp1 conv)]
         AsyncSkip AsyncSkip (snd ciss) (snd cmid)
         (vreg pend) (vreg last) epi_stmt AsyncSkip AsyncSkip).

Definition wcm_kernel (c : wcm_cfg) : pckx_kernel :=
  fst (gen_wcm_kernel c (mk_gst (S (wcc_grp1 (wcm_conv c))) [])).

Definition wcm_prog (c : wcm_cfg) (k : pckx_kernel) : async_mlir_stmt :=
  pckx_prog wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false false k.

Definition wcm_uc (c : wcm_cfg) (k : pckx_kernel) : list string :=
  stmt_branch_conds (wcm_prog c k).

Definition wcm_gate (c : wcm_cfg) (k : pckx_kernel) : bool :=
  pckx_gate (wcm_rs c) wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false false
    wcm_ob wcm_raw_ob wcm_vote_bufs wcm_bulk_bufs [wcc_grp0 (wcm_conv c); wcc_grp1 (wcm_conv c)]
    (wcm_uc c k) (wcc_sig_args (wcm_conv c)) (wcm_plan c) k.

Definition wcm_rp (c : wcm_cfg) : pc_ring_params :=
  pckx_rp (wcm_rs c) wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false
    wcm_ob wcm_raw_ob wcm_vote_bufs wcm_bulk_bufs [wcc_grp0 (wcm_conv c); wcc_grp1 (wcm_conv c)].

Definition wcm_trace (c : wcm_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckx_kernel)
    : role_progs :=
  pckx_trace (wcm_rs c) wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false false
    wcm_ob wcm_raw_ob wcm_vote_bufs wcm_bulk_bufs [wcc_grp0 (wcm_conv c); wcc_grp1 (wcm_conv c)] bo tc T C k.

Theorem wcm_gate_sound : forall c k,
  wcm_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C k).
Proof.
  intros c k H.
  exact (pckx_gate_sound (wcm_rs c) wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false false
           wcm_ob wcm_raw_ob wcm_vote_bufs wcm_bulk_bufs [wcc_grp0 (wcm_conv c); wcc_grp1 (wcm_conv c)]
           (wcm_uc c k) (wcc_sig_args (wcm_conv c)) (wcm_plan c) k H).
Qed.

Definition wcm_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wcm_cfg) (ind : string) (k : pckx_kernel) : string :=
  let la (iv : string) : string :=
    if String.eqb iv (pckx_ck k) || String.eqb iv (pckx_pk k) then
      " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
    else ""%string in
  pckx_print_body_la (wcm_rs c) wcm_n_cons wcm_prod_threads (wcc_ns (wcm_conv c)) false false false false
    la rp rt (wcm_plan c) ind k.
