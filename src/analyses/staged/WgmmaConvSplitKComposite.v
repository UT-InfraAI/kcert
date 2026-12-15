(** * The Hopper S3 split-K im2col convolution composite term (KCert #1706 Wave 3)

    Unified producer/consumer [pckernel] generator (analyses/staged/AsyncWgmmaPhasedKernel.v) covering
    both guard-free split-K NHWC im2col convolution bodies on [h100@v0]:
    - 256-pixel super-tile ([wcsk_tile_m = 256], 2 consumer warpgroups + 64-thread producer = 320 threads,
      ring depth [R = 4] for [OC = 128] and [R = 5] for [OC in {32, 64}], 2D and 3D volumetric im2col);
    - 64-pixel tile ([wcsk_tile_m = 64], 1 consumer warpgroup + 32-thread producer = 160 threads,
      ring depth [R = 4], unit-stride 2D/3D and strided 2D im2col);
    - Output-channel tiling ([total_oc / OC] column tiles per spatial tile), optional split-K along
      [gpu.block_id z] with private FP32 workspace slab offset, and 8-byte aligned [vector<2xf32>]
      NHWC partial stores.

    Gate theorem [wcsk_gate_sound] proves [bridge_safe /\ thread_phased] for every branch oracle,
    every tile count [T], and every positive per-split chunk count [C >= 1] via
    [AsyncWgmmaPhasedKernel.pck_gate_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncGenMonad PhasedRingDef AsyncWgmmaPhasedKernel
  WgmmaRnaDirectComposite WgmmaConvComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Configuration *)

Record wcsk_cfg : Type := mk_wcsk_cfg {
  wcsk_tile_m : nat;
  wcsk_ch : nat;
  wcsk_oc : nat;
  wcsk_total_oc : nat;
  wcsk_ns : nat;
  wcsk_grid : nat;
  wcsk_splits : nat;
  wcsk_nst_s : nat;
  wcsk_slab_words : Z;
  wcsk_v3 : bool;
  wcsk_strided : bool;
  wcsk_sw : nat;
  wcsk_sh : nat;
  wcsk_op : nat;
  wcsk_ohw : nat;
  wcsk_oh : nat;
  wcsk_ow : nat;
  wcsk_kw : nat;
  wcsk_kh : nat;
  wcsk_cpt : nat;
  wcsk_dh : nat;
  wcsk_dd : nat;
  wcsk_pw : nat;
  wcsk_ph : nat;
  wcsk_pd : nat;
  wcsk_oty : normalized_type;
  wcsk_itext : string;
  wcsk_wtext : string;
  wcsk_otext : string
}.

Definition wcsk_is64 (c : wcsk_cfg) : bool := Nat.eqb (wcsk_tile_m c) 64.
Definition wcsk_n_cons (c : wcsk_cfg) : nat := if wcsk_is64 c then 1 else 2.
Definition wcsk_prod_threads (c : wcsk_cfg) : nat := if wcsk_is64 c then 32 else 64.
Definition wcsk_threads (c : wcsk_cfg) : nat := 128 * wcsk_n_cons c + wcsk_prod_threads c.
Definition wcsk_minctasm (c : wcsk_cfg) : nat := if wcsk_is64 c then 2 else 1.
Definition wcsk_ob : list nat := [0; 1].
Definition wcsk_grp0 : nat := 6.
Definition wcsk_grp1 : nat := 7.
Definition wcsk_groups (c : wcsk_cfg) : list nat :=
  if wcsk_is64 c then [wcsk_grp0] else [wcsk_grp0; wcsk_grp1].

Definition wcsk_a_slot_bytes (c : wcsk_cfg) : nat := 4 * wcsk_ch c * wcsk_tile_m c.
Definition wcsk_b_slot_bytes (c : wcsk_cfg) : nat := 4 * wcsk_ch c * wcsk_oc c.
Definition wcsk_tx_bytes (c : wcsk_cfg) : nat := wcsk_a_slot_bytes c + wcsk_b_slot_bytes c.

Definition wcsk_slice_const (ch q : nat) : Z :=
  if Nat.eqb ch 32 then wcc_slice_const q
  else wg_descriptor_encode
         {| wg_start := Z.of_nat (2 * q);
            wg_leading := 1%Z;
            wg_stride := 32%Z;
            wg_base_offset := 0%Z;
            wg_swizzle_mode := WgSwizzle64 |}.

Definition wcsk_rs_spec (c : wcsk_cfg) : ring_spec :=
  let r := wcsk_ns c in
  mk_ring_spec
    (seq 0 (S (wcsk_n_cons c)))
    r
    (fun _ => r)
    (fun b => r * b)
    r
    true
    (fun m => Nat.leb r m)
    (fun _ => 2).

Definition wcsk_plan (c : wcsk_cfg) : smem_plan :=
  let r := wcsk_ns c in
  let asb := wcsk_a_slot_bytes c in
  let bsb := wcsk_b_slot_bytes c in
  let a_total := r * asb in
  let mbar_off := a_total + r * bsb in
  mk_smem_plan
    [mk_smem_region 0 0 asb; mk_smem_region 1 a_total bsb]
    mbar_off
    (mbar_off + 1280).

Definition wcsk_sig (c : wcsk_cfg) : list (string * string) :=
  [(vreg 0, wcsk_itext c); (vreg 1, wcsk_wtext c); (vreg 2, wcsk_otext c);
   (vreg 3, "index"%string);
   (vreg 4, "memref<32xi32>"%string); (vreg 5, "memref<32xi32>"%string)].

(** ** Per-CTA shared init values *)

Record wcsk_init : Type := mk_wcsk_init {
  wsk_c0 : nat; wsk_c1 : nat;
  wsk_tid : nat; wsk_bid : nat;
  wsk_zero32 : nat; wsk_ticks : nat; wsk_zero64 : nat;
  wsk_npix : nat; wsk_btiles : nat; wsk_tottiles : nat; wsk_grid : nat;
  wsk_chunks : nat; wsk_c0_slice : nat; wsk_slab : nat
}.

Definition gen_wcsk_init (c : wcsk_cfg) : M wcsk_init :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0 ;; ticks <- kconst i32t 10000000 ;; zero64 <- kconst i64t 0 ;;
  let toc := wcsk_total_oc c in
  let noc := toc / wcsk_oc c in
  rows1 <- imm "arith.addi" 3 (toc - 1) ;;
  nbat <- imm "arith.divui" rows1 toc ;;
  npix <- imm "arith.muli" nbat (wcsk_op c) ;;
  bt_tot <- (if wcsk_is64 c then
               npix1 <- imm "arith.addi" npix 63 ;;
               btiles <- imm "arith.divui" npix1 64 ;;
               tottiles <- (if Nat.eqb noc 1 then ret btiles else imm "arith.muli" btiles noc) ;;
               ret (btiles, tottiles)
             else
               npix1 <- imm "arith.addi" npix 127 ;;
               btiles <- imm "arith.divui" npix1 128 ;;
               bt1 <- imm "arith.addi" btiles 1 ;;
               stiles <- imm "arith.divui" bt1 2 ;;
               tottiles <- (if Nat.eqb noc 1 then ret stiles else imm "arith.muli" stiles noc) ;;
               ret (btiles, tottiles)) ;;
  cgrid <- kidx (wcsk_grid c) ;;
  chunks <- kidx (wcsk_nst_s c) ;;
  sl <- (if Nat.eqb (wcsk_splits c) 1 then ret (c0, c0)
         else
           slice <- gpuid_z "gpu.block_id" ;;
           sc0 <- ib "arith.muli" slice chunks ;;
           slabw <- kconst idx (wcsk_slab_words c) ;;
           slab <- ib "arith.muli" slice slabw ;;
           ret (sc0, slab)) ;;
  ret (mk_wcsk_init c0 c1 tid bid zero32 ticks zero64 npix (fst bt_tot) (snd bt_tot) cgrid chunks (fst sl) (snd sl)).

(** ** Producer setup, tile coords, chunk coords, and TMA op list *)

Record wcsk_prod_v : Type := mk_wcsk_prod_v {
  wskp_tmap : nat; wskp_tmbp : nat;
  wskp_pw : nat; wskp_ph : nat; wskp_pd : nat
}.

Definition gen_wcsk_prod_pre (c : wcsk_cfg) : M wcsk_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap 4)) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp 5)) ;;;
  pw <- kconst i32t (Z.of_nat (wcsk_pw c)) ;;
  ph <- kconst i32t (Z.of_nat (wcsk_ph c)) ;;
  pd <- kconst i32t (Z.of_nat (wcsk_pd c)) ;;
  ret (mk_wcsk_prod_v tmap tmbp pw ph pd).

Record wcsk_ptile_v : Type := mk_wcsk_ptile_v {
  wskpt_pochi : nat;
  wskpt_pbi : nat;
  wskpt_pcw : nat; wskpt_pcy : nat; wskpt_pcz : nat
}.

Definition gen_wcsk_prod_tile (c : wcsk_cfg) (iv : wcsk_init) (pv : wcsk_prod_v) (ptiv : nat) : M wcsk_ptile_v :=
  let noc := wcsk_total_oc c / wcsk_oc c in
  st_oc <- (if Nat.eqb noc 1 then ret (ptiv, wsk_zero32 iv)
            else
              pst <- imm "arith.divui" ptiv noc ;;
              poc <- imm "arith.remui" ptiv noc ;;
              poch <- imm "arith.muli" poc (wcsk_oc c) ;;
              pochi <- icast poch i32t ;;
              ret (pst, pochi)) ;;
  let '(pst, pochi) := st_oc in
  pp0 <- imm "arith.muli" pst (wcsk_tile_m c) ;;
  pb <- imm "arith.divui" pp0 (wcsk_op c) ;;
  pq <- imm "arith.remui" pp0 (wcsk_op c) ;;
  pbi <- icast pb i32t ;;
  if wcsk_strided c then
    poh0 <- imm "arith.divui" pq (wcsk_ow c) ;;
    pow0 <- imm "arith.remui" pq (wcsk_ow c) ;;
    pohs <- (if Nat.eqb (wcsk_sh c) 1 then ret poh0 else imm "arith.muli" poh0 (wcsk_sh c)) ;;
    pows <- (if Nat.eqb (wcsk_sw c) 1 then ret pow0 else imm "arith.muli" pow0 (wcsk_sw c)) ;;
    pxwi <- icast pows i32t ;;
    pxhi <- icast pohs i32t ;;
    pcw <- bin "arith.subi" i32t pxwi (wskp_pw pv) ;;
    pcy <- bin "arith.subi" i32t pxhi (wskp_ph pv) ;;
    ret (mk_wcsk_ptile_v pochi pbi pcw pcy (wsk_zero32 iv))
  else if wcsk_v3 c then
    pod0 <- imm "arith.divui" pq (wcsk_ohw c) ;;
    pqh <- imm "arith.divui" pq (wcsk_ow c) ;;
    poh0 <- imm "arith.remui" pqh (wcsk_oh c) ;;
    pow0 <- imm "arith.remui" pq (wcsk_ow c) ;;
    pxwi <- icast pow0 i32t ;;
    pxhi <- icast poh0 i32t ;;
    pxdi <- icast pod0 i32t ;;
    pcw <- bin "arith.subi" i32t pxwi (wskp_pw pv) ;;
    pcy <- bin "arith.subi" i32t pxhi (wskp_ph pv) ;;
    pcz <- bin "arith.subi" i32t pxdi (wskp_pd pv) ;;
    ret (mk_wcsk_ptile_v pochi pbi pcw pcy pcz)
  else
    poh0 <- imm "arith.divui" pq (wcsk_ow c) ;;
    pow0 <- imm "arith.remui" pq (wcsk_ow c) ;;
    pxwi <- icast pow0 i32t ;;
    pxhi <- icast poh0 i32t ;;
    pcw <- bin "arith.subi" i32t pxwi (wskp_pw pv) ;;
    pcy <- bin "arith.subi" i32t pxhi (wskp_ph pv) ;;
    ret (mk_wcsk_ptile_v pochi pbi pcw pcy (wsk_zero32 iv)).

Record wcsk_pchunk_v : Type := mk_wcsk_pchunk_v {
  wskpc_pchi : nat; wskpc_ptapi : nat;
  wskpc_pkw16 : nat; wskpc_pkh16 : nat; wskpc_pkd16 : nat
}.

Definition gen_wcsk_prod_chunk (c : wcsk_cfg) (iv : wcsk_init) (pk : nat) : M wcsk_pchunk_v :=
  pc <- (if Nat.eqb (wcsk_splits c) 1 then ret pk else ib "arith.addi" (wsk_c0_slice iv) pk) ;;
  if wcsk_v3 c then
    ptap <- imm "arith.divui" pc (wcsk_cpt c) ;;
    pcc <- imm "arith.remui" pc (wcsk_cpt c) ;;
    pkr <- imm "arith.divui" ptap (wcsk_kw c) ;;
    pkw <- imm "arith.remui" ptap (wcsk_kw c) ;;
    pkh <- imm "arith.remui" pkr (wcsk_kh c) ;;
    pkd <- imm "arith.divui" pkr (wcsk_kh c) ;;
    pch <- imm "arith.muli" pcc (wcsk_ch c) ;;
    pkhd <- imm "arith.muli" pkh (wcsk_dh c) ;;
    pkdd <- imm "arith.muli" pkd (wcsk_dd c) ;;
    pchi <- icast pch i32t ;;
    ptapi <- icast ptap i32t ;;
    pkw16 <- icast pkw i16t ;;
    pkh16 <- icast pkhd i16t ;;
    pkd16 <- icast pkdd i16t ;;
    ret (mk_wcsk_pchunk_v pchi ptapi pkw16 pkh16 pkd16)
  else
    ptap <- imm "arith.divui" pc (wcsk_cpt c) ;;
    pcc <- imm "arith.remui" pc (wcsk_cpt c) ;;
    pkh <- imm "arith.divui" ptap (wcsk_kw c) ;;
    pkw <- imm "arith.remui" ptap (wcsk_kw c) ;;
    pch <- imm "arith.muli" pcc (wcsk_ch c) ;;
    pkhd <- imm "arith.muli" pkh (wcsk_dh c) ;;
    pchi <- icast pch i32t ;;
    ptapi <- icast ptap i32t ;;
    pkw16 <- icast pkw i16t ;;
    pkh16 <- icast pkhd i16t ;;
    ret (mk_wcsk_pchunk_v pchi ptapi pkw16 pkh16 pkw16).

Definition wcsk_prod_tma_ops (c : wcsk_cfg) (pv : wcsk_prod_v)
    (pt : wcsk_ptile_v) (pc : wcsk_pchunk_v) : list nvvm_op :=
  let m0 := mk_mbar_ref 0 in
  let im2col_px := (wcsk_tile_m c * wcsk_ch c / 32)%nat in
  let a_op :=
    if wcsk_v3 c then
      NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) (vreg (wskp_tmap pv)) m0
        [vreg (wskpc_pchi pc); vreg (wskpt_pcw pt); vreg (wskpt_pcy pt); vreg (wskpt_pcz pt); vreg (wskpt_pbi pt)]
        [vreg (wskpc_pkw16 pc); vreg (wskpc_pkh16 pc); vreg (wskpc_pkd16 pc)] im2col_px
    else
      NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) (vreg (wskp_tmap pv)) m0
        [vreg (wskpc_pchi pc); vreg (wskpt_pcw pt); vreg (wskpt_pcy pt); vreg (wskpt_pbi pt)]
        [vreg (wskpc_pkw16 pc); vreg (wskpc_pkh16 pc)] im2col_px in
  let b_op :=
    NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wskp_tmbp pv)) m0
      [vreg (wskpc_pchi pc); vreg (wskpc_ptapi pc); vreg (wskpt_pochi pt)] None (wcsk_b_slot_bytes c) in
  [a_op; b_op].

(** ** Consumer setup, issue, and aligned NHWC partial stores *)

Record wcsk_cons_v : Type := mk_wcsk_cons_v {
  wskc_j : nat;
  wskc_wr16g : nat; wskc_q2 : nat;
  wskc_jbytes0 : nat; wskc_jbytes1 : nat
}.

Definition gen_wcsk_cons_pre (c : wcsk_cfg) (iv : wcsk_init) : M wcsk_cons_v :=
  let tid := wsk_tid iv in
  if wcsk_is64 c then
    warp <- imm "arith.divui" tid 32 ;;
    lane <- imm "arith.remui" tid 32 ;;
    rg <- imm "arith.divui" lane 4 ;;
    cg <- imm "arith.remui" lane 4 ;;
    wr16 <- imm "arith.muli" warp 16 ;;
    wr16g <- ib "arith.addi" wr16 rg ;;
    q2 <- imm "arith.muli" cg 2 ;;
    ret (mk_wcsk_cons_v (wsk_c0 iv) wr16g q2 (wsk_zero64 iv) (wsk_zero64 iv))
  else
    let half_bytes := Z.of_nat (256 * wcsk_ch c) in
    j <- imm "arith.divui" tid 128 ;;
    jq <- icast j i64t ;;
    c_wg <- kconst i64t (2 * half_bytes) ;;
    c_half <- kconst i64t half_bytes ;;
    jbytes0 <- bin "arith.muli" i64t jq c_wg ;;
    jbytes1 <- bin "arith.addi" i64t jbytes0 c_half ;;
    ln <- gen_wcc_epi_lane tid ;;
    let '(wr16g, _, q2) := ln in
    ret (mk_wcsk_cons_v j wr16g q2 jbytes0 jbytes1).

Definition gen_wcsk_iss64 (c : wcsk_cfg) (iv : wcsk_init) (acc0_in : nat) : M nat :=
  let oc := wcsk_oc c in
  let ch := wcsk_ch c in
  let step (cur : nat) (u : nat) : M nat :=
    let sc := wcsk_slice_const ch u in
    da <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da (mk_smem_slot_ref 0 0) (wsk_zero64 iv) sc)) ;;;
    db <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wsk_zero64 iv) sc)) ;;;
    d0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg d0) (vreg cur) wcsk_grp0)
                       da db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 oc 8 1%Z 1%Z 1%Z)) ;;;
    ret d0 in
  p1 <- step acc0_in 0 ;;
  p2 <- step p1 1 ;;
  if Nat.eqb ch 16 then ret p2
  else
    p3 <- step p2 2 ;;
    step p3 3.

Definition gen_wcsk_iss256 (c : wcsk_cfg) (iv : wcsk_init) (cv : wcsk_cons_v) (acc0_in acc1_in : nat) : M (nat * nat) :=
  let oc := wcsk_oc c in
  let ch := wcsk_ch c in
  let step (cur : nat * nat) (u : nat) : M (nat * nat) :=
    let sc := wcsk_slice_const ch u in
    let sd := if Nat.eqb (wcsk_nst_s c) 1 && Nat.eqb u 0 then 0%Z else 1%Z in
    da0 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da0 (mk_smem_slot_ref 0 0) (wskc_jbytes0 cv) sc)) ;;;
    da1 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da1 (mk_smem_slot_ref 0 0) (wskc_jbytes1 cv) sc)) ;;;
    db <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wsk_zero64 iv) sc)) ;;;
    d0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg d0) (vreg (fst cur)) wcsk_grp0)
                       da0 db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 oc 8 sd 1%Z 1%Z)) ;;;
    d1 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg d1) (vreg (snd cur)) wcsk_grp1)
                       da1 db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 oc 8 sd 1%Z 1%Z)) ;;;
    ret (d0, d1) in
  p1 <- step (acc0_in, acc1_in) 0 ;;
  p2 <- step p1 1 ;;
  if Nat.eqb ch 16 then ret p2
  else
    p3 <- step p2 2 ;;
    step p3 3.

Definition gen_wcsk_half_stores (c : wcsk_cfg) (iv : wcsk_init) (cv : wcsk_cons_v)
    (pb_h i2oc_off : nat) (vs : list nat) : M unit :=
  let oc := wcsk_oc c in
  let toc := wcsk_total_oc c in
  let noc := toc / oc in
  let nregs := oc / 2 in
  col_base <- (if Nat.eqb noc 1 then ret (wskc_q2 cv) else ib "arith.addi" i2oc_off (wskc_q2 cv)) ;;
  mfor 2 (fun rh =>
    m <- (if Nat.eqb rh 0 then ret (wskc_wr16g cv) else imm "arith.addi" (wskc_wr16g cv) 8) ;;
    x <- ib "arith.addi" pb_h m ;;
    ok <- cmp ULt idx x (wsk_npix iv) ;;
    bd <- region (
      px <- imm "arith.muli" x toc ;;
      pbase <- (if Nat.eqb (wcsk_splits c) 1 then ret px else ib "arith.addi" (wsk_slab iv) px) ;;
      rbase <- ib "arith.addi" pbase col_base ;;
      mfor (nregs / 4) (fun cg =>
        let i0 := 4 * cg + 2 * rh in
        let i1 := S i0 in
        addr <- (if Nat.eqb cg 0 then ret rbase else imm "arith.addi" rbase (8 * cg)) ;;
        tg <- epb_tag ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg [nth i0 vs 0; nth i1 vs 0] 2
                           (wcsk_oty c) (wcsk_otext c) addr 8)))) ;;
    emit (AsyncLocalIf (vreg ok) (snd bd))).

(** ** Assemble the [pckernel] *)

Definition gen_wcsk_kernel (c : wcsk_cfg) : M pckernel :=
  ini <- region (gen_wcsk_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (gen_wcsk_prod_pre c) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wcsk_prod_tile c iv pv ptiv) ;;
  let pt := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wcsk_prod_chunk c iv pk) ;;
  let pc := fst pmid in
  let tmas := wcsk_prod_tma_ops c pv pt pc in
  (* Consumer *)
  cpre <- region (gen_wcsk_cons_pre c iv) ;;
  let cv := fst cpre in
  let oc := wcsk_oc c in
  let noc := wcsk_total_oc c / oc in
  ctiv <- fresh ;;
  ck <- fresh ;;
  if wcsk_is64 c then
    ctile <- region (
      st_oc <- (if Nat.eqb noc 1 then ret (ctiv, wsk_c0 iv)
                else
                  i2st <- imm "arith.divui" ctiv noc ;;
                  i2oc <- imm "arith.remui" ctiv noc ;;
                  i2oc_off <- imm "arith.muli" i2oc oc ;;
                  ret (i2st, i2oc_off)) ;;
      let '(i2st, i2oc_off) := st_oc in
      i2pb0 <- imm "arith.muli" i2st 64 ;;
      acc0 <- fresh ;;
      emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) oc wcsk_grp0)) ;;;
      ret (i2oc_off, i2pb0, acc0)) ;;
    let '(i2oc_off, i2pb0, acc0) := fst ctile in
    acc0_arg <- fresh ;; acc0_out <- fresh ;;
    iss <- region (gen_wcsk_iss64 c iv acc0_arg) ;;
    let acc0_next := fst iss in
    cmid <- region (cmp Ne idx ck (wsk_c0 iv)) ;;
    let pend := fst cmid in
    cepi <- region (
      vs0 <- gen_wcc_acc_read oc wcsk_grp0 acc0_out ;;
      gen_wcsk_half_stores c iv cv i2pb0 i2oc_off vs0) ;;
    ret (mk_pckernel
           (snd ini)
           "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string
           "%pc_is_cons"%string "%pc_prod_lead"%string
           0 0
           (vreg ctiv) (vreg ptiv)
           (vreg (wsk_bid iv)) (vreg (wsk_tottiles iv)) (vreg (wsk_grid iv))
           "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
           (vreg pk) (vreg ck)
           (vreg (wsk_chunks iv)) (vreg (wsk_ticks iv))
           "%pc_prod_par"%string "%pc_cons_par"%string
           "%pc_prev_tok"%string "%pc_last_tok"%string
           "%pc_tx_bytes"%string (wcsk_tx_bytes c)
           (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip
           (snd cpre) (snd ctile)
           [LaWgAcc (vreg acc0_arg) (vreg acc0) (vreg acc0_next) (vreg acc0_out) oc wcsk_grp0]
           AsyncSkip AsyncSkip (snd iss) (snd cmid) (vreg pend) (vreg pend)
           (snd cepi) AsyncSkip AsyncSkip)
  else
    ctile <- region (
      st_oc <- (if Nat.eqb noc 1 then ret (ctiv, wsk_c0 iv)
                else
                  i2st <- imm "arith.divui" ctiv noc ;;
                  i2oc <- imm "arith.remui" ctiv noc ;;
                  i2oc_off <- imm "arith.muli" i2oc oc ;;
                  ret (i2st, i2oc_off)) ;;
      let '(i2st, i2oc_off) := st_oc in
      i2t2 <- imm "arith.muli" i2st 2 ;;
      i2t <- ib "arith.addi" i2t2 (wskc_j cv) ;;
      i2tvalid <- cmp ULt idx i2t (wsk_btiles iv) ;;
      i2pb0 <- imm "arith.muli" i2t 128 ;;
      i2pb1 <- imm "arith.addi" i2pb0 64 ;;
      acc0 <- fresh ;;
      emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) oc wcsk_grp0)) ;;;
      acc1 <- fresh ;;
      emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc1) oc wcsk_grp1)) ;;;
      ret (i2oc_off, i2tvalid, i2pb0, i2pb1, acc0, acc1)) ;;
    let '(i2oc_off, i2tvalid, i2pb0, i2pb1, acc0, acc1) := fst ctile in
    acc0_arg <- fresh ;; acc0_out <- fresh ;;
    acc1_arg <- fresh ;; acc1_out <- fresh ;;
    iss <- region (gen_wcsk_iss256 c iv cv acc0_arg acc1_arg) ;;
    let '(acc0_next, acc1_next) := fst iss in
    cmid <- region (cmp Ne idx ck (wsk_c0 iv)) ;;
    let pend := fst cmid in
    cepi <- region (
      bd <- region (
        vs0 <- gen_wcc_acc_read oc wcsk_grp0 acc0_out ;;
        gen_wcsk_half_stores c iv cv i2pb0 i2oc_off vs0 ;;;
        vs1 <- gen_wcc_acc_read oc wcsk_grp1 acc1_out ;;
        gen_wcsk_half_stores c iv cv i2pb1 i2oc_off vs1) ;;
      emit (AsyncBranchIf (vreg i2tvalid) (snd bd) None)) ;;
    ret (mk_pckernel
           (snd ini)
           "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string
           "%pc_is_cons"%string "%pc_prod_lead"%string
           0 0
           (vreg ctiv) (vreg ptiv)
           (vreg (wsk_bid iv)) (vreg (wsk_tottiles iv)) (vreg (wsk_grid iv))
           "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
           (vreg pk) (vreg ck)
           (vreg (wsk_chunks iv)) (vreg (wsk_ticks iv))
           "%pc_prod_par"%string "%pc_cons_par"%string
           "%pc_prev_tok"%string "%pc_last_tok"%string
           "%pc_tx_bytes"%string (wcsk_tx_bytes c)
           (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip
           (snd cpre) (snd ctile)
           [LaWgAcc (vreg acc0_arg) (vreg acc0) (vreg acc0_next) (vreg acc0_out) oc wcsk_grp0;
            LaWgAcc (vreg acc1_arg) (vreg acc1) (vreg acc1_next) (vreg acc1_out) oc wcsk_grp1]
           AsyncSkip AsyncSkip (snd iss) (snd cmid) (vreg pend) (vreg pend)
           (snd cepi) AsyncSkip AsyncSkip).

Definition wcsk_kernel (c : wcsk_cfg) : pckernel :=
  fst (gen_wcsk_kernel c (mk_gst (S wcsk_grp1) [])).

(** ** Gate, soundness theorem, and printed body *)

Definition wcsk_prog (c : wcsk_cfg) (k : pckernel) : async_mlir_stmt :=
  pck_prog (wcsk_n_cons c) (wcsk_ns c) false true k.

Definition wcsk_uc (c : wcsk_cfg) (k : pckernel) : list string :=
  stmt_branch_conds (wcsk_prog c k).

Definition wcsk_gate (c : wcsk_cfg) (k : pckernel) : bool :=
  pck_gate (wcsk_rs_spec c) (wcsk_n_cons c) (wcsk_prod_threads c) (wcsk_ns c) false true
    wcsk_ob (wcsk_groups c) (wcsk_uc c k) (wcsk_sig c) (wcsk_plan c) k.

Definition wcsk_rp (c : wcsk_cfg) : pc_ring_params :=
  pck_rp (wcsk_rs_spec c) (wcsk_n_cons c) (wcsk_prod_threads c) (wcsk_ns c) false true
    wcsk_ob (wcsk_groups c).

Definition wcsk_trace (c : wcsk_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckernel)
    : role_progs :=
  pck_trace (wcsk_rs_spec c) (wcsk_n_cons c) (wcsk_prod_threads c) (wcsk_ns c) false true
    wcsk_ob (wcsk_groups c) bo tc T C k.

Theorem wcsk_gate_sound : forall c k,
  wcsk_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C k).
Proof.
  intros c k H bo tc T C HC.
  exact (pck_gate_sound (wcsk_rs_spec c) (wcsk_n_cons c) (wcsk_prod_threads c) (wcsk_ns c) false true
           wcsk_ob (wcsk_groups c) (wcsk_uc c k) (wcsk_sig c) (wcsk_plan c) k H bo tc T C HC).
Qed.

Definition wcsk_chunk_loop_attr (c : wcsk_cfg) (k : pckernel) (iv : string) : string :=
  if String.eqb iv (pck_ck k) || String.eqb iv (pck_pk k) then
    " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
  else ""%string.

Definition wcsk_ring_i32_ok (c : wcsk_cfg) : bool :=
  let R := wcsk_ns c in
  negb (Nat.eqb (Nat.land R (R - 1)) 0) && Nat.leb R 64 &&
  ((wcsk_slab_words c <? 1073741824)%Z && (wcsk_nst_s c <=? 2048))%bool.

Definition wcsk_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wcsk_cfg) (ind : string) (k : pckernel) : string :=
  let nc := wcsk_n_cons c in
  let pt := wcsk_prod_threads c in
  let ns := wcsk_ns c in
  if wcsk_ring_i32_ok c then
    let rs := wcsk_rs_spec c in
    let prog := pck_print_prog nc ns false true k in
    let vp := ext_validator_prog (pck_prog nc ns false true k) in
    let h := ext_kernel_hook rp rt rs in
    let hk := mk_async_print_hook (aph_slot h) (aph_slot_cl h) (aph_mbar h)
                (wcc_op_pre32 rs k)
                (fun ind' k' body => match async_inner_counter body with
                                     | Some _ => ""%string
                                     | None => wcc_print_ref_defs32 rs ind' (Some k') body
                                     end)
                (aph_prim h) (aph_ty h) (aph_elem_gep h) in
    (ext_preamble rs (pck_threads nc pt) (wcsk_plan c) ind vp prog ++
     print_async_mlir_stmt_with_la (wcsk_chunk_loop_attr c k) hk None ind prog)%string
  else
    pck_print_body_la (wcsk_rs_spec c) nc pt ns false true
      (wcsk_chunk_loop_attr c k) rp rt (wcsk_plan c) ind k.
