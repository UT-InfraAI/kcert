(** * The Unified Wide Two-Ring [wgmma] Composite (KCert #1706 Wave 3 Slice 4)

    Unified two-ring producer/consumer [trkernel] generator
    ([analyses/staged/AsyncWgmmaTwoRingKernel.v]) covering ALL 7 modes of
    [emit/WgmmaWideGemmPrinter.v] AND [core/WgmmaWidePointwiseFusion.v]:
    - 1-CTA single-TF32: [wide] (mode 1, 256), [wide-pair] (mode 2, 256),
      [wide-n128] (mode 6, 128), [wide-n128-store] (mode 4, 128 + TMA bulk store),
      NN and TN, plus [wide_pointwise] ([wcr_epilogue]);
    - 1-CTA split-TF32: [wide-split] (mode 0, [split = true], 192, [SR = 4, OP = 3],
      3-WGMMA per 8-K step + 8-chunk accumulator promotion), NN and TN;
    - 2-CTA cluster single-TF32: [wide-n128-multicast] (mode 3, 128, symmetric split-B
      multicast [wgm_box_depth = 64]) and [wide-n128-multicast-store] (mode 5, + TMA bulk store).

    Consumer 0 writes [opA0] (buf 3) and the lower half [opB0] of [opB] (buf 5);
    Consumer 1 writes [opA1] (buf 4) and the upper half [opB1] of [opB] (buf 5),
    with coalesced 16-byte [LDS.128]/[STS.128] on the [sh = 0] fast path and exact
    source-chain fallback when any guard fails or (in cluster mode) when [kact <> P].

    Gate theorems [wwc_gate_sound_one_cta] and [wwc_gate_sound_cluster] prove
    [bridge_safe /\ thread_phased] (1-CTA) and
    [cluster_wf /\ cluster_safe /\ cluster_phased_mc /\ phase-soundness] (2-CTA cluster)
    via [AsyncWgmmaTwoRingKernel]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  FloatingHardware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep
  Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge
  PtxClusterSched PtxClusterWf PtxClusterPhases.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncGenMonad ClusterLower ClusterPhaseSoundMc
  TwoRingDef AsyncWgmmaPhasedExt AsyncWgmmaTwoRingKernel
  WgmmaRnaDirectComposite WgmmaClusterRneComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Configuration *)

Record wwc : Type := mk_wwc {
  wwc_split     : bool;
  wwc_narrow    : bool;
  wwc_bt        : bool;
  wwc_clustered : bool;
  wwc_store     : bool;
  wwc_pairs     : bool;
  wwc_pair_choice : bool;
  wwc_a         : nat;
  wwc_b         : nat;
  wwc_c         : nat;
  wwc_rows      : nat;
  wwc_kact      : nat;
  wwc_fresh0    : nat;
  wwc_m         : nat;
  wwc_n         : nat;
  wwc_p         : nat;
  wwc_q         : nat;
  wwc_grid      : nat;
  wwc_aty       : normalized_type;
  wwc_bty       : normalized_type;
  wwc_cty       : normalized_type;
  wwc_atext     : string;
  wwc_btext     : string;
  wwc_ctext     : string;
  wwc_reads     : list (nat * normalized_type * string);
  wwc_epi       : option wcr_epilogue
}.

Definition wwc_bn (c : wwc) : nat :=
  if wwc_split c then 192 else if wwc_narrow c then 128 else 256.
Definition wwc_ch (c : wwc) : nat := if wwc_split c then 16 else 32.
Definition wwc_chw (c : wwc) : nat := wwc_ch c + 4.
Definition wwc_SR (c : wwc) : nat := if wwc_split c then 4 else 2.
Definition wwc_OP (c : wwc) : nat := if wwc_split c then 3 else 2.
Definition wwc_prod_regs (c : wwc) : nat := if wwc_split c then 24 else 40.
Definition wwc_cons_regs (c : wwc) : nat := if wwc_split c then 240 else 232.

Definition wwc_raw_a_bytes (c : wwc) : nat := 4 * wwc_chw c * 128.
Definition wwc_raw_b_bytes (c : wwc) : nat :=
  if wwc_clustered c then 16384
  else 4 * (if wwc_bt c then wwc_chw c else wwc_ch c) * wwc_bn c.
Definition wwc_tx_bytes (c : wwc) : nat := wwc_raw_a_bytes c + wwc_raw_b_bytes c.
Definition wwc_op_b_bytes (c : wwc) : nat := 128 * wwc_bn c.
Definition wwc_bulk_bytes (c : wwc) : nat := 4 * 64 * wwc_bn c.

Definition wwc_tma (c : wwc) : nat := wwc_fresh0 c.
Definition wwc_tmb (c : wwc) : nat := S (wwc_fresh0 c).
Definition wwc_tmo (c : wwc) : nat := S (S (wwc_fresh0 c)).
Definition wwc_group (c : wwc) : nat := (if wwc_store c then 3 else 2) + wwc_fresh0 c.

Definition wwc_rs_spec (c : wwc) : ring_spec :=
  let SR := wwc_SR c in
  let OP := wwc_OP c in
  mk_ring_spec
    [0; 1; 2]
    SR
    (fun b => match b with
              | 0 | 1 | 2 => SR
              | 3 | 4 | 5 | 6 => OP
              | 7 | 8 | 9 | 10 => 2
              | _ => 1
              end)
    (fun b => match b with
              | 0 => 0
              | 1 => SR
              | 2 => 2 * SR
              | 3 => 3 * SR
              | 4 => 3 * SR + OP
              | 5 => 3 * SR + 2 * OP
              | 6 => 3 * SR + 3 * OP
              | 7 => 3 * SR + 4 * OP
              | 8 => 3 * SR + 4 * OP + 2
              | 9 => 3 * SR + 4 * OP + 4
              | 10 => 3 * SR + 4 * OP + 6
              | 11 => 3 * SR + 4 * OP + 8
              | _ => 3 * SR + 4 * OP + 9
              end)
    SR
    true
    (fun m => Nat.leb SR m)
    (fun _ => if wwc_clustered c then 3 else 2).

Definition wwc_plan (c : wwc) : smem_plan :=
  let SR := wwc_SR c in
  let OP := wwc_OP c in
  let opa_off := 0 in
  let opb_off := OP * 16384 in
  let rawa_off := opb_off + OP * wwc_op_b_bytes c in
  let rawb_off := rawa_off + SR * wwc_raw_a_bytes c in
  let bulk_off := rawb_off + SR * wwc_raw_b_bytes c in
  let bulk_sz := wwc_bulk_bytes c in
  let bulk_rgs :=
    if wwc_store c then
      [mk_smem_region 11 bulk_off bulk_sz;
       mk_smem_region 12 (bulk_off + bulk_sz) bulk_sz]
    else [] in
  let vote_off := bulk_off + (if wwc_store c then 2 * bulk_sz else 0) in
  let vote_rgs :=
    [mk_smem_region 7 vote_off 16;
     mk_smem_region 8 (vote_off + 32) 16;
     mk_smem_region 9 (vote_off + 64) 16;
     mk_smem_region 10 (vote_off + 96) 16] in
  let mbar_off := vote_off + 128 in
  mk_smem_plan
    ([mk_smem_region 3 opa_off 16384;
      mk_smem_region 5 opb_off (wwc_op_b_bytes c);
      mk_smem_region 0 rawa_off (wwc_raw_a_bytes c);
      mk_smem_region 1 rawb_off (wwc_raw_b_bytes c)] ++ bulk_rgs ++ vote_rgs)
    mbar_off
    (mbar_off + 24 * SR + 1024).

Definition wwc_sig (c : wwc) : list (string * string) :=
  [(vreg (wwc_a c), wwc_atext c); (vreg (wwc_b c), wwc_btext c); (vreg (wwc_c c), wwc_ctext c);
   (vreg (wwc_rows c), "index"%string); (vreg (wwc_kact c), "index"%string)] ++
  map (fun rd => (vreg (fst (fst rd)), snd rd)) (wwc_reads c) ++
  [(vreg (wwc_tma c), "memref<32xi32>"%string);
   (vreg (wwc_tmb c), "memref<32xi32>"%string)] ++
  (if wwc_store c then [(vreg (wwc_tmo c), "memref<32xi32>"%string)] else []).

(** ** Helpers *)

Definition wwc_tag : M string := n <- fresh ;; ret ("%trw" ++ nvvm_nat n)%string.

Fixpoint wwc_mfold {A B : Type} (f : A -> B -> M (nat * B)) (l : list A) (b : B) : M (list nat * B) :=
  match l with
  | [] => ret ([], b)
  | x :: r =>
      p <- f x b ;;
      q <- wwc_mfold f r (snd p) ;;
      ret (fst p :: fst q, snd q)
  end.

Fixpoint wwc_mfold2 {A B : Type} (f : A -> B -> M (nat * nat * B)) (l : list A) (b : B)
    : M (list (nat * nat) * B) :=
  match l with
  | [] => ret ([], b)
  | x :: r =>
      p <- f x b ;;
      q <- wwc_mfold2 f r (snd p) ;;
      ret (fst p :: fst q, snd q)
  end.

(** ** Initialization (shared across all 3 warpgroups) *)

Record wwc_init : Type := mk_wwc_init {
  wwi_tid : nat; wwi_bid : nat;
  wwi_rank : nat; wwi_other : nat; wwi_ridx : nat; wwi_rank64 : nat;
  wwi_c0 : nat; wwi_c1 : nat; wwi_c8 : nat; wwi_sr : nat;
  wwi_zero32 : nat; wwi_one32 : nat; wwi_zero64 : nat;
  wwi_mask : nat; wwi_warp_mask : nat; wwi_warp_lead : nat;
  wwi_true : nat; wwi_false : nat; wwi_fz : nat; wwi_fone : nat;
  wwi_whalf : nat; wwi_wkeep : nat; wwi_wlimf : nat; wwi_wlow : nat;
  wwi_wmag : nat; wwi_winf : nat; wwi_wnan : nat; wwi_wlim : nat; wwi_wnorm : nat;
  wwi_pad : nat; wwi_sh : nat; wwi_shz : nat;
  wwi_nch : nat; wwi_btiles : nat; wwi_mt : nat; wwi_mt_full : nat;
  wwi_total : nat; wwi_mc_full_k : nat; wwi_ticks : nat
}.

Definition gen_wwc_init (c : wwc) : M wwc_init :=
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  c0 <- kidx 0 ;; c1 <- kidx 1 ;; c8 <- kidx 8 ;; sr <- kidx (wwc_SR c) ;;
  zero32 <- kconst i32t 0 ;; one32 <- kconst i32t 1 ;; zero64 <- kconst i64t 0 ;;
  mask <- kconst i16t 3 ;; warp_mask <- kconst i32t (-1) ;;
  lane_i <- imm "arith.remui" tid 32 ;;
  warp_lead <- cmpimm Eq lane_i 0 ;;
  rank_v <- (if wwc_clustered c then
               rk <- fresh ;; emit (AsyncNvvm (NvvmClusterCtaRankReg rk)) ;;;
               ot <- bin "arith.xori" i32t rk one32 ;;
               ri <- op1 "arith.index_cast" idx [(rk, i32t)] [] ;;
               r64 <- op1 "arith.extui" i64t [(rk, i32t)] [] ;;
               ret (rk, ot, ri, r64)
             else ret (zero32, zero32, c0, zero64)) ;;
  let '(rank, other, ridx, rank64) := rank_v in
  btrue <- kconst i1t 1 ;;
  bfalse <- kconst i1t 0 ;;
  fz <- kf32z ;;
  fone <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral 1065353216%Z f32t))] ;;
  whalf <- kconst i32t 4096%Z ;;
  wkeep <- kconst i32t (-8192)%Z ;;
  wlimf <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral tc_limit f32t))] ;;
  wlow <- kconst i32t 16760832%Z ;;
  wmag <- kconst i32t 2147483647%Z ;;
  winf <- kconst i32t 2139095040%Z ;;
  wnan <- kconst i32t 2143289344%Z ;;
  wlim <- kconst i32t tc_limit ;;
  wnorm <- kconst i32t 8388608%Z ;;
  (* Geometry: D = 32 * max(1, ceil(kact / 32)), pad = D - kact, nch = D / CH, sh = (4 - pad mod 4) mod 4 *)
  kp <- imm "arith.addi" (wwc_kact c) 31 ;;
  nck0 <- imm "arith.divui" kp 32 ;;
  nck <- ib "arith.maxui" nck0 c1 ;;
  depth <- imm "arith.muli" nck 32 ;;
  pad <- ib "arith.subi" depth (wwc_kact c) ;;
  nch <- imm "arith.divui" depth (wwc_ch c) ;;
  pm4 <- imm "arith.remui" pad 4 ;;
  c4 <- kidx 4 ;;
  pm4n <- ib "arith.subi" c4 pm4 ;;
  sh <- imm "arith.remui" pm4n 4 ;;
  shz <- cmp Eq idx sh c0 ;;
  (* Tile count for this block *)
  let tnc := (wwc_n c + wwc_bn c - 1) / wwc_bn c in
  rows1 <- imm "arith.addi" (wwc_rows c) (if wwc_clustered c then 255 else 127) ;;
  pairs <- (if wwc_clustered c then
              cr <- imm "arith.divui" rows1 256 ;;
              imm "arith.muli" cr 2
            else imm "arith.divui" rows1 128) ;;
  btiles <- imm "arith.muli" pairs tnc ;;
  inb <- cmp ULt idx bid btiles ;;
  bidc <- AsyncGenMonad.sel idx inb bid btiles ;;
  brem <- ib "arith.subi" btiles bidc ;;
  brem1 <- imm "arith.addi" brem (wwc_grid c - 1) ;;
  mt_full <- imm "arith.divui" brem1 (wwc_grid c) ;;
  (* In cluster mode, if kact <> P run 0 TMA tiles and execute scalar fallback in cons_post. *)
  mc_full_k <- (if wwc_clustered c then cmpimm Eq (wwc_kact c) (wwc_p c) else ret btrue) ;;
  mt <- (if wwc_clustered c then AsyncGenMonad.sel idx mc_full_k mt_full c0 else ret mt_full) ;;
  total <- ib "arith.muli" mt nch ;;
  ticks <- kconst i32t 10000000%Z ;;
  ret (mk_wwc_init tid bid rank other ridx rank64 c0 c1 c8 sr zero32 one32 zero64
         mask warp_mask warp_lead btrue bfalse fz fone whalf wkeep wlimf wlow wmag winf wnan wlim wnorm
         pad sh shz nch btiles mt mt_full total mc_full_k ticks).

(** ** Tile coordinates (block tile [bt = bid + tt * grid] -> [(row_tile, col_tile)]) *)

Definition gen_wwc_tile_coords (c : wwc) (iv : wwc_init) (tt : nat) : M (nat * nat) :=
  let tnc := (wwc_n c + wwc_bn c - 1) / wwc_bn c in
  ttg <- imm "arith.muli" tt (wwc_grid c) ;;
  bt <- ib "arith.addi" (wwi_bid iv) ttg ;;
  if wwc_clustered c then
    grp <- imm "arith.divui" bt 2 ;;
    pr <- imm "arith.divui" grp tnc ;;
    ctl <- imm "arith.remui" grp tnc ;;
    ev <- imm "arith.muli" pr 2 ;;
    rp <- ib "arith.addi" ev (wwi_ridx iv) ;;
    ret (rp, ctl)
  else
    rp <- imm "arith.divui" bt tnc ;;
    ctl <- imm "arith.remui" bt tnc ;;
    ret (rp, ctl).

(** ** Producer setup, tile coords, chunk TMAs *)

Record wwc_prod_v : Type := mk_wwc_prod_v {
  wwpv_tmap : nat; wwpv_tmbp : nat;
  wwpv_padi : nat; wwpv_shi : nat;
  wwpv_mbhalf : nat; wwpv_mboff : nat
}.

Definition gen_wwc_prod_pre (c : wwc) (iv : wwc_init) : M wwc_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wwc_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wwc_tmb c))) ;;;
  padi <- icast (wwi_pad iv) i32t ;;
  shi <- icast (wwi_sh iv) i32t ;;
  c64 <- kconst i32t 64%Z ;;
  mbhalf <- bin "arith.muli" i32t (wwi_rank iv) c64 ;;
  c8192 <- kconst i64t 8192%Z ;;
  mboff <- bin "arith.muli" i64t (wwi_rank64 iv) c8192 ;;
  ret (mk_wwc_prod_v tmap tmbp padi shi mbhalf mboff).

(** ** Rounding word helpers *)

Definition gen_wwc_vword (iv : wwc_init) (x gin : nat) : M (nat * nat) :=
  t <- bin "arith.addi" i32t x (wwi_whalf iv) ;;
  k <- bin "arith.andi" i32t t (wwi_wkeep iv) ;;
  mg <- bin "arith.andi" i32t x (wwi_wmag iv) ;;
  ou <- cmp ULt i32t mg (wwi_wlim iv) ;;
  s <- bin "arith.shli" i32t x (wwi_one32 iv) ;;
  y <- bin "arith.addi" i32t s (wwi_wkeep iv) ;;
  ol <- cmp UGe i32t y (wwi_wlow iv) ;;
  g0 <- bin "arith.andi" i1t gin ou ;;
  g <- bin "arith.andi" i1t g0 ol ;;
  ret (k, g).

Definition gen_wwc_split_one (iv : wwc_init) (x gin : nat) : M (nat * nat) :=
  mg <- bin "arith.andi" i32t x (wwi_wmag iv) ;;
  n <- cmp UGt i32t mg (wwi_winf iv) ;;
  a <- bin "arith.addi" i32t x (wwi_whalf iv) ;;
  k <- bin "arith.andi" i32t a (wwi_wkeep iv) ;;
  r <- AsyncGenMonad.sel i32t n (wwi_wnan iv) k ;;
  sm <- cmp ULt i32t mg (wwi_wlim iv) ;;
  rm <- bin "arith.andi" i32t r (wwi_wmag iv) ;;
  nz <- cmp Ne i32t rm (wwi_zero32 iv) ;;
  lo <- cmp ULt i32t rm (wwi_wnorm iv) ;;
  sb <- bin "arith.andi" i1t nz lo ;;
  ns <- bin "arith.xori" i1t sb (wwi_true iv) ;;
  ok <- bin "arith.andi" i1t sm ns ;;
  gg <- bin "arith.andi" i1t gin ok ;;
  ret (r, gg).

Definition gen_wwc_split_pair (iv : wwc_init) (x gin : nat) : M (nat * nat * nat) :=
  hi <- gen_wwc_split_one iv x gin ;;
  wf <- op1 "arith.bitcast" f32t [(x, i32t)] [] ;;
  hf <- op1 "arith.bitcast" f32t [(fst hi, i32t)] [] ;;
  df <- bin "arith.subf" f32t wf hf ;;
  db <- op1 "arith.bitcast" i32t [(df, f32t)] [] ;;
  lo <- gen_wwc_split_one iv db (snd hi) ;;
  ret (fst hi, fst lo, snd lo).

(** Swizzled word offset within a 64-row (8x8) SW128 block: [32 * rm + (kk XOR (4 * rm))]. *)
Definition gen_wwc_swz (rm kk : nat) : M nat :=
  r32 <- imm "arith.muli" rm 32 ;;
  r4 <- imm "arith.muli" rm 4 ;;
  z <- ib "arith.xori" kk r4 ;;
  ib "arith.addi" r32 z.

(** ** Consumer identities & rounding passes *)

Record wwc_cons_v : Type := mk_wwc_cons_v {
  wwcv_j : nat; wwcv_lt : nat; wwcv_w16g : nat; wwcv_q2 : nat; wwcv_j64 : nat;
  wwcv_j_opA_64 : nat; wwcv_j96 : nat;
  wwcv_tmop : nat; wwcv_store_base64 : nat; wwcv_c_al16 : nat;
  (* A vectorised + scalar byte offsets (already shifted by consumer j) *)
  wwcv_va_src_64 : nat; wwcv_va_dst_64 : nat;
  wwcv_sa_src_64 : nat;
  wwcv_sa_ew_64 : nat; wwcv_sa_ow_64 : nat; wwcv_sa_hi_64 : nat; wwcv_sa_lo_64 : nat;
  (* B vectorised + scalar byte offsets (already shifted by consumer j) *)
  wwcv_vb_src_64 : nat; wwcv_vb_dst_64 : nat;
  wwcv_sb_src_64 : nat;
  wwcv_sb_ew_64 : nat; wwcv_sb_ow_64 : nat;
  (* NN row-major B offsets *)
  wwcv_nb_col : nat; wwcv_nb_row_64 : nat; wwcv_nb_x4 : nat;
  (* Split B offsets *)
  wwcv_sp_kq : nat; wwcv_sp_m0 : nat; wwcv_sp_b_64 : nat; wwcv_sp_x4 : nat;
  wwcv_lits : list (nat * nat)
}.

Definition gen_wwc_cons_pre (c : wwc) (iv : wwc_init) : M wwc_cons_v :=
  let tid := wwi_tid iv in
  let W := wwc_chw c in
  let CH := wwc_ch c in
  let BN := wwc_bn c in
  let hb := BN / 2 in
  j <- imm "arith.divui" tid 128 ;;
  lt <- imm "arith.remui" tid 128 ;;
  lane <- imm "arith.remui" lt 32 ;;
  warp <- imm "arith.divui" lt 32 ;;
  g4 <- imm "arith.divui" lane 4 ;;
  q <- imm "arith.remui" lane 4 ;;
  w16 <- imm "arith.muli" warp 16 ;;
  w16g <- ib "arith.addi" w16 g4 ;;
  q2 <- imm "arith.muli" q 2 ;;
  j64 <- imm "arith.muli" j 64 ;;
  j96 <- imm "arith.muli" j 96 ;;
  j_opA_w <- imm "arith.muli" j 2048 ;;
  j_opA_b <- imm "arith.muli" j 8192 ;;
  j_opA_64 <- icast j_opA_b i64t ;;
  j_rawA_w <- imm "arith.muli" j (64 * W) ;;
  j_opB_w <- imm "arith.muli" j (32 * hb) ;;
  j_hb <- imm "arith.muli" j hb ;;
  tmop <- (if wwc_store c then
             p <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr p (wwc_tmo c))) ;;; ret p
           else ret (wwi_zero64 iv)) ;;
  c_al16 <- (if wwc_pair_choice c && negb (wwc_pairs c) then
               al <- fresh ;; tg <- wwc_tag ;;
               emit (AsyncNvvm (NvvmGlobalAligned16 tg al (wwc_c c) (wwc_cty c) (wwc_ctext c))) ;;;
               ret al
             else ret (wwi_true iv)) ;;
  srn <- imm "arith.muli" w16g BN ;;
  sbw <- ib "arith.addi" srn q2 ;;
  sbb <- imm "arith.muli" sbw 4 ;;
  store_base64 <- icast sbb i64t ;;
  (* A vectorised: vc = lt mod 8, vr = lt / 8 (0..15), vrm = vr mod 8, vr8 = vr / 8 *)
  vc <- imm "arith.remui" lt 8 ;;
  vr <- imm "arith.divui" lt 8 ;;
  vrm <- imm "arith.remui" vr 8 ;;
  vr8 <- imm "arith.divui" vr 8 ;;
  vrW <- imm "arith.muli" vr W ;;
  vc4 <- imm "arith.muli" vc 4 ;;
  vas0_w <- ib "arith.addi" vrW vc4 ;;
  vas_w <- ib "arith.addi" vas0_w j_rawA_w ;;
  vas_b <- imm "arith.muli" vas_w 4 ;;
  va_src_64 <- icast vas_b i64t ;;
  vcx <- ib "arith.xori" vc vrm ;;
  vcx4 <- imm "arith.muli" vcx 4 ;;
  vr256 <- imm "arith.muli" vr8 256 ;;
  vrm32 <- imm "arith.muli" vrm 32 ;;
  vad0 <- ib "arith.addi" vr256 vrm32 ;;
  vad0_w <- ib "arith.addi" vad0 vcx4 ;;
  vad_w <- ib "arith.addi" vad0_w j_opA_w ;;
  vad_b <- imm "arith.muli" vad_w 4 ;;
  va_dst_64 <- icast vad_b i64t ;;
  (* A scalar: aq = lt / CH, ap = lt mod CH; row = 64*j + aq + (128/CH)*i *)
  aq <- imm "arith.divui" lt CH ;;
  ap <- imm "arith.remui" lt CH ;;
  aqW <- imm "arith.muli" aq W ;;
  aj0 <- ib "arith.addi" aqW ap ;;
  sa0_w <- ib "arith.addi" aj0 (wwi_sh iv) ;;
  sa_w <- ib "arith.addi" sa0_w j_rawA_w ;;
  sa_b <- imm "arith.muli" sa_w 4 ;;
  sa_src_64 <- icast sa_b i64t ;;
  sa_ew0 <- gen_wwc_swz aq ap ;;
  sa_ew_w <- ib "arith.addi" sa_ew0 j_opA_w ;;
  sa_ew_b <- imm "arith.muli" sa_ew_w 4 ;;
  sa_ew_64 <- icast sa_ew_b i64t ;;
  aq4 <- imm "arith.addi" aq 4 ;;
  sa_ow0 <- gen_wwc_swz aq4 ap ;;
  sa_ow_w <- ib "arith.addi" sa_ow0 j_opA_w ;;
  sa_ow_b <- imm "arith.muli" sa_ow_w 4 ;;
  sa_ow_64 <- icast sa_ow_b i64t ;;
  (* Split A hi/lo swizzle (CH = 16: ap in 0..15, aq in 0..7) *)
  aph <- imm "arith.divui" ap 8 ;; apl <- imm "arith.remui" ap 8 ;;
  aph16 <- imm "arith.muli" aph 16 ;;
  aphi <- ib "arith.addi" aph16 apl ;; aplo <- imm "arith.addi" aphi 8 ;;
  sahi0 <- gen_wwc_swz aq aphi ;; salo0 <- gen_wwc_swz aq aplo ;;
  sahi_w <- ib "arith.addi" sahi0 j_opA_w ;; salo_w <- ib "arith.addi" salo0 j_opA_w ;;
  sahi_b <- imm "arith.muli" sahi_w 4 ;; salo_b <- imm "arith.muli" salo_w 4 ;;
  sa_hi_64 <- icast sahi_b i64t ;; sa_lo_64 <- icast salo_b i64t ;;
  (* B transposed vectorised (disjoint halves: j=0 owns rows 0..hb-1, j=1 owns rows hb..BN-1;
     For MC=true, rawB is ALREADY SW128 so vb_src = vad0_w + j*2048 = va_dst!) *)
  j_rawB_w <- imm "arith.muli" j (hb * W) ;;
  vb_src_w <- (if wwc_clustered c then ret vad_w else ib "arith.addi" vas0_w j_rawB_w) ;;
  vb_src_b <- imm "arith.muli" vb_src_w 4 ;;
  vb_src_64 <- icast vb_src_b i64t ;;
  vbd_w <- ib "arith.addi" vad0_w j_opB_w ;;
  vbd_b <- imm "arith.muli" vbd_w 4 ;;
  vb_dst_64 <- icast vbd_b i64t ;;
  (* B transposed scalar (j=0 owns rows 0..hb-1, j=1 owns rows hb..BN-1) *)
  sb_src_w <- ib "arith.addi" sa0_w j_rawB_w ;;
  sb_src_b <- imm "arith.muli" sb_src_w 4 ;;
  sb_src_64 <- icast sb_src_b i64t ;;
  sb_ew_w <- ib "arith.addi" sa_ew0 j_opB_w ;;
  sb_ew_b <- imm "arith.muli" sb_ew_w 4 ;;
  sb_ew_64 <- icast sb_ew_b i64t ;;
  sb_ow_w <- ib "arith.addi" sa_ow0 j_opB_w ;;
  sb_ow_b <- imm "arith.muli" sb_ow_w 4 ;;
  sb_ow_64 <- icast sb_ow_b i64t ;;
  (* NN row-major B (single: BN=256 -> j=0 owns cols 0..127, j=1 owns cols 128..255;
     BN=128 -> j=0 owns cols 0..63 [col=lt/2, khalf=lt mod 2], j=1 owns cols 64..127) *)
  nb_col0 <- (if Nat.eqb BN 128 then imm "arith.divui" lt 2 else ret lt) ;;
  nb_col <- ib "arith.addi" nb_col0 j_hb ;;
  nb_r8 <- imm "arith.divui" nb_col0 8 ;;
  nb_rm <- imm "arith.remui" nb_col0 8 ;;
  nb_r256 <- imm "arith.muli" nb_r8 256 ;;
  nb_r32 <- imm "arith.muli" nb_rm 32 ;;
  nb_row0_w <- ib "arith.addi" nb_r256 nb_r32 ;;
  nb_row_w <- ib "arith.addi" nb_row0_w j_opB_w ;;
  nb_row_b <- imm "arith.muli" nb_row_w 4 ;;
  nb_row_64 <- icast nb_row_b i64t ;;
  nb_x4 <- imm "arith.muli" nb_rm 4 ;;
  (* Split B (BN=192, CH=16: j=0 owns 0..95, j=1 owns 96..191; m0=lt mod 32, kq=lt/32) *)
  sp_m0 <- imm "arith.remui" lt 32 ;;
  sp_kq <- imm "arith.divui" lt 32 ;;
  sp_m8 <- imm "arith.divui" sp_m0 8 ;;
  sp_mm <- imm "arith.remui" sp_m0 8 ;;
  sp_256 <- imm "arith.muli" sp_m8 256 ;;
  sp_32 <- imm "arith.muli" sp_mm 32 ;;
  sp_b0_w <- ib "arith.addi" sp_256 sp_32 ;;
  j_spB_w <- imm "arith.muli" j 3072 ;; (* 96 * 32 = 3072 words *)
  sp_b_w <- ib "arith.addi" sp_b0_w j_spB_w ;;
  sp_b_b <- imm "arith.muli" sp_b_w 4 ;;
  sp_b_64 <- icast sp_b_b i64t ;;
  sp_x4 <- imm "arith.muli" sp_mm 4 ;;
  lits <- (match wwc_epi c with Some e => wcr_epi_lits e | None => ret [] end) ;;
  ret (mk_wwc_cons_v j lt w16g q2 j64 j_opA_64 j96 tmop store_base64 c_al16
         va_src_64 va_dst_64 sa_src_64 sa_ew_64 sa_ow_64 sa_hi_64 sa_lo_64
         vb_src_64 vb_dst_64 sb_src_64 sb_ew_64 sb_ow_64
         nb_col nb_row_64 nb_x4
         sp_kq sp_m0 sp_b_64 sp_x4 lits).

(** ** Unified rounding step builders *)

(** Vectorized A rounding (single TF32, [sh = 0]): 4 [LDS.128] + 4 [STS.128]. *)
Definition gen_wwc_vec_a (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (ga_in : nat)
    : M (nat * async_mlir_stmt * nvvm_op) :=
  let W := wwc_chw c in
  let raw_sz := wwc_raw_a_bytes c in
  let src64 := wwcv_va_src_64 cv in
  let dst64 := wwcv_va_dst_64 cv in
  pre2 <- region (
    lds <- mmap (fun i =>
      d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
      tg <- wwc_tag ;;
      let off := 4 * 16 * W * i in
      let ln := mk_cp_line (vreg src64) off (raw_sz - off) ""%string 16 None [] in
      emit (AsyncNvvm (NvvmSmemLoadVec4At tg d0 d1 d2 d3 (mk_smem_slot_ref 0 0) ln)) ;;;
      ret (i, (d0, d1, d2, d3))) (seq 0 4) ;;
    let fix go (xs : list (nat * (nat * nat * nat * nat))) (g0 : nat)
        : M (list ((nat * nat * nat * nat) * cp_line) * nat) :=
      match xs with
      | [] => ret ([], g0)
      | (i, (x0, x1, x2, x3)) :: rest =>
          r0 <- gen_wwc_vword iv x0 g0 ;;
          r1 <- gen_wwc_vword iv x1 (snd r0) ;;
          r2 <- gen_wwc_vword iv x2 (snd r1) ;;
          r3 <- gen_wwc_vword iv x3 (snd r2) ;;
          let doff := 4 * 512 * i in
          let dln := mk_cp_line (vreg dst64) doff (16384 - doff) ""%string 16 None [] in
          tl <- go rest (snd r3) ;;
          ret (((fst r0, fst r1, fst r2, fst r3), dln) :: fst tl, snd tl)
      end in
    go lds ga_in) ;;
  let '((ws, ga_out), pre_stmt) := pre2 in
  tg <- wwc_tag ;;
  let wr := match ws with
            | w0 :: wrest => NvvmSmemStoreVec4N tg (mk_smem_slot_ref 3 0) w0 wrest
            | [] => NvvmSmemStoreN tg (mk_smem_slot_ref 3 0) (wwi_zero32 iv, mk_cp_line (vreg dst64) 0 16384 ""%string 4 None []) []
            end in
  ret (ga_out, pre_stmt, wr).

(** Scalar A rounding (single [sh <> 0]: 16 words; split: 8 words -> 8 hi + 8 lo). *)
Definition gen_wwc_sc_a (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (ga_in : nat)
    : M (nat * async_mlir_stmt * nvvm_op) :=
  let W := wwc_chw c in
  let CH := wwc_ch c in
  let raw_sz := wwc_raw_a_bytes c in
  let src64 := wwcv_sa_src_64 cv in
  pre <- region (
    let fix go (xs : list nat) (g0 : nat) : M (list (nat * cp_line) * nat) :=
      match xs with
      | [] => ret ([], g0)
      | i :: rest =>
          x <- fresh ;; tg <- wwc_tag ;;
          let soff := 4 * (128 / CH) * W * i in
          let sln := mk_cp_line (vreg src64) soff (raw_sz - soff) ""%string 4 None [] in
          emit (AsyncNvvm (NvvmSmemLoadAt tg x (mk_smem_slot_ref 0 0) sln)) ;;;
          if wwc_split c then
            hl <- gen_wwc_split_pair iv x g0 ;;
            let '(hi, lo, g1) := hl in
            let doff := 4 * 256 * i in
            let lhi := mk_cp_line (vreg (wwcv_sa_hi_64 cv)) doff (16384 - doff) ""%string 4 None [] in
            let llo := mk_cp_line (vreg (wwcv_sa_lo_64 cv)) doff (16384 - doff) ""%string 4 None [] in
            tl <- go rest g1 ;;
            ret ((hi, lhi) :: (lo, llo) :: fst tl, snd tl)
          else
            rk <- gen_wwc_vword iv x g0 ;;
            let doff := 4 * 256 * (i / 2) in
            let dbase := if Nat.eqb (i mod 2) 0 then wwcv_sa_ew_64 cv else wwcv_sa_ow_64 cv in
            let dln := mk_cp_line (vreg dbase) doff (16384 - doff) ""%string 4 None [] in
            tl <- go rest (snd rk) ;;
            ret ((fst rk, dln) :: fst tl, snd tl)
      end in
    go (seq 0 (CH / 2)) ga_in) ;;
  let '((ws, ga_out), pre_stmt) := pre in
  tg <- wwc_tag ;;
  let wr := match ws with
            | w0 :: wrest => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 3 0) w0 wrest
            | [] => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 3 0) (wwi_zero32 iv, mk_cp_line (vreg (wwcv_sa_ew_64 cv)) 0 16384 ""%string 4 None []) []
            end in
  ret (ga_out, pre_stmt, wr).

(** Vectorized B rounding (single TF32, [sh = 0]):
    - Transposed B ([BT = true]): [BN/32] [LDS.128] + [BN/32] [STS.128] per consumer
      (4 vectors for [BN=128], 8 vectors for [BN=256]), disjoint lower/upper halves of [opB];
    - Row-major B ([BT = false]): 32 scalar loads (or 16 for [BN=128]) + [STS.128] per consumer. *)
Definition gen_wwc_vec_b (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (gb_in : nat)
    : M (nat * async_mlir_stmt * nvvm_op) :=
  let W := wwc_chw c in
  let BN := wwc_bn c in
  let raw_sz := wwc_raw_b_bytes c in
  let op_sz := wwc_op_b_bytes c in
  if wwc_bt c then
    let nvec := BN / 32 in
    let src64 := wwcv_vb_src_64 cv in
    let dst64 := wwcv_vb_dst_64 cv in
    pre <- region (
      lds <- mmap (fun i =>
        d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
        tg <- wwc_tag ;;
        let soff := 4 * (if wwc_clustered c then 512 * i else 16 * W * i) in
        let ln := mk_cp_line (vreg src64) soff (raw_sz - soff) ""%string 16 None [] in
        emit (AsyncNvvm (NvvmSmemLoadVec4At tg d0 d1 d2 d3 (mk_smem_slot_ref 1 0) ln)) ;;;
        ret (i, (d0, d1, d2, d3))) (seq 0 nvec) ;;
      let fix go (xs : list (nat * (nat * nat * nat * nat))) (g0 : nat)
          : M (list ((nat * nat * nat * nat) * cp_line) * nat) :=
        match xs with
        | [] => ret ([], g0)
        | (i, (x0, x1, x2, x3)) :: rest =>
            r0 <- gen_wwc_vword iv x0 g0 ;;
            r1 <- gen_wwc_vword iv x1 (snd r0) ;;
            r2 <- gen_wwc_vword iv x2 (snd r1) ;;
            r3 <- gen_wwc_vword iv x3 (snd r2) ;;
            let doff := 4 * 512 * i in
            let dln := mk_cp_line (vreg dst64) doff (op_sz - doff) ""%string 16 None [] in
            tl <- go rest (snd r3) ;;
            ret (((fst r0, fst r1, fst r2, fst r3), dln) :: fst tl, snd tl)
        end in
      go lds gb_in) ;;
    let '((ws, gb_out), pre_stmt) := pre in
    tg <- wwc_tag ;;
    let wr := match ws with
              | w0 :: wrest => NvvmSmemStoreVec4N tg (mk_smem_slot_ref 5 0) w0 wrest
              | [] => NvvmSmemStoreN tg (mk_smem_slot_ref 5 0) (wwi_zero32 iv, mk_cp_line (vreg dst64) 0 op_sz ""%string 4 None []) []
              end in
    ret (gb_out, pre_stmt, wr)
  else
    (* Row-major B ([BT = false], single TF32): BN=256 -> 32 words/thread (8 STS.128);
       BN=128 -> 16 words/thread (4 STS.128, khalf = lt mod 2 selects K=0..15 vs 16..31). *)
    let col := wwcv_nb_col cv in
    let rbase64 := wwcv_nb_row_64 cv in
    let ng := if Nat.eqb BN 128 then 4 else 8 in
    pre <- region (
      khalf <- (if Nat.eqb BN 128 then imm "arith.remui" (wwcv_lt cv) 2 else ret (wwi_c0 iv)) ;;
      koff <- imm "arith.muli" khalf 16 ;;
      koffB <- imm "arith.muli" koff BN ;;
      s0_w <- ib "arith.addi" col koffB ;;
      s0_b <- imm "arith.muli" s0_w 4 ;;
      s0_64 <- icast s0_b i64t ;;
      lds <- mmap (fun kk =>
        x <- fresh ;; tg <- wwc_tag ;;
        let soff := 4 * BN * kk in
        let sln := mk_cp_line (vreg s0_64) soff (raw_sz - soff) ""%string 4 None [] in
        emit (AsyncNvvm (NvvmSmemLoadAt tg x (mk_smem_slot_ref 1 0) sln)) ;;;
        ret x) (seq 0 (4 * ng)) ;;
      let fix go (gs : list nat) (g0 : nat) : M (list ((nat * nat * nat * nat) * cp_line) * nat) :=
        match gs with
        | [] => ret ([], g0)
        | g :: rest =>
            let x0 := nth (4 * g) lds 0 in let x1 := nth (4 * g + 1) lds 0 in
            let x2 := nth (4 * g + 2) lds 0 in let x3 := nth (4 * g + 3) lds 0 in
            r0 <- gen_wwc_vword iv x0 g0 ;;
            r1 <- gen_wwc_vword iv x1 (snd r0) ;;
            r2 <- gen_wwc_vword iv x2 (snd r1) ;;
            r3 <- gen_wwc_vword iv x3 (snd r2) ;;
            kg <- imm "arith.addi" koff (4 * g) ;;
            zx <- ib "arith.xori" kg (wwcv_nb_x4 cv) ;;
            zx_b <- imm "arith.muli" zx 4 ;;
            zx_64 <- icast zx_b i64t ;;
            doff64 <- bin "arith.addi" i64t rbase64 zx_64 ;;
            let dln := mk_cp_line (vreg doff64) 0 op_sz ""%string 16 None [] in
            tl <- go rest (snd r3) ;;
            ret (((fst r0, fst r1, fst r2, fst r3), dln) :: fst tl, snd tl)
        end in
      go (seq 0 ng) gb_in) ;;
    let '((ws, gb_out), pre_stmt) := pre in
    tg <- wwc_tag ;;
    let wr := match ws with
              | w0 :: wrest => NvvmSmemStoreVec4N tg (mk_smem_slot_ref 5 0) w0 wrest
              | [] => NvvmSmemStoreN tg (mk_smem_slot_ref 5 0) (wwi_zero32 iv, mk_cp_line (vreg rbase64) 0 op_sz ""%string 4 None []) []
              end in
    ret (gb_out, pre_stmt, wr).

(** Scalar B rounding (for [sh <> 0] single TF32, and for [split = true]). *)
Definition gen_wwc_sc_b (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (gb_in : nat)
    : M (nat * async_mlir_stmt * nvvm_op) :=
  let W := wwc_chw c in
  let CH := wwc_ch c in
  let BN := wwc_bn c in
  let hb := BN / 2 in
  let raw_sz := wwc_raw_b_bytes c in
  let op_sz := wwc_op_b_bytes c in
  if wwc_split c then
    (* Split B (BN=192, CH=16): j=0 owns 0..95, j=1 owns 96..191;
       12 words per thread: m in {0,1,2} (col_loc = m0 + 32*m), q in {0,1,2,3} (k = kq + 4*q). *)
    let bbase64 := wwcv_sp_b_64 cv in
    pre <- region (
      let items := flat_map (fun q => map (fun m => (q, m)) (seq 0 3)) (seq 0 4) in
      let fix go (xs : list (nat * nat)) (g0 : nat) : M (list (nat * cp_line) * nat) :=
        match xs with
        | [] => ret ([], g0)
        | (q, m) :: rest =>
            col_loc <- imm "arith.addi" (wwcv_sp_m0 cv) (32 * m) ;;
            col_gl <- ib "arith.addi" col_loc (wwcv_j96 cv) ;;
            k_pos <- imm "arith.addi" (wwcv_sp_kq cv) (4 * q) ;;
            src_w <- (if wwc_bt c then
                        rW <- imm "arith.muli" col_gl W ;;
                        rk <- ib "arith.addi" rW k_pos ;;
                        ib "arith.addi" rk (wwi_sh iv)
                      else
                        kN <- imm "arith.muli" k_pos BN ;;
                        ib "arith.addi" kN col_gl) ;;
            src_b <- imm "arith.muli" src_w 4 ;;
            src_64 <- icast src_b i64t ;;
            x <- fresh ;; tg <- wwc_tag ;;
            let sln := mk_cp_line (vreg src_64) 0 raw_sz ""%string 4 None [] in
            emit (AsyncNvvm (NvvmSmemLoadAt tg x (mk_smem_slot_ref 1 0) sln)) ;;;
            hl <- gen_wwc_split_pair iv x g0 ;;
            let '(hi, lo, g1) := hl in
            kh <- imm "arith.divui" k_pos 8 ;; kl <- imm "arith.remui" k_pos 8 ;;
            kh16 <- imm "arith.muli" kh 16 ;;
            hp <- ib "arith.addi" kh16 kl ;; lp <- imm "arith.addi" hp 8 ;;
            zh <- ib "arith.xori" hp (wwcv_sp_x4 cv) ;; zl <- ib "arith.xori" lp (wwcv_sp_x4 cv) ;;
            zh_b <- imm "arith.muli" zh 4 ;; zl_b <- imm "arith.muli" zl 4 ;;
            zh_64 <- icast zh_b i64t ;; zl_64 <- icast zl_b i64t ;;
            dh_64 <- bin "arith.addi" i64t bbase64 zh_64 ;;
            dl_64 <- bin "arith.addi" i64t bbase64 zl_64 ;;
            let moff := 4 * 1024 * m in
            let lhi := mk_cp_line (vreg dh_64) moff (op_sz - moff) ""%string 4 None [] in
            let llo := mk_cp_line (vreg dl_64) moff (op_sz - moff) ""%string 4 None [] in
            tl <- go rest g1 ;;
            ret ((hi, lhi) :: (lo, llo) :: fst tl, snd tl)
        end in
      go items gb_in) ;;
    let '((ws, gb_out), pre_stmt) := pre in
    tg <- wwc_tag ;;
    let wr := match ws with
              | w0 :: wrest => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 5 0) w0 wrest
              | [] => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 5 0) (wwi_zero32 iv, mk_cp_line (vreg bbase64) 0 op_sz ""%string 4 None []) []
              end in
    ret (gb_out, pre_stmt, wr)
  else if wwc_bt c then
    (* Single TF32, BT = true, sh <> 0: n = hb / 4 words per thread (16 for BN=128, 32 for BN=256) *)
    let nw := hb / 4 in
    let src64 := wwcv_sb_src_64 cv in
    pre <- region (
      let fix go (xs : list nat) (g0 : nat) : M (list (nat * cp_line) * nat) :=
        match xs with
        | [] => ret ([], g0)
        | i :: rest =>
            x <- fresh ;; tg <- wwc_tag ;;
            let soff := 4 * 4 * W * i in
            let sln := mk_cp_line (vreg src64) soff (raw_sz - soff) ""%string 4 None [] in
            emit (AsyncNvvm (NvvmSmemLoadAt tg x (mk_smem_slot_ref 1 0) sln)) ;;;
            rk <- gen_wwc_vword iv x g0 ;;
            let doff := 4 * 256 * (i / 2) in
            let dbase := if Nat.eqb (i mod 2) 0 then wwcv_sb_ew_64 cv else wwcv_sb_ow_64 cv in
            let dln := mk_cp_line (vreg dbase) doff (op_sz - doff) ""%string 4 None [] in
            tl <- go rest (snd rk) ;;
            ret ((fst rk, dln) :: fst tl, snd tl)
        end in
      go (seq 0 nw) gb_in) ;;
    let '((ws, gb_out), pre_stmt) := pre in
    tg <- wwc_tag ;;
    let wr := match ws with
              | w0 :: wrest => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 5 0) w0 wrest
              | [] => NvvmSmemStoreCondN tg (wwi_true iv) (mk_smem_slot_ref 5 0) (wwi_zero32 iv, mk_cp_line (vreg (wwcv_sb_ew_64 cv)) 0 op_sz ""%string 4 None []) []
              end in
    ret (gb_out, pre_stmt, wr)
  else
    (* Single TF32, BT = false: vectorised path already uses scalar loads + STS.128 and works for ANY sh! *)
    gen_wwc_vec_b c iv cv gb_in.

Definition gen_wwc_round_a (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (ga_in : nat)
    : M (nat * trk_round_step) :=
  if wwc_split c then
    r <- gen_wwc_sc_a c iv cv ga_in ;;
    let '(ga_out, pre, wr) := r in
    ret (ga_out, TkRoundDirect pre wr)
  else if wwc_clustered c then
    r <- gen_wwc_vec_a c iv cv ga_in ;;
    let '(ga_out, pre, wr) := r in
    ret (ga_out, TkRoundDirect pre wr)
  else
    rv <- gen_wwc_vec_a c iv cv ga_in ;;
    rs <- gen_wwc_sc_a c iv cv ga_in ;;
    let '(gv, vp, vw) := rv in
    let '(gs, sp, sw) := rs in
    gout <- fresh ;;
    ret (gout, TkRoundBranch (vreg (wwi_shz iv)) [mk_br_res gv gs gout i1t] vp vw sp sw).

Definition gen_wwc_round_b (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (gb_in : nat)
    : M (nat * trk_round_step) :=
  if wwc_split c || negb (wwc_bt c) then
    r <- gen_wwc_sc_b c iv cv gb_in ;;
    let '(gb_out, pre, wr) := r in
    ret (gb_out, TkRoundDirect pre wr)
  else if wwc_clustered c then
    r <- gen_wwc_vec_b c iv cv gb_in ;;
    let '(gb_out, pre, wr) := r in
    ret (gb_out, TkRoundDirect pre wr)
  else
    rv <- gen_wwc_vec_b c iv cv gb_in ;;
    rs <- gen_wwc_sc_b c iv cv gb_in ;;
    let '(gv, vp, vw) := rv in
    let '(gs, sp, sw) := rs in
    gout <- fresh ;;
    ret (gout, TkRoundBranch (vreg (wwi_shz iv)) [mk_br_res gv gs gout i1t] vp vw sp sw).

(** ** Unified consumer WGMMA issue *)

Definition gen_wwc_iss (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (acc_in : nat)
    : M (nat * async_mlir_stmt) :=
  let bn := wwc_bn c in
  let grp := wwc_group c in
  let sa := mk_smem_slot_ref 3 0 in
  let sb := mk_smem_slot_ref 5 0 in
  region (
    let mk_da (u : nat) : M nat :=
      d <- fresh ;;
      emit (AsyncNvvm (NvvmSmemDescSw128 d sa (wwcv_j_opA_64 cv) (wcr_slice_const u))) ;;;
      ret d in
    let mk_db (u : nat) : M nat :=
      d <- fresh ;;
      emit (AsyncNvvm (NvvmSmemDescSw128 d sb (wwi_zero64 iv) (wcr_slice_const u))) ;;;
      ret d in
    let mma (cur da db : nat) : M nat :=
      dst <- fresh ;;
      emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg dst) (vreg cur) grp)
                         da db sa sb 64 bn 8 1%Z 1%Z 1%Z)) ;;;
      ret dst in
    da0 <- mk_da 0 ;; db0 <- mk_db 0 ;;
    da1 <- mk_da 1 ;; db1 <- mk_db 1 ;;
    da2 <- mk_da 2 ;; db2 <- mk_db 2 ;;
    da3 <- mk_da 3 ;; db3 <- mk_db 3 ;;
    if wwc_split c then
      u0 <- mma acc_in da1 db0 ;;
      u1 <- mma u0 da0 db1 ;;
      u2 <- mma u1 da0 db0 ;;
      u3 <- mma u2 da3 db2 ;;
      u4 <- mma u3 da2 db3 ;;
      mma u4 da2 db2
    else
      u0 <- mma acc_in da0 db0 ;;
      u1 <- mma u0 da1 db1 ;;
      u2 <- mma u1 da2 db2 ;;
      mma u2 da3 db3).

(** ** Exact scalar fallback (used on vote failure and cluster partial-K fallback) *)

Definition gen_wwc_rna_full (iv : wwc_init) (x : nat) : M nat :=
  mg <- bin "arith.andi" i32t x (wwi_wmag iv) ;;
  n <- cmp UGt i32t mg (wwi_winf iv) ;;
  a <- bin "arith.addi" i32t x (wwi_whalf iv) ;;
  k <- bin "arith.andi" i32t a (wwi_wkeep iv) ;;
  r <- AsyncGenMonad.sel i32t n (wwi_wnan iv) k ;;
  op1 "arith.bitcast" f32t [(r, i32t)] [].

Definition gen_wwc_store_scalar (c : wwc) (val ix : nat) : M unit :=
  emit (AsyncPrim (mkp "memref.store" [(val, f32t); (wwc_c c, wwc_cty c); (ix, idx)] [] [])).

Definition gen_wwc_fallback_tile (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (row0 col0 : nat)
    : M unit :=
  let BN := wwc_bn c in
  fe_i <- fresh ;;
  c_cnt <- kidx (BN / 2) ;;
  body <- region (
    fe_base <- imm "arith.muli" fe_i 128 ;;
    fe <- ib "arith.addi" fe_base (wwcv_lt cv) ;;
    frr <- imm "arith.divui" fe BN ;;
    fcc <- imm "arith.remui" fe BN ;;
    frow <- ib "arith.addi" row0 frr ;;
    fcol <- ib "arith.addi" col0 fcc ;;
    rok <- cmp ULt idx frow (wwc_rows c) ;;
    cok <- cmpimm ULt fcol (wwc_n c) ;;
    ok <- bin "arith.andi" i1t rok cok ;;
    ibd <- region (
      fab <- imm "arith.muli" frow (wwc_p c) ;;
      fbb <- (if wwc_bt c then imm "arith.muli" fcol (wwc_q c) else ret (wwi_c0 iv)) ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      kbd <- region (
        fai <- ib "arith.addi" fab fk ;;
        fbi <- (if wwc_bt c then ib "arith.addi" fbb fk
                else fbk <- imm "arith.muli" fk (wwc_n c) ;; ib "arith.addi" fbk fcol) ;;
        fav <- op1 "memref.load" f32t [(wwc_a c, wwc_aty c); (fai, idx)] [] ;;
        fbv <- op1 "memref.load" f32t [(wwc_b c, wwc_bty c); (fbi, idx)] [] ;;
        faw <- op1 "arith.bitcast" i32t [(fav, f32t)] [] ;;
        fbw <- op1 "arith.bitcast" i32t [(fbv, f32t)] [] ;;
        fah <- gen_wwc_rna_full iv faw ;;
        fbh <- gen_wwc_rna_full iv fbw ;;
        if wwc_split c then
          fad <- bin "arith.subf" f32t fav fah ;;
          fbd <- bin "arith.subf" f32t fbv fbh ;;
          fadw <- op1 "arith.bitcast" i32t [(fad, f32t)] [] ;;
          fbdw <- op1 "arith.bitcast" i32t [(fbd, f32t)] [] ;;
          fal <- gen_wwc_rna_full iv fadw ;;
          fbl <- gen_wwc_rna_full iv fbdw ;;
          t1 <- op1 "math.fma" f32t [(fal, f32t); (fbh, f32t); (facc, f32t)] [] ;;
          t2 <- op1 "math.fma" f32t [(fah, f32t); (fbl, f32t); (t1, f32t)] [] ;;
          op1 "math.fma" f32t [(fah, f32t); (fbh, f32t); (t2, f32t)] []
        else
          op1 "math.fma" f32t [(fah, f32t); (fbh, f32t); (facc, f32t)] []) ;;
      emit (AsyncFor (vreg fk) "%c0"%string (vreg (wwc_kact c)) "%c1"%string
              [LaAcc facc (wwi_fz iv) (fst kbd) fsum f32t] (snd kbd)) ;;;
      fgo <- imm "arith.muli" frow (wwc_n c) ;;
      fgi <- ib "arith.addi" fgo fcol ;;
      out_v <- (match wwc_epi c with
                | None => ret fsum
                | Some e => wcr_epi_eval e (wwcv_lits cv) (wwi_c0 iv) fsum fcol fgi
                end) ;;
      gen_wwc_store_scalar c out_v fgi) ;;
    emit (AsyncLocalIf (vreg ok) (snd ibd))) ;;
  emit (AsyncFor (vreg fe_i) "%c0"%string (vreg c_cnt) "%c1"%string [] (snd body)).

(** ** Consumer epilogue: global-store ([wwc_store = false]) or bulk-store ([wwc_store = true]) *)

Definition gen_wwc_eval_pair (c : wwc) (iv : wwc_init) (cv : wwc_cons_v) (col0 idx0 a b : nat)
    : M (nat * nat) :=
  match wwc_epi c with
  | None => ret (a, b)
  | Some e =>
      col1 <- imm "arith.addi" col0 1 ;;
      idx1 <- imm "arith.addi" idx0 1 ;;
      x <- wcr_epi_eval e (wwcv_lits cv) (wwi_c0 iv) a col0 idx0 ;;
      y <- wcr_epi_eval e (wwcv_lits cv) (wwi_c0 iv) b col1 idx1 ;;
      ret (x, y)
  end.

Definition gen_wwc_direct_publish (c : wwc) (iv : wwc_init) (cv : wwc_cons_v)
    (row0 col0 : nat) (vs : list nat) : M unit :=
  let BN := wwc_bn c in
  let npairs := BN / 8 in
  let full_n := Nat.eqb (wwc_n c mod BN) 0 in
  let emit_pairs (guard_col : bool) : M unit :=
    rbase <- ib "arith.addi" row0 (wwcv_w16g cv) ;;
    cbase <- ib "arith.addi" col0 (wwcv_q2 cv) ;;
    mfor 2 (fun h =>
      row <- (if Nat.eqb h 0 then ret rbase else imm "arith.addi" rbase 8) ;;
      rok <- cmp ULt idx row (wwc_rows c) ;;
      bd <- region (
        rb <- imm "arith.muli" row (wwc_n c) ;;
        mfor npairs (fun j =>
          col0j <- (if Nat.eqb j 0 then ret cbase else imm "arith.addi" cbase (8 * j)) ;;
          let k := 4 * j + 2 * h in
          let va := nth k vs 0 in let vb := nth (S k) vs 0 in
          let do_pair : M unit :=
            ix <- ib "arith.addi" rb col0j ;;
            xy <- gen_wwc_eval_pair c iv cv col0j ix va vb ;;
            tg <- wwc_tag ;;
            emit (AsyncNvvm (NvvmGlobalVecStore tg [fst xy; snd xy] (wwc_c c) (wwc_cty c) (wwc_ctext c) ix 8)) in
          if guard_col then
            ok0 <- cmpimm ULt col0j (wwc_n c) ;;
            st <- region do_pair ;;
            emit (AsyncLocalIf (vreg ok0) (snd st))
          else do_pair)) ;;
      emit (AsyncLocalIf (vreg rok) (snd bd))) in
  let emit_scalar : M unit :=
    rbase <- ib "arith.addi" row0 (wwcv_w16g cv) ;;
    cbase <- ib "arith.addi" col0 (wwcv_q2 cv) ;;
    mfor 2 (fun h =>
      row <- (if Nat.eqb h 0 then ret rbase else imm "arith.addi" rbase 8) ;;
      rok <- cmp ULt idx row (wwc_rows c) ;;
      bd <- region (
        rb <- imm "arith.muli" row (wwc_n c) ;;
        mfor npairs (fun j =>
          col0j <- (if Nat.eqb j 0 then ret cbase else imm "arith.addi" cbase (8 * j)) ;;
          let k := 4 * j + 2 * h in
          let va := nth k vs 0 in let vb := nth (S k) vs 0 in
          col1j <- imm "arith.addi" col0j 1 ;;
          ok0 <- cmpimm ULt col0j (wwc_n c) ;;
          ok1 <- cmpimm ULt col1j (wwc_n c) ;;
          st0 <- region (
            ix0 <- ib "arith.addi" rb col0j ;;
            v0 <- (match wwc_epi c with None => ret va | Some e => wcr_epi_eval e (wwcv_lits cv) (wwi_c0 iv) va col0j ix0 end) ;;
            gen_wwc_store_scalar c v0 ix0) ;;
          emit (AsyncLocalIf (vreg ok0) (snd st0)) ;;;
          st1 <- region (
            ix1 <- ib "arith.addi" rb col1j ;;
            v1 <- (match wwc_epi c with None => ret vb | Some e => wcr_epi_eval e (wwcv_lits cv) (wwi_c0 iv) vb col1j ix1 end) ;;
            gen_wwc_store_scalar c v1 ix1) ;;
          emit (AsyncLocalIf (vreg ok1) (snd st1)))) ;;
      emit (AsyncLocalIf (vreg rok) (snd bd))) in
  if wwc_pairs c then emit_pairs false
  else if wwc_pair_choice c then
    tp <- region (emit_pairs (negb full_n)) ;;
    ep <- region emit_scalar ;;
    emit (AsyncBranchIf (vreg (wwcv_c_al16 cv)) (snd tp) (Some (snd ep)))
  else emit_scalar.

Definition gen_wwc_epi_for_c (c : wwc) (iv : wwc_init) (cv : wwc_cons_v)
    (vall_ssa : string) (row0_id col0_id acc_out : nat) (main_outs : list nat) (co : nat)
    : M (list trk_epi_stmt) :=
  let BN := wwc_bn c in
  let nregs := BN / 2 in
  let grp := wwc_group c in
  if wwc_store c then
    (* Bulk-store path (modes 4 & 5, BN=128, single TF32, complete column tiles):
       Compute [ok_bulk = vall && (row0 + 64 <= M)]. Pass [z_coord = select ok_bulk 0 1] to the
       3D TMA bulk tensor store (tensorDim[2] = 1, boxDim[2] = 1): when [ok_bulk = false], hardware
       predicates off 100% of the TMA store (0 global writes!) and [post] runs [direct] (if [vall])
       or [fallback] (if [!vall]). Protocol trace is unconditionally [TkEpiBulk]. *)
    let bid := if Nat.eqb co 0 then "%tr_bar_id0"%string else "%tr_bar_id1"%string in
    let slead := if Nat.eqb co 0 then "%tr_slead0"%string else "%tr_slead1"%string in
    let bcnt := "%tr_bar_cnt128"%string in
    let bbuf := mk_smem_slot_ref (11 + co) 0 in
    pre <- region (
      vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
      (match vs with
       | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) BN grp d0 ds))
       | [] => ret tt
       end) ;;;
      row0i <- icast row0_id i32t ;;
      col0i <- icast col0_id i32t ;;
      sendr <- imm "arith.addi" row0_id 64 ;;
      sfull <- cmp ULe idx sendr (wwc_rows c) ;;
      ok_bulk <- fresh ;;
      emit (AsyncBranchIfV vall_ssa [mk_br_res sfull (wwi_false iv) ok_bulk i1t] AsyncSkip AsyncSkip) ;;;
      z_coord <- AsyncGenMonad.sel i32t ok_bulk (wwi_zero32 iv) (wwi_one32 iv) ;;
      ret (vs, row0i, col0i, ok_bulk, z_coord)) ;;
    let '((vs, row0i, col0i, ok_bulk, z_coord), pre_stmt) := pre in
    let pairs :=
      flat_map (fun h =>
        map (fun j =>
          let k := 4 * j + 2 * h in
          let off := 4096 * h + 32 * j in
          ((nth k vs 0, nth (S k) vs 0),
           mk_cp_line (vreg (wwcv_store_base64 cv)) off (wwc_bulk_bytes c - off) ""%string 8 None []))
          (seq 0 16)) (seq 0 2) in
    tg <- wwc_tag ;;
    let store_op := match pairs with
                    | w0 :: ws => NvvmSmemStoreVec2N tg bbuf w0 ws
                    | [] => NvvmSmemStoreN tg bbuf (wwi_zero32 iv, mk_cp_line (vreg (wwcv_store_base64 cv)) 0 (wwc_bulk_bytes c) ""%string 4 None []) []
                    end in
    let bulk_op := NvvmCpAsyncBulkTensorStore (vreg (wwcv_tmop cv)) bbuf
                     [vreg col0i; vreg row0i; vreg z_coord] in
    post <- region (
      dir <- region (gen_wwc_direct_publish c iv cv row0_id col0_id vs) ;;
      fall <- region (gen_wwc_fallback_tile c iv cv row0_id col0_id) ;;
      emit (AsyncBranchIf (vreg ok_bulk) AsyncSkip
              (Some (AsyncBranchIf vall_ssa (snd dir) (Some (snd fall)))))) ;;
    ret [TkEpiBulk pre_stmt slead bid bcnt AsyncSkip store_op bulk_op (snd post)]
  else
    st <- region (
      fast <- region (
        vs <- (if wwc_split c then ret main_outs
               else
                 xs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
                 (match xs with
                  | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) BN grp d0 ds))
                  | [] => ret tt
                  end) ;;;
                 ret xs) ;;
        gen_wwc_direct_publish c iv cv row0_id col0_id vs) ;;
      fall <- region (gen_wwc_fallback_tile c iv cv row0_id col0_id) ;;
      emit (AsyncBranchIf vall_ssa (snd fast) (Some (snd fall)))) ;;
    ret [TkEpiSc (snd st)].

(** ** Unified consumer body builder (shared across consumers 0 and 1) *)

Definition gen_wwc_cons_rec (c : wwc) (iv : wwc_init) : M trk_cons_rec :=
  let BN := wwc_bn c in
  let nregs := BN / 2 in
  let grp := wwc_group c in
  let cg_s := "%tr_cg"%string in
  let tt_s := "%tr_tt"%string in
  let par_s := "%tr_cons_par"%string in
  let arr_s := "%tr_arr_tok"%string in
  let rem_s := "%tr_rem"%string in
  cpre <- region (gen_wwc_cons_pre c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (
    rc <- gen_wwc_tile_coords c iv ctiv ;;
    let '(rp, ctl) := rc in
    rp128 <- imm "arith.muli" rp 128 ;;
    row0 <- ib "arith.addi" rp128 (wwcv_j64 cv) ;;
    col0 <- imm "arith.muli" ctl BN ;;
    tC_c <- ib "arith.muli" ctiv (wwi_nch iv) ;;
    ngrp <- (if wwc_split c then
               nch7 <- imm "arith.addi" (wwi_nch iv) 7 ;;
               imm "arith.divui" nch7 8
             else ret (wwi_c0 iv)) ;;
    acc0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) BN grp)) ;;;
    ret (row0, col0, tC_c, ngrp, acc0)) ;;
  let '(row0, col0, tC_c, ngrp, acc0) := fst ctile in
  grp_iv <- fresh ;;
  g_ga_in <- fresh ;; g_gb_in <- fresh ;; g_ga_out <- fresh ;; g_gb_out <- fresh ;;
  main_in <- (if wwc_split c then mmap (fun _ => fresh) (seq 0 nregs) else ret []) ;;
  main_out <- (if wwc_split c then mmap (fun _ => fresh) (seq 0 nregs) else ret []) ;;
  grp_pre <- region (
    if wwc_split c then
      g0 <- imm "arith.muli" grp_iv 8 ;;
      grem <- ib "arith.subi" (wwi_nch iv) g0 ;;
      glen <- ib "arith.minui" (wwi_c8 iv) grem ;;
      gg <- ib "arith.addi" tC_c g0 ;;
      ga_i <- bin "arith.andi" i1t g_ga_in (wwi_true iv) ;;
      gb_i <- bin "arith.andi" i1t g_gb_in (wwi_true iv) ;;
      ret (glen, gg, ga_i, gb_i)
    else ret (wwi_nch iv, tC_c, wwi_true iv, wwi_true iv)) ;;
  let '(grp_end, grp_g, ck_ga_init, ck_gb_init) := fst grp_pre in
  ck <- fresh ;;
  acc_arg <- fresh ;; acc_out <- fresh ;;
  ga_arg <- fresh ;; gb_arg <- fresh ;; ga_out <- fresh ;; gb_out <- fresh ;;
  ra <- gen_wwc_round_a c iv cv ga_arg ;;
  rb <- gen_wwc_round_b c iv cv gb_arg ;;
  iss <- gen_wwc_iss c iv cv acc_arg ;;
  promo <- region (
    if wwc_split c then
      ds <- mmap (fun _ => fresh) (seq 0 nregs) ;;
      (match ds with
       | d0 :: dr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) BN grp d0 dr))
       | [] => ret tt
       end) ;;;
      ga_p <- bin "arith.andi" i1t ga_out (wwi_true iv) ;;
      gb_p <- bin "arith.andi" i1t gb_out (wwi_true iv) ;;
      mns <- mmap (fun '(d, m) => op1 "math.fma" f32t [(wwi_fone iv, f32t); (d, f32t); (m, f32t)] [])
               (combine ds main_in) ;;
      ret (ga_p, gb_p, mns)
    else ret (wwi_true iv, wwi_true iv, [])) ;;
  let '((ga_pr, gb_pr, main_next), promo_stmt) := promo in
  let grp_accs :=
    if wwc_split c then
      LaAcc g_ga_in (wwi_true iv) ga_pr g_ga_out i1t ::
      LaAcc g_gb_in (wwi_true iv) gb_pr g_gb_out i1t ::
      map (fun '((mi, mn), mo) => LaAcc mi (wwi_fz iv) mn mo f32t)
          (combine (combine main_in main_next) main_out)
    else [] in
  let ck_accs :=
    [LaWgAcc (vreg acc_arg) (vreg acc0) (vreg (fst iss)) (vreg acc_out) BN grp;
     LaAcc ga_arg ck_ga_init (fst ra) ga_out i1t;
     LaAcc gb_arg ck_gb_init (fst rb) gb_out i1t] in
  epi0 <- gen_wwc_epi_for_c c iv cv "%tr_vall0"%string row0 col0 acc_out main_out 0 ;;
  epi1 <- gen_wwc_epi_for_c c iv cv "%tr_vall1"%string row0 col0 acc_out main_out 1 ;;
  cpost <- region (
    if wwc_clustered c then
      fb <- region (
        fb_tt <- fresh ;;
        fb_bd <- region (
          let tnc := (wwc_n c + BN - 1) / BN in
          fb_off <- imm "arith.muli" fb_tt (wwc_grid c) ;;
          fb_iv <- ib "arith.addi" (wwi_bid iv) fb_off ;;
          frp <- imm "arith.divui" fb_iv tnc ;;
          fcp <- imm "arith.remui" fb_iv tnc ;;
          fr128 <- imm "arith.muli" frp 128 ;;
          frow0 <- ib "arith.addi" fr128 (wwcv_j64 cv) ;;
          fcol0 <- imm "arith.muli" fcp BN ;;
          gen_wwc_fallback_tile c iv cv frow0 fcol0) ;;
        emit (AsyncFor (vreg fb_tt) "%c0"%string (vreg (wwi_mt_full iv)) "%c1"%string [] (snd fb_bd))) ;;
      emit (AsyncBranchIf (vreg (wwi_mc_full_k iv)) AsyncSkip (Some (snd fb)))
    else ret tt) ;;
  ret (mk_trk_cons_rec
         (vreg ctiv) (vreg tC_c)
         (vreg grp_iv) (vreg ngrp) grp_accs (snd grp_pre) (vreg grp_end) (vreg grp_g)
         (vreg ck) cg_s tt_s par_s arr_s rem_s
         (snd cpre) (snd ctile) ck_accs AsyncSkip AsyncSkip
         (snd ra) (snd rb) AsyncSkip AsyncSkip (snd iss) AsyncSkip promo_stmt
         AsyncSkip
         (vreg (if wwc_split c then g_ga_out else ga_out))
         (vreg (if wwc_split c then g_gb_out else gb_out))
         (fun co => if Nat.eqb co 0 then "%tr_vall0"%string else "%tr_vall1"%string)
         (fun _ => AsyncSkip)
         (fun co => if Nat.eqb co 0 then epi0 else epi1)
         (fun co => if Nat.eqb co 0 then "%tr_post_slead0"%string else "%tr_post_slead1"%string)
         (snd cpost)).

(** ** Assemble the [trkernel] *)

Definition gen_wwc_kernel (c : wwc) : M trkernel :=
  let BN := wwc_bn c in
  ini <- region (gen_wwc_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (gen_wwc_prod_pre c iv) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (
    rc <- gen_wwc_tile_coords c iv ptiv ;;
    let '(prp, pct) := rc in
    prow <- imm "arith.muli" prp 128 ;;
    pcol <- imm "arith.muli" pct BN ;;
    prowi <- icast prow i32t ;;
    pcoli <- icast pcol i32t ;;
    mbcol <- bin "arith.addi" i32t pcoli (wwpv_mbhalf pv) ;;
    tC_p <- ib "arith.muli" ptiv (wwi_nch iv) ;;
    ret (prowi, pcoli, mbcol, tC_p)) ;;
  let '(prowi, pcoli, mbcol, tC_p) := fst ptile in
  pk <- fresh ;;
  pmid <- region (
    pk_k <- imm "arith.muli" pk (wwc_ch c) ;;
    pki <- icast pk_k i32t ;;
    pkx <- bin "arith.subi" i32t pki (wwpv_padi pv) ;;
    pka <- bin "arith.subi" i32t pkx (wwpv_shi pv) ;;
    mbk <- icast pk i32t ;;
    ret (pka, pkx, mbk)) ;;
  let '(pka, pkx, mbk) := fst pmid in
  let tma_a := NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg (wwpv_tmap pv)) (mk_mbar_ref 0)
                 [vreg pka; vreg prowi] None (wwc_raw_a_bytes c) in
  let tma_b :=
    if wwc_clustered c then
      NvvmCpAsyncBulkTensorLoadOff "%tr_tma_b"%string (mk_smem_slot_ref 1 0) (vreg (wwpv_mboff pv))
        (vreg (wwpv_tmbp pv)) (mk_mbar_ref 0) [vreg (wwi_zero32 iv); vreg mbk; vreg mbcol]
        (Some (vreg (wwi_mask iv))) 8192
    else if wwc_bt c then
      NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wwpv_tmbp pv)) (mk_mbar_ref 0)
        [vreg pka; vreg pcoli] None (wwc_raw_b_bytes c)
    else
      NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wwpv_tmbp pv)) (mk_mbar_ref 0)
        [vreg pcoli; vreg pkx] None (wwc_raw_b_bytes c) in
  pd <- fresh ;;
  c_rec <- gen_wwc_cons_rec c iv ;;
  ret (mk_trkernel
         (snd ini)
         "%tr_init_lead"%string "%tr_init_one"%string "%tr_init_cons"%string
         "%tr_is_cons"%string "%tr_is_c0"%string "%tr_prod_lead"%string
         "%tr_bar1_id"%string "%tr_bar1_cnt"%string
         (wwc_prod_regs c) (wwc_cons_regs c)
         (vreg ptiv) (vreg (wwi_mt iv))
         (vreg tC_p) (vreg (wwi_total iv)) (vreg (wwi_sr iv))
         (vreg pk) (vreg pd)
         "%tr_pg"%string "%tr_pdg"%string
         (vreg (wwi_nch iv)) (vreg (wwi_ticks iv))
         "%tr_prod_par"%string "%tr_tail_par"%string
         (vreg (wwi_warp_mask iv)) (vreg (wwi_warp_lead iv)) (vreg (wwi_other iv))
         "%tr_tx_bytes"%string (wwc_tx_bytes c)
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tma_a tma_b AsyncSkip
         AsyncSkip AsyncSkip AsyncSkip
         c_rec).

Definition wwc_kernel (c : wwc) : trkernel :=
  fst (gen_wwc_kernel c (mk_gst (S (wwc_group c)) [])).

(** ** Gate, soundness theorems (1-CTA & 2-CTA cluster), and printed body *)

Definition wwc_prog (c : wwc) (k : trkernel) : async_mlir_stmt :=
  trk_prog (wwc_clustered c) (wwc_SR c) (wwc_split c) (wwc_store c) k.

Definition wwc_uc (c : wwc) (k : trkernel) : list string :=
  stmt_branch_conds (wwc_prog c k).

Definition wwc_mask_ssa (k : trkernel) : string :=
  match trk_prod_tma_b k with
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ (Some m) _ => m
  | _ => ""%string
  end.

Definition wwc_lay_okb (c : wwc) : bool :=
  trk_lay_okb (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c) (wwc_split c).

Definition wwc_gate (c : wwc) (k : trkernel) : bool :=
  wwc_lay_okb c &&
  trk_gate (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c) (wwc_split c) (wwc_store c)
    [wwc_group c] (wwc_mask_ssa k) (fun _ => 1) (fun _ => 8192)
    (wwc_uc c k) (wwc_sig c) (wwc_plan c) k.

Definition wwc_tp (c : wwc) : tr_params :=
  trk_tp (wwc_clustered c) (wwc_SR c) (wwc_OP c) (wwc_split c) (wwc_store c) [wwc_group c].

Definition wwc_role_lists (c : wwc) (bo : list nat -> bool) (tc : list nat -> nat)
    (T C : nat) (k : trkernel) : list (list epoch_action) :=
  trk_role_lists (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c) (wwc_split c) (wwc_store c)
    [wwc_group c] bo tc T C k.

Definition wwc_trace (c : wwc) (bo : list nat -> bool) (tc : list nat -> nat)
    (T C : nat) (k : trkernel) : role_progs :=
  trk_trace (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c) (wwc_split c) (wwc_store c)
    [wwc_group c] bo tc T C k.

Theorem wwc_gate_sound_one_cta : forall c k,
  wwc_clustered c = false ->
  wwc_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    thread_phased (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k).
Proof.
  intros c k Hcl H bo tc T C HC.
  unfold wwc_gate in H; apply andb_prop in H as [Hlay Hg].
  exact (trk_gate_sound_one_cta (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c)
           (wwc_split c) (wwc_store c) [wwc_group c] Hlay
           (wwc_mask_ssa k) (fun _ => 1) (fun _ => 8192)
           (wwc_uc c k) (wwc_sig c) (wwc_plan c) k Hcl Hg bo tc T C HC).
Qed.

Theorem wwc_gate_sound_cluster : forall c k,
  wwc_clustered c = true ->
  wwc_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    cluster_wf (tr_layout (wwc_tp c)) (wwc_role_lists c bo tc T C k) /\
    cluster_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    cluster_phased_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) /\
    exists tr, cluster_phased_run_mc (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C k) tr /\
      forall t r i a m, ctreach tr_threads (wwc_trace c bo tc T C k) t ->
        i < tr_threads r -> nth_error (wwc_trace c bo tc T C k r) (tm_pc t r i) = Some a ->
        lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
        match a with
        | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
        | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
        end.
Proof.
  intros c k Hcl H bo tc T C HC.
  unfold wwc_gate in H; apply andb_prop in H as [Hlay Hg].
  exact (trk_gate_sound_cluster (wwc_rs_spec c) (wwc_clustered c) (wwc_SR c) (wwc_OP c)
           (wwc_split c) (wwc_store c) [wwc_group c] Hlay
           (wwc_mask_ssa k) (fun _ => 1) (fun _ => 8192)
           (wwc_uc c k) (wwc_sig c) (wwc_plan c) k Hcl Hg bo tc T C HC).
Qed.

Definition wwc_print_body (rp : normalized_primitive -> option string)
    (rt : normalized_type -> option string) (c : wwc) (ind : string) (k : trkernel) : string :=
  let prog := wwc_prog c k in
  let vp := ext_validator_prog prog in
  let la (iv : string) : string :=
    if String.eqb iv (trk_pk k) ||
       String.eqb iv (trc_ck (trk_cons k)) ||
       (wwc_split c && String.eqb iv (trc_grp_iv (trk_cons k))) then
      " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
    else ""%string in
  ext_preamble (wwc_rs_spec c) (fun _ => 128) (wwc_plan c) ind vp prog ++
  print_async_mlir_stmt_with_la la (pckx_kernel_hook rp rt (wwc_rs_spec c)) None ind prog.
