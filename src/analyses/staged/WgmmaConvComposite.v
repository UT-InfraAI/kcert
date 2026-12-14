(** * The Hopper S3 im2col [wgmma] convolution composite term (KCert #1706 Wave 3 Slice 3)

    Unified producer/consumer [pckernel] generator (analyses/staged/AsyncWgmmaPhasedKernel.v) covering
    all guard-free im2col [WgmmaConvPrinter] routes and wrappers on [h100@v0]:
    - Plain 2D im2col (rank-4 TMA) and 3D volumetric im2col (rank-5 TMA, [wcc_v3 = true]);
    - Fused general scalar epilogue ([WccStoreEpilogue], including software unary expansions and
      declared FP32 hardware approximations [ex2.approx.f32], [rcp.approx.f32], [tanh.approx.f32],
      [rsqrt.approx.f32]);
    - NHWC and 2D interleaved/folded phase-store scatter ([WccStoreNhwc], [WccStorePhase]);
    - Volumetric owned phase slice scatter ([WccStoreVolSlice]);
    - Compact NDHWC volumetric store ([WccStoreCompactVol]);
    - Channel-min fold (1-group & 2-group via [NvvmShflSyncBfly]) and channel sum-of-exp fold
      (via [NvvmShflSyncIdx] + [NvvmHwEx2Approx]) ([WccStoreFold]).

    Gate theorem [wcc_gate_sound] proves [bridge_safe /\ thread_phased] for every branch oracle,
    every super-tile count [T], and every positive chunk count [C >= 1] via
    [AsyncWgmmaPhasedKernel.pck_gate_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  FloatingHardware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps
  NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncGenMonad PhasedRingDef AsyncWgmmaPhasedKernel WgmmaRnaDirectComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition i16t : normalized_type := NormalizedInteger 16 Signless.

Definition wcc_nat_z (v : nat) : Z := Z.of_N (nvvm_bin v v).
Definition ki32 (v : nat) : M nat := kconst i32t (wcc_nat_z v).
Definition ib32 (name : string) (a b : nat) : M nat := bin name i32t a b.
Definition imm32 (name : string) (a v : nat) : M nat := c <- ki32 v ;; ib32 name a c.
Definition cmpimm32 (p : integer_predicate) (a v : nat) : M nat := c <- ki32 v ;; cmp p i32t a c.
Definition i32_to_idx (a : nat) : M nat := op1 "arith.index_cast" idx [(a, i32t)] [].

(** ** General convolution scalar epilogue representation *)

Inductive wcc_epi_op : Type :=
| WccEpiBin (dst : nat) (name : string) (a b : nat)
| WccEpiFma (dst a b c : nat)
| WccEpiCmp (dst : nat) (pred : floating_predicate) (a b : nat)
| WccEpiSel (dst k a b : nat)
| WccEpiSoft (dst : nat) (alg : floating_software_algorithm) (a : nat)
| WccEpiHwExp (dst a : nat)
| WccEpiHwDiv (dst a b : nat)
| WccEpiHwTanh (dst a : nat)
| WccEpiHwRsqrt (dst a : nat)
| WccEpiLoad (dst view pos : nat).

Record wcc_epilogue : Type := mk_wcc_epilogue {
  wce_dot : nat;
  wce_row : nat;
  wce_col : nat;
  wce_chan : nat;
  wce_outs : list nat;
  wce_stored : nat;
  wce_lits : list (nat * Z);
  wce_views : list (nat * (normalized_type * string));
  wce_ops : list wcc_epi_op
}.

(** ** Store mode *)

Inductive wcc_store_mode : Type :=
| WccStorePlain
| WccStoreEpilogue (epi : wcc_epilogue)
| WccStoreNhwc (width channels : nat) (epi : option wcc_epilogue)
| WccStorePhase (pitch top left py px height width : nat) (fold lazy_epi : bool) (epi : option wcc_epilogue)
| WccStoreVolSlice (phase_base plane : nat) (epi : option wcc_epilogue)
| WccStoreCompactVol
| WccStoreFold (bias_arg : nat) (bias_ty : normalized_type) (scale : Z) (groups : nat) (is_sum : bool).

(** ** Configuration *)

Record wcc_cfg : Type := mk_wcc_cfg {
  wcc_oc : nat;
  wcc_ns : nat;
  wcc_grid : nat;
  wcc_v3 : bool;
  wcc_op : nat;
  wcc_ohw : nat;
  wcc_oh : nat;
  wcc_ow : nat;
  wcc_kw : nat;
  wcc_kh : nat;
  wcc_kd : nat;
  wcc_cpt : nat;
  wcc_dh : nat;
  wcc_dd : nat;
  wcc_pw : nat;
  wcc_ph : nat;
  wcc_pd : nat;
  wcc_nch : nat;
  wcc_x : nat;
  wcc_w : nat;
  wcc_o : nat;
  wcc_rows : nat;
  wcc_tma : nat;
  wcc_tmb : nat;
  wcc_grp0 : nat;
  wcc_grp1 : nat;
  wcc_oty : normalized_type;
  wcc_otext : string;
  wcc_sig_args : list (string * string);
  wcc_store : wcc_store_mode
}.

Definition wcc_n_cons : nat := 2.
Definition wcc_prod_threads : nat := 64.
Definition wcc_ob : list nat := [0; 1].
Definition wcc_a_slot_bytes : nat := 32768.
Definition wcc_b_slot_bytes (c : wcc_cfg) : nat := 128 * wcc_oc c.
Definition wcc_tx_bytes (c : wcc_cfg) : nat := wcc_a_slot_bytes + wcc_b_slot_bytes c.

Definition wcc_rs_spec (c : wcc_cfg) : ring_spec :=
  let r := wcc_ns c in
  mk_ring_spec
    (seq 0 (S wcc_n_cons))
    r
    (fun _ => r)
    (fun b => r * b)
    r
    true
    (fun m => Nat.leb r m)
    (fun _ => 2).

Definition wcc_plan (c : wcc_cfg) : smem_plan :=
  let r := wcc_ns c in
  let bsb := wcc_b_slot_bytes c in
  let a_total := r * wcc_a_slot_bytes in
  let mbar_off := a_total + r * bsb in
  mk_smem_plan
    [mk_smem_region 0 0 wcc_a_slot_bytes; mk_smem_region 1 a_total bsb]
    mbar_off
    (mbar_off + 1280).

Definition wcc_slice_const (q : nat) : Z :=
  wg_descriptor_encode
    {| wg_start := Z.of_nat (2 * q);
       wg_leading := 1%Z;
       wg_stride := 64%Z;
       wg_base_offset := 0%Z;
       wg_swizzle_mode := WgSwizzle128 |}.

(** ** Epilogue evaluation helpers *)

Definition wcc_epi_lits (e : wcc_epilogue) : M (list (nat * nat)) :=
  mmap (fun lw =>
    v <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral (snd lw) f32t))] ;;
    ret (fst lw, v)) (wce_lits e).

Definition wcc_epi_view_ty (e : wcc_epilogue) (view : nat) : normalized_type :=
  match find (fun b => Nat.eqb (fst b) view) (wce_views e) with
  | Some (_, (ty, _)) => ty
  | None => f32t
  end.

Definition wcc_epi_step (e : wcc_epilogue) (env : list (nat * nat)) (o : wcc_epi_op) : M (list (nat * nat)) :=
  let v id := wrd_find id env in
  match o with
  | WccEpiBin d name a b =>
      r <- op1 name f32t [(v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WccEpiFma d a b c =>
      r <- op1 "math.fma" f32t [(v a, f32t); (v b, f32t); (v c, f32t)] [] ;; ret ((d, r) :: env)
  | WccEpiCmp d p a b =>
      r <- op1 "arith.cmpf" i1t [(v a, f32t); (v b, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate p))] ;;
      ret ((d, r) :: env)
  | WccEpiSel d k a b =>
      r <- op1 "arith.select" f32t [(v k, i1t); (v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WccEpiSoft d alg a =>
      r <- wrd_emit_soft alg (v a) ;; ret ((d, r) :: env)
  | WccEpiHwExp d a =>
      lg <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral fp32_hw_log2e f32t))] ;;
      t <- op1 "arith.mulf" f32t [(v a, f32t); (lg, f32t)] [] ;;
      r <- fresh ;; emit (AsyncNvvm (NvvmHwEx2Approx r t)) ;;; ret ((d, r) :: env)
  | WccEpiHwDiv d a b =>
      rc <- fresh ;; emit (AsyncNvvm (NvvmHwRcpApprox rc (v b))) ;;;
      r <- op1 "arith.mulf" f32t [(v a, f32t); (rc, f32t)] [] ;; ret ((d, r) :: env)
  | WccEpiHwTanh d a =>
      r <- fresh ;; emit (AsyncNvvm (NvvmHwTanhApprox r (v a))) ;;; ret ((d, r) :: env)
  | WccEpiHwRsqrt d a =>
      r <- fresh ;; emit (AsyncNvvm (NvvmHwRsqrtApprox r (v a))) ;;; ret ((d, r) :: env)
  | WccEpiLoad d view pos =>
      r <- op1 "memref.load" f32t [(view, wcc_epi_view_ty e view); (v pos, idx)] [] ;; ret ((d, r) :: env)
  end.

Fixpoint wcc_epi_steps (e : wcc_epilogue) (env : list (nat * nat)) (ops : list wcc_epi_op) : M (list (nat * nat)) :=
  match ops with
  | [] => ret env
  | o :: r => env' <- wcc_epi_step e env o ;; wcc_epi_steps e env' r
  end.

Definition wcc_epi_eval (e : wcc_epilogue) (lits : list (nat * nat)) (c0 ok acc row pos ch gi : nat) : M nat :=
  srow <- sel idx ok row c0 ;;
  spos <- sel idx ok pos c0 ;;
  sgi <- sel idx ok gi c0 ;;
  let env0 :=
    (wce_dot e, acc) :: (wce_row e, srow) :: (wce_col e, spos) :: (wce_chan e, ch) ::
    map (fun o => (o, sgi)) (wce_outs e) ++ lits in
  env <- wcc_epi_steps e env0 (wce_ops e) ;;
  ret (wrd_find (wce_stored e) env).

Definition wcc_store_epi_opt (m : wcc_store_mode) : option wcc_epilogue :=
  match m with
  | WccStoreEpilogue e => Some e
  | WccStoreNhwc _ _ eo => eo
  | WccStorePhase _ _ _ _ _ _ _ _ _ eo => eo
  | WccStoreVolSlice _ _ eo => eo
  | _ => None
  end.

Definition wcc_is_fold (m : wcc_store_mode) : bool :=
  match m with WccStoreFold _ _ _ _ _ => true | _ => false end.

Definition wcc_is_compact_vol (m : wcc_store_mode) : bool :=
  match m with WccStoreCompactVol => true | _ => false end.

(** ** Per-CTA shared init values *)

Record wcc_init : Type := mk_wcc_init {
  wci_c0 : nat; wci_c1 : nat;
  wci_tid : nat; wci_bid : nat;
  wci_zero32 : nat; wci_ticks : nat; wci_zero64 : nat;
  wci_conv_rows : nat;
  wci_btiles : nat; wci_stiles : nat; wci_grid : nat;
  wci_chunks : nat; wci_chunks_m1 : nat
}.

Definition gen_wcc_init (c : wcc_cfg) : M wcc_init :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0 ;; ticks <- kconst i32t 10000000 ;; zero64 <- kconst i64t 0 ;;
  let oc := wcc_oc c in
  conv_rows <- (if wcc_is_fold (wcc_store c) then imm "arith.muli" (wcc_rows c) oc else ret (wcc_rows c)) ;;
  r1 <- imm "arith.addi" conv_rows (oc - 1) ;;
  nbat <- imm "arith.divui" r1 oc ;;
  npix <- imm "arith.muli" nbat (wcc_op c) ;;
  npix1 <- imm "arith.addi" npix 127 ;;
  btiles <- imm "arith.divui" npix1 128 ;;
  bt1 <- imm "arith.addi" btiles 1 ;;
  stiles <- imm "arith.divui" bt1 2 ;;
  cgrid <- kidx (wcc_grid c) ;;
  chunks <- kidx (wcc_nch c) ;;
  chunks_m1 <- kidx (wcc_nch c - 1) ;;
  ret (mk_wcc_init c0 c1 tid bid zero32 ticks zero64 conv_rows btiles stiles cgrid chunks chunks_m1).

(** ** Producer setup, tile coords, chunk coords, and TMA op list *)

Record wcc_prod_v : Type := mk_wcc_prod_v {
  wcpv_tmap : nat; wcpv_tmbp : nat;
  wcpv_pw : nat; wcpv_ph : nat; wcpv_pd : nat
}.

Definition gen_wcc_prod_pre (c : wcc_cfg) : M wcc_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wcc_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wcc_tmb c))) ;;;
  pw <- kconst i32t (Z.of_nat (wcc_pw c)) ;;
  ph <- kconst i32t (Z.of_nat (wcc_ph c)) ;;
  pd <- kconst i32t (Z.of_nat (wcc_pd c)) ;;
  ret (mk_wcc_prod_v tmap tmbp pw ph pd).

Record wcc_ptile_v : Type := mk_wcc_ptile_v {
  wcpt_pbi : nat;
  wcpt_pcw : nat; wcpt_pcy : nat; wcpt_pcz : nat
}.

Definition gen_wcc_prod_tile (c : wcc_cfg) (iv : wcc_init) (pv : wcc_prod_v) (ptiv : nat) : M wcc_ptile_v :=
  pp0 <- imm "arith.muli" ptiv 256 ;;
  pb <- imm "arith.divui" pp0 (wcc_op c) ;;
  pq <- imm "arith.remui" pp0 (wcc_op c) ;;
  pbi <- icast pb i32t ;;
  if wcc_is_compact_vol (wcc_store c) then
    vh0 <- imm "arith.divui" pq 32 ;;
    vh <- imm "arith.remui" vh0 32 ;;
    vd <- imm "arith.divui" pq 1024 ;;
    pcy <- icast vh i32t ;;
    pcz <- icast vd i32t ;;
    ret (mk_wcc_ptile_v pbi (wci_zero32 iv) pcy pcz)
  else if wcc_v3 c then
    pod0 <- imm "arith.divui" pq (wcc_ohw c) ;;
    pqh <- imm "arith.divui" pq (wcc_ow c) ;;
    poh0 <- imm "arith.remui" pqh (wcc_oh c) ;;
    pow0 <- imm "arith.remui" pq (wcc_ow c) ;;
    pxwi <- icast pow0 i32t ;;
    pxhi <- icast poh0 i32t ;;
    pxdi <- icast pod0 i32t ;;
    pcw <- bin "arith.subi" i32t pxwi (wcpv_pw pv) ;;
    pcy <- bin "arith.subi" i32t pxhi (wcpv_ph pv) ;;
    pcz <- bin "arith.subi" i32t pxdi (wcpv_pd pv) ;;
    ret (mk_wcc_ptile_v pbi pcw pcy pcz)
  else
    poh0 <- imm "arith.divui" pq (wcc_ow c) ;;
    pow0 <- imm "arith.remui" pq (wcc_ow c) ;;
    pxwi <- icast pow0 i32t ;;
    pxhi <- icast poh0 i32t ;;
    pcw <- bin "arith.subi" i32t pxwi (wcpv_pw pv) ;;
    pcy <- bin "arith.subi" i32t pxhi (wcpv_ph pv) ;;
    ret (mk_wcc_ptile_v pbi pcw pcy (wci_zero32 iv)).

Record wcc_pchunk_v : Type := mk_wcc_pchunk_v {
  wcpc_pchi : nat; wcpc_ptapi : nat;
  wcpc_pkw16 : nat; wcpc_pkh16 : nat; wcpc_pkd16 : nat
}.

Definition gen_wcc_prod_chunk (c : wcc_cfg) (iv : wcc_init) (pk : nat) : M wcc_pchunk_v :=
  if wcc_is_compact_vol (wcc_store c) then
    vhk <- imm "arith.divui" pk (wcc_kw c) ;;
    vwk <- imm "arith.remui" pk (wcc_kw c) ;;
    vhkt <- imm "arith.remui" vhk (wcc_kh c) ;;
    vdkt <- imm "arith.divui" vhk (wcc_kh c) ;;
    ptapi <- icast pk i32t ;;
    pkw16 <- icast vwk i16t ;;
    pkh16 <- icast vhkt i16t ;;
    pkd16 <- icast vdkt i16t ;;
    ret (mk_wcc_pchunk_v (wci_zero32 iv) ptapi pkw16 pkh16 pkd16)
  else if wcc_v3 c then
    ptap <- imm "arith.divui" pk (wcc_cpt c) ;;
    pcc <- imm "arith.remui" pk (wcc_cpt c) ;;
    pkr <- imm "arith.divui" ptap (wcc_kw c) ;;
    pkw <- imm "arith.remui" ptap (wcc_kw c) ;;
    pkh <- imm "arith.remui" pkr (wcc_kh c) ;;
    pkd <- imm "arith.divui" pkr (wcc_kh c) ;;
    pch <- imm "arith.muli" pcc 32 ;;
    pkhd <- imm "arith.muli" pkh (wcc_dh c) ;;
    pkdd <- imm "arith.muli" pkd (wcc_dd c) ;;
    pchi <- icast pch i32t ;;
    ptapi <- icast ptap i32t ;;
    pkw16 <- icast pkw i16t ;;
    pkh16 <- icast pkhd i16t ;;
    pkd16 <- icast pkdd i16t ;;
    ret (mk_wcc_pchunk_v pchi ptapi pkw16 pkh16 pkd16)
  else
    ptap <- imm "arith.divui" pk (wcc_cpt c) ;;
    pcc <- imm "arith.remui" pk (wcc_cpt c) ;;
    pkh <- imm "arith.divui" ptap (wcc_kw c) ;;
    pkw <- imm "arith.remui" ptap (wcc_kw c) ;;
    pch <- imm "arith.muli" pcc 32 ;;
    pkhd <- imm "arith.muli" pkh (wcc_dh c) ;;
    pchi <- icast pch i32t ;;
    ptapi <- icast ptap i32t ;;
    pkw16 <- icast pkw i16t ;;
    pkh16 <- icast pkhd i16t ;;
    ret (mk_wcc_pchunk_v pchi ptapi pkw16 pkh16 pkw16).

Definition wcc_prod_tma_ops (c : wcc_cfg) (iv : wcc_init) (pv : wcc_prod_v)
    (pt : wcc_ptile_v) (pc : wcc_pchunk_v) : list nvvm_op :=
  let m0 := mk_mbar_ref 0 in
  let a_op :=
    if wcc_v3 c || wcc_is_compact_vol (wcc_store c) then
      NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) (vreg (wcpv_tmap pv)) m0
        [vreg (wcpc_pchi pc); vreg (wcpt_pcw pt); vreg (wcpt_pcy pt); vreg (wcpt_pcz pt); vreg (wcpt_pbi pt)]
        [vreg (wcpc_pkw16 pc); vreg (wcpc_pkh16 pc); vreg (wcpc_pkd16 pc)] 256
    else
      NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) (vreg (wcpv_tmap pv)) m0
        [vreg (wcpc_pchi pc); vreg (wcpt_pcw pt); vreg (wcpt_pcy pt); vreg (wcpt_pbi pt)]
        [vreg (wcpc_pkw16 pc); vreg (wcpc_pkh16 pc)] 256 in
  let b_op :=
    NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wcpv_tmbp pv)) m0
      [vreg (wcpc_pchi pc); vreg (wcpc_ptapi pc); vreg (wci_zero32 iv)] None (wcc_b_slot_bytes c) in
  [a_op; b_op].

(** ** Consumer setup, WGMMA issue, and epilogue store modes *)

Record wcc_cons_v : Type := mk_wcc_cons_v {
  wccv_j : nat;
  wccv_wr16g : nat; wccv_q : nat; wccv_q2 : nat;
  wccv_jbytes0 : nat; wccv_jbytes1 : nat;
  wccv_lits : list (nat * nat);
  wccv_fscale : nat; wccv_finf : nat; wccv_fzero : nat; wccv_flog2e : nat;
  wccv_wmask : nat; wccv_w1 : nat; wccv_w2 : nat; wccv_clamp : nat; wccv_seg : nat;
  wccv_q2i : nat; wccv_qlead : nat; wccv_true : nat;
  wccv_qs : list nat
}.

Definition gen_wcc_epi_lane (tid : nat) : M (nat * nat * nat) :=
  lt <- imm "arith.remui" tid 128 ;;
  lane <- imm "arith.remui" lt 32 ;;
  warp <- imm "arith.divui" lt 32 ;;
  g4 <- imm "arith.divui" lane 4 ;;
  q <- imm "arith.remui" lane 4 ;;
  wr16 <- imm "arith.muli" warp 16 ;;
  wr16g <- ib "arith.addi" wr16 g4 ;;
  q2 <- imm "arith.muli" q 2 ;;
  ret (wr16g, q, q2).

Definition gen_wcc_cons_pre_core (defer_lane : bool) (c : wcc_cfg) (iv : wcc_init) : M wcc_cons_v :=
  let tid := wci_tid iv in
  j <- imm "arith.divui" tid 128 ;;
  jq <- icast j i64t ;;
  c16384 <- kconst i64t 16384 ;;
  c8192 <- kconst i64t 8192 ;;
  jbytes0 <- bin "arith.muli" i64t jq c16384 ;;
  jbytes1 <- bin "arith.addi" i64t jbytes0 c8192 ;;
  lits <- (match wcc_store_epi_opt (wcc_store c) with Some e => wcc_epi_lits e | None => ret [] end) ;;
  match wcc_store c with
  | WccStoreFold _ _ sc _ _ =>
      ln <- gen_wcc_epi_lane tid ;;
      let '(wr16g, q, q2) := ln in
      scw <- kconst i32t sc ;; fsc <- op1 "arith.bitcast" f32t [(scw, i32t)] [] ;;
      infw <- kconst i32t 2139095040%Z ;; finf <- op1 "arith.bitcast" f32t [(infw, i32t)] [] ;;
      fzero <- op1 "arith.bitcast" f32t [(wci_zero32 iv, i32t)] [] ;;
      lgw <- kconst i32t fp32_hw_log2e ;; flog2e <- op1 "arith.bitcast" f32t [(lgw, i32t)] [] ;;
      wmask <- kconst i32t (-1)%Z ;; w1 <- kconst i32t 1%Z ;; w2 <- kconst i32t 2%Z ;;
      clamp <- kconst i32t 31%Z ;; seg <- kconst i32t 7199%Z ;;
      q2i <- icast q2 i32t ;;
      qlead <- cmp Eq idx q (wci_c0 iv) ;;
      btrue <- op1 "arith.constant" i1t [] [("value"%string, IntegerLiteral 1%Z i1t)] ;;
      qs <- mmap (fun k => kconst i32t (Z.of_nat k)) (seq 0 4) ;;
      ret (mk_wcc_cons_v j wr16g q q2 jbytes0 jbytes1 lits fsc finf fzero flog2e wmask w1 w2 clamp seg q2i qlead btrue qs)
  | _ =>
      if defer_lane then
        ret (mk_wcc_cons_v j 0 0 0 jbytes0 jbytes1 lits 0 0 0 0 0 0 0 0 0 0 0 0 [])
      else
        ln <- gen_wcc_epi_lane tid ;;
        let '(wr16g, q, q2) := ln in
        ret (mk_wcc_cons_v j wr16g q q2 jbytes0 jbytes1 lits 0 0 0 0 0 0 0 0 0 0 0 0 [])
  end.

Definition gen_wcc_cons_pre (c : wcc_cfg) (iv : wcc_init) : M wcc_cons_v :=
  gen_wcc_cons_pre_core false c iv.

(** Issue the 4 [wgmma] slices for both 64-row halves ([acc0], [acc1]). *)
Definition gen_wcc_iss (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v) (acc0_in acc1_in : nat) : M (nat * nat) :=
  let oc := wcc_oc c in
  let g0 := wcc_grp0 c in
  let g1 := wcc_grp1 c in
  let step (cur : nat * nat) (u : nat) : M (nat * nat) :=
    let sc := wcc_slice_const u in
    let sd := if Nat.eqb (wcc_nch c) 1 && Nat.eqb u 0 then 0%Z else 1%Z in
    da0 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da0 (mk_smem_slot_ref 0 0) (wccv_jbytes0 cv) sc)) ;;;
    da1 <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 da1 (mk_smem_slot_ref 0 0) (wccv_jbytes1 cv) sc)) ;;;
    db <- fresh ;; emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wci_zero64 iv) sc)) ;;;
    d0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg d0) (vreg (fst cur)) g0)
                       da0 db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 oc 8 sd 1%Z 1%Z)) ;;;
    d1 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg d1) (vreg (snd cur)) g1)
                       da1 db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 oc 8 sd 1%Z 1%Z)) ;;;
    ret (d0, d1) in
  p1 <- step (acc0_in, acc1_in) 0 ;;
  p2 <- step p1 1 ;;
  p3 <- step p2 2 ;;
  step p3 3.

Definition wcc_gstore (c : wcc_cfg) (val pos : nat) : M unit :=
  emit (AsyncPrim (mkp "memref.store" [(val, f32t); (wcc_o c, wcc_oty c); (pos, idx)] [] [])).

Definition wcc_col_offset (i : nat) : nat := 8 * (i / 4) + i mod 2.

Definition wcc_out_extent_z (ty : normalized_type) : option Z :=
  match ty with
  | NormalizedFloatingMemref _ _ [Some n] _ => Some n
  | NormalizedMemref _ _ [Some n] _ => Some n
  | _ => None
  end.

Definition wcc_epi_has_trans (epi : wcc_epilogue) : bool :=
  existsb (fun op =>
    match op with
    | WccEpiSoft _ _ _ | WccEpiHwExp _ _ | WccEpiHwDiv _ _ _
    | WccEpiHwTanh _ _ | WccEpiHwRsqrt _ _ => true
    | _ => false
    end) (wce_ops epi).

Definition wcc_use_deferred_epi (c : wcc_cfg) : bool :=
  match wcc_store c with
  | WccStorePhase _ _ _ _ _ _ _ _ _ _ => true
  | WccStoreEpilogue epi => wcc_epi_has_trans epi
  | _ => false
  end.

Definition wcc_use_i32 (c : wcc_cfg) : bool :=
  match wcc_out_extent_z (wcc_oty c), wcc_store c with
  | Some ext, WccStorePhase _ _ _ _ _ height width _ _ _ =>
      ((ext <? 1073741824)%Z &&
       (wcc_nat_z (wcc_op c) <? 8388608)%Z &&
       (wcc_nat_z (height * width) <? 8388608)%Z)%bool
  | Some ext, WccStoreEpilogue epi =>
      (wcc_epi_has_trans epi &&
       (ext <? 1073741824)%Z &&
       (wcc_nat_z (wcc_op c) <? 8388608)%Z)%bool
  | _, _ => false
  end.

(** Original sequential-pair half-store emitter for plain / epilogue / NHWC / volume-slice modes:
    iterates [pair = 0..nregs/2-1] so WGMMA accumulator registers are freed linearly in order. *)
Definition gen_wcc_half_stores_orig (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (pb_h : nat) (vs : list nat) : M unit :=
  let oc := wcc_oc c in
  let op := wcc_op c in
  let nregs := oc / 2 in
  mfor (nregs / 2) (fun pair =>
    let i0 := 2 * pair in
    m <- imm "arith.addi" (wccv_wr16g cv) (8 * (pair mod 2)) ;;
    x <- ib "arith.addi" pb_h m ;;
    b <- imm "arith.divui" x op ;;
    pp <- imm "arith.remui" x op ;;
    bo <- imm "arith.muli" b oc ;;
    mfor 2 (fun e =>
      let i := i0 + e in
      let v := nth i vs 0 in
      ch <- imm "arith.addi" (wccv_q2 cv) (wcc_col_offset i) ;;
      r <- ib "arith.addi" bo ch ;;
      ok <- cmp ULt idx r (wci_conv_rows iv) ;;
      match wcc_store c with
      | WccStorePlain =>
          bd <- region (
            ro <- imm "arith.muli" r op ;;
            gi <- ib "arith.addi" ro pp ;;
            wcc_gstore c v gi) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | WccStoreEpilogue epi =>
          ro <- imm "arith.muli" r op ;;
          gi <- ib "arith.addi" ro pp ;;
          outv <- wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi ;;
          bd <- region (wcc_gstore c outv gi) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | WccStoreNhwc width channels epi_opt =>
          outv <- (match epi_opt with
                   | None => ret v
                   | Some epi =>
                       ro <- imm "arith.muli" r op ;;
                       gi <- ib "arith.addi" ro pp ;;
                       wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi
                   end) ;;
          bd <- region (
            img <- imm "arith.divui" r channels ;;
            ch0 <- imm "arith.remui" r channels ;;
            ib0 <- imm "arith.muli" img width ;;
            pix <- ib "arith.addi" ib0 pp ;;
            pb0 <- imm "arith.muli" pix channels ;;
            addr <- ib "arith.addi" pb0 ch0 ;;
            wcc_gstore c outv addr) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | WccStoreVolSlice phase_base plane epi_opt =>
          outv <- (match epi_opt with
                   | None => ret v
                   | Some epi =>
                       ro <- imm "arith.muli" r op ;;
                       gi <- ib "arith.addi" ro pp ;;
                       wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi
                   end) ;;
          bd <- region (
            ro <- imm "arith.muli" r plane ;;
            w0 <- ib "arith.addi" ro pp ;;
            addr <- imm "arith.addi" w0 phase_base ;;
            wcc_gstore c outv addr) ;;
          emit (AsyncLocalIf (vreg ok) (snd bd))
      | _ => ret tt
      end)).

(** Emit one half's (64-row) stores for plain / epilogue / NHWC / phase / volume-slice modes.
    When [wcc_use_i32 c] holds (output extent < 2^30 and [op < 2^23]), coordinate division and
    address arithmetic execute in 32-bit [i32] (halving register width and replacing 8-insn 64-bit
    divisions with 2-insn 32-bit divisions), casting only the final store address back to [index]. *)
Definition gen_wcc_half_stores_with (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (wr16g q2 pb_h : nat) (vs : list nat) : M unit :=
  let oc := wcc_oc c in
  let op := wcc_op c in
  let nregs := oc / 2 in
  if wcc_use_i32 c then
    pb32 <- icast pb_h i32t ;;
    wr32 <- icast wr16g i32t ;;
    q2_32 <- icast q2 i32t ;;
    cr32 <- icast (wci_conv_rows iv) i32t ;;
    match wcc_store c with
    | WccStorePlain =>
        let small_stride := (wcc_nat_z ((oc - 7) * op) <=? 2097151)%Z in
        mfor 2 (fun rh =>
          m <- (if Nat.eqb rh 0 then ret wr32 else imm32 "arith.addi" wr32 8) ;;
          x <- ib32 "arith.addi" pb32 m ;;
          b <- imm32 "arith.divui" x op ;;
          pp <- imm32 "arith.remui" x op ;;
          bo <- imm32 "arith.muli" b oc ;;
          rbase <- ib32 "arith.addi" bo q2_32 ;;
          if small_stride then
            ro0 <- imm32 "arith.muli" rbase op ;;
            gbase <- ib32 "arith.addi" ro0 pp ;;
            mfor (nregs / 4) (fun cg =>
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                r <- (if Nat.eqb off 0 then ret rbase else imm32 "arith.addi" rbase off) ;;
                ok <- cmp ULt i32t r cr32 ;;
                bd <- region (
                  gi32 <- (if Nat.eqb off 0 then ret gbase else imm32 "arith.addi" gbase (off * op)) ;;
                  gi <- i32_to_idx gi32 ;;
                  wcc_gstore c v gi) ;;
                emit (AsyncLocalIf (vreg ok) (snd bd))))
          else
            mfor (nregs / 4) (fun cg =>
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                r <- (if Nat.eqb off 0 then ret rbase else imm32 "arith.addi" rbase off) ;;
                ok <- cmp ULt i32t r cr32 ;;
                bd <- region (
                  ro <- imm32 "arith.muli" r op ;;
                  gi32 <- ib32 "arith.addi" ro pp ;;
                  gi <- i32_to_idx gi32 ;;
                  wcc_gstore c v gi) ;;
                emit (AsyncLocalIf (vreg ok) (snd bd)))))
    | WccStorePhase pitch top pl py px height width fold lazy_epi epi_opt =>
        let hw := height * width in
        mfor 2 (fun rh =>
          m <- (if Nat.eqb rh 0 then ret wr32 else imm32 "arith.addi" wr32 8) ;;
          x <- ib32 "arith.addi" pb32 m ;;
          b <- imm32 "arith.divui" x op ;;
          pp <- imm32 "arith.remui" x op ;;
          bo <- imm32 "arith.muli" b oc ;;
          rbase <- ib32 "arith.addi" bo q2_32 ;;
          qy <- imm32 "arith.divui" pp pitch ;;
          qx <- imm32 "arith.remui" pp pitch ;;
          loy <- cmpimm32 UGe qy top ;;
          lox <- cmpimm32 UGe qx pl ;;
          uy <- imm32 "arith.subi" qy top ;;
          ux <- imm32 "arith.subi" qx pl ;;
          dy <- imm32 "arith.muli" uy 2 ;;
          dx <- imm32 "arith.muli" ux 2 ;;
          y <- imm32 "arith.addi" dy py ;;
          hiy <- cmpimm32 ULt y height ;;
          hy <- bin "arith.andi" i1t loy hiy ;;
          yw <- imm32 "arith.muli" y width ;;
          if negb fold then
            xc <- imm32 "arith.addi" dx px ;;
            hix <- cmpimm32 ULt xc width ;;
            wx <- bin "arith.andi" i1t lox hix ;;
            live <- bin "arith.andi" i1t hy wx ;;
            ywx <- ib32 "arith.addi" yw xc ;;
            rbhw <- imm32 "arith.muli" rbase hw ;;
            gbase <- ib32 "arith.addi" rbhw ywx ;;
            mfor (nregs / 4) (fun cg =>
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                r <- (if Nat.eqb off 0 then ret rbase else imm32 "arith.addi" rbase off) ;;
                ok <- cmp ULt i32t r cr32 ;;
                outv_pre <- (if lazy_epi then ret v
                             else match epi_opt with
                                  | None => ret v
                                  | Some epi =>
                                      ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                                      ro <- imm32 "arith.muli" r op ;;
                                      gi32 <- ib32 "arith.addi" ro pp ;;
                                      ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                      chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                      wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                                  end) ;;
                okl <- bin "arith.andi" i1t ok live ;;
                bd <- region (
                  addr32 <- (if Nat.eqb off 0 then ret gbase else imm32 "arith.addi" gbase (off * hw)) ;;
                  addr <- i32_to_idx addr32 ;;
                  outv <- (if lazy_epi then
                             match epi_opt with
                             | None => ret outv_pre
                             | Some epi =>
                                 ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                                 ro <- imm32 "arith.muli" r op ;;
                                 gi32 <- ib32 "arith.addi" ro pp ;;
                                 ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                 chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                 wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) live v ri ppi chi gi
                             end
                           else ret outv_pre) ;;
                  wcc_gstore c outv addr) ;;
                emit (AsyncLocalIf (vreg okl) (snd bd))))
          else if Nat.eqb (oc mod 2) 0 then
            hix0 <- cmpimm32 ULt dx width ;;
            wx0 <- bin "arith.andi" i1t lox hix0 ;;
            live0 <- bin "arith.andi" i1t hy wx0 ;;
            xc1 <- imm32 "arith.addi" dx 1 ;;
            hix1 <- cmpimm32 ULt xc1 width ;;
            wx1 <- bin "arith.andi" i1t lox hix1 ;;
            live1 <- bin "arith.andi" i1t hy wx1 ;;
            ywx <- ib32 "arith.addi" yw dx ;;
            rhalf <- imm32 "arith.divui" rbase 2 ;;
            rbhw <- imm32 "arith.muli" rhalf hw ;;
            gbase <- ib32 "arith.addi" rbhw ywx ;;
            mfor (nregs / 4) (fun cg =>
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let aoff := 4 * cg * hw + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                let live := if Nat.eqb e 0 then live0 else live1 in
                r <- (if Nat.eqb off 0 then ret rbase else imm32 "arith.addi" rbase off) ;;
                ok <- cmp ULt i32t r cr32 ;;
                outv_pre <- (if lazy_epi then ret v
                             else match epi_opt with
                                  | None => ret v
                                  | Some epi =>
                                      ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                                      ro <- imm32 "arith.muli" r op ;;
                                      gi32 <- ib32 "arith.addi" ro pp ;;
                                      ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                      chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                      wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                                  end) ;;
                okl <- bin "arith.andi" i1t ok live ;;
                bd <- region (
                  addr32 <- (if Nat.eqb aoff 0 then ret gbase else imm32 "arith.addi" gbase aoff) ;;
                  addr <- i32_to_idx addr32 ;;
                  outv <- (if lazy_epi then
                             match epi_opt with
                             | None => ret outv_pre
                             | Some epi =>
                                 ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                                 ro <- imm32 "arith.muli" r op ;;
                                 gi32 <- ib32 "arith.addi" ro pp ;;
                                 ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                 chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                 wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) live v ri ppi chi gi
                             end
                           else ret outv_pre) ;;
                  wcc_gstore c outv addr) ;;
                emit (AsyncLocalIf (vreg okl) (snd bd))))
          else
            mfor (nregs / 4) (fun cg =>
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                r <- ib32 "arith.addi" bo ch ;;
                ok <- cmp ULt i32t r cr32 ;;
                outv_pre <- (if lazy_epi then ret v
                             else match epi_opt with
                                  | None => ret v
                                  | Some epi =>
                                      ro <- imm32 "arith.muli" r op ;;
                                      gi32 <- ib32 "arith.addi" ro pp ;;
                                      ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                      chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                      wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                                  end) ;;
                bd <- region (
                  par <- imm32 "arith.remui" r 2 ;;
                  half <- imm32 "arith.divui" r 2 ;;
                  xc <- ib32 "arith.addi" dx par ;;
                  hix <- cmpimm32 ULt xc width ;;
                  wx <- bin "arith.andi" i1t lox hix ;;
                  live <- bin "arith.andi" i1t hy wx ;;
                  bd2 <- region (
                    base <- imm32 "arith.muli" half height ;;
                    r0 <- ib32 "arith.addi" base y ;;
                    off0 <- imm32 "arith.muli" r0 width ;;
                    addr32 <- ib32 "arith.addi" off0 xc ;;
                    addr <- i32_to_idx addr32 ;;
                    outv <- (if lazy_epi then
                               match epi_opt with
                               | None => ret outv_pre
                               | Some epi =>
                                   ro <- imm32 "arith.muli" r op ;;
                                   gi32 <- ib32 "arith.addi" ro pp ;;
                                   ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                                   chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                                   wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) live v ri ppi chi gi
                               end
                             else ret outv_pre) ;;
                    wcc_gstore c outv addr) ;;
                  emit (AsyncLocalIf (vreg live) (snd bd2))) ;;
                emit (AsyncLocalIf (vreg ok) (snd bd)))))
    | WccStoreNhwc width channels epi_opt =>
        x0 <- ib32 "arith.addi" pb32 wr32 ;;
        b0 <- imm32 "arith.divui" x0 op ;;
        pp0 <- imm32 "arith.remui" x0 op ;;
        bo0 <- imm32 "arith.muli" b0 oc ;;
        m1 <- imm32 "arith.addi" wr32 8 ;;
        x1 <- ib32 "arith.addi" pb32 m1 ;;
        b1 <- imm32 "arith.divui" x1 op ;;
        pp1 <- imm32 "arith.remui" x1 op ;;
        bo1 <- imm32 "arith.muli" b1 oc ;;
        if Nat.eqb channels oc && Nat.eqb (oc mod 8) 0 then
          ib0_0 <- imm32 "arith.muli" b0 width ;;
          pix0 <- ib32 "arith.addi" ib0_0 pp0 ;;
          pb0_0 <- imm32 "arith.muli" pix0 oc ;;
          gbase0 <- ib32 "arith.addi" pb0_0 q2_32 ;;
          ib0_1 <- imm32 "arith.muli" b1 width ;;
          pix1 <- ib32 "arith.addi" ib0_1 pp1 ;;
          pb0_1 <- imm32 "arith.muli" pix1 oc ;;
          gbase1 <- ib32 "arith.addi" pb0_1 q2_32 ;;
          mfor (nregs / 4) (fun cg =>
            mfor 2 (fun rh =>
              let bo := if Nat.eqb rh 0 then bo0 else bo1 in
              let pp := if Nat.eqb rh 0 then pp0 else pp1 in
              let gbase := if Nat.eqb rh 0 then gbase0 else gbase1 in
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                r <- ib32 "arith.addi" bo ch ;;
                ok <- cmp ULt i32t r cr32 ;;
                outv <- (match epi_opt with
                         | None => ret v
                         | Some epi =>
                             ro <- imm32 "arith.muli" r op ;;
                             gi32 <- ib32 "arith.addi" ro pp ;;
                             ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                             chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                             wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                         end) ;;
                bd <- region (
                  addr32 <- (if Nat.eqb off 0 then ret gbase else imm32 "arith.addi" gbase off) ;;
                  addr <- i32_to_idx addr32 ;;
                  wcc_gstore c outv addr) ;;
                emit (AsyncLocalIf (vreg ok) (snd bd)))))
        else
          mfor (nregs / 4) (fun cg =>
            mfor 2 (fun rh =>
              let bo := if Nat.eqb rh 0 then bo0 else bo1 in
              let pp := if Nat.eqb rh 0 then pp0 else pp1 in
              mfor 2 (fun e =>
                let off := 8 * cg + e in
                let i := 4 * cg + 2 * rh + e in
                let v := nth i vs 0 in
                ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
                r <- ib32 "arith.addi" bo ch ;;
                ok <- cmp ULt i32t r cr32 ;;
                outv <- (match epi_opt with
                         | None => ret v
                         | Some epi =>
                             ro <- imm32 "arith.muli" r op ;;
                             gi32 <- ib32 "arith.addi" ro pp ;;
                             ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                             chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                             wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                         end) ;;
                bd <- region (
                  img <- imm32 "arith.divui" r channels ;;
                  ch0 <- imm32 "arith.remui" r channels ;;
                  ib0 <- imm32 "arith.muli" img width ;;
                  pix <- ib32 "arith.addi" ib0 pp ;;
                  pb0 <- imm32 "arith.muli" pix channels ;;
                  addr32 <- ib32 "arith.addi" pb0 ch0 ;;
                  addr <- i32_to_idx addr32 ;;
                  wcc_gstore c outv addr) ;;
                emit (AsyncLocalIf (vreg ok) (snd bd)))))
    | _ =>
        x0 <- ib32 "arith.addi" pb32 wr32 ;;
        b0 <- imm32 "arith.divui" x0 op ;;
        pp0 <- imm32 "arith.remui" x0 op ;;
        bo0 <- imm32 "arith.muli" b0 oc ;;
        m1 <- imm32 "arith.addi" wr32 8 ;;
        x1 <- ib32 "arith.addi" pb32 m1 ;;
        b1 <- imm32 "arith.divui" x1 op ;;
        pp1 <- imm32 "arith.remui" x1 op ;;
        bo1 <- imm32 "arith.muli" b1 oc ;;
        mfor (nregs / 4) (fun cg =>
          mfor 2 (fun rh =>
            let bo := if Nat.eqb rh 0 then bo0 else bo1 in
            let pp := if Nat.eqb rh 0 then pp0 else pp1 in
            mfor 2 (fun e =>
              let off := 8 * cg + e in
              let i := 4 * cg + 2 * rh + e in
              let v := nth i vs 0 in
              ch <- (if Nat.eqb off 0 then ret q2_32 else imm32 "arith.addi" q2_32 off) ;;
              r <- ib32 "arith.addi" bo ch ;;
              ok <- cmp ULt i32t r cr32 ;;
              match wcc_store c with
              | WccStoreEpilogue epi =>
                  ro <- imm32 "arith.muli" r op ;;
                  gi32 <- ib32 "arith.addi" ro pp ;;
                  ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                  chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                  outv <- wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi ;;
                  bd <- region (wcc_gstore c outv gi) ;;
                  emit (AsyncLocalIf (vreg ok) (snd bd))
              | WccStoreVolSlice phase_base plane epi_opt =>
                  outv <- (match epi_opt with
                           | None => ret v
                           | Some epi =>
                               ro <- imm32 "arith.muli" r op ;;
                               gi32 <- ib32 "arith.addi" ro pp ;;
                               ri <- i32_to_idx r ;; ppi <- i32_to_idx pp ;;
                               chi <- i32_to_idx ch ;; gi <- i32_to_idx gi32 ;;
                               wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v ri ppi chi gi
                           end) ;;
                  bd <- region (
                    ro <- imm32 "arith.muli" r plane ;;
                    w0 <- ib32 "arith.addi" ro pp ;;
                    addr32 <- imm32 "arith.addi" w0 phase_base ;;
                    addr <- i32_to_idx addr32 ;;
                    wcc_gstore c outv addr) ;;
                  emit (AsyncLocalIf (vreg ok) (snd bd))
              | _ => ret tt
              end)))
    end
  else
    mfor 2 (fun rh =>
      m <- (if Nat.eqb rh 0 then ret wr16g else imm "arith.addi" wr16g 8) ;;
      x <- ib "arith.addi" pb_h m ;;
      b <- imm "arith.divui" x op ;;
      pp <- imm "arith.remui" x op ;;
      bo <- imm "arith.muli" b oc ;;
      match wcc_store c with
      | WccStorePlain =>
          rbase <- ib "arith.addi" bo q2 ;;
          mfor (nregs / 4) (fun cg =>
            mfor 2 (fun e =>
              let off := 8 * cg + e in
              let i := 4 * cg + 2 * rh + e in
              let v := nth i vs 0 in
              r <- (if Nat.eqb off 0 then ret rbase else imm "arith.addi" rbase off) ;;
              ok <- cmp ULt idx r (wci_conv_rows iv) ;;
              bd <- region (
                ro <- imm "arith.muli" r op ;;
                gi <- ib "arith.addi" ro pp ;;
                wcc_gstore c v gi) ;;
              emit (AsyncLocalIf (vreg ok) (snd bd))))
      | WccStorePhase pitch top pl py px height width fold lazy_epi epi_opt =>
          qy <- imm "arith.divui" pp pitch ;;
          qx <- imm "arith.remui" pp pitch ;;
          loy <- cmpimm UGe qy top ;;
          lox <- cmpimm UGe qx pl ;;
          uy <- imm "arith.subi" qy top ;;
          ux <- imm "arith.subi" qx pl ;;
          dy <- imm "arith.muli" uy 2 ;;
          dx <- imm "arith.muli" ux 2 ;;
          y <- imm "arith.addi" dy py ;;
          hiy <- cmpimm ULt y height ;;
          hy <- bin "arith.andi" i1t loy hiy ;;
          mfor (nregs / 4) (fun cg =>
            mfor 2 (fun e =>
              let off := 8 * cg + e in
              let i := 4 * cg + 2 * rh + e in
              let v := nth i vs 0 in
              ch <- (if Nat.eqb off 0 then ret q2 else imm "arith.addi" q2 off) ;;
              r <- ib "arith.addi" bo ch ;;
              ok <- cmp ULt idx r (wci_conv_rows iv) ;;
              outv_pre <- (if lazy_epi then ret v
                           else match epi_opt with
                                | None => ret v
                                | Some epi =>
                                    ro <- imm "arith.muli" r op ;;
                                    gi <- ib "arith.addi" ro pp ;;
                                    wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi
                                end) ;;
              bd <- region (
                rx <- (if fold then
                         par <- imm "arith.remui" r 2 ;;
                         half <- imm "arith.divui" r 2 ;;
                         xc <- ib "arith.addi" dx par ;;
                         ret (half, xc)
                       else
                         xc <- imm "arith.addi" dx px ;;
                         ret (r, xc)) ;;
                let '(rout, xc) := rx in
                hix <- cmpimm ULt xc width ;;
                wx <- bin "arith.andi" i1t lox hix ;;
                live <- bin "arith.andi" i1t hy wx ;;
                bd2 <- region (
                  base <- imm "arith.muli" rout height ;;
                  r0 <- ib "arith.addi" base y ;;
                  off0 <- imm "arith.muli" r0 width ;;
                  addr <- ib "arith.addi" off0 xc ;;
                  outv <- (if lazy_epi then
                             match epi_opt with
                             | None => ret outv_pre
                             | Some epi =>
                                 ro <- imm "arith.muli" r op ;;
                                 gi <- ib "arith.addi" ro pp ;;
                                 wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) live v r pp ch gi
                             end
                           else ret outv_pre) ;;
                  wcc_gstore c outv addr) ;;
                emit (AsyncLocalIf (vreg live) (snd bd2))) ;;
              emit (AsyncLocalIf (vreg ok) (snd bd))))
      | _ =>
          mfor (nregs / 4) (fun cg =>
            mfor 2 (fun e =>
              let off := 8 * cg + e in
              let i := 4 * cg + 2 * rh + e in
              let v := nth i vs 0 in
              ch <- (if Nat.eqb off 0 then ret q2 else imm "arith.addi" q2 off) ;;
              r <- ib "arith.addi" bo ch ;;
              ok <- cmp ULt idx r (wci_conv_rows iv) ;;
              match wcc_store c with
              | WccStoreEpilogue epi =>
                  ro <- imm "arith.muli" r op ;;
                  gi <- ib "arith.addi" ro pp ;;
                  outv <- wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi ;;
                  bd <- region (wcc_gstore c outv gi) ;;
                  emit (AsyncLocalIf (vreg ok) (snd bd))
              | WccStoreNhwc width channels epi_opt =>
                  outv <- (match epi_opt with
                           | None => ret v
                           | Some epi =>
                               ro <- imm "arith.muli" r op ;;
                               gi <- ib "arith.addi" ro pp ;;
                               wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi
                           end) ;;
                  bd <- region (
                    img <- imm "arith.divui" r channels ;;
                    ch0 <- imm "arith.remui" r channels ;;
                    ib0 <- imm "arith.muli" img width ;;
                    pix <- ib "arith.addi" ib0 pp ;;
                    pb0 <- imm "arith.muli" pix channels ;;
                    addr <- ib "arith.addi" pb0 ch0 ;;
                    wcc_gstore c outv addr) ;;
                  emit (AsyncLocalIf (vreg ok) (snd bd))
              | WccStoreVolSlice phase_base plane epi_opt =>
                  outv <- (match epi_opt with
                           | None => ret v
                           | Some epi =>
                               ro <- imm "arith.muli" r op ;;
                               gi <- ib "arith.addi" ro pp ;;
                               wcc_epi_eval epi (wccv_lits cv) (wci_c0 iv) ok v r pp ch gi
                           end) ;;
                  bd <- region (
                    ro <- imm "arith.muli" r plane ;;
                    w0 <- ib "arith.addi" ro pp ;;
                    addr <- ib "arith.addi" w0 phase_base ;;
                    wcc_gstore c outv addr) ;;
                  emit (AsyncLocalIf (vreg ok) (snd bd))
              | _ => ret tt
              end))
      end).

Definition gen_wcc_half_stores (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (pb_h : nat) (vs : list nat) : M unit :=
  gen_wcc_half_stores_with c iv cv (wccv_wr16g cv) (wccv_q2 cv) pb_h vs.

(** Compact NDHWC volumetric store ([WgmmaCompactVolumePrinter.wcvc_stores]). *)
Definition gen_wcc_compact_vol_stores (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (wr16g q i2pb0 : nat) (vs0 vs1 : list nat) : M unit :=
  vstart <- ib "arith.addi" i2pb0 wr16g ;;
  vcol <- imm "arith.muli" q 2 ;;
  vbatch <- imm "arith.divui" i2pb0 16384 ;;
  vrow <- imm "arith.muli" vbatch 64 ;;
  vend <- imm "arith.addi" vrow 64 ;;
  vwhole <- cmp ULe idx vend (wcc_rows c) ;;
  let emit_pairs (whole : bool) : M unit :=
    mfor 2 (fun h =>
      let vs := if Nat.eqb h 0 then vs0 else vs1 in
      mfor 16 (fun pair =>
        let r0 := 2 * pair in
        let po := 64 * h + 8 * (pair mod 2) in
        let co := 8 * (pair / 2) in
        pos <- imm "arith.addi" vstart po ;;
        base <- imm "arith.muli" pos 64 ;;
        col <- imm "arith.addi" vcol co ;;
        dst <- ib "arith.addi" base col ;;
        let v0 := nth r0 vs 0 in
        let v1 := nth (S r0) vs 0 in
        if whole then
          tg <- epb_tag ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (wcc_o c) (wcc_oty c) (wcc_otext c) dst 8))
        else
          row0 <- ib "arith.addi" vrow col ;;
          row1 <- imm "arith.addi" row0 1 ;;
          dst1 <- imm "arith.addi" dst 1 ;;
          ok0 <- cmp ULt idx row0 (wcc_rows c) ;;
          bd0 <- region (wcc_gstore c v0 dst) ;;
          emit (AsyncLocalIf (vreg ok0) (snd bd0)) ;;;
          ok1 <- cmp ULt idx row1 (wcc_rows c) ;;
          bd1 <- region (wcc_gstore c v1 dst1) ;;
          emit (AsyncLocalIf (vreg ok1) (snd bd1)))) in
  tbd <- region (emit_pairs true) ;;
  ebd <- region (emit_pairs false) ;;
  emit (AsyncBranchIf (vreg vwhole) (snd tbd) (Some (snd ebd))).

(** Channel fold helpers ([wc_fold_store], [wc_foldg_store], [wc_folds_store]). *)
Definition wcc_fold_offset (u : nat) : nat := 8 * (u / 2) + u mod 2.
Definition wcc_fold_reg (r u : nat) : nat := 4 * (u / 2) + 2 * r + u mod 2.

Definition gen_wcc_fold_bfly (cv : wcc_cons_v) (dist acc idx_v : nat) : M (nat * nat) :=
  bits <- op1 "arith.bitcast" i32t [(acc, f32t)] [] ;;
  obits <- fresh ;; emit (AsyncNvvm (NvvmShflSyncBfly obits (wccv_wmask cv) bits dist (wccv_clamp cv))) ;;;
  ov <- op1 "arith.bitcast" f32t [(obits, i32t)] [] ;;
  oi <- fresh ;; emit (AsyncNvvm (NvvmShflSyncBfly oi (wccv_wmask cv) idx_v dist (wccv_clamp cv))) ;;;
  na <- op1 "arith.cmpf" i1t [(acc, f32t); (acc, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatUnordered))] ;;
  nb <- op1 "arith.cmpf" i1t [(ov, f32t); (ov, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatUnordered))] ;;
  lt <- op1 "arith.cmpf" i1t [(ov, f32t); (acc, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedGreater))] ;;
  le1 <- op1 "arith.cmpf" i1t [(acc, f32t); (ov, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] ;;
  le2 <- op1 "arith.cmpf" i1t [(ov, f32t); (acc, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] ;;
  eq <- bin "arith.andi" i1t le1 le2 ;;
  ile <- cmp ULe i32t idx_v oi ;;
  both <- bin "arith.andi" i1t na nb ;;
  tie <- bin "arith.ori" i1t eq both ;;
  tlo <- bin "arith.andi" i1t tie ile ;;
  nnb <- bin "arith.xori" i1t nb (wccv_true cv) ;;
  nan <- bin "arith.andi" i1t na nnb ;;
  first <- bin "arith.ori" i1t nan lt ;;
  take <- bin "arith.ori" i1t first tlo ;;
  nacc <- sel f32t take acc ov ;;
  nidx <- sel i32t take idx_v oi ;;
  ret (nacc, nidx).

Fixpoint gen_wcc_fold_slots (cv : wcc_cons_v) (r : nat) (vs biases : list nat) (bmask : nat)
    (us : list nat) (acc idx_v : nat) : M (nat * nat) :=
  match us with
  | [] => ret (acc, idx_v)
  | u :: rest =>
      let v := nth (wcc_fold_reg r u) vs 0 in
      let b := nth (u mod bmask) biases 0 in
      s <- op1 "arith.addf" f32t [(v, f32t); (b, f32t)] [] ;;
      w <- op1 "arith.mulf" f32t [(s, f32t); (wccv_fscale cv, f32t)] [] ;;
      o <- op1 "arith.cmpf" i1t [(acc, f32t); (acc, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] ;;
      k <- op1 "arith.cmpf" i1t [(acc, f32t); (w, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] ;;
      p <- sel f32t k acc w ;;
      a <- sel f32t o p acc ;;
      ku <- kconst i32t (Z.of_nat (wcc_fold_offset u + 1)) ;;
      pi <- sel i32t k idx_v ku ;;
      l <- sel i32t o pi idx_v ;;
      gen_wcc_fold_slots cv r vs biases bmask rest a l
  end.

Fixpoint gen_wcc_folds_chain (cv : wcc_cons_v) (es : list nat) (steps : list nat) (acc : nat) : M nat :=
  match steps with
  | [] => ret acc
  | i :: rest =>
      let j := i / 4 in
      let q := i mod 4 in
      h <- op1 "arith.addf" f32t [(acc, f32t); (nth (2 * j) es 0, f32t)] [] ;;
      g <- op1 "arith.addf" f32t [(h, f32t); (nth (2 * j + 1) es 0, f32t)] [] ;;
      w <- op1 "arith.bitcast" i32t [(g, f32t)] [] ;;
      o <- fresh ;;
      emit (AsyncNvvm (NvvmShflSyncIdx o (wccv_wmask cv) w (nth q (wccv_qs cv) 0) (wccv_seg cv))) ;;;
      c_next <- op1 "arith.bitcast" f32t [(o, i32t)] [] ;;
      gen_wcc_folds_chain cv es rest c_next
  end.

Definition gen_wcc_fold_stores (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (pb0 pb1 : nat) (vs0 vs1 : list nat)
    (bias_arg : nat) (bias_ty : normalized_type) (groups : nat) (is_sum : bool) : M unit :=
  let oc := wcc_oc c in
  let op := wcc_op c in
  let nslots := oc / 4 in
  let nbias := if Nat.eqb groups 2 then 16 else nslots in
  biases <- mmap (fun u =>
    bi <- imm "arith.addi" (wccv_q2 cv) (wcc_fold_offset u) ;;
    op1 "memref.load" f32t [(bias_arg, bias_ty); (bi, idx)] []) (seq 0 nbias) ;;
  mfor 2 (fun h =>
    let pb := if Nat.eqb h 0 then pb0 else pb1 in
    let vs := if Nat.eqb h 0 then vs0 else vs1 in
    mfor 2 (fun r =>
      m <- imm "arith.addi" (wccv_wr16g cv) (8 * r) ;;
      x <- ib "arith.addi" pb m ;;
      b <- imm "arith.divui" x op ;;
      pp <- imm "arith.remui" x op ;;
      ok <- cmp ULt idx b (wcc_rows c) ;;
      st <- bin "arith.andi" i1t (wccv_qlead cv) ok ;;
      if is_sum then
        es <- mmap (fun u =>
          let v := nth (wcc_fold_reg r u) vs 0 in
          let bv := nth u biases 0 in
          s <- op1 "arith.addf" f32t [(v, f32t); (bv, f32t)] [] ;;
          d <- op1 "arith.subf" f32t [(s, f32t); (wccv_fscale cv, f32t)] [] ;;
          t <- op1 "arith.mulf" f32t [(d, f32t); (wccv_flog2e cv, f32t)] [] ;;
          e <- fresh ;; emit (AsyncNvvm (NvvmHwEx2Approx e t)) ;;; ret e) (seq 0 nslots) ;;
        res <- gen_wcc_folds_chain cv es (seq 0 (oc / 2)) (wccv_fzero cv) ;;
        bd <- region (
          bo <- imm "arith.muli" b op ;;
          oi <- ib "arith.addi" bo pp ;;
          wcc_gstore c res oi) ;;
        emit (AsyncLocalIf (vreg st) (snd bd))
      else if Nat.eqb groups 2 then
        mfor 2 (fun a =>
          ai <- gen_wcc_fold_slots cv r vs biases 16 (map (fun i => 16 * a + i) (seq 0 16))
                  (wccv_finf cv) (wci_zero32 iv) ;;
          nz <- cmp Ne i32t (snd ai) (wci_zero32 iv) ;;
          lq <- bin "arith.addi" i32t (snd ai) (wccv_q2i cv) ;;
          ord <- sel i32t nz lq (wci_zero32 iv) ;;
          x1 <- gen_wcc_fold_bfly cv (wccv_w1 cv) (fst ai) ord ;;
          x2 <- gen_wcc_fold_bfly cv (wccv_w2 cv) (fst x1) (snd x1) ;;
          bd <- region (
            x2i <- ib "arith.addi" x x ;;
            oi <- (if Nat.eqb a 0 then ret x2i else imm "arith.addi" x2i 1) ;;
            wcc_gstore c (fst x2) oi) ;;
          emit (AsyncLocalIf (vreg st) (snd bd)))
      else
        ai <- gen_wcc_fold_slots cv r vs biases nslots (seq 0 nslots)
                (wccv_finf cv) (wci_zero32 iv) ;;
        nz <- cmp Ne i32t (snd ai) (wci_zero32 iv) ;;
        lq <- bin "arith.addi" i32t (snd ai) (wccv_q2i cv) ;;
        ord <- sel i32t nz lq (wci_zero32 iv) ;;
        x1 <- gen_wcc_fold_bfly cv (wccv_w1 cv) (fst ai) ord ;;
        x2 <- gen_wcc_fold_bfly cv (wccv_w2 cv) (fst x1) (snd x1) ;;
        bd <- region (
          bo <- imm "arith.muli" b op ;;
          oi <- ib "arith.addi" bo pp ;;
          wcc_gstore c (fst x2) oi) ;;
        emit (AsyncLocalIf (vreg st) (snd bd)))).

Definition gen_wcc_acc_read (oc grp acc_out : nat) : M (list nat) :=
  let nregs := oc / 2 in
  vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
  (match vs with
   | [] => ret tt
   | v0 :: vr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) oc grp v0 vr))
   end) ;;;
  ret vs.

Definition gen_wcc_tile_epi (c : wcc_cfg) (iv : wcc_init) (cv : wcc_cons_v)
    (ctiv i2tvalid0 i2pb0_0 i2pb1_0 acc0_out acc1_out : nat) : M unit :=
  let oc := wcc_oc c in
  if wcc_use_deferred_epi c then
    i2t2 <- imm "arith.muli" ctiv 2 ;;
    i2t <- ib "arith.addi" i2t2 (wccv_j cv) ;;
    i2tvalid <- cmp ULt idx i2t (wci_btiles iv) ;;
    bd <- region (
      i2pb0 <- imm "arith.muli" i2t 128 ;;
      i2pb1 <- imm "arith.addi" i2pb0 64 ;;
      ln <- gen_wcc_epi_lane (wci_tid iv) ;;
      let '(wr16g, _, q2) := ln in
      vs0 <- gen_wcc_acc_read oc (wcc_grp0 c) acc0_out ;;
      gen_wcc_half_stores_with c iv cv wr16g q2 i2pb0 vs0 ;;;
      vs1 <- gen_wcc_acc_read oc (wcc_grp1 c) acc1_out ;;
      gen_wcc_half_stores_with c iv cv wr16g q2 i2pb1 vs1) ;;
    emit (AsyncBranchIf (vreg i2tvalid) (snd bd) None)
  else
    vs0 <- gen_wcc_acc_read oc (wcc_grp0 c) acc0_out ;;
    vs1 <- gen_wcc_acc_read oc (wcc_grp1 c) acc1_out ;;
    bd <- region (
      match wcc_store c with
      | WccStoreCompactVol =>
          gen_wcc_compact_vol_stores c iv cv (wccv_wr16g cv) (wccv_q cv) i2pb0_0 vs0 vs1
      | WccStoreFold bias_arg bias_ty _ groups is_sum =>
          gen_wcc_fold_stores c iv cv i2pb0_0 i2pb1_0 vs0 vs1 bias_arg bias_ty groups is_sum
      | _ =>
          gen_wcc_half_stores_orig c iv cv i2pb0_0 vs0 ;;;
          gen_wcc_half_stores_orig c iv cv i2pb1_0 vs1
      end) ;;
    emit (AsyncBranchIf (vreg i2tvalid0) (snd bd) None).

(** ** Assemble the [pckernel] *)

Definition gen_wcc_kernel (c : wcc_cfg) : M pckernel :=
  ini <- region (gen_wcc_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (gen_wcc_prod_pre c) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wcc_prod_tile c iv pv ptiv) ;;
  let pt := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wcc_prod_chunk c iv pk) ;;
  let pc := fst pmid in
  let tmas := wcc_prod_tma_ops c iv pv pt pc in
  (* Consumer *)
  cpre <- region (gen_wcc_cons_pre_core (wcc_use_deferred_epi c) c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (
    coords <- (if wcc_use_deferred_epi c then
                 ret (0, 0, 0)
               else
                 i2t2 <- imm "arith.muli" ctiv 2 ;;
                 i2t <- ib "arith.addi" i2t2 (wccv_j cv) ;;
                 i2tvalid <- cmp ULt idx i2t (wci_btiles iv) ;;
                 i2pb0 <- imm "arith.muli" i2t 128 ;;
                 i2pb1 <- imm "arith.addi" i2pb0 64 ;;
                 ret (i2tvalid, i2pb0, i2pb1)) ;;
    let '(i2tvalid, i2pb0, i2pb1) := coords in
    acc0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) (wcc_oc c) (wcc_grp0 c))) ;;;
    acc1 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc1) (wcc_oc c) (wcc_grp1 c))) ;;;
    ret (i2tvalid, i2pb0, i2pb1, acc0, acc1)) ;;
  let '(i2tvalid, i2pb0, i2pb1, acc0, acc1) := fst ctile in
  ck <- fresh ;;
  acc0_arg <- fresh ;; acc0_out <- fresh ;;
  acc1_arg <- fresh ;; acc1_out <- fresh ;;
  iss <- region (gen_wcc_iss c iv cv acc0_arg acc1_arg) ;;
  let '(acc0_next, acc1_next) := fst iss in
  cmid <- region (
    pend <- cmp Ne idx ck (wci_c0 iv) ;;
    ret pend) ;;
  let pend := fst cmid in
  cepi <- region (gen_wcc_tile_epi c iv cv ctiv i2tvalid i2pb0 i2pb1 acc0_out acc1_out) ;;
  ret (mk_pckernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         0 0
         (vreg ctiv) (vreg ptiv)
         (vreg (wci_bid iv)) (vreg (wci_stiles iv)) (vreg (wci_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wci_chunks iv)) (vreg (wci_ticks iv))
         "%pc_prod_par"%string "%pc_cons_par"%string
         "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string (wcc_tx_bytes c)
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip
         (snd cpre) (snd ctile)
         [LaWgAcc (vreg acc0_arg) (vreg acc0) (vreg acc0_next) (vreg acc0_out) (wcc_oc c) (wcc_grp0 c);
          LaWgAcc (vreg acc1_arg) (vreg acc1) (vreg acc1_next) (vreg acc1_out) (wcc_oc c) (wcc_grp1 c)]
         AsyncSkip AsyncSkip (snd iss) (snd cmid) (vreg pend) (vreg pend)
         (snd cepi) AsyncSkip AsyncSkip).

Definition wcc_kernel (c : wcc_cfg) : pckernel :=
  fst (gen_wcc_kernel c (mk_gst (S (wcc_grp1 c)) [])).

(** ** Gate, soundness theorem, and printed body *)

Definition wcc_prog (c : wcc_cfg) (k : pckernel) : async_mlir_stmt :=
  pck_prog wcc_n_cons (wcc_ns c) false true k.

Definition wcc_uc (c : wcc_cfg) (k : pckernel) : list string :=
  stmt_branch_conds (wcc_prog c k).

Definition wcc_gate (c : wcc_cfg) (k : pckernel) : bool :=
  pck_gate (wcc_rs_spec c) wcc_n_cons wcc_prod_threads (wcc_ns c) false true
    wcc_ob [wcc_grp0 c; wcc_grp1 c] (wcc_uc c k) (wcc_sig_args c) (wcc_plan c) k.

Definition wcc_rp (c : wcc_cfg) : pc_ring_params :=
  pck_rp (wcc_rs_spec c) wcc_n_cons wcc_prod_threads (wcc_ns c) false true
    wcc_ob [wcc_grp0 c; wcc_grp1 c].

Definition wcc_trace (c : wcc_cfg) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckernel)
    : role_progs :=
  pck_trace (wcc_rs_spec c) wcc_n_cons wcc_prod_threads (wcc_ns c) false true
    wcc_ob [wcc_grp0 c; wcc_grp1 c] bo tc T C k.

Theorem wcc_gate_sound : forall c k,
  wcc_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C k).
Proof.
  intros c k H bo tc T C HC.
  exact (pck_gate_sound (wcc_rs_spec c) wcc_n_cons wcc_prod_threads (wcc_ns c) false true
           wcc_ob [wcc_grp0 c; wcc_grp1 c] (wcc_uc c k) (wcc_sig_args c) (wcc_plan c) k H bo tc T C HC).
Qed.

Definition wcc_chunk_loop_attr (c : wcc_cfg) (k : pckernel) (iv : string) : string :=
  if String.eqb iv (pck_ck k) || ((wcc_nch c <=? 2) && String.eqb iv (pck_pk k)) then
    " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
  else ""%string.

(** Bounded 32-bit ring-index printer for non-power-of-two ring depths ([R = 5]) when the
    output tensor extent (< 2^30) and chunk count (<= 2048) guarantee [stiles * chunks < 2^31],
    so every ring counter fits strictly in unsigned [i32] without high-word folding. *)
Definition wcc_ring_i32_ok (c : wcc_cfg) : bool :=
  let R := wcc_ns c in
  negb (Nat.eqb (Nat.land R (R - 1)) 0) && Nat.ltb R 65536 &&
  match wcc_out_extent_z (wcc_oty c) with
  | Some ext => ((ext <? 1073741824)%Z && (wcc_nch c <=? 2048))%bool
  | None => false
  end.

Fixpoint wcc_print_ix32 (ind iv nm : string) (e : ix_expr) : string :=
  match e with
  | IxIv =>
      (ind ++ nm ++ "_z = arith.constant 0 : index" ++ knl ++
       ind ++ nm ++ " = arith.addi " ++ iv ++ ", " ++ nm ++ "_z : index" ++ knl)%string
  | IxConst n =>
      (ind ++ nm ++ " = arith.constant " ++ nvvm_nat n ++ " : index" ++ knl)%string
  | IxAdd a b =>
      (wcc_print_ix32 ind iv (nm ++ "_a")%string a ++ wcc_print_ix32 ind iv (nm ++ "_b")%string b ++
       ind ++ nm ++ " = arith.addi " ++ nm ++ "_a, " ++ nm ++ "_b : index" ++ knl)%string
  | IxMod a d =>
      match d, a with
      | 2, IxAdd (IxDiv IxIv d0) (IxConst f) =>
          if negb (Nat.eqb (Nat.land d0 (d0 - 1)) 0) && Nat.ltb d0 65536 then
            (ind ++ nm ++ "_l32 = arith.index_cast " ++ iv ++ " : index to i32" ++ knl ++
             ind ++ nm ++ "_d32 = arith.constant " ++ nvvm_nat d0 ++ " : i32" ++ knl ++
             ind ++ nm ++ "_ql = arith.divui " ++ nm ++ "_l32, " ++ nm ++ "_d32 : i32" ++ knl ++
             ind ++ nm ++ "_c1 = arith.constant 1 : i32" ++ knl ++
             (if Nat.odd f then
                ind ++ nm ++ "_p2 = arith.xori " ++ nm ++ "_ql, " ++ nm ++ "_c1 : i32" ++ knl ++
                ind ++ nm ++ "_r = arith.andi " ++ nm ++ "_p2, " ++ nm ++ "_c1 : i32" ++ knl
              else
                ind ++ nm ++ "_r = arith.andi " ++ nm ++ "_ql, " ++ nm ++ "_c1 : i32" ++ knl) ++
             ind ++ nm ++ " = arith.index_castui " ++ nm ++ "_r : i32 to index" ++ knl)%string
          else
            (wcc_print_ix32 ind iv (nm ++ "_a")%string a ++
             ind ++ nm ++ "_d = arith.constant 2 : index" ++ knl ++
             ind ++ nm ++ " = arith.remui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl)%string
      | _, _ =>
          (wcc_print_ix32 ind iv (nm ++ "_a")%string a ++
           if negb (Nat.eqb (Nat.land d (d - 1)) 0) && Nat.ltb d 65536 then
             ind ++ nm ++ "_l32 = arith.index_cast " ++ nm ++ "_a : index to i32" ++ knl ++
             ind ++ nm ++ "_d32 = arith.constant " ++ nvvm_nat d ++ " : i32" ++ knl ++
             ind ++ nm ++ "_r = arith.remui " ++ nm ++ "_l32, " ++ nm ++ "_d32 : i32" ++ knl ++
             ind ++ nm ++ " = arith.index_castui " ++ nm ++ "_r : i32 to index" ++ knl
           else
             ind ++ nm ++ "_d = arith.constant " ++ nvvm_nat d ++ " : index" ++ knl ++
             ind ++ nm ++ " = arith.remui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl)%string
      end
  | IxDiv a d =>
      (wcc_print_ix32 ind iv (nm ++ "_a")%string a ++
       ind ++ nm ++ "_d = arith.constant " ++ nvvm_nat d ++ " : index" ++ knl ++
       ind ++ nm ++ " = arith.divui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl)%string
  end.

Definition wcc_print_ix32_i64 (ind iv nm : string) (e : ix_expr) : string :=
  (wcc_print_ix32 ind iv (nm ++ "_ix")%string e ++
   ind ++ nm ++ "_i64 = arith.index_cast " ++ nm ++ "_ix : index to i64" ++ knl)%string.

Definition wcc_print_slot_def32 (rs : ring_spec) (ind : string) (ctx : option string)
    (r : smem_slot_ref) (desc : bool) : string :=
  if desc then print_slot_def rs ind ctx r true else
  let n := kslot ctx r in
  (wcc_print_ix32_i64 ind (ctx_iv ctx) n (ext_local_ix rs ctx r) ++
   ind ++ n ++ "_pos = arith.muli " ++ n ++ "_i64, " ++ ext_sb r.(ssr_buf) ++ " : i64" ++ knl ++
   ind ++ n ++ "_off = arith.addi " ++ n ++ "_pos, " ++ ext_rb r.(ssr_buf) ++ " : i64" ++ knl ++
   ind ++ n ++ " = llvm.getelementptr %kc_smem_base[" ++ n ++
     "_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ knl ++
   ind ++ kslot_cl ctx r ++ " = llvm.addrspacecast " ++ n ++
     " : !llvm.ptr<3> to !llvm.ptr<7>" ++ knl)%string.

Definition wcc_print_mbar_def32 (rs : ring_spec) (ind : string) (ctx : option string)
    (m : mbar_ref) : string :=
  let n := kmbar ctx m in
  (wcc_print_ix32_i64 ind (ctx_iv ctx) n (mbar_ix rs ctx m) ++
   ind ++ n ++ " = llvm.getelementptr %kc_mbar_base[" ++ n ++
     "_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i64" ++ knl)%string.

Definition wcc_print_ref_defs32 (rs : ring_spec) (ind : string) (ctx : option string)
    (s : async_mlir_stmt) : string :=
  (String.concat ""%string (map (fun x => wcc_print_slot_def32 rs ind ctx (fst (snd x)) (snd (snd x)))
                                (ctx_slot_refs ctx s)) ++
   String.concat ""%string (map (fun x => wcc_print_mbar_def32 rs ind ctx (snd x))
                                (ctx_mbar_refs ctx s)))%string.

Definition wcc_op_pre32 (rs : ring_spec) (k : pckernel) (ind : string) (ctx : option string)
    (op : nvvm_op) : string :=
  match op with
  | NvvmMbarTryWaitParity m par _ =>
      (wcc_print_ix32 ind (ctx_iv ctx) (par ++ "_ix")%string (parity_ix rs ctx m) ++
       ind ++ par ++ " = arith.index_cast " ++ par ++ "_ix : index to i32" ++ knl)%string
  | NvvmMbarArriveStage dst_tok m stage_off _ =>
      let eff_ctx := if String.eqb dst_tok (pck_last_tok k) then Some (pck_cg k ++ "_out")%string else ctx in
      (wcc_print_ix32_i64 ind (ctx_iv eff_ctx) (dst_tok ++ "_mp")%string
         (IxAdd (IxConst m.(mr_id)) (IxMod (IxAdd IxIv (IxConst stage_off)) (rs_mbar_depth rs))) ++
       ind ++ dst_tok ++ "_mp = llvm.getelementptr %kc_mbar_base[" ++ dst_tok ++
         "_mp_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i64" ++ knl)%string
  | _ => ""%string
  end.

Definition wcc_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wcc_cfg) (ind : string) (k : pckernel) : string :=
  if wcc_ring_i32_ok c then
    let rs := wcc_rs_spec c in
    let prog := pck_print_prog wcc_n_cons (wcc_ns c) false true k in
    let vp := ext_validator_prog (pck_prog wcc_n_cons (wcc_ns c) false true k) in
    let h := ext_kernel_hook rp rt rs in
    let hk := mk_async_print_hook (aph_slot h) (aph_slot_cl h) (aph_mbar h)
                (wcc_op_pre32 rs k)
                (fun ind' k' body => match async_inner_counter body with
                                     | Some _ => ""%string
                                     | None => wcc_print_ref_defs32 rs ind' (Some k') body
                                     end)
                (aph_prim h) (aph_ty h) (aph_elem_gep h) in
    (ext_preamble rs (pck_threads wcc_n_cons wcc_prod_threads) (wcc_plan c) ind vp prog ++
     print_async_mlir_stmt_with_la (wcc_chunk_loop_attr c k) hk None ind prog)%string
  else
    pck_print_body_la (wcc_rs_spec c) wcc_n_cons wcc_prod_threads (wcc_ns c) false true
      (wcc_chunk_loop_attr c k) rp rt (wcc_plan c) ind k.
