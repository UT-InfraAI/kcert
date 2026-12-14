(** * Async-sync-proved composites for [core/WgmmaConvSplitK.v] sync-SMEM kernels (KCert #1706 Wave 4)

    Covers both [gpu.barrier] + dynamic-SMEM kernels in [core/WgmmaConvSplitK.v]:
    1. [cta.norm/nhwc_bn_stats] ([wbnc_*]): 1 CTA per 4 channels, 16-byte
       [NvvmGlobalVecLoad]/[NvvmGlobalVecStore], channel-striped 4-slot ping-pong
       SMEM tree reduction (0 bank conflicts, zero WAR conflict, final [s=1] step
       folded in registers -> cuts [BAR.SYNC] from [1 + log2(blk)] to [log2(blk)]).
    2. [cta.norm/krsc_pack] ([wkrscc_*]): 128-thread coalesced OIHW -> KRSC weight
       transpose with [k]-outer SMEM bands batched into one [NvvmSmemStoreN] and
       1 [gpu.barrier] (0 bank conflicts for odd [taps], matching legacy's 1 barrier). *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingValue
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers WgmmaRnaDirectComposite.
Import ListNotations.
Local Open Scope nat_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** 1. [cta.norm/nhwc_bn_stats] *)

Definition wbnc_slots : nat := 4.
Definition wbnc_one_f : Z := 1065353216%Z. (* 0x3F800000 = 1.0f *)

Definition wbnc_sig (d c : Z) : list (string * string) :=
  let x_ty := ssh_f32_memref_text (d * c)%Z in
  let c_ty := ssh_f32_memref_text c in
  [("%v0"%string, x_ty); ("%v1"%string, c_ty); ("%v2"%string, c_ty);
   ("%v3"%string, c_ty); ("%v4"%string, c_ty); ("%v5"%string, c_ty);
   ("%v6"%string, "index"%string)].

Definition wbnc_plan (blk : nat) : smem_plan :=
  let slot_b := 16 * blk in
  mk_smem_plan
    [mk_smem_region 0 0 slot_b;
     mk_smem_region 1 slot_b slot_b;
     mk_smem_region 2 (2 * slot_b) slot_b;
     mk_smem_region 3 (3 * slot_b) slot_b]
    (4 * slot_b)
    (4 * slot_b + 1024).

Definition wbnc_tree_strides (blk : nat) : list nat :=
  if Nat.eqb blk 256 then [128; 64; 32; 16; 8; 4; 2]
  else if Nat.eqb blk 128 then [64; 32; 16; 8; 4; 2]
  else [32; 16; 8; 4; 2].

Definition wbnc_store_vec4 (buf blk toff64 v0 v1 v2 v3 : nat) : M unit :=
  let band := 4 * blk in
  ssh_smem_store_f32_batch buf
    [(v0, 0, band, toff64);
     (v1, band, band, toff64);
     (v2, 2 * band, band, toff64);
     (v3, 3 * band, band, toff64)].

Definition wbnc_load_vec4 (buf blk off64 : nat) : M (nat * nat * nat * nat) :=
  let band := 4 * blk in
  v0 <- ssh_smem_load_f32_at buf 0 band off64 ;;
  v1 <- ssh_smem_load_f32_at buf band band off64 ;;
  v2 <- ssh_smem_load_f32_at buf (2 * band) band off64 ;;
  v3 <- ssh_smem_load_f32_at buf (3 * band) band off64 ;;
  ret (v0, v1, v2, v3).

Fixpoint wbnc_gen_tree (blk tid c4 c_mask toff64 : nat)
    (src_sum src_sq dst_sum dst_sq : nat) (strides : list nat) : M (nat * nat) :=
  match strides with
  | [] => ret (src_sum, src_sq)
  | s :: rest =>
      cs <- kidx s ;;
      t_plus_s <- ib "arith.addi" tid cs ;;
      t_peer <- ib "arith.andi" t_plus_s c_mask ;;
      o1 <- ssh_idx_to_boff64 c4 t_peer ;;
      va0 <- wbnc_load_vec4 src_sum blk toff64 ;;
      va1 <- wbnc_load_vec4 src_sum blk o1 ;;
      let '(((a00, a01), a02), a03) := va0 in
      let '(((a10, a11), a12), a13) := va1 in
      s0 <- bin "arith.addf" f32t a00 a10 ;;
      s1 <- bin "arith.addf" f32t a01 a11 ;;
      s2 <- bin "arith.addf" f32t a02 a12 ;;
      s3 <- bin "arith.addf" f32t a03 a13 ;;
      wbnc_store_vec4 dst_sum blk toff64 s0 s1 s2 s3 ;;;
      vb0 <- wbnc_load_vec4 src_sq blk toff64 ;;
      vb1 <- wbnc_load_vec4 src_sq blk o1 ;;
      let '(((b00, b01), b02), b03) := vb0 in
      let '(((b10, b11), b12), b13) := vb1 in
      q0 <- bin "arith.addf" f32t b00 b10 ;;
      q1 <- bin "arith.addf" f32t b01 b11 ;;
      q2 <- bin "arith.addf" f32t b02 b12 ;;
      q3 <- bin "arith.addf" f32t b03 b13 ;;
      wbnc_store_vec4 dst_sq blk toff64 q0 q1 q2 q3 ;;;
      emit (AsyncBarrier 0%N) ;;;
      wbnc_gen_tree blk tid c4 c_mask toff64 dst_sum dst_sq src_sum src_sq rest
  end.

Definition wbnc_finish_lane (ct tot tot2 invd eps mom omm bes onef rm0 rv0 : nat)
    : M (nat * nat * nat * nat * nat) :=
  delta <- bin "arith.mulf" f32t tot invd ;;
  mean <- bin "arith.addf" f32t ct delta ;;
  m2 <- bin "arith.mulf" f32t tot2 invd ;;
  d2 <- bin "arith.mulf" f32t delta delta ;;
  var <- bin "arith.subf" f32t m2 d2 ;;
  ve <- bin "arith.addf" f32t var eps ;;
  rt <- op1 "math.sqrt" f32t [(ve, f32t)] [] ;;
  invstd <- bin "arith.divf" f32t onef rt ;;
  rm1 <- bin "arith.mulf" f32t omm rm0 ;;
  rm2 <- bin "arith.mulf" f32t mom mean ;;
  rm3 <- bin "arith.addf" f32t rm1 rm2 ;;
  uvar <- bin "arith.mulf" f32t var bes ;;
  rv1 <- bin "arith.mulf" f32t omm rv0 ;;
  rv2 <- bin "arith.mulf" f32t mom uvar ;;
  rv3 <- bin "arith.addf" f32t rv1 rv2 ;;
  ret (mean, invstd, var, rm3, rv3).

Definition wbnc_gen (d c : Z) (blk : nat)
    (inv_d_hex eps_hex mom_hex omm_hex bessel_hex : string) : M unit :=
  let dc := (d * c)%Z in
  c0 <- kidx 0 ;;
  c4 <- kidx 4 ;;
  c_d <- kconst idx d ;;
  c_c <- kconst idx c ;;
  c_blk <- kidx blk ;;
  c_bm1 <- kidx (blk - 1) ;;
  z64 <- kconst i64t 0%Z ;;
  f64 <- kconst i64t 4%Z ;;
  zf <- kf32z ;;
  onef <- ssh_kf32w wbnc_one_f ;;
  invd <- ssh_kf32w (ssh_parse_hex32 inv_d_hex) ;;
  eps <- ssh_kf32w (ssh_parse_hex32 eps_hex) ;;
  mom <- ssh_kf32w (ssh_parse_hex32 mom_hex) ;;
  omm <- ssh_kf32w (ssh_parse_hex32 omm_hex) ;;
  bes <- ssh_kf32w (ssh_parse_hex32 bessel_hex) ;;
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  ch0 <- ib "arith.muli" bid c4 ;;
  toff64 <- ssh_idx_to_boff64 c4 tid ;;
  cts <- ssh_gvec_load4 0 dc ch0 ;;
  let '(((ct0, ct1), ct2), ct3) := cts in
  (* Exact per-thread trip count for k = tid, tid + blk, ... < d *)
  has_any <- cmp ULt idx tid c_d ;;
  diff_raw <- ib "arith.subi" c_d tid ;;
  diff <- sel idx has_any diff_raw c0 ;;
  diff_p <- ib "arith.addi" diff c_bm1 ;;
  trips_raw <- ib "arith.divui" diff_p c_blk ;;
  trips <- sel idx has_any trips_raw c0 ;;
  iv <- fresh ;;
  a0 <- fresh ;; a1 <- fresh ;; a2 <- fresh ;; a3 <- fresh ;;
  b0 <- fresh ;; b1 <- fresh ;; b2 <- fresh ;; b3 <- fresh ;;
  oa0 <- fresh ;; oa1 <- fresh ;; oa2 <- fresh ;; oa3 <- fresh ;;
  ob0 <- fresh ;; ob1 <- fresh ;; ob2 <- fresh ;; ob3 <- fresh ;;
  rb_k <- region (
    iblk <- ib "arith.muli" iv c_blk ;;
    k <- ib "arith.addi" tid iblk ;;
    kc <- ib "arith.muli" k c_c ;;
    addr <- ib "arith.addi" kc ch0 ;;
    vs <- ssh_gvec_load4 0 dc addr ;;
    let '(((v0, v1), v2), v3) := vs in
    d0 <- bin "arith.subf" f32t v0 ct0 ;; sq0 <- bin "arith.mulf" f32t d0 d0 ;;
    na0 <- bin "arith.addf" f32t a0 d0 ;; nb0 <- bin "arith.addf" f32t b0 sq0 ;;
    d1 <- bin "arith.subf" f32t v1 ct1 ;; sq1 <- bin "arith.mulf" f32t d1 d1 ;;
    na1 <- bin "arith.addf" f32t a1 d1 ;; nb1 <- bin "arith.addf" f32t b1 sq1 ;;
    d2 <- bin "arith.subf" f32t v2 ct2 ;; sq2 <- bin "arith.mulf" f32t d2 d2 ;;
    na2 <- bin "arith.addf" f32t a2 d2 ;; nb2 <- bin "arith.addf" f32t b2 sq2 ;;
    d3 <- bin "arith.subf" f32t v3 ct3 ;; sq3 <- bin "arith.mulf" f32t d3 d3 ;;
    na3 <- bin "arith.addf" f32t a3 d3 ;; nb3 <- bin "arith.addf" f32t b3 sq3 ;;
    ret (na0, na1, na2, na3, nb0, nb1, nb2, nb3)
  ) ;;
  let '((((((((na0, na1), na2), na3), nb0), nb1), nb2), nb3), body_k) := rb_k in
  emit (AsyncFor (async_ssa iv) "%c0"%string (async_ssa trips) "%c1"%string
                 [LaAcc a0 zf na0 oa0 f32t; LaAcc a1 zf na1 oa1 f32t;
                  LaAcc a2 zf na2 oa2 f32t; LaAcc a3 zf na3 oa3 f32t;
                  LaAcc b0 zf nb0 ob0 f32t; LaAcc b1 zf nb1 ob1 f32t;
                  LaAcc b2 zf nb2 ob2 f32t; LaAcc b3 zf nb3 ob3 f32t] body_k) ;;;
  wbnc_store_vec4 0 blk toff64 oa0 oa1 oa2 oa3 ;;;
  wbnc_store_vec4 1 blk toff64 ob0 ob1 ob2 ob3 ;;;
  emit (AsyncBarrier 0%N) ;;;
  fin_bufs <- wbnc_gen_tree blk tid c4 c_bm1 toff64 0 1 2 3 (wbnc_tree_strides blk) ;;
  let '(fsum, fsq) := fin_bufs in
  (* Final s = 1 fold directly from SMEM into registers (saves 1 barrier!) *)
  vs0 <- wbnc_load_vec4 fsum blk z64 ;;
  vs1 <- wbnc_load_vec4 fsum blk f64 ;;
  let '(((s00, s01), s02), s03) := vs0 in
  let '(((s10, s11), s12), s13) := vs1 in
  tot0 <- bin "arith.addf" f32t s00 s10 ;;
  tot1 <- bin "arith.addf" f32t s01 s11 ;;
  tot2 <- bin "arith.addf" f32t s02 s12 ;;
  tot3 <- bin "arith.addf" f32t s03 s13 ;;
  vq0 <- wbnc_load_vec4 fsq blk z64 ;;
  vq1 <- wbnc_load_vec4 fsq blk f64 ;;
  let '(((q00, q01), q02), q03) := vq0 in
  let '(((q10, q11), q12), q13) := vq1 in
  tot20 <- bin "arith.addf" f32t q00 q10 ;;
  tot21 <- bin "arith.addf" f32t q01 q11 ;;
  tot22 <- bin "arith.addf" f32t q02 q12 ;;
  tot23 <- bin "arith.addf" f32t q03 q13 ;;
  is0 <- cmp Eq idx tid c0 ;;
  rb_fin <- region (
    rms <- ssh_gvec_load4 4 c ch0 ;;
    let '(((rm0, rm1), rm2), rm3) := rms in
    rvs <- ssh_gvec_load4 5 c ch0 ;;
    let '(((rv0, rv1), rv2), rv3) := rvs in
    l0 <- wbnc_finish_lane ct0 tot0 tot20 invd eps mom omm bes onef rm0 rv0 ;;
    l1 <- wbnc_finish_lane ct1 tot1 tot21 invd eps mom omm bes onef rm1 rv1 ;;
    l2 <- wbnc_finish_lane ct2 tot2 tot22 invd eps mom omm bes onef rm2 rv2 ;;
    l3 <- wbnc_finish_lane ct3 tot3 tot23 invd eps mom omm bes onef rm3 rv3 ;;
    let '((((mn0, iv0), vr0), nrm0), nrv0) := l0 in
    let '((((mn1, iv1), vr1), nrm1), nrv1) := l1 in
    let '((((mn2, iv2), vr2), nrm2), nrv2) := l2 in
    let '((((mn3, iv3), vr3), nrm3), nrv3) := l3 in
    ssh_gvec_store4 [mn0; mn1; mn2; mn3] 1 c ch0 ;;;
    ssh_gvec_store4 [iv0; iv1; iv2; iv3] 2 c ch0 ;;;
    ssh_gvec_store4 [vr0; vr1; vr2; vr3] 3 c ch0 ;;;
    ssh_gvec_store4 [nrm0; nrm1; nrm2; nrm3] 4 c ch0 ;;;
    ssh_gvec_store4 [nrv0; nrv1; nrv2; nrv3] 5 c ch0
  ) ;;
  let '(_, body_fin) := rb_fin in
  emit (AsyncLocalIf (async_ssa is0) body_fin).

Definition wbnc_prog (d c : Z) (blk : nat)
    (inv_d_hex eps_hex mom_hex omm_hex bessel_hex : string) : async_mlir_stmt :=
  let '(_, st) := wbnc_gen d c blk inv_d_hex eps_hex mom_hex omm_hex bessel_hex (mk_gst 7 []) in
  seq_rev (g_out st).

Definition wbnc_gate (d c : Z) (blk : nat) (prog : async_mlir_stmt) : bool :=
  (1 <? d)%Z && (0 <? c)%Z && Z.eqb (Z.modulo c 4) 0 &&
  (Nat.eqb blk 64 || Nat.eqb blk 128 || Nat.eqb blk 256) &&
  bk_gate wbnc_slots blk [] (wbnc_sig d c) (wbnc_plan blk) prog.

Theorem wbnc_gate_one_role : forall d c blk prog,
  wbnc_gate d c blk prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g wbnc_slots blk) (solo (bk_trace blk bo tc prog)) /\
    thread_settled (bk_trace blk bo tc prog).
Proof.
  intros d c blk prog H bo tc.
  unfold wbnc_gate in H. repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role wbnc_slots blk [] (wbnc_sig d c) (wbnc_plan blk) prog H0 bo tc).
Qed.

(** ** 2. [cta.norm/krsc_pack] *)

Definition wkrscc_workers : nat := 128.
Definition wkrscc_slots : nat := 1.

Definition wkrscc_total_z (oc ic taps : nat) : Z :=
  (Z.of_N (nvvm_bin oc oc) * Z.of_N (nvvm_bin ic ic) * Z.of_N (nvvm_bin taps taps))%Z.

Definition wkrscc_sig (oc ic taps : nat) : list (string * string) :=
  let w_ty := ssh_f32_memref_text (wkrscc_total_z oc ic taps) in
  [("%v0"%string, w_ty); ("%v1"%string, w_ty)].

Definition wkrscc_plan (taps : nat) : smem_plan :=
  let bytes := 512 * taps in
  mk_smem_plan [mk_smem_region 0 0 bytes] bytes (bytes + 1024).

Fixpoint wkrscc_gen_loads (w_ty : normalized_type) (inb lane toff64 k rem : nat)
    : M (list (nat * nat * nat * nat)) :=
  match rem with
  | 0 => ret []
  | S rem' =>
      k32 <- kidx (k * 32) ;;
      off <- ib "arith.addi" k32 lane ;;
      ia <- ib "arith.addi" inb off ;;
      v <- ssh_fload 0 w_ty ia ;;
      rest <- wkrscc_gen_loads w_ty inb lane toff64 (S k) rem' ;;
      ret ((v, k * 512, 512, toff64) :: rest)
  end.

Definition wkrscc_gen (oc ic taps : nat) : M unit :=
  let n_ic := ic / 32 in
  let w_ty := ssh_f32_memref_ty (wkrscc_total_z oc ic taps) in
  let smem_bytes := 512 * taps in
  c4 <- kidx 4 ;;
  c32 <- kidx 32 ;;
  c128 <- kidx 128 ;;
  c_ic <- kidx ic ;;
  c_taps <- kidx taps ;;
  c_nic <- kidx n_ic ;;
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  warp <- ib "arith.divui" tid c32 ;;
  lane <- ib "arith.remui" tid c32 ;;
  b4 <- ib "arith.muli" bid c4 ;;
  tile <- ib "arith.addi" b4 warp ;;
  o <- ib "arith.divui" tile c_nic ;;
  it <- ib "arith.remui" tile c_nic ;;
  ic0 <- ib "arith.muli" it c32 ;;
  oic <- ib "arith.muli" o c_ic ;;
  oic0 <- ib "arith.addi" oic ic0 ;;
  inb <- ib "arith.muli" oic0 c_taps ;;
  ot <- ib "arith.muli" o c_taps ;;
  lt <- ib "arith.muli" lane c_taps ;;
  w32 <- ib "arith.muli" warp c32 ;;
  toff64 <- ssh_idx_to_boff64 c4 tid ;;
  (* Phase 1: coalesced LDG.32 across k = 0..taps-1, batched into ONE NvvmSmemStoreN *)
  items <- wkrscc_gen_loads w_ty inb lane toff64 0 taps ;;
  ssh_smem_store_f32_batch 0 items ;;;
  emit (AsyncBarrier 0%N) ;;;
  (* Phase 2: transposed SMEM read (k-outer layout) + coalesced STG.32 *)
  ti <- fresh ;;
  rb_st <- region (
    pos <- ib "arith.addi" lt ti ;;
    kr <- ib "arith.divui" pos c32 ;;
    lr <- ib "arith.remui" pos c32 ;;
    k128 <- ib "arith.muli" kr c128 ;;
    kw <- ib "arith.addi" k128 w32 ;;
    sr <- ib "arith.addi" kw lr ;;
    sro64 <- ssh_idx_to_boff64 c4 sr ;;
    sv <- ssh_smem_load_f32 0 smem_bytes sro64 ;;
    ott <- ib "arith.addi" ot ti ;;
    ob <- ib "arith.muli" ott c_ic ;;
    ob0 <- ib "arith.addi" ob ic0 ;;
    oa <- ib "arith.addi" ob0 lane ;;
    ssh_fstore sv 1 w_ty oa
  ) ;;
  let '(_, body_st) := rb_st in
  emit (AsyncFor (async_ssa ti) "%c0"%string (async_ssa c_taps) "%c1"%string [] body_st).

Definition wkrscc_prog (oc ic taps : nat) : async_mlir_stmt :=
  let '(_, st) := wkrscc_gen oc ic taps (mk_gst 2 []) in
  seq_rev (g_out st).

Definition wkrscc_gate (oc ic taps : nat) (prog : async_mlir_stmt) : bool :=
  (1 <=? oc) && (32 <=? ic) && Nat.eqb (ic mod 32) 0 &&
  (2 <=? taps) && (taps <=? 16) &&
  bk_gate wkrscc_slots wkrscc_workers [] (wkrscc_sig oc ic taps) (wkrscc_plan taps) prog.

Theorem wkrscc_gate_one_role : forall oc ic taps prog,
  wkrscc_gate oc ic taps prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g wkrscc_slots wkrscc_workers) (solo (bk_trace wkrscc_workers bo tc prog)) /\
    thread_settled (bk_trace wkrscc_workers bo tc prog).
Proof.
  intros oc ic taps prog H bo tc.
  unfold wkrscc_gate in H. repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role wkrscc_slots wkrscc_workers [] (wkrscc_sig oc ic taps) (wkrscc_plan taps) prog H0 bo tc).
Qed.

(** ** 3. Zero-SMEM split-K ordered FP32 4-wide reduction (plain & with [wrd_epilogue]) *)

Definition wcsrc_slots : nat := 0.
Definition wcsrc_workers : nat := 256.
Definition wcsrc_plan : smem_plan := mk_smem_plan [] 0 1024.

Definition wcsrc_sig (mn : Z) (splits : nat) (reads : list (nat * normalized_type * string))
    : list (string * string) :=
  let ws_ty := ssh_f32_memref_text (Z.of_N (nvvm_bin splits splits) * mn)%Z in
  let c_ty := ssh_f32_memref_text mn in
  [("%v0"%string, ws_ty); ("%v1"%string, c_ty); ("%v2"%string, "index"%string)] ++
  map (fun rd => (async_ssa (fst (fst rd)), snd rd)) reads.

Definition wcsrc_gen (mn : Z) (splits cols : nat) (epi : option wrd_epilogue) : M unit :=
  let s_z := Z.of_N (nvvm_bin splits splits) in
  let ws_words := (s_z * mn)%Z in
  let c_ty := ssh_f32_memref_ty mn in
  c0 <- kidx 0 ;;
  c1 <- kidx 1 ;;
  c4 <- kidx 4 ;;
  c256 <- kidx 256 ;;
  c_mn <- kconst idx mn ;;
  c_sm1 <- kidx (splits - 1) ;;
  active <- cmp Ne idx 2 c0 ;;
  rb_act <- region (
    tid <- gpuid "gpu.thread_id" ;;
    bid <- gpuid "gpu.block_id" ;;
    b256 <- ib "arith.muli" bid c256 ;;
    t <- ib "arith.addi" b256 tid ;;
    i <- ib "arith.muli" t c4 ;;
    inb <- cmp ULt idx i c_mn ;;
    rb_inb <- region (
      v0s <- ssh_gvec_load4 0 ws_words i ;;
      let '(((v00, v01), v02), v03) := v0s in
      s_iv <- fresh ;;
      a0 <- fresh ;; a1 <- fresh ;; a2 <- fresh ;; a3 <- fresh ;;
      o0 <- fresh ;; o1 <- fresh ;; o2 <- fresh ;; o3 <- fresh ;;
      rb_s <- region (
        sp1 <- ib "arith.addi" s_iv c1 ;;
        off <- ib "arith.muli" sp1 c_mn ;;
        j <- ib "arith.addi" off i ;;
        ws <- ssh_gvec_load4 0 ws_words j ;;
        let '(((w0, w1), w2), w3) := ws in
        n0 <- bin "arith.addf" f32t a0 w0 ;;
        n1 <- bin "arith.addf" f32t a1 w1 ;;
        n2 <- bin "arith.addf" f32t a2 w2 ;;
        n3 <- bin "arith.addf" f32t a3 w3 ;;
        ret (n0, n1, n2, n3)
      ) ;;
      let '((((n0, n1), n2), n3), body_s) := rb_s in
      emit (AsyncFor (async_ssa s_iv) "%c0"%string (async_ssa c_sm1) "%c1"%string
                     [LaAcc a0 v00 n0 o0 f32t; LaAcc a1 v01 n1 o1 f32t;
                      LaAcc a2 v02 n2 o2 f32t; LaAcc a3 v03 n3 o3 f32t] body_s) ;;;
      match epi with
      | None => ssh_gvec_store4 [o0; o1; o2; o3] 1 mn i
      | Some e =>
          lits <- wrd_epi_lits e ;;
          c_cols <- kidx cols ;;
          let do_lane (lane ov : nat) : M nat :=
            ix <- (if Nat.eqb lane 0 then ret i else imm "arith.addi" i lane) ;;
            row <- ib "arith.divui" ix c_cols ;;
            col <- ib "arith.remui" ix c_cols ;;
            wrd_epi_eval e lits ov row col ix in
          r0 <- do_lane 0 o0 ;;
          r1 <- do_lane 1 o1 ;;
          r2 <- do_lane 2 o2 ;;
          r3 <- do_lane 3 o3 ;;
          ssh_gvec_store4 [r0; r1; r2; r3] 1 mn i
      end
    ) ;;
    emit (AsyncLocalIf (async_ssa inb) (snd rb_inb))
  ) ;;
  emit (AsyncLocalIf (async_ssa active) (snd rb_act)).

Definition wcsrc_prog (mn : Z) (splits cols : nat) (reads : list (nat * normalized_type * string))
    (epi : option wrd_epilogue) : async_mlir_stmt :=
  let '(_, st) := wcsrc_gen mn splits cols epi (mk_gst (3 + List.length reads) []) in
  seq_rev (g_out st).

Definition wcsrc_gate (mn : Z) (splits cols : nat) (reads : list (nat * normalized_type * string))
    (epi : option wrd_epilogue) (prog : async_mlir_stmt) : bool :=
  (0 <? mn)%Z && (2 <=? splits) &&
  (match epi with None => true | Some _ => (0 <? cols) end) &&
  bk_gate wcsrc_slots wcsrc_workers [] (wcsrc_sig mn splits reads) wcsrc_plan prog.

Theorem wcsrc_gate_one_role : forall mn splits cols reads epi prog,
  wcsrc_gate mn splits cols reads epi prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g wcsrc_slots wcsrc_workers) (solo (bk_trace wcsrc_workers bo tc prog)) /\
    thread_settled (bk_trace wcsrc_workers bo tc prog).
Proof.
  intros mn splits cols reads epi prog H bo tc.
  unfold wcsrc_gate in H. repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role wcsrc_slots wcsrc_workers [] (wcsrc_sig mn splits reads) wcsrc_plan prog H0 bo tc).
Qed.

(** ** 4. Zero-SMEM stem NCHW -> [B*OH*OW, k_pad] im2col ([cta.norm/stem_im2col]) *)

Definition wstemc_slots : nat := 0.
Definition wstemc_plan : smem_plan := mk_smem_plan [] 0 1024.

Definition wstemc_in_tot (b ic h w : nat) : Z :=
  (Z.of_N (nvvm_bin b b) * Z.of_N (nvvm_bin ic ic) * Z.of_N (nvvm_bin h h) * Z.of_N (nvvm_bin w w))%Z.

Definition wstemc_col_tot (b oh ow kpad : nat) : Z :=
  (Z.of_N (nvvm_bin b b) * Z.of_N (nvvm_bin oh oh) * Z.of_N (nvvm_bin ow ow) * Z.of_N (nvvm_bin kpad kpad))%Z.

Definition wstemc_sig (b ic h w oh ow kpad : nat) : list (string * string) :=
  [("%v0"%string, ssh_f32_memref_text (wstemc_in_tot b ic h w));
   ("%v1"%string, ssh_f32_memref_text (wstemc_col_tot b oh ow kpad));
   ("%v2"%string, "index"%string)].

Definition wstemc_gen (b ic h w oh ow kh kw sh sw ph pw kpad : nat) : M unit :=
  let kraw := ic * kh * kw in
  let kk := kh * kw in
  let m := b * oh * ow in
  let g := Nat.min m 65535 in
  let hw := h * w in
  let chw := ic * hw in
  let x_ty := ssh_f32_memref_ty (wstemc_in_tot b ic h w) in
  let c_ty := ssh_f32_memref_ty (wstemc_col_tot b oh ow kpad) in
  cM <- kidx m ;;
  cG <- kidx g ;;
  cKraw <- kidx kraw ;;
  cKpad <- kidx kpad ;;
  cKK <- kidx kk ;;
  cKW <- kidx kw ;;
  cOW <- kidx ow ;;
  cOH <- kidx oh ;;
  cSH <- kidx sh ;;
  cSW <- kidx sw ;;
  cPH <- kidx ph ;;
  cPW <- kidx pw ;;
  cHP <- kidx (h + ph) ;;
  cWP <- kidx (w + pw) ;;
  cW <- kidx w ;;
  cHW <- kidx hw ;;
  cCHW <- kidx chw ;;
  f0 <- kf32z ;;
  ctrue <- kconst i1t 1%Z ;;
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  kok <- cmp ULt idx tid cKraw ;;
  cidx <- ib "arith.divui" tid cKK ;;
  rk <- ib "arith.remui" tid cKK ;;
  khi <- ib "arith.divui" rk cKW ;;
  kwi <- ib "arith.remui" rk cKW ;;
  coff <- ib "arith.muli" cidx cHW ;;
  pix <- fresh ;;
  rb_pix <- region (
    ox <- ib "arith.remui" pix cOW ;;
    r1 <- ib "arith.divui" pix cOW ;;
    oy <- ib "arith.remui" r1 cOH ;;
    nb <- ib "arith.divui" r1 cOH ;;
    y0 <- ib "arith.muli" oy cSH ;;
    py <- ib "arith.addi" y0 khi ;;
    x0 <- ib "arith.muli" ox cSW ;;
    px <- ib "arith.addi" x0 kwi ;;
    loy <- cmp UGe idx py cPH ;;
    hiy <- cmp ULt idx py cHP ;;
    iny <- bin "arith.andi" i1t loy hiy ;;
    lox <- cmp UGe idx px cPW ;;
    hix <- cmp ULt idx px cWP ;;
    inx <- bin "arith.andi" i1t lox hix ;;
    inxy <- bin "arith.andi" i1t iny inx ;;
    inb <- bin "arith.andi" i1t kok inxy ;;
    ninb <- bin "arith.xori" i1t inb ctrue ;;
    pbase <- ib "arith.muli" pix cKpad ;;
    oaddr <- ib "arith.addi" pbase tid ;;
    rb_t <- region (
      iy <- ib "arith.subi" py cPH ;;
      ix <- ib "arith.subi" px cPW ;;
      boff <- ib "arith.muli" nb cCHW ;;
      bc <- ib "arith.addi" boff coff ;;
      yoff <- ib "arith.muli" iy cW ;;
      yx <- ib "arith.addi" yoff ix ;;
      addr <- ib "arith.addi" bc yx ;;
      ld <- ssh_fload 0 x_ty addr ;;
      ssh_fstore ld 1 c_ty oaddr
    ) ;;
    rb_f <- region (ssh_fstore f0 1 c_ty oaddr) ;;
    emit (AsyncLocalIf (async_ssa inb) (snd rb_t)) ;;;
    emit (AsyncLocalIf (async_ssa ninb) (snd rb_f))
  ) ;;
  emit (AsyncFor (async_ssa pix) (async_ssa bid) (async_ssa cM) (async_ssa cG) [] (snd rb_pix)).

Definition wstemc_prog (b ic h w oh ow kh kw sh sw ph pw kpad : nat) : async_mlir_stmt :=
  let '(_, st) := wstemc_gen b ic h w oh ow kh kw sh sw ph pw kpad (mk_gst 3 []) in
  seq_rev (g_out st).

Definition wstemc_gate (b ic h w oh ow kh kw sh sw ph pw kpad : nat) (prog : async_mlir_stmt) : bool :=
  let kraw := ic * kh * kw in
  (1 <=? b) && (1 <=? ic) && (1 <=? h) && (1 <=? w) &&
  (1 <=? oh) && (1 <=? ow) && (1 <=? kh) && (1 <=? kw) && (1 <=? sh) && (1 <=? sw) &&
  (kraw <=? kpad) && (kpad <=? 1024) && Nat.eqb (kpad mod 32) 0 &&
  bk_gate wstemc_slots kpad [] (wstemc_sig b ic h w oh ow kpad) wstemc_plan prog.

Theorem wstemc_gate_one_role : forall b ic h w oh ow kh kw sh sw ph pw kpad prog,
  wstemc_gate b ic h w oh ow kh kw sh sw ph pw kpad prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g wstemc_slots kpad) (solo (bk_trace kpad bo tc prog)) /\
    thread_settled (bk_trace kpad bo tc prog).
Proof.
  intros b ic h w oh ow kh kw sh sw ph pw kpad prog H bo tc.
  unfold wstemc_gate in H. repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role wstemc_slots kpad [] (wstemc_sig b ic h w oh ow kpad) wstemc_plan prog H0 bo tc).
Qed.

(** ** 5. Zero-SMEM streaming 1x1 weight pad ([stream_pad_weight]) *)

Definition wspadc_slots : nat := 0.
Definition wspadc_workers : nat := 256.
Definition wspadc_plan : smem_plan := mk_smem_plan [] 0 1024.

Definition wspadc_w_words (oc k : nat) : Z :=
  (Z.of_N (nvvm_bin oc oc) * Z.of_N (nvvm_bin k k))%Z.

Definition wspadc_p_words (qb kp : nat) : Z :=
  (Z.of_N (nvvm_bin qb qb) * Z.of_N (nvvm_bin kp kp))%Z.

Definition wspadc_sig (oc k qb kp : nat) : list (string * string) :=
  [("%v0"%string, ssh_f32_memref_text (wspadc_w_words oc k));
   ("%v1"%string, ssh_f32_memref_text (wspadc_p_words qb kp))].

Definition wspadc_gen (oc k qb kp : nat) : M unit :=
  let w_ty := ssh_f32_memref_ty (wspadc_w_words oc k) in
  let p_ty := ssh_f32_memref_ty (wspadc_p_words qb kp) in
  c256 <- kidx 256 ;;
  cOC <- kidx oc ;;
  cK <- kidx k ;;
  cKp <- kidx kp ;;
  f0 <- kf32z ;;
  ctrue <- kconst i1t 1%Z ;;
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  b256 <- ib "arith.muli" bid c256 ;;
  i <- ib "arith.addi" b256 tid ;;
  q <- ib "arith.divui" i cKp ;;
  kk <- ib "arith.remui" i cKp ;;
  qok <- cmp ULt idx q cOC ;;
  kok <- cmp ULt idx kk cK ;;
  live <- bin "arith.andi" i1t qok kok ;;
  nlive <- bin "arith.xori" i1t live ctrue ;;
  rb_t <- region (
    row <- ib "arith.muli" q cK ;;
    s <- ib "arith.addi" row kk ;;
    x <- ssh_fload 0 w_ty s ;;
    ssh_fstore x 1 p_ty i
  ) ;;
  rb_f <- region (ssh_fstore f0 1 p_ty i) ;;
  emit (AsyncLocalIf (async_ssa live) (snd rb_t)) ;;;
  emit (AsyncLocalIf (async_ssa nlive) (snd rb_f)).

Definition wspadc_prog (oc k qb kp : nat) : async_mlir_stmt :=
  let '(_, st) := wspadc_gen oc k qb kp (mk_gst 2 []) in
  seq_rev (g_out st).

Definition wspadc_gate (oc k qb kp : nat) (prog : async_mlir_stmt) : bool :=
  (0 <? oc) && (0 <? k) && (oc <=? qb) && (k <=? kp) &&
  bk_gate wspadc_slots wspadc_workers [] (wspadc_sig oc k qb kp) wspadc_plan prog.

Theorem wspadc_gate_one_role : forall oc k qb kp prog,
  wspadc_gate oc k qb kp prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g wspadc_slots wspadc_workers) (solo (bk_trace wspadc_workers bo tc prog)) /\
    thread_settled (bk_trace wspadc_workers bo tc prog).
Proof.
  intros oc k qb kp prog H bo tc.
  unfold wspadc_gate in H. repeat (apply andb_prop in H as [H ?]).
  exact (bk_gate_one_role wspadc_slots wspadc_workers [] (wspadc_sig oc k qb kp) wspadc_plan prog H0 bo tc).
Qed.
