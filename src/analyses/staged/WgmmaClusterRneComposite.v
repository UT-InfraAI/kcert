(** * The 2-CTA Cluster Direct-RNE & Strided-Reduction [wgmma] Composite (KCert #1702 / Wave 3 Slice 4)

    Unified 2-CTA cluster [cldkernel] generator ([analyses/staged/AsyncWgmmaClusterKernel.v])
    covering:
    - [WgmmaTmaRnePointwise] ([wide_tma_rne]): all 2-CTA cluster placements (row-cluster wide 256-col,
      row-cluster narrow 128-col, half-rows 1C+1P 256-thread, column-cluster 128/256-col), both
      4-stage / 3-stage (`wide_store` TMA bulk store via [CkEpiBulk]) and 6-stage register ring
      (`R = 6`), optional column-first raster, and full scalar/hardware/software epilogue;
    - [WgmmaStridedReductionFusion] ([fused_leaf]): 2-CTA cluster with multi-step reduction loop
      ([cldk_steps]) and 16 vectorized [LDS.128]/[STS.128] consumer-private carry buffers per
      consumer ([CkEpiSteps] / [CkEpiCarryWrite] / [CkEpiCarryRead] / [CkEpiConsBar]).

    All four 2-CTA cluster placements use symmetric split-B (or split-A for column-cluster)
    multicast TMA (1 local TMA + 1 half-box multicast TMA per CTA), eliminating the legacy
    2-consumer asymmetric-multicast remote-mbarrier race while keeping identical SMEM footprint
    and [<= 168] registers with [0/0] spills.

    Gate theorem [wcr_gate_sound] proves [cluster_wf /\ cluster_safe /\ cluster_phased_mc /\
    exists tr, cluster_phased_run_mc ... /\ phase-soundness] via
    [AsyncWgmmaClusterKernel.cldk_gate_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  FloatingHardware NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxClusterSched PtxClusterWf
  PtxClusterPhases.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncGenMonad ClusterLower ClusterPhaseSoundMc
  ClusterDirectDef AsyncWgmmaPhasedExt AsyncWgmmaClusterKernel WgmmaRnaDirectComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Extended epilogue ops (supports hardware unary/div in addition to [wrd_epi_op]) *)

Inductive wcr_epi_op : Type :=
| WcrEpiBin (dst : nat) (name : string) (a b : nat)
| WcrEpiFma (dst a b c : nat)
| WcrEpiCmp (dst : nat) (pred : floating_predicate) (a b : nat)
| WcrEpiSel (dst k a b : nat)
| WcrEpiSoft (dst : nat) (alg : floating_software_algorithm) (a : nat)
| WcrEpiHwExp (dst a : nat)
| WcrEpiHwHopper (dst : nat) (inst : fp32_hopper_unary) (a : nat)
| WcrEpiHwDiv (dst a b : nat)
| WcrEpiLoad (dst view pos : nat).

Record wcr_epilogue : Type := mk_wcr_epilogue {
  wce_dot : nat;
  wce_lower : nat;     (* bound to index constant 0 *)
  wce_col : nat;       (* bound to column index *)
  wce_outs : list nat; (* bound to flat index row * N + col (clamped when row >= M in bulk-store) *)
  wce_stored : nat;
  wce_lits : list (nat * Z);
  wce_views : list (nat * (normalized_type * string));
  wce_ops : list wcr_epi_op
}.

(** ** Configuration *)

Record wcrc : Type := mk_wcrc {
  wcr_narrow : bool;
  wcr_half_rows : bool;
  wcr_col_cluster : bool;
  wcr_six_stage : bool;
  wcr_store : bool;
  wcr_col_first : bool;
  wcr_reduction : option (nat * nat); (* Some (leaves, steps) for fused_leaf *)
  wcr_m : nat;
  wcr_n : nat;
  wcr_k : nat;
  wcr_grid : nat;
  wcr_aty : normalized_type;
  wcr_bty : normalized_type;
  wcr_cty : normalized_type;
  wcr_atext : string;
  wcr_btext : string;
  wcr_ctext : string;
  wcr_reads : list (nat * normalized_type * string);
  wcr_epi : option wcr_epilogue
}.

Definition wcr_width (c : wcrc) : nat := if wcr_narrow c then 128 else 256.
Definition wcr_n_cons (c : wcrc) : nat := if wcr_half_rows c then 1 else 2.
Definition wcr_is_red (c : wcrc) : bool := match wcr_reduction c with Some _ => true | None => false end.
Definition wcr_steps (c : wcrc) : nat := match wcr_reduction c with Some (_, s) => s | None => 1 end.
Definition wcr_leaves (c : wcrc) : nat := match wcr_reduction c with Some (l, _) => l | None => wcr_n c end.
Definition wcr_use_carry (c : wcrc) : bool := match wcr_reduction c with Some (_, s) => 2 <=? s | None => false end.

Definition wcr_R (c : wcrc) : nat :=
  if wcr_six_stage c then 6
  else if wcr_store c && negb (wcr_narrow c) then 3
  else 4.

Definition wcr_a_slot_bytes (c : wcrc) : nat := if wcr_half_rows c then 8192 else 16384.
Definition wcr_b_slot_bytes (c : wcrc) : nat := if wcr_narrow c then 16384 else 32768.
Definition wcr_tx_bytes (c : wcrc) : nat := wcr_a_slot_bytes c + wcr_b_slot_bytes c.

Definition wcr_mc_half_bytes (c : wcrc) : nat :=
  if wcr_col_cluster c then 8192 else wcr_b_slot_bytes c / 2.

Definition wcr_mc_half_rows (c : wcrc) : nat :=
  if wcr_col_cluster c then 64 else wcr_width c / 2.

Definition wcr_local_b (c : wcrc) : list nat := if wcr_col_cluster c then [1] else [0].
Definition wcr_mc_b0 (c : wcrc) : list nat := if wcr_col_cluster c then [0] else [1].
Definition wcr_mc_b1 (c : wcrc) : list nat := [2].
Definition wcr_split_b (c : wcrc) : option (nat * nat) :=
  Some (if wcr_col_cluster c then (0, 2) else (1, 2)).

Definition wcr_bulk_b (c : wcrc) (co : nat) : list nat :=
  if wcr_store c then [4 + co] else [].

Definition wcr_carry_b (c : wcrc) (co : nat) : list nat :=
  if wcr_use_carry c then seq (4 + 16 * co) 16 else [].

Definition wcr_tma (c : wcrc) : nat := 5 + List.length (wcr_reads c).
Definition wcr_tmb (c : wcrc) : nat := 6 + List.length (wcr_reads c).
Definition wcr_tmo (c : wcrc) : nat := 7 + List.length (wcr_reads c).
Definition wcr_group (c : wcrc) : nat := (if wcr_store c then 8 else 7) + List.length (wcr_reads c).

Definition wcr_rs_spec (c : wcrc) : ring_spec :=
  let R := wcr_R c in
  mk_ring_spec
    (seq 0 (S (wcr_n_cons c)))
    R
    (fun b => if b <? 3 then R else 1)
    (fun b => if b <? 3 then R * b else 3 * R + (b - 4))
    R
    true
    (fun m => Nat.leb R m)
    (fun _ => 3).

Definition wcr_plan (c : wcrc) : smem_plan :=
  let R := wcr_R c in
  let asb := wcr_a_slot_bytes c in
  let bsb := wcr_b_slot_bytes c in
  let b_off := R * asb in
  let extra_off := b_off + R * bsb in
  let extra_rgs :=
    if wcr_store c then
      [mk_smem_region 4 extra_off 32768;
       mk_smem_region 5 (extra_off + 32768) 32768]
    else if wcr_use_carry c then
      map (fun i => mk_smem_region (4 + i) (extra_off + i * 2048) 2048) (seq 0 32)
    else [] in
  let extra_bytes := if wcr_store c || wcr_use_carry c then 65536 else 0 in
  let mbar_off := extra_off + extra_bytes in
  mk_smem_plan
    ([mk_smem_region 0 0 asb; mk_smem_region 1 b_off bsb] ++ extra_rgs)
    mbar_off
    (mbar_off + 24 * R + 1024).

Definition wcr_sig (c : wcrc) : list (string * string) :=
  [(vreg 0, wcr_atext c); (vreg 1, wcr_btext c); (vreg 2, wcr_ctext c);
   (vreg 3, "index"%string); (vreg 4, "index"%string)] ++
  map (fun rd => (vreg (fst (fst rd)), snd rd)) (wcr_reads c) ++
  [(vreg (wcr_tma c), "memref<32xi32>"%string);
   (vreg (wcr_tmb c), "memref<32xi32>"%string)] ++
  (if wcr_store c then [(vreg (wcr_tmo c), "memref<32xi32>"%string)] else []).

(** ** Helpers *)

Definition i16t : normalized_type := NormalizedInteger 16 Signless.

Definition wcr_epb_tag : M string := n <- fresh ;; ret ("%cep" ++ nvvm_nat n)%string.

Definition wcr_slice_const (u : nat) : Z :=
  Z.lor (Z.of_nat (2 * u))
    (Z.lor (Z.shiftl 1 16) (Z.lor (Z.shiftl 64 32) (Z.shiftl 1 62))).

Definition wcr_epi_lits (e : wcr_epilogue) : M (list (nat * nat)) :=
  mmap (fun lw => v <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral (snd lw) f32t))] ;;
                  ret (fst lw, v)) (wce_lits e).

Definition wcr_epi_view_info (e : wcr_epilogue) (view : nat) : option (normalized_type * string) :=
  option_map snd (find (fun b => Nat.eqb (fst b) view) (wce_views e)).

Definition wcr_epi_view_ty (e : wcr_epilogue) (view : nat) : normalized_type :=
  match wcr_epi_view_info e view with
  | Some (ty, _) => ty
  | None => f32t
  end.

Definition wcr_col_loads (e : wcr_epilogue) : list (nat * nat * normalized_type * string) :=
  flat_map (fun o =>
    match o with
    | WcrEpiLoad d view pos =>
        if Nat.eqb pos (wce_col e) then
          match wcr_epi_view_info e view with
          | Some (ty, text) => [(d, view, ty, text)]
          | None => []
          end
        else []
    | _ => []
    end) (wce_ops e).

Definition wcr_preload_col_pair (e : wcr_epilogue) (col0 : nat)
    : M (list (nat * nat) * list (nat * nat)) :=
  ps <- mmap (fun '(d, view, ty, text) =>
    v0 <- fresh ;; v1 <- fresh ;; tg <- wcr_epb_tag ;;
    emit (AsyncNvvm (NvvmGlobalVecLoad tg [v0; v1] view ty text col0 8)) ;;;
    ret ((d, v0), (d, v1))) (wcr_col_loads e) ;;
  ret (map fst ps, map snd ps).

Definition wcr_epi_step_pre (e : wcr_epilogue) (pre : list (nat * nat))
    (env : list (nat * nat)) (o : wcr_epi_op) : M (list (nat * nat)) :=
  let v id := wrd_find id env in
  match o with
  | WcrEpiBin d name a b =>
      r <- op1 name f32t [(v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WcrEpiFma d a b c =>
      r <- op1 "math.fma" f32t [(v a, f32t); (v b, f32t); (v c, f32t)] [] ;; ret ((d, r) :: env)
  | WcrEpiCmp d p a b =>
      r <- op1 "arith.cmpf" i1t [(v a, f32t); (v b, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate p))] ;;
      ret ((d, r) :: env)
  | WcrEpiSel d k a b =>
      r <- op1 "arith.select" f32t [(v k, i1t); (v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WcrEpiSoft d alg a =>
      r <- wrd_emit_soft alg (v a) ;; ret ((d, r) :: env)
  | WcrEpiHwExp d a =>
      c <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral fp32_hw_log2e f32t))] ;;
      t <- op1 "arith.mulf" f32t [(v a, f32t); (c, f32t)] [] ;;
      r <- fresh ;; emit (AsyncNvvm (NvvmHwEx2Approx r t)) ;;; ret ((d, r) :: env)
  | WcrEpiHwHopper d inst a =>
      r <- fresh ;;
      emit (AsyncNvvm (match inst with
                       | HopperFP32Tanh => NvvmHwTanhApprox r (v a)
                       | HopperFP32Rsqrt => NvvmHwRsqrtApprox r (v a)
                       end)) ;;;
      ret ((d, r) :: env)
  | WcrEpiHwDiv d a b =>
      rc <- fresh ;; emit (AsyncNvvm (NvvmHwRcpApprox rc (v b))) ;;;
      r <- op1 "arith.mulf" f32t [(v a, f32t); (rc, f32t)] [] ;; ret ((d, r) :: env)
  | WcrEpiLoad d view pos =>
      match find (fun p => Nat.eqb (fst p) d) pre with
      | Some (_, r) => ret ((d, r) :: env)
      | None =>
          r <- op1 "memref.load" f32t [(view, wcr_epi_view_ty e view); (v pos, idx)] [] ;; ret ((d, r) :: env)
      end
  end.

Fixpoint wcr_epi_steps_pre (e : wcr_epilogue) (pre : list (nat * nat))
    (env : list (nat * nat)) (ops : list wcr_epi_op) : M (list (nat * nat)) :=
  match ops with
  | [] => ret env
  | o :: r => env' <- wcr_epi_step_pre e pre env o ;; wcr_epi_steps_pre e pre env' r
  end.

Definition wcr_epi_eval_pre (e : wcr_epilogue) (pre lits : list (nat * nat)) (c0 acc col gi : nat) : M nat :=
  let env0 := (wce_dot e, acc) :: (wce_lower e, c0) :: (wce_col e, col) ::
              map (fun o => (o, gi)) (wce_outs e) ++ lits in
  env <- wcr_epi_steps_pre e pre env0 (wce_ops e) ;;
  ret (wrd_find (wce_stored e) env).

Definition wcr_epi_eval (e : wcr_epilogue) (lits : list (nat * nat)) (c0 acc col gi : nat) : M nat :=
  wcr_epi_eval_pre e [] lits c0 acc col gi.

(** ** Kernel initialization (shared across all warps in the CTA) *)

Record wcr_init : Type := mk_wcr_init {
  wci_tid : nat; wci_bid : nat;
  wci_rank : nat; wci_other : nat; wci_ridx : nat; wci_rank64 : nat;
  wci_c0 : nat; wci_zero32 : nat; wci_zero64 : nat;
  wci_mask : nat; wci_warp_mask : nat; wci_warp_lead : nat;
  wci_tiles : nat; wci_grid : nat; wci_chunks : nat; wci_chunks_m1 : nat;
  wci_row_groups : nat; wci_ticks : nat;
  wci_steps_up : nat; wci_steps_last : nat
}.

Definition gen_wcr_init (c : wcrc) : M wcr_init :=
  tid <- gpuid "gpu.thread_id" ;;
  bid <- gpuid "gpu.block_id" ;;
  rank <- fresh ;; emit (AsyncNvvm (NvvmClusterCtaRankReg rank)) ;;;
  one32 <- kconst i32t 1 ;;
  other <- bin "arith.xori" i32t rank one32 ;;
  ridx <- op1 "arith.index_cast" idx [(rank, i32t)] [] ;;
  rank64 <- op1 "arith.extui" i64t [(rank, i32t)] [] ;;
  c0 <- kidx 0 ;;
  zero32 <- kconst i32t 0 ;;
  zero64 <- kconst i64t 0 ;;
  mask <- kconst i16t 3 ;;
  warp_mask <- kconst i32t (-1) ;;
  lane_init <- imm "arith.remui" tid 32 ;;
  warp_lead <- cmpimm Eq lane_init 0 ;;
  let rows128 := wcr_half_rows c || wcr_col_cluster c in
  r_add <- imm "arith.addi" 3 (if rows128 then 127 else 255) ;;
  row_groups <- imm "arith.divui" r_add (if rows128 then 128 else 256) ;;
  let cpart := wcr_leaves c / (if wcr_col_cluster c then wcr_width c else wcr_width c / 2) in
  tiles <- imm "arith.muli" row_groups cpart ;;
  grid <- kidx (wcr_grid c) ;;
  let chunks_n := wcr_k c / 32 in
  chunks <- kidx chunks_n ;;
  chunks_m1 <- kidx (chunks_n - 1) ;;
  ticks <- kconst i32t 10000000 ;;
  steps_up <- kidx (wcr_steps c) ;;
  steps_last <- kidx (wcr_steps c - 1) ;;
  ret (mk_wcr_init tid bid rank other ridx rank64 c0 zero32 zero64 mask warp_mask warp_lead
         tiles grid chunks chunks_m1 row_groups ticks steps_up steps_last).

(** ** Cluster tile coordinates *)

Definition gen_wcr_tile_coords (c : wcrc) (iv : wcr_init) (tiv : nat) (step_iv_opt : option nat)
    : M (nat * nat * nat) :=
  let width := wcr_width c in
  let cgroups := wcr_leaves c / (if wcr_col_cluster c then 2 * width else width) in
  grp <- imm "arith.divui" tiv 2 ;;
  rcg <- (if wcr_col_first c then
            rg <- ib "arith.remui" grp (wci_row_groups iv) ;;
            cg <- ib "arith.divui" grp (wci_row_groups iv) ;;
            ret (rg, cg)
          else
            rg <- imm "arith.divui" grp cgroups ;;
            cg <- imm "arith.remui" grp cgroups ;;
            ret (rg, cg)) ;;
  let '(rg, cg) := rcg in
  ev <- imm "arith.muli" (if wcr_col_cluster c then cg else rg) 2 ;;
  rt <- ib "arith.addi" ev (wci_ridx iv) ;;
  row <- imm "arith.muli" (if wcr_col_cluster c then rg else rt) (if wcr_half_rows c then 64 else 128) ;;
  base_col <- imm "arith.muli" (if wcr_col_cluster c then rt else cg) width ;;
  col <- (match step_iv_opt with
          | Some siv =>
              so <- imm "arith.muli" siv (wcr_leaves c) ;;
              ib "arith.addi" base_col so
          | None => ret base_col
          end) ;;
  ret (row, col, base_col).

(** ** Producer setup, tile coords, chunk TMAs *)

Record wcr_prod_v : Type := mk_wcr_prod_v {
  wpv_tmap : nat; wpv_tmbp : nat;
  wpv_peer_off : nat; wpv_peer_idx : nat
}.

Definition gen_wcr_prod_pre (c : wcrc) (iv : wcr_init) : M wcr_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wcr_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wcr_tmb c))) ;;;
  pb <- kconst i64t (Z.of_nat (wcr_mc_half_bytes c)) ;;
  peer_off <- bin "arith.muli" i64t (wci_rank64 iv) pb ;;
  pr <- kconst i32t (Z.of_nat (wcr_mc_half_rows c)) ;;
  peer_idx <- bin "arith.muli" i32t (wci_rank iv) pr ;;
  ret (mk_wcr_prod_v tmap tmbp peer_off peer_idx).

Record wcr_prod_t : Type := mk_wcr_prod_t {
  wpt_prowi : nat; wpt_pcoli : nat; wpt_ppeer : nat
}.

Definition gen_wcr_prod_tile (c : wcrc) (iv : wcr_init) (pv : wcr_prod_v) (ptiv : nat)
    (psiv_opt : option nat) : M wcr_prod_t :=
  rc <- gen_wcr_tile_coords c iv ptiv psiv_opt ;;
  let '(prow, pcol, _) := rc in
  prowi <- icast prow i32t ;;
  pcoli <- icast pcol i32t ;;
  ppeer <- bin "arith.addi" i32t (if wcr_col_cluster c then prowi else pcoli) (wpv_peer_idx pv) ;;
  ret (mk_wcr_prod_t prowi pcoli ppeer).

Definition wcr_prod_tma_plan (c : wcrc) (iv : wcr_init) (pv : wcr_prod_v) (pt : wcr_prod_t) (pki : nat)
    : cldk_tma_plan :=
  let m0 := mk_mbar_ref 0 in
  let z := vreg (wci_zero32 iv) in
  let msk := Some (vreg (wci_mask iv)) in
  if wcr_col_cluster c then
    mk_cldk_tma_plan
      [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wpv_tmbp pv)) m0
         [z; vreg pki; vreg (wpt_pcoli pt)] None (wcr_b_slot_bytes c)]
      None
      [NvvmCpAsyncBulkTensorLoadOff "%cl_tma_mc"%string (mk_smem_slot_ref 0 0) (vreg (wpv_peer_off pv))
         (vreg (wpv_tmap pv)) m0 [z; vreg pki; vreg (wpt_ppeer pt)] msk 8192]
  else
    mk_cldk_tma_plan
      [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg (wpv_tmap pv)) m0
         [z; vreg pki; vreg (wpt_prowi pt)] None (wcr_a_slot_bytes c)]
      None
      [NvvmCpAsyncBulkTensorLoadOff "%cl_tma_mc"%string (mk_smem_slot_ref 1 0) (vreg (wpv_peer_off pv))
         (vreg (wpv_tmbp pv)) m0 [z; vreg pki; vreg (wpt_ppeer pt)] msk (wcr_mc_half_bytes c)].

(** ** Consumer setup, WGMMA issue, and epilogues *)

Record wcr_cons_v : Type := mk_wcr_cons_v {
  wcv_lt : nat; wcv_w16g : nat; wcv_q2 : nat; wcv_j64 : nat; wcv_jbytes : nat;
  wcv_lt16_64 : nat; wcv_store_base64 : nat; wcv_tmop : nat;
  wcv_seed : nat; wcv_lits : list (nat * nat)
}.

Definition gen_wcr_cons_pre (c : wcrc) (iv : wcr_init) : M wcr_cons_v :=
  let tid := wci_tid iv in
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
  jq <- icast j i64t ;;
  c8192 <- kconst i64t 8192 ;;
  jbytes <- (if wcr_half_rows c then ret (wci_zero64 iv) else bin "arith.muli" i64t jq c8192) ;;
  lt16 <- imm "arith.muli" lt 16 ;;
  lt16_64 <- icast lt16 i64t ;;
  sr128 <- imm "arith.muli" w16g 128 ;;
  sbase_w <- ib "arith.addi" sr128 q2 ;;
  sbase_b <- imm "arith.muli" sbase_w 4 ;;
  store_base64 <- icast sbase_b i64t ;;
  tmop <- (if wcr_store c then
             p <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr p (wcr_tmo c))) ;;; ret p
           else ret (wci_zero64 iv)) ;;
  seed <- kf32z ;;
  lits <- (match wcr_epi c with Some e => wcr_epi_lits e | None => ret [] end) ;;
  ret (mk_wcr_cons_v lt w16g q2 j64 jbytes lt16_64 store_base64 tmop seed lits).

Definition gen_wcr_iss (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v) (acc_in : nat) : M nat :=
  let w := wcr_width c in
  let grp := wcr_group c in
  let step (cur : nat) (u : nat) : M nat :=
    da <- fresh ;;
    emit (AsyncNvvm (NvvmSmemDescSw128 da (mk_smem_slot_ref 0 0) (wcv_jbytes cv) (wcr_slice_const u))) ;;;
    db <- fresh ;;
    emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wci_zero64 iv) (wcr_slice_const u))) ;;;
    dst <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg dst) (vreg cur) grp)
                       da db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 w 8 1%Z 1%Z 1%Z)) ;;;
    ret dst in
  a1 <- step acc_in 0 ;;
  a2 <- step a1 1 ;;
  a3 <- step a2 2 ;;
  step a3 3.

(** Evaluate optional epilogue on a pair [(a, b)] at [(col0, idx0)], using preloaded column reads. *)
Definition gen_wcr_eval_pair_pre (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (pre0 pre1 : list (nat * nat)) (col0 idx0 a b : nat) : M (nat * nat) :=
  match wcr_epi c with
  | None => ret (a, b)
  | Some e =>
      col1 <- imm "arith.addi" col0 1 ;;
      idx1 <- imm "arith.addi" idx0 1 ;;
      x <- wcr_epi_eval_pre e pre0 (wcv_lits cv) (wci_c0 iv) a col0 idx0 ;;
      y <- wcr_epi_eval_pre e pre1 (wcv_lits cv) (wci_c0 iv) b col1 idx1 ;;
      ret (x, y)
  end.

Definition gen_wcr_preload_col (c : wcrc) (col0 : nat) : M (list (nat * nat) * list (nat * nat)) :=
  match wcr_epi c with
  | None => ret ([], [])
  | Some e => wcr_preload_col_pair e col0
  end.

(** ** Epilogue 1: Global vector.store (for [wcr_store = false] and [wcr_use_carry = false]) *)

Definition gen_wcr_epi_global (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (row0 col0 leaf_col0 acc_out : nat) : M async_mlir_stmt :=
  let w := wcr_width c in
  let nregs := w / 2 in
  let npairs := w / 8 in
  let grp := wcr_group c in
  let out_cols := wcr_leaves c in
  r <- region (
    vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
    (match vs with
     | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) w grp d0 ds))
     | [] => ret tt
     end) ;;;
    rbase <- ib "arith.addi" row0 (wcv_w16g cv) ;;
    cbase <- ib "arith.addi" col0 (wcv_q2 cv) ;;
    lbase <- (if wcr_is_red c then ib "arith.addi" leaf_col0 (wcv_q2 cv) else ret cbase) ;;
    col_info <- mmap (fun j =>
      col <- (if Nat.eqb j 0 then ret cbase else imm "arith.addi" cbase (8 * j)) ;;
      lcol <- (if wcr_is_red c then
                 if Nat.eqb j 0 then ret lbase else imm "arith.addi" lbase (8 * j)
               else ret col) ;;
      pr <- gen_wcr_preload_col c col ;;
      ret (j, (col, lcol, fst pr, snd pr))) (seq 0 npairs) ;;
    mfor 2 (fun h =>
      row <- (if Nat.eqb h 0 then ret rbase else imm "arith.addi" rbase 8) ;;
      rok <- cmp ULt idx row 3 ;;
      bd <- region (
        rb <- imm "arith.muli" row out_cols ;;
        mmap (fun '(j, (col, lcol, pre0, pre1)) =>
          ix <- ib "arith.addi" rb lcol ;;
          let k := 4 * j + 2 * h in
          let va := nth k vs 0 in let vb := nth (S k) vs 0 in
          xy <- gen_wcr_eval_pair_pre c iv cv pre0 pre1 col ix va vb ;;
          xy' <- (if wcr_is_red c then
                    x' <- bin "arith.addf" f32t (wcv_seed cv) (fst xy) ;;
                    y' <- bin "arith.addf" f32t (wcv_seed cv) (snd xy) ;;
                    ret (x', y')
                  else ret xy) ;;
          tg <- wcr_epb_tag ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [fst xy'; snd xy'] 2 (wcr_cty c) (wcr_ctext c) ix 8))) col_info ;;;
        ret tt) ;;
      emit (AsyncLocalIf (vreg rok) (snd bd)))) ;;
  ret (snd r).

(** ** Epilogue 2: TMA bulk-store slices (for [wcr_store = true], [n_cons = 2]) *)

Definition gen_wcr_epi_bulk_for_c (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (row0 col0 acc_out : nat) (co : nat) : M (list cldk_epi_stmt) :=
  let w := wcr_width c in
  let nregs := w / 2 in
  let nslices := w / 128 in
  let grp := wcr_group c in
  let bid := if Nat.eqb co 0 then "%cl_bar_id0"%string else "%cl_bar_id1"%string in
  let slead := if Nat.eqb co 0 then "%cl_slead0"%string else "%cl_slead1"%string in
  let bcnt := "%cl_bar_cnt"%string in
  let bbuf := mk_smem_slot_ref (4 + co) 0 in
  hdr <- region (
    vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
    (match vs with
     | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) w grp d0 ds))
     | [] => ret tt
     end) ;;;
    rbase <- ib "arith.addi" row0 (wcv_w16g cv) ;;
    cbase <- ib "arith.addi" col0 (wcv_q2 cv) ;;
    row_h1 <- imm "arith.addi" rbase 8 ;;
    ok0 <- cmp ULt idx rbase 3 ;;
    ok1 <- cmp ULt idx row_h1 3 ;;
    rb0 <- imm "arith.muli" rbase (wcr_n c) ;;
    rb1 <- imm "arith.muli" row_h1 (wcr_n c) ;;
    row0i <- icast row0 i32t ;;
    ret (vs, cbase, ok0, ok1, rb0, rb1, row0i)) ;;
  let '((vs, cbase, ok0, ok1, rb0, rb1, row0i), hdr_stmt) := hdr in
  sl_items <- mmap (fun sl =>
    pre <- region (
      col_sl <- (if Nat.eqb sl 0 then ret col0 else imm "arith.addi" col0 (128 * sl)) ;;
      col_sli <- icast col_sl i32t ;;
      col_info <- mmap (fun j =>
        let j_gl := 16 * sl + j in
        col <- (if Nat.eqb j_gl 0 then ret cbase else imm "arith.addi" cbase (8 * j_gl)) ;;
        pr <- gen_wcr_preload_col c col ;;
        ret (j, (j_gl, col, fst pr, snd pr))) (seq 0 16) ;;
      let mk_half (h : nat) (ok rb : nat) : M (list ((nat * nat) * cp_line)) :=
        mmap (fun '(j, (j_gl, col, pre0, pre1)) =>
          ix_raw <- ib "arith.addi" rb col ;;
          (* Clamp out-of-bounds row reads to index 0; TMA O map clips rows >= M. *)
          ix <- AsyncGenMonad.sel idx ok ix_raw (wci_c0 iv) ;;
          let k := 4 * j_gl + 2 * h in
          let va := nth k vs 0 in let vb := nth (S k) vs 0 in
          xy <- gen_wcr_eval_pair_pre c iv cv pre0 pre1 col ix va vb ;;
          let off := 4096 * h + 32 * j in
          ret (xy, mk_cp_line (vreg (wcv_store_base64 cv)) off (32768 - off) ""%string 8 None []))
          col_info in
      p0 <- mk_half 0 ok0 rb0 ;;
      p1 <- mk_half 1 ok1 rb1 ;;
      ret (col_sli, p0 ++ p1)) ;;
    let '((col_sli, pairs), pre_stmt) := pre in
    tg <- wcr_epb_tag ;;
    match pairs with
    | w0 :: ws =>
        let store_op := NvvmSmemStoreVec2N tg bbuf w0 ws in
        let bulk_op := NvvmCpAsyncBulkTensorStore (vreg (wcv_tmop cv)) bbuf
                         [vreg col_sli; vreg row0i; vreg (wci_zero32 iv)] in
        ret (CkEpiBulk pre_stmt store_op slead bulk_op bid bcnt AsyncSkip)
    | [] => ret (CkEpiSc pre_stmt)
    end) (seq 0 nslices) ;;
  ret (CkEpiSc hdr_stmt :: sl_items).

(** ** Epilogue 3: Multi-step strided-reduction carry ([wcr_use_carry = true], [n_cons = 2]) *)

Definition gen_wcr_eval_word_pre (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (pre : list (nat * nat)) (col a : nat) : M nat :=
  match wcr_epi c with
  | None => ret a
  | Some e => wcr_epi_eval_pre e pre (wcv_lits cv) (wci_c0 iv) a col (wci_c0 iv)
  end.

Definition gen_wcr_epi_carry_first (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (col0 acc_out : nat) (co : nat) : M (list cldk_epi_stmt) :=
  let grp := wcr_group c in
  let bid := if Nat.eqb co 0 then "%cl_bar_id0"%string else "%cl_bar_id1"%string in
  let bcnt := "%cl_bar_cnt"%string in
  hdr <- region (
    vs <- mmap (fun _ => fresh) (seq 0 64) ;;
    (match vs with
     | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) 128 grp d0 ds))
     | [] => ret tt
     end) ;;;
    cbase <- ib "arith.addi" col0 (wcv_q2 cv) ;;
    ret (vs, cbase)) ;;
  let '((vs, cbase), hdr_stmt) := hdr in
  writes <- mmap (fun q =>
    let cb := 4 + 16 * co + q in
    pre <- region (
      col0q <- (if Nat.eqb q 0 then ret cbase else imm "arith.addi" cbase (8 * q)) ;;
      col1q <- imm "arith.addi" col0q 1 ;;
      pr <- gen_wcr_preload_col c col0q ;;
      let eval_b (pr_i : list (nat * nat)) (col reg_i : nat) : M nat :=
        w <- gen_wcr_eval_word_pre c iv cv pr_i col (nth reg_i vs 0) ;;
        s <- bin "arith.addf" f32t (wcv_seed cv) w ;;
        op1 "arith.bitcast" i32t [(s, f32t)] [] in
      b0 <- eval_b (fst pr) col0q (4 * q) ;;
      b1 <- eval_b (snd pr) col1q (4 * q + 1) ;;
      b2 <- eval_b (fst pr) col0q (4 * q + 2) ;;
      b3 <- eval_b (snd pr) col1q (4 * q + 3) ;;
      ret (b0, b1, b2, b3)) ;;
    let '((b0, b1, b2, b3), pre_stmt) := pre in
    tg <- wcr_epb_tag ;;
    let ln := mk_cp_line (vreg (wcv_lt16_64 cv)) 0 2048 ""%string 16 None [] in
    ret (CkEpiCarryWrite cb pre_stmt
           (NvvmSmemStoreVec4N tg (mk_smem_slot_ref cb 0) ((b0, b1, b2, b3), ln) [])
           AsyncSkip)) (seq 0 16) ;;
  ret (CkEpiSc hdr_stmt :: writes ++ [CkEpiConsBar bid bcnt]).

Definition gen_wcr_epi_carry_mid (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (col0 acc_out : nat) (co : nat) : M (list cldk_epi_stmt) :=
  let grp := wcr_group c in
  let bid := if Nat.eqb co 0 then "%cl_bar_id0"%string else "%cl_bar_id1"%string in
  let bcnt := "%cl_bar_cnt"%string in
  hdr <- region (
    vs <- mmap (fun _ => fresh) (seq 0 64) ;;
    (match vs with
     | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) 128 grp d0 ds))
     | [] => ret tt
     end) ;;;
    cbase <- ib "arith.addi" col0 (wcv_q2 cv) ;;
    ret (vs, cbase)) ;;
  let '((vs, cbase), hdr_stmt) := hdr in
  read_pairs <- mmap (fun q =>
    let cb := 4 + 16 * co + q in
    d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
    tg <- wcr_epb_tag ;;
    let ln := mk_cp_line (vreg (wcv_lt16_64 cv)) 0 2048 ""%string 16 None [] in
    let ld_op := NvvmSmemLoadVec4At tg d0 d1 d2 d3 (mk_smem_slot_ref cb 0) ln in
    post <- region (
      col0q <- (if Nat.eqb q 0 then ret cbase else imm "arith.addi" cbase (8 * q)) ;;
      col1q <- imm "arith.addi" col0q 1 ;;
      pr <- gen_wcr_preload_col c col0q ;;
      let upd (pr_i : list (nat * nat)) (col reg_i old_i32 : nat) : M nat :=
        old_f <- op1 "arith.bitcast" f32t [(old_i32, i32t)] [] ;;
        w <- gen_wcr_eval_word_pre c iv cv pr_i col (nth reg_i vs 0) ;;
        s <- bin "arith.addf" f32t old_f w ;;
        op1 "arith.bitcast" i32t [(s, f32t)] [] in
      b0 <- upd (fst pr) col0q (4 * q) d0 ;;
      b1 <- upd (snd pr) col1q (4 * q + 1) d1 ;;
      b2 <- upd (fst pr) col0q (4 * q + 2) d2 ;;
      b3 <- upd (snd pr) col1q (4 * q + 3) d3 ;;
      ret (b0, b1, b2, b3)) ;;
    ret (CkEpiCarryRead cb AsyncSkip ld_op (snd post), (cb, fst post))) (seq 0 16) ;;
  let reads := map fst read_pairs in
  writes <- mmap (fun item =>
    let '(cb, (b0, b1, b2, b3)) := item in
    tg <- wcr_epb_tag ;;
    let ln := mk_cp_line (vreg (wcv_lt16_64 cv)) 0 2048 ""%string 16 None [] in
    ret (CkEpiCarryWrite cb AsyncSkip
           (NvvmSmemStoreVec4N tg (mk_smem_slot_ref cb 0) ((b0, b1, b2, b3), ln) [])
           AsyncSkip)) (map snd read_pairs) ;;
  ret (CkEpiSc hdr_stmt :: reads ++ [CkEpiConsBar bid bcnt] ++ writes ++ [CkEpiConsBar bid bcnt]).

Definition gen_wcr_epi_carry_last (c : wcrc) (iv : wcr_init) (cv : wcr_cons_v)
    (row0 col0 leaf_col0 acc_out : nat) (co : nat) : M (list cldk_epi_stmt) :=
  let grp := wcr_group c in
  let out_cols := wcr_leaves c in
  let bid := if Nat.eqb co 0 then "%cl_bar_id0"%string else "%cl_bar_id1"%string in
  let bcnt := "%cl_bar_cnt"%string in
  hdr <- region (
    vs <- mmap (fun _ => fresh) (seq 0 64) ;;
    (match vs with
     | d0 :: ds => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) 128 grp d0 ds))
     | [] => ret tt
     end) ;;;
    rbase <- ib "arith.addi" row0 (wcv_w16g cv) ;;
    cbase <- ib "arith.addi" col0 (wcv_q2 cv) ;;
    lbase <- ib "arith.addi" leaf_col0 (wcv_q2 cv) ;;
    r1 <- imm "arith.addi" rbase 8 ;;
    ok0 <- cmp ULt idx rbase 3 ;;
    ok1 <- cmp ULt idx r1 3 ;;
    rb0 <- imm "arith.muli" rbase out_cols ;;
    rb1 <- imm "arith.muli" r1 out_cols ;;
    ret (vs, cbase, lbase, ok0, ok1, rb0, rb1)) ;;
  let '((vs, cbase, lbase, ok0, ok1, rb0, rb1), hdr_stmt) := hdr in
  reads <- mmap (fun q =>
    let cb := 4 + 16 * co + q in
    d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
    tg <- wcr_epb_tag ;;
    let ln := mk_cp_line (vreg (wcv_lt16_64 cv)) 0 2048 ""%string 16 None [] in
    let ld_op := NvvmSmemLoadVec4At tg d0 d1 d2 d3 (mk_smem_slot_ref cb 0) ln in
    post <- region (
      col0q <- (if Nat.eqb q 0 then ret cbase else imm "arith.addi" cbase (8 * q)) ;;
      col1q <- imm "arith.addi" col0q 1 ;;
      lcol <- (if Nat.eqb q 0 then ret lbase else imm "arith.addi" lbase (8 * q)) ;;
      pr <- gen_wcr_preload_col c col0q ;;
      let upd (pr_i : list (nat * nat)) (col reg_i old_i32 : nat) : M nat :=
        old_f <- op1 "arith.bitcast" f32t [(old_i32, i32t)] [] ;;
        w <- gen_wcr_eval_word_pre c iv cv pr_i col (nth reg_i vs 0) ;;
        bin "arith.addf" f32t old_f w in
      a0 <- upd (fst pr) col0q (4 * q) d0 ;;
      b0 <- upd (snd pr) col1q (4 * q + 1) d1 ;;
      a1 <- upd (fst pr) col0q (4 * q + 2) d2 ;;
      b1 <- upd (snd pr) col1q (4 * q + 3) d3 ;;
      st0 <- region (
        ix0 <- ib "arith.addi" rb0 lcol ;;
        tg0 <- wcr_epb_tag ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg0 [a0; b0] 2 (wcr_cty c) (wcr_ctext c) ix0 8))) ;;
      emit (AsyncLocalIf (vreg ok0) (snd st0)) ;;;
      st1 <- region (
        ix1 <- ib "arith.addi" rb1 lcol ;;
        tg1 <- wcr_epb_tag ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg1 [a1; b1] 2 (wcr_cty c) (wcr_ctext c) ix1 8))) ;;
      emit (AsyncLocalIf (vreg ok1) (snd st1))) ;;
    ret (CkEpiCarryRead cb AsyncSkip ld_op (snd post))) (seq 0 16) ;;
  ret (CkEpiSc hdr_stmt :: reads ++ [CkEpiConsBar bid bcnt]).

(** ** Assemble the [cldkernel] *)

Definition gen_wcr_kernel (c : wcrc) : M cldkernel :=
  ini <- region (gen_wcr_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (gen_wcr_prod_pre c iv) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  psiv <- fresh ;;
  let psiv_opt := if wcr_use_carry c then Some psiv else None in
  ptile <- region (gen_wcr_prod_tile c iv pv ptiv psiv_opt) ;;
  let pt := fst ptile in
  pk <- fresh ;;
  pmid <- region (icast pk i32t) ;;
  let pki := fst pmid in
  let tmas := wcr_prod_tma_plan c iv pv pt pki in
  (* Consumer *)
  cpre <- region (gen_wcr_cons_pre c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  csiv <- fresh ;;
  let csiv_opt := if wcr_use_carry c then Some csiv else None in
  ctile <- region (
    rc <- gen_wcr_tile_coords c iv ctiv csiv_opt ;;
    let '(cta_row, col0, leaf_col0) := rc in
    row0 <- (if wcr_half_rows c then ret cta_row else ib "arith.addi" cta_row (wcv_j64 cv)) ;;
    acc0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) (wcr_width c) (wcr_group c))) ;;;
    fc <- (if wcr_use_carry c then cmp Eq idx csiv (wci_c0 iv) else ret (wci_warp_lead iv)) ;;
    lc <- (if wcr_use_carry c then cmp Eq idx csiv (wci_steps_last iv) else ret (wci_warp_lead iv)) ;;
    ret (row0, col0, leaf_col0, acc0, fc, lc)) ;;
  let '(row0, col0, leaf_col0, acc0, fc, lc) := fst ctile in
  ck <- fresh ;; acc_arg <- fresh ;; acc_out <- fresh ;; last_iv <- fresh ;;
  iss <- region (gen_wcr_iss c iv cv acc_arg) ;;
  let '(acc_next, iss_stmt) := iss in
  cmid <- region (
    pend <- cmp Ne idx ck (wci_c0 iv) ;;
    ret pend) ;;
  let pend := fst cmid in
  epi_plan <- (
    if wcr_use_carry c then
      f0 <- gen_wcr_epi_carry_first c iv cv col0 acc_out 0 ;;
      f1 <- gen_wcr_epi_carry_first c iv cv col0 acc_out 1 ;;
      m0 <- gen_wcr_epi_carry_mid c iv cv col0 acc_out 0 ;;
      m1 <- gen_wcr_epi_carry_mid c iv cv col0 acc_out 1 ;;
      l0 <- gen_wcr_epi_carry_last c iv cv row0 col0 leaf_col0 acc_out 0 ;;
      l1 <- gen_wcr_epi_carry_last c iv cv row0 col0 leaf_col0 acc_out 1 ;;
      ret (CkEpiSteps (vreg fc) (vreg lc) (wcr_steps c)
             (fun co => if Nat.eqb co 0 then f0 else f1)
             (fun co => if Nat.eqb co 0 then m0 else m1)
             (fun co => if Nat.eqb co 0 then l0 else l1))
    else if wcr_store c then
      b0 <- gen_wcr_epi_bulk_for_c c iv cv row0 col0 acc_out 0 ;;
      b1 <- gen_wcr_epi_bulk_for_c c iv cv row0 col0 acc_out 1 ;;
      ret (CkEpiFlat (fun co => if Nat.eqb co 0 then b0 else b1))
    else
      e0 <- gen_wcr_epi_global c iv cv row0 col0 leaf_col0 acc_out ;;
      ret (CkEpiShared e0)) ;;
  let steps_opt :=
    if wcr_use_carry c then
      Some (mk_cldk_steps_loop (vreg psiv) (vreg csiv) (vreg (wci_steps_up iv))
              "%cl_psg"%string "%cl_csg"%string (wcr_steps c))
    else None in
  ret (mk_cldkernel
         (snd ini)
         "%cl_init_lead"%string "%cl_init_one"%string "%cl_init_cons"%string
         "%cl_is_cons"%string "%cl_is_c0"%string "%cl_prod_lead"%string
         40 232
         (vreg ctiv) (vreg ptiv)
         (vreg (wci_bid iv)) (vreg (wci_tiles iv)) (vreg (wci_grid iv))
         "%cl_ctg"%string "%cl_cg"%string "%cl_ptg"%string "%cl_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wci_chunks iv)) (vreg (wci_ticks iv))
         "%cl_prod_par"%string "%cl_cons_par"%string
         "%cl_prev_tok"%string "%cl_last_tok"%string
         "%cl_prev_r"%string "%cl_last_r"%string
         (vreg (wci_warp_mask iv)) (vreg (wci_warp_lead iv)) (vreg (wci_other iv))
         "%cl_tx_bytes"%string (wcr_tx_bytes c)
         steps_opt
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip
         (snd cpre) (snd ctile)
         [LaWgAcc (vreg acc_arg) (vreg acc0) (vreg acc_next) (vreg acc_out) (wcr_width c) (wcr_group c)]
         AsyncSkip iss_stmt (snd cmid) (vreg pend) (vreg last_iv) "%cl_last_g"%string
         epi_plan).

Definition wcr_kernel (c : wcrc) : cldkernel :=
  fst (gen_wcr_kernel c (mk_gst (S (wcr_group c)) [])).

(** ** Gate, soundness theorem, and printed body *)

Definition wcr_prog (c : wcrc) (k : cldkernel) : async_mlir_stmt :=
  cldk_prog (wcr_n_cons c) (wcr_R c) k.

Definition wcr_print_prog (c : wcrc) (k : cldkernel) : async_mlir_stmt :=
  cldk_print_prog (wcr_n_cons c) (wcr_R c) k.

Definition wcr_uc (c : wcrc) (k : cldkernel) : list string :=
  stmt_branch_conds (wcr_prog c k).

Definition wcr_mask_ssa (c : wcrc) (k : cldkernel) : string :=
  match ctp_mc_both (cldk_prod_tmas k) with
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ (Some m) _ :: _ => m
  | _ => ""%string
  end.

Definition wcr_lay_okb (c : wcrc) : bool :=
  cldk_lay_okb (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
    (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_bulk_b c) (wcr_carry_b c).

Definition wcr_gate (c : wcrc) (k : cldkernel) : bool :=
  wcr_lay_okb c &&
  cldk_gate (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
    (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_split_b c)
    (wcr_bulk_b c) (wcr_carry_b c) [wcr_group c]
    (wcr_mask_ssa c k) (fun _ => 1) (fun _ => wcr_mc_half_bytes c)
    (wcr_uc c k) (wcr_sig c) (wcr_plan c) k.

Definition wcr_cp (c : wcrc) : cld_params :=
  cldk_cp (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
    (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_bulk_b c) (wcr_carry_b c) [wcr_group c].

Definition wcr_layout (c : wcrc) : clayout := cld_layout (wcr_cp c).

Definition wcr_role_lists (c : wcrc) (bo : list nat -> bool) (tc : list nat -> nat)
    (T C : nat) (k : cldkernel) : list (list epoch_action) :=
  cldk_role_lists (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
    (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_split_b c)
    (wcr_bulk_b c) (wcr_carry_b c) [wcr_group c] bo tc T C k.

Definition wcr_trace (c : wcrc) (bo : list nat -> bool) (tc : list nat -> nat)
    (T C : nat) (k : cldkernel) : role_progs :=
  cldk_trace (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
    (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_split_b c)
    (wcr_bulk_b c) (wcr_carry_b c) [wcr_group c] bo tc T C k.

Theorem wcr_gate_sound : forall c k,
  wcr_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    cluster_wf (wcr_layout c) (wcr_role_lists c bo tc T C k) /\
    cluster_safe (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) /\
    cluster_phased_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) /\
    exists tr, cluster_phased_run_mc (cld_st0 (wcr_cp c)) (wcr_trace c bo tc T C k) tr /\
      forall t r i a m, ctreach cld_threads (wcr_trace c bo tc T C k) t ->
        i < cld_threads r -> nth_error (wcr_trace c bo tc T C k r) (tm_pc t r i) = Some a ->
        lead_only a = false \/ i = 0 -> cluster_act_mbar a = Some m -> ctact t r i a <> None ->
        match a with
        | ActMbarTryWait _ _ _ _ => run_phase tr r (tm_pc t r i) <= tm_phase t m
        | _ => tm_phase t m = run_phase tr r (tm_pc t r i)
        end.
Proof.
  intros c k H bo tc T C HC.
  unfold wcr_gate in H; apply andb_prop in H as [Hlay Hg].
  exact (cldk_gate_sound (wcr_rs_spec c) (wcr_n_cons c) (wcr_R c)
           (wcr_local_b c) (wcr_mc_b0 c) (wcr_mc_b1 c) (wcr_split_b c)
           (wcr_bulk_b c) (wcr_carry_b c) [wcr_group c] Hlay
           (wcr_mask_ssa c k) (fun _ => 1) (fun _ => wcr_mc_half_bytes c)
           (wcr_uc c k) (wcr_sig c) (wcr_plan c) k Hg bo tc T C HC).
Qed.

Definition wcr_print_body (rp : normalized_primitive -> option string)
    (rt : normalized_type -> option string) (c : wcrc) (ind : string) (k : cldkernel) : string :=
  let prog := wcr_print_prog c k in
  let vp := ext_validator_prog (wcr_prog c k) in
  let la (_ : string) : string := ""%string in
  ext_preamble (wcr_rs_spec c) (fun _ => 128) (wcr_plan c) ind vp prog ++
  print_async_mlir_stmt_with_la la (pckx_kernel_hook rp rt (wcr_rs_spec c)) None ind prog.
