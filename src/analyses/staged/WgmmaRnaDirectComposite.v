(** * The Hopper S3 direct-RNE [wgmma] composite terms (KCert #1706 Wave 3 Slice 2)

    Unified producer/consumer [pckernel] generator (analyses/staged/AsyncWgmmaPhasedKernel.v) covering
    all [WgmmaRnaDirectPrinter] routes on [h100@v0]:
    - SS direct RNE ([wrd_rs = false]): wide ([width = 256], 2-sub-box contiguous B TMA load, 197 KiB SMEM)
      and narrow ([width = 128], 132 KiB SMEM), 2C+1P (384 threads) or half-rows 1C+1P (256 threads),
      optional [split_k] ([gpu.block_id z] slice offset + workspace slab offset), optional column-first
      raster, optional unused [%tmo] arg when caller supplies store map, and optional general scalar epilogue
      ([wrd_epilogue], including declared software unary functions [FloatSoftwareUnary]);
    - RS register-A direct RNE ([wrd_rs = true], Option A proxy fence): wide ([width = 256], 4-sub-box
      contiguous X TMA load + 2-sub-box contiguous B TMA load, 197 KiB SMEM), 2C+1P (384 threads),
      clamped 64-bit [NvvmSmemLoadVec2At] + exact integer RNE rounding ([wra_rne_graph_word]),
      [NvvmFenceProxyAsync "cta"], [NvvmWgmmaMmaAsyncRs] inline PTX, rolled chunk loop covering both K4
      and short-K, optional [swap] (transposed publish), optional batched [gt_batch_rows], optional
      [weight_stream_rne] rank-4 X TMA + padded OC guard, and optional general scalar epilogue.

    Gate theorem [wrd_gate_sound] proves [bridge_safe /\ thread_phased] for every branch oracle,
    every tile count [T], and every positive chunk count [C >= 1] via [AsyncWgmmaPhasedKernel.pck_gate_sound]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingOps FloatingSoftware
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps
  NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import LaunchContext EpochState EpochStep WgmmaTf32Contraction.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncGenMonad PhasedRingDef AsyncWgmmaPhasedKernel.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** General scalar epilogue representation (including [FloatSoftwareUnary]) *)

Inductive wrd_epi_op : Type :=
| WrdEpiBin (dst : nat) (name : string) (a b : nat)
| WrdEpiFma (dst a b c : nat)
| WrdEpiCmp (dst : nat) (pred : floating_predicate) (a b : nat)
| WrdEpiSel (dst k a b : nat)
| WrdEpiSoft (dst : nat) (alg : floating_software_algorithm) (a : nat)
| WrdEpiLoad (dst view pos : nat).

Record wrd_epilogue : Type := mk_wrd_epilogue {
  we_dot : nat;
  we_row : nat;
  we_col : nat;
  we_outs : list nat;
  we_stored : nat;
  we_lits : list (nat * Z);
  we_views : list (nat * (normalized_type * string));
  we_ops : list wrd_epi_op
}.

(** ** Configuration *)

Record wrdc : Type := mk_wrdc {
  wrd_rs : bool;
  wrd_narrow : bool;
  wrd_n64 : bool;
  wrd_half_rows : bool;
  wrd_a64 : bool;
  wrd_has_tmo : bool;
  wrd_col_first : bool;
  wrd_swap : bool;
  wrd_batched_rb : nat;
  wrd_splits : nat;
  wrd_stream : option (nat * nat);
  wrd_m : nat;
  wrd_n : nat;
  wrd_k : nat;
  wrd_grid : nat;
  wrd_aty : normalized_type;
  wrd_bty : normalized_type;
  wrd_cty : normalized_type;
  wrd_atext : string;
  wrd_btext : string;
  wrd_ctext : string;
  wrd_reads : list (nat * normalized_type * string);
  wrd_epi : option wrd_epilogue
}.

Definition wrd_width (c : wrdc) : nat := if wrd_n64 c then 64 else if wrd_narrow c then 128 else 256.
Definition wrd_tile_rows (c : wrdc) : nat := if wrd_half_rows c then 64 else 128.
Definition wrd_n_cons (c : wrdc) : nat := if wrd_half_rows c then 1 else 2.
Definition wrd_prod_threads : nat := 128.
Definition wrd_R : nat := 4.
Definition wrd_ob : list nat := [0; 1].

Definition wrd_tma (c : wrdc) : nat := 5 + List.length (wrd_reads c).
Definition wrd_tmb (c : wrdc) : nat := 6 + List.length (wrd_reads c).
Definition wrd_tmo (c : wrdc) : nat := 7 + List.length (wrd_reads c).
Definition wrd_group (c : wrdc) : nat := (if wrd_has_tmo c then 8 else 7) + List.length (wrd_reads c).

Definition wrd_a_slot_bytes (c : wrdc) : nat := if wrd_a64 c then 8192 else 16384.
Definition wrd_b_slot_bytes (c : wrdc) : nat := if wrd_n64 c then 8192 else if wrd_narrow c then 16384 else 32768.
Definition wrd_tx_bytes (c : wrdc) : nat := wrd_a_slot_bytes c + wrd_b_slot_bytes c.

Definition wrd_rs_spec (c : wrdc) : ring_spec :=
  mk_ring_spec
    (seq 0 (S (wrd_n_cons c)))
    wrd_R
    (fun _ => wrd_R)
    (fun b => wrd_R * b)
    wrd_R
    true
    (fun m => Nat.leb wrd_R m)
    (fun _ => 2).

Definition wrd_plan (c : wrdc) : smem_plan :=
  let asb := wrd_a_slot_bytes c in
  let bsb := wrd_b_slot_bytes c in
  let a_total := wrd_R * asb in
  let mbar_off := a_total + wrd_R * bsb in
  mk_smem_plan
    [mk_smem_region 0 0 asb; mk_smem_region 1 a_total bsb]
    mbar_off
    (mbar_off + 1120).

Definition wrd_sig (c : wrdc) : list (string * string) :=
  [(vreg 0, wrd_atext c); (vreg 1, wrd_btext c); (vreg 2, wrd_ctext c);
   (vreg 3, "index"%string); (vreg 4, "index"%string)] ++
  map (fun rd => (vreg (fst (fst rd)), snd rd)) (wrd_reads c) ++
  [(vreg (wrd_tma c), "memref<32xi32>"%string);
   (vreg (wrd_tmb c), "memref<32xi32>"%string)] ++
  (if wrd_has_tmo c then [(vreg (wrd_tmo c), "memref<32xi32>"%string)] else []).

Definition wrd_slice_const (s : nat) : Z := wg_descriptor_encode (wgg_a_descriptor 0 s).

(** ** Helpers in [AsyncGenMonad] *)

Definition gpuid_z (name : string) : M nat :=
  op1 name idx [] [("dimension"%string, DimensionAttribute AxisZ)].

Definition epb_tag : M string :=
  n <- fresh ;; ret ("%epb_" ++ nvvm_nat n)%string.

Fixpoint wrd_find (id : nat) (env : list (nat * nat)) : nat :=
  match env with
  | [] => 0
  | (k, v) :: r => if Nat.eqb k id then v else wrd_find id r
  end.

Definition wrd_remap_prim (env : list (nat * nat)) (p : normalized_primitive) : M (list (nat * nat)) :=
  let ops := map (fun ot => (wrd_find (fst ot) env, snd ot)) (primitive_operands p) in
  match primitive_results p with
  | [(rid, rty)] =>
      r <- fresh ;;
      emit (AsyncPrim (mkp (primitive_name p) ops [(r, rty)] (primitive_attributes p))) ;;;
      ret ((rid, r) :: env)
  | _ =>
      emit (AsyncPrim (mkp (primitive_name p) ops [] (primitive_attributes p))) ;;;
      ret env
  end.

Fixpoint wrd_remap_prims (env : list (nat * nat)) (ps : list normalized_primitive) : M (list (nat * nat)) :=
  match ps with
  | [] => ret env
  | p :: r => env' <- wrd_remap_prim env p ;; wrd_remap_prims env' r
  end.

(** Emit a declared [FloatSoftwareUnary] expansion as pure [AsyncPrim] ops (branchless for [erf]). *)
Definition wrd_emit_soft (alg : floating_software_algorithm) (x : nat) : M nat :=
  match alg with
  | SoftwareFP32ExpV2 =>
      env <- wrd_remap_prims [(0, x)] software_exp_canonical_expansion ;;
      ret (wrd_find 1 env)
  | SoftwareFP32ExpApproxV1 =>
      env <- wrd_remap_prims [(0, x)] software_exp_approx_expansion ;;
      ret (wrd_find 1 env)
  | SoftwareFP32LogApproxV1 =>
      env <- wrd_remap_prims [(0, x)] software_log_approx_expansion ;;
      ret (wrd_find 1 env)
  | SoftwareFP32Log1pApproxV1 =>
      env <- wrd_remap_prims [(0, x)] software_log1p_approx_expansion ;;
      ret (wrd_find 1 env)
  | SoftwareFP32ErfApproxV1 =>
      e1 <- wrd_remap_prims [(0, x)] software_erf_prefix ;;
      e2 <- wrd_remap_prims e1 software_erf_small_body ;;
      e3 <- wrd_remap_prims e2 software_erf_large_body ;;
      sel f32t (wrd_find software_erf_flag e3)
               (wrd_find software_erf_small_output e3)
               (wrd_find software_erf_large_output e3)
  end.

Definition wrd_epi_lits (e : wrd_epilogue) : M (list (nat * nat)) :=
  mmap (fun lw => v <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral (snd lw) f32t))] ;;
                  ret (fst lw, v)) (we_lits e).

Definition wrd_epi_view_ty (e : wrd_epilogue) (view : nat) : normalized_type :=
  match find (fun b => Nat.eqb (fst b) view) (we_views e) with
  | Some (_, (ty, _)) => ty
  | None => f32t
  end.

Definition wrd_epi_step (e : wrd_epilogue) (env : list (nat * nat)) (o : wrd_epi_op) : M (list (nat * nat)) :=
  let v id := wrd_find id env in
  match o with
  | WrdEpiBin d name a b =>
      r <- op1 name f32t [(v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WrdEpiFma d a b c =>
      r <- op1 "math.fma" f32t [(v a, f32t); (v b, f32t); (v c, f32t)] [] ;; ret ((d, r) :: env)
  | WrdEpiCmp d p a b =>
      r <- op1 "arith.cmpf" i1t [(v a, f32t); (v b, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate p))] ;;
      ret ((d, r) :: env)
  | WrdEpiSel d k a b =>
      r <- op1 "arith.select" f32t [(v k, i1t); (v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | WrdEpiSoft d alg a =>
      r <- wrd_emit_soft alg (v a) ;; ret ((d, r) :: env)
  | WrdEpiLoad d view pos =>
      r <- op1 "memref.load" f32t [(view, wrd_epi_view_ty e view); (v pos, idx)] [] ;; ret ((d, r) :: env)
  end.

Fixpoint wrd_epi_steps (e : wrd_epilogue) (env : list (nat * nat)) (ops : list wrd_epi_op) : M (list (nat * nat)) :=
  match ops with
  | [] => ret env
  | o :: r => env' <- wrd_epi_step e env o ;; wrd_epi_steps e env' r
  end.

Definition wrd_epi_eval (e : wrd_epilogue) (lits : list (nat * nat)) (acc row col gi : nat) : M nat :=
  let env0 := (we_dot e, acc) :: (we_row e, row) :: (we_col e, col) :: map (fun o => (o, gi)) (we_outs e) ++ lits in
  env <- wrd_epi_steps e env0 (we_ops e) ;;
  ret (wrd_find (we_stored e) env).

(** ** Per-CTA shared init values *)

Record wrd_init : Type := mk_wrd_init {
  wi_c0 : nat; wi_c1 : nat;
  wi_tid : nat; wi_bid : nat;
  wi_zero32 : nat; wi_one32 : nat; wi_ticks : nat; wi_zero64 : nat;
  wi_row_groups : nat; wi_row_groups32 : nat;
  wi_tiles : nat; wi_grid : nat;
  wi_chunks : nat; wi_chunks_m1 : nat;
  wi_slice_k : nat; wi_slab_off : nat
}.

Definition gen_wrd_init (c : wrdc) : M wrd_init :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  zero32 <- kconst i32t 0 ;; one32 <- kconst i32t 1 ;;
  ticks <- kconst i32t 10000000 ;; zero64 <- kconst i64t 0 ;;
  let tr := wrd_tile_rows c in
  let cg := wrd_n c / wrd_width c in
  rows_eff <- (if wrd_swap c then
                 rs_none <- cmp Eq idx 3 c0 ;;
                 cP <- kidx (wrd_m c) ;;
                 sel idx rs_none c0 cP
               else ret 3) ;;
  r1 <- imm "arith.addi" rows_eff (tr - 1) ;;
  rg <- imm "arith.divui" r1 tr ;;
  rg32 <- icast rg i32t ;;
  tiles <- imm "arith.muli" rg cg ;;
  cgrid <- kidx (wrd_grid c) ;;
  let nch := if Nat.eqb (wrd_splits c) 0 then wrd_k c / 32 else wrd_k c / 32 / wrd_splits c in
  chunks <- kidx nch ;;
  chunks_m1 <- kidx (nch - 1) ;;
  sl <- (if Nat.eqb (wrd_splits c) 0 then ret (c0, c0)
         else
           slice <- gpuid_z "gpu.block_id" ;;
           sk <- ib "arith.muli" slice chunks ;;
           so <- imm "arith.muli" slice (wrd_m c * wrd_n c) ;;
           ret (sk, so)) ;;
  ret (mk_wrd_init c0 c1 tid bid zero32 one32 ticks zero64 rg rg32 tiles cgrid chunks chunks_m1 (fst sl) (snd sl)).

(** ** Tile coordinate helper (shared by producer and consumer, row-first or column-first) *)

Definition gen_wrd_tile_coords (c : wrdc) (iv : wrd_init) (tile : nat) : M (nat * nat) :=
  let tr := wrd_tile_rows c in
  let w := wrd_width c in
  let cg := wrd_n c / w in
  if wrd_col_first c then
    t32 <- icast tile i32t ;;
    rg32 <- bin "arith.remui" i32t t32 (wi_row_groups32 iv) ;;
    cg32 <- bin "arith.divui" i32t t32 (wi_row_groups32 iv) ;;
    rg <- op1 "arith.index_cast" idx [(rg32, i32t)] [] ;;
    cgv <- op1 "arith.index_cast" idx [(cg32, i32t)] [] ;;
    row <- imm "arith.muli" rg tr ;;
    col <- imm "arith.muli" cgv w ;;
    ret (row, col)
  else
    rg <- imm "arith.divui" tile cg ;;
    cgv <- imm "arith.remui" tile cg ;;
    row <- imm "arith.muli" rg tr ;;
    col <- imm "arith.muli" cgv w ;;
    ret (row, col).

(** ** Producer setup, tile coords, chunk coords, and TMA op list *)

Record wrd_prod_v : Type := mk_wrd_prod_v {
  wpv_tmap : nat; wpv_tmbp : nat;
  wpv_i32_1 : nat; wpv_i32_2 : nat; wpv_i32_3 : nat; wpv_i32_32 : nat; wpv_i32_128 : nat
}.

Definition gen_wrd_prod_pre (c : wrdc) : M wrd_prod_v :=
  tmap <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmap (wrd_tma c))) ;;;
  tmbp <- fresh ;; emit (AsyncNvvm (NvvmTmapPtr tmbp (wrd_tmb c))) ;;;
  i1 <- kconst i32t 1 ;; i2 <- kconst i32t 2 ;; i3 <- kconst i32t 3 ;;
  i32 <- kconst i32t 32 ;; i128 <- kconst i32t 128 ;;
  ret (mk_wrd_prod_v tmap tmbp i1 i2 i3 i32 i128).

Record wrd_ptile_v : Type := mk_wrd_ptile_v {
  wpt_prowi : nat; wpt_pcoli : nat; wpt_pcoli1 : nat;
  wpt_pc0 : nat; wpt_pc1 : nat; wpt_pc2 : nat; wpt_pc3 : nat;
  wpt_bki : nat; wpt_pimgi : nat
}.

Definition gen_wrd_prod_tile (c : wrdc) (iv : wrd_init) (pv : wrd_prod_v) (ptiv : nat) : M wrd_ptile_v :=
  rc <- gen_wrd_tile_coords c iv ptiv ;;
  let prow := fst rc in let pcol := snd rc in
  prowi <- icast prow i32t ;;
  if wrd_rs c then
    pc0 <- bin "arith.divui" i32t prowi (wpv_i32_32 pv) ;;
    pc1 <- bin "arith.addi" i32t pc0 (wpv_i32_1 pv) ;;
    pc2 <- bin "arith.addi" i32t pc0 (wpv_i32_2 pv) ;;
    pc3 <- bin "arith.addi" i32t pc0 (wpv_i32_3 pv) ;;
    ci <- (match wrd_stream c with
           | Some (_, Qb) =>
               pimg <- imm "arith.divui" pcol Qb ;;
               psq <- imm "arith.remui" pcol Qb ;;
               pcoli <- icast psq i32t ;;
               pimgi <- icast pimg i32t ;;
               ret (pcoli, pimgi)
           | None =>
               pcoli <- icast pcol i32t ;;
               ret (pcoli, wi_zero32 iv)
           end) ;;
    let pcoli := fst ci in let pimgi := snd ci in
    pcoli1 <- bin "arith.addi" i32t pcoli (wpv_i32_128 pv) ;;
    bki <- (if Nat.eqb (wrd_batched_rb c) 0 then ret (wi_zero32 iv)
            else
              bq <- imm "arith.divui" pcol (wrd_batched_rb c) ;;
              bk <- imm "arith.muli" bq (wrd_k c) ;;
              icast bk i32t) ;;
    ret (mk_wrd_ptile_v prowi pcoli pcoli1 pc0 pc1 pc2 pc3 bki pimgi)
  else
    bcol <- (if Nat.eqb (wrd_batched_rb c) 0 then ret pcol
             else
               bq <- imm "arith.divui" prow (wrd_batched_rb c) ;;
               boff <- imm "arith.muli" bq (wrd_n c) ;;
               ib "arith.addi" boff pcol) ;;
    pcoli <- icast bcol i32t ;;
    pcoli1 <- bin "arith.addi" i32t pcoli (wpv_i32_128 pv) ;;
    ret (mk_wrd_ptile_v prowi pcoli pcoli1 prowi prowi prowi prowi (wi_zero32 iv) (wi_zero32 iv)).

Definition gen_wrd_prod_chunk_mid (c : wrdc) (iv : wrd_init) (pv : wrd_prod_v) (pt : wrd_ptile_v) (pk : nat)
    : M (nat * nat) :=
  pki <- (if Nat.eqb (wrd_splits c) 0 then icast pk i32t
          else pkg <- ib "arith.addi" pk (wi_slice_k iv) ;; icast pkg i32t) ;;
  if wrd_rs c then
    pkz0 <- bin "arith.muli" i32t pki (wpv_i32_32 pv) ;;
    pkz <- (if Nat.eqb (wrd_batched_rb c) 0 then ret pkz0
            else bin "arith.addi" i32t pkz0 (wpt_bki pt)) ;;
    ret (pki, pkz)
  else ret (pki, pki).

Definition wrd_prod_tma_ops (c : wrdc) (iv : wrd_init) (pv : wrd_prod_v) (pt : wrd_ptile_v) (pki pkz : nat)
    : list nvvm_op :=
  let z := vreg (wi_zero32 iv) in
  let m0 := mk_mbar_ref 0 in
  if wrd_rs c then
    let xcoords pc :=
      match wrd_stream c with
      | Some _ => [z; vreg pc; vreg pkz; vreg (wpt_pimgi pt)]
      | None => [z; vreg pc; vreg pkz]
      end in
    [NvvmCpAsyncBulkTensorLoadN "%pc_tma_x"%string (mk_smem_slot_ref 0 0) (vreg (wpv_tmap pv)) m0
       (0, xcoords (wpt_pc0 pt), 4096)
       [(4096, xcoords (wpt_pc1 pt), 4096);
        (8192, xcoords (wpt_pc2 pt), 4096);
        (12288, xcoords (wpt_pc3 pt), 4096)];
     NvvmCpAsyncBulkTensorLoadN "%pc_tma_b"%string (mk_smem_slot_ref 1 0) (vreg (wpv_tmbp pv)) m0
       (0, [z; vreg pki; vreg (wpt_pcoli pt)], 16384)
       [(16384, [z; vreg pki; vreg (wpt_pcoli1 pt)], 16384)]]
  else if wrd_narrow c then
    [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg (wpv_tmap pv)) m0 [z; vreg pki; vreg (wpt_prowi pt)] None (wrd_a_slot_bytes c);
     NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) (vreg (wpv_tmbp pv)) m0 [z; vreg pki; vreg (wpt_pcoli pt)] None (wrd_b_slot_bytes c)]
  else
    [NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) (vreg (wpv_tmap pv)) m0 [z; vreg pki; vreg (wpt_prowi pt)] None (wrd_a_slot_bytes c);
     NvvmCpAsyncBulkTensorLoadN "%pc_tma_b"%string (mk_smem_slot_ref 1 0) (vreg (wpv_tmbp pv)) m0
       (0, [z; vreg pki; vreg (wpt_pcoli pt)], 16384)
       [(16384, [z; vreg pki; vreg (wpt_pcoli1 pt)], 16384)]].

(** ** Consumer setup, RS fragment loads/RNE, WGMMA issue, and epilogue *)

Record wrd_cons_v : Type := mk_wrd_cons_v {
  wcv_w16g : nat; wcv_q2 : nat; wcv_j64 : nat; wcv_jbytes : nat;
  wcv_rs_h0b : nat; wcv_rs_h1b : nat; wcv_rs_pbase : nat;
  wcv_r13 : nat; wcv_r1 : nat; wcv_r4095 : nat; wcv_rmask : nat;
  wcv_lits : list (nat * nat)
}.

Definition gen_wrd_cons_pre (c : wrdc) (iv : wrd_init) : M wrd_cons_v :=
  let tid := wi_tid iv in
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
  jbytes <- bin "arith.muli" i64t jq c8192 ;;
  rsv <- (if wrd_rs c then
            wodd <- imm "arith.remui" warp 2 ;;
            wodd2 <- imm "arith.muli" wodd 2 ;;
            gh <- imm "arith.divui" g4 2 ;;
            gh1 <- imm "arith.remui" gh 2 ;;
            gq <- imm "arith.divui" g4 4 ;;
            gq4 <- imm "arith.muli" gq 4 ;;
            ch0 <- ib "arith.addi" wodd2 gh1 ;;
            chunk <- ib "arith.addi" ch0 gq4 ;;
            box <- imm "arith.divui" warp 2 ;;
            boxw <- imm "arith.muli" box 1024 ;;
            jw <- imm "arith.muli" j 2048 ;;
            base0 <- ib "arith.addi" jw boxw ;;
            godd <- imm "arith.remui" g4 2 ;;
            godd2 <- imm "arith.muli" godd 2 ;;
            base1 <- ib "arith.addi" base0 godd2 ;;
            let mk_hb (h : nat) : M nat :=
              kq <- imm "arith.addi" q (4 * h) ;;
              xr <- ib "arith.xori" chunk kq ;;
              x4 <- imm "arith.muli" xr 4 ;;
              k32 <- imm "arith.muli" kq 32 ;;
              b0 <- ib "arith.addi" base1 k32 ;;
              w <- ib "arith.addi" b0 x4 ;;
              wb <- imm "arith.muli" w 4 ;;
              icast wb i64t in
            h0b <- mk_hb 0 ;; h1b <- mk_hb 1 ;;
            pb0 <- imm "arith.muli" box 32 ;;
            pb1 <- imm "arith.muli" chunk 4 ;;
            pb2 <- ib "arith.addi" pb0 pb1 ;;
            pbase <- ib "arith.addi" pb2 godd2 ;;
            r13 <- kconst i32t 13 ;; r1 <- kconst i32t 1 ;;
            r4095 <- kconst i32t 4095 ;; rmask <- kconst i32t (-8192) ;;
            ret (h0b, h1b, pbase, r13, r1, r4095, rmask)
          else
            ret (wi_zero64 iv, wi_zero64 iv, wi_c0 iv, wi_zero32 iv, wi_zero32 iv, wi_zero32 iv, wi_zero32 iv)) ;;
  let '(h0b, h1b, pbase, r13, r1, r4095, rmask) := rsv in
  lits <- (match wrd_epi c with Some e => wrd_epi_lits e | None => ret [] end) ;;
  ret (mk_wrd_cons_v w16g q2 j64 jbytes h0b h1b pbase r13 r1 r4095 rmask lits).

(** Exact integer RNE rounding of one [i32] word ([wra_rne_graph_word]). *)
Definition gen_rs_rne_word (cv : wrd_cons_v) (x : nat) : M nat :=
  s <- bin "arith.shrui" i32t x (wcv_r13 cv) ;;
  l <- bin "arith.andi" i32t s (wcv_r1 cv) ;;
  t <- bin "arith.addi" i32t x (wcv_r4095 cv) ;;
  u <- bin "arith.addi" i32t t l ;;
  bin "arith.andi" i32t u (wcv_rmask cv).

(** Load and RNE-round the 4 K-steps of RS A-fragments from [X[s]] ([slot 0]). *)
Definition gen_rs_read_frags (cv : wrd_cons_v) : M (list (nat * nat * nat * nat)) :=
  mmap (fun u =>
    let load_half (hb : nat) : M (nat * nat) :=
      off <- (if Nat.eqb u 0 then ret hb
              else ku <- kconst i64t (Z.of_nat (1024 * u)) ;; bin "arith.addi" i64t hb ku) ;;
      tg <- tagq ;; d0 <- fresh ;; d1 <- fresh ;;
      emit (AsyncNvvm (NvvmSmemLoadVec2At tg d0 d1 (mk_smem_slot_ref 0 0)
                         (mk_cp_line (vreg off) 0 16384 ""%string 8 None []))) ;;;
      r0 <- gen_rs_rne_word cv d0 ;;
      r1 <- gen_rs_rne_word cv d1 ;;
      ret (r0, r1) in
    h0 <- load_half (wcv_rs_h0b cv) ;;
    h1 <- load_half (wcv_rs_h1b cv) ;;
    ret (fst h0, snd h0, fst h1, snd h1)) (seq 0 4).

(** Issue the 4 [wgmma] slices for K-step [u = 0..3], returning the final accumulator reg id. *)
Definition gen_wrd_iss_ss (c : wrdc) (iv : wrd_init) (cv : wrd_cons_v) (acc_in : nat) : M nat :=
  let w := wrd_width c in
  let grp := wrd_group c in
  let step (cur : nat) (u : nat) : M nat :=
    da <- fresh ;;
    emit (AsyncNvvm (NvvmSmemDescSw128 da (mk_smem_slot_ref 0 0) (wcv_jbytes cv) (wrd_slice_const u))) ;;;
    db <- fresh ;;
    emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wi_zero64 iv) (wrd_slice_const u))) ;;;
    dst <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncDesc (mk_acc_reg_ref_raw (vreg dst) (vreg cur) grp)
                       da db (mk_smem_slot_ref 0 0) (mk_smem_slot_ref 1 0) 64 w 8 1%Z 1%Z 1%Z)) ;;;
    ret dst in
  a1 <- step acc_in 0 ;;
  a2 <- step a1 1 ;;
  a3 <- step a2 2 ;;
  step a3 3.

Definition gen_wrd_iss_rs (c : wrdc) (iv : wrd_init) (acc_in : nat) (frags : list (nat * nat * nat * nat)) : M nat :=
  let w := wrd_width c in
  let grp := wrd_group c in
  let step (cur : nat) (u : nat) : M nat :=
    let '(a0, a1, a2, a3) := nth u frags (0, 0, 0, 0) in
    db <- fresh ;;
    emit (AsyncNvvm (NvvmSmemDescSw128 db (mk_smem_slot_ref 1 0) (wi_zero64 iv) (wrd_slice_const u))) ;;;
    tg <- tagq ;; dst <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaMmaAsyncRs tg (mk_acc_reg_ref_raw (vreg dst) (vreg cur) grp)
                       a0 a1 a2 a3 db (wi_one32 iv) (mk_smem_slot_ref 1 0) 64 w 8)) ;;;
    ret dst in
  a1 <- step acc_in 0 ;;
  a2 <- step a1 1 ;;
  a3 <- step a2 2 ;;
  step a3 3.

(** Pair publication helper: optional general epilogue on both words, then aligned [vector.store] of [vector<2xf32>]. *)
Definition gen_wrd_publish_pair (c : wrdc) (cv : wrd_cons_v) (row col idx0 a b : nat) (swap_cols : bool) : M unit :=
  ab <- (match wrd_epi c with
         | None => ret (a, b)
         | Some e =>
             idx1 <- imm "arith.addi" idx0 1 ;;
             if swap_cols then
               col1 <- imm "arith.addi" col 1 ;;
               x <- wrd_epi_eval e (wcv_lits cv) a row col idx0 ;;
               y <- wrd_epi_eval e (wcv_lits cv) b row col1 idx1 ;;
               ret (x, y)
             else
               col1 <- imm "arith.addi" col 1 ;;
               x <- wrd_epi_eval e (wcv_lits cv) a row col idx0 ;;
               y <- wrd_epi_eval e (wcv_lits cv) b row col1 idx1 ;;
               ret (x, y)
         end) ;;
  tg <- epb_tag ;;
  emit (AsyncNvvm (NvvmGlobalVecStore tg [fst ab; snd ab] 2 (wrd_cty c) (wrd_ctext c) idx0 8)).

(** SS tile epilogue ([ww_epilogue_complete_pairs_at]). *)
Definition gen_wrd_epi_ss (c : wrdc) (iv : wrd_init) (cv : wrd_cons_v) (row0 col0 acc_out : nat) : M unit :=
  let w := wrd_width c in
  let nregs := w / 2 in
  vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
  (match vs with
   | [] => ret tt
   | v0 :: vr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) w (wrd_group c) v0 vr))
   end) ;;;
  proww <- ib "arith.addi" row0 (wcv_w16g cv) ;;
  pcolq <- ib "arith.addi" col0 (wcv_q2 cv) ;;
  mfor 2 (fun h =>
    rr <- (if Nat.eqb h 0 then ret proww else imm "arith.addi" proww 8) ;;
    ok <- cmp ULt idx rr 3 ;;
    bd <- region (
      roff <- imm "arith.muli" rr (wrd_n c) ;;
      rbase <- (if Nat.eqb (wrd_splits c) 0 then ib "arith.addi" roff pcolq
                else rs <- ib "arith.addi" roff (wi_slab_off iv) ;; ib "arith.addi" rs pcolq) ;;
      mfor (nregs / 4) (fun jj =>
        let i := 4 * jj + 2 * h in
        ix <- (if Nat.eqb jj 0 then ret rbase else imm "arith.addi" rbase (8 * jj)) ;;
        let va := nth i vs 0 in let vb := nth (S i) vs 0 in
        match wrd_epi c with
        | None => gen_wrd_publish_pair c cv rr pcolq ix va vb false
        | Some _ =>
            epc <- (if Nat.eqb jj 0 then ret pcolq else imm "arith.addi" pcolq (8 * jj)) ;;
            gen_wrd_publish_pair c cv rr epc ix va vb false
        end)) ;;
    emit (AsyncLocalIf (vreg ok) (snd bd))).

(** RS tile epilogue ([wd_rs_epilogue_stream_tail]). *)
Definition gen_wrd_epi_rs (c : wrdc) (cv : wrd_cons_v) (row0 col0 acc_out : nat) : M unit :=
  let w := wrd_width c in
  let nregs := w / 2 in
  vs <- mmap (fun _ => fresh) (seq 0 nregs) ;;
  (match vs with
   | [] => ret tt
   | v0 :: vr => emit (AsyncNvvm (NvvmWgmmaAccRead (vreg acc_out) w (wrd_group c) v0 vr))
   end) ;;;
  prow <- ib "arith.addi" row0 (wcv_rs_pbase cv) ;;
  pcol <- ib "arith.addi" col0 (wcv_q2 cv) ;;
  if negb (wrd_swap c) then
    mfor 2 (fun h =>
      rr <- (if Nat.eqb h 0 then ret prow else imm "arith.addi" prow 1) ;;
      ok <- cmp ULt idx rr 3 ;;
      bd <- region (
        roff <- imm "arith.muli" rr (wrd_n c) ;;
        rbase <- ib "arith.addi" roff pcol ;;
        mfor (nregs / 4) (fun cc =>
          let i := 4 * cc + 2 * h in
          ix <- (if Nat.eqb cc 0 then ret rbase else imm "arith.addi" rbase (8 * cc)) ;;
          let va := nth i vs 0 in let vb := nth (S i) vs 0 in
          match wrd_epi c with
          | None => gen_wrd_publish_pair c cv rr pcol ix va vb false
          | Some _ =>
              epc <- (if Nat.eqb cc 0 then ret pcol else imm "arith.addi" pcol (8 * cc)) ;;
              gen_wrd_publish_pair c cv rr epc ix va vb false
          end)) ;;
      emit (AsyncLocalIf (vreg ok) (snd bd)))
  else
    match wrd_stream c with
    | Some (OC, Qb) =>
        cimg <- imm "arith.divui" col0 Qb ;;
        csq0 <- imm "arith.remui" col0 Qb ;;
        sbase <- imm "arith.muli" cimg (OC * wrd_m c) ;;
        csq <- ib "arith.addi" csq0 (wcv_q2 cv) ;;
        mfor (nregs / 4) (fun cc =>
          mfor 2 (fun e =>
            q0 <- (if Nat.eqb cc 0 then ret csq else imm "arith.addi" csq (8 * cc)) ;;
            qv <- (if Nat.eqb e 0 then ret q0 else imm "arith.addi" q0 1) ;;
            qok <- cmpimm ULt qv OC ;;
            bd <- region (
              qoff <- imm "arith.muli" qv (wrd_m c) ;;
              ix0 <- ib "arith.addi" qoff prow ;;
              ix <- ib "arith.addi" ix0 sbase ;;
              let va := nth (4 * cc + e) vs 0 in let vb := nth (4 * cc + 2 + e) vs 0 in
              gen_wrd_publish_pair c cv qv prow ix va vb true) ;;
            emit (AsyncLocalIf (vreg qok) (snd bd))))
    | None =>
        mfor (nregs / 4) (fun cc =>
          mfor 2 (fun e =>
            q0 <- (if Nat.eqb cc 0 then ret pcol else imm "arith.addi" pcol (8 * cc)) ;;
            qv <- (if Nat.eqb e 0 then ret q0 else imm "arith.addi" q0 1) ;;
            qoff <- imm "arith.muli" qv (wrd_m c) ;;
            ix <- ib "arith.addi" qoff prow ;;
            let va := nth (4 * cc + e) vs 0 in let vb := nth (4 * cc + 2 + e) vs 0 in
            gen_wrd_publish_pair c cv qv prow ix va vb true))
    end.

(** ** Assemble the [pckernel] *)

Definition gen_wrd_kernel (c : wrdc) : M pckernel :=
  ini <- region (gen_wrd_init c) ;;
  let iv := fst ini in
  (* Producer *)
  ppre <- region (gen_wrd_prod_pre c) ;;
  let pv := fst ppre in
  ptiv <- fresh ;;
  ptile <- region (gen_wrd_prod_tile c iv pv ptiv) ;;
  let pt := fst ptile in
  pk <- fresh ;;
  pmid <- region (gen_wrd_prod_chunk_mid c iv pv pt pk) ;;
  let '(pki, pkz) := fst pmid in
  let tmas := wrd_prod_tma_ops c iv pv pt pki pkz in
  (* Consumer *)
  cpre <- region (gen_wrd_cons_pre c iv) ;;
  let cv := fst cpre in
  ctiv <- fresh ;;
  ctile <- region (
    rc <- gen_wrd_tile_coords c iv ctiv ;;
    row0 <- (if wrd_half_rows c then ret (fst rc) else ib "arith.addi" (fst rc) (wcv_j64 cv)) ;;
    acc0 <- fresh ;;
    emit (AsyncNvvm (NvvmWgmmaAccZero (vreg acc0) (wrd_width c) (wrd_group c))) ;;;
    ret (row0, snd rc, acc0)) ;;
  let '(row0, col0, acc0) := fst ctile in
  ck <- fresh ;; acc_arg <- fresh ;; acc_out <- fresh ;;
  rd_iss <- (if wrd_rs c then
               rd <- region (gen_rs_read_frags cv) ;;
               iss <- region (gen_wrd_iss_rs c iv acc_arg (fst rd)) ;;
               ret (snd rd, snd iss, fst iss)
             else
               iss <- region (gen_wrd_iss_ss c iv cv acc_arg) ;;
               ret (AsyncSkip, snd iss, fst iss)) ;;
  let '(rd_stmt, iss_stmt, acc_next) := rd_iss in
  cmid <- region (
    pend <- cmp Ne idx ck (wi_c0 iv) ;;
    ret pend) ;;
  let pend := fst cmid in
  cepi <- region (
    if wrd_rs c then gen_wrd_epi_rs c cv row0 col0 acc_out
    else gen_wrd_epi_ss c iv cv row0 col0 acc_out) ;;
  ret (mk_pckernel
         (snd ini)
         "%pc_init_lead"%string "%pc_init_one"%string "%pc_init_cons"%string
         "%pc_is_cons"%string "%pc_prod_lead"%string
         (if wrd_rs c then 48 else 40) (if wrd_rs c then 224 else 232)
         (vreg ctiv) (vreg ptiv)
         (vreg (wi_bid iv)) (vreg (wi_tiles iv)) (vreg (wi_grid iv))
         "%pc_ctg"%string "%pc_cg"%string "%pc_ptg"%string "%pc_pg"%string
         (vreg pk) (vreg ck)
         (vreg (wi_chunks iv)) (vreg (wi_ticks iv))
         "%pc_prod_par"%string "%pc_cons_par"%string
         "%pc_prev_tok"%string "%pc_last_tok"%string
         "%pc_tx_bytes"%string (wrd_tx_bytes c)
         (snd ppre) (snd ptile) AsyncSkip (snd pmid) tmas AsyncSkip
         (snd cpre) (snd ctile)
         [LaWgAcc (vreg acc_arg) (vreg acc0) (vreg acc_next) (vreg acc_out) (wrd_width c) (wrd_group c)]
         AsyncSkip rd_stmt iss_stmt (snd cmid) (vreg pend) (vreg pend)
         (snd cepi) AsyncSkip AsyncSkip).

Definition wrd_kernel (c : wrdc) : pckernel :=
  fst (gen_wrd_kernel c (mk_gst (S (wrd_group c)) [])).

(** ** Gate, soundness theorem, and printed body *)

Definition wrd_prog (c : wrdc) (k : pckernel) : async_mlir_stmt :=
  pck_prog (wrd_n_cons c) wrd_R (wrd_rs c) true k.

Definition wrd_uc (c : wrdc) (k : pckernel) : list string :=
  stmt_branch_conds (wrd_prog c k).

Definition wrd_gate (c : wrdc) (k : pckernel) : bool :=
  pck_gate (wrd_rs_spec c) (wrd_n_cons c) wrd_prod_threads wrd_R (wrd_rs c) true
    wrd_ob [wrd_group c] (wrd_uc c k) (wrd_sig c) (wrd_plan c) k.

Definition wrd_rp (c : wrdc) : pc_ring_params :=
  pck_rp (wrd_rs_spec c) (wrd_n_cons c) wrd_prod_threads wrd_R (wrd_rs c) true wrd_ob [wrd_group c].

Definition wrd_trace (c : wrdc) (bo : list nat -> bool) (tc : list nat -> nat) (T C : nat) (k : pckernel)
    : role_progs :=
  pck_trace (wrd_rs_spec c) (wrd_n_cons c) wrd_prod_threads wrd_R (wrd_rs c) true wrd_ob [wrd_group c] bo tc T C k.

Theorem wrd_gate_sound : forall c k,
  wrd_gate c k = true ->
  forall bo tc T C, 1 <= C ->
    bridge_safe (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C k) /\
    thread_phased (pc_st0 (wrd_rp c)) (wrd_trace c bo tc T C k).
Proof.
  intros c k H bo tc T C HC.
  exact (pck_gate_sound (wrd_rs_spec c) (wrd_n_cons c) wrd_prod_threads wrd_R (wrd_rs c) true
           wrd_ob [wrd_group c] (wrd_uc c k) (wrd_sig c) (wrd_plan c) k H bo tc T C HC).
Qed.

Definition wrd_chunk_loop_attr (c : wrdc) (k : pckernel) (iv : string) : string :=
  if String.eqb iv (pck_ck k) then
    if wrd_rs c then
      " {loop_annotation = #llvm.loop_annotation<unroll = <count = 2 : i64>>}"%string
    else
      " {loop_annotation = #llvm.loop_annotation<unroll = <disable = true>>}"%string
  else ""%string.

Definition wrd_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : wrdc) (ind : string) (k : pckernel) : string :=
  pck_print_body_la (wrd_rs_spec c) (wrd_n_cons c) wrd_prod_threads wrd_R (wrd_rs c) true
    (wrd_chunk_loop_attr c k) rp rt (wrd_plan c) ind k.
