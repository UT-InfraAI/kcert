(** * The row-run TF32 convolution composite term (KCert #1697, #1706 Wave 2 Slice 1)

    [trc_kernel cfg] builds the guard-free row-run TF32 convolution kernel of
    emit/Tf32RowConvPrinter.v (rectangle 2D, padded/unpadded, packed 2D/3D volume,
    64/128 output channels, 64/128 slots, and optional scalar epilogue of
    emit/Tf32RowConvEpiloguePrinter.v) as a [vkernel] (AsyncVxKernel.v) on the
    three-stage one-role cp.async ring (AsyncRingOneRole.v, [ns = 3], [nt = 128]).

    Schedule:
    - [vk_init]: one-time zero stores into stage [ns - 1] (stage 2) of both operand rings
      (so every slot has a writer before its first read, [init_okb 3]);
    - [vk_cond]: [xal] (16-byte alignment of input and weight pointers: 128-bit [cg] copies
      vs split 4x32-bit [ca] copies);
    - per tile: tile coordinates, two prologue groups (windows 0 and 1, or zero group when
      [KITERS = 1]), [wait_group 1], [gpu.barrier], step-0 [ldmatrix.x4] fragments of stage 0;
    - steady-state window loop [0 .. KITERS - 2] (when [KITERS >= 3]): step-1 [ldmatrix.x4] +
      [mma.sync] k0, [wait_group 0], [gpu.barrier], unconditional issue of window [ch + 2]
      (with [scf.if %tint] interior/border branch when padded), step-0 [ldmatrix.x4] of next
      stage + [mma.sync] k1 + [(ikh, ikc)] counter advance;
    - drain window [KITERS - 2 .. KITERS - 1] (when [KITERS >= 2]): same with empty commit;
    - peeled last window [KITERS - 1]: step-1 [ldmatrix.x4] + [mma.sync] k0 + [mma.sync] k1;
    - [wait_group 0], direct register-to-global epilogue stores (64-bit [vector<2xf32>] when
      adjacent columns are aligned, else scalar [memref.store]; no [bar.warp.sync] or SMEM
      epilogue staging), and tile-end [gpu.barrier].

    Definitions plus the 1-line one-role theorem [trc_gate_one_role] via [vk_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingSoftware
  NormalizedFloating NormalizedTypes NormalizedPrimitive NormalizedSoftware NormalizedSoftwareApprox
  NormalizedSoftwareLog ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncGenMonad.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Optional scalar epilogue and phase-interleaved store for row-run convolutions
    Covers allowlisted [AsyncPrim] arithmetic, flat declared software unary expansions
    ([NormalizedSoftware*]), and hardware FP32 approx exp/div ([NvvmHwExpF32]/[NvvmHwDivF32]). *)
Inductive trce_op : Type :=
| TrceBin (dst : nat) (name : string) (a b : nat)
| TrceFma (dst a b c : nat)
| TrceCmp (dst : nat) (pred : floating_predicate) (a b : nat)
| TrceSel (dst k a b : nat)
| TrceLoad (dst view pos : nat)
| TrceSwUnary (dst : nat) (alg : floating_software_algorithm) (a : nat)
| TrceHwExp (dst a : nat)
| TrceHwDiv (dst num den : nat).

Record trc_epilogue : Type := mk_trc_epilogue {
  tre_ops : list trce_op;
  tre_lits : list (nat * Z);
  tre_dot : nat;
  tre_row : nat;
  tre_col : nat;
  tre_channel : nat;
  tre_outs : list nat;
  tre_views : list (nat * (normalized_type * string));
  tre_stored : nat }.

Record trc_interleave : Type := mk_trc_interleave {
  til_oct : nat;
  til_wq : nat;
  til_hq : nat;
  til_sh : nat;
  til_hp : nat;
  til_sw : nat;
  til_crop : option (nat * nat) }.

(** ** Configuration *)
Record trc : Type := mk_trc {
  tr_x : nat; tr_w : nat; tr_o : nat; tr_rows : nat;
  tr_xty : normalized_type; tr_wty : normalized_type; tr_oty : normalized_type;
  tr_xtext : string; tr_wtext : string; tr_otext : string;
  tr_px : nat; tr_pw : nat; tr_po : nat;       (* aligned base addresses (index), from prelude *)
  tr_first : nat;
  tr_oc : nat;                                 (* 64 or 128 *)
  tr_slots : nat;                              (* 128 or 64 *)
  tr_cols : nat; tr_trows : nat;               (* rectangle tile columns and rows *)
  tr_height : nat; tr_width : nat; tr_depth : nat;
  tr_out_h : nat; tr_out_w : nat; tr_out_d : nat; tr_out_plane : nat;
  tr_kh : nat; tr_kw : nat; tr_kd : nat;
  tr_sh : nat; tr_sw : nat; tr_sd : nat;
  tr_ph : nat; tr_pw_pad : nat;
  tr_dh : nat; tr_dd : nat;
  tr_terms : nat;
  tr_grid : nat;
  tr_packed : bool;
  tr_epi : option trc_epilogue;
  tr_interleave : option trc_interleave }.

Definition trc_ns : nat := 3.
Definition trc_nt : nat := 128.
Definition trc_arows (c : trc) : nat := tr_oc c / 32.
Definition trc_warpm (c : trc) : nat := tr_oc c / 2.
Definition trc_warpn (c : trc) : nat := tr_slots c / 2.
Definition trc_brows (c : trc) : nat := trc_warpn c / 8.
Definition trc_bcopies (c : trc) : nat := tr_slots c / 32.
Definition trc_sa_bytes (c : trc) : nat := tr_oc c * 16 * 4.
Definition trc_sb_bytes (c : trc) : nat := tr_slots c * 16 * 4.
Definition trc_ct (c : trc) : nat := (tr_out_w c + tr_cols c - 1) / tr_cols c.
Definition trc_tpb (c : trc) : nat := ((tr_out_h c + tr_trows c - 1) / tr_trows c) * trc_ct c.
Definition trc_kiters (c : trc) : nat := tr_terms c / 16.
Definition trc_cpk (c : trc) : nat := tr_kw c / 16.
Definition trc_padded (c : trc) : bool := negb (Nat.eqb (tr_ph c) 0 && Nat.eqb (tr_pw_pad c) 0).
Definition trc_volume (c : trc) : bool := negb (Nat.eqb (tr_depth c) 1).
Definition trc_in_plane (c : trc) : nat := tr_height c * tr_width c.
Definition trc_out_hw (c : trc) : nat := tr_out_h c * tr_out_w c.
Definition trc_row_step (c : trc) : nat := tr_dh c * tr_width c.
Definition trc_depth_step (c : trc) : nat := trc_in_plane c * tr_dd c.
Definition trc_fused_vol (c : trc) : bool :=
  trc_volume c && Nat.eqb (tr_oc c) 64 && Nat.eqb (tr_kd c) 3 && Nat.eqb (tr_kh c) 3 &&
  Nat.leb (tr_kh c * trc_row_step c) (trc_depth_step c).
Definition trc_nacc (c : trc) : nat := trc_arows c * trc_brows c * 4.
Definition trc_nfa (c : trc) : nat := trc_arows c * 4.
Definition trc_nfb (c : trc) : nat := trc_brows c * 2.
Definition trc_nfrag (c : trc) : nat := trc_nfa c + trc_nfb c.
(** Output vector width (4, 2, or 1 words) and SMEM-staged epilogue lane width (4 or 2). *)
Definition trc_vec_width (c : trc) : nat :=
  match tr_interleave c with
  | Some _ => 1
  | None =>
      if tr_packed c then
        if Nat.eqb (tr_out_plane c mod 4) 0 then 4
        else if Nat.eqb (tr_out_plane c mod 2) 0 then 2 else 1
      else
        if Nat.eqb (tr_out_w c mod 4) 0 && Nat.eqb (tr_cols c mod 4) 0 then 4
        else if Nat.eqb (tr_out_w c mod 2) 0 && Nat.eqb (tr_cols c mod 2) 0 then 2 else 1
  end.
Definition trc_lane_width (c : trc) : nat :=
  match tr_interleave c with
  | Some _ => if Nat.eqb (tr_out_w c mod 4) 0 && Nat.eqb (tr_cols c mod 4) 0 then 4 else 2
  | None => if Nat.eqb (trc_vec_width c) 4 then 4 else 2
  end.
(** Whether the cropped phase-interleave store fits the coalesced SMEM transpose (p5: oct=64, 128x128). *)
Definition trc_crop_coalesced (c : trc) : bool :=
  match tr_interleave c with
  | Some il =>
      match til_crop il with
      | Some _ =>
          tr_packed c && Nat.eqb (tr_oc c) 128 && Nat.eqb (tr_slots c) 128 &&
          Nat.eqb (til_oct il) 64 && Nat.eqb (til_sh il) 2 && Nat.eqb (til_sw il) 2
      | None => false
      end
  | None => false
  end.
(** Whether pairs [(2*t, 2*t+1)] are always contiguous, co-active, and 2-word aligned in output. *)
Definition trc_pair_vec (c : trc) : bool :=
  match tr_interleave c with
  | Some _ => false
  | None =>
      if tr_packed c then Nat.eqb (tr_out_plane c mod 2) 0
      else Nat.eqb (tr_out_w c mod 2) 0 && Nat.eqb (tr_cols c mod 2) 0
  end.

(** ** Helpers *)
Definition trc_addimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.addi" a v.
Definition trc_subimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.subi" a v.
Definition trc_mulimm (a v : nat) : M nat := if Nat.eqb v 1 then ret a else imm "arith.muli" a v.

Definition trc_gptr (mref : nat) (mty : normalized_type) (mtext : string) (elem : nat) : M nat :=
  e64 <- icast elem i64t ;; d <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr d mref mty mtext e64)) ;;; ret d.

Definition trc_swz (m ch : nat) : M nat :=
  s <- imm "arith.shrui" m 1 ;; a <- imm "arith.andi" s 3 ;;
  x <- ib "arith.xori" ch a ;; m4 <- imm "arith.muli" m 4 ;; ib "arith.addi" m4 x.

(** ** Epilogue evaluation *)
Fixpoint tre_find (id : nat) (env : list (nat * nat)) : nat :=
  match env with [] => 0 | (k, v) :: r => if Nat.eqb k id then v else tre_find id r end.

Definition tre_lit_vals (e : trc_epilogue) : M (list (nat * nat)) :=
  mmap (fun lw => v <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral (snd lw) f32t))] ;;
                  ret (fst lw, v)) (tre_lits e).

Definition tre_view_ty (e : trc_epilogue) (view : nat) : normalized_type :=
  match find (fun b => Nat.eqb (fst b) view) (tre_views e) with Some (_, (ty, _)) => ty | None => f32t end.

Definition tre_sw_expansion (alg : floating_software_algorithm) : list normalized_primitive :=
  match alg with
  | SoftwareFP32ExpV2 => software_exp_canonical_expansion
  | SoftwareFP32ExpApproxV1 => software_exp_approx_expansion
  | SoftwareFP32LogApproxV1 => software_log_approx_expansion
  | SoftwareFP32Log1pApproxV1 => software_log1p_approx_expansion
  | SoftwareFP32ErfApproxV1 => []
  end.

Fixpoint tre_emit_sw_prims (lmap : list (nat * nat)) (ps : list normalized_primitive) : M (list (nat * nat)) :=
  match ps with
  | [] => ret lmap
  | p :: rest =>
      let ops' := map (fun x => (tre_find (fst x) lmap, snd x)) (primitive_operands p) in
      res <- mmap (fun r => nid <- fresh ;; ret (fst r, nid, snd r)) (primitive_results p) ;;
      let res_pr := map (fun t => let '(_, nid, ty) := t in (nid, ty)) res in
      let lmap' := map (fun t => let '(oid, nid, _) := t in (oid, nid)) res ++ lmap in
      emit (AsyncPrim {| primitive_name := primitive_name p;
                         primitive_operands := ops';
                         primitive_results := res_pr;
                         primitive_attributes := primitive_attributes p;
                         primitive_region_count := 0;
                         primitive_static_site := 0%N |}) ;;;
      tre_emit_sw_prims lmap' rest
  end.

Definition tre_step (e : trc_epilogue) (env : list (nat * nat)) (o : trce_op) : M (list (nat * nat)) :=
  let v := fun id => tre_find id env in
  match o with
  | TrceBin d name a b => r <- op1 name f32t [(v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | TrceFma d a b c => r <- op1 "math.fma" f32t [(v a, f32t); (v b, f32t); (v c, f32t)] [] ;; ret ((d, r) :: env)
  | TrceCmp d p a b =>
      r <- op1 "arith.cmpf" i1t [(v a, f32t); (v b, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate p))] ;;
      ret ((d, r) :: env)
  | TrceSel d k a b => r <- op1 "arith.select" f32t [(v k, i1t); (v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | TrceLoad d view pos => r <- op1 "memref.load" f32t [(view, tre_view_ty e view); (v pos, idx)] [] ;; ret ((d, r) :: env)
  | TrceSwUnary d alg a =>
      lmap <- tre_emit_sw_prims [(0, v a)] (tre_sw_expansion alg) ;;
      ret ((d, tre_find 1 lmap) :: env)
  | TrceHwExp d a =>
      r <- fresh ;; emit (AsyncNvvm (NvvmHwExpF32 r (v a))) ;;; ret ((d, r) :: env)
  | TrceHwDiv d num den =>
      r <- fresh ;; emit (AsyncNvvm (NvvmHwDivF32 r (v num) (v den))) ;;; ret ((d, r) :: env)
  end.

Fixpoint tre_steps (e : trc_epilogue) (env : list (nat * nat)) (ops : list trce_op) : M (list (nat * nat)) :=
  match ops with [] => ret env | o :: r => env' <- tre_step e env o ;; tre_steps e env' r end.

Definition tre_output (e : trc_epilogue) (lits : list (nat * nat)) (acc row col ch gi : nat) : M nat :=
  let env0 := (tre_dot e, acc) :: (tre_row e, row) :: (tre_col e, col) :: (tre_channel e, ch) ::
              map (fun o => (o, gi)) (tre_outs e) ++ lits in
  env <- tre_steps e env0 (tre_ops e) ;;
  ret (tre_find (tre_stored e) env).

(** ** Values computed once per CTA (kept minimal to avoid live registers across the K-loop) *)
Record trinit : Type := mk_trinit {
  ri_c0 : nat; ri_tid : nat; ri_bid : nat;
  ri_xal : nat; ri_tru : nat; ri_fls : nat;
  ri_fz : nat; ri_whalf : nat; ri_wzero : nat; ri_cp16 : nat; ri_cp4 : nat;
  ri_cgrid : nat; ri_tiles : nat; ri_pkslots : nat;
  ri_crow : nat; ri_ccw : nat; ri_cd0 : nat;   (* copy row, col*4, shared byte offset inside 2048B subrange (i32) *)
  ri_awo0 : nat;                               (* base A weight offset [crow * terms + ccw]; row j adds [32*j*terms] *)
  ri_ab0 : nat; ri_bb0 : nat;                  (* ldmatrix ks=0 byte offsets (i32); ks=1 is [xori 32] *)
  ri_kh3 : option nat;                         (* constant 3 : i32 for fused volume offset *)
  ri_ikh0 : nat; ri_ikc0 : nat;                (* initial (kh, kc) : i32 for steady segment ch+2 = 2 *)
  ri_ub_kiters : nat }.                        (* window loop bound: KITERS *)

Definition gen_init (c : trc) : M trinit :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  wm <- imm "arith.remui" warp 2 ;; wn <- imm "arith.divui" warp 2 ;;
  wmr <- imm "arith.muli" wm (trc_warpm c) ;; wnr <- imm "arith.muli" wn (trc_warpn c) ;;
  (* alignment flag: 16-byte on input+weight *)
  xwp <- ib "arith.ori" (tr_px c) (tr_pw c) ;; xwr <- imm "arith.andi" xwp 15 ;;
  xal <- cmp Eq idx xwr c0 ;;
  tru <- cmp Eq idx c0 c0 ;; fls <- cmp Ne idx c0 c0 ;;
  fz <- kf32z ;;
  whalf <- kconst i32t 4096 ;; wzero <- kconst i32t 0 ;;
  cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;;
  cgrid <- kidx (tr_grid c) ;;
  kh3 <- (if trc_fused_vol c then k <- kconst i32t 3 ;; ret (Some k) else ret None) ;;
  (* tile count *)
  rows1 <- imm "arith.addi" (tr_rows c) (tr_oc c - 1) ;;
  batches <- imm "arith.divui" rows1 (tr_oc c) ;;
  tp <- (if tr_packed c then
           pkslots <- imm "arith.muli" batches (tr_out_plane c) ;;
           pks1 <- imm "arith.addi" pkslots (tr_slots c - 1) ;;
           tiles <- imm "arith.divui" pks1 (tr_slots c) ;;
           ret (tiles, pkslots)
         else
           tiles <- imm "arith.muli" batches (trc_tpb c) ;;
           ret (tiles, c0)) ;;
  let '(tiles, pkslots) := tp in
  (* copy roles *)
  crow <- imm "arith.divui" tid 4 ;; ccol <- imm "arith.remui" tid 4 ;;
  ccw <- imm "arith.muli" ccol 4 ;;
  cu0 <- trc_swz crow ccol ;; cd0_idx <- imm "arith.muli" cu0 16 ;;
  cd0 <- op1 "arith.index_castui" i32t [(cd0_idx, idx)] [] ;;
  awr0 <- imm "arith.muli" crow (tr_terms c) ;; awo0 <- ib "arith.addi" awr0 ccw ;;
  (* ldmatrix ks=0 offsets (i32); ks=1 is [xori 32] since lc, l8b in {0, 1} *)
  l7 <- imm "arith.remui" lane 8 ;; l8 <- imm "arith.divui" lane 8 ;;
  l8b <- imm "arith.remui" l8 2 ;; l8c <- imm "arith.muli" l8b 8 ;;
  lc <- imm "arith.divui" lane 16 ;; lcr <- imm "arith.muli" lc 8 ;;
  ar0 <- ib "arith.addi" wmr l7 ;; ar <- ib "arith.addi" ar0 l8c ;;
  br0 <- ib "arith.addi" wnr l7 ;; br <- ib "arith.addi" br0 lcr ;;
  au0 <- trc_swz ar lc ;; abi0 <- imm "arith.muli" au0 16 ;;
  ab0 <- op1 "arith.index_castui" i32t [(abi0, idx)] [] ;;
  bu0 <- trc_swz br l8b ;; bbi0 <- imm "arith.muli" bu0 16 ;;
  bb0 <- op1 "arith.index_castui" i32t [(bbi0, idx)] [] ;;
  (* steady segment initial counters (i32) and loop bound; guard small constant KITERS against
     destructive ptxas full unrolling using [rows > 0] (always true when any tile runs). *)
  ikh0 <- kconst i32t (Z.of_nat (2 / trc_cpk c)) ;;
  ikc0 <- kconst i32t (Z.of_nat (2 mod trc_cpk c)) ;;
  ub_kiters <- (if Nat.leb 4 (trc_kiters c) && Nat.leb (trc_kiters c) 32 then
                  rk <- kidx (trc_kiters c) ;;
                  rpos <- cmp UGt idx (tr_rows c) c0 ;;
                  sel idx rpos rk c0
                else kidx (trc_kiters c)) ;;
  (* one-time zero stores into stage [ns - 1] = 2 of both rings ([init_okb 3]) *)
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 (trc_ns - 1)) 4) ;;;
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 (trc_ns - 1)) 4) ;;;
  ret (mk_trinit c0 tid bid xal tru fls fz whalf wzero cp16 cp4
         cgrid tiles pkslots crow ccw cd0 awo0 ab0 bb0 kh3
         ikh0 ikc0 ub_kiters).

(** ** Per-tile setup *)
Record trtile : Type := mk_trtile {
  rt_g0 : nat;                                 (* packed: tile * SLOTS; rect: 0 *)
  rt_tbo : nat;                                (* rect: tb * OC; packed: 0 *)
  rt_oh0 : nat; rt_ow0 : nat;                  (* rect tile origin (i32 to save live regs across K loop) *)
  rt_xb : list nat;                            (* per-copy-row batch/depth base (only when padded) *)
  rt_vh : list nat; rt_vw : list nat;          (* padded coordinates per copy row (i32, only when padded) *)
  rt_xr : list nat;                            (* unpadded input base per copy row (only when unpadded) *)
  rt_tint : option nat }.                      (* interior tile flag when rect+padded *)

Definition gen_tile_pre (c : trc) (iv : trinit) (tile : nat) : M trtile :=
  if tr_packed c then
    g0 <- imm "arith.muli" tile (tr_slots c) ;;
    if trc_padded c then
      coords <- mmap (fun j =>
        cr <- trc_addimm (ri_crow iv) (32 * j) ;;
        pkq <- ib "arith.addi" g0 cr ;;
        sact <- cmp ULt idx pkq (ri_pkslots iv) ;;
        pkqs <- sel idx sact pkq g0 ;;
        pkb <- imm "arith.divui" pkqs (tr_out_plane c) ;;
        pkp <- imm "arith.remui" pkqs (tr_out_plane c) ;;
        qh <- imm "arith.divui" pkp (tr_out_w c) ;;
        qw <- imm "arith.remui" pkp (tr_out_w c) ;;
        xb <- imm "arith.muli" pkb (trc_in_plane c) ;;
        vh <- trc_mulimm qh (tr_sh c) ;;
        vw0 <- trc_mulimm qw (tr_sw c) ;;
        vw <- ib "arith.addi" vw0 (ri_ccw iv) ;;
        vh32 <- icast vh i32t ;; vw32 <- icast vw i32t ;;
        ret (xb, vh32, vw32)) (seq 0 (trc_bcopies c)) ;;
      let xbs := map (fun x => fst (fst x)) coords in
      let vhs := map (fun x => snd (fst x)) coords in
      let vws := map snd coords in
      ret (mk_trtile g0 (ri_c0 iv) (ri_wzero iv) (ri_wzero iv) xbs vhs vws [] None)
    else
      xrs <- mmap (fun j =>
        cr <- trc_addimm (ri_crow iv) (32 * j) ;;
        pkq <- ib "arith.addi" g0 cr ;;
        sact <- cmp ULt idx pkq (ri_pkslots iv) ;;
        pkqs <- sel idx sact pkq g0 ;;
        pkb <- imm "arith.divui" pkqs (tr_out_plane c) ;;
        pkp <- imm "arith.remui" pkqs (tr_out_plane c) ;;
        vp <- (if trc_volume c then
                 qd <- imm "arith.divui" pkp (trc_out_hw c) ;;
                 qhw <- imm "arith.remui" pkp (trc_out_hw c) ;;
                 qh <- imm "arith.divui" qhw (tr_out_w c) ;;
                 qw <- imm "arith.remui" pkp (tr_out_w c) ;;
                 zd <- imm "arith.muli" qd (trc_in_plane c * tr_sd c) ;;
                 xvol <- imm "arith.muli" pkb (trc_in_plane c * tr_depth c) ;;
                 xb <- ib "arith.addi" xvol zd ;;
                 ret (xb, qh, qw)
               else
                 qh <- imm "arith.divui" pkp (tr_out_w c) ;;
                 qw <- imm "arith.remui" pkp (tr_out_w c) ;;
                 xb <- imm "arith.muli" pkb (trc_in_plane c) ;;
                 ret (xb, qh, qw)) ;;
        let '(xb, qh, qw) := vp in
        vh <- trc_mulimm qh (tr_sh c) ;;
        vw0 <- trc_mulimm qw (tr_sw c) ;;
        vw <- ib "arith.addi" vw0 (ri_ccw iv) ;;
        xr0 <- imm "arith.muli" vh (tr_width c) ;;
        xr1 <- ib "arith.addi" xr0 vw ;;
        ib "arith.addi" xr1 xb) (seq 0 (trc_bcopies c)) ;;
      ret (mk_trtile g0 (ri_c0 iv) (ri_wzero iv) (ri_wzero iv) [] [] [] xrs None)
  else
    tb <- imm "arith.divui" tile (trc_tpb c) ;;
    tp <- imm "arith.remui" tile (trc_tpb c) ;;
    tcs <- imm "arith.remui" tp (trc_ct c) ;;
    trg <- imm "arith.divui" tp (trc_ct c) ;;
    ow0 <- imm "arith.muli" tcs (tr_cols c) ;;
    oh0 <- imm "arith.muli" trg (tr_trows c) ;;
    oh0_32 <- icast oh0 i32t ;; ow0_32 <- icast ow0 i32t ;;
    xb <- imm "arith.muli" tb (trc_in_plane c) ;;
    tbo <- imm "arith.muli" tb (tr_oc c) ;;
    if trc_padded c then
      coords <- mmap (fun j =>
        cr <- trc_addimm (ri_crow iv) (32 * j) ;;
        sr <- imm "arith.divui" cr (tr_cols c) ;; sc <- imm "arith.remui" cr (tr_cols c) ;;
        saa <- cmpimm ULt cr (tr_cols c * tr_trows c) ;;
        soh <- ib "arith.addi" oh0 sr ;; sow <- ib "arith.addi" ow0 sc ;;
        sah <- cmpimm ULt soh (tr_out_h c) ;; saw <- cmpimm ULt sow (tr_out_w c) ;;
        sab <- bin "arith.andi" i1t saa sah ;; sact <- bin "arith.andi" i1t sab saw ;;
        qh <- sel idx sact soh oh0 ;; qw <- sel idx sact sow ow0 ;;
        vh <- trc_mulimm qh (tr_sh c) ;;
        vw0 <- trc_mulimm qw (tr_sw c) ;;
        vw <- ib "arith.addi" vw0 (ri_ccw iv) ;;
        vh32 <- icast vh i32t ;; vw32 <- icast vw i32t ;;
        ret (vh32, vw32)) (seq 0 (trc_bcopies c)) ;;
      let vhs := map fst coords in
      let vws := map snd coords in
      ti0 <- trc_mulimm oh0 (tr_sh c) ;;
      ti1 <- cmpimm UGe ti0 (tr_ph c) ;;
      ti2 <- trc_addimm ti0 ((tr_trows c - 1) * tr_sh c + (tr_kh c - 1) * tr_dh c) ;;
      ti3 <- cmpimm ULt ti2 (tr_ph c + tr_height c) ;;
      ti4 <- trc_mulimm ow0 (tr_sw c) ;;
      ti5 <- cmpimm UGe ti4 (tr_pw_pad c) ;;
      ti6 <- trc_addimm ti4 ((tr_cols c - 1) * tr_sw c + tr_kw c) ;;
      ti7 <- cmpimm ULe ti6 (tr_pw_pad c + tr_width c) ;;
      ti8 <- bin "arith.andi" i1t ti1 ti3 ;;
      ti9 <- bin "arith.andi" i1t ti5 ti7 ;;
      ti <- bin "arith.andi" i1t ti8 ti9 ;;
      ret (mk_trtile (ri_c0 iv) tbo oh0_32 ow0_32 [xb] vhs vws [] (Some ti))
    else
      xrs <- mmap (fun j =>
        cr <- trc_addimm (ri_crow iv) (32 * j) ;;
        sr <- imm "arith.divui" cr (tr_cols c) ;; sc <- imm "arith.remui" cr (tr_cols c) ;;
        saa <- cmpimm ULt cr (tr_cols c * tr_trows c) ;;
        soh <- ib "arith.addi" oh0 sr ;; sow <- ib "arith.addi" ow0 sc ;;
        sah <- cmpimm ULt soh (tr_out_h c) ;; saw <- cmpimm ULt sow (tr_out_w c) ;;
        sab <- bin "arith.andi" i1t saa sah ;; sact <- bin "arith.andi" i1t sab saw ;;
        qh <- sel idx sact soh oh0 ;; qw <- sel idx sact sow ow0 ;;
        vh <- trc_mulimm qh (tr_sh c) ;;
        vw0 <- trc_mulimm qw (tr_sw c) ;;
        vw <- ib "arith.addi" vw0 (ri_ccw iv) ;;
        xr0 <- imm "arith.muli" vh (tr_width c) ;;
        xr1 <- ib "arith.addi" xr0 vw ;;
        ib "arith.addi" xr1 xb) (seq 0 (trc_bcopies c)) ;;
      ret (mk_trtile (ri_c0 iv) tbo oh0_32 ow0_32 [] [] [] xrs None).

(** ** Copies of one contraction chunk [(kit, kh, kc)] into stage [st] *)
Definition trc_line (iv : trinit) (cd0_64 : nat) (mref : nat) (mty : normalized_type) (mtext : string)
    (vec : bool) (base : nat) (src : nat) (ok : option nat) : M cp_line :=
  if vec then
    p_sz <- (match ok with
             | None => p <- trc_gptr mref mty mtext src ;; ret (p, ri_cp16 iv)
             | Some okv =>
                 sx <- sel idx okv src (ri_c0 iv) ;;
                 sz <- sel i32t okv (ri_cp16 iv) (ri_wzero iv) ;;
                 p <- trc_gptr mref mty mtext sx ;;
                 ret (p, sz)
             end) ;;
    ret (mk_cp_line (vreg cd0_64) base 2048 (vreg (fst p_sz)) 16 (Some (vreg (snd p_sz))) [])
  else
    s_sz <- (match ok with
             | None => ret (src, ri_cp4 iv)
             | Some okv =>
                 sx <- sel idx okv src (ri_c0 iv) ;;
                 sz <- sel i32t okv (ri_cp4 iv) (ri_wzero iv) ;;
                 ret (sx, sz)
             end) ;;
    let '(sx, sz) := s_sz in
    ws <- mmap (fun u =>
      su <- trc_addimm sx u ;;
      p <- trc_gptr mref mty mtext su ;;
      ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
    ret (mk_cp_line (vreg cd0_64) base 2048 ""%string 16 None ws).

Definition trc_commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.
Definition trc_empty_group : async_mlir_stmt := AsyncSeq AsyncSkip trc_commit.
Definition trc_zero_group (wzero st : nat) : async_mlir_stmt :=
  AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    (AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 st) 4) trc_commit).

(** One commit group body: A copies (weights) and B copies (input windows, with optional
    interior/border uniform branch when padded), without [cp.async.commit.group]. *)
Definition gen_group_body (c : trc) (iv : trinit) (tt : trtile) (vec : bool)
    (kit_m kh_m kc_m : M nat) (st : nat) : M async_mlir_stmt :=
  let cache := if vec then "cg"%string else "ca"%string in
  r <- region (
    kit <- kit_m ;; kh32 <- kh_m ;; kc32 <- kc_m ;;
    kh <- op1 "arith.index_castui" idx [(kh32, i32t)] [] ;;
    kc <- op1 "arith.index_castui" idx [(kc32, i32t)] [] ;;
    cd0_64 <- op1 "arith.extui" i64t [(ri_cd0 iv, i32t)] [] ;;
    kb <- imm "arith.muli" kit 16 ;;
    kc16 <- imm "arith.muli" kc 16 ;;
    (* A lines: weights — single base [ri_awo0 + kb] + constant [32 * j * terms] *)
    awo_kb <- ib "arith.addi" (ri_awo0 iv) kb ;;
    la <- mmap (fun j =>
      ga <- trc_addimm awo_kb (32 * j * tr_terms c) ;;
      trc_line iv cd0_64 (tr_w c) (tr_wty c) (tr_wtext c) vec (2048 * j) ga None) (seq 0 (trc_arows c)) ;;
    ta <- tagq ;;
    let ca := AsyncNvvm (NvvmCpAsyncSharedGlobalN ta (mk_smem_slot_ref 0 st) la cache) in
    (* input window offset [ko] *)
    ko <- (if trc_fused_vol c then
             dep32 <- bin "arith.divui" i32t kh32 (match ri_kh3 iv with Some k => k | None => ri_wzero iv end) ;;
             kd <- op1 "arith.index_castui" idx [(dep32, i32t)] [] ;;
             kdw <- imm "arith.muli" kd (trc_depth_step c - tr_kh c * trc_row_step c) ;;
             khw <- imm "arith.muli" kh (trc_row_step c) ;;
             kdhw <- ib "arith.addi" kdw khw ;;
             ib "arith.addi" kdhw kc16
           else if trc_volume c then
             kd <- imm "arith.divui" kh (tr_kh c) ;;
             khr <- imm "arith.remui" kh (tr_kh c) ;;
             kdw <- imm "arith.muli" kd (trc_depth_step c) ;;
             khw <- imm "arith.muli" khr (trc_row_step c) ;;
             kdhw <- ib "arith.addi" kdw khw ;;
             ib "arith.addi" kdhw kc16
           else
             khw <- imm "arith.muli" kh (trc_row_step c) ;;
             ib "arith.addi" khw kc16) ;;
    (* B copies *)
    cb <- (if trc_padded c then
             cb_brd_r <- region (
               khd <- trc_mulimm kh (tr_dh c) ;;
               lb <- mmap (fun j =>
                 vh0 <- op1 "arith.index_castui" idx [(nth j (rt_vh tt) 0, i32t)] [] ;;
                 vw0 <- op1 "arith.index_castui" idx [(nth j (rt_vw tt) 0, i32t)] [] ;;
                 vh <- ib "arith.addi" vh0 khd ;;
                 vw <- ib "arith.addi" vw0 kc16 ;;
                 ih <- trc_subimm vh (tr_ph c) ;;
                 iw <- trc_subimm vw (tr_pw_pad c) ;;
                 hin <- cmpimm ULt ih (tr_height c) ;;
                 win <- cmpimm ULt iw (tr_width c) ;;
                 inb <- bin "arith.andi" i1t hin win ;;
                 ihw <- imm "arith.muli" ih (tr_width c) ;;
                 let xbj := if tr_packed c then nth j (rt_xb tt) 0 else nth 0 (rt_xb tt) 0 in
                 a1 <- ib "arith.addi" xbj ihw ;;
                 a <- ib "arith.addi" a1 iw ;;
                 trc_line iv cd0_64 (tr_x c) (tr_xty c) (tr_xtext c) vec (2048 * j) a (Some inb)) (seq 0 (trc_bcopies c)) ;;
               tb <- tagq ;;
               emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb (mk_smem_slot_ref 1 st) lb cache))) ;;
             match rt_tint tt with
             | None => ret (snd cb_brd_r)
             | Some tint =>
                 cb_int_r <- region (
                   xb_pad <- trc_subimm (nth 0 (rt_xb tt) 0) (tr_ph c * tr_width c + tr_pw_pad c) ;;
                   xb_ko <- ib "arith.addi" xb_pad ko ;;
                   lb <- mmap (fun j =>
                     vh0 <- op1 "arith.index_castui" idx [(nth j (rt_vh tt) 0, i32t)] [] ;;
                     vw0 <- op1 "arith.index_castui" idx [(nth j (rt_vw tt) 0, i32t)] [] ;;
                     xr0 <- imm "arith.muli" vh0 (tr_width c) ;;
                     xr1 <- ib "arith.addi" xr0 vw0 ;;
                     gu <- ib "arith.addi" xr1 xb_ko ;;
                     trc_line iv cd0_64 (tr_x c) (tr_xty c) (tr_xtext c) vec (2048 * j) gu None) (seq 0 (trc_bcopies c)) ;;
                   tb <- tagq ;;
                   emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb (mk_smem_slot_ref 1 st) lb cache))) ;;
                 ret (AsyncBranchIf (vreg tint) (snd cb_int_r) (Some (snd cb_brd_r)))
             end
           else
             cb_int_r <- region (
               lb <- mmap (fun j =>
                 gu <- ib "arith.addi" (nth j (rt_xr tt) 0) ko ;;
                 trc_line iv cd0_64 (tr_x c) (tr_xty c) (tr_xtext c) vec (2048 * j) gu None) (seq 0 (trc_bcopies c)) ;;
               tb <- tagq ;;
               emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb (mk_smem_slot_ref 1 st) lb cache))) ;;
             ret (snd cb_int_r)) ;;
    ret (ca, cb)) ;;
  let '((ca, cb), sc) := r in
  ret (AsyncSeq sc (AsyncSeq ca cb)).

Definition gen_group (c : trc) (iv : trinit) (tt : trtile) (vec : bool)
    (kit_m kh_m kc_m : M nat) (st : nat) : M async_mlir_stmt :=
  b <- gen_group_body c iv tt vec kit_m kh_m kc_m st ;;
  ret (AsyncSeq b trc_commit).

(** ** Fragments ([ldmatrix.x4] + tf32-rna/v1 rounding; hardware mma.sync ignores bits 0..12) and [mma.sync] *)
Definition trc_ldm4 (iv : trinit) (b st off base span : nat) : M (list nat) :=
  ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmLdMatrixAt tg ds (mk_smem_slot_ref b st)
          (mk_cp_line (vreg off) base span ""%string 16 None []) false)) ;;;
  mmap (fun d => bin "arith.addi" i32t d (ri_whalf iv)) ds.

Definition gen_frags (c : trc) (iv : trinit) (ks st : nat) : M (list nat) :=
  let aspan := trc_sa_bytes c - (trc_arows c - 1) * 1024 in
  let bspan := trc_sb_bytes c - (trc_brows c / 2 - 1) * 1024 in
  a_off32 <- (if Nat.eqb ks 0 then ret (ri_ab0 iv)
              else k32 <- kconst i32t 32 ;; bin "arith.xori" i32t (ri_ab0 iv) k32) ;;
  a_off64 <- op1 "arith.extui" i64t [(a_off32, i32t)] [] ;;
  b_off32 <- (if Nat.eqb ks 0 then ret (ri_bb0 iv)
              else k32 <- kconst i32t 32 ;; bin "arith.xori" i32t (ri_bb0 iv) k32) ;;
  b_off64 <- op1 "arith.extui" i64t [(b_off32, i32t)] [] ;;
  fa <- mmap (fun i => trc_ldm4 iv 0 st a_off64 (1024 * i) aspan) (seq 0 (trc_arows c)) ;;
  fb <- mmap (fun np => trc_ldm4 iv 1 st b_off64 (1024 * np) bspan) (seq 0 (trc_brows c / 2)) ;;
  ret (concat fa ++ concat fb).

Definition gen_mma (c : trc) (F acc : list nat) : M (list nat) :=
  let arows := trc_arows c in
  let brows := trc_brows c in
  let nfa := trc_nfa c in
  rows <- mmap (fun i =>
    row <- mmap (fun j =>
      ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
      emit (AsyncNvvm (NvvmMmaSyncU tg ds
              (map (fun r => nth (4 * i + r) F 0) [0; 1; 2; 3])
              (map (fun h => nth (nfa + 2 * j + h) F 0) [0; 1])
              (map (fun r => nth ((i * brows + j) * 4 + r) acc 0) [0; 1; 2; 3])
              "m = 16, n = 8, k = 8" "tf32")) ;;;
      ret ds) (seq 0 brows) ;;
    ret (concat row)) (seq 0 arows) ;;
  ret (concat rows).

(** ** Direct register-to-global epilogue stores (no [bar.warp.sync], no SMEM staging) *)
Definition gen_il_addr (c : trc) (il : trc_interleave) (row pos ch : nat) : M nat :=
  wp <- imm "arith.divui" ch (til_oct il) ;;
  cc <- imm "arith.remui" ch (til_oct il) ;;
  img <- imm "arith.divui" row (tr_oc c) ;;
  qh <- imm "arith.divui" pos (til_wq il) ;;
  qw <- imm "arith.remui" pos (til_wq il) ;;
  t1 <- trc_mulimm img (til_oct il) ;; t2 <- ib "arith.addi" t1 cc ;;
  t3 <- trc_mulimm t2 (til_hq il) ;;   t4 <- ib "arith.addi" t3 qh ;;
  t5 <- trc_mulimm t4 (til_sh il) ;;   t6 <- trc_addimm t5 (til_hp il) ;;
  t7 <- trc_mulimm t6 (til_wq il) ;;   t8 <- ib "arith.addi" t7 qw ;;
  t9 <- trc_mulimm t8 (til_sw il) ;;   ib "arith.addi" t9 wp.

Definition gen_store_val (c : trc) (iv : trinit) (lits : list (nat * nat))
    (ok acc row col ch gi : nat) : M unit :=
  match tr_interleave c with
  | None =>
      body <- region (
        v <- (match tr_epi c with
              | None => ret acc
              | Some e => tre_output e lits acc row col ch gi
              end) ;;
        emit (AsyncPrim (mkp "memref.store" [(v, f32t); (tr_o c, tr_oty c); (gi, idx)] [] []))) ;;
      emit (AsyncLocalIf (vreg ok) (snd body))
  | Some il =>
      match til_crop il with
      | None =>
          body <- region (
            v <- (match tr_epi c with
                  | None => ret acc
                  | Some e => tre_output e lits acc row col ch gi
                  end) ;;
            addr <- gen_il_addr c il row col ch ;;
            emit (AsyncPrim (mkp "memref.store" [(v, f32t); (tr_o c, tr_oty c); (addr, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok) (snd body))
      | Some (crop_h, crop_w) =>
          wp <- imm "arith.divui" ch (til_oct il) ;;
          qh <- imm "arith.divui" col (til_wq il) ;;
          qw <- imm "arith.remui" col (til_wq il) ;;
          h0 <- trc_mulimm qh (til_sh il) ;; h <- trc_addimm h0 (til_hp il) ;;
          w0 <- trc_mulimm qw (til_sw il) ;; w <- ib "arith.addi" w0 wp ;;
          hin <- cmpimm ULt h crop_h ;; win <- cmpimm ULt w crop_w ;;
          in_crop <- bin "arith.andi" i1t hin win ;;
          live <- bin "arith.andi" i1t ok in_crop ;;
          body <- region (
            v <- (match tr_epi c with
                  | None => ret acc
                  | Some e => tre_output e lits acc row col ch gi
                  end) ;;
            img <- imm "arith.divui" row (tr_oc c) ;;
            cc <- imm "arith.remui" ch (til_oct il) ;;
            n0 <- trc_mulimm img (til_oct il) ;; n <- ib "arith.addi" n0 cc ;;
            r0 <- trc_mulimm n crop_h ;; r <- ib "arith.addi" r0 h ;;
            a0 <- trc_mulimm r crop_w ;; addr <- ib "arith.addi" a0 w ;;
            emit (AsyncPrim (mkp "memref.store" [(v, f32t); (tr_o c, tr_oty c); (addr, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg live) (snd body))
      end
  end.

Definition gen_store_pair (c : trc) (iv : trinit) (o8 : nat) (lits : list (nat * nat))
    (ok0 ok1 a0 a1 row0 row1 pos0 pos1 ch gi0 : nat) (gi1_opt : option nat) : M unit :=
  if trc_pair_vec c then
    (* ok0 == ok1, row0 == row1, gi1 == gi0 + 1, gi0 is even *)
    pair <- bin "arith.andi" i1t ok0 o8 ;;
    np <- bin "arith.xori" i1t pair (ri_tru iv) ;;
    s0 <- bin "arith.andi" i1t np ok0 ;;
    match tr_epi c with
    | None =>
        vbody <- region (
          tg <- tagq ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [a0; a1] (tr_o c) (tr_oty c) (tr_otext c) gi0 8))) ;;
        emit (AsyncLocalIf (vreg pair) (snd vbody)) ;;;
        sbody <- region (
          gi1 <- imm "arith.addi" gi0 1 ;;
          emit (AsyncPrim (mkp "memref.store" [(a0, f32t); (tr_o c, tr_oty c); (gi0, idx)] [] [])) ;;;
          emit (AsyncPrim (mkp "memref.store" [(a1, f32t); (tr_o c, tr_oty c); (gi1, idx)] [] []))) ;;
        emit (AsyncLocalIf (vreg s0) (snd sbody))
    | Some e =>
        (* Evaluate epilogue once with safe-selected indices (matching tre_safe_lines:
           every epilogue view has extent >= 1, so index 0 is in-bounds when !ok0). *)
        gi1 <- imm "arith.addi" gi0 1 ;;
        srow0 <- op1 "arith.select" idx [(ok0, i1t); (row0, idx); (ri_c0 iv, idx)] [] ;;
        spos0 <- op1 "arith.select" idx [(ok0, i1t); (pos0, idx); (ri_c0 iv, idx)] [] ;;
        spos1 <- op1 "arith.select" idx [(ok0, i1t); (pos1, idx); (ri_c0 iv, idx)] [] ;;
        sgi0 <- op1 "arith.select" idx [(ok0, i1t); (gi0, idx); (ri_c0 iv, idx)] [] ;;
        sgi1 <- op1 "arith.select" idx [(ok0, i1t); (gi1, idx); (ri_c0 iv, idx)] [] ;;
        v0 <- tre_output e lits a0 srow0 spos0 ch sgi0 ;;
        v1 <- tre_output e lits a1 srow0 spos1 ch sgi1 ;;
        vbody <- region (
          tg <- tagq ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (tr_o c) (tr_oty c) (tr_otext c) gi0 8))) ;;
        emit (AsyncLocalIf (vreg pair) (snd vbody)) ;;;
        sbody <- region (
          emit (AsyncPrim (mkp "memref.store" [(v0, f32t); (tr_o c, tr_oty c); (gi0, idx)] [] [])) ;;;
          emit (AsyncPrim (mkp "memref.store" [(v1, f32t); (tr_o c, tr_oty c); (gi1, idx)] [] []))) ;;
        emit (AsyncLocalIf (vreg s0) (snd sbody))
    end
  else
    let gi1 := match gi1_opt with Some x => x | None => gi0 end in
    gen_store_val c iv lits ok0 a0 row0 pos0 ch gi0 ;;;
    gen_store_val c iv lits ok1 a1 row1 pos1 ch gi1.

Definition gen_epilogue (c : trc) (iv : trinit) (tt : trtile) (acc : list nat) : M unit :=
  let arows := trc_arows c in
  let brows := trc_brows c in
  lits <- (match tr_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
  lane <- imm "arith.remui" (ri_tid iv) 32 ;; warp <- imm "arith.divui" (ri_tid iv) 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  wm <- imm "arith.remui" warp 2 ;; wn <- imm "arith.divui" warp 2 ;;
  wmr <- imm "arith.muli" wm (trc_warpm c) ;; wnr <- imm "arith.muli" wn (trc_warpn c) ;;
  ores8 <- imm "arith.andi" (tr_po c) 7 ;; o8 <- cmp Eq idx ores8 (ri_c0 iv) ;;
  t2 <- imm "arith.muli" t 2 ;;
  wmg <- ib "arith.addi" wmr g ;;
  wn2 <- ib "arith.addi" wnr t2 ;;
  if tr_packed c then
    (* Outer loop over j so only one column-pair's coordinates are live at a time *)
    mfor brows (fun j =>
      n0 <- trc_addimm wn2 (8 * j) ;;
      gq0 <- ib "arith.addi" (rt_g0 tt) n0 ;;
      act0 <- cmp ULt idx gq0 (ri_pkslots iv) ;;
      gb0 <- imm "arith.divui" gq0 (tr_out_plane c) ;;
      p0 <- imm "arith.remui" gq0 (tr_out_plane c) ;;
      bo0 <- imm "arith.muli" gb0 (tr_oc c) ;;
      if trc_pair_vec c then
        p1 <- (match tr_epi c with Some _ => imm "arith.addi" p0 1 | None => ret p0 end) ;;
        mfor arows (fun i => mfor 2 (fun hh =>
          ch <- trc_addimm wmg (16 * i + 8 * hh) ;;
          let a0 := nth ((i * brows + j) * 4 + 2 * hh) acc 0 in
          let a1 := nth ((i * brows + j) * 4 + 2 * hh + 1) acc 0 in
          gr0 <- ib "arith.addi" bo0 ch ;;
          gra0 <- cmp ULt idx gr0 (tr_rows c) ;;
          go0 <- imm "arith.muli" gr0 (tr_out_plane c) ;;
          gi0 <- ib "arith.addi" go0 p0 ;;
          ok0 <- bin "arith.andi" i1t act0 gra0 ;;
          gen_store_pair c iv o8 lits ok0 ok0 a0 a1 gr0 gr0 p0 p1 ch gi0 None))
      else
        gq1 <- imm "arith.addi" gq0 1 ;;
        act1 <- cmp ULt idx gq1 (ri_pkslots iv) ;;
        gb1 <- imm "arith.divui" gq1 (tr_out_plane c) ;;
        p1 <- imm "arith.remui" gq1 (tr_out_plane c) ;;
        bo1 <- imm "arith.muli" gb1 (tr_oc c) ;;
        mfor arows (fun i => mfor 2 (fun hh =>
          ch <- trc_addimm wmg (16 * i + 8 * hh) ;;
          let a0 := nth ((i * brows + j) * 4 + 2 * hh) acc 0 in
          let a1 := nth ((i * brows + j) * 4 + 2 * hh + 1) acc 0 in
          gr0 <- ib "arith.addi" bo0 ch ;;
          gra0 <- cmp ULt idx gr0 (tr_rows c) ;;
          go0 <- imm "arith.muli" gr0 (tr_out_plane c) ;;
          gi0 <- ib "arith.addi" go0 p0 ;;
          ok0 <- bin "arith.andi" i1t act0 gra0 ;;
          gr1 <- ib "arith.addi" bo1 ch ;;
          gra1 <- cmp ULt idx gr1 (tr_rows c) ;;
          go1 <- imm "arith.muli" gr1 (tr_out_plane c) ;;
          gi1 <- ib "arith.addi" go1 p1 ;;
          ok1 <- bin "arith.andi" i1t act1 gra1 ;;
          gen_store_pair c iv o8 lits ok0 ok1 a0 a1 gr0 gr1 p0 p1 ch gi0 (Some gi1))))
  else
    (* Rectangle tile: outer loop over j so per-j coordinates (divui/remui by cols) are computed once *)
    toh0 <- op1 "arith.index_castui" idx [(rt_oh0 tt, i32t)] [] ;;
    tow0 <- op1 "arith.index_castui" idx [(rt_ow0 tt, i32t)] [] ;;
    mfor brows (fun j =>
      n0 <- trc_addimm wn2 (8 * j) ;;
      sr0 <- imm "arith.divui" n0 (tr_cols c) ;; sc0 <- imm "arith.remui" n0 (tr_cols c) ;;
      in0 <- cmpimm ULt n0 (tr_cols c * tr_trows c) ;;
      oh0 <- ib "arith.addi" toh0 sr0 ;; ow0 <- ib "arith.addi" tow0 sc0 ;;
      hin0 <- cmpimm ULt oh0 (tr_out_h c) ;; win0 <- cmpimm ULt ow0 (tr_out_w c) ;;
      k10 <- bin "arith.andi" i1t in0 hin0 ;; act0 <- bin "arith.andi" i1t k10 win0 ;;
      p10 <- imm "arith.muli" oh0 (tr_out_w c) ;; pos0 <- ib "arith.addi" p10 ow0 ;;
      if trc_pair_vec c then
        pos1 <- (match tr_epi c with Some _ => imm "arith.addi" pos0 1 | None => ret pos0 end) ;;
        mfor arows (fun i => mfor 2 (fun hh =>
          ch <- trc_addimm wmg (16 * i + 8 * hh) ;;
          row <- ib "arith.addi" (rt_tbo tt) ch ;;
          ract <- cmp ULt idx row (tr_rows c) ;;
          go <- imm "arith.muli" row (tr_out_plane c) ;;
          let a0 := nth ((i * brows + j) * 4 + 2 * hh) acc 0 in
          let a1 := nth ((i * brows + j) * 4 + 2 * hh + 1) acc 0 in
          gi0 <- ib "arith.addi" go pos0 ;;
          ok0 <- bin "arith.andi" i1t act0 ract ;;
          gen_store_pair c iv o8 lits ok0 ok0 a0 a1 row row pos0 pos1 ch gi0 None))
      else
        n1 <- imm "arith.addi" n0 1 ;;
        sr1 <- imm "arith.divui" n1 (tr_cols c) ;; sc1 <- imm "arith.remui" n1 (tr_cols c) ;;
        in1 <- cmpimm ULt n1 (tr_cols c * tr_trows c) ;;
        oh1 <- ib "arith.addi" toh0 sr1 ;; ow1 <- ib "arith.addi" tow0 sc1 ;;
        hin1 <- cmpimm ULt oh1 (tr_out_h c) ;; win1 <- cmpimm ULt ow1 (tr_out_w c) ;;
        k11 <- bin "arith.andi" i1t in1 hin1 ;; act1 <- bin "arith.andi" i1t k11 win1 ;;
        p11 <- imm "arith.muli" oh1 (tr_out_w c) ;; pos1 <- ib "arith.addi" p11 ow1 ;;
        mfor arows (fun i => mfor 2 (fun hh =>
          ch <- trc_addimm wmg (16 * i + 8 * hh) ;;
          row <- ib "arith.addi" (rt_tbo tt) ch ;;
          ract <- cmp ULt idx row (tr_rows c) ;;
          go <- imm "arith.muli" row (tr_out_plane c) ;;
          let a0 := nth ((i * brows + j) * 4 + 2 * hh) acc 0 in
          let a1 := nth ((i * brows + j) * 4 + 2 * hh + 1) acc 0 in
          gi0 <- ib "arith.addi" go pos0 ;;
          ok0 <- bin "arith.andi" i1t act0 ract ;;
          gi1 <- ib "arith.addi" go pos1 ;;
          ok1 <- bin "arith.andi" i1t act1 ract ;;
          gen_store_pair c iv o8 lits ok0 ok1 a0 a1 row row pos0 pos1 ch gi0 (Some gi1)))).

(** ** The ring tile *)
Definition trc_mk_accs (inits : list nat) (ty : normalized_type) : M (list (nat * nat)) :=
  mmap (fun init => a <- fresh ;; o <- fresh ;; ret (a, o)) inits.

Definition trc_la (inits nexts : list nat) (ao : list (nat * nat)) (ty : normalized_type) : list loop_arg :=
  map (fun x => let '((init, next), (a, o)) := x in LaAcc a init next o ty) (combine (combine inits nexts) ao).

Definition gen_advance (c : trc) (iv : trinit) (kh kc : nat) : M (nat * nat) :=
  k1 <- kconst i32t 1 ;;
  c1 <- bin "arith.addi" i32t kc k1 ;;
  kcpk <- kconst i32t (Z.of_nat (trc_cpk c)) ;;
  cin <- cmp ULt i32t c1 kcpk ;;
  h1 <- bin "arith.addi" i32t kh k1 ;;
  nkc <- sel i32t cin c1 (ri_wzero iv) ;;
  nkh <- sel i32t cin kh h1 ;;
  ret (nkh, nkc).

Definition gen_seg (c : trc) (iv : trinit) (tt : trtile) (vec : bool)
    (a0 f0 : list nat) : M (ring_seg * list nat) :=
  ch <- fresh ;;
  aa <- trc_mk_accs a0 f32t ;;
  ff <- trc_mk_accs f0 i32t ;;
  rw <- region (
    fk1 <- gen_frags c iv 1 0 ;;
    Y0 <- gen_mma c (map fst ff) (map fst aa) ;;
    ret (fk1, Y0)) ;;
  let '((fk1, Y0), rws) := rw in
  if Nat.ltb 2 (trc_kiters c) then
    kh_a <- fresh ;; kh_o <- fresh ;;
    kc_a <- fresh ;; kc_o <- fresh ;;
    gp <- region (
      chn <- imm "arith.addi" ch 2 ;;
      chlive <- cmpimm ULt chn (trc_kiters c) ;;
      ret (chn, chlive)) ;;
    let '((chn, chlive), gpre) := gp in
    gb <- gen_group_body c iv tt vec (ret chn) (ret kh_a) (ret kc_a) (trc_ns - 1) ;;
    let g := AsyncSeq gpre (AsyncSeq (AsyncBranchIf (vreg chlive) gb None) trc_commit) in
    rn <- region (
      fnext <- gen_frags c iv 0 1 ;;
      Y1 <- gen_mma c fk1 Y0 ;;
      adv <- gen_advance c iv kh_a kc_a ;;
      ret (Y1, fnext, fst adv, snd adv)) ;;
    let '((((Y1, fnext), nkh), nkc), rns) := rn in
    let args := trc_la a0 Y1 aa f32t ++ trc_la f0 fnext ff i32t ++
                [LaAcc kh_a (ri_ikh0 iv) nkh kh_o i32t; LaAcc kc_a (ri_ikc0 iv) nkc kc_o i32t] in
    ret (RSeg1Pre (vreg ch) (vreg (ri_ub_kiters iv)) args rws g rns, map snd aa)
  else
    rn <- region (
      fnext <- gen_frags c iv 0 1 ;;
      Y1 <- gen_mma c fk1 Y0 ;;
      ret (Y1, fnext)) ;;
    let '((Y1, fnext), rns) := rn in
    let args := trc_la a0 Y1 aa f32t ++ trc_la f0 fnext ff i32t in
    ret (RSeg1Pre (vreg ch) (vreg (ri_ub_kiters iv)) args rws trc_empty_group rns, map snd aa).

(** ** Coalesced SMEM-staged epilogue reusing ring slots via [ep_okb].
    Each slot [(buf, hh)] is partitioned into [2 * brows] disjoint 512-byte bands
    ([k = 2*j + r], total [2 * brows * 512 = trc_sb_bytes c] bytes for both [SLOTS = 64] and [128]).
    Within each band, lane [(warp, g, t)] writes to word
    [warp * 32 + (g xor j) * 4 + (t xor (g mod 2))], giving 0-way bank conflicts on both
    [STS.32] and [LDS.32] across both [lane_w = 2] and [lane_w = 4]. *)
Definition gen_ostage_wr_one (c : trc) (ep_tid : nat) (acc : list nat) (buf i : nat) : M async_mlir_stmt :=
  let brows := trc_brows c in
  hs <- mmap (fun hh =>
    r <- region (
      lane <- imm "arith.remui" ep_tid 32 ;; warp <- imm "arith.divui" ep_tid 32 ;;
      g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
      wb0 <- imm "arith.muli" warp 32 ;;
      g4 <- imm "arith.muli" g 4 ;;
      gm2 <- imm "arith.andi" g 1 ;;
      tswz <- ib "arith.xori" t gm2 ;;
      w0a <- ib "arith.addi" wb0 g4 ;;
      w0 <- ib "arith.addi" w0a tswz ;;
      b0 <- imm "arith.muli" w0 4 ;;
      ws <- mmap (fun j =>
        b <- (if Nat.eqb j 0 then ret b0 else imm "arith.xori" b0 (j * 16)) ;;
        b1 <- imm "arith.xori" b 64 ;;
        b64 <- icast b i64t ;;
        b1_64 <- icast b1 i64t ;;
        let a0 := nth ((i * brows + j) * 4 + 2 * hh) acc 0 in
        let a1 := nth ((i * brows + j) * 4 + 2 * hh + 1) acc 0 in
        k0 <- op1 "arith.bitcast" i32t [(a0, f32t)] [] ;;
        k1 <- op1 "arith.bitcast" i32t [(a1, f32t)] [] ;;
        ret [(k0, mk_cp_line (vreg b64) ((2 * j) * 512) 512 ""%string 4 None []);
             (k1, mk_cp_line (vreg b1_64) ((2 * j + 1) * 512) 512 ""%string 4 None [])]) (seq 0 brows) ;;
      ret (concat ws)) ;;
    let '(words, sc) := r in
    match words with
    | w0 :: wtl =>
        tg <- tagq ;;
        ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref buf hh) w0 wtl)))
    | [] => ret sc
    end) [0; 1] ;;
  match hs with [s0; s1] => ret (AsyncSeq s0 s1) | _ => ret AsyncSkip end.

(** Conflict-free lane-word loader matching [gen_ostage_wr_one]: loads [lane_w] consecutive
    slots for row [rloc = ep_group + rowsper * it] from band [2*j_rd] and [2*j_rd + 1]. *)
Definition gen_ostage_load_lane (c : trc) (b0_64 b0o_64 b1_64 b1o_64 : nat) (buf hh : nat) : M (list nat) :=
  let lane_w := trc_lane_width c in
  let sb_bytes := trc_sb_bytes c in
  d0 <- fresh ;; tg0 <- tagq ;;
  emit (AsyncNvvm (NvvmSmemLoadAt tg0 d0 (mk_smem_slot_ref buf hh)
          (mk_cp_line (vreg b0_64) 0 sb_bytes ""%string 4 None []))) ;;;
  f0 <- op1 "arith.bitcast" f32t [(d0, i32t)] [] ;;
  d1 <- fresh ;; tg1 <- tagq ;;
  emit (AsyncNvvm (NvvmSmemLoadAt tg1 d1 (mk_smem_slot_ref buf hh)
          (mk_cp_line (vreg b0o_64) 512 (sb_bytes - 512) ""%string 4 None []))) ;;;
  f1 <- op1 "arith.bitcast" f32t [(d1, i32t)] [] ;;
  if Nat.eqb lane_w 4 then
    d2 <- fresh ;; tg2 <- tagq ;;
    emit (AsyncNvvm (NvvmSmemLoadAt tg2 d2 (mk_smem_slot_ref buf hh)
            (mk_cp_line (vreg b1_64) 0 sb_bytes ""%string 4 None []))) ;;;
    f2 <- op1 "arith.bitcast" f32t [(d2, i32t)] [] ;;
    d3 <- fresh ;; tg3 <- tagq ;;
    emit (AsyncNvvm (NvvmSmemLoadAt tg3 d3 (mk_smem_slot_ref buf hh)
            (mk_cp_line (vreg b1o_64) 512 (sb_bytes - 512) ""%string 4 None []))) ;;;
    f3 <- op1 "arith.bitcast" f32t [(d3, i32t)] [] ;;
    ret [f0; f1; f2; f3]
  else
    ret [f0; f1].

Definition gen_il_addr_pre (c : trc) (il : trc_interleave) (img cc wp qh qw : nat) : M nat :=
  t1 <- trc_mulimm img (til_oct il) ;; t2 <- ib "arith.addi" t1 cc ;;
  t3 <- trc_mulimm t2 (til_hq il) ;;   t4 <- ib "arith.addi" t3 qh ;;
  t5 <- trc_mulimm t4 (til_sh il) ;;   t6 <- trc_addimm t5 (til_hp il) ;;
  t7 <- trc_mulimm t6 (til_wq il) ;;   t8 <- ib "arith.addi" t7 qw ;;
  t9 <- trc_mulimm t8 (til_sw il) ;;   ib "arith.addi" t9 wp.

(** Read & publish one or two m-tiles [bis : list (buf * i)] after one barrier.
    Uses non-nested [AsyncLocalIf] so ptxas predicates vector/scalar stores directly without
    emitting [BSSY]/[BSYNC] convergence barriers, and evaluates [tre_output] once. *)
Definition gen_ostage_rd_group (c : trc) (iv : trinit) (tt : trtile) (ep_tid : nat) (bis : list (nat * nat)) : M async_mlir_stmt :=
  let warpn := trc_warpn c in
  let lane_w := trc_lane_width c in
  let vec_w := trc_vec_width c in
  let eplanes := warpn / lane_w in
  let rowsper := 32 / eplanes in
  let its := 8 / rowsper in
  r <- region (
    lits <- (match tr_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
    lane <- imm "arith.remui" ep_tid 32 ;; warp <- imm "arith.divui" ep_tid 32 ;;
    wm <- imm "arith.remui" warp 2 ;; wn <- imm "arith.divui" warp 2 ;;
    wmr <- imm "arith.muli" wm (trc_warpm c) ;; wnr <- imm "arith.muli" wn (trc_warpn c) ;;
    ep_lane <- imm "arith.remui" lane eplanes ;;
    ep_group <- imm "arith.divui" lane eplanes ;;
    ep_col <- imm "arith.muli" ep_lane lane_w ;;
    en0 <- ib "arith.addi" wnr ep_col ;;
    wb0 <- imm "arith.muli" warp 32 ;;
    j_rd <- imm "arith.divui" ep_col 8 ;;
    b_band0 <- imm "arith.muli" j_rd 1024 ;;
    cm8 <- imm "arith.remui" ep_col 8 ;;
    t_lo <- imm "arith.divui" cm8 2 ;;
    g0_swz <- ib "arith.xori" ep_group j_rd ;;
    g0_4 <- imm "arith.muli" g0_swz 4 ;;
    eg_m2 <- imm "arith.andi" ep_group 1 ;;
    t0_swz <- ib "arith.xori" t_lo eg_m2 ;;
    w0a <- ib "arith.addi" wb0 g0_4 ;;
    w0 <- ib "arith.addi" w0a t0_swz ;;
    bb0 <- imm "arith.muli" w0 4 ;;
    bo0_base <- ib "arith.addi" b_band0 bb0 ;;
    let gen_load_it (it buf hh : nat) : M (list nat) :=
      let drow := rowsper * it in
      let xmask := drow * 16 + (drow mod 2) * 4 in
      bo0 <- (if Nat.eqb xmask 0 then ret bo0_base else imm "arith.xori" bo0_base xmask) ;;
      bo0o <- imm "arith.xori" bo0 64 ;;
      b0_64 <- icast bo0 i64t ;;
      b0o_64 <- icast bo0o i64t ;;
      b1s <- (if Nat.eqb lane_w 4 then
                bo1 <- imm "arith.xori" bo0 4 ;;
                bo1o <- imm "arith.xori" bo1 64 ;;
                x1 <- icast bo1 i64t ;; x1o <- icast bo1o i64t ;; ret (x1, x1o)
              else ret (b0_64, b0o_64)) ;;
      gen_ostage_load_lane c b0_64 b0o_64 (fst b1s) (snd b1s) buf hh in
    if Nat.leb 2 vec_w then
      (* Coalesced vector store (vec_w = lane_w in {2, 4}): all lane_w cols share act0, bo0, pos0+k *)
      al_mask <- imm "arith.andi" (tr_po c) (4 * lane_w - 1) ;;
      o_al <- cmp Eq idx al_mask (ri_c0 iv) ;;
      o_nal <- bin "arith.xori" i1t o_al (ri_tru iv) ;;
      col0 <- (if tr_packed c then
                 gq0 <- ib "arith.addi" (rt_g0 tt) en0 ;;
                 act0 <- cmp ULt idx gq0 (ri_pkslots iv) ;;
                 gb0 <- imm "arith.divui" gq0 (tr_out_plane c) ;;
                 p0 <- imm "arith.remui" gq0 (tr_out_plane c) ;;
                 bo0_c <- imm "arith.muli" gb0 (tr_oc c) ;;
                 ret (p0, act0, bo0_c)
               else
                 toh0 <- op1 "arith.index_castui" idx [(rt_oh0 tt, i32t)] [] ;;
                 tow0 <- op1 "arith.index_castui" idx [(rt_ow0 tt, i32t)] [] ;;
                 sr0 <- imm "arith.divui" en0 (tr_cols c) ;; sc0 <- imm "arith.remui" en0 (tr_cols c) ;;
                 in0 <- cmpimm ULt en0 (tr_cols c * tr_trows c) ;;
                 oh0 <- ib "arith.addi" toh0 sr0 ;; ow0 <- ib "arith.addi" tow0 sc0 ;;
                 hin0 <- cmpimm ULt oh0 (tr_out_h c) ;; win0 <- cmpimm ULt ow0 (tr_out_w c) ;;
                 k10 <- bin "arith.andi" i1t in0 hin0 ;; act0 <- bin "arith.andi" i1t k10 win0 ;;
                 p10 <- imm "arith.muli" oh0 (tr_out_w c) ;; pos0 <- ib "arith.addi" p10 ow0 ;;
                 ret (pos0, act0, ri_c0 iv)) ;;
      let '(pos0, act0, bo0_c) := col0 in
      ch_base <- ib "arith.addi" wmr ep_group ;;
      row_base <- (if tr_packed c then ib "arith.addi" bo0_c ch_base else ib "arith.addi" (rt_tbo tt) ch_base) ;;
      go_base <- imm "arith.muli" row_base (tr_out_plane c) ;;
      gi_base <- ib "arith.addi" go_base pos0 ;;
      match tr_epi c with
      | None =>
          let emit_arm (as_vec : bool) : M unit :=
            _ <- mmap (fun bi =>
              let '(buf, i) := bi in
              mfor 2 (fun hh =>
                mfor its (fun it =>
                  let dr := 16 * i + 8 * hh + rowsper * it in
                  fvals <- gen_load_it it buf hh ;;
                  row <- trc_addimm row_base dr ;;
                  ract <- cmp ULt idx row (tr_rows c) ;;
                  gi0 <- trc_addimm gi_base (dr * tr_out_plane c) ;;
                  ok <- bin "arith.andi" i1t act0 ract ;;
                  st <- region (
                    if as_vec then
                      tg <- tagq ;;
                      emit (AsyncNvvm (NvvmGlobalVecStore tg fvals (tr_o c) (tr_oty c) (tr_otext c) gi0 (4 * lane_w)))
                    else
                      mfor lane_w (fun k =>
                        gk <- trc_addimm gi0 k ;;
                        emit (AsyncPrim (mkp "memref.store" [(nth k fvals 0, f32t); (tr_o c, tr_oty c); (gk, idx)] [] [])))) ;;
                  emit (AsyncLocalIf (vreg ok) (snd st))))) bis ;;
            ret Datatypes.tt in
          varm <- region (emit_arm true) ;;
          sarm <- region (emit_arm false) ;;
          emit (AsyncBranchIf (vreg o_al) (snd varm) (Some (snd sarm)))
      | Some e =>
          let heavy := existsb (fun o => match o with
                                         | TrceSwUnary _ _ _ | TrceHwExp _ _ | TrceHwDiv _ _ _ => true
                                         | _ => false
                                         end) (tre_ops e) || Nat.leb 6 (List.length (tre_ops e)) in
          if heavy && Nat.ltb 1 its then
            ub_its <- kidx its ;;
            _ <- mmap (fun bi =>
              let '(buf, i) := bi in
              mfor 2 (fun hh =>
                it_v <- fresh ;;
                body <- region (
                  drow <- trc_mulimm it_v rowsper ;;
                  d16 <- imm "arith.muli" drow 16 ;;
                  dp <- imm "arith.andi" drow 1 ;;
                  dp4 <- imm "arith.muli" dp 4 ;;
                  xmask <- ib "arith.addi" d16 dp4 ;;
                  bo0 <- ib "arith.xori" bo0_base xmask ;;
                  bo0o <- imm "arith.xori" bo0 64 ;;
                  b0_64 <- icast bo0 i64t ;;
                  b0o_64 <- icast bo0o i64t ;;
                  b1s <- (if Nat.eqb lane_w 4 then
                            bo1 <- imm "arith.xori" bo0 4 ;;
                            bo1o <- imm "arith.xori" bo1 64 ;;
                            x1 <- icast bo1 i64t ;; x1o <- icast bo1o i64t ;; ret (x1, x1o)
                          else ret (b0_64, b0o_64)) ;;
                  fvals <- gen_ostage_load_lane c b0_64 b0o_64 (fst b1s) (snd b1s) buf hh ;;
                  let dr0 := 16 * i + 8 * hh in
                  dr <- trc_addimm drow dr0 ;;
                  ch_r <- ib "arith.addi" ch_base dr ;;
                  row <- ib "arith.addi" row_base dr ;;
                  ract <- cmp ULt idx row (tr_rows c) ;;
                  gi_d <- imm "arith.muli" dr (tr_out_plane c) ;;
                  gi0 <- ib "arith.addi" gi_base gi_d ;;
                  ok <- bin "arith.andi" i1t act0 ract ;;
                  ok_vec <- bin "arith.andi" i1t ok o_al ;;
                  ok_sca <- bin "arith.andi" i1t ok o_nal ;;
                  srow <- op1 "arith.select" idx [(ok, i1t); (row, idx); (ri_c0 iv, idx)] [] ;;
                  vs <- mmap (fun k =>
                    pk <- trc_addimm pos0 k ;;
                    gk <- trc_addimm gi0 k ;;
                    spk <- op1 "arith.select" idx [(ok, i1t); (pk, idx); (ri_c0 iv, idx)] [] ;;
                    sgk <- op1 "arith.select" idx [(ok, i1t); (gk, idx); (ri_c0 iv, idx)] [] ;;
                    tre_output e lits (nth k fvals 0) srow spk ch_r sgk) (seq 0 lane_w) ;;
                  vb <- region (
                    tg <- tagq ;;
                    emit (AsyncNvvm (NvvmGlobalVecStore tg vs (tr_o c) (tr_oty c) (tr_otext c) gi0 (4 * lane_w)))) ;;
                  emit (AsyncLocalIf (vreg ok_vec) (snd vb)) ;;;
                  sb <- region (
                    mfor lane_w (fun k =>
                      gk <- trc_addimm gi0 k ;;
                      emit (AsyncPrim (mkp "memref.store" [(nth k vs 0, f32t); (tr_o c, tr_oty c); (gk, idx)] [] [])))) ;;
                  emit (AsyncLocalIf (vreg ok_sca) (snd sb))) ;;
                emit (AsyncFor (vreg it_v) "%c0"%string (vreg ub_its) "%c1"%string [] (snd body)))) bis ;;
            ret Datatypes.tt
          else
          _ <- mmap (fun bi =>
            let '(buf, i) := bi in
            mfor 2 (fun hh =>
              mfor its (fun it =>
                let dr := 16 * i + 8 * hh + rowsper * it in
                fvals <- gen_load_it it buf hh ;;
                ch_r <- trc_addimm ch_base dr ;;
                row <- trc_addimm row_base dr ;;
                ract <- cmp ULt idx row (tr_rows c) ;;
                gi0 <- trc_addimm gi_base (dr * tr_out_plane c) ;;
                ok <- bin "arith.andi" i1t act0 ract ;;
                ok_vec <- bin "arith.andi" i1t ok o_al ;;
                ok_sca <- bin "arith.andi" i1t ok o_nal ;;
                srow <- op1 "arith.select" idx [(ok, i1t); (row, idx); (ri_c0 iv, idx)] [] ;;
                vs <- mmap (fun k =>
                  pk <- trc_addimm pos0 k ;;
                  gk <- trc_addimm gi0 k ;;
                  spk <- op1 "arith.select" idx [(ok, i1t); (pk, idx); (ri_c0 iv, idx)] [] ;;
                  sgk <- op1 "arith.select" idx [(ok, i1t); (gk, idx); (ri_c0 iv, idx)] [] ;;
                  tre_output e lits (nth k fvals 0) srow spk ch_r sgk) (seq 0 lane_w) ;;
                vb <- region (
                  tg <- tagq ;;
                  emit (AsyncNvvm (NvvmGlobalVecStore tg vs (tr_o c) (tr_oty c) (tr_otext c) gi0 (4 * lane_w)))) ;;
                emit (AsyncLocalIf (vreg ok_vec) (snd vb)) ;;;
                sb <- region (
                  mfor lane_w (fun k =>
                    gk <- trc_addimm gi0 k ;;
                    emit (AsyncPrim (mkp "memref.store" [(nth k vs 0, f32t); (tr_o c, tr_oty c); (gk, idx)] [] [])))) ;;
                emit (AsyncLocalIf (vreg ok_sca) (snd sb))))) bis ;;
          ret Datatypes.tt
      end
    else
      if match tr_interleave c with None => Nat.leb 16 (trc_kiters c) | Some _ => false end then
          (* Unit-stride coalesced scalar stores: 32 lanes write 32 consecutive columns per STG.32,
             with 0-way bank-conflict LDS.32 via the [w xor 16] odd-band shift. *)
          let sb_bytes := trc_sb_bytes c in
          let nhalves := warpn / 32 in
          toh0 <- (if tr_packed c then ret (ri_c0 iv) else op1 "arith.index_castui" idx [(rt_oh0 tt, i32t)] []) ;;
          tow0 <- (if tr_packed c then ret (ri_c0 iv) else op1 "arith.index_castui" idx [(rt_ow0 tt, i32t)] []) ;;
          rb_rect <- (if tr_packed c then ret (ri_c0 iv) else ib "arith.addi" (rt_tbo tt) wmr) ;;
          gb_rect <- (if tr_packed c then ret (ri_c0 iv) else imm "arith.muli" rb_rect (tr_out_plane c)) ;;
          j_base <- imm "arith.divui" lane 8 ;;
          r_rd <- imm "arith.remui" lane 2 ;;
          lm8 <- imm "arith.remui" lane 8 ;;
          t_lo <- imm "arith.divui" lm8 2 ;;
          r16 <- imm "arith.muli" r_rd 16 ;;
          mfor nhalves (fun half =>
            ep_col_u <- trc_addimm lane (32 * half) ;;
            en_u <- ib "arith.addi" wnr ep_col_u ;;
            j_u <- trc_addimm j_base (4 * half) ;;
            j2 <- imm "arith.muli" j_u 2 ;;
            band <- ib "arith.addi" j2 r_rd ;;
            b_band <- imm "arith.muli" band 512 ;;
            j4 <- imm "arith.muli" j_u 4 ;;
            jt <- ib "arith.addi" j4 t_lo ;;
            jtr <- ib "arith.xori" jt r16 ;;
            wu <- ib "arith.addi" wb0 jtr ;;
            bbu <- imm "arith.muli" wu 4 ;;
            bou_base <- ib "arith.addi" b_band bbu ;;
            base_u <- (if tr_packed c then
                         gqu <- ib "arith.addi" (rt_g0 tt) en_u ;;
                         actu <- cmp ULt idx gqu (ri_pkslots iv) ;;
                         gbu <- imm "arith.divui" gqu (tr_out_plane c) ;;
                         pu <- imm "arith.remui" gqu (tr_out_plane c) ;;
                         bou <- imm "arith.muli" gbu (tr_oc c) ;;
                         ret (pu, actu, bou)
                       else
                         sru <- imm "arith.divui" en_u (tr_cols c) ;; scu <- imm "arith.remui" en_u (tr_cols c) ;;
                         inu <- cmpimm ULt en_u (tr_cols c * tr_trows c) ;;
                         ohu <- ib "arith.addi" toh0 sru ;; owu <- ib "arith.addi" tow0 scu ;;
                         hinu <- cmpimm ULt ohu (tr_out_h c) ;; winu <- cmpimm ULt owu (tr_out_w c) ;;
                         k1u <- bin "arith.andi" i1t inu hinu ;; actu <- bin "arith.andi" i1t k1u winu ;;
                         p1u <- imm "arith.muli" ohu (tr_out_w c) ;; posu <- ib "arith.addi" p1u owu ;;
                         ret (posu, actu, ri_c0 iv)) ;;
            let '(posu, actu, bou_c) := base_u in
            gi_base_u <- (if tr_packed c then ret (ri_c0 iv) else ib "arith.addi" gb_rect posu) ;;
            _ <- mmap (fun bi =>
              let '(buf, i) := bi in
              mfor 2 (fun hh =>
                mfor 8 (fun drow =>
                  let dr := 16 * i + 8 * hh + drow in
                  let xmask := drow * 16 + (drow mod 2) * 4 in
                  bo <- (if Nat.eqb xmask 0 then ret bou_base else imm "arith.xori" bou_base xmask) ;;
                  bo64 <- icast bo i64t ;;
                  du <- fresh ;; tgu <- tagq ;;
                  emit (AsyncNvvm (NvvmSmemLoadAt tgu du (mk_smem_slot_ref buf hh)
                          (mk_cp_line (vreg bo64) 0 sb_bytes ""%string 4 None []))) ;;;
                  fu <- op1 "arith.bitcast" f32t [(du, i32t)] [] ;;
                  ch_r <- trc_addimm wmr dr ;;
                  r_u <- (if tr_packed c then
                            rowu <- ib "arith.addi" bou_c ch_r ;;
                            ractu <- cmp ULt idx rowu (tr_rows c) ;;
                            gou <- imm "arith.muli" rowu (tr_out_plane c) ;;
                            giu <- ib "arith.addi" gou posu ;;
                            ret (rowu, ractu, giu)
                          else
                            rowu <- trc_addimm rb_rect dr ;;
                            ractu <- cmp ULt idx rowu (tr_rows c) ;;
                            giu <- trc_addimm gi_base_u (dr * tr_out_plane c) ;;
                            ret (rowu, ractu, giu)) ;;
                  let '(rowu, ractu, giu) := r_u in
                  oku <- bin "arith.andi" i1t actu ractu ;;
                  st <- region (
                    vu <- (match tr_epi c with
                           | None => ret fu
                           | Some e => tre_output e lits fu rowu posu ch_r giu
                           end) ;;
                    emit (AsyncPrim (mkp "memref.store" [(vu, f32t); (tr_o c, tr_oty c); (giu, idx)] [] []))) ;;
                  emit (AsyncLocalIf (vreg oku) (snd st))))) bis ;;
            ret Datatypes.tt)
      else
      (* Non-crop interleave or short-K scalar mode *)
      toh0 <- (if tr_packed c then ret (ri_c0 iv) else op1 "arith.index_castui" idx [(rt_oh0 tt, i32t)] []) ;;
      tow0 <- (if tr_packed c then ret (ri_c0 iv) else op1 "arith.index_castui" idx [(rt_ow0 tt, i32t)] []) ;;
      cols <- mmap (fun k =>
        nk <- trc_addimm en0 k ;;
        base_c <- (if tr_packed c then
                     gqk <- ib "arith.addi" (rt_g0 tt) nk ;;
                     actk <- cmp ULt idx gqk (ri_pkslots iv) ;;
                     gbk <- imm "arith.divui" gqk (tr_out_plane c) ;;
                     pk <- imm "arith.remui" gqk (tr_out_plane c) ;;
                     bok <- imm "arith.muli" gbk (tr_oc c) ;;
                     ret (pk, actk, bok)
                   else
                     srk <- imm "arith.divui" nk (tr_cols c) ;; sck <- imm "arith.remui" nk (tr_cols c) ;;
                     ink <- cmpimm ULt nk (tr_cols c * tr_trows c) ;;
                     ohk <- ib "arith.addi" toh0 srk ;; owk <- ib "arith.addi" tow0 sck ;;
                     hink <- cmpimm ULt ohk (tr_out_h c) ;; wink <- cmpimm ULt owk (tr_out_w c) ;;
                     k1k <- bin "arith.andi" i1t ink hink ;; actk <- bin "arith.andi" i1t k1k wink ;;
                     p1k <- imm "arith.muli" ohk (tr_out_w c) ;; posk <- ib "arith.addi" p1k owk ;;
                     ret (posk, actk, ri_c0 iv)) ;;
        let '(posk, actk, bok) := base_c in
        il_c <- (match tr_interleave c with
                 | Some il =>
                     qhk <- imm "arith.divui" posk (til_wq il) ;;
                     qwk <- imm "arith.remui" posk (til_wq il) ;;
                     ret (qhk, qwk)
                 | None => ret (ri_c0 iv, ri_c0 iv)
                 end) ;;
        ret (posk, actk, bok, fst il_c, snd il_c)) (seq 0 lane_w) ;;
      ch_base <- ib "arith.addi" wmr ep_group ;;
      rb_rect <- (if tr_packed c then ret (ri_c0 iv) else ib "arith.addi" (rt_tbo tt) ch_base) ;;
      gb_rect <- (if tr_packed c then ret (ri_c0 iv) else imm "arith.muli" rb_rect (tr_out_plane c)) ;;
      gi_bases <- (if tr_packed c then ret []
                   else mmap (fun k =>
                     let '(posk, _, _, _, _) := nth k cols (0, 0, 0, 0, 0) in
                     ib "arith.addi" gb_rect posk) (seq 0 lane_w)) ;;
      _ <- mmap (fun bi =>
        let '(buf, i) := bi in
        mfor 2 (fun hh =>
          mfor its (fun it =>
            let dr := 16 * i + 8 * hh + rowsper * it in
            fvals <- gen_load_it it buf hh ;;
            ch_r <- trc_addimm ch_base dr ;;
            row_info <- (if tr_packed c then ret (ri_c0 iv, ri_tru iv)
                         else
                           row <- trc_addimm rb_rect dr ;;
                           ract <- cmp ULt idx row (tr_rows c) ;;
                           ret (row, ract)) ;;
            let '(row_rect, ract_rect) := row_info in
            il_row <- (match tr_interleave c with
                       | Some il =>
                           wp <- imm "arith.divui" ch_r (til_oct il) ;;
                           cc <- imm "arith.remui" ch_r (til_oct il) ;;
                           img <- (if tr_packed c then ret (ri_c0 iv) else imm "arith.divui" row_rect (tr_oc c)) ;;
                           ret (wp, cc, img)
                       | None => ret (ri_c0 iv, ri_c0 iv, ri_c0 iv)
                       end) ;;
            let '(wp_r, cc_r, img_r) := il_row in
            mfor lane_w (fun k =>
              let '(posk, actk, bok, qhk, qwk) := nth k cols (0, 0, 0, 0, 0) in
              let fk := nth k fvals 0 in
              r_k <- (if tr_packed c then
                        rowk <- ib "arith.addi" bok ch_r ;;
                        ractk <- cmp ULt idx rowk (tr_rows c) ;;
                        gok <- imm "arith.muli" rowk (tr_out_plane c) ;;
                        gik <- ib "arith.addi" gok posk ;;
                        ret (rowk, ractk, gik)
                      else
                        gik <- trc_addimm (nth k gi_bases 0) (dr * tr_out_plane c) ;;
                        ret (row_rect, ract_rect, gik)) ;;
              let '(rowk, ractk, gik) := r_k in
              okk <- bin "arith.andi" i1t actk ractk ;;
              st <- region (
                vk <- (match tr_epi c with
                       | None => ret fk
                       | Some e => tre_output e lits fk rowk posk ch_r gik
                       end) ;;
                addr <- (match tr_interleave c with
                         | None => ret gik
                         | Some il =>
                             imgk <- (if tr_packed c then imm "arith.divui" rowk (tr_oc c) else ret img_r) ;;
                             gen_il_addr_pre c il imgk cc_r wp_r qhk qwk
                         end) ;;
                emit (AsyncPrim (mkp "memref.store" [(vk, f32t); (tr_o c, tr_oty c); (addr, idx)] [] []))) ;;
              emit (AsyncLocalIf (vreg okk) (snd st)))))) bis ;;
      ret Datatypes.tt) ;;
  ret (snd r).

(** Coalesced SMEM-staged epilogue for cropped 2x2 phase-interleave (oct=64, 128x128).
    16 disjoint 512-byte bands [k = 2*j + r]; inside band [k], word offset is
    [wn * 64 + (((g xor j) * 8 + t * 2 + wm) xor (r * 16))] (in [0, 128)). *)
Definition gen_crop_ostage_wr (c : trc) (iv : trinit) (acc : list nat) (buf i : nat) : M async_mlir_stmt :=
  hs <- mmap (fun hh =>
    r <- region (
      lane <- imm "arith.remui" (ri_tid iv) 32 ;; warp <- imm "arith.divui" (ri_tid iv) 32 ;;
      g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
      wm <- imm "arith.remui" warp 2 ;; wn <- imm "arith.divui" warp 2 ;;
      wn64 <- imm "arith.muli" wn 64 ;;
      t2 <- imm "arith.muli" t 2 ;;
      twm <- ib "arith.addi" t2 wm ;;
      ws <- mmap (fun j =>
        gj <- (if Nat.eqb j 0 then ret g else imm "arith.xori" g j) ;;
        gj8 <- imm "arith.muli" gj 8 ;;
        w0_loc <- ib "arith.addi" gj8 twm ;;
        w1_loc <- imm "arith.xori" w0_loc 16 ;;
        w0 <- ib "arith.addi" wn64 w0_loc ;;
        w1 <- ib "arith.addi" wn64 w1_loc ;;
        b0 <- imm "arith.muli" w0 4 ;; b0_64 <- icast b0 i64t ;;
        b1 <- imm "arith.muli" w1 4 ;; b1_64 <- icast b1 i64t ;;
        let a0 := nth ((i * 8 + j) * 4 + 2 * hh) acc 0 in
        let a1 := nth ((i * 8 + j) * 4 + 2 * hh + 1) acc 0 in
        k0 <- op1 "arith.bitcast" i32t [(a0, f32t)] [] ;;
        k1 <- op1 "arith.bitcast" i32t [(a1, f32t)] [] ;;
        ret [(k0, mk_cp_line (vreg b0_64) ((2 * j) * 512) 512 ""%string 4 None []);
             (k1, mk_cp_line (vreg b1_64) ((2 * j + 1) * 512) 512 ""%string 4 None [])]) (seq 0 8) ;;
      ret (concat ws)) ;;
    let '(words, sc) := r in
    match words with
    | w0 :: wtl =>
        tg <- tagq ;;
        ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref buf hh) w0 wtl)))
    | [] => ret sc
    end) [0; 1] ;;
  match hs with [s0; s1] => ret (AsyncSeq s0 s1) | _ => ret AsyncSkip end.

Definition gen_crop_ostage_rd (c : trc) (iv : trinit) (tt : trtile) (il : trc_interleave)
    (crop_h crop_w : nat) (bis : list (nat * nat)) : M async_mlir_stmt :=
  let sb_bytes := trc_sb_bytes c in
  r <- region (
    lits <- (match tr_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
    lane_slot <- imm "arith.divui" (ri_tid iv) 2 ;;
    residue <- imm "arith.remui" (ri_tid iv) 2 ;;
    j_rd <- imm "arith.divui" lane_slot 8 ;;
    lm8 <- imm "arith.remui" lane_slot 8 ;;
    t_rd <- imm "arith.divui" lm8 2 ;;
    r_rd <- imm "arith.remui" lm8 2 ;;
    band0 <- imm "arith.muli" j_rd 2 ;;
    band <- ib "arith.addi" band0 r_rd ;;
    b_band <- imm "arith.muli" band 512 ;;
    t2 <- imm "arith.muli" t_rd 2 ;;
    twm <- ib "arith.addi" t2 residue ;;
    r16 <- imm "arith.muli" r_rd 16 ;;
    row_res <- imm "arith.muli" residue 64 ;;
    mfor 2 (fun half =>
      slot <- trc_addimm lane_slot (64 * half) ;;
      glob <- ib "arith.addi" (rt_g0 tt) slot ;;
      sact <- cmp ULt idx glob (ri_pkslots iv) ;;
      batch <- imm "arith.divui" glob (tr_out_plane c) ;;
      pos <- imm "arith.remui" glob (tr_out_plane c) ;;
      qh <- imm "arith.divui" pos (til_wq il) ;;
      qw <- imm "arith.remui" pos (til_wq il) ;;
      h2 <- imm "arith.muli" qh 2 ;; h <- trc_addimm h2 (til_hp il) ;;
      w2 <- imm "arith.muli" qw 2 ;; w <- ib "arith.addi" w2 residue ;;
      hin <- cmpimm ULt h crop_h ;; win <- cmpimm ULt w crop_w ;;
      in_hw <- bin "arith.andi" i1t hin win ;;
      live <- bin "arith.andi" i1t sact in_hw ;;
      row_batch <- imm "arith.muli" batch 128 ;;
      row_base <- ib "arith.addi" row_batch row_res ;;
      out_batch <- imm "arith.muli" batch 64 ;;
      b_half <- trc_addimm b_band (256 * half) ;;
      _ <- mmap (fun bi =>
        let '(buf, i) := bi in
        mfor 2 (fun hh =>
          mfor 8 (fun loc =>
            lj <- (if Nat.eqb loc 0 then ret j_rd else imm "arith.xori" j_rd loc) ;;
            lj8 <- imm "arith.muli" lj 8 ;;
            w0_loc <- ib "arith.addi" lj8 twm ;;
            w_loc <- ib "arith.xori" w0_loc r16 ;;
            b_loc <- imm "arith.muli" w_loc 4 ;;
            sm_b <- ib "arith.addi" b_half b_loc ;;
            sm_64 <- icast sm_b i64t ;;
            d <- fresh ;; tg <- tagq ;;
            emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref buf hh)
                    (mk_cp_line (vreg sm_64) 0 sb_bytes ""%string 4 None []))) ;;;
            word <- op1 "arith.bitcast" f32t [(d, i32t)] [] ;;
            let ch_loc := 16 * i + 8 * hh + loc in
            row <- trc_addimm row_base ch_loc ;;
            ract <- cmp ULt idx row (tr_rows c) ;;
            ok <- bin "arith.andi" i1t live ract ;;
            st <- region (
              v <- (match tr_epi c with
                    | None => ret word
                    | Some e =>
                        gi0 <- imm "arith.muli" row (tr_out_plane c) ;;
                        gi <- ib "arith.addi" gi0 pos ;;
                        ech <- trc_addimm row_res ch_loc ;;
                        tre_output e lits word row pos ech gi
                    end) ;;
              out_row <- trc_addimm out_batch ch_loc ;;
              oh0 <- imm "arith.muli" out_row crop_h ;; oh <- ib "arith.addi" oh0 h ;;
              ow0 <- imm "arith.muli" oh crop_w ;; out_addr <- ib "arith.addi" ow0 w ;;
              emit (AsyncPrim (mkp "memref.store" [(v, f32t); (tr_o c, tr_oty c); (out_addr, idx)] [] []))) ;;
            emit (AsyncLocalIf (vreg ok) (snd st))))) bis ;;
      ret Datatypes.tt)) ;;
  ret (snd r).

Definition trc_ep_chain (init_s : async_mlir_stmt) (passes : list (async_mlir_stmt * async_mlir_stmt)) : async_mlir_stmt :=
  fold_left (fun prev p => AsyncSeq prev (AsyncSeq sbar (AsyncSeq (fst p) (AsyncSeq sbar (snd p))))) passes init_s.

Definition trc_ep_groups (c : trc) : list (list (nat * nat)) :=
  let arows := trc_arows c in
  if Nat.eqb arows 4 && Nat.leb (trc_sb_bytes c) (trc_sa_bytes c) then
    [[(0, 0); (1, 1)]; [(0, 2); (1, 3)]]
  else
    map (fun i => [(1, i)]) (seq 0 arows).

Definition gen_epilogue_staged (c : trc) (iv : trinit) (tt : trtile) (acc : list nat) : M async_mlir_stmt :=
  let groups := trc_ep_groups c in
  let ep_tid := ri_tid iv in
  if trc_crop_coalesced c then
    match tr_interleave c with
    | Some il =>
        match til_crop il with
        | Some (crop_h, crop_w) =>
            passes <- mmap (fun bis =>
              wrs <- mmap (fun bi => gen_crop_ostage_wr c iv acc (fst bi) (snd bi)) bis ;;
              let wr := fold_right AsyncSeq AsyncSkip wrs in
              rd <- gen_crop_ostage_rd c iv tt il crop_h crop_w bis ;;
              ret (wr, rd)) groups ;;
            ret (trc_ep_chain AsyncSkip passes)
        | None => ep <- region (gen_epilogue c iv tt acc) ;; ret (snd ep)
        end
    | None => ep <- region (gen_epilogue c iv tt acc) ;; ret (snd ep)
    end
  else
    match tr_interleave c with
    | Some il =>
        match til_crop il with
        | Some _ => ep <- region (gen_epilogue c iv tt acc) ;; ret (snd ep)
        | None =>
            passes <- mmap (fun bis =>
              wrs <- mmap (fun bi => gen_ostage_wr_one c ep_tid acc (fst bi) (snd bi)) bis ;;
              let wr := fold_right AsyncSeq AsyncSkip wrs in
              rd <- gen_ostage_rd_group c iv tt ep_tid bis ;;
              ret (wr, rd)) groups ;;
            ret (trc_ep_chain AsyncSkip passes)
        end
    | None =>
        passes <- mmap (fun bis =>
          wrs <- mmap (fun bi => gen_ostage_wr_one c ep_tid acc (fst bi) (snd bi)) bis ;;
          let wr := fold_right AsyncSeq AsyncSkip wrs in
          rd <- gen_ostage_rd_group c iv tt ep_tid bis ;;
          ret (wr, rd)) groups ;;
        ret (trc_ep_chain AsyncSkip passes)
    end.

Definition gen_ring (c : trc) (iv : trinit) (tt : trtile) (tile : nat) (vec : bool) : M ring_tile :=
  let kiters := trc_kiters c in
  let cpk := trc_cpk c in
  let tile_ok_m := if tr_packed c then cmp ULt idx (rt_g0 tt) (ri_pkslots iv)
                   else cmp ULt idx (rt_tbo tt) (tr_rows c) in
  let k0_m := if vec then kidx 0
              else (c1 <- kidx 1 ;; ok_t <- tile_ok_m ;; sel idx ok_t (ri_c0 iv) c1) in
  let k1_m := if vec then kidx 1
              else (c1 <- kidx 1 ;; ok_t <- tile_ok_m ;; sel idx ok_t c1 (ri_c0 iv)) in
  p0 <- gen_group c iv tt vec k0_m (kconst i32t 0) (kconst i32t 0) 0 ;;
  p1 <- (if Nat.ltb 1 kiters then
           gen_group c iv tt vec k1_m (kconst i32t (Z.of_nat (1 / cpk))) (kconst i32t (Z.of_nat (1 mod cpk))) 1
         else
           g_dead <- gen_group c iv tt vec k0_m (kconst i32t 0) (kconst i32t 0) 1 ;;
           ret (AsyncBranchIf (vreg (ri_fls iv)) g_dead (Some (trc_zero_group (ri_wzero iv) 1)))) ;;
  r0 <- region (gen_frags c iv 0 0) ;;
  let '(f0, r0s) := r0 in
  let a0 := repeat (ri_fz iv) (trc_nacc c) in
  s <- gen_seg c iv tt vec a0 f0 ;;
  let '(seg, accs) := s in
  eps <- gen_epilogue_staged c iv tt accs ;;
  ret (mk_rtile [p0; p1] r0s [seg] AsyncSkip eps).

Definition gen_tloop (c : trc) (iv : trinit) (vec : bool) : M tloop :=
  tile <- fresh ;;
  pre <- region (gen_tile_pre c iv tile) ;;
  let '(tl, pres) := pre in
  rr <- gen_ring c iv tl tile vec ;;
  ret (mk_tloop (vreg tile) (vreg (ri_bid iv)) (vreg (ri_tiles iv)) (vreg (ri_cgrid iv))
         (mk_vtile pres None rr None)).

Definition gen_kernel (c : trc) : M vkernel :=
  ini <- region (gen_init c) ;;
  let '(iv, inis) := ini in
  lv <- gen_tloop c iv true ;;
  ls <- gen_tloop c iv false ;;
  ret (mk_vkernel inis (vreg (ri_xal iv)) lv ls).

Definition trc_kernel (c : trc) : vkernel := fst (gen_kernel c (mk_gst (tr_first c) [])).

(** ** The checks and one-role soundness theorem *)
Definition trc_rs : ring_spec :=
  mk_ring_spec [0] trc_ns (fun b => if Nat.eqb b 2 then 1 else trc_ns) (fun b => b * trc_ns)
    1 false (fun _ => false) (fun _ => 1).

Definition trc_threads : role_id -> nat := fun _ => trc_nt.

Definition trc_plan (c : trc) : smem_plan :=
  mk_smem_plan
    [mk_smem_region 0 0 (trc_sa_bytes c);
     mk_smem_region 1 (trc_ns * trc_sa_bytes c) (trc_sb_bytes c)]
    (trc_ns * (trc_sa_bytes c + trc_sb_bytes c))
    (trc_ns * (trc_sa_bytes c + trc_sb_bytes c) + 1056).

Definition trc_sig (c : trc) : list (string * string) :=
  [(vreg (tr_x c), tr_xtext c); (vreg (tr_w c), tr_wtext c); (vreg (tr_o c), tr_otext c);
   (vreg (tr_rows c), "index");
   (vreg (tr_px c), "index"); (vreg (tr_pw c), "index"); (vreg (tr_po c), "index")]%string ++
  match tr_epi c with
  | Some e => map (fun v => (vreg (fst v), snd (snd v)))
      (filter (fun v => negb (existsb (Nat.eqb (fst v)) [tr_x c; tr_w c; tr_o c])) (tre_views e))
  | None => []
  end.

Definition trc_uc (k : vkernel) : list string := stmt_branch_conds (vk_prog trc_ns k).

Definition trc_gate (c : trc) (k : vkernel) : bool :=
  vk_gate trc_ns trc_nt trc_rs (trc_uc k) (trc_sig c) (trc_plan c) k.

Theorem trc_gate_one_role : forall c k, trc_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * trc_ns)) trc_nt) (solo (vk_trace trc_ns trc_nt bo tc k)) /\
    thread_settled (vk_trace trc_ns trc_nt bo tc k).
Proof.
  intros c k H.
  apply (vk_gate_one_role trc_ns trc_nt trc_rs (trc_uc k) (trc_sig c) (trc_plan c) k); [unfold trc_ns; lia | exact H].
Qed.

(** ** The printed body *)
Definition trc_print_body (c : trc) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : vkernel) : string :=
  ext_preamble trc_rs trc_threads (trc_plan c) ind (ext_validator_prog (vk_prog trc_ns k)) (vk_init k) ++
  print_vk (ext_kernel_hook_elem rp rt trc_rs) trc_ns ind k.
