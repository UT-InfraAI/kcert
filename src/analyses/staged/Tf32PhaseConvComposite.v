(** * Phase-decomposed TF32 transposed-convolution composite term (#1697, #1706 Wave 2 Slice 3)

    [tqc_kernel cfg] builds the phase-decomposed TF32 transposed-convolution kernel of:
    - emit/Tf32PhaseConvFreePrinter.v (guard-free, [qc_guard = false], [qc_epi = None]),
    - emit/Tf32PhaseConvPrinter.v (guarded with per-fragment magnitude fold + [vvote] + exact
      fallback, [qc_guard = true], [qc_epi = None]),
    - emit/Tf32PhaseEpilogueFreePrinter.v (guard-free + general scalar epilogue,
      [qc_guard = false], [qc_epi = Some e]), and
    - emit/Tf32PhaseEpiloguePrinter.v (guarded + general scalar epilogue on both fast path and
      exact fallback, [qc_guard = true], [qc_epi = Some e])
    as a multi-ring [vkernel_m] (AsyncVxKernel.v, [ns = 3], [nt = 128]).

    Key structural design:
    - Each persistent tile runs all active width phases ([tqc_tap_count > 0], skipping 0-tap
      phases at Coq compile time) sequentially as ring tiles inside one tile iteration,
      followed by a combined coalesced SMEM-staged epilogue reusing the ring slots ([ep_okb])
      so output columns [ow = qw0 * SW + cc] are stored contiguously with zero extra SMEM.
    - Overlapped [RSeg1Pre] K-loop ([cp.async.wait.group 1]).
    - Bank-conflict-free strip-major B staging ([bj = tid / 8], 1 term decode per thread per
      chunk) with compile-time constant phase-divisor select chains (zero 64-bit [divui] calls).
    - Guarded mode folds fragment magnitudes across all active width phases into one [vvote]
      ([TVoteEp]) branching between the coalesced SMEM-staged epilogue and exact fallback.
    - Proved one-role bridge-safe and settled via [tqc_gate_one_role] ([vkm_gate_one_role]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncGenMonad
  Tf32RowConvComposite Tf32ConvComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Configuration *)
Record tqc : Type := mk_tqc {
  qc_x : nat; qc_w : nat; qc_o : nat; qc_rows : nat;
  qc_xty : normalized_type; qc_wty : normalized_type; qc_oty : normalized_type;
  qc_xtext : string; qc_wtext : string; qc_otext : string;
  qc_px : nat; qc_pw : nat; qc_po : nat;       (* aligned base addresses (index), from prelude *)
  qc_first : nat;
  qc_oc : nat; qc_ic : nat;
  qc_depth : nat; qc_height : nat; qc_width : nat;
  qc_kd : nat; qc_kh : nat; qc_kw : nat;
  qc_sd : nat; qc_sh : nat; qc_sw : nat;       (* transposed strides / phase counts *)
  qc_dd : nat; qc_dh : nat; qc_dw : nat;       (* dilations *)
  qc_pd : nat; qc_ph : nat; qc_pw_pad : nat;   (* gather-form low pads *)
  qc_out_d : nat; qc_out_h : nat; qc_out_w : nat;
  qc_mblock : nat; qc_slots : nat; qc_cols : nat; qc_trows : nat;
  qc_grid : nat;
  qc_guard : bool;
  qc_epi : option trc_epilogue }.

Definition tqc_nt : nat := 128.
Definition tqc_ns : nat := 3.

Definition tqc_taps (c : tqc) : nat := qc_kd c * qc_kh c * qc_kw c.
Definition tqc_plane (c : tqc) : nat := qc_depth c * qc_height c * qc_width c.
Definition tqc_hw (c : tqc) : nat := qc_height c * qc_width c.
Definition tqc_out_hw (c : tqc) : nat := qc_out_h c * qc_out_w c.
Definition tqc_out_plane (c : tqc) : nat := qc_out_d c * tqc_out_hw c.
Definition tqc_dims (c : tqc) : nat :=
  if Nat.ltb 1 (qc_out_d c) || Nat.ltb 1 (qc_depth c) || Nat.ltb 1 (qc_kd c) || Nat.ltb 1 (qc_sd c) then 3
  else if Nat.ltb 1 (qc_out_h c) || Nat.ltb 1 (qc_height c) || Nat.ltb 1 (qc_kh c) || Nat.ltb 1 (qc_sh c) then 2
  else 1.

Definition tqc_sb (c : tqc) : nat := qc_slots c / qc_sw c.
Definition tqc_wns (c : tqc) : nat := tqc_sb c / 4.
Definition tqc_nts (c : tqc) : nat := tqc_wns c / 8.
Definition tqc_mt (c : tqc) : nat := qc_mblock c / 16.
Definition tqc_arows (c : tqc) : nat := qc_mblock c / 8.
Definition tqc_bpasses (c : tqc) : nat := tqc_sb c / 8.
Definition tqc_bs (c : tqc) : nat := tqc_sb c + 8.
Definition tqc_sa_bytes (c : tqc) : nat := qc_mblock c * 64.
Definition tqc_sb_bytes (c : tqc) : nat := 16 * tqc_bs c * 4.
Definition tqc_nacc (c : tqc) : nat := tqc_mt c * tqc_nts c * 4.
Definition tqc_nfa (c : tqc) : nat := tqc_mt c * 4.
Definition tqc_nfb (c : tqc) : nat := tqc_nts c * 2.

Definition tqc_qd (c : tqc) : nat := (qc_out_d c + qc_sd c - 1) / qc_sd c.
Definition tqc_qh (c : tqc) : nat := (qc_out_h c + qc_sh c - 1) / qc_sh c.
Definition tqc_qw (c : tqc) : nat := (qc_out_w c + qc_sw c - 1) / qc_sw c.
Definition tqc_dh_phases (c : tqc) : nat := qc_sd c * qc_sh c.
Definition tqc_col_tiles (c : tqc) : nat := (tqc_qw c + qc_cols c - 1) / qc_cols c.
Definition tqc_row_tiles (c : tqc) : nat := (tqc_qh c + qc_trows c - 1) / qc_trows c.
Definition tqc_pt (c : tqc) : nat := tqc_qd c * tqc_row_tiles c * tqc_col_tiles c * tqc_dh_phases c.

Definition tqc_run_cols (c : tqc) : nat := qc_cols c * qc_sw c.
Definition tqc_store_cols (c : tqc) : nat := qc_trows c * tqc_run_cols c.
Definition tqc_store_passes (c : tqc) : nat := (tqc_store_cols c + tqc_nt - 1) / tqc_nt.

(** Print-time phase helpers per axis. *)
Definition tqc_tap_phaseb (pad step dil r k : nat) : bool :=
  Nat.eqb ((r + k * dil) mod step) (pad mod step).
Definition tqc_tap_step (step dil : nat) : nat := step / Nat.gcd step dil.
Definition tqc_tap_count (pad step dil kern r : nat) : nat :=
  List.length (filter (tqc_tap_phaseb pad step dil r) (seq 0 kern)).
Definition tqc_first_tap (pad step dil kern r : nat) : nat :=
  match filter (tqc_tap_phaseb pad step dil r) (seq 0 kern) with k :: _ => k | [] => 0 end.
(** Non-negative shift [off_a = ceil(pad / step)] so [r + k * dil + off_a * step - pad >= 0]. *)
Definition tqc_pad_shift (pad step : nat) : nat := (pad + step - 1) / step.

Definition tqc_w_count (c : tqc) (rw : nat) : nat :=
  tqc_tap_count (qc_pw_pad c) (qc_sw c) (qc_dw c) (qc_kw c) rw.
Definition tqc_w_first (c : tqc) (rw : nat) : nat :=
  tqc_first_tap (qc_pw_pad c) (qc_sw c) (qc_dw c) (qc_kw c) rw.

Definition tqc_active_rws_raw (c : tqc) : list nat :=
  filter (fun rw => Nat.ltb 0 (tqc_w_count c rw)) (seq 0 (qc_sw c)).
Definition tqc_active_rws (c : tqc) : list nat :=
  match tqc_active_rws_raw c with [] => [0] | l => l end.

Fixpoint tqc_index_of (x : nat) (l : list nat) : option nat :=
  match l with
  | [] => None
  | y :: r => if Nat.eqb x y then Some 0 else option_map S (tqc_index_of x r)
  end.

Definition tqc_rw_is_active (c : tqc) (rw : nat) : bool :=
  Nat.ltb 0 (tqc_w_count c rw).

Definition tqc_rw_act_idx (c : tqc) (rw : nat) : nat :=
  match tqc_index_of rw (tqc_active_rws c) with Some k => k | None => 0 end.

Fixpoint tqc_dedup_pos (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: r =>
      let dr := tqc_dedup_pos r in
      if Nat.eqb x 0 || existsb (Nat.eqb x) dr then dr else x :: dr
  end.

Definition tqc_znd_choices (c : tqc) : list nat :=
  if Nat.leb 3 (tqc_dims c) then
    tqc_dedup_pos (map (tqc_tap_count (qc_pd c) (qc_sd c) (qc_dd c) (qc_kd c)) (seq 0 (qc_sd c)))
  else [1].

Definition tqc_znh_choices (c : tqc) : list nat :=
  if Nat.leb 2 (tqc_dims c) then
    tqc_dedup_pos (map (tqc_tap_count (qc_ph c) (qc_sh c) (qc_dh c) (qc_kh c)) (seq 0 (qc_sh c)))
  else [1].

Definition tqc_nhw_choices (c : tqc) (znw : nat) : list nat :=
  tqc_dedup_pos (map (fun h => h * znw) (tqc_znh_choices c)).

Definition tqc_np_choices (c : tqc) (znw : nat) : list nat :=
  tqc_dedup_pos (flat_map (fun d => map (fun hw => d * hw) (tqc_nhw_choices c znw)) (tqc_znd_choices c)).

(** Select chain over [r in 0 .. step - 1] yielding print-time constant [f r]. *)
Definition tqc_select_const (step : nat) (f : nat -> nat) (r : nat) : M nat :=
  v0 <- kidx (f 0) ;;
  let fix go (i cur : nat) : M nat :=
    match i with
    | 0 => ret cur
    | S p =>
        prev <- go p cur ;;
        let rr := i in
        eq <- cmpimm Eq r rr ;;
        kv <- kidx (f rr) ;;
        sel idx eq kv prev
    end in
  go (step - 1) v0.

Definition tqc_select_bool (step : nat) (f : nat -> bool) (tru fls r : nat) : M nat :=
  let v0 := if f 0 then tru else fls in
  let fix go (i cur : nat) : M nat :=
    match i with
    | 0 => ret cur
    | S p =>
        prev <- go p cur ;;
        let rr := i in
        eq <- cmpimm Eq r rr ;;
        let kv := if f rr then tru else fls in
        sel i1t eq kv prev
    end in
  go (step - 1) v0.

(** Constant-divisor 32-bit [divui]/[remui] over a small compile-time set of positive divisors [cs],
    avoiding runtime 64-bit [CALL]/[MUFU] division in the K-loop. *)
Definition tqc_divrem32_const (c0_32 e32 d : nat) : M (nat * nat) :=
  if Nat.leb d 1 then ret (e32, c0_32)
  else
    kd <- kconst i32t (Z.of_nat d) ;;
    q <- bin "arith.divui" i32t e32 kd ;;
    r <- bin "arith.remui" i32t e32 kd ;;
    ret (q, r).

Fixpoint tqc_mfold {A S : Type} (f : S -> A -> M S) (s : S) (xs : list A) : M S :=
  match xs with
  | [] => ret s
  | x :: r => s' <- f s x ;; tqc_mfold f s' r
  end.

Definition tqc_divrem32_choices (c0_32 c1_32 e32 d32 : nat) (cs : list nat) : M (nat * nat) :=
  match cs with
  | [d0] => tqc_divrem32_const c0_32 e32 d0
  | d0 :: rest =>
      if Nat.leb (List.length rest) 7 then
        qr0 <- tqc_divrem32_const c0_32 e32 d0 ;;
        tqc_mfold (fun acc d =>
          qr <- tqc_divrem32_const c0_32 e32 d ;;
          kd <- kconst i32t (Z.of_nat d) ;;
          eq <- cmp Eq i32t d32 kd ;;
          qn <- sel i32t eq (fst qr) (fst acc) ;;
          rn <- sel i32t eq (snd qr) (snd acc) ;;
          ret (qn, rn)) qr0 rest
      else
        pos <- cmp UGt i32t d32 c0_32 ;;
        ds <- sel i32t pos d32 c1_32 ;;
        q32 <- bin "arith.divui" i32t e32 ds ;;
        r32 <- bin "arith.remui" i32t e32 ds ;;
        ret (q32, r32)
  | [] => ret (c0_32, c0_32)
  end.

(** ** Values computed once per CTA *)
Record qinit : Type := mk_qinit {
  qi_c0 : nat; qi_c1 : nat; qi_tid : nat; qi_bid : nat;
  qi_lane : nat; qi_warp : nat; qi_g : nat; qi_t : nat;
  qi_tru : nat; qi_fls : nat;
  qi_fz : nat;
  qi_whalf : nat; qi_wkeep : nat; qi_wzero : nat;
  qi_wone : nat; qi_wsub2 : nat; qi_wbig2 : nat; qi_wlim2 : nat;
  qi_wmag : nat; qi_winf : nat; qi_wnan : nat;
  qi_cp4 : nat;
  qi_wg : nat;
  qi_cgrid : nat; qi_tiles : nat;
  (* A copy role: ajj = tid mod 16, am0 = tid / 16, swizzled byte offset in [0, 512) *)
  qi_ajj : nat; qi_amt : nat; qi_axzd : nat;
  (* B copy role (strip-major): bj = tid / 8 (0..15), bo = tid mod 8 (0..7), byte offset tid*4 in [0, 512) *)
  qi_bj : nat; qi_bo : nat; qi_bdoff : nat;
  (* ldmatrix A offsets for ks = 0, 1 *)
  qi_ab : list nat;
  (* strip-major B SMEM read base byte offset: warp * nts * 512 + (t * 8 + g) * 4 *)
  qi_b_rd_base : nat;
  (* direct-fallback per-lane base slot: warp * wns + 2 * t *)
  qi_wn2t : nat }.

Definition gen_qinit (c : tqc) : M qinit :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  tru <- cmp Eq idx c0 c0 ;; fls <- cmp Ne idx c0 c0 ;;
  fz <- kf32z ;;
  whalf <- kconst i32t 4096 ;; wkeep <- kconst i32t (-8192) ;; wzero <- kconst i32t 0 ;;
  wone <- kconst i32t 1 ;; wsub2 <- kconst i32t 16777215 ;; wbig2 <- kconst i32t (-2) ;;
  wlim2 <- kconst i32t (-1224736768) ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; wnan <- kconst i32t 2143289344 ;;
  cp4 <- kconst i32t 4 ;;
  cgrid <- kidx (qc_grid c) ;;
  (* tile count = ceil(rows / OC) * pt (all active rw phases run in one tile!) *)
  rows1 <- imm "arith.addi" (qc_rows c) (qc_oc c - 1) ;;
  batches <- imm "arith.divui" rows1 (qc_oc c) ;;
  tiles <- imm "arith.muli" batches (tqc_pt c) ;;
  (* A copy role: ajj = tid mod 16, am0 = tid / 16, swizzled byte offset in [0, 512) *)
  ajj <- imm "arith.remui" tid 16 ;; am0 <- imm "arith.divui" tid 16 ;;
  amt <- imm "arith.muli" am0 (tqc_taps c) ;;
  azq <- imm "arith.divui" ajj 4 ;; azr <- imm "arith.remui" ajj 4 ;;
  azu <- tg_swz am0 azq ;; azm <- imm "arith.muli" azu 4 ;;
  azdw <- ib "arith.addi" azm azr ;; azdb <- imm "arith.muli" azdw 4 ;;
  axzd <- icast azdb i64t ;;
  (* B copy role (strip-major): bj = tid / 8, bo = tid mod 8, byte offset tid * 4 inside each 512B strip *)
  bj <- imm "arith.divui" tid 8 ;; bo <- imm "arith.remui" tid 8 ;;
  tid4 <- imm "arith.muli" tid 4 ;; bdoff <- icast tid4 i64t ;;
  (* ldmatrix A offsets for ks = 0, 1 (all 4 warps share rows 0..MB-1, wmr = 0) *)
  l7 <- imm "arith.remui" lane 8 ;; l8 <- imm "arith.divui" lane 8 ;;
  l8b <- imm "arith.remui" l8 2 ;; l8c <- imm "arith.muli" l8b 8 ;;
  lc <- imm "arith.divui" lane 16 ;;
  ar <- ib "arith.addi" l7 l8c ;;
  ab <- mmap (fun ks =>
    ac <- tg_addimm lc (2 * ks) ;; au <- tg_swz ar ac ;;
    abi <- imm "arith.muli" au 16 ;; icast abi i64t) [0; 1] ;;
  (* B SMEM strip-major read base byte offset: warp * (nts * 512) + (t * 8 + g) * 4 *)
  w_strip <- imm "arith.muli" warp (tqc_nts c * 512) ;;
  t8 <- imm "arith.muli" t 8 ;; t8g <- ib "arith.addi" t8 g ;; t8g4 <- imm "arith.muli" t8g 4 ;;
  b_rd_idx <- ib "arith.addi" w_strip t8g4 ;;
  b_rd_base <- icast b_rd_idx i64t ;;
  wnb <- imm "arith.muli" warp (tqc_wns c) ;;
  t2 <- imm "arith.muli" t 2 ;; wn2t <- ib "arith.addi" wnb t2 ;;
  (* one-time weight guard scan when guarded (matches legacy [tq_weight_guard]; avoids A guard in K-loop) *)
  wg <- (if qc_guard c then
           wi <- fresh ;; wacc <- fresh ;; wout <- fresh ;;
           w_end <- kidx (qc_oc c * qc_ic c * tqc_taps c) ;;
           w_st <- kidx tqc_nt ;;
           wb <- region (
             wf <- op1 "memref.load" f32t [(qc_w c, qc_wty c); (wi, idx)] [] ;;
             wbits <- op1 "arith.bitcast" i32t [(wf, f32t)] [] ;;
             wcls <- tg_guard_cls wone wsub2 wbig2 wbits ;;
             bin "arith.maxui" i32t wacc wcls) ;;
           emit (AsyncFor (vreg wi) (vreg tid) (vreg w_end) (vreg w_st)
                   [LaAcc wacc wzero (fst wb) wout i32t] (snd wb)) ;;;
           ret wout
         else ret wzero) ;;
  (* one-time zero stores into stage [ns - 1] = 2 of both rings ([init_okb 3]) *)
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 (tqc_ns - 1)) 4) ;;;
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 (tqc_ns - 1)) 4) ;;;
  ret (mk_qinit c0 c1 tid bid lane warp g t tru fls fz
         whalf wkeep wzero wone wsub2 wbig2 wlim2 wmag winf wnan cp4 wg
         cgrid tiles ajj amt axzd bj bo bdoff ab b_rd_base wn2t).

(** ** Per-tile shared state (across all width phases [rw]) *)
Record qtile_base : Type := mk_qtile_base {
  qb_tb : nat; qb_tbo : nat; qb_sxb : nat;
  qb_qd : nat; qb_qh0 : nat; qb_qw0 : nat;
  qb_rd : nat; qb_rh : nat;
  qb_od : nat; qb_odin : nat; qb_t0hi : nat;
  qb_zkd : nat; qb_znd : nat;
  qb_zkh : nat; qb_znh : nat;
  qb_zno : nat }.

Definition gen_qtile_base (c : tqc) (iv : qinit) (tile : nat) : M qtile_base :=
  tb <- imm "arith.divui" tile (tqc_pt c) ;; tw <- imm "arith.remui" tile (tqc_pt c) ;;
  phd <- (if Nat.eqb (tqc_dh_phases c) 1 then ret (qi_c0 iv) else imm "arith.remui" tw (tqc_dh_phases c)) ;;
  tsp <- (if Nat.eqb (tqc_dh_phases c) 1 then ret tw else imm "arith.divui" tw (tqc_dh_phases c)) ;;
  tcs <- imm "arith.remui" tsp (tqc_col_tiles c) ;; tq1 <- imm "arith.divui" tsp (tqc_col_tiles c) ;;
  trg <- imm "arith.remui" tq1 (tqc_row_tiles c) ;; qd <- imm "arith.divui" tq1 (tqc_row_tiles c) ;;
  rh <- (if Nat.eqb (qc_sh c) 1 then ret (qi_c0 iv) else imm "arith.remui" phd (qc_sh c)) ;;
  rd <- (if Nat.eqb (qc_sh c) 1 then ret phd else imm "arith.divui" phd (qc_sh c)) ;;
  od0 <- tg_mulimm qd (qc_sd c) ;; od <- ib "arith.addi" od0 rd ;;
  odin <- cmpimm ULt od (qc_out_d c) ;;
  qh0 <- tg_mulimm trg (qc_trows c) ;; qw0 <- tg_mulimm tcs (qc_cols c) ;;
  t0h0 <- tg_mulimm qh0 (qc_sh c) ;; t0h <- ib "arith.addi" t0h0 rh ;;
  t0hi <- cmpimm ULt t0h (qc_out_h c) ;;
  let dims := tqc_dims c in
  dinfo <- (if Nat.leb 3 dims then
              zkd <- tqc_select_const (qc_sd c) (tqc_first_tap (qc_pd c) (qc_sd c) (qc_dd c) (qc_kd c)) rd ;;
              znd <- tqc_select_const (qc_sd c) (tqc_tap_count (qc_pd c) (qc_sd c) (qc_dd c) (qc_kd c)) rd ;;
              ret (zkd, znd)
            else ret (qi_c0 iv, qi_c1 iv)) ;;
  let '(zkd, znd) := dinfo in
  hinfo <- (if Nat.leb 2 dims then
              zkh <- tqc_select_const (qc_sh c) (tqc_first_tap (qc_ph c) (qc_sh c) (qc_dh c) (qc_kh c)) rh ;;
              znh <- tqc_select_const (qc_sh c) (tqc_tap_count (qc_ph c) (qc_sh c) (qc_dh c) (qc_kh c)) rh ;;
              ret (zkh, znh)
            else ret (qi_c0 iv, qi_c1 iv)) ;;
  let '(zkh, znh) := hinfo in
  zno <- (if Nat.leb 3 dims then ib "arith.muli" znd znh else ret znh) ;;
  tbo <- imm "arith.muli" tb (qc_oc c) ;;
  sxb <- imm "arith.muli" tb (qc_ic c * tqc_plane c) ;;
  ret (mk_qtile_base tb tbo sxb qd qh0 qw0 rd rh od odin t0hi zkd znd zkh znh zno).

(** ** Per-active-[rw] sub-block state *)
Record qsub : Type := mk_qsub {
  qs_rw : nat; qs_zkw : nat; qs_znw : nat;
  qs_nhw : nat; qs_np : nat; qs_nhw32 : nat; qs_np32 : nat;
  qs_nt : nat; qs_chunks : nat;
  qs_col_in : list nat }.

Definition gen_qsub_pre (c : tqc) (iv : qinit) (qb : qtile_base) (rw : nat) : M qsub :=
  let znw := tqc_w_count c rw in
  let zkw := tqc_w_first c rw in
  nhw <- (if Nat.leb 2 (tqc_dims c) then tg_mulimm (qb_znh qb) znw else kidx znw) ;;
  np <- tg_mulimm (qb_zno qb) znw ;;
  nhw32 <- op1 "arith.index_castui" i32t [(nhw, idx)] [] ;;
  np32 <- op1 "arith.index_castui" i32t [(np, idx)] [] ;;
  nt <- imm "arith.muli" np (qc_ic c) ;;
  nt15 <- imm "arith.addi" nt 15 ;;
  chunks0 <- imm "arith.divui" nt15 16 ;;
  t0w0 <- tg_mulimm (qb_qw0 qb) (qc_sw c) ;;
  t0w <- tg_addimm t0w0 rw ;;
  t0wi <- cmpimm ULt t0w (qc_out_w c) ;;
  tl1 <- bin "arith.andi" i1t (qb_odin qb) (qb_t0hi qb) ;;
  tlive <- bin "arith.andi" i1t tl1 t0wi ;;
  chunks <- sel idx tlive chunks0 (qi_c0 iv) ;;
  col_in <- (if Nat.eqb (qc_trows c) 1 then
               sqw0 <- ib "arith.addi" (qb_qw0 qb) (qi_bo iv) ;;
               mmap (fun u =>
                 sqw <- tg_addimm sqw0 (8 * u) ;;
                 sow0 <- tg_mulimm sqw (qc_sw c) ;;
                 sow <- tg_addimm sow0 rw ;;
                 cmpimm ULt sow (qc_out_w c)) (seq 0 (tqc_bpasses c))
             else
               mmap (fun u =>
                 col <- tg_addimm (qi_bo iv) (8 * u) ;;
                 si <- imm "arith.divui" col (qc_cols c) ;;
                 sj <- imm "arith.remui" col (qc_cols c) ;;
                 sir <- cmpimm ULt si (qc_trows c) ;;
                 sqh <- ib "arith.addi" (qb_qh0 qb) si ;;
                 sqw <- ib "arith.addi" (qb_qw0 qb) sj ;;
                 soh0 <- tg_mulimm sqh (qc_sh c) ;; soh <- ib "arith.addi" soh0 (qb_rh qb) ;;
                 sow0 <- tg_mulimm sqw (qc_sw c) ;; sow <- tg_addimm sow0 rw ;;
                 shin <- cmpimm ULt soh (qc_out_h c) ;; swin <- cmpimm ULt sow (qc_out_w c) ;;
                 sa1 <- bin "arith.andi" i1t sir shin ;;
                 bin "arith.andi" i1t sa1 swin) (seq 0 (tqc_bpasses c))) ;;
  ret (mk_qsub rw zkw znw nhw np nhw32 np32 nt chunks col_in).

(** ** Register phase-term decoder (static [rw], constant [znw] and 32-bit constant-divisor select chains) *)
Definition gen_decode_term (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (e : nat)
    : M (nat * nat * nat * nat * nat) :=
  let dims := tqc_dims c in
  let znw := qs_znw qs in
  e32 <- op1 "arith.index_castui" i32t [(e, idx)] [] ;;
  ic_rm <- tqc_divrem32_choices (qi_wzero iv) (qi_wone iv) e32 (qs_np32 qs) (tqc_np_choices c znw) ;;
  let '(ic32, rm32) := ic_rm in
  ic <- op1 "arith.index_castui" idx [(ic32, i32t)] [] ;;
  jdhw <- (match dims with
           | 1 =>
               jw <- op1 "arith.index_castui" idx [(rm32, i32t)] [] ;;
               ret (qi_c0 iv, qi_c0 iv, jw)
           | 2 =>
               jh_jw <- tqc_divrem32_const (qi_wzero iv) rm32 znw ;;
               jh <- op1 "arith.index_castui" idx [(fst jh_jw, i32t)] [] ;;
               jw <- op1 "arith.index_castui" idx [(snd jh_jw, i32t)] [] ;;
               ret (qi_c0 iv, jh, jw)
           | _ =>
               jd_r2 <- tqc_divrem32_choices (qi_wzero iv) (qi_wone iv) rm32 (qs_nhw32 qs) (tqc_nhw_choices c znw) ;;
               jh_jw <- tqc_divrem32_const (qi_wzero iv) (snd jd_r2) znw ;;
               jd <- op1 "arith.index_castui" idx [(fst jd_r2, i32t)] [] ;;
               jh <- op1 "arith.index_castui" idx [(fst jh_jw, i32t)] [] ;;
               jw <- op1 "arith.index_castui" idx [(snd jh_jw, i32t)] [] ;;
               ret (jd, jh, jw)
           end) ;;
  let '(jd, jh, jw) := jdhw in
  kd <- (if Nat.leb 3 dims then
           u <- tg_mulimm jd (tqc_tap_step (qc_sd c) (qc_dd c)) ;; ib "arith.addi" (qb_zkd qb) u
         else ret (qi_c0 iv)) ;;
  kh <- (if Nat.leb 2 dims then
           u <- tg_mulimm jh (tqc_tap_step (qc_sh c) (qc_dh c)) ;; ib "arith.addi" (qb_zkh qb) u
         else ret (qi_c0 iv)) ;;
  uw <- tg_mulimm jw (tqc_tap_step (qc_sw c) (qc_dw c)) ;;
  kw <- tg_addimm uw (qs_zkw qs) ;;
  tap <- (match dims with
          | 1 => ret kw
          | 2 => t1 <- tg_mulimm kh (qc_kw c) ;; ib "arith.addi" t1 kw
          | _ =>
              t0 <- tg_mulimm kd (qc_kh c * qc_kw c) ;;
              t1 <- tg_mulimm kh (qc_kw c) ;;
              t2 <- ib "arith.addi" t0 t1 ;; ib "arith.addi" t2 kw
          end) ;;
  ret (ic, kd, kh, kw, tap).

(** Shifted non-negative coordinate offset [c_shifted = (r + k*dil + shift*step - pad) / step],
    using 32-bit [divui] so non-power-of-two strides never emit 64-bit [CALL]s. *)
Definition gen_axis_shifted (r k dil pad step : nat) : M nat :=
  let sh := tqc_pad_shift pad step in
  let addk := sh * step - pad in
  kd <- tg_mulimm k dil ;;
  v0 <- ib "arith.addi" r kd ;;
  v1 <- tg_addimm v0 addk ;;
  if Nat.eqb step 1 then ret v1
  else
    v32 <- op1 "arith.index_castui" i32t [(v1, idx)] [] ;;
    ks <- kconst i32t (Z.of_nat step) ;;
    q32 <- bin "arith.divui" i32t v32 ks ;;
    op1 "arith.index_castui" idx [(q32, i32t)] [].

Definition gen_axis_shifted_c (r_const k dil pad step : nat) : M nat :=
  let sh := tqc_pad_shift pad step in
  let addk := r_const + sh * step - pad in
  kd <- tg_mulimm k dil ;;
  v1 <- tg_addimm kd addk ;;
  if Nat.eqb step 1 then ret v1
  else
    v32 <- op1 "arith.index_castui" i32t [(v1, idx)] [] ;;
    ks <- kconst i32t (Z.of_nat step) ;;
    q32 <- bin "arith.divui" i32t v32 ks ;;
    op1 "arith.index_castui" idx [(q32, i32t)] [].

(** ** Asynchronous copies of one chunk [ch] into stage [st] *)
Definition tqc_commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.
Definition tqc_zero_group (wzero st : nat) : async_mlir_stmt :=
  AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    (AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 st) 4) tqc_commit).

Definition gen_qcopy_a (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (kb st : nat) : M async_mlir_stmt :=
  r <- region (
    ae <- ib "arith.addi" kb (qi_ajj iv) ;;
    ain <- cmp ULt idx ae (qs_nt qs) ;;
    aec <- sel idx ain ae (qi_c0 iv) ;;
    dec <- gen_decode_term c iv qb qs aec ;;
    let '(ic, _, _, _, tap) := dec in
    w0 <- imm "arith.muli" ic (qc_oc c * tqc_taps c) ;;
    ct1 <- kidx (tqc_taps c - 1) ;;
    w1 <- ib "arith.subi" ct1 tap ;;
    wo <- ib "arith.addi" w0 w1 ;;
    aw1 <- ib "arith.addi" wo (qi_amt iv) ;;
    sz <- sel i32t ain (qi_cp4 iv) (qi_wzero iv) ;;
    la <- mmap (fun i =>
      g <- tg_addimm aw1 (8 * i * tqc_taps c) ;;
      sx <- sel idx ain g (qi_c0 iv) ;;
      p <- tg_gptr (qc_w c) (qc_wty c) (qc_wtext c) sx ;;
      ret (mk_cp_line (vreg (qi_axzd iv)) (512 * i) 512 (vreg p) 4 (Some (vreg sz)) [])) (seq 0 (tqc_arows c)) ;;
    ta <- tagq ;;
    emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN ta (mk_smem_slot_ref 0 st) la "ca"%string))) ;;
  ret (snd r).

(** Strip-major B copy: each thread decodes ONLY 1 term [be = kb + bj] per chunk, then copies
    [SB / 8] columns [col = bo + 8*u] into pairwise-disjoint 512-byte strips [u * 512, u * 512 + 512). *)
Definition gen_qcopy_b (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (kb st : nat) : M async_mlir_stmt :=
  let dims := tqc_dims c in
  let sh_d := tqc_pad_shift (qc_pd c) (qc_sd c) in
  let sh_h := tqc_pad_shift (qc_ph c) (qc_sh c) in
  let sh_w := tqc_pad_shift (qc_pw_pad c) (qc_sw c) in
  r <- region (
    be <- ib "arith.addi" kb (qi_bj iv) ;;
    bin_ok <- cmp ULt idx be (qs_nt qs) ;;
    bec <- sel idx bin_ok be (qi_c0 iv) ;;
    dec <- gen_decode_term c iv qb qs bec ;;
    let '(ic, kd, kh, kw, _) := dec in
    dinfo <- (if Nat.leb 3 dims then
                csd <- gen_axis_shifted (qb_rd qb) kd (qc_dd c) (qc_pd c) (qc_sd c) ;;
                id0 <- ib "arith.addi" (qb_qd qb) csd ;;
                id <- tg_subimm id0 sh_d ;;
                ld <- cmpimm ULt id (qc_depth c) ;;
                dok <- bin "arith.andi" i1t bin_ok ld ;;
                id_s <- sel idx ld id (qi_c0 iv) ;;
                ret (id_s, dok)
              else ret (qi_c0 iv, bin_ok)) ;;
    let '(id_s, bin_d) := dinfo in
    bin_do <- bin "arith.andi" i1t bin_d (qb_odin qb) ;;
    csh <- (if Nat.leb 2 dims then gen_axis_shifted (qb_rh qb) kh (qc_dh c) (qc_ph c) (qc_sh c) else ret (qi_c0 iv)) ;;
    csw <- gen_axis_shifted_c (qs_rw qs) kw (qc_dw c) (qc_pw_pad c) (qc_sw c) ;;
    x_ic <- imm "arith.muli" ic (tqc_plane c) ;;
    x_b0 <- ib "arith.addi" (qb_sxb qb) x_ic ;;
    x_bd <- (if Nat.leb 3 dims then
               xd <- imm "arith.muli" id_s (tqc_hw c) ;; ib "arith.addi" x_b0 xd
             else ret x_b0) ;;
    (* when trows = 1, height coordinate [ih] is shared across all [u] passes *)
    h_t1 <- (if Nat.eqb (qc_trows c) 1 then
               if Nat.leb 2 dims then
                 ih0 <- ib "arith.addi" (qb_qh0 qb) csh ;;
                 ih <- tg_subimm ih0 sh_h ;;
                 lh <- cmpimm ULt ih (qc_height c) ;;
                 v1 <- bin "arith.andi" i1t bin_do (qb_t0hi qb) ;;
                 v2 <- bin "arith.andi" i1t v1 lh ;;
                 ih_s <- sel idx lh ih (qi_c0 iv) ;;
                 xh0 <- imm "arith.muli" ih_s (qc_width c) ;;
                 x_bdh <- ib "arith.addi" x_bd xh0 ;;
                 ret (x_bdh, v2)
               else
                 v1 <- bin "arith.andi" i1t bin_do (qb_t0hi qb) ;;
                 ret (x_bd, v1)
             else ret (x_bd, bin_do)) ;;
    let '(x_base_t1, v_t1) := h_t1 in
    t1_bases <- (if Nat.eqb (qc_trows c) 1 then
                   sqw0 <- ib "arith.addi" (qb_qw0 qb) (qi_bo iv) ;;
                   iw0 <- ib "arith.addi" sqw0 csw ;;
                   iw_b <- tg_subimm iw0 sh_w ;;
                   src_b <- ib "arith.addi" x_base_t1 iw_b ;;
                   ret (iw_b, src_b)
                 else ret (qi_c0 iv, qi_c0 iv)) ;;
    let '(iw_base_t1, src_base_t1) := t1_bases in
    lb <- mmap (fun u =>
      let col_in := nth u (qs_col_in qs) (qi_fls iv) in
      if Nat.eqb (qc_trows c) 1 then
        v1 <- bin "arith.andi" i1t v_t1 col_in ;;
        iw <- tg_addimm iw_base_t1 (8 * u) ;;
        lw <- cmpimm ULt iw (qc_width c) ;;
        ok <- bin "arith.andi" i1t v1 lw ;;
        src <- tg_addimm src_base_t1 (8 * u) ;;
        sx <- sel idx ok src (qi_c0 iv) ;;
        sz <- sel i32t ok (qi_cp4 iv) (qi_wzero iv) ;;
        p <- tg_gptr (qc_x c) (qc_xty c) (qc_xtext c) sx ;;
        ret (mk_cp_line (vreg (qi_bdoff iv)) (512 * u) 512 (vreg p) 4 (Some (vreg sz)) [])
      else
        col <- tg_addimm (qi_bo iv) (8 * u) ;;
        si <- imm "arith.divui" col (qc_cols c) ;;
        sj <- imm "arith.remui" col (qc_cols c) ;;
        sqh <- ib "arith.addi" (qb_qh0 qb) si ;;
        sqw <- ib "arith.addi" (qb_qw0 qb) sj ;;
        v0 <- bin "arith.andi" i1t bin_do col_in ;;
        hinfo <- (if Nat.leb 2 dims then
                    ih0 <- ib "arith.addi" sqh csh ;;
                    ih <- tg_subimm ih0 sh_h ;;
                    lh <- cmpimm ULt ih (qc_height c) ;;
                    v1 <- bin "arith.andi" i1t v0 lh ;;
                    ih_s <- sel idx lh ih (qi_c0 iv) ;;
                    xh0 <- imm "arith.muli" ih_s (qc_width c) ;;
                    xbh <- ib "arith.addi" x_bd xh0 ;;
                    ret (xbh, v1)
                  else ret (x_bd, v0)) ;;
        let '(xbh, v1) := hinfo in
        iw0 <- ib "arith.addi" sqw csw ;;
        iw <- tg_subimm iw0 sh_w ;;
        lw <- cmpimm ULt iw (qc_width c) ;;
        ok <- bin "arith.andi" i1t v1 lw ;;
        src <- ib "arith.addi" xbh iw ;;
        sx <- sel idx ok src (qi_c0 iv) ;;
        sz <- sel i32t ok (qi_cp4 iv) (qi_wzero iv) ;;
        p <- tg_gptr (qc_x c) (qc_xty c) (qc_xtext c) sx ;;
        ret (mk_cp_line (vreg (qi_bdoff iv)) (512 * u) 512 (vreg p) 4 (Some (vreg sz)) [])) (seq 0 (tqc_bpasses c)) ;;
    tb <- tagq ;;
    emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb (mk_smem_slot_ref 1 st) lb "ca"%string))) ;;
  ret (snd r).

Definition gen_qgroup_body (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (ch_m : M nat) (st : nat)
    : M async_mlir_stmt :=
  r <- region (
    ch <- ch_m ;;
    kb <- imm "arith.muli" ch 16 ;;
    ca <- gen_qcopy_a c iv qb qs kb st ;;
    cb <- gen_qcopy_b c iv qb qs kb st ;;
    ret (AsyncSeq ca cb)) ;;
  let '(body, sc) := r in
  ret (AsyncSeq sc body).

Definition gen_qgroup (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (ch_m : M nat) (st : nat)
    : M async_mlir_stmt :=
  b <- gen_qgroup_body c iv qb qs ch_m st ;;
  ret (AsyncSeq b tqc_commit).

(** ** Fragments ([ldmatrix.x4] for A, 0-bank-conflict strip-major [NvvmSmemLoadAt] for B) and [mma.sync] *)
Definition tqc_ldm4 (iv : qinit) (st off base span : nat) (g : option nat) : M (list nat * option nat) :=
  ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmLdMatrixAt tg ds (mk_smem_slot_ref 0 st)
          (mk_cp_line (vreg off) base span ""%string 16 None []) false)) ;;;
  go <- (match g with
         | None => ret None
         | Some g0 => g1 <- tg_guard_fold (qi_wone iv) (qi_wsub2 iv) (qi_wbig2 iv) ds g0 ;; ret (Some g1)
         end) ;;
  rs <- mmap (fun d => bin "arith.addi" i32t d (qi_whalf iv)) ds ;;
  ret (rs, go).

Definition gen_qfrags (c : tqc) (iv : qinit) (ks st : nat) (g : option nat) : M (list nat * option nat) :=
  let aspan := tqc_sa_bytes c - (tqc_mt c - 1) * 1024 in
  (* A weights are already guarded once at CTA entry ([qi_wg]), so only B fragments need per-chunk guard *)
  fa <- mfold_map (fun cur_g i =>
    tqc_ldm4 iv st (nth ks (qi_ab iv) 0) (1024 * i) aspan cur_g) None (seq 0 (tqc_mt c)) ;;
  fb <- mfold_map (fun cur_g x =>
    let j := x / 2 in let hh := x mod 2 in
    let const_off := j * 512 + (8 * ks + 4 * hh) * 32 in
    d <- fresh ;; tg <- tagq ;;
    emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 st)
            (mk_cp_line (vreg (qi_b_rd_base iv)) const_off (tqc_sb_bytes c - const_off) ""%string 4 None []))) ;;;
    gn <- (match cur_g with
           | None => ret None
           | Some gv => cl <- tg_guard_cls (qi_wone iv) (qi_wsub2 iv) (qi_wbig2 iv) d ;;
                        gm <- bin "arith.maxui" i32t gv cl ;; ret (Some gm)
           end) ;;
    r <- bin "arith.addi" i32t d (qi_whalf iv) ;;
    ret (r, gn)) g (seq 0 (tqc_nfb c)) ;;
  ret (concat (fst fa) ++ fst fb, snd fb).

Definition gen_qmma (c : tqc) (F acc : list nat) : M (list nat) :=
  let mt := tqc_mt c in
  let nts := tqc_nts c in
  let nfa := tqc_nfa c in
  rows <- mmap (fun i =>
    row <- mmap (fun j =>
      ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
      emit (AsyncNvvm (NvvmMmaSyncU tg ds
              (map (fun r => nth (4 * i + r) F 0) [0; 1; 2; 3])
              (map (fun h => nth (nfa + 2 * j + h) F 0) [0; 1])
              (map (fun r => nth ((i * nts + j) * 4 + r) acc 0) [0; 1; 2; 3])
              "m = 16, n = 8, k = 8" "tf32")) ;;;
      ret ds) (seq 0 nts) ;;
    ret (concat row)) (seq 0 mt) ;;
  ret (concat rows).

(** ** Combined coalesced SMEM-staged epilogue reusing ring slots via [ep_okb] *)
Definition tqc_ep_slots (c : tqc) : list (nat * nat) :=
  let need := List.length (tqc_active_rws c) * 2 * tqc_nts c * 512 in
  (if Nat.leb need (tqc_sa_bytes c) then [(0, 0); (0, 1); (0, 2)] else []) ++
  (if Nat.leb need (tqc_sb_bytes c) then [(1, 0); (1, 1); (1, 2)] else []).

Fixpoint tqc_chunk_list {A : Type} (fuel n : nat) (l : list A) : list (list A) :=
  match fuel with
  | 0 => []
  | S f =>
      match l with
      | [] => []
      | _ => firstn n l :: tqc_chunk_list f n (skipn n l)
      end
  end.

Definition tqc_ep_passes (c : tqc) : list (list ((nat * nat) * (nat * nat))) :=
  let slots := tqc_ep_slots c in
  let rgs := flat_map (fun i => [(i, 0); (i, 1)]) (seq 0 (tqc_mt c)) in
  match slots with
  | [] => []
  | _ =>
      let k := List.length slots in
      map (fun grp => combine slots grp) (tqc_chunk_list (List.length rgs) k rgs)
  end.

(** Write one 8-row group [(i, hh)] across all active [rw]s into slot [(buf, st)].
    Band [b = (act_idx * nts + j) * 2 + cc] occupies disjoint [b*512, b*512+512);
    within each band, word [warp*32 + ((g + b) mod 8)*4 + t] is 0-way conflict-free. *)
Definition gen_qostage_wr_one (c : tqc) (iv : qinit) (accs_all : list (list nat))
    (buf st i hh : nat) : M async_mlir_stmt :=
  let n_act := List.length (tqc_active_rws c) in
  let nts := tqc_nts c in
  r <- region (
    wb0 <- imm "arith.muli" (qi_warp iv) 32 ;;
    (* precompute the <= 8 rotated byte offsets [warp*128 + ((g + r) mod 8)*16 + t*4] *)
    rots <- mmap (fun r_mod =>
      gr <- (if Nat.eqb r_mod 0 then ret (qi_g iv)
             else g1 <- imm "arith.addi" (qi_g iv) r_mod ;; imm "arith.andi" g1 7) ;;
      gr4 <- imm "arith.muli" gr 4 ;;
      w0 <- ib "arith.addi" wb0 gr4 ;;
      w <- ib "arith.addi" w0 (qi_t iv) ;;
      b <- imm "arith.muli" w 4 ;; icast b i64t) (seq 0 (Nat.min 8 (n_act * 2 * nts))) ;;
    ws <- mmap (fun act_idx =>
      let acc := nth act_idx accs_all [] in
      w_j <- mmap (fun j =>
        let a0 := nth ((i * nts + j) * 4 + 2 * hh) acc 0 in
        let a1 := nth ((i * nts + j) * 4 + 2 * hh + 1) acc 0 in
        let b0 := (act_idx * nts + j) * 2 in
        let b1 := b0 + 1 in
        k0 <- op1 "arith.bitcast" i32t [(a0, f32t)] [] ;;
        k1 <- op1 "arith.bitcast" i32t [(a1, f32t)] [] ;;
        ret [(k0, mk_cp_line (vreg (nth (b0 mod 8) rots 0)) (b0 * 512) 512 ""%string 4 None []);
             (k1, mk_cp_line (vreg (nth (b1 mod 8) rots 0)) (b1 * 512) 512 ""%string 4 None [])]) (seq 0 nts) ;;
      ret (concat w_j)) (seq 0 n_act) ;;
    ret (concat ws)) ;;
  let '(words, sc) := r in
  match words with
  | w0 :: wtl =>
      tg <- tagq ;;
      ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref buf st) w0 wtl)))
  | [] => ret sc
  end.

(** Read & store a pass [bis] of 8-row groups in contiguous output column order [ow = qw0 * SW + cc]. *)
Definition gen_qostage_rd_group (c : tqc) (iv : qinit) (qb : qtile_base)
    (bis : list ((nat * nat) * (nat * nat))) : M async_mlir_stmt :=
  let sw := qc_sw c in
  let nts := tqc_nts c in
  let wns := tqc_wns c in
  let n_act := List.length (tqc_active_rws c) in
  let all_act := Nat.eqb n_act sw in
  let store_cols := tqc_store_cols c in
  let run_cols := tqc_run_cols c in
  let spasses := tqc_store_passes c in
  r <- region (
    lits <- (match qc_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
    p1 <- imm "arith.muli" (qb_od qb) (tqc_out_hw c) ;;
    ow_base <- tg_mulimm (qb_qw0 qb) sw ;;
    (* per-store-pass thread column descriptors *)
    cols <- mmap (fun u =>
      c_col <- tg_addimm (qi_tid iv) (u * tqc_nt) ;;
      cin <- cmpimm ULt c_col store_cols ;;
      c_safe <- sel idx cin c_col (qi_c0 iv) ;;
      ir_cc <- (if Nat.eqb (qc_trows c) 1 then ret (qi_c0 iv, c_safe)
                else ir <- imm "arith.divui" c_safe run_cols ;;
                     cc <- imm "arith.remui" c_safe run_cols ;;
                     ret (ir, cc)) ;;
      let '(i_r, cc_w) := ir_cc in
      jw <- (if Nat.eqb sw 1 then ret cc_w else imm "arith.divui" cc_w sw) ;;
      rw_c <- (if Nat.eqb sw 1 then ret (qi_c0 iv) else imm "arith.remui" cc_w sw) ;;
      slot_in_rw <- (if Nat.eqb (qc_trows c) 1 then ret jw
                     else ir_c <- imm "arith.muli" i_r (qc_cols c) ;; ib "arith.addi" ir_c jw) ;;
      is_act <- (if all_act then ret (qi_tru iv)
                 else tqc_select_bool sw (tqc_rw_is_active c) (qi_tru iv) (qi_fls iv) rw_c) ;;
      act_idx <- (if Nat.eqb n_act 1 then ret (qi_c0 iv)
                  else if all_act then ret rw_c
                  else tqc_select_const sw (tqc_rw_act_idx c) rw_c) ;;
      warp_s <- imm "arith.divui" slot_in_rw wns ;;
      rem_s <- imm "arith.remui" slot_in_rw wns ;;
      j_s <- (if Nat.eqb nts 1 then ret (qi_c0 iv) else imm "arith.divui" rem_s 8) ;;
      r8 <- (if Nat.eqb nts 1 then ret rem_s else imm "arith.remui" rem_s 8) ;;
      t_s <- imm "arith.divui" r8 2 ;;
      cc_s <- imm "arith.remui" r8 2 ;;
      an <- tg_mulimm act_idx nts ;;
      anj <- ib "arith.addi" an j_s ;;
      anj2 <- imm "arith.muli" anj 2 ;;
      band_s <- ib "arith.addi" anj2 cc_s ;;
      b_hi <- imm "arith.muli" band_s 512 ;;
      w_hi <- imm "arith.muli" warp_s 128 ;;
      t_lo <- imm "arith.muli" t_s 4 ;;
      bb0 <- ib "arith.addi" b_hi w_hi ;;
      b_band_s <- ib "arith.addi" bb0 t_lo ;;
      qh <- ib "arith.addi" (qb_qh0 qb) i_r ;;
      oh0 <- tg_mulimm qh (qc_sh c) ;; oh <- ib "arith.addi" oh0 (qb_rh qb) ;;
      ow <- ib "arith.addi" ow_base cc_w ;;
      hin <- cmpimm ULt oh (qc_out_h c) ;; win <- cmpimm ULt ow (qc_out_w c) ;;
      a1 <- bin "arith.andi" i1t cin hin ;;
      a2 <- bin "arith.andi" i1t a1 win ;;
      act <- bin "arith.andi" i1t a2 (qb_odin qb) ;;
      p2 <- imm "arith.muli" oh (qc_out_w c) ;;
      p3 <- ib "arith.addi" p1 p2 ;;
      pos <- ib "arith.addi" p3 ow ;;
      ret (pos, act, is_act, band_s, b_band_s)) (seq 0 spasses) ;;
    go_base <- imm "arith.muli" (qb_tbo qb) (tqc_out_plane c) ;;
    _ <- mmap (fun item =>
      let '((buf, st), (i, hh)) := item in
      let slot_bytes := if Nat.eqb buf 0 then tqc_sa_bytes c else tqc_sb_bytes c in
      mfor 8 (fun rr =>
        let ch := 16 * i + 8 * hh + rr in
        row <- tg_addimm (qb_tbo qb) ch ;;
        ract <- cmp ULt idx row (qc_rows c) ;;
        go <- tg_addimm go_base (ch * tqc_out_plane c) ;;
        mfor spasses (fun u =>
          let '(pos, act, is_act, band_s, b_band_s) := nth u cols (0, 0, 0, 0, 0) in
          gb0 <- tg_addimm band_s rr ;;
          gb <- imm "arith.andi" gb0 7 ;;
          gb16 <- imm "arith.muli" gb 16 ;;
          sm_b <- ib "arith.addi" b_band_s gb16 ;;
          sm_64 <- icast sm_b i64t ;;
          d <- fresh ;; tg <- tagq ;;
          emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref buf st)
                  (mk_cp_line (vreg sm_64) 0 slot_bytes ""%string 4 None []))) ;;;
          f_sm <- op1 "arith.bitcast" f32t [(d, i32t)] [] ;;
          f_val <- (if all_act then ret f_sm else sel f32t is_act f_sm (qi_fz iv)) ;;
          ok <- bin "arith.andi" i1t act ract ;;
          gi <- ib "arith.addi" go pos ;;
          body <- region (
            v <- (match qc_epi c with
                  | Some e => ch_v <- kidx ch ;; tre_output e lits f_val row pos ch_v gi
                  | None => ret f_val
                  end) ;;
            emit (AsyncPrim (mkp "memref.store" [(v, f32t); (qc_o c, qc_oty c); (gi, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok) (snd body))))) bis ;;
    ret Datatypes.tt) ;;
  ret (snd r).

(** Direct register-to-global fallback epilogue (only if no ring slot can hold one 8-row group). *)
Definition gen_qepilogue_direct (c : tqc) (iv : qinit) (qb : qtile_base) (accs_all : list (list nat)) : M unit :=
  let mt := tqc_mt c in
  let nts := tqc_nts c in
  lits <- (match qc_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
  p1 <- imm "arith.muli" (qb_od qb) (tqc_out_hw c) ;;
  mfor (qc_sw c) (fun rw =>
    let is_act := tqc_rw_is_active c rw in
    let act_idx := tqc_rw_act_idx c rw in
    let accs := nth act_idx accs_all [] in
    cols <- mmap (fun x =>
      let j := x / 2 in let cc := x mod 2 in
      slot <- tg_addimm (qi_wn2t iv) (8 * j + cc) ;;
      info <- (if Nat.eqb (qc_trows c) 1 then
                 ow0 <- tg_mulimm (qb_qw0 qb) (qc_sw c) ;;
                 ow1 <- tg_mulimm slot (qc_sw c) ;;
                 ow2 <- ib "arith.addi" ow0 ow1 ;; ow <- tg_addimm ow2 rw ;;
                 oh0 <- tg_mulimm (qb_qh0 qb) (qc_sh c) ;; oh <- ib "arith.addi" oh0 (qb_rh qb) ;;
                 win <- cmpimm ULt ow (qc_out_w c) ;;
                 hin <- cmpimm ULt oh (qc_out_h c) ;;
                 a1 <- bin "arith.andi" i1t win hin ;;
                 act <- bin "arith.andi" i1t a1 (qb_odin qb) ;;
                 ret (oh, ow, act)
               else
                 si <- imm "arith.divui" slot (qc_cols c) ;; sj <- imm "arith.remui" slot (qc_cols c) ;;
                 sir <- cmpimm ULt si (qc_trows c) ;;
                 qh <- ib "arith.addi" (qb_qh0 qb) si ;; qw <- ib "arith.addi" (qb_qw0 qb) sj ;;
                 oh0 <- tg_mulimm qh (qc_sh c) ;; oh <- ib "arith.addi" oh0 (qb_rh qb) ;;
                 ow0 <- tg_mulimm qw (qc_sw c) ;; ow <- tg_addimm ow0 rw ;;
                 hin <- cmpimm ULt oh (qc_out_h c) ;; win <- cmpimm ULt ow (qc_out_w c) ;;
                 a1 <- bin "arith.andi" i1t sir hin ;; a2 <- bin "arith.andi" i1t a1 win ;;
                 act <- bin "arith.andi" i1t a2 (qb_odin qb) ;;
                 ret (oh, ow, act)) ;;
      let '(oh, ow, act) := info in
      p2 <- imm "arith.muli" oh (qc_out_w c) ;;
      p3 <- ib "arith.addi" p1 p2 ;;
      pos <- ib "arith.addi" p3 ow ;;
      ret (pos, act)) (seq 0 (2 * nts)) ;;
    mfor (2 * mt) (fun rh_idx =>
      let i := rh_idx / 2 in let hh := rh_idx mod 2 in
      ch <- tg_addimm (qi_g iv) (16 * i + 8 * hh) ;;
      row <- ib "arith.addi" (qb_tbo qb) ch ;;
      ract <- cmp ULt idx row (qc_rows c) ;;
      go <- imm "arith.muli" row (tqc_out_plane c) ;;
      mfor nts (fun j =>
        mfor 2 (fun cc =>
          let '(pos, act) := nth (2 * j + cc) cols (0, 0) in
          let acc := if is_act then nth ((i * nts + j) * 4 + 2 * hh + cc) accs 0 else qi_fz iv in
          ok <- bin "arith.andi" i1t ract act ;;
          gi <- ib "arith.addi" go pos ;;
          body <- region (
            v <- (match qc_epi c with
                  | Some e => tre_output e lits acc row pos ch gi
                  | None => ret acc
                  end) ;;
            emit (AsyncPrim (mkp "memref.store" [(v, f32t); (qc_o c, qc_oty c); (gi, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok) (snd body)))))).

Definition gen_qepilogue_staged (c : tqc) (iv : qinit) (qb : qtile_base)
    (accs_all : list (list nat)) : M async_mlir_stmt :=
  match tqc_ep_passes c with
  | [] => ep <- region (gen_qepilogue_direct c iv qb accs_all) ;; ret (snd ep)
  | pass_groups =>
      passes <- mmap (fun bis =>
        wrs <- mmap (fun item =>
          let '((buf, st), (i, hh)) := item in
          gen_qostage_wr_one c iv accs_all buf st i hh) bis ;;
        let wr := fold_right AsyncSeq AsyncSkip wrs in
        rd <- gen_qostage_rd_group c iv qb bis ;;
        ret (wr, rd)) pass_groups ;;
      ret (trc_ep_chain AsyncSkip passes)
  end.

(** ** Exact fallback across all [SW] width phases (table-free register loop for guarded tiles) *)
Definition gen_qfallback_rw (c : tqc) (iv : qinit) (qb : qtile_base) (lits : list (nat * nat)) (rw : nat) : M unit :=
  let dims := tqc_dims c in
  let sh_d := tqc_pad_shift (qc_pd c) (qc_sd c) in
  let sh_h := tqc_pad_shift (qc_ph c) (qc_sh c) in
  let sh_w := tqc_pad_shift (qc_pw_pad c) (qc_sw c) in
  let has_taps := tqc_rw_is_active c rw in
  qs <- (if has_taps then gen_qsub_pre c iv qb rw
         else ret (mk_qsub rw 0 0 (qi_c0 iv) (qi_c0 iv) (qi_wzero iv) (qi_wzero iv) (qi_c0 iv) (qi_c0 iv) [])) ;;
  fend <- kidx ((qc_mblock c * tqc_sb c + tqc_nt - 1) / tqc_nt) ;;
  p1 <- imm "arith.muli" (qb_od qb) (tqc_out_hw c) ;;
  j <- fresh ;;
  outer <- region (
    fj <- imm "arith.muli" j tqc_nt ;;
    fe <- ib "arith.addi" fj (qi_tid iv) ;;
    fin_e <- cmpimm ULt fe (qc_mblock c * tqc_sb c) ;;
    fm <- imm "arith.divui" fe (tqc_sb c) ;;
    fl <- imm "arith.remui" fe (tqc_sb c) ;;
    fi <- imm "arith.divui" fl (qc_cols c) ;;
    fj2 <- imm "arith.remui" fl (qc_cols c) ;;
    frin <- cmpimm ULt fi (qc_trows c) ;;
    fqh <- ib "arith.addi" (qb_qh0 qb) fi ;; fqw <- ib "arith.addi" (qb_qw0 qb) fj2 ;;
    foh0 <- tg_mulimm fqh (qc_sh c) ;; foh <- ib "arith.addi" foh0 (qb_rh qb) ;;
    fow0 <- tg_mulimm fqw (qc_sw c) ;; fow <- tg_addimm fow0 rw ;;
    fhin <- cmpimm ULt foh (qc_out_h c) ;; fwin <- cmpimm ULt fow (qc_out_w c) ;;
    frow <- ib "arith.addi" (qb_tbo qb) fm ;;
    fract <- cmp ULt idx frow (qc_rows c) ;;
    fk0 <- bin "arith.andi" i1t fin_e frin ;;
    fk1 <- bin "arith.andi" i1t fk0 fhin ;;
    fk2 <- bin "arith.andi" i1t fk1 fwin ;;
    fk3 <- bin "arith.andi" i1t fk2 (qb_odin qb) ;;
    fok <- bin "arith.andi" i1t fk3 fract ;;
    body <- region (
      fsum <- (if has_taps then
                 fmt <- imm "arith.muli" fm (tqc_taps c) ;;
                 fk <- fresh ;; facc <- fresh ;; fsum0 <- fresh ;;
                 inner <- region (
                   dec <- gen_decode_term c iv qb qs fk ;;
                   let '(ic, kd, kh, kw, tap) := dec in
                   dinfo <- (if Nat.leb 3 dims then
                               csd <- gen_axis_shifted (qb_rd qb) kd (qc_dd c) (qc_pd c) (qc_sd c) ;;
                               id0 <- ib "arith.addi" (qb_qd qb) csd ;; id <- tg_subimm id0 sh_d ;;
                               ld <- cmpimm ULt id (qc_depth c) ;; id_s <- sel idx ld id (qi_c0 iv) ;;
                               ret (id_s, ld)
                             else ret (qi_c0 iv, qi_tru iv)) ;;
                   let '(id_s, ld) := dinfo in
                   hinfo <- (if Nat.leb 2 dims then
                               csh <- gen_axis_shifted (qb_rh qb) kh (qc_dh c) (qc_ph c) (qc_sh c) ;;
                               ih0 <- ib "arith.addi" fqh csh ;; ih <- tg_subimm ih0 sh_h ;;
                               lh <- cmpimm ULt ih (qc_height c) ;; ih_s <- sel idx lh ih (qi_c0 iv) ;;
                               ret (ih_s, lh)
                             else ret (qi_c0 iv, qi_tru iv)) ;;
                   let '(ih_s, lh) := hinfo in
                   csw <- gen_axis_shifted_c rw kw (qc_dw c) (qc_pw_pad c) (qc_sw c) ;;
                   iw0 <- ib "arith.addi" fqw csw ;; iw <- tg_subimm iw0 sh_w ;;
                   lw <- cmpimm ULt iw (qc_width c) ;;
                   in1 <- bin "arith.andi" i1t ld lh ;; fin <- bin "arith.andi" i1t in1 lw ;;
                   x_ic <- imm "arith.muli" ic (tqc_plane c) ;;
                   xa0 <- ib "arith.addi" (qb_sxb qb) x_ic ;;
                   xa1 <- (if Nat.leb 3 dims then xd <- imm "arith.muli" id_s (tqc_hw c) ;; ib "arith.addi" xa0 xd else ret xa0) ;;
                   xa2 <- (if Nat.leb 2 dims then xh <- imm "arith.muli" ih_s (qc_width c) ;; ib "arith.addi" xa1 xh else ret xa1) ;;
                   fxa <- ib "arith.addi" xa2 iw ;;
                   fxi <- sel idx fin fxa (qi_c0 iv) ;;
                   w0 <- imm "arith.muli" ic (qc_oc c * tqc_taps c) ;;
                   ct1 <- kidx (tqc_taps c - 1) ;; w1 <- ib "arith.subi" ct1 tap ;;
                   w2 <- ib "arith.addi" w0 w1 ;; fwi <- ib "arith.addi" w2 fmt ;;
                   fwf <- op1 "memref.load" f32t [(qc_w c, qc_wty c); (fwi, idx)] [] ;;
                   fwbits <- op1 "arith.bitcast" i32t [(fwf, f32t)] [] ;;
                   fwv <- tg_rna_full (qi_wmag iv) (qi_winf iv) (qi_whalf iv) (qi_wkeep iv) (qi_wnan iv) fwbits ;;
                   fxf <- op1 "memref.load" f32t [(qc_x c, qc_xty c); (fxi, idx)] [] ;;
                   fxbits <- op1 "arith.bitcast" i32t [(fxf, f32t)] [] ;;
                   fxv <- tg_rna_full (qi_wmag iv) (qi_winf iv) (qi_whalf iv) (qi_wkeep iv) (qi_wnan iv) fxbits ;;
                   fnx <- op1 "math.fma" f32t [(fwv, f32t); (fxv, f32t); (facc, f32t)] [] ;;
                   sel f32t fin fnx facc) ;;
                 emit (AsyncFor (vreg fk) "%c0"%string (vreg (qs_nt qs)) "%c1"%string
                         [LaAcc facc (qi_fz iv) (fst inner) fsum0 f32t] (snd inner)) ;;;
                 ret fsum0
               else ret (qi_fz iv)) ;;
      fp2 <- imm "arith.muli" foh (qc_out_w c) ;;
      fp3 <- ib "arith.addi" p1 fp2 ;; fpos <- ib "arith.addi" fp3 fow ;;
      fgo <- imm "arith.muli" frow (tqc_out_plane c) ;;
      fgi <- ib "arith.addi" fgo fpos ;;
      fval <- (match qc_epi c with
               | Some e => tre_output e lits fsum frow fpos fm fgi
               | None => ret fsum
               end) ;;
      emit (AsyncPrim (mkp "memref.store" [(fval, f32t); (qc_o c, qc_oty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd body))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg fend) "%c1"%string [] (snd outer)).

Definition gen_qfallback_all (c : tqc) (iv : qinit) (qb : qtile_base) : M unit :=
  lits <- (match qc_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
  mfor (qc_sw c) (fun rw => gen_qfallback_rw c iv qb lits rw).

(** ** Overlapped [RSeg1Pre] ring tile per active [rw] and multi-ring persistent tile loop *)
Definition gen_qseg (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (a0 : list nat) (g0 : option nat)
    : M (ring_seg * list nat * option nat) :=
  ch <- fresh ;;
  aa <- tgc_mk_accs a0 ;;
  ga <- (match g0 with Some _ => a <- fresh ;; o <- fresh ;; ret (Some (a, o)) | None => ret None end) ;;
  rw <- region (
    fr0 <- gen_qfrags c iv 0 0 (option_map fst ga) ;;
    Y0 <- gen_qmma c (fst fr0) (map fst aa) ;;
    fr1 <- gen_qfrags c iv 1 0 (snd fr0) ;;
    Y1 <- gen_qmma c (fst fr1) Y0 ;;
    ret (Y1, snd fr1)) ;;
  let '((Y1, g2), rws) := rw in
  gp <- region (
    chn <- imm "arith.addi" ch (tqc_ns - 1) ;;
    flive <- cmp ULt idx chn (qs_chunks qs) ;;
    ret (chn, flive)) ;;
  let '((chn, flive), gpre) := gp in
  gb <- gen_qgroup_body c iv qb qs (ret chn) (tqc_ns - 1) ;;
  let g := AsyncSeq gpre (AsyncSeq (AsyncBranchIf (vreg flive) gb None) tqc_commit) in
  let gargs := match ga, g0, g2 with
               | Some (a, o), Some gi, Some gn => [LaAcc a gi gn o i32t]
               | _, _, _ => []
               end in
  let args := tgc_la a0 Y1 aa f32t ++ gargs in
  ret (RSeg1Pre (vreg ch) (vreg (qs_chunks qs)) args rws g AsyncSkip, map snd aa, option_map snd ga).

Definition gen_qring_sub (c : tqc) (iv : qinit) (qb : qtile_base) (qs : qsub) (g_in : option nat)
    : M (ring_tile * list nat * option nat) :=
  p0_live <- region (cmp ULt idx (qi_c0 iv) (qs_chunks qs)) ;;
  p0_g <- gen_qgroup c iv qb qs (kidx 0) 0 ;;
  let p0 := AsyncSeq (snd p0_live) (AsyncBranchIf (vreg (fst p0_live)) p0_g (Some (tqc_zero_group (qi_wzero iv) 0))) in
  p1_live <- region (cmp ULt idx (qi_c1 iv) (qs_chunks qs)) ;;
  p1_g <- gen_qgroup c iv qb qs (kidx 1) 1 ;;
  let p1 := AsyncSeq (snd p1_live) (AsyncBranchIf (vreg (fst p1_live)) p1_g (Some (tqc_zero_group (qi_wzero iv) 1))) in
  let a0 := repeat (qi_fz iv) (tqc_nacc c) in
  s <- gen_qseg c iv qb qs a0 g_in ;;
  let '((seg, accs), gfin) := s in
  ret (mk_rtile [p0; p1] AsyncSkip [seg] AsyncSkip AsyncSkip, accs, gfin).

Fixpoint split_last_ring {A : Type} (l : list A) : option (list A * A) :=
  match l with
  | [] => None
  | [x] => Some ([], x)
  | x :: r =>
      match split_last_ring r with
      | Some (init, lst) => Some (x :: init, lst)
      | None => None
      end
  end.

Definition gen_qtloop_m (c : tqc) (iv : qinit) : M tloop_m :=
  tile <- fresh ;;
  pre <- region (gen_qtile_base c iv tile) ;;
  let '(qb, pres) := pre in
  let act_rws := tqc_active_rws c in
  let g0_init := if qc_guard c then Some (qi_wg iv) else None in
  (* run every active width phase sequentially, chaining guard max [g_in -> g_out] *)
  sub_res <- mfold_map (fun cur_g rw =>
    sp <- region (gen_qsub_pre c iv qb rw) ;;
    let '(qs, sps) := sp in
    rr <- gen_qring_sub c iv qb qs cur_g ;;
    let '((rt, accs), gout) := rr in
    ret ((sps, rt, accs), gout)) g0_init act_rws ;;
  let '(triples, gfin_all) := sub_res in
  let accs_all := map (fun t => snd t) triples in
  let rpairs := map (fun t => fst t) triples in
  match split_last_ring rpairs with
  | Some (init_rpairs, (last_pre, last_rt)) =>
      match gfin_all with
      | Some gv =>
          (* guarded: check combined magnitude fold in [last_rt]'s epilogue, then [vvote] ([TVoteEp]) *)
          gok_r <- region (cmp ULt i32t gv (qi_wlim2 iv)) ;;
          let '(gok, gok_s) := gok_r in
          let last_rt' := mk_rtile (rt_pro last_rt) (rt_r0 last_rt) (rt_segs last_rt) (rt_rp last_rt) gok_s in
          vn <- tagq ;; vd <- tagq ;;
          th <- gen_qepilogue_staged c iv qb accs_all ;;
          el <- region (gen_qfallback_all c iv qb) ;;
          let vt := Some (mk_vvote vn (vreg gok) 4 vd (AsyncBranchIf vd th (Some (snd el)))) in
          ret (mk_tloop_m (vreg tile) (vreg (qi_bid iv)) (vreg (qi_tiles iv)) (vreg (qi_cgrid iv))
                 (mk_vtile_m pres init_rpairs last_pre last_rt' vt))
      | None =>
          (* guard-free: attach combined coalesced SMEM-staged epilogue directly to [last_rt] *)
          ep <- gen_qepilogue_staged c iv qb accs_all ;;
          let last_rt' := mk_rtile (rt_pro last_rt) (rt_r0 last_rt) (rt_segs last_rt) (rt_rp last_rt) ep in
          ret (mk_tloop_m (vreg tile) (vreg (qi_bid iv)) (vreg (qi_tiles iv)) (vreg (qi_cgrid iv))
                 (mk_vtile_m pres init_rpairs last_pre last_rt' None))
      end
  | None =>
      (* unreachable since [tqc_active_rws] is non-empty *)
      let dummy := mk_rtile [tqc_zero_group (qi_wzero iv) 0; tqc_zero_group (qi_wzero iv) 1] AsyncSkip [] AsyncSkip AsyncSkip in
      ret (mk_tloop_m (vreg tile) (vreg (qi_bid iv)) (vreg (qi_tiles iv)) (vreg (qi_cgrid iv))
             (mk_vtile_m pres [] AsyncSkip dummy None))
  end.

Definition gen_qkernel (c : tqc) : M vkernel_m :=
  ini <- region (gen_qinit c) ;;
  let '(iv, inis) := ini in
  lm <- gen_qtloop_m c iv ;;
  ret (mk_vkernel_m inis lm).

Definition tqc_kernel (c : tqc) : vkernel_m := fst (gen_qkernel c (mk_gst (qc_first c) [])).

(** ** Checks and one-role soundness theorem for [tqc_kernel] *)
Definition tqc_rs : ring_spec :=
  mk_ring_spec [0] tqc_ns (fun b => if Nat.eqb b 2 then 1 else tqc_ns) (fun b => b * tqc_ns)
    1 false (fun _ => false) (fun _ => 1).

Definition tqc_threads : role_id -> nat := fun _ => tqc_nt.

Definition tqc_plan (c : tqc) : smem_plan :=
  let base_bytes := tqc_ns * (tqc_sa_bytes c + tqc_sb_bytes c) in
  mk_smem_plan
    ([mk_smem_region 0 0 (tqc_sa_bytes c);
      mk_smem_region 1 (tqc_ns * tqc_sa_bytes c) (tqc_sb_bytes c)] ++
     (if qc_guard c then [mk_smem_region 2 base_bytes 32] else []))
    base_bytes (base_bytes + 1056).

Definition tqc_sig (c : tqc) : list (string * string) :=
  [(vreg (qc_x c), qc_xtext c); (vreg (qc_w c), qc_wtext c); (vreg (qc_o c), qc_otext c);
   (vreg (qc_rows c), "index");
   (vreg (qc_px c), "index"); (vreg (qc_pw c), "index"); (vreg (qc_po c), "index")]%string ++
  (match qc_epi c with
   | Some e => map (fun v => (vreg (fst v), snd (snd v)))
       (filter (fun v => negb (existsb (Nat.eqb (fst v)) [qc_x c; qc_w c; qc_o c])) (tre_views e))
   | None => []
   end).

Definition tqc_uc (k : vkernel_m) : list string := stmt_branch_conds (vkm_prog tqc_ns k).

Definition tqc_gate (c : tqc) (k : vkernel_m) : bool :=
  vkm_gate tqc_ns tqc_nt tqc_rs (tqc_uc k) (tqc_sig c) (tqc_plan c) k.

Theorem tqc_gate_one_role : forall c k, tqc_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * tqc_ns)) tqc_nt) (solo (vkm_trace tqc_ns tqc_nt bo tc k)) /\
    thread_settled (vkm_trace tqc_ns tqc_nt bo tc k).
Proof.
  intros c k H.
  apply (vkm_gate_one_role tqc_ns tqc_nt tqc_rs (tqc_uc k) (tqc_sig c) (tqc_plan c) k);
    [unfold tqc_ns; lia | exact H].
Qed.

Definition tqc_print_body (c : tqc) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : vkernel_m) : string :=
  ext_preamble tqc_rs tqc_threads (tqc_plan c) ind (ext_validator_prog (vkm_prog tqc_ns k)) (vkm_init k) ++
  print_vkm (ext_kernel_hook_elem rp rt tqc_rs) tqc_ns ind k.
