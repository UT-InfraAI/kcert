(** * Unified sync-SMEM composite for OrderedTileGemm / OrderedTileConv families (KCert #1706 Wave 4)

    Covers all five OTG/OTC legacy printers:
    1. [emit/OrderedTileGemmPrinter.v] ([contraction.ordered_fp32_tiles] — remaining legacy stages,
       S2b batched-A + batched-transposed-B, masked, group-M, stagger-K8, register-vector-store,
       and kept-legacy [< 0.95x] shapes);
    2. [emit/OrderedGemmEpiloguePrinter.v] ([contraction.ordered_fp32_tiles_epilogue]);
    3. [emit/OrderedTileGemmBalancedPrinter.v] ([contraction.ordered_fp32_tiles_balanced]);
    4. [emit/OrderedTileConvPrinter.v] ([contraction.ordered_fp32_conv] — remaining legacy stages);
    5. [emit/OrderedConvTailPrinter.v] ([contraction.ordered_fp32_conv_tail]).

    Architecture:
    - 4 single-stage SMEM slots ([0 = A_even, 1 = B_even, 2 = A_odd, 3 = B_odd]), plus
      slot [4 = ks] (term-offset table) for convolution instances.
    - Unrolled-by-2 ping-pong K-loop: statically disjoint read/write slots per barrier epoch
      ([0,1] vs [2,3]), eliminating runtime parity modulo/offsets with exact [BAR.SYNC] parity
      (1 barrier per K-window).
    - Sub-range partitioned SMEM layout ([r_pass][k][ar] for A, [b_strip][k][bn] for B) so all
      staged stores of a window commit in one batched [NvvmSmemStoreN] per operand (zero extra
      barriers) while preserving 16-byte aligned [NvvmSmemVecLoadAt] ([LDS.128]) fragment loads.

    [otsc_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch and trip-count
    oracle whenever [otsc_gate] accepts the term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingBits
  NormalizedFloating NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm OrderedTileConv Tf32MmaGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmOrder.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel AsyncBarrierRingKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Inductive otsc_ep_kind :=
| OtscEpPlain
| OtscEpGemm
    (ep_instrs : list structured_instruction)
    (ep_literals : list (nat * Z))
    (ep_views : list (nat * Z))
    (ep_dot : nat) (ep_row : nat) (ep_col : nat)
    (ep_out_ids : list nat) (ep_result : nat)
| OtscEpConvTail
    (ct_hoisted : list structured_instruction)
    (ct_pub : list structured_instruction)
    (ct_flits : list (nat * Z))
    (ct_icsts : list (nat * Z))
    (ct_views : list (nat * Z))
    (ct_dot : nat) (ct_row_ids : list nat) (ct_col_ids : list nat)
    (ct_ch_ids : list nat) (ct_out_ids : list nat) (ct_result : nat).

Record otsc_cfg := mk_otsc_cfg {
  otsc_shape : gt_shape;
  otsc_tile : gt_tile;
  otsc_conv : option oc_shape;
  otsc_reg_vec_store : bool;
  otsc_group_m : bool;
  otsc_stagger_k8 : bool;
  otsc_a : nat;
  otsc_b : nat;
  otsc_c : nat;
  otsc_rows : nat;
  otsc_count : nat;
  otsc_a_ext : Z;
  otsc_b_ext : Z;
  otsc_c_ext : Z;
  otsc_ep : otsc_ep_kind;
  otsc_balanced : option (nat * nat * gt_tile);
  otsc_start_id : nat;
  otsc_sig : list (string * string)
}.

(** ** Tile geometry & SMEM layout *)

Definition otsc_akw (t : gt_tile) : nat := if Nat.eqb (gt_bk t mod 8) 0 then 8 else gt_bk t.
Definition otsc_a_count (t : gt_tile) : nat := (gt_bm t * gt_bk t) / gt_threads t.
Definition otsc_b_count (t : gt_tile) : nat := (gt_bn t * gt_bk t) / gt_threads t.
Definition otsc_apr (t : gt_tile) : nat := gt_threads t / otsc_akw t.
Definition otsc_bw (t : gt_tile) : nat := Nat.gcd (gt_threads t) (gt_bn t).
Definition otsc_bq (t : gt_tile) : nat := gt_threads t / otsc_bw t.
Definition otsc_bu (t : gt_tile) : nat := gt_bn t / otsc_bw t.
Definition otsc_aw (t : gt_tile) : nat := Nat.gcd (gt_threads t) (gt_bm t).
Definition otsc_aq (t : gt_tile) : nat := gt_threads t / otsc_aw t.
Definition otsc_au (t : gt_tile) : nat := gt_bm t / otsc_aw t.
Definition otsc_bkw (t : gt_tile) : nat := otsc_akw t.
Definition otsc_bcr (t : gt_tile) : nat := gt_threads t / otsc_bkw t.
Definition otsc_bg (t : gt_tile) : nat := gt_bk t / otsc_bkw t.

Definition otsc_pad_width (strips w : nat) : nat :=
  if Nat.eqb strips 1 then w + 4
  else if Nat.eqb (w mod 16) 0 then w + 4 else w.

Definition otsc_a_strips (s : gt_shape) (t : gt_tile) : nat :=
  if gt_a_transposed (gt_operands s) then otsc_au t else gt_bm t / otsc_apr t.

Definition otsc_a_strip_w (s : gt_shape) (t : gt_tile) : nat :=
  if gt_a_transposed (gt_operands s) then otsc_aw t else otsc_apr t.

Definition otsc_a_pitch (s : gt_shape) (t : gt_tile) : nat :=
  otsc_pad_width (otsc_a_strips s t) (otsc_a_strip_w s t).

Definition otsc_strip_stride (strips bk pitch strip_w : nat) : nat :=
  let raw := bk * pitch in
  if 1 <? strips then
    let target := strip_w mod 32 in
    let cur := raw mod 32 in
    let delta := (32 + target - cur) mod 32 in
    raw + delta
  else raw.

Definition otsc_a_strip_stride (s : gt_shape) (t : gt_tile) : nat :=
  otsc_strip_stride (otsc_a_strips s t) (gt_bk t) (otsc_a_pitch s t) (otsc_a_strip_w s t).

Definition otsc_a_slot_bytes (s : gt_shape) (t : gt_tile) : nat :=
  otsc_a_strips s t * otsc_a_strip_stride s t * 4.

Definition otsc_b_strips (s : gt_shape) (t : gt_tile) : nat :=
  if gt_b_transposed (gt_operands s) then gt_bn t / otsc_bcr t else otsc_bu t.

Definition otsc_b_strip_w (s : gt_shape) (t : gt_tile) : nat :=
  if gt_b_transposed (gt_operands s) then otsc_bcr t else otsc_bw t.

Definition otsc_b_pitch (s : gt_shape) (t : gt_tile) : nat :=
  let strips := otsc_b_strips s t in
  let w := otsc_b_strip_w s t in
  if negb (gt_b_transposed (gt_operands s)) && Nat.eqb strips 1 && Nat.leb 256 (gt_threads t) then w
  else otsc_pad_width strips w.

Definition otsc_b_strip_stride (s : gt_shape) (t : gt_tile) : nat :=
  otsc_strip_stride (otsc_b_strips s t) (gt_bk t) (otsc_b_pitch s t) (otsc_b_strip_w s t).

Definition otsc_b_slot_bytes (s : gt_shape) (t : gt_tile) : nat :=
  otsc_b_strips s t * otsc_b_strip_stride s t * 4.

(** Zero-SMEM-overhead XOR-4 swizzle for 8-wide multi-strip operands ([pitch = 8, AKW/BKW = 8]):
    eliminates 2-way [STS] bank conflicts between [k mod 8 in 0..3] and [k mod 8 in 4..7]
    while preserving 16-byte aligned [LDS.128] fragment reads (swapping halves [0..3 <-> 4..7]). *)
Definition otsc_a_swz8 (s : gt_shape) (t : gt_tile) : bool :=
  negb (gt_a_transposed (gt_operands s)) &&
  (1 <? otsc_a_strips s t) &&
  Nat.eqb (otsc_a_strip_w s t) 8 &&
  Nat.eqb (otsc_akw t) 8.

Definition otsc_b_swz8 (s : gt_shape) (t : gt_tile) : bool :=
  gt_b_transposed (gt_operands s) &&
  (1 <? otsc_b_strips s t) &&
  Nat.eqb (otsc_b_strip_w s t) 8 &&
  Nat.eqb (otsc_bkw t) 8.

Definition otsc_align16 (n : nat) : nat := ((n + 15) / 16) * 16.

Definition otsc_ks_rounds (cs : oc_shape) (t : gt_tile) : nat :=
  let nt := gt_threads t in (Nat.max 1 (oc_terms cs) + nt - 1) / nt.

Definition otsc_ks_bytes (cs : oc_shape) (t : gt_tile) : nat :=
  otsc_align16 (otsc_ks_rounds cs t * gt_threads t * 4).

Definition otsc_a_bytes (c : otsc_cfg) : nat :=
  let s := otsc_shape c in let t1 := otsc_tile c in
  otsc_align16 (match otsc_balanced c with
                | Some (_, _, t2) => Nat.max (otsc_a_slot_bytes s t1) (otsc_a_slot_bytes s t2)
                | None => otsc_a_slot_bytes s t1
                end).

Definition otsc_b_bytes (c : otsc_cfg) : nat :=
  let s := otsc_shape c in let t1 := otsc_tile c in
  otsc_align16 (match otsc_balanced c with
                | Some (_, _, t2) => Nat.max (otsc_b_slot_bytes s t1) (otsc_b_slot_bytes s t2)
                | None => otsc_b_slot_bytes s t1
                end).

(** Single-warp CTAs ([NT = 32]) with large 2-stage SMEM (> 8 KiB) hit A100's 164 KiB SMEM /
    28 KiB L1 carveout cliff when [regs <= 128] (16 CTAs/SM), thrashing L1 hit rate from ~23%
    to ~5%. Because [BAR.SYNC] is zero-cost on a single-warp CTA, using 1-stage SMEM ([n_ring=0])
    halves SMEM to <= 6.2 KiB (16 * 6.2 <= 100 KiB -> 92 KiB L1 cache!) while preserving the
    full 3-stage [held] global-load software pipeline. *)
Definition otsc_use_1stage (c : otsc_cfg) : bool :=
  Nat.eqb (gt_threads (otsc_tile c)) 32 &&
  match otsc_balanced c with None => true | Some _ => false end &&
  match otsc_conv c with
  | None => Nat.ltb 8192 (2 * (otsc_a_bytes c + otsc_b_bytes c) + 1024)
  | Some cs =>
      Nat.ltb 16384 (2 * (otsc_a_bytes c + otsc_b_bytes c) + otsc_ks_bytes cs (otsc_tile c) + 1024)
  end.

Definition otsc_n_ring (c : otsc_cfg) : nat :=
  if otsc_use_1stage c then 0 else 2.

Definition otsc_n_static (c : otsc_cfg) : nat :=
  (if otsc_use_1stage c then 2 else 0) +
  match otsc_conv c with Some _ => 1 | None => 0 end.

Definition otsc_slots (c : otsc_cfg) : nat :=
  bk2_slots (otsc_n_ring c) (otsc_n_static c).

Definition otsc_plan (c : otsc_cfg) : smem_plan :=
  let ab := otsc_a_bytes c in
  let bb := otsc_b_bytes c in
  let stages := if otsc_use_1stage c then 1 else 2 in
  let off0 := 0 in
  let off1 := stages * ab in
  let base2 := stages * (ab + bb) in
  match otsc_conv c with
  | None =>
      mk_smem_plan
        [mk_smem_region 0 off0 ab;
         mk_smem_region 1 off1 bb]
        base2 (base2 + 1024)
  | Some cs =>
      let kb := otsc_ks_bytes cs (otsc_tile c) in
      let tot := base2 + kb in
      mk_smem_plan
        [mk_smem_region 0 off0 ab;
         mk_smem_region 1 off1 bb;
         mk_smem_region 2 base2 kb]
        tot (tot + 1024)
  end.

(** Check that 4-wide SMEM fragment loads stay inside one strip and 16-byte aligned. *)
Definition otsc_tile_layout_okb (s : gt_shape) (t : gt_tile) : bool :=
  Nat.eqb (otsc_a_strip_w s t mod 4) 0 &&
  Nat.eqb (otsc_b_strip_w s t mod 4) 0 &&
  (0 <? otsc_a_count t) && (0 <? otsc_b_count t) &&
  (0 <? gt_bk t) && (0 <? gt_tm t / 4) && (0 <? gt_tn t / 4) &&
  (match gt_arith s with GtFma | GtMulAdd => true | _ => false end).

Definition otsc_cfg_okb (c : otsc_cfg) : bool :=
  otsc_tile_layout_okb (otsc_shape c) (otsc_tile c) &&
  match otsc_balanced c with
  | Some (_, _, t2) => otsc_tile_layout_okb (otsc_shape c) t2 && Nat.eqb (gt_threads t2) (gt_threads (otsc_tile c))
  | None => true
  end.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Inductive otsc_fetch_mode := OtscFetchPlain | OtscFetchGuarded | OtscFetchNone.
Inductive otsc_end_mode := OtscEndLoad | OtscEndBarrier | OtscEndNone.
Inductive otsc_store_mode := OtscStoreChain | OtscStoreMasked | OtscStoreZero.
Local Notation region := ssh_region.

(** State computed once per tile before the K-loop (kept minimal to avoid register pressure;
    [tid, bid, rem, ak, bk, as_loc64, bs_loc64] are recomputed from special regs where needed). *)
Record otsc_env := mk_otsc_env {
  oe_c0 : nat; oe_c1 : nat; oe_c4 : nat; oe_zf : nat;
  oe_row_off : nat; oe_g1_sub : nat;
  oe_aidx : nat; oe_bidx : nat;
  oe_poffs : list nat;           (* Conv only: BU precomputed input offsets *)
  oe_as_loc64 : nat;             (* loop-invariant local byte offset in A sub-range *)
  oe_bs_loc64 : nat;             (* loop-invariant local byte offset in B sub-range *)
  oe_fa_bases : list nat;        (* TM/4 precomputed i64 byte bases in A slot *)
  oe_fb_bases : list nat;        (* TN/4 precomputed i64 byte bases in B slot *)
  oe_kact : nat; oe_full : nat;
  oe_ks_bytes : nat;
  oe_bk : nat
}.

Definition otsc_compute_ak_ar (c : otsc_cfg) (t : gt_tile) : M (nat * nat) :=
  tid <- gpuid "gpu.thread_id" ;;
  if gt_a_transposed (gt_operands (otsc_shape c)) then
    ar <- imm "arith.remui" tid (otsc_aw t) ;;
    ak <- imm "arith.divui" tid (otsc_aw t) ;;
    ret (ak, ar)
  else
    ak <- imm "arith.remui" tid (otsc_akw t) ;;
    ar <- imm "arith.divui" tid (otsc_akw t) ;;
    ret (ak, ar).

Definition otsc_compute_bk_bn (c : otsc_cfg) (t : gt_tile) : M (nat * nat) :=
  tid <- gpuid "gpu.thread_id" ;;
  if gt_b_transposed (gt_operands (otsc_shape c)) then
    bn <- imm "arith.divui" tid (otsc_bkw t) ;;
    bk <- imm "arith.remui" tid (otsc_bkw t) ;;
    ret (bk, bn)
  else
    bn <- imm "arith.remui" tid (otsc_bw t) ;;
    bk <- imm "arith.divui" tid (otsc_bw t) ;;
    ret (bk, bn).

(** Stage-parameterized SMEM helpers for 2-stage ring slots. *)
Definition otsc_smem_store_f32_batch (slot : smem_slot_ref)
    (items : list (nat * nat * nat * nat)) : M unit :=
  converted <- mmap (fun '(val_f32, base, span, off_i64) =>
    bits <- ssh_f32_to_i32 val_f32 ;;
    ret (bits, mk_cp_line (async_ssa off_i64) base span "" 4 None [])) items ;;
  match converted with
  | [] => ret tt
  | w0 :: ws =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemStoreN t slot w0 ws))
  end.

Definition otsc_smem_vecload4_at (slot : smem_slot_ref) (base span off_i64 : nat)
    : M (nat * nat * nat * nat) :=
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 16 None [] in
  emit (AsyncNvvm (NvvmSmemVecLoadAt t [d0; d1; d2; d3] slot l)) ;;;
  ret (d0, d1, d2, d3).

Definition otsc_init_slot_zero (slot : smem_slot_ref) (c0_i64 zf : nat) : M unit :=
  otsc_smem_store_f32_batch slot [(zf, 0, 4, c0_i64)].

Definition otsc_step_f32 (arith : gt_arithmetic) (a b acc : nat) : M nat :=
  match arith with
  | GtFma => ssh_fma a b acc
  | _ => p <- bin "arith.mulf" f32t a b ;; bin "arith.addf" f32t acc p
  end.

(** Fetch one staged word [q in 0 .. ACOUNT+BCOUNT-1] of window [tile_k]. *)
Definition otsc_fetch_word (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (tile_k q : nat) (pred : bool) : M nat :=
  let s := otsc_shape c in
  let o := gt_operands s in
  let BK := gt_bk t in
  let N := gt_columns s in
  let P := gt_pitch s in
  let ACOUNT := otsc_a_count t in
  let AKW := otsc_akw t in
  let APR := otsc_apr t in
  let BW := otsc_bw t in
  let BQ := otsc_bq t in
  let BU := otsc_bu t in
  let AW := otsc_aw t in
  let AQ := otsc_aq t in
  let AU := otsc_au t in
  let BKW := otsc_bkw t in
  let BCR := otsc_bcr t in
  let BG := otsc_bg t in
  let Q := gt_b_pitch o in
  let AT := gt_a_transposed o in
  let BT := gt_b_transposed o in
  let a_ty := ssh_f32_memref_ty (otsc_a_ext c) in
  let b_ty := ssh_f32_memref_ty (otsc_b_ext c) in
  if Nat.ltb q ACOUNT then
    let ag := BK / AKW in
    let a_grp := q mod ag in
    let a_row := q / ag in
    if AT then
      k0 <- imm "arith.muli" tile_k (BK * P) ;;
      i0 <- ib "arith.addi" (oe_aidx e) k0 ;;
      ix_raw <- imm "arith.addi" i0 ((q / AU) * AQ * P + (q mod AU) * AW) ;;
      if pred then
        akar <- otsc_compute_ak_ar c t ;;
        let '(ak, _) := akar in
        kt <- imm "arith.muli" tile_k BK ;;
        ka <- ib "arith.addi" kt ak ;;
        kk <- imm "arith.addi" ka ((q / AU) * AQ) ;;
        p <- cmp ULt idx kk (oe_kact e) ;;
        ix <- sel idx p ix_raw (oe_c0 e) ;;
        raw <- ssh_fload (otsc_a c) a_ty ix ;;
        sel f32t p raw (oe_zf e)
      else ssh_fload (otsc_a c) a_ty ix_raw
    else
      k0 <- imm "arith.muli" tile_k BK ;;
      i0 <- ib "arith.addi" (oe_aidx e) k0 ;;
      ix_raw <- imm "arith.addi" i0 (a_row * APR * P + a_grp * AKW) ;;
      if pred then
        akar <- otsc_compute_ak_ar c t ;;
        let '(ak, _) := akar in
        ka <- ib "arith.addi" k0 ak ;;
        kk <- imm "arith.addi" ka (a_grp * AKW) ;;
        p <- cmp ULt idx kk (oe_kact e) ;;
        ix <- sel idx p ix_raw (oe_c0 e) ;;
        raw <- ssh_fload (otsc_a c) a_ty ix ;;
        sel f32t p raw (oe_zf e)
      else ssh_fload (otsc_a c) a_ty ix_raw
  else
    let j := q - ACOUNT in
    match otsc_conv c with
    | Some _ =>
        let b_row := j / BU in
        let b_strip := j mod BU in
        bkbn <- otsc_compute_bk_bn c t ;;
        let '(bk, _) := bkbn in
        kt <- imm "arith.muli" tile_k BK ;;
        kb <- ib "arith.addi" kt bk ;;
        kk_raw <- imm "arith.addi" kb (b_row * BQ) ;;
        if pred then
          p <- cmp ULt idx kk_raw (oe_kact e) ;;
          kk <- sel idx p kk_raw (oe_c0 e) ;;
          kboff <- ssh_idx_to_boff64 (oe_c4 e) kk ;;
          kv <- ssh_smem_load_i32_at 2 0 (oe_ks_bytes e) kboff ;;
          ko <- op1 "arith.index_cast" idx [(kv, i32t)] [] ;;
          ix_raw <- ib "arith.addi" (nth b_strip (oe_poffs e) (oe_c0 e)) ko ;;
          ix <- sel idx p ix_raw (oe_c0 e) ;;
          raw <- ssh_fload (otsc_b c) b_ty ix ;;
          sel f32t p raw (oe_zf e)
        else
          kboff <- ssh_idx_to_boff64 (oe_c4 e) kk_raw ;;
          kv <- ssh_smem_load_i32_at 2 0 (oe_ks_bytes e) kboff ;;
          ko <- op1 "arith.index_cast" idx [(kv, i32t)] [] ;;
          ix <- ib "arith.addi" (nth b_strip (oe_poffs e) (oe_c0 e)) ko ;;
          ssh_fload (otsc_b c) b_ty ix
    | None =>
        if BT then
          k0 <- imm "arith.muli" tile_k BK ;;
          i0 <- ib "arith.addi" (oe_bidx e) k0 ;;
          ix_raw <- imm "arith.addi" i0 ((j / BG) * BCR * Q + (j mod BG) * BKW) ;;
          if pred then
            bkbn <- otsc_compute_bk_bn c t ;;
            let '(bk, _) := bkbn in
            kb <- ib "arith.addi" k0 bk ;;
            kk <- imm "arith.addi" kb ((j mod BG) * BKW) ;;
            p <- cmp ULt idx kk (oe_kact e) ;;
            ix <- sel idx p ix_raw (oe_c0 e) ;;
            raw <- ssh_fload (otsc_b c) b_ty ix ;;
            sel f32t p raw (oe_zf e)
          else ssh_fload (otsc_b c) b_ty ix_raw
        else
          let b_row := j / BU in
          let b_strip := j mod BU in
          k0 <- imm "arith.muli" tile_k (BK * N) ;;
          i0 <- ib "arith.addi" (oe_bidx e) k0 ;;
          ix_raw <- imm "arith.addi" i0 (b_row * BQ * N + b_strip * BW) ;;
          if pred then
            bkbn <- otsc_compute_bk_bn c t ;;
            let '(bk, _) := bkbn in
            kt <- imm "arith.muli" tile_k BK ;;
            kb <- ib "arith.addi" kt bk ;;
            kk <- imm "arith.addi" kb (b_row * BQ) ;;
            p <- cmp ULt idx kk (oe_kact e) ;;
            ix <- sel idx p ix_raw (oe_c0 e) ;;
            raw <- ssh_fload (otsc_b c) b_ty ix ;;
            sel f32t p raw (oe_zf e)
          else ssh_fload (otsc_b c) b_ty ix_raw
    end.

(** Fetch an entire window into [NL] scalar [f32] regs, guarded uniformly by [guard]. *)
Definition otsc_fetch_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (guard tile_k : nat) : M (list nat) :=
  let NL := otsc_a_count t + otsc_b_count t in
  ru <- region (mmap (fun q => otsc_fetch_word c t e tile_k q false) (seq 0 NL)) ;;
  rv <- region (mmap (fun q => otsc_fetch_word c t e tile_k q true) (seq 0 NL)) ;;
  let '(us, tb) := ru in
  let '(vs, eb) := rv in
  outs <- mmap (fun _ => fresh) (seq 0 NL) ;;
  let brs := map (fun '((u, v), o) => mk_br_res u v o f32t) (combine (combine us vs) outs) in
  emit (AsyncBranchIfV (async_ssa guard) brs tb eb) ;;;
  ret outs.

(** Commit a slice of staged A words starting at index [q0] into SMEM slot [slot_a] in ONE batched [NvvmSmemStoreN]. *)
Definition otsc_store_a_batch_at (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_a : smem_slot_ref) (q0 : nat) (a_vals : list nat) : M unit :=
  let s := otsc_shape c in
  let BK := gt_bk t in
  let AP := otsc_a_pitch s t in
  let AS_STR := otsc_a_strip_stride s t in
  let AKW := otsc_akw t in
  let AU := otsc_au t in
  let AQ := otsc_aq t in
  let AT := gt_a_transposed (gt_operands s) in
  let ag := BK / AKW in
  let items := map (fun '(q, val) =>
    if AT then
      let a_row := q / AU in
      let a_strip := q mod AU in
      let base := (a_strip * AS_STR + a_row * AQ * AP) * 4 in
      let span := AQ * AP * 4 in
      (val, base, span, oe_as_loc64 e)
    else
      let r_pass := q / ag in
      let k_grp := q mod ag in
      let base := (r_pass * AS_STR + k_grp * AKW * AP) * 4 in
      let span := AKW * AP * 4 in
      (val, base, span, oe_as_loc64 e)) (combine (seq q0 (List.length a_vals)) a_vals) in
  otsc_smem_store_f32_batch slot_a items.

Definition otsc_store_a_batch (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_a : smem_slot_ref) (a_vals : list nat) : M unit :=
  otsc_store_a_batch_at c t e slot_a 0 a_vals.

(** Commit a slice of staged B words starting at index [j0] into SMEM slot [slot_b] in ONE batched [NvvmSmemStoreN]. *)
Definition otsc_store_b_batch_at (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_b : smem_slot_ref) (j0 : nat) (b_vals : list nat) : M unit :=
  let s := otsc_shape c in
  let BK := gt_bk t in
  let BP := otsc_b_pitch s t in
  let BS_STR := otsc_b_strip_stride s t in
  let BU := otsc_bu t in
  let BQ := otsc_bq t in
  let BG := otsc_bg t in
  let BKW := otsc_bkw t in
  let BT := gt_b_transposed (gt_operands s) in
  let items := map (fun '(j, val) =>
    if BT then
      let c_pass := j / BG in
      let k_grp := j mod BG in
      let base := (c_pass * BS_STR + k_grp * BKW * BP) * 4 in
      let span := BKW * BP * 4 in
      (val, base, span, oe_bs_loc64 e)
    else
      let b_row := j / BU in
      let b_strip := j mod BU in
      let base := (b_strip * BS_STR + b_row * BQ * BP) * 4 in
      let span := BQ * BP * 4 in
      (val, base, span, oe_bs_loc64 e)) (combine (seq j0 (List.length b_vals)) b_vals) in
  otsc_smem_store_f32_batch slot_b items.

Definition otsc_store_b_batch (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_b : smem_slot_ref) (b_vals : list nat) : M unit :=
  otsc_store_b_batch_at c t e slot_b 0 b_vals.

(** Constant-offset folding condition for SMEM fragment bases: when every
    fragment group [g in 0..TM/4-1] lands in the same SMEM strip as group 0,
    [fa_bases[g] = fa_bases[0] + g * LM * 16] folds into [cl_base] (0 extra regs). *)
Definition otsc_fa_fold (s : gt_shape) (t : gt_tile) : bool :=
  negb (otsc_a_swz8 s t) &&
  (Nat.leb (gt_bm t) (otsc_a_strip_w s t) ||
   (Nat.eqb (gt_wm t mod otsc_a_strip_w s t) 0 && Nat.leb (gt_tm t * gt_lm t) (otsc_a_strip_w s t))).

Definition otsc_fb_fold (s : gt_shape) (t : gt_tile) : bool :=
  negb (otsc_b_swz8 s t) &&
  (Nat.leb (gt_bn t) (otsc_b_strip_w s t) ||
   (Nat.eqb (gt_wn t mod otsc_b_strip_w s t) 0 && Nat.leb (gt_tn t * gt_ln t) (otsc_b_strip_w s t))).

(** Load A fragments ([first .. first+count-1] of [TM/4] groups of 4 [f32]s) at K position [src] from [slot_a].
    Uses constant [kspan = ab - max_kbase] across all [src] and [g] so LLVM hoists
    [minui(fb64, cap) & -16] out of the K-loop (0 [SEL]/[LOP3]/[LEA] per [LDS.128]!). *)
Definition otsc_load_a_frags (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_a : smem_slot_ref) (src first count : nat) : M (list nat) :=
  let s := otsc_shape c in
  let AP := otsc_a_pitch s t in
  let ab := otsc_a_bytes c in
  let fold := otsc_fa_fold s t in
  let use_sw := otsc_a_swz8 s t && Nat.leb 4 (src mod 8) in
  let max_kbase := (gt_bk t - 1) * AP * 4 + (if fold then (gt_tm t / 4 - 1) * gt_lm t * 16 else 0) in
  let kspan := ab - max_kbase in
  gs <- mmap (fun g =>
    let fb64_raw := nth (if fold then 0 else g) (oe_fa_bases e) (oe_c0 e) in
    fb64 <- (if use_sw then c16 <- kconst i64t 16%Z ;; bin "arith.xori" i64t fb64_raw c16 else ret fb64_raw) ;;
    let kbase := src * AP * 4 + (if fold then g * gt_lm t * 16 else 0) in
    vs <- otsc_smem_vecload4_at slot_a kbase kspan fb64 ;;
    let '(v0, v1, v2, v3) := vs in
    ret [v0; v1; v2; v3]) (seq first count) ;;
  ret (concat gs).

(** Load B fragments ([first .. first+count-1] of [TN/4] groups of 4 [f32]s) at K position [src] from [slot_b].
    Uses constant [kspan = bb - max_kbase] across all [src] and [g] so LLVM hoists
    [minui(fb64, cap) & -16] out of the K-loop. *)
Definition otsc_load_b_frags_at (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_b : smem_slot_ref) (src first count : nat) : M (list nat) :=
  let s := otsc_shape c in
  let BP := otsc_b_pitch s t in
  let bb := otsc_b_bytes c in
  let fold := otsc_fb_fold s t in
  let use_sw := otsc_b_swz8 s t && Nat.leb 4 (src mod 8) in
  let max_kbase := (gt_bk t - 1) * BP * 4 + (if fold then (gt_tn t / 4 - 1) * gt_ln t * 16 else 0) in
  let kspan := bb - max_kbase in
  gs <- mmap (fun g =>
    let fb64_raw := nth (if fold then 0 else g) (oe_fb_bases e) (oe_c0 e) in
    fb64 <- (if use_sw then c16 <- kconst i64t 16%Z ;; bin "arith.xori" i64t fb64_raw c16 else ret fb64_raw) ;;
    let kbase := src * BP * 4 + (if fold then g * gt_ln t * 16 else 0) in
    vs <- otsc_smem_vecload4_at slot_b kbase kspan fb64 ;;
    let '(v0, v1, v2, v3) := vs in
    ret [v0; v1; v2; v3]) (seq first count) ;;
  ret (concat gs).

Definition otsc_load_b_frags (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (slot_b : smem_slot_ref) (src : nat) : M (list nat) :=
  otsc_load_b_frags_at c t e slot_b src 0 (gt_tn t / 4).

(** Stream A fragments 4 at a time against loaded B fragments for one K position [src]. *)
Definition otsc_accum_kstep (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_a slot_b : smem_slot_ref) (src : nat) (accs : list nat) : M (list nat) :=
  let TN := gt_tn t in
  let ng := gt_tm t / 4 in
  let arith := gt_arith (otsc_shape c) in
  bf <- otsc_load_b_frags c t e slot_b src ;;
  groups <- mmap (fun g =>
    a4 <- otsc_load_a_frags c t e slot_a src g 1 ;;
    mmap (fun q =>
      let a := nth (q / TN - 4 * g) a4 (oe_zf e) in
      let b := nth (q mod TN) bf (oe_zf e) in
      let cur := nth q accs (oe_zf e) in
      otsc_step_f32 arith a b cur) (seq (4 * g * TN) (4 * TN))) (seq 0 ng) ;;
  ret (concat groups).

(** Accumulate slice [first .. first+count-1] of the [TM * TN] outer product. *)
Definition otsc_accum_slice (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (frags accs : list nat) (first count : nat) : M (list nat) :=
  let TM := gt_tm t in
  let TN := gt_tn t in
  let arith := gt_arith (otsc_shape c) in
  mmap (fun q =>
    let a := nth (q / TN) frags (oe_zf e) in
    let b := nth (TM + q mod TN) frags (oe_zf e) in
    let cur := nth q accs (oe_zf e) in
    otsc_step_f32 arith a b cur) (seq first count).

(** Fetch a subset [qs] of staged words for [next_tile] under block-uniform
    [fetch_full] (unguarded when [next_tile < full], guarded otherwise; avoids
    LLVM equality-propagation LICM hoisting of 16 guarded pointers). *)
Definition otsc_fetch_slice (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (next_tile fetch_full : nat) (allow_tail : bool) (qs : list nat)
    : M (list nat) :=
  match qs with
  | [] => ret []
  | _ =>
      let m := List.length qs in
      rf <- region (mmap (fun q => otsc_fetch_word c t e next_tile q false) qs) ;;
      re <- region (
        if allow_tail then mmap (fun q => otsc_fetch_word c t e next_tile q true) qs
        else ret (repeat (oe_zf e) m)
      ) ;;
      let '(fs, fb) := rf in
      let '(es, eb) := re in
      outs <- mmap (fun _ => fresh) (seq 0 m) ;;
      let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine fs es) outs) in
      emit (AsyncBranchIfV (async_ssa fetch_full) brs fb eb) ;;;
      ret outs
  end.

(** Fetch and immediately commit A (or B) of window [tile_k] into [slot] inside
    a void [AsyncBranchIf] (zero [scf.yield] merge registers; keeps A and B
    live ranges completely disjoint). *)
Definition otsc_fetch_and_store_a (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_a : smem_slot_ref) (tile_k guard : nat) (allow_tail : bool) : M unit :=
  let ACOUNT := otsc_a_count t in
  rt <- region (
    fa <- mmap (fun q => otsc_fetch_word c t e tile_k q false) (seq 0 ACOUNT) ;;
    otsc_store_a_batch c t e slot_a fa
  ) ;;
  re <- region (
    if allow_tail then
      fa <- mmap (fun q => otsc_fetch_word c t e tile_k q true) (seq 0 ACOUNT) ;;
      otsc_store_a_batch c t e slot_a fa
    else
      otsc_store_a_batch c t e slot_a (repeat (oe_zf e) ACOUNT)
  ) ;;
  emit (AsyncBranchIf (async_ssa guard) (snd rt) (Some (snd re))).

Definition otsc_fetch_and_store_b (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_b : smem_slot_ref) (tile_k guard : nat) (allow_tail : bool) : M unit :=
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  rt <- region (
    fb <- mmap (fun q => otsc_fetch_word c t e tile_k q false) (seq ACOUNT BCOUNT) ;;
    otsc_store_b_batch c t e slot_b fb
  ) ;;
  re <- region (
    if allow_tail then
      fb <- mmap (fun q => otsc_fetch_word c t e tile_k q true) (seq ACOUNT BCOUNT) ;;
      otsc_store_b_batch c t e slot_b fb
    else
      otsc_store_b_batch c t e slot_b (repeat (oe_zf e) BCOUNT)
  ) ;;
  emit (AsyncBranchIf (async_ssa guard) (snd rt) (Some (snd re))).

Definition otsc_fetch_and_store_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_a slot_b : smem_slot_ref) (tile_k guard : nat) (allow_tail : bool) : M unit :=
  otsc_fetch_and_store_a c t e slot_a tile_k guard allow_tail ;;;
  otsc_fetch_and_store_b c t e slot_b tile_k guard allow_tail.

(** One K-window reading [(cur_a, cur_b)] and, according to [mode], overlapping
    the next-window A prefetch across [0 .. BK/2-1] and B prefetch across
    [BK/2 .. BK-1] directly into [(nxt_a, nxt_b)] with a SINGLE [gpu.barrier],
    ZERO [scf.if] branches, and ZERO loop-carried [held] registers. *)
(** Fetch a slice of B words ([j0 .. j0+cnt-1] for GEMM, or rows [j0/BU .. (j0+cnt)/BU-1] for Conv). *)
Definition otsc_fetch_b_slice (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (tile_k j0 cnt : nat) (pred : bool) : M (list nat) :=
  let BK := gt_bk t in
  let ACOUNT := otsc_a_count t in
  let BU := otsc_bu t in
  let BQ := otsc_bq t in
  let b_ty := ssh_f32_memref_ty (otsc_b_ext c) in
  match otsc_conv c with
  | Some _ =>
      let r0 := j0 / BU in
      let n_rows := cnt / BU in
      kt <- imm "arith.muli" tile_k BK ;;
      kb <- ib "arith.addi" kt (oe_bk e) ;;
      if pred then
        rows <- mmap (fun b_row =>
          kk_raw <- imm "arith.addi" kb (b_row * BQ) ;;
          p <- cmp ULt idx kk_raw (oe_kact e) ;;
          kk <- sel idx p kk_raw (oe_c0 e) ;;
          kboff <- ssh_idx_to_boff64 (oe_c4 e) kk ;;
          kv <- ssh_smem_load_i32_at 2 0 (oe_ks_bytes e) kboff ;;
          ko <- op1 "arith.index_cast" idx [(kv, i32t)] [] ;;
          mmap (fun b_strip =>
            ix_raw <- ib "arith.addi" (nth b_strip (oe_poffs e) (oe_c0 e)) ko ;;
            ix <- sel idx p ix_raw (oe_c0 e) ;;
            raw <- ssh_fload (otsc_b c) b_ty ix ;;
            sel f32t p raw (oe_zf e)) (seq 0 BU)
        ) (seq r0 n_rows) ;;
        ret (concat rows)
      else
        kboff_base <- ssh_idx_to_boff64 (oe_c4 e) kb ;;
        let max_off := (r0 + n_rows - 1) * BQ * 4 in
        let ks_span := oe_ks_bytes e - max_off in
        rows <- mmap (fun b_row =>
          kv <- (if Nat.leb 4 ks_span then
                   ssh_smem_load_i32_at 2 (b_row * BQ * 4) ks_span kboff_base
                 else
                   kk_raw <- imm "arith.addi" kb (b_row * BQ) ;;
                   kboff <- ssh_idx_to_boff64 (oe_c4 e) kk_raw ;;
                   ssh_smem_load_i32_at 2 0 (oe_ks_bytes e) kboff) ;;
          ko <- op1 "arith.index_cast" idx [(kv, i32t)] [] ;;
          mmap (fun b_strip =>
            ix <- ib "arith.addi" (nth b_strip (oe_poffs e) (oe_c0 e)) ko ;;
            ssh_fload (otsc_b c) b_ty ix) (seq 0 BU)
        ) (seq r0 n_rows) ;;
        ret (concat rows)
  | None =>
      mmap (fun q => otsc_fetch_word c t e tile_k q pred) (seq (ACOUNT + j0) cnt)
  end.

Definition otsc_fetch_b_batch (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (tile_k : nat) (pred : bool) : M (list nat) :=
  otsc_fetch_b_slice c t e tile_k 0 (otsc_b_count t) pred.

(** Recompute tile and thread output origins from [(bid, tid)] (keeps [row0, col0, rowb, colb]
    out of K-loop registers). *)
Definition otsc_tile_coords (c : otsc_cfg) (t : gt_tile) (bid_local row_offset : nat)
    : M (nat * nat * nat * nat) :=
  let s := otsc_shape c in
  let BM := gt_bm t in
  let BN := gt_bn t in
  let M_cap := gt_rows_cap s in
  let N := gt_columns s in
  coords <- (if otsc_group_m c then
               let span := tm_group * gt_tiles_n s t in
               grp <- imm "arith.divui" bid_local span ;;
               gslot <- imm "arith.remui" bid_local span ;;
               frow <- imm "arith.muli" grp tm_group ;;
               roff <- imm "arith.remui" gslot tm_group ;;
               tr <- ib "arith.addi" frow roff ;;
               tc <- imm "arith.divui" gslot tm_group ;;
               ret (tr, tc)
             else
               tr <- imm "arith.divui" bid_local (gt_tiles_n s t) ;;
               tc <- imm "arith.remui" bid_local (gt_tiles_n s t) ;;
               ret (tr, tc)) ;;
  let '(trow, tcol) := coords in
  row0_rel <- imm "arith.muli" trow BM ;;
  row0 <- (if Nat.eqb row_offset 0 then ret row0_rel else imm "arith.addi" row0_rel row_offset) ;;
  col0 <- imm "arith.muli" tcol BN ;;
  rowb <- imm "arith.minui" row0 (M_cap - BM) ;;
  colb <- imm "arith.minui" col0 (N - BN) ;;
  ret (row0, col0, rowb, colb).

(** Hoisted guarded tail fetch for A: emits one K-group at a time so at most ONE
    predicate and ONE selected base index [b = sel idx p i0 c0] are live at once
    (zero extra register pressure while cutting tail [SEL]/[LEA]/[LEA.HI.X] by ~8x!). *)
Definition otsc_fetch_tail_a (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (tile_k : nat) : M (list nat) :=
  let ACOUNT := otsc_a_count t in
  let s := otsc_shape c in
  let o := gt_operands s in
  let BK := gt_bk t in
  let P := gt_pitch s in
  let AKW := otsc_akw t in
  let APR := otsc_apr t in
  let AW := otsc_aw t in
  let AQ := otsc_aq t in
  let AU := otsc_au t in
  let a_ty := ssh_f32_memref_ty (otsc_a_ext c) in
  akar <- otsc_compute_ak_ar c t ;;
  let '(ak, _) := akar in
  if gt_a_transposed o then
    k0 <- imm "arith.muli" tile_k (BK * P) ;;
    i0 <- ib "arith.addi" (oe_aidx e) k0 ;;
    kt <- imm "arith.muli" tile_k BK ;;
    ka <- ib "arith.addi" kt ak ;;
    let nr := ACOUNT / AU in
    let max_off := (nr - 1) * AQ * P + (AU - 1) * AW in
    let can_hoist := Nat.leb 2 AU && Z.ltb (Z.of_N (nvvm_bin max_off max_off)) (otsc_a_ext c) in
    rows <- mmap (fun r =>
      kk <- imm "arith.addi" ka (r * AQ) ;;
      p <- cmp ULt idx kk (oe_kact e) ;;
      if can_hoist then
        b <- sel idx p i0 (oe_c0 e) ;;
        mmap (fun u =>
          ix <- imm "arith.addi" b (r * AQ * P + u * AW) ;;
          raw <- ssh_fload (otsc_a c) a_ty ix ;;
          sel f32t p raw (oe_zf e)) (seq 0 AU)
      else
        mmap (fun u =>
          ix_raw <- imm "arith.addi" i0 (r * AQ * P + u * AW) ;;
          ix <- sel idx p ix_raw (oe_c0 e) ;;
          raw <- ssh_fload (otsc_a c) a_ty ix ;;
          sel f32t p raw (oe_zf e)) (seq 0 AU)) (seq 0 nr) ;;
    ret (concat rows)
  else
    let ag := BK / AKW in
    let n_rows := ACOUNT / ag in
    let max_off := (n_rows - 1) * APR * P + (ag - 1) * AKW in
    let can_hoist := Nat.leb 2 n_rows && Z.ltb (Z.of_N (nvvm_bin max_off max_off)) (otsc_a_ext c) in
    k0 <- imm "arith.muli" tile_k BK ;;
    i0 <- ib "arith.addi" (oe_aidx e) k0 ;;
    ka <- ib "arith.addi" k0 ak ;;
    by_grp <- mmap (fun g =>
      kk <- imm "arith.addi" ka (g * AKW) ;;
      p <- cmp ULt idx kk (oe_kact e) ;;
      if can_hoist then
        b <- sel idx p i0 (oe_c0 e) ;;
        mmap (fun r =>
          ix <- imm "arith.addi" b (r * APR * P + g * AKW) ;;
          raw <- ssh_fload (otsc_a c) a_ty ix ;;
          sel f32t p raw (oe_zf e)) (seq 0 n_rows)
      else
        mmap (fun r =>
          ix_raw <- imm "arith.addi" i0 (r * APR * P + g * AKW) ;;
          ix <- sel idx p ix_raw (oe_c0 e) ;;
          raw <- ssh_fload (otsc_a c) a_ty ix ;;
          sel f32t p raw (oe_zf e)) (seq 0 n_rows)) (seq 0 ag) ;;
    ret (map (fun q => nth (q / ag) (nth (q mod ag) by_grp []) (oe_zf e)) (seq 0 ACOUNT)).

(** Hoisted guarded tail fetch for B (one K-group at a time). *)
Definition otsc_fetch_tail_b (c : otsc_cfg) (t : gt_tile) (e : otsc_env) (tile_k : nat) : M (list nat) :=
  match otsc_conv c with
  | Some _ => otsc_fetch_b_batch c t e tile_k true
  | None =>
      let s := otsc_shape c in
      let o := gt_operands s in
      let BK := gt_bk t in
      let N := gt_columns s in
      let Q := gt_b_pitch o in
      let BCOUNT := otsc_b_count t in
      let BW := otsc_bw t in
      let BQ := otsc_bq t in
      let BU := otsc_bu t in
      let BKW := otsc_bkw t in
      let BCR := otsc_bcr t in
      let BG := otsc_bg t in
      let b_ty := ssh_f32_memref_ty (otsc_b_ext c) in
      bkbn <- otsc_compute_bk_bn c t ;;
      let '(bk, _) := bkbn in
      if gt_b_transposed o then
        let n_rows := BCOUNT / BG in
        let max_off := (n_rows - 1) * BCR * Q + (BG - 1) * BKW in
        let can_hoist := Nat.leb 2 n_rows && Z.ltb (Z.of_N (nvvm_bin max_off max_off)) (otsc_b_ext c) in
        k0 <- imm "arith.muli" tile_k BK ;;
        i0 <- ib "arith.addi" (oe_bidx e) k0 ;;
        kb <- ib "arith.addi" k0 bk ;;
        by_grp <- mmap (fun g =>
          kk <- imm "arith.addi" kb (g * BKW) ;;
          p <- cmp ULt idx kk (oe_kact e) ;;
          if can_hoist then
            b <- sel idx p i0 (oe_c0 e) ;;
            mmap (fun r =>
              ix <- imm "arith.addi" b (r * BCR * Q + g * BKW) ;;
              raw <- ssh_fload (otsc_b c) b_ty ix ;;
              sel f32t p raw (oe_zf e)) (seq 0 n_rows)
          else
            mmap (fun r =>
              ix_raw <- imm "arith.addi" i0 (r * BCR * Q + g * BKW) ;;
              ix <- sel idx p ix_raw (oe_c0 e) ;;
              raw <- ssh_fload (otsc_b c) b_ty ix ;;
              sel f32t p raw (oe_zf e)) (seq 0 n_rows)) (seq 0 BG) ;;
        ret (map (fun j => nth (j / BG) (nth (j mod BG) by_grp []) (oe_zf e)) (seq 0 BCOUNT))
      else
        k0 <- imm "arith.muli" tile_k (BK * N) ;;
        i0 <- ib "arith.addi" (oe_bidx e) k0 ;;
        kt <- imm "arith.muli" tile_k BK ;;
        kb <- ib "arith.addi" kt bk ;;
        let nr := BCOUNT / BU in
        let max_off := (nr - 1) * BQ * N + (BU - 1) * BW in
        let can_hoist := Nat.leb 2 BU && Z.ltb (Z.of_N (nvvm_bin max_off max_off)) (otsc_b_ext c) in
        rows <- mmap (fun r =>
          kk <- imm "arith.addi" kb (r * BQ) ;;
          p <- cmp ULt idx kk (oe_kact e) ;;
          if can_hoist then
            b <- sel idx p i0 (oe_c0 e) ;;
            mmap (fun u =>
              ix <- imm "arith.addi" b (r * BQ * N + u * BW) ;;
              raw <- ssh_fload (otsc_b c) b_ty ix ;;
              sel f32t p raw (oe_zf e)) (seq 0 BU)
          else
            mmap (fun u =>
              ix_raw <- imm "arith.addi" i0 (r * BQ * N + u * BW) ;;
              ix <- sel idx p ix_raw (oe_c0 e) ;;
              raw <- ssh_fload (otsc_b c) b_ty ix ;;
              sel f32t p raw (oe_zf e)) (seq 0 BU)) (seq 0 nr) ;;
        ret (concat rows)
  end.

Definition otsc_stage_tail_ab (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (wr_a wr_b : smem_slot_ref) : M unit :=
  fa <- otsc_fetch_tail_a c t e (oe_full e) ;;
  otsc_store_a_batch c t e wr_a fa ;;;
  fb <- otsc_fetch_tail_b c t e (oe_full e) ;;
  otsc_store_b_batch c t e wr_b fb.

(** Split [0 .. total-1] into contiguous [(start, len)] chunks of size at most [chunk]. *)
Fixpoint otsc_chunks_aux (fuel start rem chunk : nat) : list (nat * nat) :=
  match fuel, rem with
  | 0, _ | _, 0 => []
  | S fuel', _ =>
      let len := Nat.min rem chunk in
      (start, len) :: otsc_chunks_aux fuel' (start + len) (rem - len) chunk
  end.

Definition otsc_chunks (total chunk : nat) : list (nat * nat) :=
  let ch := Nat.max 1 chunk in
  otsc_chunks_aux total 0 total ch.

(** Load all A and B fragments ([TM + TN] [f32]s via [LDS.128]) at K position [src]. *)
Definition otsc_load_kstep (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_a slot_b : smem_slot_ref) (src : nat) : M (list nat) :=
  af <- otsc_load_a_frags c t e slot_a src 0 (gt_tm t / 4) ;;
  bf <- otsc_load_b_frags c t e slot_b src ;;
  ret (af ++ bf).

(** Compact [AsyncFor] compute loop over [0 .. BK] reading [(cur_a, cur_b)].
    Used at [rfin] (where [w = []]) for large [BK] on [NT = 256] or large-[NL] Conv
    so [ptxas] never hoists 16 K-steps of [LDS.128] into 192 live registers and spills! *)
Definition otsc_accum_loop (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b : smem_slot_ref) (acc0 : list nat) : M (list nat) :=
  let s := otsc_shape c in
  let BK := gt_bk t in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let NA := TM * TN in
  let AP := otsc_a_pitch s t in
  let BP := otsc_b_pitch s t in
  let ab := otsc_a_bytes c in
  let bb := otsc_b_bytes c in
  let fold_a := otsc_fa_fold s t in
  let fold_b := otsc_fb_fold s t in
  let swz_a := otsc_a_swz8 s t in
  let swz_b := otsc_b_swz8 s t in
  let max_ka := if fold_a then (TM / 4 - 1) * gt_lm t * 16 else 0 in
  let max_kb := if fold_b then (TN / 4 - 1) * gt_ln t * 16 else 0 in
  let kspan_a := ab - max_ka in
  let kspan_b := bb - max_kb in
  acc_ids <- mmap (fun _ => fresh) (seq 0 NA) ;;
  out_ids <- mmap (fun _ => fresh) (seq 0 NA) ;;
  kv <- fresh ;;
  c_bk <- kidx BK ;;
  rt <- region (
    tka_i <- imm "arith.muli" kv (AP * 4) ;;
    tka <- icast tka_i i64t ;;
    tkb_i <- imm "arith.muli" kv (BP * 4) ;;
    tkb <- icast tkb_i i64t ;;
    sw_mask <- (if swz_a || swz_b then
                  km8 <- imm "arith.remui" kv 8 ;;
                  use_sw <- cmp UGe idx km8 (oe_c4 e) ;;
                  c16 <- kconst i64t 16%Z ;;
                  c0_64 <- kconst i64t 0%Z ;;
                  sel i64t use_sw c16 c0_64
                else ret (oe_c0 e)) ;;
    af <- mmap (fun g =>
      let fb64_raw := nth (if fold_a then 0 else g) (oe_fa_bases e) (oe_c0 e) in
      fb64 <- (if swz_a then bin "arith.xori" i64t fb64_raw sw_mask else ret fb64_raw) ;;
      let kbase := if fold_a then g * gt_lm t * 16 else 0 in
      off64 <- bin "arith.addi" i64t fb64 tka ;;
      vs <- otsc_smem_vecload4_at cur_a kbase kspan_a off64 ;;
      let '(v0, v1, v2, v3) := vs in
      ret [v0; v1; v2; v3]) (seq 0 (TM / 4)) ;;
    bf <- mmap (fun g =>
      let fb64_raw := nth (if fold_b then 0 else g) (oe_fb_bases e) (oe_c0 e) in
      fb64 <- (if swz_b then bin "arith.xori" i64t fb64_raw sw_mask else ret fb64_raw) ;;
      let kbase := if fold_b then g * gt_ln t * 16 else 0 in
      off64 <- bin "arith.addi" i64t fb64 tkb ;;
      vs <- otsc_smem_vecload4_at cur_b kbase kspan_b off64 ;;
      let '(v0, v1, v2, v3) := vs in
      ret [v0; v1; v2; v3]) (seq 0 (TN / 4)) ;;
    otsc_accum_slice c t e (concat af ++ concat bf) acc_ids 0 NA
  ) ;;
  let '(next_accs, body) := rt in
  let iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                   (combine (combine (combine acc_ids acc0) next_accs) out_ids) in
  emit (AsyncFor (async_ssa kv) "%c0"%string (async_ssa c_bk) "%c1"%string iargs body) ;;;
  ret out_ids.

(** Unrolled compute over all [BK] K-steps using preloaded [kk=0] fragments [ab0_in]
    so [m_ab0] remains live out of the main loop and [ptxas] preserves post-[BAR] [LDS.128]. *)
Definition otsc_accum_window_preload (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b : smem_slot_ref) (acc0 ab0_in : list nat) : M (list nat) :=
  let BK := gt_bk t in
  let NA := gt_tm t * gt_tn t in
  if Nat.eqb BK 0 then ret acc0
  else
    let fix step_k (k : nat) (cur_ab cur_acc : list nat) : M (list nat) :=
      match k with
      | 0 => ret cur_acc
      | S rem' =>
          let kk := BK - k in
          nxt_ab <- (if Nat.ltb (kk + 1) BK then
                       otsc_load_kstep c t e cur_a cur_b (kk + 1)
                     else ret []) ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          step_k rem' nxt_ab nxt_acc
      end in
    step_k BK ab0_in acc0.

(** Unrolled compute over all [BK] K-steps reading [(cur_a, cur_b)]. *)
Definition otsc_accum_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b : smem_slot_ref) (acc0 : list nat) : M (list nat) :=
  let BK := gt_bk t in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let NA := TM * TN in
  if Nat.eqb BK 0 then ret acc0
  else if Nat.leb (TM + TN) 12 && Nat.ltb (gt_threads t) 256 &&
          negb (otsc_use_1stage c && Nat.leb (otsc_a_count t + otsc_b_count t) 24) then
    ab0 <- otsc_load_kstep c t e cur_a cur_b 0 ;;
    let fix step_k (k : nat) (cur_ab cur_acc : list nat) : M (list nat) :=
      match k with
      | 0 => ret cur_acc
      | S rem' =>
          let kk := BK - k in
          nxt_ab <- (if Nat.ltb (kk + 1) BK then
                       otsc_load_kstep c t e cur_a cur_b (kk + 1)
                     else ret []) ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          step_k rem' nxt_ab nxt_acc
      end in
    step_k BK ab0 acc0
  else
    let fix step_k (k : nat) (cur_acc : list nat) : M (list nat) :=
      match k with
      | 0 => ret cur_acc
      | S rem' =>
          let kk := BK - k in
          nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
          step_k rem' nxt_acc
      end in
    step_k BK acc0.

(** Final-window compute (always called with [w = []]): uses compact [otsc_accum_loop]
    when [BK >= 8] and either [NT >= 256] or large-[NL] Conv so cold epilogue never spills! *)
Definition otsc_accum_final (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b : smem_slot_ref) (acc0 : list nat) : M (list nat) :=
  if Nat.leb 8 (gt_bk t) &&
     (Nat.leb 256 (gt_threads t) ||
      match otsc_conv c with Some _ => Nat.ltb 24 (otsc_a_count t + otsc_b_count t) | None => false end) then
    otsc_accum_loop c t e cur_a cur_b acc0
  else
    otsc_accum_window c t e cur_a cur_b acc0.

(** 3-stage software-pipelined K-window with preloaded [kk=0] fragments carried across
    the back-edge (for [NT >= 256, NA >= 64, BK >= 3] GEMM):
    - [kk = 0]: [STS A] + early [LDG A] + [LDS(1)] + [FFMA(0)] (using carried [ab0_in],
      so [FFMA(0)] starts on cycle 0 and hides all [STS]/[LDG] stalls!).
    - [kk = 1]: [STS B] + remaining [LDG A] + early [LDG B] + [LDS(2)] + [FFMA(1)].
    - [kk = 2]: remaining [LDG B] + [LDS(3)] + [FFMA(2)].
    - [kk = BK - 1]: [BAR.SYNC] -> [LDS(next kk=0)] from [(nxt_a, nxt_b)] -> [FFMA(BK-1)]
      (64 FFMAs after [BAR.SYNC] completely hide [LDS(next kk=0)] latency!). *)
Definition otsc_pipe_window_preload (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b nxt_a nxt_b : smem_slot_ref)
    (next_tile : nat) (acc0 ha_in hb_in ab0_in : list nat)
    : M (list nat * list nat * list nat * list nat) :=
  let BK := gt_bk t in
  let NA := gt_tm t * gt_tn t in
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  let NL := ACOUNT + BCOUNT in
  let LDE := Nat.min 3 BK in
  let a_qs (kk : nat) : list nat :=
    filter (fun q => Nat.eqb ((q * LDE) / NL) kk) (seq 0 ACOUNT) in
  let b_qs (kk : nat) : list nat :=
    filter (fun j => Nat.eqb (((ACOUNT + j) * LDE) / NL) kk) (seq 0 BCOUNT) in
  let fix step_k (k : nat) (cur_ab cur_acc fa_acc fb_acc : list nat)
      : M (list nat * list nat * list nat * list nat) :=
    match k with
    | 0 => ret (cur_acc, fa_acc, fb_acc, cur_ab)
    | S rem' =>
        let kk := BK - k in
        (if Nat.eqb kk 0 then otsc_store_a_batch c t e nxt_a ha_in else ret tt) ;;;
        (if Nat.eqb kk 1 then otsc_store_b_batch c t e nxt_b hb_in else ret tt) ;;;
        fas <- mmap (fun q => otsc_fetch_word c t e next_tile q false) (a_qs kk) ;;
        fbs <- mmap (fun j => otsc_fetch_word c t e next_tile (ACOUNT + j) false) (b_qs kk) ;;
        if Nat.ltb (kk + 1) BK then
          nxt_ab <- otsc_load_kstep c t e cur_a cur_b (kk + 1) ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          step_k rem' nxt_ab nxt_acc (fa_acc ++ fas) (fb_acc ++ fbs)
        else
          emit (AsyncBarrier 0%N) ;;;
          nxt_ab0 <- otsc_load_kstep c t e nxt_a nxt_b 0 ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          ret (nxt_acc, fa_acc ++ fas, fb_acc ++ fbs, nxt_ab0)
    end in
  step_k BK ab0_in acc0 [] [].

(** 3-stage software-pipelined K-window (2-stage ping-pong). *)
Definition otsc_pipe_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b nxt_a nxt_b : smem_slot_ref)
    (next_tile : nat) (acc0 ha_in hb_in : list nat)
    : M (list nat * list nat * list nat) :=
  let BK := gt_bk t in
  let NA := gt_tm t * gt_tn t in
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  let big_b := Nat.leb 16 BCOUNT in
  let big_a := Nat.leb 16 ACOUNT in
  let tight_nt := Nat.leb 256 (gt_threads t) && Nat.leb 3 BK && Nat.leb 64 NA in
  let a_st_k := 0 in
  let b_st_k := if big_b then 0 else if Nat.leb 2 BK then 1 else 0 in
  let ld_start := if (big_b || big_a || tight_nt) && Nat.leb 3 BK then 1 else 0 in
  let a_ch := otsc_chunks ACOUNT 8 in
  let b_step := match otsc_conv c with Some _ => otsc_bu t | None => 8 end in
  let b_ch := otsc_chunks BCOUNT b_step in
  let na := List.length a_ch in
  let nb := List.length b_ch in
  let last_k := BK - 1 in
  let a_at (kk : nat) : list (nat * nat) :=
    map snd (filter (fun '(idx, _) =>
      let slot := ld_start + idx in
      if Nat.eqb kk last_k then Nat.leb last_k slot else Nat.eqb slot kk)
      (combine (seq 0 na) a_ch)) in
  let b_at (kk : nat) : list (nat * nat) :=
    map snd (filter (fun '(idx, _) =>
      let slot := ld_start + na + idx in
      if Nat.eqb kk last_k then Nat.leb last_k slot else Nat.eqb slot kk)
      (combine (seq 0 nb) b_ch)) in
  if Nat.eqb BK 0 then
    emit (AsyncBarrier 0%N) ;;; ret (acc0, [], [])
  else if (Nat.leb (gt_tm t + gt_tn t) 12 && Nat.ltb (gt_threads t) 256) || tight_nt then
    ab0 <- otsc_load_kstep c t e cur_a cur_b 0 ;;
    let fix step_k (k : nat) (cur_ab cur_acc fa_acc fb_acc : list nat)
        : M (list nat * list nat * list nat) :=
      match k with
      | 0 => emit (AsyncBarrier 0%N) ;;; ret (cur_acc, fa_acc, fb_acc)
      | S rem' =>
          let kk := BK - k in
          (if Nat.eqb kk a_st_k then otsc_store_a_batch c t e nxt_a ha_in else ret tt) ;;;
          (if Nat.eqb kk b_st_k then otsc_store_b_batch c t e nxt_b hb_in else ret tt) ;;;
          fas <- mmap (fun '(q0, len) =>
            mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq q0 len)) (a_at kk) ;;
          fbs <- mmap (fun '(j0, len) =>
            otsc_fetch_b_slice c t e next_tile j0 len false) (b_at kk) ;;
          nxt_ab <- (if Nat.ltb (kk + 1) BK then
                       otsc_load_kstep c t e cur_a cur_b (kk + 1)
                     else ret []) ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          step_k rem' nxt_ab nxt_acc (fa_acc ++ concat fas) (fb_acc ++ concat fbs)
      end in
    step_k BK ab0 acc0 [] []
  else
    let fix step_k (k : nat) (cur_acc fa_acc fb_acc : list nat)
        : M (list nat * list nat * list nat) :=
      match k with
      | 0 => emit (AsyncBarrier 0%N) ;;; ret (cur_acc, fa_acc, fb_acc)
      | S rem' =>
          let kk := BK - k in
          (if Nat.eqb kk a_st_k then otsc_store_a_batch c t e nxt_a ha_in else ret tt) ;;;
          (if Nat.eqb kk b_st_k then otsc_store_b_batch c t e nxt_b hb_in else ret tt) ;;;
          if tight_nt then
            nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
            fas <- mmap (fun '(q0, len) =>
              mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq q0 len)) (a_at kk) ;;
            fbs <- mmap (fun '(j0, len) =>
              otsc_fetch_b_slice c t e next_tile j0 len false) (b_at kk) ;;
            step_k rem' nxt_acc (fa_acc ++ concat fas) (fb_acc ++ concat fbs)
          else
            fas <- mmap (fun '(q0, len) =>
              mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq q0 len)) (a_at kk) ;;
            fbs <- mmap (fun '(j0, len) =>
              otsc_fetch_b_slice c t e next_tile j0 len false) (b_at kk) ;;
            nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
            step_k rem' nxt_acc (fa_acc ++ concat fas) (fb_acc ++ concat fbs)
      end in
    step_k BK acc0 [] [].

(** 1-stage 3-stage-held K-window (for single-warp CTAs where [BAR.SYNC] is zero-cost and
    halving SMEM unlocks A100's 92 KiB L1 cache carveout):
    computes [BK] steps reading [(cur_a, cur_b)] while overlapping [GLD(next_tile)] chunks,
    [BAR], commits [ha_in/hb_in -> (cur_a, cur_b)], [BAR]. *)
Definition otsc_pipe1_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b : smem_slot_ref)
    (next_tile : nat) (acc0 ha_in hb_in : list nat)
    : M (list nat * list nat * list nat) :=
  let BK := gt_bk t in
  let NA := gt_tm t * gt_tn t in
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  let a_ch := otsc_chunks ACOUNT 8 in
  let b_step := match otsc_conv c with Some _ => otsc_bu t | None => 8 end in
  let b_ch := otsc_chunks BCOUNT b_step in
  let na := List.length a_ch in
  let nb := List.length b_ch in
  let last_k := BK - 1 in
  let a_at (kk : nat) : list (nat * nat) :=
    map snd (filter (fun '(idx, _) =>
      if Nat.eqb kk last_k then Nat.leb last_k idx else Nat.eqb idx kk)
      (combine (seq 0 na) a_ch)) in
  let b_at (kk : nat) : list (nat * nat) :=
    map snd (filter (fun '(idx, _) =>
      let slot := na + idx in
      if Nat.eqb kk last_k then Nat.leb last_k slot else Nat.eqb slot kk)
      (combine (seq 0 nb) b_ch)) in
  if Nat.eqb BK 0 then
    emit (AsyncBarrier 0%N) ;;;
    otsc_store_a_batch c t e cur_a ha_in ;;;
    otsc_store_b_batch c t e cur_b hb_in ;;;
    emit (AsyncBarrier 0%N) ;;;
    ret (acc0, [], [])
  else if Nat.leb (ACOUNT + BCOUNT) 24 then
    let fix step_k (k : nat) (cur_acc fa_acc fb_acc : list nat)
        : M (list nat * list nat * list nat) :=
      match k with
      | 0 =>
          emit (AsyncBarrier 0%N) ;;;
          otsc_store_a_batch c t e cur_a ha_in ;;;
          otsc_store_b_batch c t e cur_b hb_in ;;;
          emit (AsyncBarrier 0%N) ;;;
          ret (cur_acc, fa_acc, fb_acc)
      | S rem' =>
          let kk := BK - k in
          fas <- mmap (fun '(q0, len) =>
            mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq q0 len)) (a_at kk) ;;
          fbs <- mmap (fun '(j0, len) =>
            otsc_fetch_b_slice c t e next_tile j0 len false) (b_at kk) ;;
          nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
          step_k rem' nxt_acc (fa_acc ++ concat fas) (fb_acc ++ concat fbs)
      end in
    step_k BK acc0 [] []
  else
    ab0 <- otsc_load_kstep c t e cur_a cur_b 0 ;;
    let fix step_k (k : nat) (cur_ab cur_acc fa_acc fb_acc : list nat)
        : M (list nat * list nat * list nat) :=
      match k with
      | 0 =>
          emit (AsyncBarrier 0%N) ;;;
          otsc_store_a_batch c t e cur_a ha_in ;;;
          otsc_store_b_batch c t e cur_b hb_in ;;;
          emit (AsyncBarrier 0%N) ;;;
          ret (cur_acc, fa_acc, fb_acc)
      | S rem' =>
          let kk := BK - k in
          fas <- mmap (fun '(q0, len) =>
            mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq q0 len)) (a_at kk) ;;
          fbs <- mmap (fun '(j0, len) =>
            otsc_fetch_b_slice c t e next_tile j0 len false) (b_at kk) ;;
          nxt_ab <- (if Nat.ltb (kk + 1) BK then
                       otsc_load_kstep c t e cur_a cur_b (kk + 1)
                     else ret []) ;;
          nxt_acc <- otsc_accum_slice c t e cur_ab cur_acc 0 NA ;;
          step_k rem' nxt_ab nxt_acc (fa_acc ++ concat fas) (fb_acc ++ concat fbs)
      end in
    step_k BK ab0 acc0 [] [].

(** 2-stage overlapped K-window (0 held [iter_args]; used for large-[NL] Conv tiles like
    [l2_8] where [NL = 40] + [poffs] would otherwise spill):
    loads [A] at [kk = 0], commits [A] at [kk = a_st] (frees [A] early), then loads [B] at
    [kk = b_ld = BK - 2] and commits [B] at [kk = BK - 1] (only 1 K-step live -> 0 spills!). *)
Definition otsc_pipe2_window (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b nxt_a nxt_b : smem_slot_ref)
    (next_tile : nat) (acc0 : list nat) : M (list nat) :=
  let BK := gt_bk t in
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  if Nat.leb 256 (gt_threads t) && Nat.eqb (gt_tm t) 8 && Nat.eqb (gt_tn t) 8 && Nat.leb 8 BK then
    let arith := gt_arith (otsc_shape c) in
    let a_st := BK / 3 in
    let b_ld := BK - 2 - a_st in
    let a_half := ACOUNT / 2 in
    let b_half := BCOUNT / 2 in
    let do_rows (a4 b0 b1 : list nat) (m0 : nat) (accs : list nat) : M (list nat) :=
      let bf := b0 ++ b1 in
      mmap (fun k =>
        let dm := k / 8 in
        let dn := k mod 8 in
        let q := (m0 + dm) * 8 + dn in
        otsc_step_f32 arith (nth dm a4 (oe_zf e)) (nth dn bf (oe_zf e)) (nth q accs (oe_zf e))) (seq 0 32) in
    let do_quad (a4 b4 : list nat) (m0 n0 : nat) (accs : list nat) : M (list nat) :=
      mmap (fun k =>
        let dm := k / 4 in
        let dn := k mod 4 in
        let q := (m0 + dm) * 8 + (n0 + dn) in
        otsc_step_f32 arith (nth dm a4 (oe_zf e)) (nth dn b4 (oe_zf e)) (nth q accs (oe_zf e))) (seq 0 16) in
    a0_0 <- otsc_load_a_frags c t e cur_a 0 0 1 ;;
    b0_0 <- otsc_load_b_frags_at c t e cur_b 0 0 1 ;;
    a1_0 <- otsc_load_a_frags c t e cur_a 0 1 1 ;;
    b1_0 <- otsc_load_b_frags_at c t e cur_b 0 1 1 ;;
    let fix step_k (k : nat) (a0 a1 b0 b1 cur_acc cur_fa cur_fb : list nat) : M (list nat) :=
      match k with
      | 0 => emit (AsyncBarrier 0%N) ;;; ret cur_acc
      | S rem' =>
          let kk := BK - k in
          let has_nxt := Nat.ltb (kk + 1) BK in
          fa <- (if Nat.eqb kk 0 then
                   mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq 0 a_half)
                 else if Nat.eqb kk 1 then
                   fa2 <- mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq a_half (ACOUNT - a_half)) ;;
                   ret (cur_fa ++ fa2)
                 else ret cur_fa) ;;
          fb <- (if Nat.eqb kk b_ld then
                   otsc_fetch_b_slice c t e next_tile 0 b_half false
                 else if Nat.eqb kk (b_ld + 1) then
                   fb2 <- otsc_fetch_b_slice c t e next_tile b_half (BCOUNT - b_half) false ;;
                   ret (cur_fb ++ fb2)
                 else ret cur_fb) ;;
          top <- do_rows a0 b0 b1 0 cur_acc ;;
          na0 <- (if has_nxt then otsc_load_a_frags c t e cur_a (kk + 1) 0 1 else ret []) ;;
          q10 <- do_quad a1 b0 4 0 cur_acc ;;
          nb0 <- (if has_nxt then otsc_load_b_frags_at c t e cur_b (kk + 1) 0 1 else ret []) ;;
          q11 <- do_quad a1 b1 4 4 cur_acc ;;
          na1 <- (if has_nxt then otsc_load_a_frags c t e cur_a (kk + 1) 1 1 else ret []) ;;
          nb1 <- (if has_nxt then otsc_load_b_frags_at c t e cur_b (kk + 1) 1 1 else ret []) ;;
          let bot := concat (map (fun m => firstn 4 (skipn (m * 4) q10) ++ firstn 4 (skipn (m * 4) q11)) (seq 0 4)) in
          let nxt_acc := top ++ bot in
          (if Nat.eqb kk a_st then otsc_store_a_batch c t e nxt_a fa else ret tt) ;;;
          (if Nat.eqb kk (BK - 1) then otsc_store_b_batch c t e nxt_b fb else ret tt) ;;;
          step_k rem' na0 na1 nb0 nb1 nxt_acc (if Nat.eqb kk a_st then [] else fa) fb
      end in
    step_k BK a0_0 a1_0 b0_0 b1_0 acc0 [] []
  else if Nat.leb 4 BK then
    let a_st := (BK / 2) - 1 in
    let b_ld := BK / 2 in
    let fix step_k (k : nat) (cur_acc cur_fa cur_fb : list nat) : M (list nat) :=
      match k with
      | 0 => emit (AsyncBarrier 0%N) ;;; ret cur_acc
      | S rem' =>
          let kk := BK - k in
          fa <- (if Nat.eqb kk 0 then
                   mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq 0 ACOUNT)
                 else ret cur_fa) ;;
          fb <- (if Nat.eqb kk b_ld then
                   otsc_fetch_b_batch c t e next_tile false
                 else ret cur_fb) ;;
          nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
          (if Nat.eqb kk a_st then otsc_store_a_batch c t e nxt_a fa else ret tt) ;;;
          (if Nat.eqb kk (BK - 1) then otsc_store_b_batch c t e nxt_b fb else ret tt) ;;;
          step_k rem' nxt_acc (if Nat.eqb kk a_st then [] else fa) fb
      end in
    step_k BK acc0 [] []
  else
    fa <- mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq 0 ACOUNT) ;;
    nxt_acc <- otsc_accum_kstep c t e cur_a cur_b 0 acc0 ;;
    otsc_store_a_batch c t e nxt_a fa ;;;
    fb <- otsc_fetch_b_batch c t e next_tile false ;;
    otsc_store_b_batch c t e nxt_b fb ;;;
    emit (AsyncBarrier 0%N) ;;;
    ret nxt_acc.

(** Tail loop [k = 0 .. rem-1] reading statically from [(slot_a, slot_b)]. *)
Definition otsc_tail_loop (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (slot_a slot_b : smem_slot_ref) (acc_in : list nat) : M (list nat) :=
  let s := otsc_shape c in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let NA := TM * TN in
  let AP := otsc_a_pitch s t in
  let BP := otsc_b_pitch s t in
  let ab := otsc_a_bytes c in
  let bb := otsc_b_bytes c in
  acc_ids <- mmap (fun _ => fresh) (seq 0 NA) ;;
  out_ids <- mmap (fun _ => fresh) (seq 0 NA) ;;
  kv <- fresh ;;
  let fold_a := otsc_fa_fold s t in
  let fold_b := otsc_fb_fold s t in
  let swz_a := otsc_a_swz8 s t in
  let swz_b := otsc_b_swz8 s t in
  let max_ka := if fold_a then (TM / 4 - 1) * gt_lm t * 16 else 0 in
  let max_kb := if fold_b then (TN / 4 - 1) * gt_ln t * 16 else 0 in
  let kspan_a := ab - max_ka in
  let kspan_b := bb - max_kb in
  rt <- region (
    tka_i <- imm "arith.muli" kv (AP * 4) ;;
    tka <- icast tka_i i64t ;;
    tkb_i <- imm "arith.muli" kv (BP * 4) ;;
    tkb <- icast tkb_i i64t ;;
    sw_mask <- (if swz_a || swz_b then
                  km8 <- imm "arith.remui" kv 8 ;;
                  use_sw <- cmp UGe idx km8 (oe_c4 e) ;;
                  c16 <- kconst i64t 16%Z ;;
                  c0_64 <- kconst i64t 0%Z ;;
                  sel i64t use_sw c16 c0_64
                else ret (oe_c0 e)) ;;
    af <- mmap (fun g =>
      let fb64_raw := nth (if fold_a then 0 else g) (oe_fa_bases e) (oe_c0 e) in
      fb64 <- (if swz_a then bin "arith.xori" i64t fb64_raw sw_mask else ret fb64_raw) ;;
      let kbase := if fold_a then g * gt_lm t * 16 else 0 in
      off64 <- bin "arith.addi" i64t fb64 tka ;;
      vs <- otsc_smem_vecload4_at slot_a kbase kspan_a off64 ;;
      let '(v0, v1, v2, v3) := vs in
      ret [v0; v1; v2; v3]) (seq 0 (TM / 4)) ;;
    bf <- mmap (fun g =>
      let fb64_raw := nth (if fold_b then 0 else g) (oe_fb_bases e) (oe_c0 e) in
      fb64 <- (if swz_b then bin "arith.xori" i64t fb64_raw sw_mask else ret fb64_raw) ;;
      let kbase := if fold_b then g * gt_ln t * 16 else 0 in
      off64 <- bin "arith.addi" i64t fb64 tkb ;;
      vs <- otsc_smem_vecload4_at slot_b kbase kspan_b off64 ;;
      let '(v0, v1, v2, v3) := vs in
      ret [v0; v1; v2; v3]) (seq 0 (TN / 4)) ;;
    otsc_accum_slice c t e (concat af ++ concat bf) acc_ids 0 NA
  ) ;;
  let '(next_accs, body) := rt in
  let iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                   (combine (combine (combine acc_ids acc_in) next_accs) out_ids) in
  rem_v <- imm "arith.remui" (oe_kact e) (gt_bk t) ;;
  emit (AsyncFor (async_ssa kv) "%c0"%string (async_ssa rem_v) "%c1"%string iargs body) ;;;
  ret out_ids.

Definition otsc_pipe2_fin_tail (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (cur_a cur_b opp_a opp_b : smem_slot_ref) (acc0 : list nat) : M (list nat) :=
  let BK := gt_bk t in
  if Nat.leb 4 BK then
    let a_st := if Nat.leb 256 (gt_threads t) && Nat.leb 16 BK then 6 else (BK / 2) - 1 in
    let b_ld := BK / 2 in
    let fix step_k (k : nat) (cur_acc cur_fa cur_fb : list nat) : M (list nat) :=
      match k with
      | 0 =>
          emit (AsyncBarrier 0%N) ;;;
          otsc_tail_loop c t e opp_a opp_b cur_acc
      | S rem' =>
          let kk := BK - k in
          fa <- (if Nat.eqb kk 0 then otsc_fetch_tail_a c t e (oe_full e) else ret cur_fa) ;;
          fb <- (if Nat.eqb kk b_ld then otsc_fetch_tail_b c t e (oe_full e) else ret cur_fb) ;;
          nxt_acc <- otsc_accum_kstep c t e cur_a cur_b kk cur_acc ;;
          (if Nat.eqb kk a_st then otsc_store_a_batch c t e opp_a fa else ret tt) ;;;
          (if Nat.eqb kk (BK - 1) then otsc_store_b_batch c t e opp_b fb else ret tt) ;;;
          step_k rem' nxt_acc (if Nat.eqb kk a_st then [] else fa) fb
      end in
    step_k BK acc0 [] []
  else
    fa <- otsc_fetch_tail_a c t e (oe_full e) ;;
    nxt_acc <- otsc_accum_kstep c t e cur_a cur_b 0 acc0 ;;
    otsc_store_a_batch c t e opp_a fa ;;;
    fb <- otsc_fetch_tail_b c t e (oe_full e) ;;
    otsc_store_b_batch c t e opp_b fb ;;;
    emit (AsyncBarrier 0%N) ;;;
    otsc_tail_loop c t e opp_a opp_b nxt_acc.

(** Unified 1-stage rotating [bk2] 3-stage software-pipelined K-reduction core:
    - 2 ring buffers of depth 2 ([buf 0 = A, buf 1 = B]) + optional static [buf 2 = ks].
    - Prologue: window 0 -> [(a_cur, b_cur)], zero-init [(a_nxt, b_nxt)], [BAR];
      if [has2]: prefetch window 1 into [held0 = (ha0, hb0)] registers (0 extra BARs).
    - Hot 1-stage rotating loop [t_iv = 0 .. full - 2] ([ring_ivs = [t_iv]]):
      1 window/iter, stores [held] at [kk = 0..1] (freeing regs immediately) and prefetches
      [t_iv + 2] across [BK] FFMAs + [BAR] — zero 2x-unroll [LDG] hoisting, zero register blowup!
    - Compact epilogue: penultimate ([has2]) + final ([hasfull], pure compute) +
      single optional tail ([has_rem], omitted statically when [static_no_rem = true]). *)
Definition otsc_core (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    : M (list nat * list nat * list nat) :=
  let BK := gt_bk t in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let NA := TM * TN in
  let ACOUNT := otsc_a_count t in
  let BCOUNT := otsc_b_count t in
  let NL := ACOUNT + BCOUNT in
  let a_cur := mk_smem_slot_ref 0 0 in
  let b_cur := mk_smem_slot_ref 1 0 in
  let a_nxt := mk_smem_slot_ref 0 1 in
  let b_nxt := mk_smem_slot_ref 1 1 in
  let static_no_rem := match otsc_conv c with
                       | Some cs => Nat.eqb (oc_terms cs mod BK) 0
                       | None => false
                       end in
  let use_held := match otsc_conv c with
                  | Some _ => Nat.leb NL 24
                  | None => negb (Nat.eqb (gt_threads t) 128 && Nat.leb 64 NA && Nat.leb 16 BK) &&
                            negb (Nat.eqb (gt_threads t) 64 && Nat.leb 16 BK)
                  end in
  let pipe_tail := negb (otsc_use_1stage c) && use_held &&
                   (Nat.eqb (gt_threads t) 128 || (Nat.eqb (gt_threads t) 32 && Nat.leb 16 ACOUNT)) &&
                   match otsc_conv c with None => true | Some _ => false end in
  hasfull <- cmp UGt idx (oe_full e) (oe_c0 e) ;;
  c0_64 <- icast (oe_c0 e) i64t ;;
  (* Prologue: window 0 -> (a_cur, b_cur) unguarded when [hasfull], else tail-window-0 (if [pipe_tail]) or zero-init *)
  rpro <- region (
    if Nat.leb NL 28 then
      fa <- mmap (fun q => otsc_fetch_word c t e (oe_c0 e) q false) (seq 0 ACOUNT) ;;
      fb <- otsc_fetch_b_batch c t e (oe_c0 e) false ;;
      otsc_store_a_batch c t e a_cur fa ;;;
      otsc_store_b_batch c t e b_cur fb
    else
      fa <- mmap (fun q => otsc_fetch_word c t e (oe_c0 e) q false) (seq 0 ACOUNT) ;;
      otsc_store_a_batch c t e a_cur fa ;;;
      fb <- otsc_fetch_b_batch c t e (oe_c0 e) false ;;
      otsc_store_b_batch c t e b_cur fb
  ) ;;
  rpro_z <- region (
    if pipe_tail then
      otsc_stage_tail_ab c t e a_cur b_cur
    else
      otsc_init_slot_zero a_cur c0_64 (oe_zf e) ;;;
      otsc_init_slot_zero b_cur c0_64 (oe_zf e)
  ) ;;
  emit (AsyncBranchIf (async_ssa hasfull) (snd rpro) (Some (snd rpro_z))) ;;;
  (if otsc_use_1stage c then ret tt
   else otsc_init_slot_zero a_nxt c0_64 (oe_zf e) ;;;
        otsc_init_slot_zero b_nxt c0_64 (oe_zf e)) ;;;
  (* When [pipe_tail]: prefetch window 1 (or tail window 1 when full=1) BEFORE [BAR #1],
     matching legacy's exact 4-bar / 2-bar zero-stall schedule! *)
  pre_held <- (if pipe_tail then
                 has2 <- cmp UGt idx (oe_full e) (oe_c1 e) ;;
                 rh1 <- region (
                   ha <- mmap (fun q => otsc_fetch_word c t e (oe_c1 e) q false) (seq 0 ACOUNT) ;;
                   hb <- otsc_fetch_b_batch c t e (oe_c1 e) false ;;
                   ret (ha ++ hb)
                 ) ;;
                 rh_tail1 <- region (
                   rt1 <- region (
                     ha <- otsc_fetch_tail_a c t e (oe_c1 e) ;;
                     hb <- otsc_fetch_tail_b c t e (oe_c1 e) ;;
                     ret (ha ++ hb)
                   ) ;;
                   rt0 <- region (ret (repeat (oe_zf e) NL)) ;;
                   let '(a1, b1) := rt1 in
                   let '(a0, b0) := rt0 in
                   outs <- mmap (fun _ => fresh) (seq 0 NL) ;;
                   let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
                   emit (AsyncBranchIfV (async_ssa hasfull) brs b1 b0) ;;;
                   ret outs
                 ) ;;
                 let '(h1_vals, h1_body) := rh1 in
                 let '(h0_vals, h0_body) := rh_tail1 in
                 held0 <- mmap (fun _ => fresh) (seq 0 NL) ;;
                 let hbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine h1_vals h0_vals) held0) in
                 emit (AsyncBranchIfV (async_ssa has2) hbrs h1_body h0_body) ;;;
                 ret (Some (has2, held0))
               else ret None) ;;
  emit (AsyncBarrier 0%N) ;;;
  if otsc_use_1stage c && negb use_held then
    (* 1-stage 0-held loop for large-SMEM NT=32 Conv (halves SMEM -> 12 CTAs/SM vs 7!) *)
    nmain_raw <- ib "arith.subi" (oe_full e) (oe_c1 e) ;;
    nmain <- sel idx hasfull nmain_raw (oe_c0 e) ;;
    carry_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    m_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    t_iv <- fresh ;;
    rmain <- region (
      acc <- otsc_accum_window c t e a_cur b_cur carry_accs ;;
      emit (AsyncBarrier 0%N) ;;;
      next_tile <- imm "arith.addi" t_iv 1 ;;
      fa <- mmap (fun q => otsc_fetch_word c t e next_tile q false) (seq 0 ACOUNT) ;;
      otsc_store_a_batch c t e a_cur fa ;;;
      fb <- otsc_fetch_b_batch c t e next_tile false ;;
      otsc_store_b_batch c t e b_cur fb ;;;
      emit (AsyncBarrier 0%N) ;;;
      ret acc
    ) ;;
    let '(next_accs, main_body) := rmain in
    let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                       (combine (combine (combine carry_accs (repeat (oe_zf e) NA)) next_accs) m_accs) in
    emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
    rfin <- region (otsc_accum_final c t e a_cur b_cur m_accs) ;;
    rfin_skip <- region (ret m_accs) ;;
    let '(af_t, bf_t) := rfin in
    let '(af_f, bf_f) := rfin_skip in
    f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
    emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
    if static_no_rem then
      ret ([], [hasfull], f_accs)
    else
      rem_v <- imm "arith.remui" (oe_kact e) BK ;;
      has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
      rtail <- region (
        emit (AsyncBarrier 0%N) ;;;
        otsc_stage_tail_ab c t e a_cur b_cur ;;;
        emit (AsyncBarrier 0%N) ;;;
        otsc_tail_loop c t e a_cur b_cur f_accs
      ) ;;
      rno <- region (ret f_accs) ;;
      let '(at_, bt_) := rtail in
      let '(an_, bn_) := rno in
      final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) final_accs) in
      emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
      ret ([], [hasfull; has_rem], final_accs)
  else if otsc_use_1stage c then
    (* 1-stage 3-stage-held pipeline for NT=32 (unlocks 92 KiB L1 cache on A100!) *)
    has2 <- cmp UGt idx (oe_full e) (oe_c1 e) ;;
    rh1 <- region (
      ha <- mmap (fun q => otsc_fetch_word c t e (oe_c1 e) q false) (seq 0 ACOUNT) ;;
      hb <- otsc_fetch_b_batch c t e (oe_c1 e) false ;;
      ret (ha ++ hb)
    ) ;;
    rh0 <- region (ret (repeat (oe_zf e) NL)) ;;
    let '(h1_vals, h1_body) := rh1 in
    let '(h0_vals, h0_body) := rh0 in
    held0 <- mmap (fun _ => fresh) (seq 0 NL) ;;
    let hbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine h1_vals h0_vals) held0) in
    emit (AsyncBranchIfV (async_ssa has2) hbrs h1_body h0_body) ;;;
    c2 <- kidx 2 ;;
    nmain_raw <- ib "arith.subi" (oe_full e) c2 ;;
    nmain <- sel idx has2 nmain_raw (oe_c0 e) ;;
    let init_all := repeat (oe_zf e) NA ++ held0 in
    carry_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
    out_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
    let carry_accs := firstn NA carry_all in
    let carry_ha := firstn ACOUNT (skipn NA carry_all) in
    let carry_hb := skipn (NA + ACOUNT) carry_all in
    t_iv <- fresh ;;
    rmain <- region (
      next_tile <- imm "arith.addi" t_iv 2 ;;
      res <- otsc_pipe1_window c t e a_cur b_cur next_tile carry_accs carry_ha carry_hb ;;
      let '((next_accs, fa_nx), fb_nx) := res in
      ret (next_accs ++ fa_nx ++ fb_nx)
    ) ;;
    let '(next_all, main_body) := rmain in
    let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                       (combine (combine (combine carry_all init_all) next_all) out_all) in
    emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
    let m_accs := firstn NA out_all in
    let m_ha := firstn ACOUNT (skipn NA out_all) in
    let m_hb := skipn (NA + ACOUNT) out_all in
    rpen <- region (
      acc <- otsc_accum_window c t e a_cur b_cur m_accs ;;
      emit (AsyncBarrier 0%N) ;;;
      otsc_store_a_batch c t e a_cur m_ha ;;;
      otsc_store_b_batch c t e b_cur m_hb ;;;
      emit (AsyncBarrier 0%N) ;;;
      ret acc
    ) ;;
    rpen_skip <- region (ret m_accs) ;;
    let '(ap_t, bp_t) := rpen in
    let '(ap_f, bp_f) := rpen_skip in
    p_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let pbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ap_t ap_f) p_accs) in
    emit (AsyncBranchIfV (async_ssa has2) pbrs bp_t bp_f) ;;;
    rfin <- region (otsc_accum_window c t e a_cur b_cur p_accs) ;;
    rfin_skip <- region (ret p_accs) ;;
    let '(af_t, bf_t) := rfin in
    let '(af_f, bf_f) := rfin_skip in
    f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
    emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
    if static_no_rem then
      ret ([], [hasfull; has2], f_accs)
    else
      rem_v <- imm "arith.remui" (oe_kact e) BK ;;
      has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
      rtail <- region (
        emit (AsyncBarrier 0%N) ;;;
        otsc_stage_tail_ab c t e a_cur b_cur ;;;
        emit (AsyncBarrier 0%N) ;;;
        otsc_tail_loop c t e a_cur b_cur f_accs
      ) ;;
      rno <- region (ret f_accs) ;;
      let '(at_, bt_) := rtail in
      let '(an_, bn_) := rno in
      final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) final_accs) in
      emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
      ret ([], [hasfull; has2; has_rem], final_accs)
  else if negb use_held then
    (* 2-stage [bk2] rotating loop (0 held [iter_args] -> 0 spills on large-NL Conv tiles like l2_8!) *)
    nmain_raw <- ib "arith.subi" (oe_full e) (oe_c1 e) ;;
    nmain <- sel idx hasfull nmain_raw (oe_c0 e) ;;
    carry_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    m_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    t_iv <- fresh ;;
    rmain <- region (
      next_tile <- imm "arith.addi" t_iv 1 ;;
      otsc_pipe2_window c t e a_cur b_cur a_nxt b_nxt next_tile carry_accs
    ) ;;
    let '(next_accs, main_body) := rmain in
    let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                       (combine (combine (combine carry_accs (repeat (oe_zf e) NA)) next_accs) m_accs) in
    emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
    nmain_mod <- imm "arith.remui" nmain 2 ;;
    is_odd <- cmp Eq idx nmain_mod (oe_c1 e) ;;
    if static_no_rem then
      rfin <- region (
        rfin_s1 <- region (otsc_accum_final c t e a_nxt b_nxt m_accs) ;;
        rfin_s0 <- region (otsc_accum_final c t e a_cur b_cur m_accs) ;;
        let '(a1, b1) := rfin_s1 in
        let '(a0, b0) := rfin_s0 in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
        emit (AsyncBranchIfV (async_ssa is_odd) brs b1 b0) ;;;
        ret outs
      ) ;;
      rfin_skip <- region (ret m_accs) ;;
      let '(af_t, bf_t) := rfin in
      let '(af_f, bf_f) := rfin_skip in
      f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
      emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
      ret ([t_iv], [hasfull; is_odd], f_accs)
    else if match otsc_conv c with None => Nat.ltb NA 64 | Some _ => false end then
      (* Overlap tail staging into the free opposite slot during [rfin]: 0 extra barriers! *)
      rem_v <- imm "arith.remui" (oe_kact e) BK ;;
      has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
      rfin <- region (
        rfin_rem <- region (
          rfin_s1 <- region (otsc_pipe2_fin_tail c t e a_nxt b_nxt a_cur b_cur m_accs) ;;
          rfin_s0 <- region (otsc_pipe2_fin_tail c t e a_cur b_cur a_nxt b_nxt m_accs) ;;
          let '(a1, b1) := rfin_s1 in
          let '(a0, b0) := rfin_s0 in
          outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
          let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
          emit (AsyncBranchIfV (async_ssa is_odd) brs b1 b0) ;;;
          ret outs
        ) ;;
        rfin_norem <- region (
          rfin_s1 <- region (otsc_accum_final c t e a_nxt b_nxt m_accs) ;;
          rfin_s0 <- region (otsc_accum_final c t e a_cur b_cur m_accs) ;;
          let '(a1, b1) := rfin_s1 in
          let '(a0, b0) := rfin_s0 in
          outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
          let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
          emit (AsyncBranchIfV (async_ssa is_odd) brs b1 b0) ;;;
          ret outs
        ) ;;
        let '(ar, br) := rfin_rem in
        let '(an, bn) := rfin_norem in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ar an) outs) in
        emit (AsyncBranchIfV (async_ssa has_rem) brs br bn) ;;;
        ret outs
      ) ;;
      rfin_skip <- region (
        rt_only <- region (
          otsc_stage_tail_ab c t e a_nxt b_nxt ;;;
          emit (AsyncBarrier 0%N) ;;;
          otsc_tail_loop c t e a_nxt b_nxt m_accs
        ) ;;
        rno <- region (ret m_accs) ;;
        let '(at_, bt_) := rt_only in
        let '(an_, bn_) := rno in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) outs) in
        emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
        ret outs
      ) ;;
      let '(af_t, bf_t) := rfin in
      let '(af_f, bf_f) := rfin_skip in
      final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) final_accs) in
      emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
      ret ([t_iv], [hasfull; is_odd; has_rem], final_accs)
    else
      rfin <- region (
        rfin_s1 <- region (otsc_accum_final c t e a_nxt b_nxt m_accs) ;;
        rfin_s0 <- region (otsc_accum_final c t e a_cur b_cur m_accs) ;;
        let '(a1, b1) := rfin_s1 in
        let '(a0, b0) := rfin_s0 in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
        emit (AsyncBranchIfV (async_ssa is_odd) brs b1 b0) ;;;
        ret outs
      ) ;;
      rfin_skip <- region (ret m_accs) ;;
      let '(af_t, bf_t) := rfin in
      let '(af_f, bf_f) := rfin_skip in
      f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
      emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
      rem_v <- imm "arith.remui" (oe_kact e) BK ;;
      has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
      rtail <- region (
        emit (AsyncBarrier 0%N) ;;;
        otsc_stage_tail_ab c t e a_cur b_cur ;;;
        emit (AsyncBarrier 0%N) ;;;
        otsc_tail_loop c t e a_cur b_cur f_accs
      ) ;;
      rno <- region (ret f_accs) ;;
      let '(at_, bt_) := rtail in
      let '(an_, bn_) := rno in
      final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) final_accs) in
      emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
      ret ([t_iv], [hasfull; is_odd; has_rem], final_accs)
  else match pre_held with
  | Some (has2, held0) =>
      (* Pipelined-tail 2-stage 3-stage-held core (NT < 256 GEMM): exact legacy 4-bar / 2-bar schedule! *)
      c2 <- kidx 2 ;;
      nmain_raw <- ib "arith.subi" (oe_full e) c2 ;;
      nmain <- sel idx has2 nmain_raw (oe_c0 e) ;;
      let init_all := repeat (oe_zf e) NA ++ held0 in
      carry_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
      out_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
      let carry_accs := firstn NA carry_all in
      let carry_ha := firstn ACOUNT (skipn NA carry_all) in
      let carry_hb := skipn (NA + ACOUNT) carry_all in
      t_iv <- fresh ;;
      rmain <- region (
        next_tile <- imm "arith.addi" t_iv 2 ;;
        res <- otsc_pipe_window c t e a_cur b_cur a_nxt b_nxt next_tile carry_accs carry_ha carry_hb ;;
        let '((next_accs, fa_nx), fb_nx) := res in
        ret (next_accs ++ fa_nx ++ fb_nx)
      ) ;;
      let '(next_all, main_body) := rmain in
      let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                         (combine (combine (combine carry_all init_all) next_all) out_all) in
      emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
      let m_accs := firstn NA out_all in
      let m_ha := firstn ACOUNT (skipn NA out_all) in
      let m_hb := skipn (NA + ACOUNT) out_all in
      nmain_mod <- imm "arith.remui" nmain 2 ;;
      is_odd <- cmp Eq idx nmain_mod (oe_c1 e) ;;
      is_even <- cmp Eq idx nmain_mod (oe_c0 e) ;;
      final_in_s1 <- bin "arith.andi" i1t has2 is_even ;;
      (* Penultimate full window (when [has2]): store held -> opposite, prefetch tail -> [p_ha, p_hb], BAR *)
      rpen <- region (
        rpen_odd <- region (
          otsc_store_a_batch c t e a_cur m_ha ;;;
          otsc_store_b_batch c t e b_cur m_hb ;;;
          ta <- otsc_fetch_tail_a c t e (oe_full e) ;;
          tb <- otsc_fetch_tail_b c t e (oe_full e) ;;
          acc <- otsc_accum_window c t e a_nxt b_nxt m_accs ;;
          emit (AsyncBarrier 0%N) ;;;
          ret (acc ++ ta ++ tb)
        ) ;;
        rpen_even <- region (
          otsc_store_a_batch c t e a_nxt m_ha ;;;
          otsc_store_b_batch c t e b_nxt m_hb ;;;
          ta <- otsc_fetch_tail_a c t e (oe_full e) ;;
          tb <- otsc_fetch_tail_b c t e (oe_full e) ;;
          acc <- otsc_accum_window c t e a_cur b_cur m_accs ;;
          emit (AsyncBarrier 0%N) ;;;
          ret (acc ++ ta ++ tb)
        ) ;;
        let '(ao, bo) := rpen_odd in
        let '(ae, be) := rpen_even in
        outs <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ao ae) outs) in
        emit (AsyncBranchIfV (async_ssa is_odd) brs bo be) ;;;
        ret outs
      ) ;;
      rpen_skip <- region (ret (m_accs ++ m_ha ++ m_hb)) ;;
      let '(ap_t, bp_t) := rpen in
      let '(ap_f, bp_f) := rpen_skip in
      p_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
      let pbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ap_t ap_f) p_all) in
      emit (AsyncBranchIfV (async_ssa has2) pbrs bp_t bp_f) ;;;
      let p_accs := firstn NA p_all in
      let p_ha := firstn ACOUNT (skipn NA p_all) in
      let p_hb := skipn (NA + ACOUNT) p_all in
      (* Final full window (when [hasfull]): store prefetched tail -> opposite, compute current, BAR *)
      rfin <- region (
        rfin_s1 <- region (
          otsc_store_a_batch c t e a_cur p_ha ;;;
          otsc_store_b_batch c t e b_cur p_hb ;;;
          acc <- otsc_accum_window c t e a_nxt b_nxt p_accs ;;
          emit (AsyncBarrier 0%N) ;;;
          ret acc
        ) ;;
        rfin_s0 <- region (
          otsc_store_a_batch c t e a_nxt p_ha ;;;
          otsc_store_b_batch c t e b_nxt p_hb ;;;
          acc <- otsc_accum_window c t e a_cur b_cur p_accs ;;
          emit (AsyncBarrier 0%N) ;;;
          ret acc
        ) ;;
        let '(a1, b1) := rfin_s1 in
        let '(a0, b0) := rfin_s0 in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
        emit (AsyncBranchIfV (async_ssa final_in_s1) brs b1 b0) ;;;
        ret outs
      ) ;;
      rfin_skip <- region (ret p_accs) ;;
      let '(af_t, bf_t) := rfin in
      let '(af_f, bf_f) := rfin_skip in
      f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
      emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
      (* Tail loop: tail is ALREADY in SMEM at [full mod 2] — 0 BARs, 0 GLDs, 0 STSs! *)
      rem_v <- imm "arith.remui" (oe_kact e) BK ;;
      has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
      full_mod <- imm "arith.remui" (oe_full e) 2 ;;
      tail_in_s1 <- cmp Eq idx full_mod (oe_c1 e) ;;
      rtail <- region (
        rt_s1 <- region (otsc_tail_loop c t e a_nxt b_nxt f_accs) ;;
        rt_s0 <- region (otsc_tail_loop c t e a_cur b_cur f_accs) ;;
        let '(a1, b1) := rt_s1 in
        let '(a0, b0) := rt_s0 in
        outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
        let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
        emit (AsyncBranchIfV (async_ssa tail_in_s1) brs b1 b0) ;;;
        ret outs
      ) ;;
      rno <- region (ret f_accs) ;;
      let '(at_, bt_) := rtail in
      let '(an_, bn_) := rno in
      final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
      let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) final_accs) in
      emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
      ret ([t_iv], [hasfull; has2; is_odd; final_in_s1; has_rem; tail_in_s1], final_accs)
  | None =>
  has2 <- cmp UGt idx (oe_full e) (oe_c1 e) ;;
  (* Prefetch window 1 into held registers when [has2] *)
  rh1 <- region (
    ha <- mmap (fun q => otsc_fetch_word c t e (oe_c1 e) q false) (seq 0 ACOUNT) ;;
    hb <- otsc_fetch_b_batch c t e (oe_c1 e) false ;;
    ret (ha ++ hb)
  ) ;;
  rh0 <- region (ret (repeat (oe_zf e) NL)) ;;
  let '(h1_vals, h1_body) := rh1 in
  let '(h0_vals, h0_body) := rh0 in
  held0 <- mmap (fun _ => fresh) (seq 0 NL) ;;
  let hbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine h1_vals h0_vals) held0) in
  emit (AsyncBranchIfV (async_ssa has2) hbrs h1_body h0_body) ;;;
  (* Hot 1-stage rotating 3-stage pipeline loop: t_iv = 0 .. (has2 ? full - 2 : 0) *)
  c2 <- kidx 2 ;;
  nmain_raw <- ib "arith.subi" (oe_full e) c2 ;;
  nmain <- sel idx has2 nmain_raw (oe_c0 e) ;;
  let preload_ab0 := match otsc_conv c with
                     | None => Nat.leb 256 (gt_threads t) && Nat.leb 3 BK && Nat.leb 64 NA
                     | Some _ => false
                     end in
  let NF := TM + TN in
  m_res <- (if preload_ab0 then
              t_iv <- fresh ;;
              ab0_init <- otsc_load_kstep c t e a_cur b_cur 0 ;;
              let init_all := repeat (oe_zf e) NA ++ held0 ++ ab0_init in
              carry_all <- mmap (fun _ => fresh) (seq 0 (NA + NL + NF)) ;;
              out_all <- mmap (fun _ => fresh) (seq 0 (NA + NL + NF)) ;;
              let carry_accs := firstn NA carry_all in
              let carry_ha := firstn ACOUNT (skipn NA carry_all) in
              let carry_hb := firstn BCOUNT (skipn (NA + ACOUNT) carry_all) in
              let carry_ab0 := skipn (NA + NL) carry_all in
              rmain <- region (
                next_tile <- imm "arith.addi" t_iv 2 ;;
                res <- otsc_pipe_window_preload c t e a_cur b_cur a_nxt b_nxt
                         next_tile carry_accs carry_ha carry_hb carry_ab0 ;;
                let '(((next_accs, fa_nx), fb_nx), ab0_nx) := res in
                ret (next_accs ++ fa_nx ++ fb_nx ++ ab0_nx)
              ) ;;
              let '(next_all, main_body) := rmain in
              let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                                 (combine (combine (combine carry_all init_all) next_all) out_all) in
              emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
              ret (t_iv, firstn NA out_all, firstn ACOUNT (skipn NA out_all), firstn BCOUNT (skipn (NA + ACOUNT) out_all), skipn (NA + NL) out_all)
            else
              let init_all := repeat (oe_zf e) NA ++ held0 in
              carry_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
              out_all <- mmap (fun _ => fresh) (seq 0 (NA + NL)) ;;
              let carry_accs := firstn NA carry_all in
              let carry_ha := firstn ACOUNT (skipn NA carry_all) in
              let carry_hb := skipn (NA + ACOUNT) carry_all in
              t_iv <- fresh ;;
              rmain <- region (
                next_tile <- imm "arith.addi" t_iv 2 ;;
                res <- otsc_pipe_window c t e a_cur b_cur a_nxt b_nxt next_tile carry_accs carry_ha carry_hb ;;
                let '((next_accs, fa_nx), fb_nx) := res in
                ret (next_accs ++ fa_nx ++ fb_nx)
              ) ;;
              let '(next_all, main_body) := rmain in
              let m_iargs := map (fun '(((a, init), nx), out) => LaAcc a init nx out f32t)
                                 (combine (combine (combine carry_all init_all) next_all) out_all) in
              emit (AsyncFor (async_ssa t_iv) "%c0"%string (async_ssa nmain) "%c1"%string m_iargs main_body) ;;;
              ret (t_iv, firstn NA out_all, firstn ACOUNT (skipn NA out_all), skipn (NA + ACOUNT) out_all, [])) ;;
  let '((((t_iv, m_accs), m_ha), m_hb), m_ab0) := m_res in
  (* Penultimate full window (full - 2, when [has2]): store held -> opposite slot, compute current, BAR *)
  nmain_mod <- imm "arith.remui" nmain 2 ;;
  is_odd <- cmp Eq idx nmain_mod (oe_c1 e) ;;
  is_even <- cmp Eq idx nmain_mod (oe_c0 e) ;;
  final_in_s1 <- bin "arith.andi" i1t has2 is_even ;;
  rpen <- region (
    (if preload_ab0 then emit (AsyncBarrier 0%N) else ret tt) ;;;
    rpen_odd <- region (
      otsc_store_a_batch c t e a_cur m_ha ;;;
      otsc_store_b_batch c t e b_cur m_hb ;;;
      acc <- (if preload_ab0 then otsc_accum_window_preload c t e a_nxt b_nxt m_accs m_ab0
              else otsc_accum_window c t e a_nxt b_nxt m_accs) ;;
      emit (AsyncBarrier 0%N) ;;;
      ret acc
    ) ;;
    rpen_even <- region (
      otsc_store_a_batch c t e a_nxt m_ha ;;;
      otsc_store_b_batch c t e b_nxt m_hb ;;;
      acc <- (if preload_ab0 then otsc_accum_window_preload c t e a_cur b_cur m_accs m_ab0
              else otsc_accum_window c t e a_cur b_cur m_accs) ;;
      emit (AsyncBarrier 0%N) ;;;
      ret acc
    ) ;;
    let '(ao, bo) := rpen_odd in
    let '(ae, be) := rpen_even in
    outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ao ae) outs) in
    emit (AsyncBranchIfV (async_ssa is_odd) brs bo be) ;;;
    ret outs
  ) ;;
  rpen_skip <- region (ret m_accs) ;;
  let '(ap_t, bp_t) := rpen in
  let '(ap_f, bp_f) := rpen_skip in
  p_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
  let pbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine ap_t ap_f) p_accs) in
  emit (AsyncBranchIfV (async_ssa has2) pbrs bp_t bp_f) ;;;
  (* Final full window (full - 1, when [hasfull]): pure compute, 0 GLDs, 0 STSs, 0 BARs *)
  rfin <- region (
    rfin_s1 <- region (otsc_accum_final c t e a_nxt b_nxt p_accs) ;;
    rfin_s0 <- region (otsc_accum_final c t e a_cur b_cur p_accs) ;;
    let '(a1, b1) := rfin_s1 in
    let '(a0, b0) := rfin_s0 in
    outs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let brs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine a1 a0) outs) in
    emit (AsyncBranchIfV (async_ssa final_in_s1) brs b1 b0) ;;;
    ret outs
  ) ;;
  rfin_skip <- region (ret p_accs) ;;
  let '(af_t, bf_t) := rfin in
  let '(af_f, bf_f) := rfin_skip in
  f_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
  let fbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine af_t af_f) f_accs) in
  emit (AsyncBranchIfV (async_ssa hasfull) fbrs bf_t bf_f) ;;;
  (* Optional single tail block when [rem > 0] using hoisted [otsc_stage_tail_ab] *)
  if static_no_rem then
    ret ([t_iv], [hasfull; has2; is_odd; final_in_s1], f_accs)
  else
    rem_v <- imm "arith.remui" (oe_kact e) BK ;;
    has_rem <- cmp UGt idx rem_v (oe_c0 e) ;;
    rtail <- region (
      emit (AsyncBarrier 0%N) ;;;
      otsc_stage_tail_ab c t e a_cur b_cur ;;;
      emit (AsyncBarrier 0%N) ;;;
      otsc_tail_loop c t e a_cur b_cur f_accs
    ) ;;
    rno <- region (ret f_accs) ;;
    let '(at_, bt_) := rtail in
    let '(an_, bn_) := rno in
    final_accs <- mmap (fun _ => fresh) (seq 0 NA) ;;
    let tbrs := map (fun '((a, b), o) => mk_br_res a b o f32t) (combine (combine at_ an_) final_accs) in
    emit (AsyncBranchIfV (async_ssa has_rem) tbrs bt_ bn_) ;;;
    ret ([t_iv], [hasfull; has2; is_odd; final_in_s1; has_rem], final_accs)
  end.

(** ** Output publication (plain, masked, zero-tile, GEMM epilogue, conv tail) *)

Definition otsc_bind_all (ids : list nat) (v : nat) (env : list (nat * nat)) : list (nat * nat) :=
  map (fun id => (id, v)) ids ++ env.

Definition otsc_eval_ep_word (ep : otsc_ep_kind) (lit_env row_env : list (nat * nat))
    (row_v col_v acc_v ix_v : nat) : M (option nat) :=
  match ep with
  | OtscEpPlain => ret (Some acc_v)
  | OtscEpGemm instrs _ views dot_id row_id col_id out_ids res_id =>
      let env0 := (dot_id, acc_v) :: (row_id, row_v) :: (col_id, col_v) ::
                  otsc_bind_all out_ids ix_v lit_env in
      me <- ssh_emit_struct_instrs views env0 instrs ;;
      match me with
      | Some env1 => ret (ssh_assoc_nat res_id env1)
      | None => ret None
      end
  | OtscEpConvTail _ pub _ _ views dot_id _ col_ids _ out_ids res_id =>
      let env0 := (dot_id, acc_v) ::
                  otsc_bind_all col_ids col_v (otsc_bind_all out_ids ix_v row_env) in
      me <- ssh_emit_struct_instrs views env0 pub ;;
      match me with
      | Some env1 => ret (ssh_assoc_nat res_id env1)
      | None => ret None
      end
  end.

Definition otsc_store_origins (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    : M (nat * nat * nat * nat) :=
  gblock <- gpuid "gpu.block_id" ;;
  bid_local <- (if Nat.eqb (oe_g1_sub e) 0 then ret gblock else imm "arith.subi" gblock (oe_g1_sub e)) ;;
  tid <- gpuid "gpu.thread_id" ;;
  tc <- otsc_tile_coords c t bid_local (oe_row_off e) ;;
  let '(((row0, col0), rowb), colb) := tc in
  warp <- imm "arith.divui" tid 32 ;;
  lane <- imm "arith.remui" tid 32 ;;
  wq <- imm "arith.divui" warp (gt_warps_n t) ;;
  wr <- imm "arith.remui" warp (gt_warps_n t) ;;
  wm <- imm "arith.muli" wq (gt_wm t) ;;
  wn <- imm "arith.muli" wr (gt_wn t) ;;
  lm <- imm "arith.divui" lane (gt_ln t) ;;
  ln <- imm "arith.remui" lane (gt_ln t) ;;
  lm4 <- imm "arith.muli" lm 4 ;;
  ln4 <- imm "arith.muli" ln 4 ;;
  sr0 <- ib "arith.addi" rowb wm ;;
  srl <- ib "arith.addi" sr0 lm4 ;;
  sc0 <- ib "arith.addi" colb wn ;;
  scl <- ib "arith.addi" sc0 ln4 ;;
  ret (row0, col0, srl, scl).

Definition otsc_stores_scalar (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (mode : otsc_store_mode) (lit_env : list (nat * nat)) (accs : list nat) : M bool :=
  let s := otsc_shape c in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let LM := gt_lm t in
  let LN := gt_ln t in
  let N := gt_columns s in
  let c_ty := ssh_f32_memref_ty (otsc_c_ext c) in
  let keep_pred := match gt_mask s with GtMaskLower => ULe | _ => UGe end in
  orig <- otsc_store_origins c t e ;;
  let '(((row0, col0), srl), scl) := orig in
  oks <- mmap (fun i =>
    rr <- imm "arith.addi" srl ((i / 4) * (LM * 4) + i mod 4) ;;
    rlo <- cmp UGe idx rr row0 ;;
    rhi <- cmp ULt idx rr (otsc_rows c) ;;
    rok <- bin "arith.andi" i1t rlo rhi ;;
    rb <- region (
      (* Optional row-hoisted setup for ConvTail *)
      mrow_env <- match mode, otsc_ep c, otsc_conv c with
                  | OtscStoreChain, OtscEpConvTail hoisted _ _ _ views _ row_ids _ ch_ids _ _, Some cs =>
                      ch <- imm "arith.remui" rr (oc_out_channels cs) ;;
                      let env0 := otsc_bind_all row_ids rr (otsc_bind_all ch_ids ch lit_env) in
                      ssh_emit_struct_instrs views env0 hoisted
                  | _, _, _ => ret (Some lit_env)
                  end ;;
      match mrow_env with
      | None => ret false
      | Some row_env =>
          rbase <- imm "arith.muli" rr N ;;
          coks <- mmap (fun j =>
            cc <- imm "arith.addi" scl ((j / 4) * (LN * 4) + j mod 4) ;;
            cok <- cmp UGe idx cc col0 ;;
            cb <- region (
              ix <- ib "arith.addi" rbase cc ;;
              let acc := nth (i * TN + j) accs (oe_zf e) in
              match mode with
              | OtscStoreZero =>
                  ssh_fstore (oe_zf e) (otsc_c c) c_ty ix ;;; ret true
              | OtscStoreMasked =>
                  kp <- cmp keep_pred idx cc rr ;;
                  v <- sel f32t kp acc (oe_zf e) ;;
                  ssh_fstore v (otsc_c c) c_ty ix ;;; ret true
              | OtscStoreChain =>
                  mv <- otsc_eval_ep_word (otsc_ep c) lit_env row_env rr cc acc ix ;;
                  match mv with
                  | Some v => ssh_fstore v (otsc_c c) c_ty ix ;;; ret true
                  | None => ret false
                  end
              end
            ) ;;
            let '(ok_c, cbody) := cb in
            emit (AsyncLocalIf (async_ssa cok) cbody) ;;;
            ret ok_c) (seq 0 TN) ;;
          ret (forallb (fun b => b) coks)
      end
    ) ;;
    let '(ok_r, rbody) := rb in
    emit (AsyncLocalIf (async_ssa rok) rbody) ;;;
    ret ok_r) (seq 0 TM) ;;
  ret (forallb (fun b => b) oks).

Definition otsc_stores_vector (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (lit_env : list (nat * nat)) (accs : list nat) : M bool :=
  let s := otsc_shape c in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let LM := gt_lm t in
  let LN := gt_ln t in
  let N := gt_columns s in
  orig <- otsc_store_origins c t e ;;
  let '(((row0, col0), srl), scl) := orig in
  oks <- mmap (fun i =>
    rr <- imm "arith.addi" srl ((i / 4) * (LM * 4) + i mod 4) ;;
    rlo <- cmp UGe idx rr row0 ;;
    rhi <- cmp ULt idx rr (otsc_rows c) ;;
    rok <- bin "arith.andi" i1t rlo rhi ;;
    rb <- region (
      rbase <- imm "arith.muli" rr N ;;
      qoks <- mmap (fun q =>
        let first := 4 * q in
        let off_first := (first / 4) * (LN * 4) + first mod 4 in
        c0_v <- imm "arith.addi" scl off_first ;;
        cok <- cmp UGe idx c0_v col0 ;;
        cb <- region (
          ix0 <- ib "arith.addi" rbase c0_v ;;
          mvs <- mmap (fun d =>
            let j := first + d in
            cc <- (if Nat.eqb d 0 then ret c0_v else imm "arith.addi" c0_v d) ;;
            ix <- (if Nat.eqb d 0 then ret ix0 else ib "arith.addi" rbase cc) ;;
            let acc := nth (i * TN + j) accs (oe_zf e) in
            otsc_eval_ep_word (otsc_ep c) lit_env lit_env rr cc acc ix) (seq 0 4) ;;
          match mvs with
          | [Some v0; Some v1; Some v2; Some v3] =>
              ssh_gvec_store4 [v0; v1; v2; v3] (otsc_c c) (otsc_c_ext c) ix0 ;;; ret true
          | _ => ret false
          end
        ) ;;
        let '(ok_q, cbody) := cb in
        emit (AsyncLocalIf (async_ssa cok) cbody) ;;;
        ret ok_q) (seq 0 (TN / 4)) ;;
      ret (forallb (fun b => b) qoks)
    ) ;;
    let '(ok_r, rbody) := rb in
    emit (AsyncLocalIf (async_ssa rok) rbody) ;;;
    ret ok_r) (seq 0 TM) ;;
  ret (forallb (fun b => b) oks).

Definition otsc_stores_chain (c : otsc_cfg) (t : gt_tile) (e : otsc_env)
    (lit_env : list (nat * nat)) (accs : list nat) : M (bool * list nat) :=
  let s := otsc_shape c in
  let vec_ok := otsc_reg_vec_store c &&
                Nat.eqb (gt_columns s mod 4) 0 &&
                Nat.eqb (gt_bn t mod 4) 0 &&
                Nat.eqb (gt_tn t mod 4) 0 &&
                match otsc_ep c with OtscEpConvTail _ _ _ _ _ _ _ _ _ _ _ => false | _ => true end in
  if vec_ok then
    saligned <- ssh_global_aligned16 (otsc_c c) (otsc_c_ext c) ;;
    rv <- region (otsc_stores_vector c t e lit_env accs) ;;
    rs <- region (otsc_stores_scalar c t e OtscStoreChain lit_env accs) ;;
    let '(ok_v, vb) := rv in
    let '(ok_s, sb) := rs in
    emit (AsyncBranchIf (async_ssa saligned) vb (Some sb)) ;;;
    ret (ok_v && ok_s, [saligned])
  else
    ok_s <- otsc_stores_scalar c t e OtscStoreChain lit_env accs ;;
    ret (ok_s, []).

(** ** Per-tile setup, optional Conv [ks] fill, core, and publication *)

Definition otsc_run_tile (c : otsc_cfg) (t : gt_tile) (c0 c1 c4 zf bid_local : nat)
    (row_offset g1_sub : nat) (lit_env : list (nat * nat)) : M (bool * list nat * list nat) :=
  let s := otsc_shape c in
  let o := gt_operands s in
  let BM := gt_bm t in
  let BN := gt_bn t in
  let BK := gt_bk t in
  let WM := gt_wm t in
  let WN := gt_wn t in
  let LM := gt_lm t in
  let LN := gt_ln t in
  let TM := gt_tm t in
  let TN := gt_tn t in
  let M_cap := gt_rows_cap s in
  let N := gt_columns s in
  let P := gt_pitch s in
  let AT := gt_a_transposed o in
  let BT := gt_b_transposed o in
  let Q := gt_b_pitch o in
  let RB := gt_batch_rows o in
  let SB := gt_batch_stride o in
  let AB := gt_a_batched o in
  let SA := gt_a_batch_stride o in
  let AKW := otsc_akw t in
  let BW := otsc_bw t in
  let AW := otsc_aw t in
  let BKW := otsc_bkw t in
  let AP := otsc_a_pitch s t in
  let BP := otsc_b_pitch s t in
  let a_sw := otsc_a_strip_w s t in
  let b_sw := otsc_b_strip_w s t in
  tid <- gpuid "gpu.thread_id" ;;
  coords <- (if otsc_group_m c then
               let span := tm_group * gt_tiles_n s t in
               grp <- imm "arith.divui" bid_local span ;;
               gslot <- imm "arith.remui" bid_local span ;;
               frow <- imm "arith.muli" grp tm_group ;;
               roff <- imm "arith.remui" gslot tm_group ;;
               tr <- ib "arith.addi" frow roff ;;
               tc <- imm "arith.divui" gslot tm_group ;;
               ret (tr, tc)
             else
               tr <- imm "arith.divui" bid_local (gt_tiles_n s t) ;;
               tc <- imm "arith.remui" bid_local (gt_tiles_n s t) ;;
               ret (tr, tc)) ;;
  let '(trow, tcol) := coords in
  row0_rel <- imm "arith.muli" trow BM ;;
  row0 <- (if Nat.eqb row_offset 0 then ret row0_rel else imm "arith.addi" row0_rel row_offset) ;;
  col0 <- imm "arith.muli" tcol BN ;;
  rowb <- imm "arith.minui" row0 (M_cap - BM) ;;
  colb <- imm "arith.minui" col0 (N - BN) ;;
  live <- cmp ULt idx row0 (otsc_rows c) ;;
  rlive <- region (
    warp <- imm "arith.divui" tid 32 ;;
    lane <- imm "arith.remui" tid 32 ;;
    wq <- imm "arith.divui" warp (gt_warps_n t) ;;
    wr <- imm "arith.remui" warp (gt_warps_n t) ;;
    wm <- imm "arith.muli" wq WM ;;
    wn <- imm "arith.muli" wr WN ;;
    lm <- imm "arith.divui" lane LN ;;
    ln <- imm "arith.remui" lane LN ;;
    lm4 <- imm "arith.muli" lm 4 ;;
    ln4 <- imm "arith.muli" ln 4 ;;
    fa0 <- ib "arith.addi" wm lm4 ;;
    fb0 <- ib "arith.addi" wn ln4 ;;
    (* Thread staging coordinates *)
    ak_ar <- (if AT then
                ar <- imm "arith.remui" tid AW ;;
                ak <- imm "arith.divui" tid AW ;;
                ret (ak, ar)
              else
                ak <- imm "arith.remui" tid AKW ;;
                ar <- imm "arith.divui" tid AKW ;;
                ret (ak, ar)) ;;
    let '(ak, ar) := ak_ar in
    bk_bn <- (if BT then
                bn <- imm "arith.divui" tid BKW ;;
                bk <- imm "arith.remui" tid BKW ;;
                ret (bk, bn)
              else
                bn <- imm "arith.remui" tid BW ;;
                bk <- imm "arith.divui" tid BW ;;
                ret (bk, bn)) ;;
    let '(bk, bn) := bk_bn in
    arow <- ib "arith.addi" rowb ar ;;
    (* A global index base *)
    aidx <- match otsc_conv c with
            | Some cs =>
                arm <- imm "arith.remui" arow (oc_out_channels cs) ;;
                arowp <- imm "arith.muli" arm P ;;
                ib "arith.addi" arowp ak
            | None =>
                if AT then
                  akp <- imm "arith.muli" ak P ;;
                  if AB then
                    abq <- imm "arith.divui" arow RB ;;
                    abat <- imm "arith.muli" abq SA ;;
                    arm <- imm "arith.remui" arow RB ;;
                    abase <- ib "arith.addi" abat arm ;;
                    ib "arith.addi" akp abase
                  else ib "arith.addi" akp arow
                else if AB then
                  abq <- imm "arith.divui" arow RB ;;
                  abat <- imm "arith.muli" abq SA ;;
                  arm <- imm "arith.remui" arow RB ;;
                  arowp <- imm "arith.muli" arm P ;;
                  abase <- ib "arith.addi" abat arowp ;;
                  ib "arith.addi" abase ak
                else
                  arowp <- imm "arith.muli" arow P ;;
                  ib "arith.addi" arowp ak
            end ;;
    (* B global index base (or Conv poffs + ks table) *)
    binfo <- match otsc_conv c with
             | Some cs =>
                 let OC := oc_out_channels cs in
                 let PLANE := oc_plane cs in
                 let H := oc_height cs in
                 let W := oc_width cs in
                 let OW := oc_out_w cs in
                 let OH := oc_out_h cs in
                 let BU := otsc_bu t in
                 cxq <- imm "arith.divui" rowb OC ;;
                 cxb <- imm "arith.muli" cxq (oc_in_channels cs * PLANE) ;;
                 bcol <- ib "arith.addi" colb bn ;;
                 poffs <- mmap (fun u =>
                   rc <- imm "arith.addi" bcol (u * BW) ;;
                   rw <- imm "arith.remui" rc OW ;;
                   rq <- imm "arith.divui" rc OW ;;
                   rh <- imm "arith.remui" rq OH ;;
                   rd <- imm "arith.divui" rq OH ;;
                   rdp <- imm "arith.muli" rd (H * W) ;;
                   rhp <- imm "arith.muli" rh W ;;
                   rs1 <- ib "arith.addi" rdp rhp ;;
                   ro <- ib "arith.addi" rs1 rw ;;
                   ib "arith.addi" cxb ro) (seq 0 BU) ;;
                 kact <- kidx (oc_terms cs) ;;
                 ret (c0, poffs, kact, otsc_ks_bytes cs t)
             | None =>
                 bin_v <- (if BT then
                             bcol <- ib "arith.addi" colb bn ;;
                             bcq <- imm "arith.muli" bcol Q ;;
                             ib "arith.addi" bcq bk
                           else
                             bkn <- imm "arith.muli" bk N ;;
                             bcol <- ib "arith.addi" colb bn ;;
                             ib "arith.addi" bkn bcol) ;;
                 bidx <- match RB with
                         | 0 => ret bin_v
                         | S _ =>
                             bbq <- imm "arith.divui" rowb RB ;;
                             bbat <- imm "arith.muli" bbq SB ;;
                             ib "arith.addi" bin_v bbat
                         end ;;
                 ret (bidx, [], otsc_count c, 0)
             end ;;
    let '(bidx, poffs, kact, ks_bytes) := binfo in
    ar_st <- (if otsc_a_swz8 s t then
                ak_hi <- imm "arith.divui" ak 4 ;;
                sw4 <- imm "arith.muli" ak_hi 4 ;;
                ib "arith.xori" ar sw4
              else ret ar) ;;
    as_k <- imm "arith.muli" ak AP ;;
    as_w <- ib "arith.addi" as_k ar_st ;;
    as_loc64 <- ssh_idx_to_boff64 c4 as_w ;;
    bn_st <- (if otsc_b_swz8 s t then
                bk_hi <- imm "arith.divui" bk 4 ;;
                sw4 <- imm "arith.muli" bk_hi 4 ;;
                ib "arith.xori" bn sw4
              else ret bn) ;;
    bs_k <- imm "arith.muli" bk BP ;;
    bs_w <- ib "arith.addi" bs_k bn_st ;;
    bs_loc64 <- ssh_idx_to_boff64 c4 bs_w ;;
    (* Precompute fragment read byte bases in [i64] (single base when constant-folded) *)
    let fa_cnt := if otsc_fa_fold s t then 1 else TM / 4 in
    let fb_cnt := if otsc_fb_fold s t then 1 else TN / 4 in
    fa_bases <- mmap (fun g =>
      rg <- imm "arith.addi" fa0 (g * LM * 4) ;;
      rp <- imm "arith.divui" rg a_sw ;;
      rl <- imm "arith.remui" rg a_sw ;;
      rpb <- imm "arith.muli" rp (otsc_a_strip_stride s t) ;;
      rw <- ib "arith.addi" rpb rl ;;
      ssh_idx_to_boff64 c4 rw) (seq 0 fa_cnt) ;;
    fb_bases <- mmap (fun g =>
      cg <- imm "arith.addi" fb0 (g * LN * 4) ;;
      cp <- imm "arith.divui" cg b_sw ;;
      cl <- imm "arith.remui" cg b_sw ;;
      cpb <- imm "arith.muli" cp (otsc_b_strip_stride s t) ;;
      cw <- ib "arith.addi" cpb cl ;;
      ssh_idx_to_boff64 c4 cw) (seq 0 fb_cnt) ;;
    full <- imm "arith.divui" kact BK ;;
    (* Conv: fill [ks] term-offset table into slot 2 and barrier *)
    (match otsc_conv c with
     | Some cs =>
         let NT := gt_threads t in
         let KR := otsc_ks_rounds cs t in
         let TAPS := oc_taps cs in
         let KW := oc_kernel_w cs in
         let KH := oc_kernel_h cs in
         let H := oc_height cs in
         let W := oc_width cs in
         let PLANE := oc_plane cs in
         tid_boff64 <- ssh_idx_to_boff64 c4 tid ;;
         ks_items <- mmap (fun r =>
           ke <- imm "arith.addi" tid (r * NT) ;;
           ok <- cmp ULt idx ke kact ;;
           kes <- sel idx ok ke c0 ;;
           kic <- imm "arith.divui" kes TAPS ;;
           ktp <- imm "arith.remui" kes TAPS ;;
           kkw <- imm "arith.remui" ktp KW ;;
           kkq <- imm "arith.divui" ktp KW ;;
           kkh <- imm "arith.remui" kkq KH ;;
           kkd <- imm "arith.divui" kkq KH ;;
           kicp <- imm "arith.muli" kic PLANE ;;
           kkdp <- imm "arith.muli" kkd (H * W) ;;
           kkhp <- imm "arith.muli" kkh W ;;
           ko1 <- ib "arith.addi" kicp kkdp ;;
           ko2 <- ib "arith.addi" ko1 kkhp ;;
           ko3 <- ib "arith.addi" ko2 kkw ;;
           kv <- icast ko3 i32t ;;
           ret (kv, r * NT * 4, NT * 4, tid_boff64)) (seq 0 KR) ;;
         ssh_smem_store_i32_batch 2 ks_items ;;;
         emit (AsyncBarrier 0%N)
     | None => ret tt
     end) ;;;
    let env := mk_otsc_env c0 c1 c4 zf row_offset g1_sub
                           aidx bidx poffs as_loc64 bs_loc64 fa_bases fb_bases kact full ks_bytes bk in
    match gt_mask s with
    | GtMaskNone =>
        cr <- otsc_core c t env ;;
        let '((rivs, ucs_core), accs) := cr in
        sr <- otsc_stores_chain c t env lit_env accs ;;
        let '(ok_st, ucs_st) := sr in
        ret (ok_st, rivs, ucs_core ++ ucs_st)
    | GtMaskUpper =>
        zend <- imm "arith.addi" col0 BN ;;
        zskip <- cmp ULe idx zend row0 ;;
        rz <- region (otsc_stores_scalar c t env OtscStoreZero lit_env []) ;;
        rm <- region (
          cr <- otsc_core c t env ;;
          let '((rivs, ucs_core), accs) := cr in
          ok_m <- otsc_stores_scalar c t env OtscStoreMasked lit_env accs ;;
          ret (ok_m, rivs, ucs_core)
        ) ;;
        let '(ok_z, zb) := rz in
        let '(((ok_m, rivs_m), ucs_m), mb) := rm in
        emit (AsyncBranchIf (async_ssa zskip) zb (Some mb)) ;;;
        ret (ok_z && ok_m, rivs_m, zskip :: ucs_m)
    | GtMaskLower =>
        zend <- imm "arith.addi" row0 BM ;;
        zskip <- cmp ULe idx zend col0 ;;
        rz <- region (otsc_stores_scalar c t env OtscStoreZero lit_env []) ;;
        rm <- region (
          cr <- otsc_core c t env ;;
          let '((rivs, ucs_core), accs) := cr in
          ok_m <- otsc_stores_scalar c t env OtscStoreMasked lit_env accs ;;
          ret (ok_m, rivs, ucs_core)
        ) ;;
        let '(ok_z, zb) := rz in
        let '(((ok_m, rivs_m), ucs_m), mb) := rm in
        emit (AsyncBranchIf (async_ssa zskip) zb (Some mb)) ;;;
        ret (ok_z && ok_m, rivs_m, zskip :: ucs_m)
    end
  ) ;;
  let '(((ok_live, rivs_live), ucs_live), lbody) := rlive in
  emit (AsyncBranchIf (async_ssa live) lbody None) ;;;
  ret (ok_live, rivs_live, live :: ucs_live).

Definition otsc_gen (c : otsc_cfg) : M (option (list nat * list nat)) :=
  c0 <- kidx 0 ;;
  c1 <- kidx 1 ;;
  c4 <- kidx 4 ;;
  zf <- kf32z ;;
  (* Hoist epilogue float literals and index constants once *)
  lit_env <- match otsc_ep c with
             | OtscEpPlain => ret []
             | OtscEpGemm _ flits _ _ _ _ _ _ =>
                 mmap (fun '(id, w) => v <- ssh_kf32w w ;; ret (id, v)) flits
             | OtscEpConvTail _ _ flits icsts _ _ _ _ _ _ _ =>
                 fls <- mmap (fun '(id, w) => v <- ssh_kf32w w ;; ret (id, v)) flits ;;
                 ics <- mmap (fun '(id, z) => v <- kconst idx z ;; ret (id, v)) icsts ;;
                 ret (fls ++ ics)
             end ;;
  gblock <- gpuid "gpu.block_id" ;;
  match otsc_balanced c with
  | None =>
      r <- otsc_run_tile c (otsc_tile c) c0 c1 c4 zf gblock 0 0 lit_env ;;
      let '((ok, rivs), ucs) := r in
      ret (if ok then Some (rivs, ucs) else None)
  | Some (G1, R1, t2) =>
      gfirst <- cmpimm ULt gblock G1 ;;
      r1 <- region (otsc_run_tile c (otsc_tile c) c0 c1 c4 zf gblock 0 0 lit_env) ;;
      r2 <- region (
        bid2 <- imm "arith.subi" gblock G1 ;;
        otsc_run_tile c t2 c0 c1 c4 zf bid2 R1 G1 lit_env
      ) ;;
      let '(((ok1, rivs1), ucs1), b1) := r1 in
      let '(((ok2, rivs2), ucs2), b2) := r2 in
      emit (AsyncBranchIf (async_ssa gfirst) b1 (Some b2)) ;;;
      ret (if ok1 && ok2 then Some (rivs1 ++ rivs2, gfirst :: ucs1 ++ ucs2) else None)
  end.

Definition otsc_build (c : otsc_cfg) : option (list string * list string * async_mlir_stmt) :=
  if otsc_cfg_okb c then
    let '(m_res, st) := otsc_gen c (mk_gst (otsc_start_id c) []) in
    match m_res with
    | Some (rivs, ucs) => Some (map async_ssa rivs, map async_ssa ucs, ssh_seq_rev (g_out st))
    | None => None
    end
  else None.

Definition otsc_gate (c : otsc_cfg) (uc : list string) (prog : async_mlir_stmt) : bool :=
  bk2_gate (otsc_n_ring c) (otsc_n_static c) (gt_threads (otsc_tile c)) uc (otsc_sig c) (otsc_plan c) prog.

Theorem otsc_gate_one_role : forall c uc prog,
  otsc_gate c uc prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g (otsc_slots c) (gt_threads (otsc_tile c)))
                (solo (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog)) /\
    thread_settled (bk2_trace (otsc_n_ring c) (gt_threads (otsc_tile c)) bo tc prog).
Proof.
  intros c uc prog H bo tc.
  exact (bk2_gate_one_role (otsc_n_ring c) (otsc_n_static c) (gt_threads (otsc_tile c)) uc (otsc_sig c) (otsc_plan c) prog H bo tc).
Qed.
