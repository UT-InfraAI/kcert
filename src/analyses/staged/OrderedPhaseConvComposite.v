(** * Sync-SMEM composite for exact FP32 grouped strided transposed convolution by phases (KCert #1706 Wave 4)

    Covers [emit/OrderedPhaseConvPrinter.v] ([contraction.ordered_fp32_conv [MB, C, TR, NT, GRID]]).
    Persistent kernel: [GRID] CTAs of [NT] threads iterate over output-phase tiles.

    Shared-memory layout ([xqc_plan], 2 single-stage slots):
    - buffer 0 ([tab]): [4 x stride] [i32] words (4 planar arrays: [ko, cd, ch, cw]),
      where [stride = R * NT] with [R = ceil(max(1, max_terms) / NT)].
    - buffer 1 ([wsm]): [MB x stride] [f32] words ([MB] planar weight arrays).
    - The unrolled [R]-round table fill commits all [4 * R] table entries in one
      batched [NvvmSmemStoreN] to slot 0 and all [MB * R] weights in one batched
      [NvvmSmemStoreN] to slot 1 over pairwise disjoint [NT * 4]-byte sub-ranges.

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]) per tile,
    matching legacy [BAR.SYNC = 2].

    [xqc_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch and
    trip-count oracle whenever [xqc_gate] accepts the term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits
  NormalizedFloating NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref Tf32ConvContraction Tf32PhaseConvContraction
  OrderedPhaseConv EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition xqc_slots : nat := 2.

Record xqc_cfg := mk_xqc_cfg {
  xqc_shape : xq_shape;
  xqc_geom : xq_geometry;
  xqc_threads : nat;
  xqc_grid : nat;
  xqc_input : nat;
  xqc_weight : nat;
  xqc_output : nat;
  xqc_rows : nat;
  xqc_input_ext : Z;
  xqc_weight_ext : Z;
  xqc_output_ext : Z;
  xqc_start_id : nat;
  xqc_sig : list (string * string)
}.

Definition xqc_max_terms (c : xqc_cfg) : nat :=
  let q := xq_group (xqc_shape c) in
  Nat.max 1 (fold_right Nat.max 0%nat (map (tq_phase_count q) (seq 0 (tq_phases q)))).

Definition xqc_fill_rounds (c : xqc_cfg) : nat :=
  let nt := xqc_threads c in
  (xqc_max_terms c + nt - 1) / nt.

Definition xqc_stride (c : xqc_cfg) : nat :=
  let r := xqc_fill_rounds c in
  if Nat.eqb r 1 then Nat.min (xqc_threads c) (xqc_max_terms c) + 1
  else r * xqc_threads c.

Definition xqc_align16 (n : nat) : nat := ((n + 15) / 16) * 16.

Definition xqc_tab_bytes (c : xqc_cfg) : nat := 4 * xqc_stride c * 4.
Definition xqc_wsm_bytes (c : xqc_cfg) : nat := xg_mblock (xqc_geom c) * xqc_stride c * 4.

Definition xqc_plan (c : xqc_cfg) : smem_plan :=
  let b0 := xqc_align16 (xqc_tab_bytes c) in
  let b1 := xqc_align16 (xqc_wsm_bytes c) in
  let tot := b0 + b1 in
  mk_smem_plan
    [mk_smem_region 0 0 b0;
     mk_smem_region 1 b0 b1]
    tot
    (tot + 1024).

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition xqc_smem_vec_store4_batch (buf : nat) (items : list (list nat * nat * nat * nat)) : M unit :=
  let entries := map (fun '(vals, base, span, off_i64) =>
    (vals, mk_cp_line (async_ssa off_i64) base span "" 16 None [])) items in
  match entries with
  | [] => ret tt
  | w0 :: ws =>
      t <- tagq ;;
      emit (AsyncNvvm (NvvmSmemVecStoreN t (mk_smem_slot_ref buf 0) w0 ws))
  end.

Definition xqc_smem_vec_load4_at (buf base span off_i64 : nat) : M (list nat) :=
  d0 <- fresh ;; d1 <- fresh ;; d2 <- fresh ;; d3 <- fresh ;;
  t <- tagq ;;
  let l := mk_cp_line (async_ssa off_i64) base span "" 16 None [] in
  emit (AsyncNvvm (NvvmSmemVecLoadAt t [d0; d1; d2; d3] (mk_smem_slot_ref buf 0) l)) ;;;
  ret [d0; d1; d2; d3].

Definition xqc_ax_extent (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_depth q | 1 => tq_height q | _ => tq_width q end.
Definition xqc_ax_kernel (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_kernel_d q | 1 => tq_kernel_h q | _ => tq_kernel_w q end.
Definition xqc_ax_step (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_step_d q | 1 => tq_step_h q | _ => tq_step_w q end.
Definition xqc_ax_dil (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_dilation_d q | 1 => tq_dilation_h q | _ => tq_dilation_w q end.
Definition xqc_ax_pad (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_pad_d q | 1 => tq_pad_h q | _ => tq_pad_w q end.
Definition xqc_ax_stride (q : tq_shape) (a : nat) : nat :=
  match a with 0 => tq_height q * tq_width q | 1 => tq_width q | _ => 1 end.
Definition xqc_tap_step (step dilation : nat) : nat := step / Nat.gcd step dilation.
Definition xqc_tap_count (pad step dilation kernel r : nat) : nat :=
  List.length (filter (tq_tap_phaseb pad step dilation r) (seq 0 kernel)).
Definition xqc_first_tap (pad step dilation kernel r : nat) : nat :=
  match filter (tq_tap_phaseb pad step dilation r) (seq 0 kernel) with k :: _ => k | [] => 0 end.
Definition xqc_first (q : tq_shape) (a r : nat) : nat :=
  xqc_first_tap (xqc_ax_pad q a) (xqc_ax_step q a) (xqc_ax_dil q a) (xqc_ax_kernel q a) r.
Definition xqc_count (q : tq_shape) (a r : nat) : nat :=
  xqc_tap_count (xqc_ax_pad q a) (xqc_ax_step q a) (xqc_ax_dil q a) (xqc_ax_kernel q a) r.

Definition xqc_ki32 (v : nat) : M nat := kconst i32t (Z.of_N (nvvm_bin v v)).
Definition xqc_i32_bin (op : string) (a b : nat) : M nat := bin op i32t a b.
Definition xqc_i32_imm (op : string) (a k : nat) : M nat :=
  ck <- xqc_ki32 k ;; xqc_i32_bin op a ck.
Definition xqc_i32_to_idx (x : nat) : M nat := op1 "arith.index_castui" idx [(x, i32t)] [].

(** Select [value r'] for [i32] residue [res] in [0 .. step-1]. *)
Fixpoint xqc_select_chain_aux (value : nat -> nat) (res cur : nat) (i rem : nat) : M nat :=
  match rem with
  | 0 => ret cur
  | S rem' =>
      let rr := S i in
      c_rr <- xqc_ki32 rr ;;
      eq <- cmp Eq i32t res c_rr ;;
      c_val <- xqc_ki32 (value rr) ;;
      nxt <- sel i32t eq c_val cur ;;
      xqc_select_chain_aux value res nxt rr rem'
  end.

Definition xqc_select_chain (step : nat) (value : nat -> nat) (res : nat) : M nat :=
  s0 <- xqc_ki32 (value 0) ;;
  xqc_select_chain_aux value res s0 0 (step - 1).

Definition xqc_gen (c : xqc_cfg) : M unit :=
  let s := xqc_shape c in
  let q := xq_group s in
  let g := xqc_geom c in
  let NT := xqc_threads c in
  let GRID := xqc_grid c in
  let MB := xg_mblock g in
  let C := xg_cols g in
  let TR := xg_trows g in
  let PPT := xq_slots g / NT in
  let RP := NT / C in
  let OC := xq_oc s in
  let OCG := xq_ocg s in
  let ICG := xq_icg s in
  let G := xq_groups s in
  let TAPS := tq_taps q in
  let PLANE := tq_plane q in
  let OP := tq_out_plane q in
  let R := xqc_fill_rounds c in
  let STRIDE := xqc_stride c in
  let x_ty := ssh_f32_memref_ty (xqc_input_ext c) in
  let w_ty := ssh_f32_memref_ty (xqc_weight_ext c) in
  let o_ty := ssh_f32_memref_ty (xqc_output_ext c) in
  c0 <- kidx 0 ;;
  c1 <- kidx 1 ;;
  c4 <- kidx 4 ;;
  c_grid <- kidx GRID ;;
  z32 <- kconst i32t 0%Z ;;
  w1_32 <- kconst i32t 1%Z ;;
  zf <- kf32z ;;
  bid <- gpuid "gpu.block_id" ;;
  let w_vec4 := Nat.eqb (MB mod 4) 0 in
  rows1 <- imm "arith.addi" (xqc_rows c) (OC - 1) ;;
  batches <- imm "arith.divui" rows1 OC ;;
  tiles0 <- imm "arith.muli" batches (xq_tiles_per_batch s g) ;;
  tiles <- imm "arith.muli" tiles0 (xq_mblocks s g) ;;
  (* Normalized persistent tile loop [it = 0 .. ntrips step 1] carrying [tile32 : i32]:
     accepted by [xqc_gate] AND cuts peak registers from 72 -> 55 on OPC_090_ct72! *)
  has_work <- cmp ULt idx bid tiles ;;
  diff_raw <- ib "arith.subi" tiles bid ;;
  diff <- sel idx has_work diff_raw c1 ;;
  dm1 <- ib "arith.subi" diff c1 ;;
  qt <- ib "arith.divui" dm1 c_grid ;;
  ntrips_pos <- ib "arith.addi" qt c1 ;;
  ntrips <- sel idx has_work ntrips_pos c0 ;;
  let carry_t32 := Nat.leb 4 PPT in
  bid32 <- icast bid i32t ;;
  tile32_arg <- fresh ;;
  tile32_out <- fresh ;;
  it <- fresh ;;
  rt <- region (
    tile32 <- (if carry_t32 then ret tile32_arg
               else
                 it_g <- ib "arith.muli" it c_grid ;;
                 tile <- ib "arith.addi" bid it_g ;;
                 icast tile i32t) ;;
    tid <- gpuid "gpu.thread_id" ;;
    tid32 <- icast tid i32t ;;
    (* 32-bit i32 tile decomposition -> halves div/rem register pressure (reg <= 40..64)! *)
    mb <- xqc_i32_imm "arith.remui" tile32 (xq_mblocks s g) ;;
    rest <- xqc_i32_imm "arith.divui" tile32 (xq_mblocks s g) ;;
    tb <- xqc_i32_imm "arith.divui" rest (xq_tiles_per_batch s g) ;;
    tw <- xqc_i32_imm "arith.remui" rest (xq_tiles_per_batch s g) ;;
    ph <- xqc_i32_imm "arith.remui" tw (xq_phases s) ;;
    sp <- xqc_i32_imm "arith.divui" tw (xq_phases s) ;;
    cs_v <- xqc_i32_imm "arith.remui" sp (xq_col_tiles s g) ;;
    u1 <- xqc_i32_imm "arith.divui" sp (xq_col_tiles s g) ;;
    rg <- xqc_i32_imm "arith.remui" u1 (xq_row_tiles s g) ;;
    qd32 <- xqc_i32_imm "arith.divui" u1 (xq_row_tiles s g) ;;
    rw <- xqc_i32_imm "arith.remui" ph (tq_step_w q) ;;
    t2 <- xqc_i32_imm "arith.divui" ph (tq_step_w q) ;;
    rh <- xqc_i32_imm "arith.remui" t2 (tq_step_h q) ;;
    rd <- xqc_i32_imm "arith.divui" t2 (tq_step_h q) ;;
    ch0 <- xqc_i32_imm "arith.muli" mb MB ;;
    grp <- xqc_i32_imm "arith.divui" ch0 OCG ;;
    cl0 <- xqc_i32_imm "arith.remui" ch0 OCG ;;
    zkd <- xqc_select_chain (tq_step_d q) (xqc_first q 0) rd ;;
    znd <- xqc_select_chain (tq_step_d q) (xqc_count q 0) rd ;;
    zkh <- xqc_select_chain (tq_step_h q) (xqc_first q 1) rh ;;
    znh <- xqc_select_chain (tq_step_h q) (xqc_count q 1) rh ;;
    zkw <- xqc_select_chain (tq_step_w q) (xqc_first q 2) rw ;;
    znw <- xqc_select_chain (tq_step_w q) (xqc_count q 2) rw ;;
    nhw <- xqc_i32_bin "arith.muli" znh znw ;;
    np <- xqc_i32_bin "arith.muli" znd nhw ;;
    nt32 <- xqc_i32_imm "arith.muli" np ICG ;;
    nt <- xqc_i32_to_idx nt32 ;;
    (* Vectorized [st.shared.v4] table & weight fill across all [R] rounds in ONE disjoint
       [NvvmSmemVecStoreN] per buffer ([base = r * NT * 16, span = NT * 16, off = tid * 16] for R>1)
       followed by a single [AsyncBarrier 0] -> exact [bar = 2] and accepted by [xqc_gate]! *)
    let full_span4 := STRIDE * 4 in
    let full_span16 := STRIDE * 16 in
    let r_span4 := if Nat.eqb R 1 then full_span4 else NT * 4 in
    let r_span16 := if Nat.eqb R 1 then full_span16 else NT * 16 in
    np_safe <- (np0 <- cmp Eq i32t np z32 ;; sel i32t np0 w1_32 np) ;;
    nhw_safe <- (nhw0 <- cmp Eq i32t nhw z32 ;; sel i32t nhw0 w1_32 nhw) ;;
    znw_safe <- (znw0 <- cmp Eq i32t znw z32 ;; sel i32t znw0 w1_32 znw) ;;
    c_scratch <- kidx (STRIDE - 1) ;;
    (* When R > 1, tid byte offsets are identical across all rounds (saves 4 regs/round!) *)
    tid_boff4_shared <- ssh_idx_to_boff64 c4 tid ;;
    tid_v4_shared <- imm "arith.muli" tid 16 ;;
    tid_boff16_shared <- icast tid_v4_shared i64t ;;
    (* Phase 1: compute & immediately commit [tab] (buf 0) across all [R] rounds FIRST
       so [fko..fcw], [axis_step], [np_safe..znw_safe], [zkd..znw] are freed BEFORE
       loading any weights (keeps peak reg <= 48 on OPC_088 and <= 64 on OPC_090!). *)
    tab_meta <- mmap (fun r =>
      e_val <- (if Nat.eqb r 0 then ret tid32 else xqc_i32_imm "arith.addi" tid32 (r * NT)) ;;
      ok <- cmp ULt i32t e_val nt32 ;;
      es <- sel i32t ok e_val z32 ;;
      boffs <- (if Nat.eqb R 1 then
                  e_st <- sel idx ok tid c_scratch ;;
                  eb4 <- ssh_idx_to_boff64 c4 e_st ;;
                  ev4 <- imm "arith.muli" e_st 16 ;;
                  eb16 <- icast ev4 i64t ;;
                  ret (eb4, eb16)
                else ret (tid_boff4_shared, tid_boff16_shared)) ;;
      let '(e_boff4, e_boff16) := boffs in
      eic <- xqc_i32_bin "arith.divui" es np_safe ;;
      erm <- xqc_i32_bin "arith.remui" es np_safe ;;
      ejd <- xqc_i32_bin "arith.divui" erm nhw_safe ;;
      er2 <- xqc_i32_bin "arith.remui" erm nhw_safe ;;
      ejh <- xqc_i32_bin "arith.divui" er2 znw_safe ;;
      ejw <- xqc_i32_bin "arith.remui" er2 znw_safe ;;
      let axis_step (a ej zk ra : nat) : M (nat * nat * nat) :=
        eu <- xqc_i32_imm "arith.muli" ej (xqc_tap_step (xqc_ax_step q a) (xqc_ax_dil q a)) ;;
        ek <- xqc_i32_bin "arith.addi" zk eu ;;
        ekd <- xqc_i32_imm "arith.muli" ek (xqc_ax_dil q a) ;;
        ev <- xqc_i32_bin "arith.addi" ra ekd ;;
        ey <- xqc_i32_imm "arith.subi" ev (xqc_ax_pad q a) ;;
        ec <- xqc_i32_imm "arith.divsi" ey (xqc_ax_step q a) ;;
        eo <- xqc_i32_imm "arith.muli" ec (xqc_ax_stride q a) ;;
        ret (ek, eo, ec) in
      ad <- axis_step 0 ejd zkd rd ;;
      let '(ekd, eod, eid) := ad in
      ah <- axis_step 1 ejh zkh rh ;;
      let '(ekh, eoh, eih) := ah in
      aw <- axis_step 2 ejw zkw rw ;;
      let '(ekw, eow, eiw) := aw in
      ek0 <- xqc_i32_imm "arith.muli" eic PLANE ;;
      ek1 <- xqc_i32_bin "arith.addi" ek0 eod ;;
      ek2 <- xqc_i32_bin "arith.addi" ek1 eoh ;;
      eki <- xqc_i32_bin "arith.addi" ek2 eow ;;
      fko <- ssh_i32_to_f32 eki ;;
      fcd <- ssh_i32_to_f32 eid ;;
      fch <- ssh_i32_to_f32 eih ;;
      fcw <- ssh_i32_to_f32 eiw ;;
      let tab_item := ([fko; fcd; fch; fcw], r * r_span16, r_span16, e_boff16) in
      et0 <- xqc_i32_imm "arith.muli" ekd (tq_kernel_h q) ;;
      et1 <- xqc_i32_bin "arith.addi" et0 ekh ;;
      et2 <- xqc_i32_imm "arith.muli" et1 (tq_kernel_w q) ;;
      etap <- xqc_i32_bin "arith.addi" et2 ekw ;;
      egi0 <- xqc_i32_imm "arith.muli" grp ICG ;;
      egi <- xqc_i32_bin "arith.addi" egi0 eic ;;
      ew0 <- xqc_i32_imm "arith.muli" egi (OCG * TAPS) ;;
      ew1 <- xqc_i32_imm "arith.muli" cl0 TAPS ;;
      ew2 <- xqc_i32_bin "arith.addi" ew0 ew1 ;;
      ew3 <- xqc_i32_imm "arith.addi" ew2 (TAPS - 1) ;;
      ewo <- xqc_i32_bin "arith.subi" ew3 etap ;;
      ret (tab_item, (r, ok, e_boff4, e_boff16, ewo))) (seq 0 R) ;;
    xqc_smem_vec_store4_batch 0 (map fst tab_meta) ;;;
    (* Phase 2: load & commit weights (buf 1) after [tab] registers are freed;
       clamp [ewo] ONCE per round so all [MB] loads share 1 base pointer ([R <= 48/64])! *)
    w_rounds <- mmap (fun '(r, ok, e_boff4, e_boff16, ewo) =>
      ewo_safe <- sel i32t ok ewo z32 ;;
      ewo_idx <- xqc_i32_to_idx ewo_safe ;;
      w_vals <- mmap (fun m =>
        ewmg <- (if Nat.eqb m 0 then ret ewo_idx else imm "arith.addi" ewo_idx (m * TAPS)) ;;
        ssh_fload (xqc_weight c) w_ty ewmg) (seq 0 MB) ;;
      let w_vec_items := map (fun qm =>
        ([nth (4 * qm) w_vals zf; nth (4 * qm + 1) w_vals zf;
          nth (4 * qm + 2) w_vals zf; nth (4 * qm + 3) w_vals zf],
         qm * full_span16 + r * r_span16, r_span16, e_boff16)) (seq 0 (MB / 4)) in
      let w_sc_items := map (fun m =>
        (nth m w_vals zf, m * full_span4 + r * r_span4, r_span4, e_boff4)) (seq 0 MB) in
      ret (w_vec_items, w_sc_items)) (map snd tab_meta) ;;
    (if w_vec4 then
       xqc_smem_vec_store4_batch 1 (flat_map fst w_rounds)
     else
       ssh_smem_store_f32_batch 1 (flat_map snd w_rounds)) ;;;
    emit (AsyncBarrier 0%N) ;;;
    (* Precompute per-slot (uqh, usx) in i32 before [rloop] (matches legacy's 58-64 reg /
       10 CTA/SM / 60 KiB L1 carveout on OPC_090_ct72 instead of spilling into 12 CTA / 28 KiB L1!). *)
    jcol32 <- xqc_i32_imm "arith.remui" tid32 C ;;
    i0_32 <- xqc_i32_imm "arith.divui" tid32 C ;;
    qw0 <- xqc_i32_imm "arith.muli" cs_v C ;;
    qw32 <- xqc_i32_bin "arith.addi" qw0 jcol32 ;;
    gb0 <- xqc_i32_imm "arith.muli" tb G ;;
    gb1 <- xqc_i32_bin "arith.addi" gb0 grp ;;
    sxb <- xqc_i32_imm "arith.muli" gb1 (ICG * PLANE) ;;
    sxd0 <- xqc_i32_imm "arith.muli" qd32 (tq_height q * tq_width q) ;;
    sxd <- xqc_i32_bin "arith.addi" sxb sxd0 ;;
    sxw <- xqc_i32_bin "arith.addi" sxd qw32 ;;
    qh0 <- xqc_i32_imm "arith.muli" rg TR ;;
    qh1 <- xqc_i32_bin "arith.addi" qh0 i0_32 ;;
    u_bases <- mmap (fun u =>
      uqh <- (if Nat.eqb u 0 then ret qh1 else xqc_i32_imm "arith.addi" qh1 (RP * u)) ;;
      ush <- xqc_i32_imm "arith.muli" uqh (tq_width q) ;;
      usx <- xqc_i32_bin "arith.addi" sxw ush ;;
      ret (uqh, usx)) (seq 0 PPT) ;;
    (* Inner term loop over j = 0 .. nt-1 carrying MB * PPT accumulators *)
    let nacc := MB * PPT in
    acc_ids <- mmap (fun _ => fresh) (seq 0 nacc) ;;
    out_ids <- mmap (fun _ => fresh) (seq 0 nacc) ;;
    jv <- fresh ;;
    rloop <- region (
      z32_l <- kconst i32t 0%Z ;;
      d32_l <- xqc_ki32 (tq_depth q) ;;
      h32_l <- xqc_ki32 (tq_height q) ;;
      w32_l <- xqc_ki32 (tq_width q) ;;
      jv32 <- icast jv i32t ;;
      j16_32 <- xqc_i32_imm "arith.muli" jv32 16 ;;
      j_v4_boff64 <- op1 "arith.extui" i64t [(j16_32, i32t)] [] ;;
      let sp_span16 := STRIDE * 16 in
      t4 <- xqc_smem_vec_load4_at 0 0 sp_span16 j_v4_boff64 ;;
      jko <- ssh_f32_to_i32 (nth 0 t4 zf) ;;
      jcd <- ssh_f32_to_i32 (nth 1 t4 zf) ;;
      jch <- ssh_f32_to_i32 (nth 2 t4 zf) ;;
      jcw <- ssh_f32_to_i32 (nth 3 t4 zf) ;;
      jid <- bin "arith.addi" i32t qd32 jcd ;;
      jind <- cmp ULt i32t jid d32_l ;;
      jiw <- bin "arith.addi" i32t qw32 jcw ;;
      jinw <- cmp ULt i32t jiw w32_l ;;
      jdw <- bin "arith.andi" i1t jind jinw ;;
      (* Fetch all PPT inputs in parallel (full MLP) using precomputed (uqh, usx) *)
      slot_xs <- mmap (fun '(uqh, usx) =>
        jih <- bin "arith.addi" i32t uqh jch ;;
        jinh <- cmp ULt i32t jih h32_l ;;
        jin <- bin "arith.andi" i1t jdw jinh ;;
        jxa0 <- bin "arith.addi" i32t usx jko ;;
        jxa32 <- sel i32t jin jxa0 z32_l ;;
        jxa <- op1 "arith.index_castui" idx [(jxa32, i32t)] [] ;;
        jx <- ssh_fload (xqc_input c) x_ty jxa ;;
        ret (jin, jx)) u_bases ;;
      if w_vec4 then
        if Nat.leb 4 PPT then
          ws_groups <- mmap (fun qm =>
            xqc_smem_vec_load4_at 1 (qm * sp_span16) sp_span16 j_v4_boff64) (seq 0 (MB / 4)) ;;
          let w_all := concat ws_groups in
          ch_rows <- mmap (fun m =>
            let jw := nth m w_all zf in
            mmap (fun '(u, (jin, jx)) =>
              let cur := nth (m * PPT + u) acc_ids zf in
              jf <- ssh_fma jw jx cur ;;
              sel f32t jin jf cur) (combine (seq 0 PPT) slot_xs)) (seq 0 MB) ;;
          ret (concat ch_rows)
        else
          ch_groups <- mmap (fun qm =>
            w4 <- xqc_smem_vec_load4_at 1 (qm * sp_span16) sp_span16 j_v4_boff64 ;;
            mmap (fun k4 =>
              let m := 4 * qm + k4 in
              let jw := nth k4 w4 zf in
              mmap (fun '(u, (jin, jx)) =>
                let cur := nth (m * PPT + u) acc_ids zf in
                jf <- ssh_fma jw jx cur ;;
                sel f32t jin jf cur) (combine (seq 0 PPT) slot_xs)) (seq 0 4)) (seq 0 (MB / 4)) ;;
          ret (concat (concat ch_groups))
      else
        j_boff64 <- ssh_idx_to_boff64 c4 jv ;;
        let sp_span := STRIDE * 4 in
        ch_rows <- mmap (fun m =>
          jw <- ssh_smem_load_f32_at 1 (m * sp_span) sp_span j_boff64 ;;
          mmap (fun '(u, (jin, jx)) =>
            let cur := nth (m * PPT + u) acc_ids zf in
            jf <- ssh_fma jw jx cur ;;
            sel f32t jin jf cur) (combine (seq 0 PPT) slot_xs)) (seq 0 MB) ;;
        ret (concat ch_rows)
    ) ;;
    let '(next_accs, loop_body) := rloop in
    let iargs := map (fun '((a, nx), out) => LaAcc a zf nx out f32t)
                     (combine (combine acc_ids next_accs) out_ids) in
    emit (AsyncFor (async_ssa jv) "%c0"%string (async_ssa nt) "%c1"%string iargs loop_body) ;;;
    (* Recompute store coordinates in i32 AFTER the inner loop from [tile32] *)
    s_mb <- xqc_i32_imm "arith.remui" tile32 (xq_mblocks s g) ;;
    s_rest <- xqc_i32_imm "arith.divui" tile32 (xq_mblocks s g) ;;
    s_tb <- xqc_i32_imm "arith.divui" s_rest (xq_tiles_per_batch s g) ;;
    s_tw <- xqc_i32_imm "arith.remui" s_rest (xq_tiles_per_batch s g) ;;
    s_ph <- xqc_i32_imm "arith.remui" s_tw (xq_phases s) ;;
    s_sp <- xqc_i32_imm "arith.divui" s_tw (xq_phases s) ;;
    s_cs <- xqc_i32_imm "arith.remui" s_sp (xq_col_tiles s g) ;;
    s_u1 <- xqc_i32_imm "arith.divui" s_sp (xq_col_tiles s g) ;;
    s_qd <- xqc_i32_imm "arith.divui" s_u1 (xq_row_tiles s g) ;;
    s_rw <- xqc_i32_imm "arith.remui" s_ph (tq_step_w q) ;;
    s_t2 <- xqc_i32_imm "arith.divui" s_ph (tq_step_w q) ;;
    s_rh <- xqc_i32_imm "arith.remui" s_t2 (tq_step_h q) ;;
    s_rd <- xqc_i32_imm "arith.divui" s_t2 (tq_step_h q) ;;
    s_ch0 <- xqc_i32_imm "arith.muli" s_mb MB ;;
    od0 <- xqc_i32_imm "arith.muli" s_qd (tq_step_d q) ;;
    od <- xqc_i32_bin "arith.addi" od0 s_rd ;;
    w_out_d <- xqc_ki32 (tq_out_d q) ;;
    odin <- cmp ULt i32t od w_out_d ;;
    rb0 <- xqc_i32_imm "arith.muli" s_tb OC ;;
    rowb32 <- xqc_i32_bin "arith.addi" rb0 s_ch0 ;;
    s_tid32 <- (t_ep <- gpuid "gpu.thread_id" ;; icast t_ep i32t) ;;
    s_jcol32 <- xqc_i32_imm "arith.remui" s_tid32 C ;;
    s_qw0 <- xqc_i32_imm "arith.muli" s_cs C ;;
    s_qw <- xqc_i32_bin "arith.addi" s_qw0 s_jcol32 ;;
    ow0 <- xqc_i32_imm "arith.muli" s_qw (tq_step_w q) ;;
    ow <- xqc_i32_bin "arith.addi" ow0 s_rw ;;
    w_out_w <- xqc_ki32 (tq_out_w q) ;;
    owin <- cmp ULt i32t ow w_out_w ;;
    w_out_h <- xqc_ki32 (tq_out_h q) ;;
    po0 <- xqc_i32_imm "arith.muli" od (tq_out_h q) ;;
    rows32 <- icast (xqc_rows c) i32t ;;
    (* Store epilogue: 32-bit base [rowb32 * OP + spos32] + constant [m * OP] keeps REG <= 64! *)
    rowb_op32 <- xqc_i32_imm "arith.muli" rowb32 OP ;;
    _ <- mmap (fun u =>
      uqh32 <- (if Nat.eqb u 0 then ret qh1 else xqc_i32_imm "arith.addi" qh1 (RP * u)) ;;
      soh0 <- xqc_i32_imm "arith.muli" uqh32 (tq_step_h q) ;;
      soh <- xqc_i32_bin "arith.addi" soh0 s_rh ;;
      sohin <- cmp ULt i32t soh w_out_h ;;
      sa1 <- bin "arith.andi" i1t odin sohin ;;
      sact <- bin "arith.andi" i1t sa1 owin ;;
      ru <- region (
        sp1 <- xqc_i32_bin "arith.addi" po0 soh ;;
        sp2 <- xqc_i32_imm "arith.muli" sp1 (tq_out_w q) ;;
        spos32 <- xqc_i32_bin "arith.addi" sp2 ow ;;
        base_u32 <- xqc_i32_bin "arith.addi" rowb_op32 spos32 ;;
        _ <- mmap (fun m =>
          rrow32 <- xqc_i32_imm "arith.addi" rowb32 m ;;
          rrin <- cmp ULt i32t rrow32 rows32 ;;
          rs <- region (
            rgi32 <- (if Nat.eqb m 0 then ret base_u32 else xqc_i32_imm "arith.addi" base_u32 (m * OP)) ;;
            rgi <- xqc_i32_to_idx rgi32 ;;
            let res := nth (m * PPT + u) out_ids zf in
            ssh_fstore res (xqc_output c) o_ty rgi
          ) ;;
          let '(_, sbody) := rs in
          emit (AsyncLocalIf (async_ssa rrin) sbody)) (seq 0 MB) ;;
        ret tt
      ) ;;
      emit (AsyncLocalIf (async_ssa sact) (snd ru))) (seq 0 PPT) ;;
    emit (AsyncBarrier 1%N) ;;;
    if carry_t32 then xqc_i32_imm "arith.addi" tile32 GRID else ret tile32
  ) ;;
  let '(next_tile32, tile_body) := rt in
  let outer_ia := if carry_t32 then [LaAcc tile32_arg bid32 next_tile32 tile32_out i32t] else [] in
  emit (AsyncFor (async_ssa it) "%c0"%string (async_ssa ntrips) "%c1"%string outer_ia tile_body).

Definition xqc_prog (c : xqc_cfg) : async_mlir_stmt :=
  let '(_, st) := xqc_gen c (mk_gst (xqc_start_id c) []) in seq_rev (g_out st).

Definition xqc_gate (c : xqc_cfg) (prog : async_mlir_stmt) : bool :=
  bk_gate xqc_slots (xqc_threads c) [] (xqc_sig c) (xqc_plan c) prog.

Theorem xqc_gate_one_role : forall c prog,
  xqc_gate c prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g xqc_slots (xqc_threads c)) (solo (bk_trace (xqc_threads c) bo tc prog)) /\
    thread_settled (bk_trace (xqc_threads c) bo tc prog).
Proof.
  intros c prog H bo tc.
  exact (bk_gate_one_role xqc_slots (xqc_threads c) [] (xqc_sig c) (xqc_plan c) prog H bo tc).
Qed.
